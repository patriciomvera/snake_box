import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2076578 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16107044931) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 6715398561535624495238) (lf 13758980237) (lf 3449251)) (node (lf 43432789794827) (lf 1450033) (lf 16443449557) (lf 3227975)) (node (lf 30238650327047) (lf 1396146674501828646) (lf 14362984606) (lf 117657408552976)) (node (lf 990878240020267148) (lf 581699) (lf 16175177933) (lf 13825064995))) (node (node (node (lf 13355786375) (lf 16242098262) (lf 13355786375) (lf 13355786375)) (lf 15637749927) (lf 13893198023) (lf 3359007)) (node (lf 113811198828687) (lf 132503030849705) (lf 14430134471) (lf 3375457)) (node (lf 100615985488007) (lf 66524816023607) (lf 1941733) (lf 113259898847256)) (node (lf 88521357631633) (lf 56630687948871) (lf 132506990739632) (lf 105564793733166))) (node (node (node (lf 110511187435657) (lf 136354877866086) (lf 110511187435657) (lf 110511187435657)) (lf 102816082649227) (lf 62128917192721) (lf 3309867)) (node (lf 7674638256168252833928) (lf 1466419) (lf 66526963769369) (lf 3309933)) (node (lf 6789122479188201341064) (lf 136901614297241) (lf 1908841) (lf 117658213859356)) (node (lf 1368227) (lf 7047028807) (lf 16443662549) (lf 12214599734))) (node (node (lf 11476885643) (lf 11879686285) (lf 133605092925651) (lf 3309885)) (node (lf 7748434236364146507923) (lf 4094074931) (lf 680011) (lf 3506553)) (node (lf 102814874558603) (lf 12550815898) (lf 9150666052579048063144) (lf 10603986974)) (node (lf 1368103) (lf 8560262142083443769480) (lf 136905574121688) (lf 1982650)))) (node (node (node (node (lf 1204363) (lf 13825212494) (lf 1204363) (lf 1204363)) (lf 1384489) (lf 15906611405) (lf 3383707)) (node (lf 43433863667727) (lf 35737416622097) (lf 16443416725) (lf 3457359)) (node (lf 84023517546404981246148614) (lf 101717107957927) (lf 193520556802128) (lf 126453501706256)) (node (lf 157232243359766) (lf 827465) (lf 16175177933) (lf 786467))) (node (node (node (lf 11208417415) (lf 15435874400) (lf 11208417415) (lf 11208417415)) (lf 12416524425) (lf 1712209) (lf 3522847)) (node (lf 1187857) (lf 106114751766673) (lf 1777753) (lf 3514795)) (node (lf 7896026205551422750854) (lf 35737953443865) (lf 1612345848116297798) (lf 15369175064)) (node (lf 106113677910161) (lf 113812943986823) (lf 134706483716275) (lf 11677728814))) (node (node (lf 1138699) (lf 6862972516324592599178) (lf 114912858284177) (lf 3506479)) (node (lf 3422773267) (lf 133602945179827) (lf 136903762043081) (lf 3441009)) (node (lf 7969822190145161576584) (lf 106115288604825) (lf 66528037642281) (lf 131951865233436)) (node (lf 368681) (lf 5973286921) (lf 16712114357) (lf 131953610063926))) (node (node (lf 86321394720907) (lf 26941189316623) (lf 133055135768722) (lf 3473729)) (node (lf 117108525703317) (lf 7852204085) (lf 1810525) (lf 3383707)) (node (lf 837755303000948874) (lf 35738221912093) (lf 15906660555) (lf 131951999451166)) (node (lf 56628540203047) (lf 13893214411) (lf 16443613405) (lf 117660629778496)))) (node (node (node (node (lf 1105927) (lf 131955220676686) (lf 1105927) (lf 1105927)) (lf 3825606697) (lf 1695823) (lf 3457297)) (node (lf 96216999387271) (lf 35737416572945) (lf 1540279456911474710) (lf 3424599)) (node (lf 87421443301511) (lf 101167352135830) (lf 16309346531) (lf 85772107743256)) (node (lf 10805829787) (lf 1745097) (lf 1974385) (lf 16107044899))) (node (node (node (lf 40133852274697) (lf 16107044965) (lf 40133852274697) (lf 40133852274697)) (lf 1400875) (lf 62127843434569) (lf 3260709)) (node (lf 10035389090457605750792) (lf 132504104607913) (lf 66526963769431) (lf 3342691)) (node (lf 10330573028832560988168) (lf 106115288719541) (lf 128108608643271) (lf 136349643374616)) (node (lf 106113677861009) (lf 127007486173319) (lf 134156727894194) (lf 131953073193006))) (node (node (lf 5033385995) (lf 4094042157) (lf 1080978823360118984) (lf 3359031)) (node (lf 12013707411) (lf 133603213631667) (lf 136903761928345) (lf 3539313)) (node (lf 17044376608779) (lf 7084382990303170461848) (lf 132506789404841) (lf 10940039198)) (node (lf 1482915) (lf 15638012103) (lf 2039929) (lf 1523779))) (node (node (lf 918828891648401546) (lf 1360113478899384334) (lf 7852499029) (lf 3178821)) (node (lf 1237015) (lf 12148170901) (lf 53332555767837) (lf 9663963152)) (node (lf 121506840682651) (lf 175926223011896) (lf 15839543498) (lf 11678277678)) (node (lf 127005338443943) (lf 1679437) (lf 1933532) (lf 126456722931776)))) (node (node (node (node (lf 2617434119) (lf 14362124374) (lf 2617434119) (lf 2617434119)) (lf 7046766601) (lf 1504246261309030414) (lf 3211543)) (node (lf 96217938911371) (lf 97318524526737) (lf 119311441748167) (lf 3211609)) (node (lf 118207768879239) (lf 35737953558581) (lf 893029) (lf 100065759117336)) (node (lf 10671579279) (lf 1876181) (lf 1657386792259289136) (lf 16643981347))) (node (node (node (lf 92919001325703) (lf 16643981413) (lf 92919001325703) (lf 92919001325703)) (lf 11745468587) (lf 62128917192781) (lf 3211559)) (node (lf 7674566190327676371080) (lf 8855301943827497320616) (lf 66526963769429) (lf 3506535)) (node (lf 119307817394327) (lf 106115288719513) (lf 127558852821158) (lf 100066027552796)) (node (lf 319523) (lf 1035945575462789254) (lf 1675403389523623988) (lf 105565330604086))) (node (node (lf 13624254603) (lf 7315234829) (lf 1080978823225868432) (lf 3522871)) (node (lf 14161207443) (lf 8929043885775664726162) (lf 761939) (lf 3375481)) (node (lf 87421711769747) (lf 9150449853405433495704) (lf 136905372803273) (lf 105563719991326)) (node (lf 1482925) (lf 14027399305) (lf 1693419988130267192) (lf 1523813))) (node (node (lf 25840603766799) (lf 96768768688294) (lf 14832804051) (lf 3293509)) (node (lf 47830836387863) (lf 1098979476296319124) (lf 121510263619740) (lf 12483428368)) (node (lf 720662262378037388) (lf 12953518256) (lf 15168258218) (lf 1523875)) (node (lf 100617059360903) (lf 6241755149) (lf 3227907) (lf 13825065027))))) (node (node (node (node (node (lf 1138823) (lf 1982531) (lf 1138823) (lf 1138823)) (lf 8486285992611741450374) (lf 14832771277) (lf 3482023)) (node (lf 43433863536651) (lf 35737416622125) (lf 14564368533) (lf 3342663)) (node (lf 47830836371463) (lf 1396146674501828630) (lf 53332555800657) (lf 9664462864)) (node (lf 990879889489035404) (lf 614467) (lf 16175177901) (lf 13825761358))) (node (node (node (lf 10134610055) (lf 136353804124246) (lf 10134610055) (lf 10134610055)) (lf 12416589993) (lf 13893197967) (lf 3440927)) (node (lf 7600770206283894702214) (lf 106114751783057) (lf 14430134423) (lf 3440993)) (node (lf 118209782210711) (lf 66524279136297) (lf 2007269) (lf 117657945423896)) (node (lf 106113677910173) (lf 98531217785703672605851654) (lf 132506990543024) (lf 11677491246))) (node (node (node (lf 110512261177481) (lf 16242311280) (lf 110512261177481) (lf 110512261177481)) (lf 12550791339) (lf 132505178595533) (lf 3359023)) (node (lf 3422724115) (lf 1378130076700524562) (lf 103972048106303450790821912) (lf 3342701)) (node (lf 7969714099905612644488) (lf 106115288703129) (lf 66528037642343) (lf 10469769244)) (node (lf 1400995) (lf 4899528713) (lf 16443662517) (lf 12214640694))) (node (node (lf 13624369291) (lf 15906250925) (lf 133604958691475) (lf 3350935)) (node (lf 10182981059645553156114) (lf 3557187605) (lf 679963) (lf 3539321)) (node (lf 102815008776339) (lf 12550750362) (lf 8855486620552901755048) (lf 10604027934)) (node (lf 30239724216359) (lf 1663051) (lf 136905574121656) (lf 16644522104)))) (node (node (node (node (lf 1335435) (lf 13825253454) (lf 1335435) (lf 1335435)) (lf 3288670247) (lf 14832738445) (lf 3211529)) (node (lf 96216999387275) (lf 62126769446959) (lf 9003002018649834406036) (lf 3490127)) (node (lf 87421443301523) (lf 101717107957911) (lf 193520556769360) (lf 131951059927056)) (node (lf 157232243359758) (lf 696397) (lf 16175177901) (lf 1335392))) (node (node (node (lf 13355901063) (lf 16107044960) (lf 13355901063) (lf 13355901063)) (lf 15637881001) (lf 53331750412365) (lf 3178789)) (node (lf 44531361898505) (lf 132504104607917) (lf 53332287348821) (lf 3539297)) (node (lf 1253401) (lf 66524816023593) (lf 1612345848116297766) (lf 126454038577176)) (node (lf 88521223381137) (lf 127008023060679) (lf 134706483585203) (lf 11677769774))) (node (node (lf 1812062219) (lf 1417261) (lf 132505178595473) (lf 3522863)) (node (lf 5570453523) (lf 133603213615283) (lf 119311441666201) (lf 3457393)) (node (lf 7969822190145161560200) (lf 136902151184553) (lf 108807751488355205353373736) (lf 16241623068)) (node (lf 10773348927599370633250) (lf 7047028745) (lf 136905641074869) (lf 16241836086))) (node (node (lf 112710479093899) (lf 11142049619144025096206) (lf 1744981) (lf 3506497)) (node (lf 117110136316053) (lf 7852236853) (lf 6510321749) (lf 83572547584016)) (node (lf 837756402512576650) (lf 1423171020843745308) (lf 15906660523) (lf 16241639454)) (node (lf 88859811120682653817520134) (lf 13758980235) (lf 16376496348) (lf 12885688384)))) (node (node (node (node (lf 1543577607) (lf 16242032718) (lf 1543577607) (lf 1543577607)) (lf 3288670217) (lf 43435743043599) (lf 3490065)) (node (lf 113809185431687) (lf 62126769446953) (lf 1540279456911376406) (lf 3473751)) (node (lf 100615985504407) (lf 101167352037526) (lf 1089997568963535010) (lf 86871619387416)) (node (lf 10805829783) (lf 1876169) (lf 1657386792527921232) (lf 16107462768))) (node (node (node (lf 9740205152083120300038) (lf 16108003440) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 1342096881098178570) (lf 62128917192783) (lf 3309861)) (node (lf 114910844559501) (lf 132503030800529) (lf 53332287348761) (lf 3359079)) (node (lf 88520954929301) (lf 101717107974297) (lf 128108608413863) (lf 86871887822876)) (node (lf 725166411895472272) (lf 127008023044231) (lf 134156727763122) (lf 16241770542))) (node (node (lf 5033517067) (lf 7315267629) (lf 941365585509941392) (lf 3424567)) (node (lf 14161191059) (lf 133602945163411) (lf 1117012018962530504) (lf 3309941)) (node (lf 2080612379) (lf 9150449853405433594024) (lf 136904835915977) (lf 95668115193886)) (node (lf 1417385) (lf 13490512009) (lf 66528306077753) (lf 13825949774))) (node (node (lf 918828892453707914) (lf 1360112928808026126) (lf 6241820693) (lf 3195205)) (node (lf 17044108140563) (lf 16443154611) (lf 53332555702301) (lf 10939924496)) (node (lf 86322065875085) (lf 175926223011888) (lf 15839543466) (lf 12214255651)) (node (lf 100616656707719) (lf 6241755211) (lf 3162371) (lf 131954281152576)))) (node (node (node (node (lf 9597689991) (lf 15369683030) (lf 9597689991) (lf 9597689991)) (lf 11879653543) (lf 1504245711217672206) (lf 3424537)) (node (lf 113811198697611) (lf 132503030849709) (lf 119311441748119) (lf 3277145)) (node (lf 118209782161559) (lf 66524279136309) (lf 958565) (lf 12483493912)) (node (lf 10671546511) (lf 125358554317000) (lf 132507057856721) (lf 16644333688))) (node (node (node (lf 110511187370119) (lf 16644874360) (lf 110511187370119) (lf 110511187370119)) (lf 102815948431499) (lf 53331750395921) (lf 3309863)) (node (lf 7674638247921714299016) (lf 8855234388183685070992) (lf 53332287332377) (lf 3539303)) (node (lf 119307280490633) (lf 136902151184567) (lf 1044962122311188646) (lf 12483526684)) (node (lf 352291) (lf 1646665) (lf 16712114419) (lf 12214362166))) (node (node (lf 10403045515) (lf 11879686315) (lf 1728595) (lf 3211577)) (node (lf 12013756563) (lf 8929061900174174208146) (lf 6241804315) (lf 3424633)) (node (lf 87421711769739) (lf 9150449853405299277976) (lf 136905372803241) (lf 10603749406)) (node (lf 1876141) (lf 15638143177) (lf 1693419988130136120) (lf 1876154))) (node (node (lf 43432789811215) (lf 96768768688270) (lf 16443416787) (lf 3342661)) (node (lf 47832447000599) (lf 1499191) (lf 1761487) (lf 105562780467216)) (node (lf 8117288054694580748428) (lf 12953518240) (lf 1941613) (lf 12885426211)) (node (lf 127005875364007) (lf 14027432139) (lf 3293443) (lf 14362001475))))) (node (node (node (node (node (lf 1204359) (lf 16643981379) (lf 1204359) (lf 1204359)) (lf 8486322021408760414342) (lf 15906513101) (lf 3514795)) (node (lf 25840603750407) (lf 62125695688749) (lf 16443482325) (lf 3359055)) (node (lf 47832447049751) (lf 1396146674501730326) (lf 1585320401323098192) (lf 9664503824)) (node (lf 1302559) (lf 680003) (lf 1941709) (lf 14362001443))) (node (node (node (lf 11208351879) (lf 827488) (lf 11208351879) (lf 11208351879)) (lf 11879653513) (lf 13893165199) (lf 3473695)) (node (lf 7600842271574581174410) (lf 132504104607919) (lf 14430036119) (lf 3473761)) (node (lf 118209782145159) (lf 66524279136281) (lf 1892455) (lf 10201333784)) (node (lf 88521357598865) (lf 98531217821732469624815622) (lf 132506722107568) (lf 113261375242286))) (node (node (node (lf 900812294115631238) (lf 136355548954736) (lf 900812294115631238) (lf 900812294115631238)) (lf 11745452171) (lf 114912858316945) (lf 3440943)) (node (lf 5570207763) (lf 102816619602099) (lf 136903762043093) (lf 3285391)) (node (lf 7969822190145161576596) (lf 136902151184565) (lf 66527500755017) (lf 15369207836)) (node (lf 1466531) (lf 7047094345) (lf 134706483601589) (lf 15369420854))) (node (node (lf 13624500363) (lf 15906218125) (lf 133605092909203) (lf 3375425)) (node (lf 86321931657363) (lf 7852171315) (lf 614427) (lf 3187075)) (node (lf 102815008776331) (lf 102816283967642) (lf 9150634525732254580904) (lf 15369224222)) (node (lf 56628003282983) (lf 5302231115) (lf 136905573990584) (lf 12885450816)))) (node (node (node (node (lf 1335443) (lf 15369617486) (lf 1335443) (lf 1335443)) (lf 3825541159) (lf 15906480269) (lf 3326217)) (node (lf 113809185431691) (lf 62125695688721) (lf 1761367) (lf 3539279)) (node (lf 100615582834835) (lf 100617327796375) (lf 1859683) (lf 16241524752)) (node (lf 157232243326990) (lf 11953940565911115726914) (lf 132507057627309) (lf 1876131))) (node (node (node (lf 13356032135) (lf 1982560) (lf 13356032135) (lf 13356032135)) (lf 15637749897) (lf 62127843434573) (lf 3195173)) (node (lf 44533509398537) (lf 132503030833297) (lf 66526426882133) (lf 3162467)) (node (lf 48929945346057) (lf 66524816023577) (lf 1612345848116068390) (lf 131951596797976)) (node (lf 106113677893785) (lf 118210990497927) (lf 133605898215603) (lf 15369355310))) (node (node (lf 2885804043) (lf 4094009387) (lf 132505178579089) (lf 3309875)) (node (lf 10134659219) (lf 133602810945683) (lf 136903762043033) (lf 3482023)) (node (lf 1269787) (lf 136902151184537) (lf 136905372803303) (lf 136349911810076)) (node (lf 1384611) (lf 14027399367) (lf 16443416757) (lf 136351656640566))) (node (node (lf 95118293082253) (lf 1360113478899417126) (lf 5704933397) (lf 3522881)) (node (lf 954862087250813074) (lf 7852171285) (lf 6510321741) (lf 85771570872336)) (node (lf 1286173) (lf 1581121) (lf 15906463915) (lf 136350046027806)) (node (lf 100617059377319) (lf 13893197963) (lf 1999084) (lf 12885729344)))) (node (node (node (node (lf 4764803079) (lf 136353267253326) (lf 4764803079) (lf 4764803079)) (lf 3825541129) (lf 1504246261309063238) (lf 3522833)) (node (lf 96217938927759) (lf 62126769446929) (lf 1540278906820018198) (lf 3490135)) (node (lf 118208171548823) (lf 100617260679318) (lf 827491) (lf 10939990040)) (node (lf 10805829775) (lf 1745101) (lf 1657386792527921200) (lf 1982499))) (node (node (node (lf 9740205152083657170950) (lf 1982565) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 102816082665643) (lf 53331750412305) (lf 3326245)) (node (lf 114910844690577) (lf 132504104607889) (lf 66526426882121) (lf 3424615)) (node (lf 101715094462613) (lf 136901614297269) (lf 127008828350631) (lf 10940022812)) (node (lf 864779649745649808) (lf 963883583378350214) (lf 133605831098546) (lf 136351119769646))) (node (node (lf 10403029131) (lf 4094009357) (lf 1080978823360118928) (lf 3473719)) (node (lf 10403111059) (lf 133603213598867) (lf 977398781112287384) (lf 3342709)) (node (lf 2080595987) (lf 9150449853405433594008) (lf 136904835915945) (lf 100066161770526)) (node (lf 1482921) (lf 14564335817) (lf 66527500640313) (lf 14362820694))) (node (node (lf 1171471) (lf 97318524510375) (lf 7852433429) (lf 3227973)) (node (lf 17044108140551) (lf 16443187381) (lf 14832803997) (lf 95667175669776)) (node (lf 121506572230805) (lf 175926222979120) (lf 15839346858) (lf 12215148598)) (node (lf 127005875314855) (lf 5167996941) (lf 3187075) (lf 16241918016)))) (node (node (node (node (lf 10134560903) (lf 126458199326806) (lf 10134560903) (lf 10134560903)) (lf 12416524455) (lf 14027448523) (lf 3490073)) (node (lf 96217938911367) (lf 106114751783081) (lf 14564384967) (lf 3359067)) (node (lf 100615985488019) (lf 35737953558569) (lf 1876195) (lf 105563317338136)) (node (lf 720663361889681550) (lf 1630279) (lf 132507057856689) (lf 100067235512366))) (node (node (node (lf 110512261111943) (lf 131956831289446) (lf 110512261111943) (lf 110512261111943)) (lf 12550774955) (lf 62128917192777) (lf 3162411)) (node (lf 7674638256168252850316) (lf 8855301943827497320592) (lf 66526963769417) (lf 3342697)) (node (lf 101715631349897) (lf 101717107875993) (lf 127558852591782) (lf 105563585773596)) (node (lf 417827) (lf 5436416071) (lf 136905641320661) (lf 113261912113206))) (node (node (lf 11476787339) (lf 11611234445) (lf 5839167571) (lf 3309881)) (node (lf 14161240211) (lf 1482805) (lf 761931) (lf 3449251)) (node (lf 102815008792731) (lf 102816351084699) (lf 132506789159081) (lf 113260301500446)) (node (lf 1876149) (lf 14564270217) (lf 1693419987324829752) (lf 15436562534))) (node (node (lf 43433863553039) (lf 96768768655502) (lf 14295916693) (lf 3162439)) (node (lf 30238650327059) (lf 31339772796967) (lf 1761439) (lf 9664225296)) (node (lf 990879889489084564) (lf 12953452704) (lf 1639370194458083372) (lf 12886237248)) (node (lf 127005338427527) (lf 14832738507) (lf 3326211) (lf 786499))))) (node (node (node (node (node (lf 1335431) (lf 117661569302606) (lf 1335431) (lf 1335431)) (lf 8486322024707295297670) (lf 14027432077) (lf 3547567)) (node (lf 43432789794823) (lf 35737416622121) (lf 14832803989) (lf 3440975)) (node (lf 47832446984199) (lf 1396146124410372118) (lf 193520556802136) (lf 15369109520)) (node (lf 17044242358287) (lf 811075) (lf 1941677) (lf 14362632278))) (node (node (node (lf 13355835527) (lf 1876064) (lf 13355835527) (lf 13355835527)) (lf 15637815465) (lf 936862535504150670) (lf 3490079)) (node (lf 7600842271574581174406) (lf 132503030849681) (lf 972895731106496662) (lf 3490145)) (node (lf 6715326495144419672198) (lf 66524816023605) (lf 57731273252903) (lf 10201374744)) (node (lf 106113677910169) (lf 127007486189767) (lf 134706483716307) (lf 117659421818926))) (node (node (node (lf 900812294652502150) (lf 16644980856) (lf 900812294652502150) (lf 900812294652502150)) (lf 12550758539) (lf 132505178595529) (lf 3457327)) (node (lf 1812127763) (lf 100617462112403) (lf 119311441764505) (lf 3375473)) (node (lf 7969822186296669536392) (lf 136901614280857) (lf 66528037642313) (lf 126454307012636)) (node (lf 1859747) (lf 5436416009) (lf 16712114389) (lf 126456051843126))) (node (node (lf 9887797121271134789642) (lf 1433647) (lf 117661972979858) (lf 3440961)) (node (lf 99516339658901) (lf 4094107701) (lf 1558296054108602394) (lf 3219847)) (node (lf 711654513434574986) (lf 35738221977629) (lf 9150666052578913616040) (lf 126454441230366)) (node (lf 30239724199943) (lf 5302214667) (lf 136904768684216) (lf 113262583201856)))) (node (node (node (node (lf 89070240874630) (lf 126457662455886) (lf 89070240874630) (lf 89070240874630)) (lf 2751782921) (lf 8707854109071898132620) (lf 3293453)) (node (lf 87420906365063) (lf 62126769446957) (lf 1540279456911474758) (lf 3359063)) (node (lf 118207768879251) (lf 101167352135846) (lf 1594329250314862626) (lf 136349106503696)) (node (lf 1288046537603203086) (lf 1679561) (lf 15906480301) (lf 15436374118))) (node (node (node (lf 7305658333200028598407) (lf 16643981408) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8560118009301034123400) (lf 53331750412361) (lf 3227941)) (node (lf 10035389090457605750796) (lf 106114751733905) (lf 53332287348809) (lf 3309923)) (node (lf 10330573028832560988180) (lf 94300641405253634983526424) (lf 1612345298024710182) (lf 16241590296)) (node (lf 106113677893777) (lf 127007083520135) (lf 134156727894226) (lf 126455514972206))) (node (node (lf 2885902347) (lf 3020251149) (lf 132505178546321) (lf 3326259)) (node (lf 10403094675) (lf 102816619585683) (lf 136903762026649) (lf 3506545)) (node (lf 17044376608787) (lf 136901614182553) (lf 132506789404873) (lf 10603487262)) (node (lf 1417379) (lf 14564270279) (lf 9150688575524852891828) (lf 12886425664))) (node (node (lf 112710479126669) (lf 1360113478899417102) (lf 6241853525) (lf 3547567)) (node (lf 954862087519248530) (lf 12416622771) (lf 6510321693) (lf 86871082516496)) (node (lf 51131384569883) (lf 35738222010417) (lf 15235375275) (lf 11677319203)) (node (lf 96218610196615) (lf 113263389532298) (lf 1999068) (lf 15369502784)))) (node (node (node (node (lf 2617368583) (lf 14362083414) (lf 2617368583) (lf 2617368583)) (lf 7046897705) (lf 1504246261309063182) (lf 3178773)) (node (lf 113811198713999) (lf 106114751783085) (lf 14564384979) (lf 3539287)) (node (lf 100615582834823) (lf 1515577) (lf 860261) (lf 95667712540696)) (node (lf 10671579287) (lf 1876173) (lf 1657386792527724592) (lf 1982627))) (node (node (node (lf 84122371432583) (lf 1982693) (lf 84122371432583) (lf 84122371432583)) (lf 96218878664843) (lf 62127843434513) (lf 3162407)) (node (lf 6493974569610265067656) (lf 7084346957107568115856) (lf 66526426882073) (lf 3457383)) (node (lf 119307280507029) (lf 106115288719529) (lf 127558852821190) (lf 95667980976156)) (node (lf 864779649745617040) (lf 1035941177416278150) (lf 2007157) (lf 12483739702))) (node (node (lf 11476770955) (lf 7315365933) (lf 1080978823360086160) (lf 3506487)) (node (lf 12013723795) (lf 6863008549520194945170) (lf 1117012018828214424) (lf 3252619)) (node (lf 2080595979) (lf 9150418326558640242840) (lf 128108608430249) (lf 12483543070)) (node (lf 1876137) (lf 15638077641) (lf 1693419988130267224) (lf 1523808))) (node (node (lf 17043571204107) (lf 97318524477583) (lf 14564368595) (lf 3260741)) (node (lf 30238650343447) (lf 16443154581) (lf 14832738461) (lf 100065222246416)) (node (lf 121506840682645) (lf 106115288670369) (lf 129757540335786) (lf 1523747)) (node (lf 127004935774343) (lf 7315628109) (lf 3195139) (lf 136352327729216)))) (node (node (node (node (lf 11208302727) (lf 131955757547606) (lf 11208302727) (lf 11208302727)) (lf 11342766217) (lf 14027448519) (lf 3522841)) (node (lf 113811198697607) (lf 97318524493969) (lf 14564384919) (lf 3318163)) (node (lf 118209782145171) (lf 35737953558553) (lf 1908965) (lf 10201096216)) (node (lf 88521357631641) (lf 47834058006599) (lf 132506990739664) (lf 12483674158))) (node (node (node (lf 92919001391241) (lf 16242229350) (lf 92919001391241) (lf 92919001391241)) (lf 11611234443) (lf 53331750363153) (lf 3244331)) (node (lf 7674638256168252850312) (lf 8855301943827497287824) (lf 53332287234073) (lf 3244397)) (node (lf 119309428072601) (lf 136901614297257) (lf 127008761233574) (lf 113260167282716)) (node (lf 811043) (lf 5973286983) (lf 136905641320629) (lf 117659958689846))) (node (node (lf 13624270987) (lf 15906218155) (lf 5839151123) (lf 3277117)) (node (lf 14161436819) (lf 3825639475) (lf 761883) (lf 3473785)) (node (lf 102814874558611) (lf 12550815914) (lf 136904835670185) (lf 117658348077086)) (node (lf 1026919682631073954) (lf 15638012041) (lf 136905641238713) (lf 16107651184))) (node (node (lf 25840603750411) (lf 96218677297294) (lf 14832836821) (lf 3211591)) (node (lf 47830836371475) (lf 31339772698647) (lf 1695903) (lf 113259361976336)) (node (lf 990879889489084556) (lf 106115221553312) (lf 1974509) (lf 1335363)) (node (lf 127005875298439) (lf 15906480331) (lf 3350935) (lf 15435874371))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2126381828d0f51 0x1e8228cc5190af9 0x1bea425c28d052a 0x212e42586f50516) (w 0xe6a426c4330829 0x1ba4359484f87aa 0x214e374862090a3 0x215e0c488558cca)) (q (w 0x1ad442cc6dd0c89 0x20a42a1882e90b7 0x217e260872a90bb 0x1ba433248618a86) (w 0x20ac260872c90c7 0x3541b04865908a 0x19b6303866c90cf 0x217e420885f1051))) (q (q (w 0x189c1ba86050cd5 0x21ae0a6836090d3 0x199c436c6dd0db5 0x21c61ba85d910df) (w 0x21ce36d86dd0d91 0xf5426b48758b32 0x21e6288853690ef 0x190a43dc4cb0735)) (q (w 0x1b74351487d8dd2 0x2206285887f8db6 0x150c2eb48838bb6 0x221e42986a0910b) (w 0x1ba436c4889831a 0x223637486a09117 0x18ca447c8510db1 0xe340e586790d3e)))) (q (q (q (w 0x224e30186b69123 0xc5444ac21d0621 0x218e4318642912f 0x159a44cc88b0ca1) (w 0x1ba4363489b8442 0x227e3038628913b 0x15f433a86d70d7d 0x1aa4309457d871a)) (q (w 0x19d6121827e8c27 0xd8a35fc1e904d9 0x9bc0a688a18462 0x188432188a38316) (w 0x21d444248a58c12 0x21d62a182950882 0xc4a453c2d10621 0x15c2454c11703f2))) (q (q (w 0x21f436348ab8b4e 0x22be0a68362915b 0xdd2458c2d106bd 0x13bc3a448b38516) (w 0x191c3668624916b 0x22e60868310916f 0x1d0245dc4410a15 0x130439184ef033e)) (q (w 0x22f628585090962 0xdd428585d50b31 0x175633286a10d8e 0x22fe0e282d5001d) (w 0x80a460c3210601 0x1aca461c02d0756 0x231e2c988c5913a 0x23262ee88730b29))))) (q (q (q (q (w 0x232e13d805f0ae9 0x62a466c8b70315 0x191c301862510d6 0x234607b818c919f) (w 0x17b2469c2ef05ad 0x15fc2cf48d584be 0x236626685e691af 0x63246dc5bb0b65)) (q (w 0x77a42ac37310aa 0x1e1c00748dd8686 0x238635486a691bf 0x239628488e38cd6) (w 0x1a2a344c6cd0d11 0x1804329468b8d52 0x23a6443850891cf 0x3a34ec6e90d39))) (q (q (w 0x1e2c007477d8efa 0x1de63bc800e8f17 0x23ae2f8826306f9 0x21ea46ec34911b9) (w 0x238c1b9487b898e 0x191e301864691db 0x17b2477c66904e2 0x23ce29088f18a46)) (q (w 0x1826304864304e1 0x190e1cd878d001d 0x19943c6c6e90ca1 0x195a47bc30511eb) (w 0x189c18288f98c0a 0x148429185ea91f7 0x1a4636e869091fb 0x240624988ff8c46)))) (q (q (q (w 0x1b64481c6e90d1d 0x241e4738622920b 0x24262cc86070da1 0x23e631388f9060d) (w 0x9c2485c0d50251 0x1dd4007490d8c8a 0x181e303864a8eeb 0xdf2487c6910d0d)) (q (w 0xc844114911852e 0xc52489c7e90f7e 0x12c43e6491583f6 0x1a8248bc7c10f7e) (w 0x181431349199206 0x1fac190882e8c4f 0x1b9c316491b8f82 0x1422316c1cb0cb6))) (q (q (w 0x9ea302c6050d4e 0x1e1c0ef40a18142 0x19c41c6465b9036 0x70c0e2835e8f0f) (w 0x247447988dc923b 0x72c2ff863491bb 0x18d602d827e8bff 0xd7c06d8309001e)) (q (w 0x179248ec23506c6 0x96c1af491f8b76 0x148c2d8492186f2 0x1841af49238a3a) (w 0x21f4350492586c2 0x1424494c271124f 0x24b612182789257 0xde2497c2430ae9)))))) (q (q (q (q (q (w 0x16ec2d84931854a 0x24d628885729267 0x1a8449bc6e90d09 0x24ee35a852c9273) (w 0x189249ec5bb0bc1 0x250620c893f8d12 0x14f2300c6011275 0x1a4a49dc1f10aa2)) (q (w 0x216432949439126 0x2166155837c8ca7 0x14f24a2c9010319 0x7ec13f494783f6) (w 0x252e434818c9293 0xd8a316c62d065d 0x3a31ac2410c6a 0x5d4077494d8ee2))) (q (q (w 0x3a243c0cf090e 0xbc407747838f06 0x25460a98742929f 0x254e28e85230b5d) (w 0x255613888b70319 0x1692101c1c10405 0xf5c2b249578442 0xd7a4acc5a30b42)) (q (w 0x148c2f1495b858a 0xb3c188495d8a3e 0xf6c2d2495f821a 0x180c365496187aa) (w 0x2596031857492c7 0x259e3d384b10f69 0x25a61c8839508b1 0xd524b5c22306f9)))) (q (q (q (w 0xd5a1aac35903aa 0xdd21acc1d303b2 0x22b42ca496d8512 0x25c611182b692df) (w 0x25ce11882c106bd 0x9ca4bac2ef06c1 0x1b942f949778ca6 0x72c000862b12f3)) (q (w 0x25f62a085d892f7 0xdca4bfc48301dd 0x24c0c26f10c6 0x17722f9c5f50be6) (w 0x1cc22fac3051132 0x1e824c1c31f0642 0xe6a4c2c79d0642 0x7a41394987888e))) (q (q (w 0x262e19285da9313 0x144a4c6c1e90a5d 0x1952289c1c70a3a 0x18c2bc498f8c06) (w 0x15ec2b9499180c2 0xf5c22949938462 0x15e24cac5a10b46 0x23024cbc05d00be)) (q (w 0xdd24ccc37511ea 0xa342cc499b8642 0x15fc2b9499d8882 0x227644e8684933f) (w 0x180c33449a18b32 0x268e2db85ea8c07 0x9ea4d2c48509f1 0x180c36549a78486))))) (q (q (q (q (w 0x17ba365c3750c07 0x15fc2f549a98b6e 0x11662bf84589357 0x9ba4d6c3210eb1) (w 0x12042e7496f92de 0x26c647a8302935f 0xbcc2f749b386e2 0x26de27489a8936b)) (q (w 0x1ada4dcc21b04f5 0x16dc2f646b7931e 0xde24ddc57b131f 0x15ec2f849bd866e) (w 0x27062a7859e937f 0x17c2456c8ad04dd 0x150429449c3890a 0x271e07d8724938b))) (q (q (w 0x1fca4e4c5c70bdd 0xa2438549cb8b4a 0x99c14589cd8f62 0x273642589cc939f) (w 0x1ad24e8c3250fed 0x11fc1cd46b58dba 0x222e445868493a7 0x167c2d182270ac9)) (q (w 0x275e0e9835a93ab 0xaf24ecc4b70bb5 0xd9215ec2bf03a6 0x1adc18242bf8582) (w 0x8ac2b149db8a5a 0x17624eec5e10bca 0x22b42cb49df8b6e 0x192e484864a915b)))) (q (q (q (w 0x2426188821d0405 0x1c5400749e1862a 0x278e36485988e2b 0xe3400089790ce1) (w 0x7360e6800e92f3 0xdf41bd822306ad 0x279e28685b093cb 0xd924f4c2d10629)) (q (w 0x12042f549eb85a2 0x75c021839a93db 0x75e47685068087 0x1b3a476c1650f3d) (w 0xb441b049ef8d52 0x27ce24285ae93e3 0x17824fac4b30a0d 0x17924fbc55f0992))) (q (q (w 0x1bda4fcc5e10456 0x2ea4fdc79d00f2 0x1242205c4030816 0x22424fec18911fe) (w 0x221c283425984b2 0x622500c18913ff 0xb442da4a0381f2 0x281e1638310940b)) (q (w 0x28261f283e712f1 0x632505c5110b5d 0x173a506c303120e 0x1682507c2f30b56) (w 0x15342d24a118562 0x124c48c850a9427 0x285e0d6837a942b 0x286622f845d12f1))))))) (q (q (q (q (q (q (w 0x142a50dc2f306bd 0x22042ee4a1d910e 0x9fa440c5430982 0x27bc35349b99372) (w 0x288616885b0943f 0x288e179836305ad 0x288c0fa858703bd 0x14e42d785b505e6)) (q (w 0xed41c883d108ce 0x1e7a511c5110ae6 0x8841008a2593e2 0x14443b885370a7e) (w 0x16bc2e0839a944f 0x289c51184a10756 0x15e41f683eb00c6 0x2428887ad0ee2))) (q (q (w 0x91c2e282d69447 0x144451185af0b6a 0x1c5a2e2c0090ee2 0x3c407b84a7098e) (w 0x28a61238362944f 0x24e420a4a2b8f3e 0x15fc3d84a2d8a16 0x241c1814a2f8a86)) (q (w 0x77a518c189120f 0x27e44ee82ef0b06 0x138c2484a338bca 0x1ba4314868f0312) (w 0x18a635586a10cde 0x28de2858a35820a 0x1a9c2a189ef0b25 0x10a4225850b0f62)))) (q (q (q (w 0x1ea43d7808d084e 0x124447f818c93df 0x28cc2548a369473 0x1eb43b885bd0b66) (w 0x287650e8188946f 0x4143d48a3712ce 0x13ec3d384ff0ea6 0x13ec1dc84270852)) (q (w 0x16c0a685c50f3a 0x28cc2d94a379456 0x164a51dc5bd098a 0x1ec42a18a3d8866) (w 0x188437486c70afe 0x1ed4310c1890af6 0x1d4c3d48a271476 0x1ebc3d6877109fa))) (q (q (w 0x24040c44a278f4a 0x6142804901820a 0x28fc4768752947f 0x1ae4517852891db) (w 0x1e7451388ec945f 0x28dc1db8a2b029a 0x282c51d45c58b8a 0x28942e24a0b8b7a)) (q (w 0x7d42a88538944b 0x28ae2e085ae944f 0x10bc2854a378a22 0x16cc168879e9477) (w 0x290607884a70902 0x1882521c5c10b65 0x1ea427e87531482 0x28940a684fb0f4a))))) (q (q (q (q (w 0x13ec50587b5076e 0x28dc3d787ad0ee2 0x3e450e45c58b8a 0x28cc25484cf0e2e) (w 0x1eb43b885bd0b66 0x1162310c753029a 0x259c1ca857b13de 0x1ea421486210f6a)) (q (w 0x16c3d384ff084e 0x17141dc8a2511da 0x15a45154459946e 0x15ac1b2445988b2) (w 0x17163cf88bf0b6a 0x3c2e280db1485 0x17ba22cc77108b2 0x16f42d98a3308fe))) (q (q (w 0xd7a2e2c7ad0ee2 0x281416886218ad6 0x7cc19e831291db 0x23b6476879e93df) (w 0x141a505c4e90bdd 0x17045058a25946a 0x1ea44b388ed0f3a 0x13ec27f87a70ea6)) (q (w 0x141c50f85929467 0x282c2a18433146b 0x15ec2bf85c10f62 0x2fc0d580729483) (w 0x160c0ef82b30176 0x10cc21a87b10dea 0x282c16585090852 0x51a37ac7ad0ee2)))) (q (q (q (w 0x1bd416b88d301d6 0x143451786a90d4e 0x9c2e085af0b66 0x464253839d0042) (w 0x290425484c10e2e 0xe543b887a911da 0x1e9422c80050006 0x19ee33d838c88b3)) (q (w 0x29043d246f58856 0x11643d487b512ce 0x1ebc2e287b51466 0x46c38b4459946e) (w 0x141c44686508b8b 0x223621485088ca3 0x1782463c8c70a51 0x3ec50a48d38b36))) (q (q (w 0x150c21988c691db 0x1a563548694945f 0x164a519c247117d 0x150c442887390e6) (w 0x1962520c7af0f62 0x10cc52046598cde 0xac41bc4a418f62 0x291621985969487)) (q (w 0x291e27d83b9084d 0x80a524c4a90a0d 0x292e18783110052 0xe6a526c2d10f39) (w 0x1eb422c8a4f8b0a 0x2946082818888b3 0xe3435686e50ce1 0x19e434f86d28ce3)))))) (q (q (q (q (q (w 0x17ba356c38d0b72 0x16141cd847b08f2 0x14a222cc4590f5a 0x88c1894a538a86) (w 0x1a8c348849094ab 0x29660fa853894af 0x296e29c802d0769 0x226c29f4a5d8a6e)) (q (w 0x15342f0489b8a6e 0x29862dd85ec94bf 0x16ec2f54a6388b2 0x8c41f1857494cb) (w 0x29a6110856294cf 0x29ae24989190a09 0x16ba536c6790719 0x278a537c5b70a1a))) (q (q (w 0x13a42f549e384a6 0x221427489a294e3 0x268e35086d90a0a 0x29ce2f685a906bd) (w 0x12e42bec2530af9 0x268c2c98599097a 0x150c3d587a30d8e 0x29d643f85d69347)) (q (w 0x17b427485b70a0a 0x1ebc21985430be2 0x91c2ba4a778f62 0x464087800f07d6) (w 0x143c294839d094e 0xe3433c869f0d5e 0x130425e84b90e2e 0x1e8c3cf8a770952)))) (q (q (q (w 0x150c3d587710ede 0x10cc4d186e90d66 0x1e943d783f10f62 0xfae3da84fb0f52) (w 0x1a8c2f884e90a0d 0x16dc2eb86db0dba 0x1ebc4b385430bda 0x1ea41f587b50f62)) (q (w 0x11643d6839b14c6 0x105c49c850887d7 0xd04453467980f6 0x1b6e26e84168d67) (w 0x117450447718a12 0x123c2a2801908be 0x1a3c294852f082a 0x1aa437486b90d0a))) (q (q (w 0x141453586a70d42 0x100c2f846858742 0xe6c22c8a6313aa 0x122a1f5c3eb0f5a) (w 0x1941f7448b81d2 0x1ec2347c5730ae2 0x1712353c7af14a6 0x17163d08985065a)) (q (w 0x1dbc3d18a710d09 0x17042f646e98f56 0x10621f5c45907d6 0xe8442649858d16) (w 0x28de51b83ea94c7 0xe6c538c3fd0be1 0x14442b887ad146e 0x167a1f5c3eb08b2))))) (q (q (q (q (w 0x7842954a378a9a 0x29e603d818a94ef 0xc3a53dc31f06e9 0x62a53ec3110052) (w 0x17924a0c07b1282 0x3444a74a7f8676 0xb6e0e282da929f 0x81a100c1c10401)) (q (w 0x148c2e742078382 0xb660e282d88b9f 0x812124c1c30491 0x71416b42058382) (w 0x158628f856085af 0x159a2b1c51f0ac5 0x147c2b245678a3e 0x27361b689cc8acb))) (q (q (w 0x283a4d7c523135d 0x7044614a0f8a46 0x16e628d85b89187 0x8ca1d2c3810749) (w 0x145c2a542338376 0xb0e0de82c28a97 0xe8a0f5c1b903d5 0x6fc28743a38702)) (q (w 0x143e08b89ee837f 0x28624f7c3831411 0x73c48e4a09870a 0x23b625988ec923b) (w 0x2342c4b10d09 0x17f400045fb8bf6 0x17de2fb80008bfb 0x72a000c5f90001)))) (q (q (q (w 0x18bc0e545f98c56 0x18be31881ca8c57 0xe320e5c6330395 0x19dc1c646318ce6) (w 0x186e36e861a871b 0x1872308c6cd0c21 0x19bc30a461d8d52 0x187e337861e8c2b)) (q (w 0x18da319c6e50cf9 0x1b9431e46378dca 0x17de37385f68c7b 0x1a02318c6e70c61) (w 0x1b5c000466f8dae 0x18ae36b862a8003 0xe32317c6c50c5d 0x1a7c307438d8d8a))) (q (q (w 0x17ee34f85fa8c1f 0x1832339c69f14d9 0x198c327460d8cc6 0x17f633185fc8c9f) (w 0x3a0e0c1c1001d 0x71c00741d183a2 0x70e0e1800e838f 0x3a0e2c1c5001d)) (q (w 0x1dfc00741cf839e 0x19de3a8800e8cc7 0x3a33ec78f001d 0x1e4c00746818f2e) (w 0x1aa639a800e8d3f 0x3a362c79b001d 0x1c0ef400f8de6 0x2e00581de800f)))))))) (q (q (q (q (q (q (q (w 0x6fa006c00d03bd 0x283a0dfc515070e 0x1844b241df88f6 0x12d425686728a2b) (w 0x12d601383b6895b 0x1b3600580070389 0xd8236bc4090b45 0x17ec32646dd81ba)) (q (w 0x176c48284908c9b 0x1b9e43685dc8dcb 0x27ca379c15314a1 0x11ec2da473588f2) (w 0x24fc0c547518b62 0x48408e81c68eff 0x1e4e4b185968f1f 0x119a3cbc0d908cd))) (q (q (w 0x21bc2ee479b81be 0x150449fc375120b 0x25962d1859f0502 0x2c00680071299) (w 0x283e1188a1a93e7 0x1ec21b877f082d 0x279e16089e68eff 0x2866169811d0621)) (q (w 0x2532536c1051295 0x3ec3724a818766 0x164c44e84148dcb 0x2a162c185a29507) (w 0x2a1e0bf80b306f9 0x1eba544c1890ea5 0xc5c1bc4a8b9136 0x3ec2484a8d8502)))) (q (q (q (w 0x2a4601281c0951f 0x28e2372c3250dc9 0x1a3a51cc4b701f2 0x26a42ed4a938afe) (w 0xe741d08a8a952b 0x7d40224a8b8f5a 0xa042cc4a97828e 0x177418b85d306fe)) (q (w 0x1b642eb86c70db2 0xdd430185988ba7 0x2a6e1fe85709533 0x1ebc4ea84290dd1) (w 0x1eb428685110b4e 0x1ba61f584590f6a 0x26aa4f9c7ad13e5 0x14442d389d50806))) (q (q (w 0x2a7e27485f0953b 0xe843d785111515 0x2a861f5845b091e 0x14441238a811135) (w 0x119422c87ad126a 0x170c4f94a8187d6 0x27542cf89ab0aa2 0x15cc1fd83fd047a)) (q (w 0x11643d6868f0ae2 0x15040f085389547 0x2a9e4708504954b 0x2aa627a84f70735) (w 0x54c39b8aab8be2 0x118424547378f5a 0x11fc4f6448b8b82 0xeac2a7853693db))))) (q (q (q (q (w 0x2ab615a837c8a9f 0x153a557c38f0d1d 0xf342cf4ab18a22 0xf5c2d04ab387a2) (w 0xb241884ab58b46 0x2ae62888570956f 0x2aee2ee82e90b71 0x2af62e084610b5d)) (q (w 0x52255dcabb0bad 0xeac29e4abf8082 0x2b0e2e185b09583 0x100405c4ac58592) (w 0x3c408a8a88958f 0x16641fb857c822b 0x105a2bec5430b26 0xf4429c4a8987c6))) (q (q (w 0x295c2834ac98a7e 0x2b2e2bf85f094af 0x235a566c4330f62 0x10a42cf49c5938a) (w 0x15fc45589aa959f 0x2b4634287ae9157 0x1412374c6e91545 0x1a8c20a8ad389ba)) (q (w 0x123c34986910d12 0x14342888ad095ab 0x1e8c3d5868f153e 0x288a568c4110ede) (w 0x27cc0fb894d1466 0x16d456482cb05aa 0x231a511c3eb0a22 0x29041d0854314de)))) (q (q (q (w 0x161c3d88a230f5e 0x2b34568857b0afe 0x2a8a463c3eb071e 0x15fc4d585a7155e) (w 0x37c561800c9447 0xe4434784670b0e 0x21e45458557071e 0xe741d087af0a22)) (q (w 0x288c3d8843315aa 0x10443d688c708b6 0x1e7c4b387a70f6a 0xff434748c78f66) (w 0x17b2511c5111572 0x574520c3610b52 0xe3c1c884f90d1e 0x10442bf86e914df))) (q (q (w 0x1ebc1d785368dd3 0x15042a18a330ad6 0x57451a836306c2 0xe4453784f90af6) (w 0x1a844818aa1071e 0x1ba43d884330a0a 0x1ecc46384e90a02 0x10443d389670f3e)) (q (w 0x235c3d846e98f6a 0xe2c55d48c78866 0x17fc36186d50a32 0x1774129821105d2) (w 0x258c4368599110a 0x141451a86a50d46 0x23a40c442118a86 0xf541ed88d684a7)))))) (q (q (q (q (q (w 0x1dbc3d5821085d3 0xe2e3d887af0866 0x1b24369886d1575 0x13b4275857d0ce6) (w 0x19c22bec5430422 0x28bc54181bf07ca 0x26fc361c4330a86 0x1ad44f146c9873a)) (q (w 0x17c228cc6a70a32 0xb2c2d846a788b2 0x161c4f988858b86 0xeac43c868f0aae) (w 0x4524f1c38f0a22 0x227c470850909be 0x15ec2c986d10d9e 0x45626087170be2))) (q (q (w 0x1d40df8a77005d 0x137433984170d5e 0x1424428893709da 0xeec3d187ab0076) (w 0x282c2d5835e8077 0xec4a682470a12 0x164c36386cf11c2 0x10cc3d9879f0af6)) (q (w 0x17ac2d3868e945f 0xe3c2538465145e 0x1e7c3d989e30f5e 0x8744f94a2f8822) (w 0x28ba537c9e90622 0x130438b81150d92 0x150c2be84a90972 0x1a9c1dd89e30f5e)))) (q (q (q (w 0x1eac56587b10866 0x1ed4208876f0f46 0x45637487b30f3e 0x2a8c2308a9d0735) (w 0xeee2bf87ad07d6 0x15f634785a70bd9 0x91c2d3c16106c5 0x1b040df85188d4f)) (q (w 0xfc436186730d5e 0xe6c2a184bd0972 0x2a0423087af0716 0x1e8c3d587ad07d6) (w 0x10cc3d9879f0f6a 0x104c273438b8f62 0x268c429869d0316 0xe6c3d7843307e2))) (q (q (w 0x116c2308a230f62 0x11641dd838b0e6e 0x1ed420887ad07d6 0x45427487b30f3e) (w 0xe2e37484fd0ea6 0x17141ddc66506e9 0x157450888530f42 0x8f40a689f30312)) (q (w 0x16a4078857506c2 0x129c14083ef0b86 0x2ad434786a70bda 0x1ed42bf8ab305d2) (w 0x43c4a64413871e 0x39407044e78232 0xeb44a688bf02be 0x130438b84e7094e))))) (q (q (q (q (w 0x1ec421982110952 0x1ed43b787ab0826 0x1ebc27e875309d2 0x104437487b313c6) (w 0xe441c784f90d4e 0x3863cf81150716 0x1b3c38b88e10075 0x164c25c84c10d8e)) (q (w 0x1ec421985430422 0x25342be857b0afe 0x38423284a10946 0x278c27c87af0d4e) (w 0x13a41c5838f0722 0x1ba43cf87b3022a 0x1ed4208876f0f56 0xfbc00484668077))) (q (q (w 0x4561d0848e81c3 0xd8a108c0df0db9 0xb44187438b847a 0x139e18b88a68827) (w 0x5240a580cd01dd 0xee01d87a88a33 0x165a2bec2b506fd 0xcec1bc45c5913a)) (q (w 0x14dc01682008d3b 0x15641cd46c18a72 0x1324262839a8d87 0x1b262a985368993) (w 0x1ba629b83cf14b9 0x1cde26884cf0735 0x1dbe23f8403109d 0x179a3d5c5870be1)))) (q (q (q (w 0x17242f7484f869a 0xd8c06d82d8913b 0xc524d1c35f114f 0x10a450949e3859e) (w 0x11ec29984a69423 0x46c2f385e50626 0xcd42f24a2f8682 0x2a0e16283609503)) (q (w 0x2a2e2aa833f0bcd 0x156c2d082230bcd 0x150446b4a9d8afe 0x2a8e07d879c9543) (w 0x1eaa557c58f0be1 0x10a44634acd89d2 0x1ba424c83ea918f 0x126643c8511079e))) (q (q (w 0xd7a540c5bf1501 0x288c5324ad1847a 0x142222cc55308b2 0x3dc0c44ad7943e) (w 0x2b6e470850a95b3 0x16ca56ec4030735 0x17b256fc5bf0596 0x1eb42648ae18b0a)) (q (w 0x1eb63d9803b0b76 0x1a4c28688930a51 0xe8406f848f0b62 0x1ebc22d847708ce) (w 0x15041ed845907d6 0x1e9c2dd84a90822 0x1c5c1688aa288b3 0x116c1f585b309a2))))))) (q (q (q (q (q (q (w 0x2b543cf84d914d6 0x231c3d783a10952 0x1ea420884590932 0x1e9c3d9803b0b76) (w 0x19c40df43eb8f5a 0x15ec56b859288b3 0x17842a087a914c2 0xfac3d484330b76)) (q (w 0x17b21f5c03b0f66 0x15fc2f644998b16 0x1ecc3d6c5bb0ce3 0x282c1f587b10076) (w 0xee01d87b30b76 0xfae2d7879b0b61 0xe6a3cdc2270ac5 0x97c12447af87d2))) (q (q (w 0x231e2e3839a8f63 0x168a551c5870bd9 0x2a3a56ac583055a 0x27241cd4a8f8966) (w 0xac01081469393 0x287c2cb43b98772 0x141a571c50915af 0x18c433f487f90fe)) (q (w 0x2b961c884f88cff 0x632573c14d0315 0x10a45504ae9820a 0x2bae0d7837a9543) (w 0x261a576c3fd13a5 0x27b41cd44438886 0x134a174c57f05d2 0x168a4c3c38f072a)))) (q (q (q (w 0x68c1be49ed8556 0x2bc616a836495df 0x1ace3ce86b30e2d 0x2932579c6730da5) (w 0x116c27185b314a2 0x3e43594a4d8f3e 0x293424880f1020a 0x1aac44f85bb0f3e)) (q (w 0x1ace28386a11206 0x1e7407884e70bb5 0x293452881890b6e 0x1d4c27d87a709c6) (w 0xec3d2879f09fe 0xccc56889f289cf 0xb444f48311043a 0x41407c879d0e2e))) (q (q (w 0x1e7c273849101e2 0x240c43686b30f6a 0x1aac35086a3113e 0x13fc3a987a70a0e) (w 0xec3d284fb0f66 0xd1c55189f289cf 0x16ec38b85e513f2 0x139c25489670966)) (q (w 0xec3d284fb0f4e 0x142a273c7a90f66 0x142a359c593143e 0xec429e47178962) (w 0x15fc54f47b583fe 0x14dc1ed889a949b 0x29d653a850a95eb 0x179a57bc5890be1))))) (q (q (q (q (w 0x1b2257cc555069e 0x86c10046c9874e 0x170c1688a6e95f7 0x3c40828a0b0f3a) (w 0x136426f89fd0f3e 0x13ec27f87a70ea6 0x1e9427387b3159a 0x16ec505479f8076)) (q (w 0x282c27d89669417 0x1ea43cf84e70f66 0x166201dc03b0f4a 0x110445d84e7943e) (w 0x259e45f83608f3f 0x2832537c5c90bc9 0x170c2f74afd81ee 0x2c062e185ec95ff))) (q (q (w 0x22ea581c2630bd9 0x16c256bc44115ae 0x15042cc4b058a22 0xa406c81c0960f) (w 0x2c2e12285749613 0x1422586c32d0f99 0x90c1b24b0f8d56 0x2c4e28885789623)) (q (w 0xd923cec9a70f39 0x218c1374b15848e 0x2c5e25c889090c7 0x17ea58cc097134d) (w 0x1dd258dc15502ae 0x2c763e2800d0016 0x2bea58fc32b0bfd 0x2c7257dc02504ee)))) (q (q (q (w 0x11dc2d74b1d800e 0x24413e44818902 0x2c8e12183629643 0x9ea592c5110901) (w 0x11dc2334b278536 0x26e4102827e9653 0x251607c89449657 0x1e5a596c1f10a71)) (q (w 0xb2c1af447788ee 0x15cc1ff83ee965f 0x24e420b4b318af2 0x2aee5798aba9273) (w 0xdfa579c7c51639 0xdea58ec2af0692 0xaa41be4b338686 0x2cde16a8360966b))) (q (q (w 0x24fe1458543127d 0x2ce60bf80cf0305 0x81259dc2630be1 0x2343ba4b3d8442) (w 0xf6c1cd4b3f8126 0x2d062888b250dd2 0x2d0e16585bf0b61 0x9e25a2c1a906fd)) (q (w 0x36c1af4b4783e2 0x54c0c54b4986c6 0xb9436985b89697 0x2d360f082708da7) (w 0xbcc16c4b4f8c0e 0x2d4e2bd859696a3 0x17d25aac8c50a55 0x14dc29f854103c2)))))) (q (q (q (q (q (w 0x74c14d895896af 0x2d6e303826e96b3 0x114a325c64b04e1 0x23dc1ba4b5d87f6) (w 0x2d7e06b81c491ef 0x16d42d782f305ad 0x25ee126897a96c3 0x9fa5b1c1fb0625)) (q (w 0x23da5b2c1c30382 0x88410048f7863e 0x1c0a100c5370a7e 0xa2c144882b0896) (w 0x2da61d5820096cf 0x15c25b5c3b30a7d 0x14ba3d8c5790f62 0x102427c4b6d873a))) (q (q (w 0x2dc62f785ed16df 0x9b25b9c95d1075 0xbcc2f64b758c0e 0x29ee1458a7a96ef) (w 0x14fa5bcc2ab06f1 0x237a5bdc025004e 0x2d7a5bec121023a 0x2dfe189830f0242)) (q (w 0x20b25c0c1e91051 0x18e40f54b838b66 0x16ec51046398bee 0x2b8426483ea970b) (w 0x29825c3c4810b76 0x1b325c3cb870a42 0x1784177851f1546 0x37c5c385e513f2)))) (q (q (q (w 0x2e1e2dd85b10b5e 0xffe2b983ff0af1 0x1bba4b7c28b12dd 0x1bfa5c4c07d0112) (w 0x2e2e5c4875d00f2 0x16625c6c3a10831 0x10cc3594b8f886e 0x2e065c087c08d67)) (q (w 0x24e621989390a15 0x178a5c8c1050921 0x160c2b94b938446 0xc1da82008b07) (w 0x4145064b9587de 0x2e662198416972f 0x1654219828b0fcd 0x18043434b9b8b26))) (q (q (w 0x1d62300c3a114c6 0x21325cec7e70112 0x15cc1f1857b0b8a 0x1fd22e2c4330af2) (w 0x1a025cfc70d0546 0x2e8641b800b000e 0x2e8254fc57b153d 0x1b325d1c29d052e)) (q (w 0x1de25d2c29d052e 0x2e9e3ed800b000e 0x1c0e181c104f1 0x16c5484ba98016) (w 0x2e9a548c27b04f2 0x2d245484ba7801a 0x2ea60068ba89757 0x8d45d5cbab06c5))))) (q (q (q (q (w 0x1c0058676975b 0x2ebe3b2800d0eca 0x2ec62f684850b9d 0x343be4bb38be2) (w 0x2ed63f780070016 0x2ede0fc81170629 0x9f411b809d0385 0x1faa11bc29b04f2)) (q (w 0x2ee627e87e90962 0xed25ddc87f0bb5 0x144429f4bbd9592 0x1fc41d087e8977f) (w 0x2f0e28885389783 0x9e25e2c5bb05b1 0x1eaa5e3c223043a 0x14aa5d8c5871762))) (q (q (w 0x11e42334bc990a2 0x13f42f785b31797 0x270e4e185ce979b 0x17aa5e7c8d504be) (w 0xe5c1cc852109f2 0x162c5ac4bd18a46 0x2f4e2c3857296b3 0x8d41b14bd58472)) (q (w 0x2f66177835e97af 0x2f6e21a84411021 0x1f5c0b281630f15 0x1d34260871097bb) (w 0x2f86220888097bf 0x2f8e3eb84ef0e75 0x16825f2c937082d 0x27bc20b4be78afe)))) (q (q (q (w 0x2fa611d836293df 0x2c0a5f5c56b0bd9 0x101c0394b038b76 0x502203c0b7017e) (w 0xe44bfc14912fe 0x42c0ce4bed8222 0x90c5984bef82c6 0x2fce121857897e3)) (q (w 0x2f1a535c4b314d5 0x3742d94bf58486 0x130456b4bf7966e 0x2dec0fe827c97f3) (w 0x2c860f78b2097f7 0x1f413782310ae9 0x166c2284bfd8ea6 0x9f21ebc40507ae))) (q (q (w 0x2d7c2cdc0230052 0x3006189830f17ff 0x235456ec48515b9 0x29a2601c25f0be2) (w 0x29a62f185e507b6 0x115a602c5c70bc9 0x114a22ac455071e 0x1841b04457872a)) (q (w 0x9e2603c2f31436 0x1422604c25f04c6 0x150c2ca4c0b8866 0x2eba607c28b181b) (w 0x144a608c2ad0566 0x1040a14c138b52 0x123c4878414982b 0x26fe4df8596921f))))))))) (q (q (q (q (q (q (q (q (w 0x305e28586a512c6 0x17c260cc40309f1 0x168256ec5ed15ba 0x2a245fe4c1b8a9a) (w 0x1aac3508607126e 0xa6c3a98b8b0a12 0x1d743b084290502 0x2ad422786ef088e)) (q (w 0x2b742c585f109d2 0x17b2544c7650b16 0x30762bf8bfd8b92 0x1d9454e876f11ad) (w 0xd2c1bc4c1f8ab6 0x2ebc60f8aca9843 0x113c1cd4c1f983a 0x30961ed85669847))) (q (q (w 0x309e1ed83cf10f1 0x30a61f485851571 0xfb42bc8a330ead 0x14443a884630cee) (w 0xe9c614839b1456 0x28ae28887650762 0x15b4614ca230be1 0xa2c2e2456d9456)) (q (w 0x1d4c1bc87610eb2 0x2ebc10e821b03e2 0xbcc2bf85870ed2 0x2b2407085af0b6a) (w 0x1d741ce83910756 0x15b41ff85731456 0x2af41da40e18a22 0x3841cd83ef0006)))) (q (q (q (w 0x14443b2856d07fe 0x144455e40e19456 0x38455c8765149e 0x10c42168aba8adb) (w 0x240c4b186d90b26 0x1c4c25b848f0d26 0x8ac22d847d028e 0x17043b485670b5e)) (q (w 0x293c2358b250afe 0xed42a080210056 0x1d942b6875f14ba 0xe7428887630eb6) (w 0x15ec3b68a2b0eba 0x2ea010c0e11572 0x9cc1368b8b0502 0x106421a8760885b))) (q (q (w 0x10c605d86ef1712 0x86c5d78ac50d81 0x10b4324868b0862 0x265c12280570ea6) (w 0x2ae412f875d073a 0xf3407085790462 0x78451583d307a2 0x15e28880211592)) (q (w 0x51c38984b70dc9 0x16d422d8b0901a6 0x7c43aa87b105aa 0x170c5d7821d03ea) (w 0x14442bc8ab904be 0x15c33b83eb0b6e 0xebc1e98ac90ebe 0x841c883cf0756))))) (q (q (q (q (w 0x86288876d01c2 0x8402bc511170d 0x8045628bae8043 0x8840018245047e) (w 0x8443c85110a7e 0x19dc0fe824881a7 0x16bc2d880df0596 0x144429f81d90b86)) (q (w 0x1d5a069c0d30042 0x8840698baf047a 0x8443c85110a7e 0x38654485a281a7) (w 0x170c2d882cb0ead 0x14fc1108587175e 0x34c2b9802110f2 0x18c0b540218a22))) (q (q (w 0x12c42f3876c81a7 0xcec18743af8952 0xf4619d85e6879f 0xf4e25884b70e49) (w 0xf4c39884b3105d 0x205c2608722885b 0x16ac06f82da8863 0x10c4411446b85e6)) (q (w 0x12cc416442d885a 0xa5c1bc44318e5e 0x15b602e827888fb 0xc4c18780d705b5) (w 0x1b9612288ca8b8b 0x1c22b6c56d04f9 0x17c402a87b1881a 0x105a465c17d0306)))) (q (q (q (w 0x2e2c21a826f14ce 0x1d4e3a986ef0eba 0x28ae15882ab175d 0x299e3b380210ed5) (w 0x2a26113822104f9 0xe6428f84d50bc1 0xdea1ccc3930a46 0x13a44df4abb869a)) (q (w 0xac41558af29613 0x30ae2c285f09713 0x52a2e5c5cb0735 0x1fc2fe4c2d81ce) (w 0xd1c6164c2f8cf6 0x4443ba4c2d8e6e 0xe5426a4c318216 0x126c23b4c33871e))) (q (q (w 0x48e0918b7c88ef 0x2c7224dc1ad1665 0x6b455d4b1d8362 0x2df60898c309577) (w 0x2d62366c00d0d99 0x8e45934b5983b6 0x122e263848a9863 0x29a2263c1d91761)) (q (w 0x7545f64a6992ba 0x2fb60ee8c2c9763 0x29a517c4c5145d 0x122a052c0a50006) (w 0xb545fb40a789ea 0x2ec60028bb08917 0x1062543c1af150d 0x2fde1d0843500fa)))))) (q (q (q (q (q (w 0x2e9a616c35906f1 0x15fc3e44c358fb6 0x21e42888a5a986f 0x1684202845294b7) (w 0x14cc59e44058b4a 0xcc41bc4453805a 0x1bb421a873e9873 0x14b61d0852c9877)) (q (w 0x2f9a61ec11d140d 0x1ac40df4c3f8456 0x310e1fd83ee9883 0xe5c622c5210d1d) (w 0x27ca623c51d072f 0x16824f9c3370662 0x178a624c51f0a42 0x16ec5344c4b8b76))) (q (q (w 0x29a60fd8a68989b 0x313e08e82d30629 0x159a534ca690625 0x1d822b3c5391592) (w 0x1cd41f54c518866 0x15c4032824898a7 0x96c1244c558ae6 0x19649a8ab900ca)) (q (w 0xc4a62bc1a306f5 0x10dc4044a7794ee 0x150c4234c598e06 0x345b24c5b907e) (w 0x2c00686c498bb 0x318641d8c5f800e 0x2eaa5decbbd0a7d 0x21fc2ee4c638486)))) (q (q (q (w 0x3862c580e090ff 0x1ca632c0d502cd 0x15fc5d94c67881a 0x26f615889bc98d3) (w 0x1682635c11b0621 0x170460c4c6d8ad6 0x263c4414c198b46 0x84411d816698df)) (q (w 0xb442d9836106be 0x8ee2c585f08423 0x31c62c589c30931 0x71a639c25f06bd) (w 0x1474003800b001a 0x31de16286cc98eb 0x197a63cc00d0381 0xa741bc462f8c5e))) (q (q (w 0xd8c03181668cbf 0x286c2f24c7b9692 0x31fe2a185d898fb 0x53e0a8814f0bf9) (w 0x144a0a8c2a704f5 0x24413f4c819292 0xaa41578c769907 0x321e0158312990b)) (q (w 0xb4420980290621 0x7cc63b83109913 0x141c3b04c8b8052 0x8f445884c6991b) (w 0x940118312991f 0xea61d484269923 0xc3a649c28d0ddd 0x7d463b4c9583f6))))) (q (q (q (q (w 0x2ef264bc3110626 0x86c1bc4c9983ea 0x292652485e69937 0xc9425b80fb0be9) (w 0x2f645e38c748beb 0xcd419f8c74993b 0x32861a885e4993f 0x1ca4005800d0e29)) (q (w 0x224238ac729000e 0x95410a83c90956 0xdd4285850907f2 0x1a8405780b106e6) (w 0x189442986110cca 0xcf40f68312842b 0xf2611a8b4884ab 0xfe600680070385))) (q (q (w 0x3400580070f05 0x7a43de4611901a 0x2b742d14891901e 0x216e42d82709947) (w 0xde42f6859d0bc5 0x329e2a686c0994b 0x1c654c1c3133d 0x32ae63a800d0016)) (q (w 0x290c65285230b92 0xe6a652c3790556 0x31d46544cad889a 0x32a665283450696) (w 0xd1465488f1000d 0x32a62bf8ca50696 0x15fc65488f10015 0x32a665283450696)))) (q (q (q (w 0x15fc65488f10019 0x23c6652834b068a 0x1c8a654c07d1025 0x2f9a657c10501ee) (w 0xaac65285ed0bbe 0x276a2efc57f11e2 0x13bc3c548f183d2 0x2c00680070d52)) (q (w 0x34003878a93b7 0x1540384cb18016 0x1efa038c18302fa 0x5f6657871901f2) (w 0x32c2657c00b001d 0x249c1374cb1904e 0x2e860068ba0924f 0x1e4659c1e912a9))) (q (q (w 0x1be43ee875701ee 0x7a44204cb58e36 0x112c2d24cb78f9a 0x302c04488889973) (w 0x32ee044841a9113 0x25ea65ec1050609 0x32fe138826d009a 0x303a660c1a906f9)) (q (w 0x279a365c28b0d96 0x1764460852b0b6e 0x279e43688e70d6a 0x22c25e9c23d17a5) (w 0x1adc2954cc3847a 0x331618f83708d6f 0x20b2663cc8b0625 0x219c0e04cc98b86))))))) (q (q (q (q (q (q (w 0xc3c1888029180e 0x2022665c2f305ea 0x2244aa4ccd8112 0xa2403c894a999f) (w 0x193e32786d499a3 0x1b56291851f0bc1 0x212e4e7884b0fe5 0xae24e7c2230571)) (q (w 0x334e05e80b9044a 0x9e266ac2a306f9 0x1842184c35f0612 0x174a66bc347069e) (w 0x174e2a181e90c12 0x29ea304c2d10b65 0x5424d8c31f1362 0x90c3f14151812a))) (q (q (w 0x275e0ec89d694f7 0x33662bf82b50b45 0x302266dc8530311 0x98c05e4c0983f6) (w 0x4440ce426584ca 0x1e43af4cdd813a 0x116621c845899bf 0x196a026c04d0465)) (q (w 0x9c2670c299053e 0x28ea026c26d009a 0x5c0f54a3b897a 0x159a00bc26d04de) (w 0x17fa671c5391512 0xa1614283230636 0xe6a18dc15f06c1 0x18dc00b43239592)))) (q (q (q (w 0x7a429540178bf2 0x339607881888c6f 0x2ef2673c24504f5 0x7e413e4ce996f6) (w 0x15342f14ceb813e 0xa8414d865a99db 0x33c61f4857499df 0xa545c74cf38b02)) (q (w 0x42c0ac819c99eb 0x16d43a884668217 0x1d4610d820482b3 0xdf267bc07504f9) (w 0x78413c4cf9835a 0x33f61e683b499f7 0x24c267fc1010be5 0x23941ba4d0185de))) (q (q (w 0x17c455a8aa89a07 0x109429f4d058b16 0x2a7c284442584fa 0x19ac4b188e10b2e) (w 0x16dc4be4a9f8cd2 0xf7c1ec85a492fb 0x341e220881687b3 0x2c162a18b051039)) (q (w 0x19ea684c5111591 0x9459e4d0b8972 0x34362c28736967b 0x196a687c5bb0bdd) (w 0xbd42f74d11869e 0x345621988809a27 0x201a651cab51945 0x161c5304d1789fe))))) (q (q (q (q (w 0x346e226868e9a33 0x14ac29783c10a95 0x152e2a08cb88783 0x32e268ec2ff0319) (w 0x61c1834cb9856a 0x3f467f418784e6 0x1abc0df852a99ff 0x1af40df83c09a3f)) (q (w 0x63a1e0c5ff0d62 0x12f428246b199fe 0x348666087008d7b 0x348e042807f0bf5) (w 0x109a06fc0df05ad 0x3496124805d0a62 0xc8a693c57f0b45 0x1d7a191c5110b82))) (q (q (w 0x22dc1374d2982fa 0x17742db8b049a57 0x2ef2582c8210bb6 0x1a642614d2d8a22) (w 0x98c2ba46318c62 0x1634361469984b6 0x308a2c6c5a30b4a 0x308e2c686c3889a)) (q (w 0x196a5a6cb4d0625 0x2f2697c2b3055a 0x15b45ff4d3180da 0x2ffe0fd8b63061e) (w 0x1e5a699c2f50bd9 0x170c2d9831108f2 0x15b460047978592 0x34d655a8adc9803)))) (q (q (q (w 0x247c62583db0f35 0x343c1ed8aa88f37 0x296269bc91f1896 0x14445624a598456) (w 0x270622789c09a73 0x196a191c5850645 0xab41598d3b8b86 0x27064e08aaa9a7b)) (q (w 0xd042a984d10bcd 0x2aae11585a08aa7 0x6340f080f10625 0x2e409d81829a7f) (w 0x350619087c88277 0x51a326c64d0585 0x1ec40c04d43803e 0x266e144899a8f63))) (q (q (w 0x1aac30388a104dd 0x142c21a875c9a8b 0x19ac42988e115d2 0x1e45364d478cca) (w 0x9aa536c2890642 0xd8c189823103c2 0x62c0c6814d01e2 0x169a135c607113e)) (q (w 0x96c1b145a78482 0x2c0e083149a93 0x352e63b800d000e 0x20526a6c25d0301) (w 0x141c28484b1086a 0x168c63380ba9a9f 0x9ca633c44b0126 0xd8a6a8c18d116e)))))) (q (q (q (q (q (w 0x1e44aa4d5384be 0xe041c284949aab 0x9a413e803a9aaf 0x9a6140807503c2) (w 0x19360de80c90c99 0x19ea6accd2b15d1 0x356e25784ab0876 0xa4618e829106e9)) (q (w 0x241e082890714a1 0xdaa6a6cd4d06c5 0x19fc1d1462f8c5e 0x357626c89fc8cff) (w 0x356614480791ab1 0x21526afc09b1371 0xe844c64d6180f2 0x359606e8b289ac7))) (q (q (w 0x179422d84a914ad 0x320a52bc5bf15be 0x16b45c34c838486 0xe6c2af85e69acf) (w 0x12bc2178a149ad3 0x2f5c3d0439f873e 0xd3c5cb8bb500f2 0x35ae3dc8317068e)) (q (w 0x35826b6c09f04fd 0x45c3c54d618512 0x257c1b0831102c2 0x12c44ff86f29adf) (w 0x1bb26b8c8450e92 0x35ce3798ae900f2 0x27ec28388871695 0x1c3a443c9170e72)))) (q (q (q (w 0x27ee6a785070962 0x1c5e3a68c3b0e2d 0x2f6c37f84330e15 0x28060a98a0097b7) (w 0xd826a7c43b12f1 0xf6c26a4d7582e2 0x35de2f285e308fe 0x112c2ad82b30b49)) (q (w 0x35ee14c827a9af3 0x2440e24d7d846a 0x360647188bc9aff 0x2c364c18b0d0e31) (w 0x260e4c189d10e39 0x12340be80fb0e25 0x160e11e858293a3 0x9f26c1c0890319))) (q (q (w 0x9f26c2c29f03da 0xfe252ac1ed14aa 0x343c16c43f98016 0x361e0af8171113a) (w 0x1c340f489cd1aa9 0x247c41f855b0f96 0x1b341a78af90bce 0x17926aac03b047a)) (q (w 0x1da26c4c5c9068e 0x19b445987c9120e 0x2ec21485090d56 0x4f4366849904c6) (w 0x1544fc84e9062e 0x343c48f8a61011a 0xb640da81670b76 0x53406d8d8711e6))))) (q (q (q (q (w 0x362e6c482c109fe 0x1b341a7891f0f95 0x36246aa8105047a 0x2407287b09aab) (w 0x343c2f882d904be 0xd3c2af83ae9b1b 0x363e11e86cc875f 0x36346aa8aa9075e)) (q (w 0x36240d588f306c6 0x35c0a343af8952 0x247c2e382d9129e 0x362401f834f13f2) (w 0x23cc6c783629b23 0x365648f87f49b27 0xebc3ac86fb1ad6 0xb0427f81ab1b0e))) (q (q (w 0xc5c48343af8952 0xb643ac87b9123e 0x364c0a680db1b16 0xec1d781b51b22) (w 0x12a46c482c109fe 0x35ae02b87ca875f 0x1dac6c9c5bb16e1 0xe746b589011b2f)) (q (w 0x1cdc2228a47084e 0x13442678003011a 0x59c47981b518f6 0xd7406d8d871b16) (w 0x3552523c4ff029a 0xfaa6aac36311e6 0x2aa46c64d8b8b76 0x3664554889c9b33)))) (q (q (q (w 0xd8c6aa8d9989a2 0x1b326aac1ab11e6 0x8f46c8cd891b22 0x1bcc3e54d9b91e6) (w 0x141c355889f0e96 0x1cdc2c285f109d2 0xd8c6cd84cf1b26 0x1b546c84d9d91e6)) (q (w 0x1cdc2c28cf09b23 0x13bc3a54cf192ba 0x35546ce81b49b3f 0x13fc01d83af148e) (w 0x179c2af8d8e9aab 0x1aac336896d062e 0x36342748aa90a0e 0x36641b1803b1b12))) (q (q (w 0x1d940d583630dde 0x133c6cb4d8f89fe 0x6d41b18d9b1b2f 0xec5238d551b1e) (w 0x1fd2523c3af09fe 0x214c35085071416 0x6ac37d807915d2 0x1bcc27789fe9aab)) (q (w 0x1ee46aa873d13ff 0xec1d78a470eb2 0x8c46ac43af89fe 0x6ac6c383630e06) (w 0x247c4164a478f82 0x133c6c9882c9aab 0x254448383171aaa 0x1d843f587c1148e)))))))) (q (q (q (q (q (q (q (w 0x13fc01d82c1075e 0x291e2af839a875f 0x161439b834f1ad1 0x17bc12f85c707f2) (w 0xd7c479889d0be2 0xd3c0a34d559aea 0x8f41fc4d59807e 0x3540678d591ad3)) (q (w 0xd841af892502ce 0x1b546c484ff1b1f 0x31d26cdc4a91b33 0x2c0b34d9d93f2) (w 0x1ebc2b84da1801a 0x368e07781468f5f 0x363e36a8d891b1d 0x1aac44f8a510f95))) (q (q (w 0x16142f884e90a0e 0x133c39b8d93105a 0xd840a688f31b32 0x36646cb8d8e9b33) (w 0x13fc0da8d9b09fe 0x1eaa1d7c3af1aaa 0x363e11e836302e2 0x143c6cbc6a70d01)) (q (w 0x257c4ae8d8f18ee 0x363e1d7834105a2 0x70a6ccc2d11059 0x369653e835f124a) (w 0xebc1a0895f1b1e 0x161c63d85749b1f 0x1eba6d3c4ff047a 0x2a2c2af8513149e)))) (q (q (q (w 0x25746d38c771b53 0x17942e385e705a2 0x36a26d5c3410952 0x171c2f382d112ba) (w 0x31da6d4c3410bca 0xd044ae8da91b4e 0x144c68687ae9b53 0x1344168895d192e)) (q (w 0x369c1a08da9099e 0xebc6c78da90272 0xebc1a0895f1b4a 0x2bde57b839a875f) (w 0x179c2e385591552 0x34dc4104d8f8bca 0x21f4332896d062e 0x361c1b1823104de))) (q (q (w 0x369603c82891036 0x36946d4c2d11041 0x369601d81ab0e02 0x364a6d6ccff0f0d) (w 0x36be48f8d93899e 0x16526d8c4fb1042 0x369c6c84db38c06 0x186209fcdb1027e)) (q (w 0x4fa084c1090bee 0x1d7c6d281b51b52 0x13ec1d787e909fe 0x7a45e486a0827f) (w 0x12a42a0881d0a0e 0x247c62580570a1a 0x1efc01d88211266 0x196a30cc4fb09de))))) (q (q (q (q (w 0x18641a3834f15a2 0x13ec40b8d550e82 0x355649288de8c33 0x18641a0895f14fa) (w 0x4fe27d83af027e 0x241c18184df0ca1 0xebe08284b10642 0x18bc323824d04dd)) (q (w 0x2ba418e83190c4a 0xa2403c8d61172e 0xebc41c87990e1e 0xe9c43c4619820a) (w 0x15042a18aa90f8e 0xe9e220879f182e 0x167c11e822707f1 0x2aa4221899f156a))) (q (q (w 0x17b42f885c10b52 0xb2c1d387c90afe 0x245c3e687cb0512 0xec27d86190dee) (w 0xe9e479816d0582 0x117421d843f0cfd 0x124c28581e703d2 0x1a4435083070922)) (q (w 0x2ba4311885311ce 0x1ee42588079020a 0x1fb43f287f70df6 0xb0401d8411074e) (w 0x176c4db8506874f 0x19ac43688e108bb 0xc844cd86518cce 0x1d543b686ef0962)))) (q (q (q (w 0x4fc0d583a70eb2 0x2c4a1d3c4ff0076 0x14fc21083b11466 0xc1c0f08cb70a22) (w 0x1d34379862311ce 0xb0408283af108e 0xc9c1b481ca8cff 0x22cc4dbc3730656)) (q (w 0xacc3664b978516 0x1f242258d27055a 0x348c3e582cb172e 0x227c5a5818901fe) (w 0x54c28386ab0cda 0x245c3e6873909de 0x1f143e187730f76 0x27fa33fc4fb0cfe))) (q (q (w 0x1cf43dc8da58962 0x19fe33f8da98fee 0x1774140854b0ed1 0x19b443683751166) (w 0x13bc28386ab0d46 0x1db439984b10642 0x6d433f87590eaa 0x4fc27f803b074e)) (q (w 0x36d618b896c874f 0x36de144866d04d6 0x1c2a6dcc57f1089 0x143c0034dbb8afe) (w 0x23cc6cb84c71b7b 0x37061f685749b7f 0x144c44f8ce5192d 0xfb428385790d56)))))) (q (q (q (q (q (w 0x1a042778153048e 0xcf42878ce58e96 0x12c416784c718ee 0x2ecc29082d1108e) (w 0xb146df82d1058a 0x4fc1d382d1059e 0x13fc1d382d10ed6 0x1c3456b8842874f)) (q (w 0x5642bd88470962 0x57c2bf856b1096 0x35d42f8836106be 0xec27d8dbf8356) (w 0x371622589649b87 0x1d243e484ef1ae1 0x108400282009ae3 0x13ec2888ab902b2))) (q (q (w 0x37266b887689b8f 0x29442ed82e50c99 0x199c03f885310da 0xa2c459894b0cca) (w 0x17fa6e5c321020a 0xc7418c867b06d2 0xa2c459843906e6 0x14ac28688849b9b)) (q (w 0xacc4208cb718c2 0x349c6e38541055a 0x37346e48db911ae 0x10a428384af0956) (w 0x94c35a86650d42 0x13bc0a9862310a6 0x1d3442381050de6 0x20e43cc87cd0eda)))) (q (q (q (w 0x373e01d84ff100a 0x2144818d571b95 0x22cc4a58665075e 0x41419084b10516) (w 0xebc2bf8dc8875f 0x3fc6918b969b97 0x15fc5a581890f92 0x141c355866d113e)) (q (w 0x1eec39c84ef02a6 0x12c46e587c30ee6 0x37141d787489b97 0x3746258832113fe) (w 0x349c6e28281136d 0x348c5cb8dc90896 0x227c5a5818901fe 0x54c28386ab0cda))) (q (q (w 0x1dcc3dd873909de 0x13fc6e58dd10f86 0x152c6e44dcb8962 0xdd445985dd0502) (w 0x1aac351866d10da 0x1ccc19084ef0a0e 0x373c2588dcb0eaa 0x1d622a5c03b09fe)) (q (w 0x370c0da854b1b52 0x36a61d3813f09fe 0x370e19e83331a95 0xea6e0c2471b81) (w 0x15ac2da4dbf9b7e 0xd7c492816701ba 0x211c6e4c4ff06c2 0x373e66585ec9b97))))) (q (q (q (q (w 0x59c1fc833d12bd 0x13fc1b0835f1986 0x372c6e788471b82 0x370c1884dcb9076) (w 0x28062778a009b87 0x374650089250d51 0x4346e889250ced 0x31cc6e180f1022e)) (q (w 0x374625884ff0a42 0x370c08b810d0d51 0x13a45dd46a98e8a 0x17b42f887458b6e) (w 0x148c51088369ba7 0x28040788dc30a3a 0x12c46e08da70d52 0x45c08681cc9443))) (q (q (w 0x369c6e18baf1bab 0x28843b28dcf1b82 0x36fc27f8dcb1ba2 0x4fc27d83a71b52) (w 0xa045b38d26874f 0x199445983751056 0x6ac3a186f310a6 0x246c0828cd10e06)) (q (w 0x32c2510c7eb0f82 0x17c412f833d0666 0x36646ba835f1ade 0x434492878a96cf) (w 0x209c6398dc3022e 0x370c6ea8cb09adf 0x35bc6e78dc11b4e 0x1d845108b671b32)))) (q (q (q (w 0x13fc01d83a7104e 0x12f46a743a7827e 0x141c28481570972 0x3f442988e10316) (w 0x3344332866b0202 0x25e2510c0791336 0x62c2ed8157097a 0x17bc429886d0b6e)) (q (w 0x13b4275810101fa 0x3344332866709d2 0x1c0403c899b1442 0x205c3c288190ff6) (w 0x16526a7c75f0fd2 0x1e344b188c1154a 0x207433286690a22 0x207c14586cb1166))) (q (q (w 0x25e2365c57b0afe 0x3f425c84bd0872 0x624283850900fe 0x19ac42988e11696) (w 0x54c27788b30cca 0x207c6978c66954b 0x370445f8011154a 0xb2c366803f0d96)) (q (w 0x206c40c87fb0582 0x1d0427f875f0f0a 0x336a008cda709f6 0x22cc55286650202) (w 0x13e45654aa582a6 0x112c4ea838f0722 0x37246e38aa5103e 0x6ac3a088210022))))))) (q (q (q (q (q (q (w 0x1fec3df89131a9e 0x1fa43c2881b1032 0xe9c40b875f1046 0x13ec27f803b027e) (w 0x31cc6658dbc8023 0x17c42f7815f11be 0xb446ba8361124a 0xe9c40d81b51042)) (q (w 0x4fe00884fb09fe 0x13ec08b810d1aa9 0x1d4467827291bf 0x8c412d84f90816) (w 0x7842f888b10b82 0x27a46398211027a 0xb4446f8dc30622 0x4409f81ab1042))) (q (q (w 0xec1d3881b0ebe 0xd82008c4fb09fe 0x97c453413f9b1a 0xacc2d0421183b2) (w 0x20dc5d043a78ab6 0x31d41fc8572914f 0x2e862198c1691bf 0x442804c678516)) (q (w 0x27e2697c48d19b7 0x16ec16586cd1a1a 0x1f43864d4f8a42 0x3556368860704de) (w 0x35546b7c5971085 0x15fc5ed884b1026 0xec2bd83630462 0x14226c6cd531a9e)))) (q (q (q (w 0x13a41188927924e 0x1aaa6d4c5f106c6 0x141c0f08b7596ea 0x28dc254853d1096) (w 0x15c42898af90aaa 0xe3c20183fd076a 0x13a4242823109f2 0x17c42f683630d9a)) (q (w 0x12345fe803b11e6 0xe2c53082d9000a 0x349a6c6cd8d17fa 0x36341b04dbd8852) (w 0x6940c8819f0022 0x353c2f64d8d9a5e 0xe2c1b0882d0b76 0x363669781911b1a))) (q (q (w 0x96c2e38d350b19 0x16366a983630932 0x1bfc4088a9f1335 0x34d65ed87bd102a) (w 0x1c5e4fd84ef0e2d 0xdd42cb8d411b71 0x1aac352866d12c6 0x15fc5ed884b0e2e)) (q (w 0x1bda4fdc03b0af6 0x36a403e870f0642 0x1c5c355866d06ea 0xec5ed884b1a6a) (w 0x154452e4d3593f6 0x16a41c7840313aa 0xbcc2e784f90d9a 0xd842f885ed090a))))) (q (q (q (q (w 0x12344fd8d3511e6 0x221411083f893f7 0x144429f85790a6e 0x1fd43f883e3073a) (w 0x24dc5fb84170832 0x1c5c21a807d0d42 0x27ec3f787e70df6 0x2e524fdc03b0716)) (q (w 0x144458983ff1592 0x8c40f081e91052 0x21f41378271105a 0x25b4144807d0cca) (w 0x20243e0891b0e06 0x6440d289fb0fd6 0x12340088501033e 0x18924fdcd8d0076))) (q (q (w 0x2a7c45947938f26 0x29125cac28b0866 0x7041874a458516 0x3506003800b1a6b) (w 0xd044ae8117198d 0x36362468500998f 0x2f6c4258b750a15 0x179c25484d1080a)) (q (w 0xd0401d821b0442 0x2dd42844dbf83c2 0x13a42c68bdb1096 0x36fc63b8d530be2) (w 0x257401d83630462 0xb4441681e10682 0x64c0d283110626 0x441a08d2f0322)))) (q (q (q (w 0x291434f4b7593f6 0xec4258d55048e 0x34be5d9857b0462 0x10141c889611b45) (w 0x87c10d82211a5e 0x354c40986cd1916 0x257c47983631766 0xc4c18882c505a2)) (q (w 0xb446a98bb29917 0x34be47983610d9a 0x322c6aac2d10fe9 0xccc6974c8b8622) (w 0x322c6cc4da3867a 0x64c0d28da30622 0x44280819f0322 0x27ee5ba89fb091a))) (q (q (w 0x302a5bac1d31a5d 0x28f2645ca45143e 0x3ba50fcc0b143e 0x302a6ccc0cf0912) (w 0x15e26dfc43309ce 0x2d2463d82d90b52 0xa2c6df4dc786be 0x372e244894e9b93)) (q (w 0xec5ed884b124d 0x375621a88e4924f 0x1d226ebc05b02cd 0x238c4594dd982a6) (w 0x212c68148e39816 0x9c2681c03b17b6 0x181c44f896d1a3a 0x129a68ec2890cda)))))) (q (q (q (q (q (w 0xd1c6884ddb876e 0x28861908a209a23 0x1aac1b1889f15cd 0x2f6c49385090462) (w 0xd9c2158b16924f 0x13bc6a28508962f 0x14040cf81910e82 0x1c0421a807d0512)) (q (w 0x27ec00887e9100e 0x1eb44094d458076 0x204458489269bbb 0x34743688ddd17b6) (w 0x1ef43f386ff0512 0xec27e8b8b0eba 0x10d468e8b0e9613 0x1c346dd8a60961f))) (q (q (w 0x18ba6eec591161e 0x377e173824d041a 0x25b41b9826f04e2 0x1424355866d0c0e) (w 0x1dcc37b84350512 0x37744934de18f86 0x9343174ddd8076 0xdcc13783191bc7)) (q (w 0x19b4303896d0522 0x10d414485090d56 0x37743a787630dde 0xa4601d8b8b1bc2) (w 0x5342c68a9d1769 0x1424355889f0316 0x1d6437d8927086a 0xec5c586d50522)))) (q (q (q (w 0x1a6c41a838c8b1b 0xfcc23783bf0986 0x105c20c850b0706 0x10d468e868d0d56) (w 0x4fe09f8362871b 0x16141a78a4711b1 0x361c639835f07f2 0x17bc2f885c7027e)) (q (w 0x5b4584858d09d2 0x13f46c486d5036a 0x4fe0088d45099a 0x214c261c4df0315) (w 0x1bfc510899b0cca 0x20543fc87811016 0x2e2c3ae87bd0fce 0x235c4be85ec8b1b))) (q (q (w 0x1b8c28484291b76 0x101234dc5910d56 0x341436685511582 0x23040f081e90e12) (w 0x18bc1b082dd05c2 0xa041418287029a 0x19641ba83710316 0xc8434d866d113e)) (q (w 0x2c3c37887050e1e 0x1016479816d1bc2 0x24dc0c584e5082d 0x142435586a1113e) (w 0x249c20286fb086a 0x37544cd44058076 0x1d643aa876d0dde 0x14042c68b8b080a))))) (q (q (q (q (w 0x1a3436d44058076 0x10d436dcd1d0d37 0xc845ca8dba948f 0x13a42f88a470e1e) (w 0x1b445228c36948f 0xc9c6f14ac18af6 0xdcc137832b1613 0x30de336860712da)) (q (w 0x1bdc3e682891582 0x17c452387c30ee6 0x227c2614a4789d2 0x1bec21a84c38d36) (w 0x19b434d4a47948e 0x1db4377899b086a 0x101452387590eaa 0x6d45c5816d0b1a))) (q (q (w 0x36044cd44058076 0x1efc3808823086a 0x101427e87e9100e 0xec4fd8011027e) (w 0x10163d6882c827f 0x15d42c6c34f1ad1 0x15041f1857b0bce 0x316467a84170b2e)) (q (w 0x1a3436884051056 0x202403e88271a3a 0x13346c487030512 0x1f043f5803b0022) (w 0x4fc40b84fd0ec2 0x2294332440593f6 0x1014417899b114b 0x13f403e82890ec2)))) (q (q (q (w 0x1fac40487c10e06 0x27ec008813f102e 0x181c65f413f8076 0x1aac07e810105fe) (w 0x101621985091112 0x17c40c5857b0f25 0xdcc20284e902de 0x2e5454f8319063a)) (q (w 0x5be14584330112 0x161c11e8dc70bd9 0x43c0678d58948f 0xd7c1b0816707f2) (w 0x13346c48d91124a 0x168c22684f8819f 0x2f4452380ce9583 0xd92067c4cd1b12))) (q (q (w 0x140267ac3f91b42 0x33e0d281ab019e 0x342a452c8a506e9 0x141c0a78d058856) (w 0x23840c58a3b0a12 0x342e332866b10a6 0x13c627984f10cf5 0x13ce2848d050a0d)) (q (w 0xacc682c44d1a4d 0x121452388df09f2 0x15fc2f885ed0b86 0x6ac0d28bd11026) (w 0x1cfc1908aa51022 0x20543fc87811016 0x20243ae87bd0fce 0x1d326a2c1a50356)))))))))) (q (q (w 0x201441c879902de 0x17526accb950642 0x1ce43e68b4b10a6 0x224219828b1ab2) (w 0x142458b85068bab 0xa0c14383711476 0x214c45286650d42 0x21140c584ef0642)) (w 0x20046ec87911062 0x2c5e04487490f92 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(8,7637816840460224962713),(11,411078048925814595148352666896638757109794),(16,133606166216734),(29,1425454),(33,954875282531164297),(38,11143175519600959127590),(43,16712098023),(50,8966180596340978229422),(56,66498447125093785481150608),(80,932341891634380959),(82,927837191354318991),(83,1094492921246490777),(103,75263233171842231142916241),(105,914332989542064274),(111,950361788171845811),(112,1085464278830661662),(132,1744450650320982378149293051691014),(133,5903674262249740066958),(138,12618036865563303231567),(145,824246153117778006),(157,4462667441650463633521269512716428),(159,58035339243536568257028240),(167,123615100178952994481725446),(168,1085463728873529489),(172,1094498968627724434),(183,153824247165800842963950089448514107203613),(190,963870386016215063),(195,6288294709540321106910483858055195),(223,2900067),(224,91819019944070),(225,94018043199622),(226,98416089710726),(227,124804368777350),(229,14905419600110310195234),(230,92918531571846),(231,95117554827398),(232,99515601338502),(235,3579082729848245289008),(239,136355885244595),(245,10847144912192706764806),(256,8523413684433464967302),(257,1035923583082487942),(258,1035927981128999046),(259,1035927981531652230),(264,8929291587603662266541),(266,3200293065054567012813739536248985118822244366),(281,163830185680906),(283,8892118868581690892434),(285,16175038637),(292,837765199746654346),(297,3579082725447916797974),(298,824254950418882710),(300,18112759891526742782501742838389424141),(306,8744693534779314937998),(308,3288653839),(309,1072112598092432306224916324366),(322,8295805143538884275084386078416930),(328,22746916469085557510240034492688365737154678628380),(350,1080969475564880016),(351,102815746965555),(353,168228769128466),(363,837769598330101906),(364,1089971177462849682),(365,1089973376486105234),(372,132506453745868),(388,6899915550115562381482),(397,102816283861139),(401,9039999101134763229350),(426,1116998273120780440),(428,1116994424628682904),(453,12550774938),(454,22106550441386830860477188796066662829544502861838),(459,15369781454),(460,136904567341208),(463,436896997912944662),(465,12027736546106405347334),(466,12027736550504451858438),(467,1121528814205477009),(468,7674777890850203615367),(471,299615645240526339004827033631),(476,569517707961641409315949715604),(477,226503757856816),(480,59485386977857125842259524010826317858),(484,102816082665619),(487,1121502422369714342),(488,1121523865061171383),(489,83571004612695),(491,130307765969102),(492,132504641470601),(501,1099011914909532372),(508,1026919682631098536),(511,15168282794),(514,692762822216592724345311550559632388326242950513718214687),(515,435806883542358030672054009992),(517,8154384215269987958920),(521,1094477526137757862),(530,8523413689380864647334),(534,136353804386393),(536,133051108237399),(545,1085492868750647503),(553,128106460790951),(554,131955422773392),(555,959381633421082768),(556,279804675676878529799840661570),(558,13873536877025380991032),(565,134704335896755),(571,14564352151),(574,106115221545133),(576,133605831155925),(579,121508115734677),(581,134156727574675),(588,16376537261),(589,106115020071065),(598,122408203798455938494070850),(602,1035941177416278159),(609,418878751112421390),(611,16644980909),(612,1121521666105204940),(627,1589832797848731696),(632,123314123386407213708361757),(633,8276094664651234269741028645339202),(647,100616656593031),(649,16242229475),(650,15838961803),(652,534854176828936409132123234440),(662,13208337187767973437478),(677,337594505553223150314660386708110262853697),(679,1085494518957662409),(681,1121523314298642585),(688,1117024664621465768),(689,1080992019110232232),(690,1117020816129196200),(691,9150666051479267508390),(694,96768768655499),(702,1085473625417711761),(705,132506319282349),(710,75264044828583124905844889),(717,96768768532615),(723,102816082534539),(732,204517015191604),(738,8929061902373466046630),(741,9187582055974079889589),(743,1117027414004367540),(745,262724574277331559735000732670159384600590),(746,5030488239032190509582776699052063),(751,16712081601),(761,14351864145614343323654),(762,4464580488031405129753),(763,14499438098204019736582),(764,14315123789751604543522),(765,14942159955973048975366),(766,15089733908562725388294),(767,15089887040847405711394),(768,279805884750272098667825020966),(769,3023169),(770,235851754471504),(771,3547439),(772,1099011913835569335),(774,3350793),(775,3318029),(776,927840490828922958),(777,3514641),(778,3547409),(780,41208988776501982056823913840547979292),(781,3449113),(782,3514649),(783,3547417),(784,130307363135666),(787,3514655),(788,1589819052812132374),(789,14647165183078376472610),(790,2434136757675242939008448914014232),(791,30225396227354094496661532),(792,2434136767347830231678982132613144),(793,3187015),(794,102816082608267),(795,13208337187768711438383),(796,2068969203979630533421375311396870),(798,3186987),(801,7822338331537795268742),(803,3481903),(805,34155991687194967395319822),(806,2435204432949642608646),(807,3055923),(808,1445722007349690424),(809,2548015),(812,3547447),(813,963869287847886934),(815,106115221545129),(817,80273610948675),(822,3547457),(823,3252551),(824,1999089),(825,14942313105852063088706),(826,102816082608270),(827,711649014735487006),(828,29319845686895725909368849),(829,15052993570294320398402),(830,1035908187906162790),(831,2765574190322872966696320038387398907890360351),(832,133050705985670),(834,164713781428663573040849641862955673337890),(836,3481935),(837,3514703),(839,129757540368588),(840,3449175),(842,3514711),(844,13557440685),(845,1945606171684102158),(846,136902151168176),(847,1080944184179867760),(851,12550643851),(852,463044889616795187245699121180),(854,35364769950886800243834932),(856,7890565457472276351061643988418570),(857,4169450606599229603919),(858,3449191),(859,1400676665629884454),(862,12987052816778924785737),(863,11142297321521979711530),(864,8560329705972183711912),(865,1085492868750647441),(866,1116972981198831736),(868,1121523315976560841),(869,40380107832917795078662460587769217071),(870,1026919683100868776),(873,222109201236019),(874,16711983320),(875,1085489020191482032),(877,1886462187424574272113406780776462),(878,116011027546259),(882,129754184671371),(883,1896081970556502072),(884,8560329705974532849870),(889,1288077325875011613),(890,1010189298781407367250928271426),(906,810742502202212376),(907,106394622638975222121504855),(922,133605831188693),(923,1121521666105114777),(930,9039899958162292932664),(936,1035927981732978822),(937,55501394696090505140790205554872418334),(951,125359158403281),(952,12988012083498749386766),(954,819735405792378934),(956,102264380407942),(958,864771402066083904),(959,4169319985712931749905),(961,927821796849270862),(963,14315123807345938333762),(965,80273610948704),(966,3383607),(967,1022417731398590602),(969,1292595222710714416),(971,8966113033000584667317),(973,9187573055373639614641),(974,6899902035466106880046),(975,4169432588351825117201),(981,1802413),(982,16712098033),(983,8707890147764991549640),(984,586850075887736166076705276042),(986,1044962121035997319),(1060,783705507583754289),(1061,8855301942176215605295),(1062,12322934001327489499206),(1063,1121523865061171353),(1064,3383655),(1065,3383583),(1066,2398346971950243561486),(1067,176473696845846),(1068,132504104575136),(1069,1616818657659502606),(1070,1117019159009239136),(1071,1117019161626460249),(1072,69518842983037269615321177),(1073,1445681871819456526),(1074,1117024659184681049),(1075,102816283811987),(1076,157784281120816),(1077,12550815771),(1078,3449209),(1079,3088705),(1080,4464634540573453647920),(1081,1697919189174255696),(1082,299616552525258935523852427281),(1083,1117012018828288152),(1084,133606233923782),(1085,1026940026482163865),(1086,3383599),(1087,4464580493531446706232),(1088,36574175471427284195803161),(1089,4464634536726706651192),(1090,133605830910133),(1091,41210408755650341846553122689056686111),(1092,34155733486838173420216342),(1093,3088719),(1094,193528073035868),(1095,3088743),(1096,8486430115490425069607),(1097,3481959),(1098,824256599686439062),(1099,100617260703894),(1100,3088695),(1101,74962256293719262832951494),(1102,16711909557),(1103,3547423),(1104,12550619179),(1105,91284451760714186305560590),(1106,56519680395941466725408782),(1107,133052987965608),(1108,828762948495417479),(1109,1094507215367856330),(1110,34156139261147557071765518),(1111,12550750235),(1112,133603213631658),(1113,1441214007528063023),(1114,1080949679992873053),(1115,2482463),(1116,828762948696744083),(1117,1585329197751664657),(1118,106393368057717874364260432),(1119,1094477525801844870),(1120,11437526296992653131814),(1121,7933005284633293947047),(1122,3023207),(1123,1121531012692148424),(1124,36574175493949131160223792),(1125,8117342099539577962640),(1126,166578092195854),(1127,1364693503376089102),(1128,1288059732078305294),(1129,9187577559523492823249),(1130,16375980203),(1131,16175136976),(1132,1121523864993988761),(1133,136905506832562),(1134,869297544836251801),(1135,1062974868466008232),(1136,3514721),(1137,34155733486838174628380719),(1138,176478126571600),(1139,3449143),(1140,157786428899408),(1141,120959232483488),(1142,3579060207452397428761),(1143,1445681871819423758),(1144,31435871654542306642878486),(1145,229),(1146,2629943),(1147,2398324453952576495638),(1148,1292563332980850710),(1149,1292563883072208918),(1150,1876188),(1151,2810143),(1152,3247018808627060531226),(1153,3383639),(1154,1445722007819452472),(1155,3209985700644520189978),(1156,69519986937908557633470598),(1157,7896026205551691227270),(1158,1891538234929102862),(1159,26599578134329822517215302),(1160,106114617548960),(1161,9150548936445525671993),(1162,1040432131183337622),(1163,1117010367546597430),(1164,2892119),(1165,1116998272918749241),(1166,6899915550115495256198),(1167,136905506881720),(1168,869297544769192109),(1169,16309330098),(1170,12550815883),(1171,39881018525351327218990063747110002702),(1172,1589797059895279630),(1173,29319845686878681667256334),(1174,102816149790886),(1175,129755929600175),(1176,132504104665263),(1177,136905506963634),(1178,133606502359210),(1179,3383631),(1180,4169401058206027431950),(1181,1085494517078286505),(1182,136905507012824),(1183,36574175471422335386845231),(1184,2951834874649078087697),(1185,2941271),(1186,3247018808625449869326),(1187,1044962120432017583),(1188,1040432130981970062),(1189,2398328957551734079502),(1190,783706608773414958),(1191,116560246309013),(1192,85768349671451),(1193,16309330130),(1194,1771099121151404851214),(1195,1085481871218122919),(1196,74962293209726508034556072),(1197,102816619602090),(1198,16711983288),(1199,842274297670213779),(1200,132505715417264),(1201,3481969),(1202,72846488431799447537066040),(1203,1094477524124123270),(1204,131955691233424),(1205,106115288604832),(1206,1441187618644942865),(1207,34156139369243293977493518),(1208,7084382987553988771984),(1209,12549775403),(1210,102816753819802),(1211,1400645325454360590),(1212,2028448957264014187361744988487686),(1213,16616688737389691836617105506075492358),(1214,1693488165703065656),(1215,455616342022563348727372857480),(1216,2398346971951317467150),(1217,1116998270905163831),(1218,1932088225909227534),(1219,136354006221005),(1220,11142297321521912561678),(1221,13872496542762075086873),(1222,13208332681418425950255),(1223,1933429),(1224,15167873163),(1225,15167496235),(1226,8892393606303452627088),(1227,15167774859),(1228,36572404372303933834919974),(1229,11806461178466844139537),(1230,13577312602189237444625),(1231,16175087786),(1232,1508768004556062768),(1233,1089973926376145066),(1234,134705007132828),(1235,102816149790862),(1236,1802357),(1237,16376537308),(1238,7084261359569871495198),(1239,1117027414004408500),(1240,34154552728568326877552662),(1241,2398346976349900914710),(1242,14765433011),(1243,8194885798074113179573214486216733),(1244,96218677321870),(1245,958573),(1246,132504104657065),(1247,1657445616735354928),(1248,8892393620048958431377),(1249,1117027414004564148),(1250,13208954238642357551174),(1251,684599925757370391),(1252,1121521666306441416),(1253,8560226104488653357120),(1254,1080959577744744497),(1255,8855301948225745174700),(1256,6715326495140123959319),(1257,1026942225639637192),(1258,74962293209726508034818248),(1259,1116998273120706712),(1260,13872496542762007986201),(1261,8412526040113757782109),(1262,75264635363109006095352008),(1263,1693488158186733624),(1264,8486326530506415587462),(1265,842273746773524627),(1266,9150454355355659141272),(1267,8539496118570289373311757392994342),(1268,1094477526070509718),(1269,1094477526070542490),(1270,1085497266528592045),(1271,55497297272978710892022359770565558278),(1272,133603213631642),(1273,7121276478999942758446),(1274,1585320401323089945),(1275,1121530462063894697),(1276,136905573990569),(1277,7084391993103103500375),(1278,3247018815222519644182),(1279,3579064714899308666909),(1280,436897544447172630),(1281,1288077324264357913),(1282,1094498968359362743),(1283,828762948898046099),(1284,247614305056154502556540813318),(1285,16712097885),(1286,2066283061724846407694),(1287,134702725242923),(1288,1121528813869989969),(1289,1121528813870252208),(1290,3579064714900986707990),(1291,106115221397657),(1292,1094475876803010707),(1293,134702725243050),(1294,3579064711049407315990),(1295,4169450606599229636687),(1296,164713282907303060235799496773478067200017),(1297,1094504467327066318),(1298,3579082729849721643039),(1299,1085494518957400233),(1300,12550619275),(1301,8892199937224012447774),(1302,3579064711052628934726),(1303,9187518998433074962585),(1304,2066283061724846440470),(1305,1094477525802115206),(1306,34156139369260889183813712),(1307,1121528814205984976),(1308,4464503924087350042638),(1309,1585333595798102089),(1310,13577312604388730871887),(1311,14362984479),(1312,1094504467058352282),(1313,132504104665257),(1314,111225344855148633803726895),(1315,6899902037667211362460),(1316,12987629351754437238876),(1317,8486331036855090659496),(1318,1974365),(1319,130307430449352),(1320,1288077325875011610),(1321,13208413754460270772294),(1322,824254950418858126),(1323,5050921686692429914384370619834390),(1324,1040455771153162409),(1325,8966162581944348033224),(1326,8560329705974331457736),(1327,1121530463808970968),(1328,16712098028),(1329,100949475365906288218857546),(1330,136905507045596),(1331,10604036126),(1332,75264635363083714307678358),(1333,29319845718421472788291606),(1334,36573216069575573500059665),(1335,136903694680245),(1336,15839371467),(1337,1094504467058352298),(1338,4464634540575601393744),(1339,108205650081569638412247138),(1340,1288072926217846801),(1341,136351187296376),(1342,101167352135815),(1343,1121530462130938039),(1344,1121529912375042229),(1345,102816619602074),(1346,132505111232685),(1347,8117508750867732578449),(1348,128104850071694),(1349,1121523315305275561),(1350,12952477745),(1351,12618009843415447429145),(1352,792729753094414482),(1353,132506319438028),(1354,1693474414291255352),(1355,314456800247770870948035793811314557714566),(1356,4169432579004432842800),(1357,129757540491469),(1358,136905372663977),(1359,1445717609303113776),(1360,16174096465),(1361,1999021),(1362,1349348908758268468719131320668490253776183325),(1363,1932097572630626384),(1364,125359158263965),(1365,1085497264984948905),(1366,132504104468625),(1367,14765629613),(1368,1094507216106086601),(1369,132506990485703),(1370,132506990485680),(1371,1094475876803190934),(1372,133606502359242),(1373,136902150955161),(1374,133605831139541),(1375,65289410679057909309161617),(1376,72846488490396276378271889),(1377,133605830860978),(1378,133605830877365),(1379,62871706699349633019265160),(1380,127008761258150),(1381,1974492),(1382,1417309),(1383,132506990739537),(1384,12550815917),(1385,1585320401054597195),(1386,132505111208081),(1387,4169450602750334599185),(1388,1288059732078313497),(1389,235851754438736),(1390,129757674610888),(1391,1121529911972421813),(1392,1999053),(1393,4169450602750603296816),(1394,121509726724252),(1395,157240564899854),(1396,1288077325875011598),(1397,106115221397649),(1398,1026942225639629000),(1399,106114684543133),(1400,1094477525197996179),(1401,819754099772031030),(1402,74962256293719262833090758),(1403,1085492869287542984),(1404,1121523315305160857),(1405,100067437764751),(1406,2066283061724846432270),(1407,16309256373),(1408,16309387445),(1409,136905506562221),(1410,930995593641541237308813656120),(1411,1657452763560935472),(1412,2454419169697004525596134829473820),(1413,129755929501835),(1414,1116992773347090489),(1415,1967621536400123802935793364901902),(1416,102816284008602),(1417,133606166577322),(1418,102816283836555),(1419,337599988618705756441256445017969427603487),(1420,932347939015483537),(1421,14942159955973921529862),(1422,106114214731921),(1423,1012671525831125987457279295522),(1424,792729753027223687),(1425,12550791322),(1426,133606166700245),(1427,1085463729074946190),(1428,119311374639250),(1429,8486322025257252274310),(1430,1044962122311000233),(1431,133603213615274),(1432,124258639757450),(1433,106115020095641),(1434,106114483224721),(1435,133603213394067),(1436,990879889489027212),(1437,14765400237),(1438,1049465169229701263),(1439,7637771781922016583734),(1440,73450766964290802591318220),(1441,1121529913046163637),(1442,869295894964723857),(1443,1040428282691272873),(1444,12550750355),(1445,157232243384334),(1446,91280688606964826207805454),(1447,1950150451093954574),(1448,1103514961828012178),(1449,1657454962584191024),(1450,1661885444017373222),(1451,571996609764109550677930729494),(1452,1117025214175502509),(1453,1950085030084952078),(1454,941365585442832528),(1455,98416425255046),(1456,8966135548799832473746),(1457,1040432681274695830),(1458,788210208669253766),(1459,6899906530820404486240),(1460,69823804979450584575099014),(1461,1040455773166289031),(1462,1612398074918617126),(1463,130306960687260),(1464,16376299676),(1465,15369437304),(1466,9150427334307650838682),(1467,15839174835),(1468,132504104665261),(1469,127008760782983),(1470,716156463526002742),(1471,828762947891486858),(1472,1035927976296177703),(1473,134154512908384),(1474,1121529913046163639),(1475,16712098018),(1476,8892199938323725557814),(1477,927828394320977935),(1478,12322888959833724805134),(1479,13577312602188029493265),(1480,12617969311018801094687),(1481,1121530463204548777),(1482,4169401053257285435439),(1483,8194885798074592952549515871928349),(1484,12322934001327489499150),(1485,911186135677808726171221499951),(1486,7600923336362504347663),(1487,1089968428347293712),(1488,8117076352522315751472),(1489,8929093425371431690386),(1490,68915892971992665942253714),(1491,1026922981702860968),(1492,8412526042313250930856),(1493,102816149790890),(1494,102816149790893),(1495,810742502202261534),(1496,55616823422433217888854151),(1497,136355684122804),(1498,864790096045736000),(1499,824256600088977543),(1500,864778547750445120),(1501,4464634536726975152184),(1502,8523413693231168536710),(1503,133606166544550),(1504,8486466149785069477952),(1505,133606233923750),(1506,9187582030683701665938),(1507,101716571013289),(1508,1860043827621675046),(1509,121510397894802),(1510,1099011911687856274),(1511,1117025760575856811),(1512,1876124),(1513,15168135341),(1514,15168037037),(1515,102816082665626),(1516,102816753819818),(1517,1080977169931051089),(1518,87421577379936),(1519,9150287705671201398812),(1520,36574175471427282584936465),(1521,12483526749),(1522,1860030631871332366),(1523,16175136944),(1524,102815948292235),(1525,16376422571),(1526,75263159357832243644145800),(1527,6899802946929194852494),(1528,1017926778034184330),(1529,124258371461295),(1530,102816753770665),(1531,100949106403997718168330257),(1532,36574175493945280184918033),(1533,1040455770549117063),(1534,16712040629),(1535,1040432681274704047),(1536,828762948562706598),(1537,1026935627428765867),(1538,136903694917816),(1539,134702725243019),(1540,1067480117562171565),(1541,1585329197751697487),(1542,13577348635934797389872),(1543,111225640025577860217970735),(1544,8892141388778314014750),(1545,134705611301043),(1546,65289410570967669760229521),(1547,8117076352522315759664),(1548,74055672654513127193706652),(1549,1121528814205984944),(1550,16712081589),(1551,1121528809910419486),(1552,136902151110825),(1553,75264524628591469214933137),(1554,1117024664621359272),(1555,133606166700233),(1556,133606502359246),(1557,1802445),(1558,9150454355355390812312),(1559,136126905203972540194209550650157849239558),(1560,132502896615566),(1561,119311374590104),(1562,102266662387880),(1563,71946919691028268145783766411173306382),(1564,106115154485424),(1565,7600761199081552486428),(1566,828762948898119827),(1567,132503567728809),(1568,3342435),(1569,114912791191690),(1570,125909249671372),(1571,1876174),(1572,16175112368),(1573,136905507012792),(1574,9187573055373639614631),(1575,1094475325906346131),(1576,711630868967972894),(1577,1099011914909589718),(1578,1062973769357050028),(1579,106115221414045),(1580,927820695659610193),(1581,1117025763930808425),(1582,564555066033151200969620537478),(1583,9150611980242568675448),(1584,1116991675178483832),(1585,12550799535),(1586,711654513434615946),(1587,66495089479862810636197935),(1588,136355684163764),(1589,968375087236792473),(1590,1085495068780265643),(1591,8707408191678040375352),(1592,1117025764669554861),(1593,130304678707373),(1594,124806650757288),(1595,8412557571359201657000),(1596,68915413320611904489603206),(1597,914333540103209116),(1598,9187451429043555442858),(1599,13872496542763753201720),(1600,8929246549407895470222),(1601,842269348726972551),(1602,68915893003520062491336849),(1603,896317493198766215),(1604,1094477526137757831),(1605,34156139337732942140547119),(1606,1585353936427745310),(1607,136351992701101),(1608,101167351849095),(1609,5829819707764255350814),(1610,1040432681274720431),(1611,69823878640316744065187990),(1612,69823804974949733793865862),(1613,106115221495975),(1614,8375664084311025746090),(1615,1121521114201645228),(1616,616567892008974100318041473176),(1617,132506990706864),(1618,136905372475576),(1619,75264524642109965081100456),(1620,1089984362675576847),(1621,1085492866602860712),(1622,8892357580805304287377),(1623,564555065922452710034360025104),(1624,98967590600800),(1625,31131869213123432016953358),(1626,569508638951742760314328186927),(1627,9150620988537844391975),(1628,1085495067438227601),(1629,12322780866295170981919),(1630,11437373169657520111647),(1631,3367548648892260790728930442054176270729756678),(1632,106114684543121),(1633,133603213631661),(1634,1441187618913443865),(1635,9187320822454532907143),(1636,16443154528),(1637,134702725259445),(1638,927794302950825999),(1639,2914801762269296582678),(1640,2398328957001978265617),(1641,4868293345967603203088656224075916),(1642,106114617442449),(1643,9187406391946964574286),(1644,132505111371921),(1645,64684615741375763950321817),(1646,6457081089160232771719),(1647,7895918079570966880271),(1648,7896017208799139078230),(1649,74962256293718159898493070),(1650,22107754831367413376223893438772256395224387616799),(1651,96768768458891),(1652,8523413693231168536719),(1653,932345739992227975),(1654,1121530463808970936),(1655,8892294512816187367510),(1656,9187455943638299000985),(1657,132505044361386),(1658,564557181837829991106304262300),(1659,96768768655375),(1660,106114684526745),(1661,96768768688167),(1662,963885233048445062),(1663,117570471175457090184601610),(1664,1085473625216540847),(1665,4868288394207445935432128887529528),(1666,132504909906065),(1667,963832448436281361),(1668,133606166569126),(1669,3579434317647072317280647627969486803410468870),(1670,1121526614645743769),(1671,16712098012),(1672,9187442420743983538262),(1673,14765465781),(1674,36574175471427284128694297),(1675,117658415185998),(1676,16712097965),(1677,8892393617298904694929),(1678,130868618297737010512797710),(1679,1819651069019217958),(1680,7896075755043464855568),(1681,122406174417886809864421391),(1682,38718451175941767950235793873742168235),(1683,16174940336),(1684,7896026205551489368087),(1685,1292559484488859662),(1686,8966158068998334627974),(1687,9150427334307650797722),(1688,62870636653085369849487502),(1689,15839207605),(1690,6789226075723257692294),(1691,1121529913180356765),(1692,133606166421685),(1693,9039999088486419595350),(1694,74055672654501029612757078),(1695,10552366373101231136782),(1696,564556275254154755074738684050),(1697,65288783413194361027068039),(1698,41210246521136243387118367970291204143),(1699,6511163561824520722253077811437582),(1700,102816216883354),(1701,68915671624575129729958038),(1702,8117409660680814149780),(1703,75264598456086417005445273),(1704,1734183115005848895502),(1705,130304678666394),(1706,864793945074720832),(1707,188022327369750),(1709,1010189298781429888547734175761),(1710,3431490762308021600278),(1711,932341341543014539),(1712,2398346971400487747601),(1713,108202661326189092844003375),(1714,119311374639259),(1715,136905506840755),(1716,1026923531458666664),(1717,136904701296694),(1718,932341341542989959),(1719,13577893641308697395248),(1720,614090801750042960051755999263),(1721,86443952135163162160128031),(1722,995398333932773533),(1723,9187577548526832779416),(1724,1121528812259319953),(1725,788225053955334286),(1726,842269349196734606),(1727,6604722588596890099850),(1729,1288072927291629590),(1730,824254950418817166),(1732,136903694655641),(1733,1121529913046384852),(1734,13825720407),(1735,9187564041576375582877),(1736,616559428273799648607244329105),(1737,1121529912441929881),(1738,1121515067357462592),(1739,1089973924698144902),(1740,1103480875222524053),(1741,616556708375168444032774971481),(1742,9187577551825501847724),(1743,133051376738397),(1744,68915413320611903885770907),(1745,9150427335407363637401),(1746,4464548962834013478941),(1747,113812004249756),(1748,584364221506800541516387704846),(1749,616556708375190974675496935513),(1750,16617053857906804222961999335368351754),(1751,1121529910227337369),(1752,9187410894995762389078),(1753,1445717610041507888),(1754,1441253589946589201),(1755,1072112598055007392770637832206),(1756,136355347628144),(1757,130301792485392),(1758,16174678097),(1759,4169432588352093806640),(1760,129756265144459),(1761,68915671624574030218207382),(1762,596758433196515690610768224312),(1764,34155991763780352464134191),(1765,134702188167317),(1766,29231292874850840706028445668921429920229997428765),(1767,129754922934453),(1768,39382578296960978247276169242067345495),(1769,1062916039023198264),(1771,711654513434574991),(1772,1080949679992332315),(1773,569517707998579937309006938246),(1775,30225396249871542810591260),(1777,30225396227353544740847644)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076578,get4 s2076578 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076578 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x162c11d84851581 0x11344d24ac18932 0x15fc69385f10bda 0x22946acc281089b) (w 0x2243a68d818642 0xab45604d878076 0x9bc5078c609583 0x11342f682810566)) (q (w 0x2d2c31286471b72 0x2302507cac10112 0x6e4329c2730ca6 0x36045074dc78376) (w 0x283e01d80891b0e 0xacc6c0c5c315e5 0x15fc2268d878bda 0x2c5c5608a0f0f96))) (q (q (w 0x30422eac03b0baa 0x15fc22685ed0b86 0xd9c2ff4a0f8ed6 0x1da2608c3710cf6) (w 0x1db41908b95141e 0x175601d85d50eaa 0x17b415985c31769 0x1fcc560857f089a)) (q (w 0x214c3fa86a11816 0x1d645ce84ef1696 0x113601d85d50e7a 0x29141f1857b0ae9) (w 0x8c449b89631732 0xdcc4c086650cd2 0x20aa2eac0890516 0x199445983751ab2)))) (q (q (q (w 0x54c044818b10a6 0x1fac3a187611236 0x6940678d45089a 0x4401d813f0356) (w 0x3a46a18202819f 0xc4c11084cd145e 0x4fe1a088d90236 0x363c5ed85991021)) (q (w 0x1d742a0826b0da2 0x236414481b51716 0x1f9c37f84fd099a 0x27ec00888071012) (w 0xec067834112ba 0x2b062748508941f 0x24aa6a1c19f0a01 0x24ae18984ef03c2))) (q (q (w 0x350c0da87410326 0x1c0421a807d0512 0x35161a088170fd2 0x230c2998d8f0ac5) (w 0x88409f8469094e 0x23640da82d10626 0x13f463584cd0236 0x4401d8a0f1a8a)) (q (w 0xd044ae895f13f6 0x69466d413f819e 0x11a42534563827e 0x80c51784698a66) (w 0x8846e58147006e 0x236416885e50626 0x158c63584cd0236 0xd044af813f0356))))) (q (q (q (q (w 0x2d3c189413f819e 0x64c45e8da30d56 0xa246a181b50322 0x33c380843500fa) (w 0x4fc41187e9102e 0x27ec01d8011100e 0x1aac51d84f28a67 0xc5c195826b0bfe)) (q (w 0x2241b38369114a 0x21f400c827089e7 0xdcc42a86651a16 0x1402279c08909e6) (w 0x14ce0088533034a 0x233c11881e104e5 0x158e16888b113d2 0xc5c40982d118d5))) (q (q (w 0x1bfc3ae8289114a 0x22f601d84fd1716 0xefc1f984eb0c61 0x106420b85090a16) (w 0x10d46db868d0d56 0x20e4417870f0eda 0x10d46dd43bf900a 0xb4416285091766)) (q (w 0xc5c1358c6b0d56 0x46c2b1426b914a 0x9ac144870c87e7 0x22f41f989270b22) (w 0x9ae01d84fd1716 0x3a40168a97076d 0x26bc2e784a70722 0x31ac18982c503be)))) (q (q (q (w 0x162c4e643b78236 0xcf419988a51a96 0x17c42f783b7062e 0x46c1f9826b09d2) (w 0xec47984fd1716 0xede1448c3684d7 0x158e355869b0a11 0x1bbc21a85cf876e)) (q (w 0x2e2c135874f0ec6 0xec45e816d09fa 0x4ac45e83bf16ce 0x2e2c0da813f019e) (w 0xec008853309fa 0x5344f8426b93f6 0x227c0c587f5077f 0x31cc6e146318d56))) (q (q (w 0x22f61ce89848d37 0x13a42f88d550d35 0x1d6421a86310a12 0x1fbc3f587e70df6) (w 0xec0088b8b04d6 0x33c299811b09fa 0x96c20589a484d7 0x22c42f885ed00ea)) (q (w 0x1a6c6e1813d07e6 0x1d7440982d118d6 0x2f4408d84fd0076 0xacc630413d8356) (w 0x36e42d18dcf055a 0x14246058429108a 0x13bc5a588530d42 0xec044882f0e9a)))))) (q (q (q (q (q (w 0x210c6ac84f28d37 0x302c3ca8803106a 0x1d2c5a588530d42 0x2241f98d9f0112) (w 0x22434d83f3105a 0x330c6e144f38076 0x230e08d869b85a2 0x255c18948cf97a2)) (q (w 0x370a493c33d0566 0x233c3b5495798ee 0x4fc008813d09e6 0x6ac067853309fa) (w 0xa04542413d84d6 0x302c13884290fe6 0x1a846e181e10a12 0x214c16889e90c8e))) (q (q (w 0x2d2c27787f50c4a 0x1f9c39e8759173a 0x6ac09e87ef0fd6 0x14cc27e811b04d6) (w 0x4600880cf0076 0x1f82067c3190429 0x1be209ec7dd00ae 0x4f209fc03b00f2)) (q (w 0x414144895503d2 0xec09f87b70df2 0x1d5c008813d8faa 0x28da09fc4ff0022) (w 0x18da135c44b0afe 0x17843ee850d0a82 0x16ec02b8b870d6a 0x27fc3f086230952)))) (q (q (q (w 0xec3db873b0de6 0x1d5c279c7d50fae 0x4427f813f0356 0xa240678cd0827f) (w 0x1be40828ae9086a 0x1f4c3bb87d10fb2 0x6145c587b70fae 0x2fdc02b87dc819f)) (q (w 0x142435089370fc2 0x10d40cf873b09de 0x1f5c3e987570df2 0xec09f8a3f0faa) (w 0x153452445338022 0xc5c2ff87dd09e2 0x25544a581e303d2 0x78e3ec87d10eee))) (q (q (w 0x7a42848a110fb9 0xdbc2ff8cbd09e2 0x1f7c0f18281050e 0x1ddc1b3836902de) (w 0x4141cf87d90fa2 0x214c350862311ce 0x1bd20b7c08915d2 0x13c428385090956)) (q (w 0xa0c14383190bfe 0x1a840b7885506e2 0x2ba41cf88530cca 0x1f6439d8089020a) (w 0x1f4c3ab87770fa2 0x38460f416f8f6e 0x18de140828b0ed2 0x6940d5816f0075))))) (q (q (q (q (w 0x1f5409f85330fae 0x29b437c413f8022 0x13fc3db87570fc6 0x443ea813f0076) (w 0x33e06787d482df 0x1d842588d471335 0x14ce5c5876d0dde 0x19b43f1899b0df1)) (q (w 0x67c3eb87170d56 0x5bc06787b70a66 0x4fc00887d50076 0x1f8c6d2873a819f) (w 0x1f543db87d702df 0x6ac0d285338eae 0x1f3c008813f019e 0x2aa43d540cf8022))) (q (q (w 0xfac11082c918ea 0x134426783130622 0x16ec48f8c4b0272 0x6d41a0895d0fc2) (w 0x33c51f813f89fe 0x24ac39d46f38022 0x1d5a37ac19f0326 0x10d403e86f50de6)) (q (w 0x1be4144813f0fa6 0x4406783410076 0xd046d787e0827f 0xda4106862c8de7) (w 0xdcc1ba827106ce 0x1bca467c6490cd6 0x33c008813f0356 0x24ae4ae8d36827f)))) (q (q (q (w 0x4fe008813f0fad 0x1944c2c41d0b45 0xada4d7c57f1572 0x349c46b87ab044e) (w 0x141c3ef842909d2 0xedc35588bb0a16 0x1be40da807902da 0x1f643bb81850076)) (q (w 0x150418b8a7693f7 0x15fc46b89650fba 0x6fc3ef844b135e 0x62c69186af172e) (w 0x1a84336889f10a2 0x1f8407880ff0d56 0x2f8c0a98a010a0e 0x12c44fd81ab0e76))) (q (q (w 0x1f8c3bb87d10fb2 0x33c00887d50076 0x26be00887d7027e 0x1d224fdcd271021) (w 0x145c2eb4a0f9a4e 0x26bc2804a118a36 0x13fc3ab49af830a 0x28fe4d78011145f)) (q (w 0x1aac37a866d1b69 0x1c5c144843500fa 0x1d5c0cf81a50df2 0x1f5401d8a3f0fa6) (w 0x26bc09f80cf0022 0x14fa067c0110fae 0x4fe2888b130842 0x33e00880cf0f9d))))))) (q (q (q (q (q (q (w 0x15d46938ab516b9 0x343c1c644218afe 0x17440958b0f09d2 0x129c45e8648871b) (w 0x17940f0846b04e2 0x46c1a083130622 0x1234266838d0f6e 0x13ec3e984350512)) (q (w 0x10d436d8b0e871b 0xe342e787e28db7 0x1f643e986f9086a 0x5b427d8b8b0eee) (w 0xc4a0dac4fd036a 0x9c41ba81e1062e 0x440da803a871b 0x6d600887d7019e))) (q (q (w 0x93417382ff03c5 0x9bc138837506e6 0x173e1408d2683c7 0x1994312864703c6) (w 0x214c35085090852 0x173c46741e39696 0x1ddc09585d103c6 0x142421486270fb2)) (q (w 0x78e5a588530d42 0xdcc12682e7163d 0x349c140826f06ea 0x78c3f184b90cf6) (w 0x10a4215842f0fbe 0x1a8428485071816 0x189442986470cca 0x1cec0448be31696)))) (q (q (q (w 0x1ddc3e887d90fa6 0x13ec008803b03c7 0x1f5c0da81ab019e 0x19941c641b58022) (w 0xe3631288530c8e 0x13f400881b50ead 0x4600887cf019e 0x71a067c54d0bcd)) (q (w 0x32240ac81b5924a 0x1f0c31645cf85a2 0x18bc69b88348c5b 0x93418b82e712ba) (w 0x25b41b981b9041a 0x191c332827104de 0xa240b6862510a6 0x7241b546f580f2))) (q (q (w 0x72645282e7065e 0x7260e488a11301 0x1eec58d865d0cc2 0x5b408281030ee6) (w 0x5b40e4432f829a 0x19740a682890ba2 0x62c0818b1b0cc2 0x63408287bb0ee6)) (q (w 0x72603c812b0dea 0x7260e4892b1041 0x72432ec3171149 0x1c320e4c28900f2) (w 0x161c63a46f59256 0xd1c1a78a61170e 0xec0e486f50e1a 0xe34573838a8393))))) (q (q (q (q (w 0x257c6cb8117198e 0xa2403c85cf0682 0x25e238bc34112be 0xd0437a48bd82aa) (w 0x72601d81c90e2e 0x245c3e48a4d0a0d 0x255417e86188deb 0xbf603c8289020a)) (q (w 0xedc35588bb0de9 0x1f0c3b989170f9a 0xa240b688a505fa 0x244c45242fd80f2) (w 0xbf6144807905fa 0xc846e983af1b75 0x1c0437b870f0962 0x131c4ab42fd85fa))) (q (q (w 0x18666cb81170a1e 0x229418b895f0b9e 0x1e414482fd11e6 0x257c2e746f58076) (w 0x25e666180068e2f 0x5840af870d001e 0x1c1c19e83331a5e 0x257c2e7870c801f)) (q (w 0x72417e86f5001e 0x214c5a5400f8076 0x25b408286650e72 0x141a0e4c07919a2) (w 0x10fc27886730956 0x8542ff81cb0876 0x1aac1b38369063a 0xbf668e8d6119a2)))) (q (q (q (w 0x117c1c483a30929 0x18fc33780010c56 0x2d240b380490466 0x9bc118824d06c6) (w 0x7a40f386471aae 0x255431286970372 0x347418e83191ac2 0xa240c2810515d2)) (q (w 0x189c5a5400180f2 0x1dcc39c8049919e 0x72400081e78f86 0xec095828900f2) (w 0x237a000c5d1001e 0x36ec6c48da7153a 0x12ac3328dcd0e16 0x214c12984a9095e))) (q (q (w 0x35cc0a984ef13fe 0x1c1437b86ed020a 0x438386fd0de2 0x36c2000c00f0076) (w 0x214c332896d062e 0x1c043a080791696 0x6007803b0002 0x2ba4144810505f9)) (q (w 0x2e2c37f873f0f7a 0x201c3fc87811016 0x13bc44342fd830a 0x17fc6ad43678e72) (w 0x1d341b4821513fe 0x358440288390f32 0x35cc190831d0632 0x1e414481c9020a)))))) (q (q (q (q (q (w 0x1d042778a208393 0x1fec40c87851046 0x369437641c98392 0xd9c0e487010e1e) (w 0x3c01d82fd0002 0x1d2c41a80488003 0xbec09585cf0f2a 0x174401d80790512)) (q (w 0x1aa2024c34112be 0xb446e88da71b82 0x233a0e4c74d0e96 0x189c25888390f32) (w 0x7242778b4b0a0e 0x1aac14482fb0256 0x72601d80791b6e 0x199433989b712d9))) (q (q (w 0x214c25e84b90876 0x13bc5a585070a12 0x20643c288230e82 0x1aac02481c90ff6) (w 0xec14480791b6e 0x247c59486088093 0x257c38681c98b76 0x369c6e142158682)) (q (w 0x2804078870d05a2 0x1bb410a870f0962 0x140402487010e0e 0x60c2800f0002) (w 0x3e1af8c7307f1 0x23cc00782110d99 0x22cc47a8cbc8093 0x85627385088423)))) (q (q (q (w 0x15fc69382ad11bd 0x268a1c4cd7905fb 0x15c02488df047a 0xc1c0648cbe8877) (w 0x227c32c837314a2 0xc64145866d0c0e 0x179a064c211063a 0x10fe2548503160e)) (q (w 0x1aec28484590a55 0x11660f480c90d56 0x200a22fc92b1069 0x24ac3ca44e79256) (w 0x179c2a084588a07 0x141c25484af0956 0x139c28180c90d56 0x7a4108831708be))) (q (q (w 0xd3c2c38af288b3 0x1f2c6c4892b14c2 0xc5c45945ff8952 0x1aac3e5866d1256) (w 0x11642ffc5ff0a0e 0x1b4421f4459810a 0x139c28189fd0192 0xc5c26c84df08be)) (q (w 0x84614581e90422 0x13a41088d0f0f95 0x1f2a108c08508b2 0x252c0f483171256) (w 0x846145821112aa 0x19ec257843d182d 0x17fc27484ed09d6 0x3fc145807f0bfa))))) (q (q (q (q (w 0x1eec3b987c30206 0xb9c316443f820a 0x22cc1b981e5049a 0x191c332827104de) (w 0xcbc0c5862510a6 0x8440828773087e 0x7962e8812b0516 0x1eba108c2ad1a61)) (q (w 0x210c2ac85c70afe 0x24ac2f385e50a26 0x35a41b1432f8daa 0x195c3138a51029a) (w 0xcbc18b834f197a 0x2892197c6d51b12 0xcba21fc32f0952 0x137c26c89fd0952))) (q (q (w 0xcbe29281e9087e 0x227221fca570f95 0x10fe1a3843f09d2 0x112c6bc821115e6) (w 0x79403a832f0f92 0xc5c22f83c0865f 0xa0c14381bd05be 0x7a44aa8307197a)) (q (w 0x188c35a88e70ba2 0x1eb43e543c1831a 0xcbc1e084598f92 0x41422c432f83ca) (w 0x10ea0f2c1e5065e 0x20fc4798af91b12 0x22cc2a08db2865f 0x298418b85e10af6)))) (q (q (q (w 0xa2c197892b0b76 0x10ee26f8d5c8783 0x117e2548459944a 0xf0601d81e50782) (w 0xf04273cd6b0f8d 0x1b321e0c03b03ca 0x29841a7800f0b0e 0x23cc6c4832f1256)) (q (w 0xec0f2845f0a07 0x84421f8c7488bf 0x1f1c2258d79194e 0x1d41e0845f0f92) (w 0x2e421e0c03b03ca 0x140c2548a2509b2 0x139c0c686230d22 0xf0601d81e50782))) (q (q (w 0x7941e0810509cd 0x161c68841e58076 0x794410892b14c2 0xc1c4b9826c83cb) (w 0x188c31288e70c8e 0x12a46c88d9a8783 0x137c1c58a25087f 0xec1e08a51029a)) (q (w 0x12a44ff445f820a 0xc5c6d7832f0e96 0x294442986651166 0x1d1c02b874a89cf) (w 0x117c0f484e702a6 0x2892281c03b0516 0xc1c1608d9b1aba 0x414528862311ce)))))))) (q (q (q (q (q (q (q (w 0x37642258a0e8bff 0x117c14085ff02a6 0x9ac41f445f8a06 0xdd418b8daf1086) (w 0x18ae52888530cca 0x31d41a385c919d9 0x35e46538a3704ca 0x54c6ec87470896)) (q (w 0x117c13481e90c56 0x1d401d80110a06 0x22cc18b8dae88bf 0x140e28386ab0cda) (w 0x35e42bf8bfd05f9 0x10fc28187c90896 0x1ce427787cb1b4e 0x117e01d845f0f8a))) (q (q (w 0x9ae3a4826b0e8d 0x7a411888af09cd 0x414145895504de 0x139e57486250c8e) (w 0xc1c118814d057d 0x41401d82730bfe 0x1894323862311ce 0x369c21f42bf95d2)) (q (w 0xafc0f4826b13fe 0x79422f803b09ce 0x1f22135c0010022 0x79c140828b1a4e) (w 0x214c35085090852 0x9ac39c84ef1696 0x174401d812b08be 0x79e008800103ca)))) (q (q (q (w 0x364c6c489f90cb5 0x79c41085bb1b4e 0x796000801103ca 0x17cc28484390f0d) (w 0x1aac528815509be 0xa2c08280c90782 0x2fa064c4ab095e 0x14e401f841f044e)) (q (w 0x32dc28885670a7e 0x137c51240bf83c2 0x2fc1e080c914a2 0x211c40288390f32) (w 0x4142c8828b075e 0x2fe03f808500ea 0x17b415985c318bd 0x8444238db91a4e))) (q (q (w 0x12c441d88450896 0xec22c80bf00ea 0xc746f140bf820a 0x22cc42a826f0632) (w 0x32dc4aa40c98516 0x112c69389c10502 0x1e6406488451b72 0x3260b6883b1072)) (q (w 0x2e440f3c4d90a0d 0x199435080c90962 0x189442986910c8e 0x41405f8ae90c46) (w 0x10ec28340bf8076 0x303c0f540c98c52 0xc9c1b58cbf04ae 0xa2c45981d70656))))) (q (q (q (q (w 0x258c35586070cda 0x349a0f5c5070d4a 0x112c108857f1b0e 0x305c21e87868423) (w 0x7ac27484ed09d6 0x198410887c90516 0x3fc69185f30c76 0x21403f87cb0192)) (q (w 0x1f0c0b6803b00ea 0x1f22135c7bb0ee6 0x198459f81eb0422 0x53458d8b370c76) (w 0x141c355889f0316 0x1eec3b987c302da 0xdcc584826e83d7 0x1994104828b1166))) (q (q (w 0x214c57987c90c8e 0x62c2e1857f0c4a 0x137c2f785f10f56 0x3fc08181eb09d2) (w 0x1f3413580c90f96 0x2fc3e18773122e 0x794000803b0022 0x22f40c440bf82da)) (q (w 0x199454f88530872 0x17b20f5c28b1166 0x112c2bf8d271a7a 0x20840f58209903e) (w 0x12f43c288190ff6 0x10e454f42118972 0x824135c28b1166 0x84467f87871042)))) (q (q (q (w 0x1fc04284bd0972 0x8263fd88190f0a 0x207c582886f1165 0x2084365857f0582) (w 0x349a108c2091ba6 0xa2c40f82bf8896 0x244c10888a50502 0xec05f87bf1046)) (q (w 0x152a05fc1e50002 0x2292108c03b0cfe 0x15fc1408dc50412 0x2a9440f844b1a4e) (w 0x1efc41189130e82 0x8443fd88190f0a 0x401d81e5017e 0x7960f4880e817f))) (q (q (w 0x2fe0c280bf0a01 0xb4464481c702b1 0xfc10d80b68413 0x111405c406980d2) (w 0x331c0a4806d0e6e 0xd044ae8037022e 0xd044af8d970126 0xd92108c3411256)) (q (w 0x36246d043199b56 0x161428987371516 0x25746d38dc10af2 0x257c0b3806100c6) (w 0xc621b2c1850682 0x331c3408ce5048e 0x25744af83651b4e 0x257c10881c90682)))))) (q (q (q (q (q (w 0x2fc00080110682 0xcf419989788393 0x564104851d038e 0x8460af816105a2) (w 0x844479815f0c31 0xc66036817e8423 0x143c16882cf1b2d 0x8445418d2f06c2)) (q (w 0xc00281668423 0x369c63b892486cb 0x144c2bc436b97a2 0x107c10d82270a7a) (w 0xdac01f80b9016e 0x18402a80630b9e 0x6144af8167011a 0xccc6d38da0816f))) (q (q (w 0x6145e880b7067a 0x405f81c90422 0x120c4a740b78022 0x29f41b5c1490282) (w 0x1a0201bc037022e 0xdc51483af8412 0x33d201bc21112be 0xccc5ba83c18d9a)) (q (w 0x2dc5e88037067a 0x61400881c90422 0x61428080bf0002 0xd8435388be8003) (w 0x1c0068cae806f 0x2fe17986cc816f 0x29f4189801f06d5 0x104428041c9822e)))) (q (q (q (w 0x5aa000c1850002 0x5aa108c003000a 0x1a621b5c00d0016 0x111405e813b15da) (w 0x4ee03684d10e6e 0x34c2228265081d 0x3a407284870736 0x4ec0a481450082)) (q (w 0x614108890b00da 0x13a459c40e992ba 0x1a840a284a90a0e 0x62c0b5885301ca) (w 0x1b40748075011a 0x614108890b029a 0x11140468cd281d3 0x3940b9873702d6))) (q (q (w 0x35e401f81410292 0x84448580e906d6 0x19f2074c95d030a 0x3463a800b194e) (w 0x172c2f2413b800e 0x5ce5f687370082 0x34c04686990179 0x3052069c18502d6)) (q (w 0x2ce427b8aa90e6e 0x103e03681db01ca 0x11242228aa91391 0x103c03681db01a6) (w 0x614108890b027a 0x3a41a7836a81a7 0x13dc2f740e9830a 0x5ce1a385c902e6))))) (q (q (q (q (w 0x23cc0b980d301d1 0x108c34c40d3827a 0x112402080c10172 0x76c036817f1552) (w 0x52400381288173 0x171c1cd80410abe 0x10639b85e70bca 0x236c04680930d01)) (q (w 0xe54037846719a6 0x1060c282d70082 0x1cdc554806f02f5 0x3401f814b09a2) (w 0x3012020c04101ca 0x1124222839b0e6e 0x2341c48040811b 0xd3c61a404182e6))) (q (q (w 0x34c05c81730082 0x4428087db027a 0x52a020c001030a 0x5ec01f806f0e6e) (w 0x22e2037c0e5001a 0x1b34525408d81b6 0xd044ae85530abe 0x30607381408173)) (q (w 0xf7c525830d0291 0x17942e3839b0aa6 0xd044ae87370bce 0x3a627b8aae81a7) (w 0x3a449580d30b89 0x34e1a081d903a6 0x179c2f280b9118d 0xd044ae87371b12)))) (q (q (q (w 0x247c11085c48173 0xdac67881298bce 0x2340b5806112ba 0x232a046c1850682) (w 0x1c0e040e781ce 0x247c09485c50016 0x1b346a0412992ba 0xb6c1108c4a827b)) (q (w 0x5ec09b83110626 0x4f428781cd00d6 0x13dc1a0895d0252 0xc4c10f814080d7) (w 0x1ac072810d001a 0x2e427b80e7011a 0x39e1a0895d01a6 0x13dc046806f00d5))) (q (q (w 0xd044ae81730172 0x4428080e701a6 0x1060208001030a 0xc4c003801f0181) (w 0x34d2035c1170a1e 0x104279406f838a 0x402086f30002 0x23625880c88083)) (q (w 0x1edc3f180b9820a 0x19441ba40c18faa 0x39e05f85ee81a7 0x137c094c6ab0a0d) (w 0xe345a5818b076e 0x12c403c80c901e2 0x30d403481cc826f 0xc4418982c905a6))))))) (q (q (q (q (q (q (w 0x1d406487e101e2 0x1a63ed806b0962 0x34e418981f51869 0x3243ee87e101e2) (w 0x934034896f0a86 0x5b4317824b04ae 0x12c43ec87770076 0x181c0f0804c80d3)) (q (w 0x17e435583130c7a 0x28041b4850701e2 0xcac034873b17c6 0x12c40698317064e) (w 0x1ddc3ec81370df2 0x10f4617404d8076 0x3fc4298c170316 0x13ac27684df0206))) (q (q (w 0x75c064866509d2 0x1ddc01d804d06e6 0x13625887d90fa2 0xc443f082c905f9) (w 0x249c3ed80d3062e 0x1be402687df0896 0x1f643bb803b026e 0x13625880c901e2)) (q (w 0xa243ef82bf0df1 0x1f8c02682810516 0x3043ea80110076 0x61428080010082) (w 0x247c68c8cd68003 0x427d84cd1026 0x10cc2618dc88083 0x160c46f404d8112)))) (q (q (q (w 0x156c2a6857f0a26 0x1b546c4891f1086 0x23642a0804d00d3 0x22426688a5062e) (w 0x103c5e240c18076 0x362457c83f911aa 0x1b54425883d1bb2 0x156c6c4813a81ff)) (q (w 0x1b542d185a51aa6 0x3fe0a6828101fe 0x3fc0f487bb0211 0x8c413981b90032) (w 0x1234095836306c2 0x3fe0a680f1099a 0x40e4fc849915e5 0x144c693857f1a35))) (q (q (w 0x13ec46c891f0a9a 0x346463a4137899a 0x36242dd8b8713f2 0x25cc139413b9086) (w 0x189447386470602 0x1eb4197414b8c46 0x224266814b03d2 0x16ec081416b8076)) (q (w 0x163409b41038f96 0x53426f829106c6 0x40c0b5818b1696 0x13ec0c2836f1b12) (w 0xa0404484cd0daa 0x1a446c41038076 0x223407f4069899a 0x62c0ab815509be))))) (q (q (q (q (w 0x214c43e88e1031a 0xc5c1b886650cd6 0xa2c09d810300d2 0x426680110182) (w 0x10601d80410112 0xb4424484690405 0x5240a28221003e 0xc444af88d90bca)) (q (w 0x10408d83410626 0x1060008011099a 0x22421984c30809 0x21ec55f406985ce) (w 0x113407884f71552 0x2c3c65b870f199e 0x36e42f884e91446 0x229418b831d00d2))) (q (q (w 0x20ec40281850022 0x205404487991072 0x211c3e6803b09f6 0x9c2034c0410002) (w 0x8c443e8935196e 0xdcc4c08db90cca 0x205404480690baa 0x4423803b09f6)) (q (w 0x36e465140698082 0x1a4140828b108a 0x1a6020883b0076 0x211a060c0190211) (w 0x2054044806907e6 0x427d803b0082 0x9ac6d681ea8083 0x2b3a034c07f010a)))) (q (q (q (w 0x13a42ec85090a82 0x15fc2f685f10b6e 0x12f425c80691022 0x202c3c087f901a6) (w 0x19ac470866710da 0xc84452832106ea 0x3fe2bf8adc80d3 0x204437f8103889e)) (q (w 0xa04145828913f6 0x204a034c80d00d2 0x46c27d880d0d36 0x1a627d80690f7a) (w 0x426303889f1145 0x17b415982ad1b01 0x1bdc3e4857f1a4e 0x158c21484350866))) (q (q (w 0x229419081090f96 0x2f0a084c03b0112 0x7a42ec883d0a82 0x188c0a5886d03c2) (w 0x20f42888b6a826f 0x1a7c32981e103d2 0x5341b18b370462 0xbac17081370316)) (q (w 0x210c0b6862f0d4e 0x174458b88310f22 0x15fc65141378112 0x4dc0a5cc490277) (w 0xa2c141828706de 0x403481090502 0x371a09bc0410076 0x4ec3e4416b837a)))))) (q (q (q (q (q (w 0xa0414581370f8a 0x402080690212 0x26241d241098076 0x17f432086830466) (w 0xe040aa81571636 0x106c452828302d6 0x63451d84e50202 0x21f449b88e10316)) (q (w 0xdc4332866b10a6 0x30209bc0890642 0x62c138815702aa 0x2154332885310fa) (w 0xa0409d40c186e6 0x1dcc3dd87c90182 0x4242ea81370f8a 0x1a4044848d0256))) (q (q (w 0x42601d80010082 0x325c4218c5b0099 0x255c162833d18d2 0xfcc41b84c71b86) (w 0x46c01d80890ba2 0x31a42bf8dce809b 0x1a40268108826f 0x10601d80010082)) (q (w 0x36244fc8d191869 0x1f8c3f084cd0b76 0xccc1648c6a809b 0x104026800080d3) (w 0x2ad415982fc809b 0x17c42e18aa9089e 0x2e543ef857f0bda 0x1be4084c7d30fb6)))) (q (q (q (w 0x22436d832102ab 0x1f4c0f187b70fc2 0x1f7a0abc4fb0076 0x322c110821b17ce) (w 0x18bc1258257186a 0xc5c193832b0626 0x158a0b5c7d90eee 0x42433686f9086a)) (q (w 0x62c26f816b06ea 0x5b43e98089071a 0xdbc0aa41098fc2 0x4263f081090512) (w 0x349c37c8ab51959 0x1f7c14082890afe 0x29c08485d50182 0x78c04487e100d2))) (q (q (w 0x1f6c3bb87d10fa6 0xbec27d848d0256 0x10402681570236 0xc6a000c03b0002) (w 0x106353878b059e 0x75416283331495 0xd3c2c38cb0809b 0x209c69b8a61068e)) (q (w 0xc0c170864c814f 0x1fc429878d14a2 0x22cc4528665010a 0x32c203fc1050516) (w 0x349c2f682b31992 0x306225857f15aa 0x214c160886b14a1 0x22cc03f86651366))))) (q (q (q (q (w 0x334438180c11056 0xec3e0891b020a 0x45c6e1407f8ffa 0x1fc16880411986) (w 0x44168827014e 0xd1c1a7800e8083 0x1fc6d78a611a9e 0x1046d3882d104e)) (q (w 0x59a03fc001102e 0x370c1b08925021a 0x209c0c2807f05a2 0x205c0208da7105a) (w 0x1060c285010002 0x270a03fc977060d 0x144464c40a79992 0x402087d68183))) (q (q (w 0x133432e891e8083 0x42627d88090112 0x224084891b1149 0x15d2084c4fb1012) (w 0x3a411e858707de 0x18842f6412b89f6 0x55666488850596 0x55e115821d0a71)) (q (w 0x5ae28881f716d5 0x20b43eb81090075 0x20aa084c0010082 0x209c140828b0276) (w 0x5cc461810882e7 0x209c01d87d7105a 0xda000c0010082 0x1060ae819d0222)))) (q (q (q (w 0x4262888b7b1465 0x99439b83d70bc1 0x29845e68d4f0b1e 0x5ee5f788f30b76) (w 0x5fe258832101a5 0x161c2b58d4f06bd 0x36220deca61170e 0x2ec20ebcbfd1a1a)) (q (w 0x1daa0f1c3f9069e 0x5fc3b641eb837a 0x340a0f5c75f03d6 0x5746d7831702f6) (w 0x2f346a784991aa6 0x16ec27f801117de 0x5ee68784e914c2 0x6641b08d531a9d))) (q (q (w 0x13e20bdca6102f6 0x362444e8409099e 0xd8c4d1815d17fa 0x75c0f181c28407) (w 0x78e11e824702ba 0x78c1b081d705b1 0x30aa0f1cbef11e6 0x84626887371552)) (q (w 0x8443a584ef0a0d 0x3440a242118952 0xfe416c834f0422 0x9bc32488e103ae) (w 0x1d40cc819b06c2 0x8c4479823d03c6 0xec0f5817b0406 0x50a0ebc0010022))))))))) (q (q (q (q (q (q (q (q (w 0x1c27c803908fe 0x17bc2c38409090e 0x2cc40e385a90bda 0xb2c0cb815d02ca) (w 0x23cc1af83631692 0x261c0a141e389fe 0xfe42f8803909f2 0x17046cc856b038e)) (q (w 0xd745e681590b86 0x8f412388f3032e 0x12c4069403983c6 0x6740888a328287) (w 0x2fbc020803906c2 0x40f581d703c6 0x79432942118022 0x1d411888150212))) (q (q (w 0x2fdc42041e58582 0x1b1404781090e1e 0x314a119c2471046 0x92e2f685ef0ad6) (w 0x176c67484b11039 0x7a412585b70b52 0x8cc190865303c2 0xb04436868b03ca)) (q (w 0xd8459b86450c92 0x84403a819904de 0x7ac27f81e30462 0x75c00080110076) (w 0xc840a1882083cb 0x2ddc5d94143908e 0x75c0f2814283d7 0x1d540bd87ca8287)))) (q (q (q (w 0xe20ebc0010286 0x2fda01cc15d02c6 0x1bdc3e386490d16 0x1d40478b7b04de) (w 0x2cdc0ce85a90eea 0x91c5be803906c2 0x1efc0f182310496 0x75c3e584ff0f7a)) (q (w 0x401d81430eaa 0x36246ce41438022 0x2e1c2c385850e6e 0x1f7a0ebc5bb14c2) (w 0x7962bd857f148a 0x8463ed81d70fc1 0x1edc108817f0fc5 0x2cc20a1c1430faa))) (q (q (w 0x19da0bfc1c9038e 0x91c6e18117021a 0x7264588cc305a2 0x8ce47982118ed6) (w 0x5740b2835d02fd 0x44c188895f09fe 0x91c663868082ff 0x257c0bf83630716)) (q (w 0x4119834102f6 0x28a4340417b8022 0xcf428782cf02fe 0x1a6c26389571b86) (w 0x23cc119811302f6 0x36ba0bdc0110002 0x5fe1a087e11256 0x7c3d584870281))))) (q (q (q (q (w 0x1f6c0ad877900d6 0x792035c1130626 0x141c2ba86a512c6 0x2f8c0b4806100c6) (w 0x1ae27f87d300d6 0x17c36381e50ae9 0x9c43bc887d00ba 0x1ac0ce80751922)) (q (w 0xc4c50c82c903c2 0x13fc3e981130622 0x17418b80d280bb 0x5fc3f184b10fc2) (w 0x50c0bd87d50eae 0x17600880010076 0x13f43b281d70ed5 0x34e21786bc80d7))) (q (q (w 0x1e3413689731181 0x1d9c0f483bb10fa 0x1db4190876b0042 0x13f43ab875500d6) (w 0x13f43ab87650422 0x176000803b00ba 0x349a035c44f15b9 0x1d943b486ef0206)) (q (w 0x40e144828b0502 0x50e000803b00ba 0x210a0b4c1e90a59 0x2ff41fc417b837a) (w 0x5ec5f3857f0ab6 0x23cc0de8203047a 0x444047819c82f7 0xe459b82470d3e)))) (q (q (q (w 0x5ec4e6884303c6 0x23cc09d82810516 0x17414080110076 0x4ec3ef40398286) (w 0xa2c14080390fb6 0x4da01cc03b00ba 0x1d943b486370392 0x210a047c28b0eae)) (q (w 0xa2c41987df0d36 0xe4047814b0226 0x17414080010076 0xe427e81028073) (w 0xe6000803b00ba 0x299a02ec0210ecd 0x31d4598408f8a86 0x40e27f83f90016))) (q (q (w 0x4de3de83211029 0x50e47184e918cd 0x2c003800d0d3d 0x16bc06f85b082f7) (w 0x5fe2a08be681bf 0x7263478a710ae1 0x20b2053c0a70bd9 0x75e01c87d7037a)) (q (w 0x15c41c783fb13a9 0x8c40f141e58d1e 0x792101c60704da 0x217441581e58afe) (w 0x1aec6b181690a1a 0x20a441681e90406 0x5cc40b8809104e 0x29a0b9c4fd09fe)))))) (q (q (q (q (q (w 0x154446b40a79852 0x1a3c11e83f907f6 0x22142bf899f1572 0x4440a442038a22) (w 0x8841168157177a 0x16142c38b411962 0x13fc27e8827014e 0x1462053c511110a)) (q (w 0x8741c88bdd006e 0x1ba452d821f03ee 0x221405385390d82 0x13fc27e882d0a22) (w 0x1ea43eb87c102e6 0x43b0801103ae 0x1a6c41640378072 0x131a053c113104e))) (q (q (w 0x29c01b41738d36 0x401c87610fae 0x124c1ce82008003 0x52201bc0f10222) (w 0xe629c86e9043e 0x1fd2053c0010f9d 0x20c5044111837a 0x34c282841b0856)) (q (w 0x124c26c84e1020e 0x20e34a88e1091e 0x5a426e8aa70d71 0x7a421985430c02) (w 0x1ae4345808281a7 0x1fcc0f2850d1ac6 0x4443fb8bb901a6 0x1ee43bd87ed0fde)))) (q (q (q (w 0x1f9c5e087f10fd2 0x1fac05384fd09fe 0x1fd2053c0010f42 0x4241b040d380ae) (w 0x1cf40ae804103c6 0x7dc003404189de 0x13a4100853f0f56 0x23840418505073a)) (q (w 0x55c01c40838d16 0x177414285988073 0xe601c86c0820f 0x15ec2db8a230bd5) (w 0xe42a08a350bae 0x14143508903006e 0x10428884ff09fa 0x1fcc21980830dc2))) (q (q (w 0x1fd42888203110a 0x1f3c06987f71772 0x1dec3f687ef0022 0x1fa43dc87a10fd6) (w 0x427f87e709fa 0x1b740ac4011814e 0x2343fb40378b6a 0x1060de87ce8073)) (q (w 0x20e2b7856914e5 0x4143fa80410071 0x29e3dc87590fd6 0x1a2c4708ad31731) (w 0x41c62040d38866 0x1b8435c86cf0a56 0x150c21981e901a6 0x1394358878681a7))))) (q (q (q (q (w 0x1a2c5cc83e507ce 0x264c2c941078c4e 0x41c32486cf04e6 0x150c06984b9097a) (w 0x1fdc0f287f30866 0x1dec3f687ef170e 0x1ee43f881e90fca 0x2902084c7f50fce)) (q (w 0x105a088c18f029a 0x5a6470868b15a6 0x1504140885b0a55 0x5fa0c7c8d71a4e) (w 0x1ae4138852b0502 0x63c21481690c92 0x1dec3f680d30fe6 0x4044f740d383d2))) (q (q (w 0x63c088842901fa 0x1a2c08387f30afe 0x1f943bd87ed0c4e 0x14343fa87cf03d2) (w 0x150c5f387f28203 0x9c429582810a82 0x12f408086490d72 0x1043fb80d30972)) (q (w 0x2e743fa81090a1a 0x29c3f484fb0fce 0x1fc40f487590fd6 0x43d080110f72) (w 0x168c15686fa8083 0xc1a053c429086a 0x4061af80d38582 0x16d4083ca3307fd)))) (q (q (q (w 0x8041d584a10736 0x2f4c4428bb502d6 0x1fbc28087cf157a 0x400887f50a22) (w 0x15c01c41098082 0x13ec3f481050fea 0x1d643f581090f72 0x4602080010022)) (q (w 0x1f3a01cc4cd123d 0x43fa40419162 0xc4416887ce8213 0x16a42f141118226) (w 0xd040888d8c82d3 0x44401c87e88223 0xe600880010682 0x1f3c16881731b85))) (q (q (w 0x14043f781130223 0x440848039091a 0x46c088416b8002 0x42401c816b0fd2) (w 0xe600080110fde 0x44619e8cc31769 0x4440b5c7170f9d 0x13ec3fa87cf009a)) (q (w 0x13600080110072 0x10cc3f9858b014d 0x2ed42c381c8814f 0x5aa088c5111a72) (w 0x2f4c3e7416b89f6 0x34e40b5833d176a 0x13401c81090a22 0xdea000c0010022))))))) (q (q (q (q (q (q (w 0x96c1fc4011834e 0x2eca026c2270073 0x31fc3f140498092 0x31d2084c7dd0fbe) (w 0xdec1a4834310b2 0x13bc4748b4a82d7 0x89c10d853882e7 0x63e649876882ff)) (q (w 0x4f20dec6cd02b1 0x1e5c2f7413d801a 0x76415d41d78b86 0x2b042f841e383aa) (w 0x15f2100c8e103cb 0x2243ab42038362 0x86c18942118fa6 0x93619c80108467))) (q (q (w 0x722132c3790001 0x20b5c57f02d6 0x10cc0b9426b86f6 0x10d45a586ee8507) (w 0x2e2c40985091876 0x9bc324862711c2 0x13e41fe85750462 0x31d427485cd0b86)) (q (w 0xac415585f10bda 0x15fc0e483790502 0x6c40d6803b1716 0xa16000826b034e) (w 0x22d2143cb4b0e75 0x1a8428484e9137e 0xa46312885312c6 0x6b414882870ead)))) (q (q (q (w 0x2f6c01d81a71716 0x99400082810362 0x9963eb826b050a 0x10846938ab51805) (w 0x6c41bb851d18ea 0xd242bf816b0392 0x148462a416b8686 0xa1663a810304d7)) (q (w 0x5ae000816b04c9 0xafe00081b106f9 0x1424351886d0211 0x270c28887d717b6) (w 0x17c42f684e90b6e 0xc5c61a85870392 0xd340b583430692 0x72615f800104ca))) (q (q (w 0x17c0bc81350339 0x3a41f7405f82b6 0x1a64130837700be 0x9941a48343050a) (w 0x269202fc1c90002 0x23ac09ac5ed07fa 0xa14131869900be 0x7241bb83430692)) (q (w 0x2cc202fc00104ca 0x315429083f90016 0x105a0adc2a918ea 0x14443e981091116) (w 0xc5c2f685b71386 0x96c2b9805f1716 0xaec34c83e304c6 0xd0c0e4815b17b6))))) (q (q (q (q (w 0xec132834d0692 0x17e3eb816b0002 0x10820adc1b11559 0x56c1bc88dd047a) (w 0x40c63a839682d7 0x4a20cec1a71666 0x1140a384a916b6 0x13e40b3838f10ce)) (q (w 0xbcc118836106ca 0x286c60385cd05ee 0x23cc46f84e91992 0xa042bf85f10bda) (w 0xac4155819d1716 0x17c50b815b02d6 0xf02094c0010076 0xfe20e4cc75072e))) (q (q (w 0x98663a8b31072e 0xd0c0e482658d4e 0xac4155819d0252 0x4a602f800102d6) (w 0xaec11e8c7b0d31 0x441bd83790362 0x4a402f8001142e 0x1a640418b3082d7)) (q (w 0xdf40b282859346 0x69c0ce838b047a 0x237411e8284833b 0x5ac1a186a719f2) (w 0x291a142c00100be 0x67414288dd0686 0x17c000816b0686 0x5ac1a4801082d7)))) (q (q (q (w 0x23c6df40118002 0x1da4399876d09de 0x8c42bd88ac811f 0x5346ec83631b52) (w 0x1d720cec2910316 0x2e2c5ed819d011e 0x14f442e8b8e811f 0x2504312839d12c6)) (q (w 0x1c0c4a88c591696 0x20243b0882b0e86 0x285c28088d9011e 0x86c1bc82811716) (w 0x4458e8379044e 0x17c094816b0692 0x702008c0010076 0xc441878a7d021a))) (q (q (w 0x2f4405f85ec80bf 0x17c2047c2ab0afe 0xaec1318699026a 0x9342808c6b011e) (w 0xde41bd81b1142e 0x23e00080110672 0x1d7c3b684b10f3d 0x4a60c787690dde)) (q (w 0xce408d8c9b0625 0x44047824d0a02 0x349467940118002 0x170c27c851307d2) (w 0xaac62a88df0936 0x148c2218d2711ae 0x15fc2f885ed090a 0x174a047c0110002)))))) (q (q (q (q (q (w 0x1f7c03c84410962 0x1edc37c87e30fba 0xaa42f689c3126a 0x28bc61a825b04c6) (w 0x1f543eb837d0502 0x285c1a6813589f6 0xec008849b035a 0x26920b5c08f0002)) (q (w 0x1a642f885ed07d2 0xde40d882bb04c6 0x5bc443419d86f6 0x30d42c385f109d2) (w 0x13ec3ea84ff0eae 0xd0c1a681350362 0x23c0b5819d0076 0x4d63eb80010022))) (q (q (w 0x6b450b885911b9 0x17b42e18bae82d7 0x13fc3b5857f1b4e 0x2e4423416f82d6) (w 0x17b446f88870b86 0x2b2c2bf8da709d2 0x177c479816f02b6 0x4d40b5801109f6)) (q (w 0x34ec2f640b98002 0x2e4410857f1b4e 0x4d40b5801109f6 0x55465840b98002) (w 0x5ac05c882d1b4e 0x2e60088001026a 0x237434c808317a5 0x2aec50b8cf90092)))) (q (q (q (w 0x23740ce40498936 0x4405c80491b4e 0x5ca024c1350002 0x290a041c44100f2) (w 0x13fc3b540b98692 0x32408287ca826b 0x213c2548821026a 0x55650b84fb1b5e)) (q (w 0x4a42a1805d0269 0x13fc27d87690eda 0x12c4220870e82b7 0x4146b980c90522) (w 0x56c27d83671ae2 0x20c380416b8076 0x5ac3a0816f903e 0xac4113815502b6))) (q (q (w 0xec27d83790502 0x12458e8349142e 0x20b20aac0110002 0x7a41188829027e) (w 0x4144aa826f03c2 0x1d8452886250c8e 0x212427d881709fe 0x254403c80b91056)) (q (w 0x5543e087610e06 0xec00884ff142e 0x40248b1d0692 0x1d5c38b81348093) (w 0x2e627f833909f6 0x31dc08b8925075d 0x13ec047895f12ae 0x285c5e883790556))))) (q (q (q (q (w 0x402483390022 0xd844928166811f 0x285c047819c822f 0x402483390022) (w 0x1d040b7875e811f 0xce41bc413f8f4e 0x23c02481558562 0x4e4189415b8002)) (q (w 0xdec113821b07a2 0x1f7a0b5c33906f2 0x20e37c873b0106 0xc4c42380f10119) (w 0x257c1bc85cf0436 0x13ec05c816b0106 0x23c19c8a17163a 0x440ad80010092))) (q (q (w 0x2c740ad813f0076 0x4427f84fb011e 0x40248339142e 0x20b420987d68107) (w 0x20ac424827103c2 0x2d2c312864702aa 0x23c58e870300f2 0xce450b87430ec2)) (q (w 0x20c3d480010092 0x17ba000c01109fe 0x1262e480119aee 0x20e479823b01cd) (w 0x343a046c15d12e9 0x322047c5bb1aee 0x1fa405cc0f90966 0x99c00087590e3a)))) (q (q (q (w 0x2e441040e789f6 0x13ec047813f89f6 0x23c39782670002 0x13ec13380010676) (w 0x170c4de865a82ab 0x207c2f885ef0b16 0x56e28388bb09d2 0x227c0c583bf0fa9)) (q (w 0x1c0403c815b0d56 0x3463a81bc82b7 0xaa4157833102d7 0x5be0d7837d06f6) (w 0x2e4410881b02b6 0x56e1338001085a 0xc442e1821d1a95 0x22c4647824b062a))) (q (q (w 0x32438d80f105a2 0x43918729085a 0x5540ad872f04ce 0x32627d82670002) (w 0x13ec19d808f0269 0x1762a1805c82ab 0x1db427d87690252 0xde40eb8a2a8253)) (q (w 0x28ac0708bae82b7 0x4a40ad8331066e 0x55427d876502de 0x4d413380010192) (w 0x12409e40c98192 0xdec0d982af0552 0x2e438d40e18d3a 0xc420aac7d50253)))))))) (q (q (q (q (q (w 0x32141b0892518ca 0x56e1bc837b0366 0xcdc0b7cc8f0781 0x2f440aa815b0662) (w 0x55419d80e082ab 0x2f4427d82670002 0xcdc6d040e18192 0xb440ad83610662)) (q (w 0x3843ab81351986 0x3245e882670002 0xde415a81b28193 0x20cc0bd40e186f6) (w 0x32606480e682ab 0x2052073c3a11079 0xa0a0bdc7210982 0x2f7c432817b0112))) (q (q (w 0xcc45e8816e833b 0x10cc45a416f866e 0x214c35085070a16 0x6f63e98089050e) (w 0x141c274823b13b5 0x22414388530d42 0x6f65e881bd0fa6 0x9366308db913d9)) (q (w 0x9342608cd90dd5 0x302c214843510ca 0x214c35084ef02e6 0x2f7c0bd8089050e) (w 0x99c000816f037a 0x2ada0b7c3370662 0x1cfc500881301e2 0x10cc45a8506837b)))) (q (q (q (w 0xa1c42982910d42 0x4f40ce81bd0112 0x6cc14082a9055e 0x3841bd837902b6) (w 0x5bc5e882670002 0x17b42628b6e82b7 0x4f42e48a7f0bde 0xde40d982a9055e)) (q (w 0x5be19d8bd106f6 0x99c000850102b6 0x1d5c6478bae82b7 0x676198833b066e) (w 0x165c2bd8dcf0ead 0x130428586a512c6 0x1220dec0010e26 0x2ebc0de876d02de))) (q (q (w 0xa0462882a9055e 0xdec1bc87690366 0x1d740ce800101c2 0x1842024c26702b6) (w 0x6bc5ed40e1991e 0x31dc041815b91d6 0x142c27485f1001e 0x62c42986a10a0e)) (q (w 0x53447980e10112 0x77c25340839a5e 0x17c42f7800f0616 0x302c20c84e9073a) (w 0x2162007c8f30866 0xd7a070c23b02e2 0x676366816f87f2 0x1a84007886501c2))))) (q (w 0x62c31288530d12 0x20c254817b0112 0x44798d2f029a 0xcdc19d833104ce) (w 0x1f 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1425561),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,35727181040999345600740470226294267935),(8,1121530461996646552),(11,411078048925814595148352666896638757109794),(16,133606166216734),(27,1094498968627798194),(28,1026919682966642856),(29,1425454),(32,1094480274849611840),(33,954875282531164297),(36,62266800977611458081464367),(38,1049464069583937707),(43,16712098023),(46,8965829255092004266014),(47,828762948696744074),(50,8966180596340978229422),(52,1094492919233421465),(53,1085497267870900369),(55,828762946549137542),(56,66498447125093785481150608),(63,16624574905800796888285198),(70,842274847291859101),(71,1121529912240832664),(80,932341891634380959),(82,927837191354318991),(83,7084328900371753328704),(91,8412526040113757683728),(92,53332152672281),(95,1103507265045233832),(96,73450766901234358413500550),(100,7637776292115491848239),(103,1121528813870317752),(105,1396214294466838550),(111,9003105606937009897652),(115,8855473044873370263623),(116,13758734493),(127,132506453680328),(128,11437823592292419944470),(129,1026919682631073951),(131,8966135546051120488582),(132,113648177709826069249294392),(133,5903674262249740066958),(136,73450766865197864813133888),(138,12618036865563303231567),(139,842270997457633426),(145,824246153117778006),(148,837753100084895775),(149,968376735832973450),(154,16242040862),(155,9150512902143969075257),(157,16175104176),(158,8412544060560386654376),(159,1089984915786948633),(161,34155733468823776118898735),(165,1974448),(167,123615100178952994481725446),(168,1085463728873529489),(170,1080962878159519856),(171,127008761127081),(172,1094498968627724434),(173,594277717377989184770898927697),(180,9187573050975391776947),(181,8966144558197707735208),(183,8412557569709867106472),(185,436893146400661518),(189,9150512885652569923662),(190,963870386016215063),(191,127008761061545),(195,6288294709540321106910483858055195),(199,8855148803289835233310),(206,1026923531458674856),(218,1022419931696873606),(223,2900067),(224,91819019944070),(225,94018043199622),(226,98416089710726),(227,124804368777350),(228,62266579603179472071934108),(229,14905419600110310195234),(230,92918531571846),(231,95117554827398),(232,99515601338502),(235,1094492369544732853),(241,1080963428250927248),(242,193529884975184),(243,193520556769363),(245,136355684122803),(256,235861082644560),(257,1085473625417654417),(258,1035927981128999046),(259,1035927981531652230),(260,73450139590326567721648266),(264,927843788423290895),(266,4169432588352093814832),(281,828762948629766294),(283,8892118868581690892434),(292,837765199746654346),(293,134156727795883),(297,3579082725447916797974),(298,824254950418882710),(300,18112759891526742782501742838389424141),(304,927840490828923018),(306,7600900830466244149405),(308,3288653839),(309,1031448571965456556),(323,1288131758478581774),(350,1080969475564880016),(353,168228769128466),(372,132506453745868),(382,8892357578604334612625),(388,6899915550115562381482),(396,8117346603139205382289),(401,9039999101134763229350),(426,1116998273120780440),(428,1116994424628682904),(434,86871888846983),(453,12550774938),(460,136904567341208),(463,436896997912944662),(465,12027736546106405347334),(467,1121528814205477009),(468,7674777890850203615367),(476,569517707961641409315949715604),(479,133603213631515),(480,68915671611059932532818076),(484,102816082665619),(487,1121502422369714342),(489,83571004612695),(492,132504641470601),(501,1099011914909532372),(508,1026919682631098536),(511,15168282794),(515,435806883542358030672054009992),(517,8154384215269987958920),(521,1094477526137757862),(530,8523413689380864647334),(534,136353804386393),(536,133051108237399),(545,1085492868750647503),(553,128106460790951),(554,131955422773392),(555,959381633421082768),(558,13873536877025380991032),(565,134704335896755),(571,14564352151),(574,106115221545133),(576,133605831155925),(581,134156727574675),(588,16376537261),(589,106115020071065),(598,122408203798455938494070850),(602,1035941177416278159),(612,1121521666105204940),(632,123314123386407213708361757),(649,16242229475),(650,15838961803),(665,9150548933146991378588),(679,1085494518957662409),(688,1117024664621465768),(689,1945608370707357710),(690,1117020816129196200),(691,9150666051479267508390),(694,96768768655499),(705,132506319282349),(717,96768768532615),(723,102816082534539),(732,204517015191604),(743,8966081492959786098834),(751,16712081601),(762,4464580488031405129753),(763,14499438098204019736582),(765,14942159955973048975366),(766,15089733908562725388294),(769,3023169),(770,235851754471504),(771,3547439),(772,1099011913835569335),(774,3350793),(775,3318029),(776,927840490828922958),(777,3514641),(778,3547409),(781,3449113),(782,3514649),(783,3547417),(784,130307363135666),(787,3514655),(788,1589819052812132374),(791,30225396227354094496661532),(792,106694787972989069063086094),(793,3187015),(794,102816082608267),(796,2068969203979630533421375311396870),(801,7822338331537795268742),(803,3481903),(805,34155991687194967395319822),(807,3055923),(812,3547447),(813,963869287847886934),(815,106115221545129),(817,80273610948675),(822,3547457),(824,1999089),(825,14942313105852063088706),(826,102816082608270),(827,711649014735487006),(828,29319845686895725909368849),(829,15052993570294320398402),(832,133050705985670),(834,164713781428663573040849641862955673337890),(836,3481935),(837,3514703),(839,129757540368588),(840,3449175),(842,3514711),(844,13557440685),(845,8966144543354501931158),(846,136902151168176),(851,12550643851),(854,35364769950886800243834932),(857,4169450606599229603919),(858,3449191),(859,1400676665629884454),(863,11142297321521979711530),(865,1085492868750647441),(866,1116972981198831736),(868,1121523315976560841),(870,1026919683100868776),(873,222109201236019),(874,16711983320),(875,1085489020191482032),(882,129754184671371),(883,1896081970556502072),(906,810742502202212376),(922,133605831188693),(923,1121521666105114777),(930,9039899958162292932664),(936,1035927981732978822),(937,55501394696090505140790205554872418334),(951,125359158403281),(952,12988012083498749386766),(954,819735405792378934),(956,102264380407942),(958,864771402066083904),(959,4169319985712931749905),(961,927821796849270862),(965,80273610948704),(966,3383607),(967,1022417731398590602),(969,1292595222710714416),(973,9187573055373639614641),(974,6899902035466106880046),(975,4169432588351825117201),(981,1802413),(982,16712098033),(984,586850075887736166076705276042),(986,1044962121035997319),(1062,12322934001327489499206),(1064,3383655),(1065,3383583),(1067,176473696845846),(1070,1117019159009239136),(1071,1117019161626460249),(1072,69518842983037269615321177),(1073,1445681871819456526),(1074,1117024659184681049),(1075,102816283811987),(1076,157784281120816),(1077,12550815771),(1078,3449209),(1080,4464634540573453647920),(1081,1697919189174255696),(1082,299616552525258935523852427281),(1083,1117012018828288152),(1084,133606233923782),(1085,1026940026482163865),(1086,3383599),(1087,4464580493531446706232),(1088,36574175471427284195803161),(1089,4464634536726706651192),(1090,133605830910133),(1092,34155733486838173420216342),(1095,3088743),(1096,8486430115490425069607),(1097,3481959),(1098,824256599686439062),(1099,100617260703894),(1100,3088695),(1101,74962256293719262832951494),(1102,16711909557),(1103,3547423),(1104,12550619179),(1107,133052987965608),(1108,828762948495417479),(1109,1094507215367856330),(1112,133603213631658),(1113,1441214007528063023),(1114,1080949679992873053),(1115,2482463),(1117,1585329197751664657),(1119,1094477525801844870),(1120,11437526296992653131814),(1122,3023207),(1124,36574175493949131160223792),(1126,166578092195854),(1128,1288059732078305294),(1129,9187577559523492823249),(1130,16375980203),(1131,16175136976),(1133,136905506832562),(1134,869297544836251801),(1135,1062974868466008232),(1136,3514721),(1137,34155733486838174628380719),(1138,176478126571600),(1139,3449143),(1140,157786428899408),(1142,3579060207452397428761),(1143,1445681871819423758),(1144,31435871654542306642878486),(1145,229),(1147,2398324453952576495638),(1148,1292563332980850710),(1149,1292563883072208918),(1150,1876188),(1151,2810143),(1152,3247018808627060531226),(1153,3383639),(1154,1445722007819452472),(1155,3209985700644520189978),(1156,69519986937908557633470598),(1158,1891538234929102862),(1159,26599578134329822517215302),(1160,106114617548960),(1161,9150548936445525671993),(1162,1040432131183337622),(1164,2892119),(1165,1116998272918749241),(1166,6899915550115495256198),(1167,136905506881720),(1168,869297544769192109),(1169,16309330098),(1170,12550815883),(1172,1589797059895279630),(1174,102816149790886),(1175,129755929600175),(1176,132504104665263),(1177,136905506963634),(1178,133606502359210),(1179,3383631),(1180,4169401058206027431950),(1181,1085494517078286505),(1182,136905507012824),(1183,36574175471422335386845231),(1185,2941271),(1186,3247018808625449869326),(1187,1044962120432017583),(1188,1040432130981970062),(1190,783706608773414958),(1193,16309330130),(1194,1771099121151404851214),(1195,68915671624570731414888598),(1196,74962293209726508034556072),(1197,102816619602090),(1198,16711983288),(1200,132505715417264),(1201,3481969),(1202,72846488431799447537066040),(1203,1094477524124123270),(1204,131955691233424),(1205,106115288604832),(1206,1441187618644942865),(1208,7084382987553988771984),(1209,12549775403),(1210,102816753819802),(1212,73450656099160081632133255),(1213,16616688737389691836617105506075492358),(1214,1693488165703065656),(1215,455616342022563348727372857480),(1217,1116998270905163831),(1218,1085497266461565104),(1221,13872496542762075086873),(1222,13208332681418425950255),(1223,1933429),(1224,15167873163),(1226,8892393606303452627088),(1227,15167774859),(1228,36572404372303933834919974),(1229,11806461178466844139537),(1230,13577312602189237444625),(1231,16175087786),(1232,1508768004556062768),(1233,1089973926376145066),(1235,102816149790862),(1236,1802357),(1237,16376537308),(1238,7084261359569871495198),(1240,34154552728568326877552662),(1242,14765433011),(1244,96218677321870),(1245,958573),(1249,1117027414004564148),(1250,13208954238642357551174),(1251,684599925757370391),(1253,8560226104488653357120),(1254,1080959577744744497),(1255,8855301948225745174700),(1256,6715326495140123959319),(1257,1026942225639637192),(1258,74962293209726508034818248),(1259,1116998273120706712),(1260,13872496542762007986201),(1262,75264635363109006095352008),(1263,1693488158186733624),(1264,8486326530506415587462),(1265,842273746773524627),(1266,9150454355355659141272),(1267,8539496118570289373311757392994342),(1268,1094477526070509718),(1269,1094477526070542490),(1272,133603213631642),(1273,7121276478999942758446),(1274,1585320401323089945),(1275,1121530462063894697),(1276,136905573990569),(1277,936861984002801742),(1278,3247018815222519644182),(1279,3579064714899308666909),(1280,436897544447172630),(1281,1288077324264357913),(1282,1094498968359362743),(1283,828762948898046099),(1285,16712097885),(1286,2066283061724846407694),(1288,206716307021912),(1289,1121528813870252208),(1290,3579064714900986707990),(1291,106115221397657),(1292,1094475876803010707),(1293,134702725243050),(1294,3579064711049407315990),(1295,4169450606599229636687),(1297,1094504467327066318),(1299,1085494518957400233),(1301,8892199937224012447774),(1302,3579064711052628934726),(1304,2066283061724846440470),(1305,1094477525802115206),(1306,34156139369260889183813712),(1307,1121528814205984976),(1308,4464503924087350042638),(1310,13577312604388730871887),(1314,111225344855148633803726895),(1317,8486331036855090659496),(1318,1974365),(1319,130307430449352),(1320,1288077325875011610),(1321,13208413754460270772294),(1322,824254950418858126),(1324,1040455771153162409),(1325,8966162581944348033224),(1326,8560329705974331457736),(1327,1121530463808970968),(1328,16712098028),(1329,100949475365906288218857546),(1330,136905507045596),(1332,75264635363083714307678358),(1333,29319845718421472788291606),(1335,136903694680245),(1338,4464634540575601393744),(1340,1288072926217846801),(1341,136351187296376),(1342,101167352135815),(1344,1121529912375042229),(1345,102816619602074),(1347,8117508750867732578449),(1348,128104850071694),(1350,12952477745),(1351,12618009843415447429145),(1352,792729753094414482),(1353,132506319438028),(1354,1693474414291255352),(1356,4169432579004432842800),(1357,129757540491469),(1358,136905372663977),(1359,1445717609303113776),(1360,16174096465),(1361,1999021),(1364,125359158263965),(1365,1085497264984948905),(1367,14765629613),(1368,1094507216106086601),(1369,132506990485703),(1370,132506990485680),(1372,133606502359242),(1374,133605831139541),(1377,133605830860978),(1378,133605830877365),(1379,62871706699349633019265160),(1380,127008761258150),(1381,1974492),(1382,1417309),(1384,12550815917),(1386,132505111208081),(1387,4169450602750334599185),(1388,1288059732078313497),(1389,235851754438736),(1390,129757674610888),(1391,1121529911972421813),(1392,1999053),(1393,4169450602750603296816),(1394,121509726724252),(1395,157240564899854),(1396,1288077325875011598),(1397,106115221397649),(1399,106114684543133),(1400,1094477525197996179),(1402,74962256293719262833090758),(1403,1085492869287542984),(1405,100067437764751),(1406,2066283061724846432270),(1407,16309256373),(1408,16309387445),(1409,136905506562221),(1413,129755929501835),(1414,1116992773347090489),(1416,102816284008602),(1418,102816283836555),(1420,932347939015483537),(1424,792729753027223687),(1425,12550791322),(1426,133606166700245),(1427,1085463729074946190),(1429,8486322025257252274310),(1430,1044962122311000233),(1431,133603213615274),(1432,124258639757450),(1433,106115020095641),(1434,106114483224721),(1437,14765400237),(1438,1049465169229701263),(1441,1121529913046163637),(1442,869295894964723857),(1443,1040428282691272873),(1444,12550750355),(1445,157232243384334),(1446,91280688606964826207805454),(1448,1103514961828012178),(1449,1657454962584191024),(1450,1661885444017373222),(1451,571996609764109550677930729494),(1452,1117025214175502509),(1455,98416425255046),(1456,8966135548799832473746),(1457,1040432681274695830),(1458,788210208669253766),(1460,69823804979450584575099014),(1462,1612398074918617126),(1464,16376299676),(1465,15369437304),(1468,132504104665261),(1469,127008760782983),(1471,828762947891486858),(1472,1035927976296177703),(1473,134154512908384),(1474,1121529913046163639),(1475,16712098018),(1476,8892199938323725557814),(1477,927828394320977935),(1478,12322888959833724805134),(1479,13577312602188029493265),(1480,12617969311018801094687),(1481,1121530463204548777),(1484,12322934001327489499150),(1485,911186135677808726171221499951),(1486,7600923336362504347663),(1487,1089968428347293712),(1488,8117076352522315751472),(1489,8929093425371431690386),(1490,68915892971992665942253714),(1491,1026922981702860968),(1492,8412526042313250930856),(1493,102816149790890),(1494,102816149790893),(1495,810742502202261534),(1497,136355684122804),(1498,864790096045736000),(1499,824256600088977543),(1501,4464634536726975152184),(1502,8523413693231168536710),(1503,133606166544550),(1504,8486466149785069477952),(1505,133606233923750),(1507,101716571013289),(1508,1860043827621675046),(1509,121510397894802),(1510,1099011911687856274),(1511,1117025760575856811),(1512,1876124),(1513,15168135341),(1514,15168037037),(1515,102816082665626),(1516,102816753819818),(1517,1080977169931051089),(1520,36574175471427282584936465),(1521,12483526749),(1522,1860030631871332366),(1523,16175136944),(1524,102815948292235),(1525,16376422571),(1528,1017926778034184330),(1529,124258371461295),(1530,102816753770665),(1531,100949106403997718168330257),(1532,36574175493945280184918033),(1533,1040455770549117063),(1534,16712040629),(1535,1040432681274704047),(1536,828762948562706598),(1540,1067480117562171565),(1541,1585329197751697487),(1542,13577348635934797389872),(1544,3568255358670103675185909797356260992454246429),(1545,134705611301043),(1548,74055672654513127193706652),(1549,1121528814205984944),(1550,16712081589),(1551,1121528809910419486),(1552,136902151110825),(1553,75264524628591469214933137),(1554,1117024664621359272),(1555,133606166700233),(1557,1802445),(1558,9150454355355390812312),(1560,132502896615566),(1561,119311374590104),(1562,102266662387880),(1564,106115154485424),(1566,828762948898119827),(1567,132503567728809),(1569,114912791191690),(1570,125909249671372),(1571,1876174),(1572,16175112368),(1573,136905507012792),(1574,9187573055373639614631),(1575,1094475325906346131),(1577,1099011914909589718),(1578,1062973769357050028),(1579,106115221414045),(1580,927820695659610193),(1581,1117025763930808425),(1582,564555066033151200969620537478),(1585,12550799535),(1586,711654513434615946),(1589,968375087236792473),(1590,1085495068780265643),(1591,8707408191678040375352),(1592,1117025764669554861),(1593,130304678707373),(1594,124806650757288),(1595,8412557571359201657000),(1596,68915413320611904489603206),(1597,914333540103209116),(1598,9187451429043555442858),(1599,13872496542763753201720),(1600,8929246549407895470222),(1601,842269348726972551),(1603,896317493198766215),(1604,1094477526137757831),(1605,34156139337732942140547119),(1606,1585353936427745310),(1607,136351992701101),(1608,101167351849095),(1610,1040432681274720431),(1614,8375664084311025746090),(1615,1121521114201645228),(1616,616567892008974100318041473176),(1617,132506990706864),(1618,136905372475576),(1620,1089984362675576847),(1621,1085492866602860712),(1624,98967590600800),(1625,31131869213123432016953358),(1626,569508638951742760314328186927),(1627,9150620988537844391975),(1628,1085495067438227601),(1629,12322780866295170981919),(1630,11437373169657520111647),(1632,106114684543121),(1633,133603213631661),(1634,1441187618913443865),(1637,134702725259445),(1638,927794302950825999),(1642,106114617442449),(1646,6457081089160232771719),(1647,7895918079570966880271),(1648,7896017208799139078230),(1649,74962256293718159898493070),(1651,96768768458891),(1652,8523413693231168536719),(1653,932345739992227975),(1655,8892294512816187367510),(1657,132505044361386),(1659,96768768655375),(1661,96768768688167),(1662,963885233048445062),(1664,1085473625216540847),(1666,132504909906065),(1667,963832448436281361),(1668,133606166569126),(1671,16712098012),(1673,14765465781),(1674,36574175471427284128694297),(1675,117658415185998),(1676,16712097965),(1679,1819651069019217958),(1680,7896075755043464855568),(1683,16174940336),(1684,7896026205551489368087),(1685,1292559484488859662),(1686,8966158068998334627974),(1689,15839207605),(1691,1121529913180356765),(1692,133606166421685),(1695,10552366373101231136782),(1700,102816216883354),(1702,8117409660680814149780),(1704,1734183115005848895502),(1707,188022327369750),(1711,932341341543014539),(1713,108202661326189092844003375),(1714,119311374639259),(1715,136905506840755),(1718,932341341542989959),(1719,13577893641308697395248),(1722,995398333932773533),(1723,9187577548526832779416),(1725,788225053955334286),(1726,842269349196734606),(1727,6604722588596890099850),(1729,1288072927291629590),(1730,824254950418817166),(1732,136903694655641),(1733,1121529913046384852),(1738,1121515067357462592),(1756,136355347628144),(1758,16174678097),(1759,4169432588352093806640),(1765,134702188167317),(1767,129754922934453),(1771,711654513434574991),(1772,1080949679992332315),(1773,569517707998579937309006938246),(1775,30225396249871542810591260)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076578 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x141c28584e902b5 0x3860d78b348107 0x9c42a481b90c71 0x1f8c440828d0b32) (w 0x1441c186f90fbe 0x62c20b80f301ea 0x24dc4b1871b031a 0x1a843528607113e)) (q (w 0x3840418bdb0d56 0x30d404482670002 0xaac4ca40518fa6 0x20e07480e10b16) (w 0x1f8a028c051186a 0x1440adc71b0982 0xcec19b8501001e 0x417d83170662))) (q (q (w 0x9c2007c04904ce 0x146303889f1a7e 0x6e61318bdb03c9 0x130437541bd8106) (w 0x14240bd84350e1e 0xaec2ef8a4d0a0e 0x1aac0de82670002 0x77e1bc837b035e)) (q (w 0x179c2f88b5310c9 0x142c28484a909d2 0x77c158822717b6 0x2e2c02886ab0da2) (w 0xdec1bc81af0502 0x1241338001001e 0x17b401089c2801f 0x2b5c440857b0ece)))) (q (q (q (w 0x1bbc0c7876917b6 0x1db407080830982 0xcc419d8337175e 0x43898049062e) (w 0x1d4a028c00f04ce 0x1aac3508607126e 0x1d9409e8263037a 0xde4140837b035e)) (q (w 0x77e2a1879e831f 0x14f43b687670982 0xc4c24f84a50bce 0x63c10d82270a02) (w 0x43898a2b0ed2 0x6bc37783790502 0x183c0e5418f86f6 0x93c10783f500ce))) (q (q (w 0x2c4057841700a6 0x185449b827104de 0x142c35586a10c0e 0x78c2ef876d0982) (w 0x1bbc21a818f05ba 0xde40d782811716 0x1240b6805106f6 0x1d3c13380010e26)) (q (w 0x3e007875d0ec6 0x62c0a6838b0f9d 0x1422024c6ab113e 0x1260538049159a) (w 0x27a43e74051976a 0x227c0c687f501e2 0x10cc4e540538d56 0x14c28540678852))))) (q (q (q (q (w 0x8ac3fb84c100ce 0x1c7419f8223043a 0x1f3a029c2670002 0x13a426085070c62) (w 0xbd419a85ef0fee 0x1c743f3805300a2 0x3240078759173a 0x1f9a028c2670002)) (q (w 0x3c3ac8b9d0092 0x2a0c3e740498192 0x1fca029c18b029a 0x141c21984e91596) (w 0x29bc3fb40a78a16 0x1a8405384a90982 0x1c743f3805310a6 0x3240078759173a))) (q (q (w 0x14e02882670002 0x78413988a10f9d 0x62c078814d0626 0x29e303889f031a) (w 0x1fcc37d82b31a4d 0x142c2148433086a 0x36543fb418f8fce 0x1aac0c784a90982)) (q (w 0x1240298bb5014e 0x1d645ce871d00a2 0x99c00080c9001e 0x12619a8a6e801f) (w 0x2f6c20b83e30d31 0x1a8449b80e10106 0x30d43538b3080a3 0x9bc118805118ea)))) (q (q (q (w 0x14614086ab0c0e 0x98c3878bdb18dd 0x30d2029c0e10106 0x14403e805304ca) (w 0xdf418b833b085a 0x99c00081a318ae 0x1eaa028c4ff09fa 0x1f843ee85871446)) (q (w 0x13f43ea8937171a 0x14e3508c8f09fe 0xaac6388c190be1 0x14a041c58b0932) (w 0xaa466040538676 0x14c0418bda814f 0x29c02884ff0676 0x64c1408b4c80a7))) (q (q (w 0x181c029837b06f2 0x323c37c40538d56 0xcec047870c8193 0x14c053807d0192) (w 0x40288bd10206 0xdf2028c4fd04ce 0x29c27f81a3037a 0x20c5ed850a80a7)) (q (w 0x6e434e4083885a 0x14c041833b194a 0x14e27f84fd014e 0x141c27488fd0205) (w 0x14c38a865b0966 0x13f4133800100a2 0x14e64787d280a3 0x14c19d808f1025)))))) (q (q (q (q (q (w 0x99c00080510c22 0x1f82028c4ff09fa 0xdec0c98311058a 0x13f4028833103ae) (w 0xde40c9823280a3 0x146028833706f6 0x1fd2029c707016d 0x24dc5fb87f10222)) (q (w 0x1f9c21a850b0d42 0x438e84b309fe 0x13f402887e904ce 0x3440764083801e) (w 0xc640bc836109ea 0x2ed403687cf02ba 0x23e0d082670002 0x1bec047808d0f9d))) (q (q (w 0x20e00780510106 0xd6c2dd88d50081 0x99c00087f5176a 0x13e2020c00f00a2) (w 0x2f342d9840908c6 0xbd469982ef0bde 0x14404187f50082 0x173c3e74041801e)) (q (w 0x20e27e87f51432 0x10600780510082 0x1fd43e7824b1161 0x1fa425988830b6e) (w 0x8ac3fb806709fa 0x1f9c18b833f0446 0x99c000871d09fe 0x20c020800f00a2)))) (q (q (q (w 0x2192007c00f00a2 0x141c284817b0866 0x20445f0880e8083 0x14639088150dfe) (w 0x31c2033c6cd1265 0x8c4f4408383b2 0x47c09281c6811b 0x204c21a870c811f)) (q (w 0x32628f8536816f 0x386350843517c9 0x446366800713c1 0x47e005800718f1) (w 0x1be20bcc4330fa5 0x1f8c3ee87df17c2 0x68644f8562831f 0xc44189821b18ed))) (q (q (w 0x4420dcc8f306f2 0x98c15d4111866e 0x72e0868a06837b 0x1b320ebc5431339) (w 0x292c1648c7504d6 0x796113853883c7 0x2334137420f83ea 0x8ee2148ada8467)) (q (w 0x207a126c36d001d 0x1c6a127c72d0966 0x32a4386418f831e 0x9ae17d89d084cb) (w 0x42a141c16117d1 0x35c433410b833e 0x4ae141812a850b 0xc8a148cc4912b1))))) (q (q (q (q (w 0x76c61142bf8a46 0xe4422b41db855a 0x48408e81c285af 0x48612f83f8823b) (w 0x6e216cc33106f5 0xd7a088c8f30222 0x355c3fd41b998ee 0xb760f6892c85b7)) (q (w 0x1f5a185c1fb0acd 0x11218cc7d50962 0x21fc3eb404587b2 0xa34384431b8fc6) (w 0xa745ff431d907a 0x9343eb4323866e 0x1b342d843278076 0x2a8c2f68c750a42))) (q (q (w 0x1f7c0ef87dc8657 0x1dc2fe41df8fc6 0x207c258882a80ef 0xc643f1432f908a) (w 0xd1e14e837e867b 0x1de07a80f300ed 0xd7a079c47d0d99 0xfe207ac30f04ea)) (q (w 0x31dc07a4367846a 0x1be40ad81de81eb 0x22e0458ce683bf 0x27a21b4c32d127d) (w 0x278a1b5c2d11212 0x5021b7c2cf1212 0x16ca072c0e50356 0x7b413c41ab88c2)))) (q (q (q (w 0x2f043f343778542 0x157402183e086ff 0x1c60db80708087 0x6de06d80dd0b69) (w 0xe263b483690e25 0x9f413f822306cd 0x6ae2e081aa86cf 0x167a1c6c4650b69)) (q (w 0x23ba1cbc51f0a42 0x2bd21d2c8b30516 0xa0413c40c98192 0x9ae1358d28875f) (w 0x2caa1dbc1e11a11 0x260c3dc43bb8482 0x331407b885687a3 0xf6628e8c4487af))) (q (q (w 0x10d403e80e10a11 0x24416981c281c3 0x10d44748a7887bf 0xf9e20186d687cb) (w 0xfa6201840913a9 0xf9e1fe869907cd 0x16ba1f9c6d513b9 0x22221fac5e10a62)) (q (w 0xd241a3440381ee 0x2d8406b85b4868f 0x16a460485ec880b 0x7ec1858c75062a) (w 0x4034811b04aa 0x106647d8188881f 0x147c4a984a10a6d 0xa9c55a441f8a3a))))))) (q (q (q (q (q (q (w 0x10be2bf8ab48843 0x14442048abd09f1 0xe3c572443b9446 0x1d742198768887b) (w 0x15fc56e89d4887f 0x11262e18c74888b 0x129a210c57f0841 0x180c5cd43f587ea)) (q (w 0x1eb41f9444d9166 0x16ec21e843b08af 0xac4155844888b3 0x15fc217868f0bda) (w 0x95407983108893 0x1a608d833900d2 0x13dc1ec84491551 0x11260d78cd481e7))) (q (q (w 0xc2e28883230615 0xc8e21e843b07d1 0xc8a1f4cb0d06e9 0x2dc222fc2e909ee) (w 0x23cc554446188fe 0x11a60a98ad888c7 0x121e39f8b4b0eb9 0x122638481e90ded)) (q (w 0x123616582350d99 0x259a24cc4350cf1 0x12341b044ab8b4e 0x4944f4448d86c6) (w 0x57c0e144af83fe 0x18645889f100c2 0x14fa261c15f038d 0xd7a263c3b303fa)))) (q (q (q (w 0x12ac45f815f0386 0x584261415f8b4e 0x12ae257806082c3 0x360a141c2830015) (w 0x1da439684af81ee 0x61c3de44c38f92 0xa045d541879122 0x10241fe892e899f)) (q (w 0x13ce19089e689cf 0x182227acb8b04dd 0x1f22281c479090a 0x3282282c83d03d2) (w 0x11e42428adf13f2 0x100e201871a8a1f 0x12e425e866d1821 0xc6c355828f0526))) (q (q (w 0x1f7c2a18c0b1b7e 0x1f6c27483f10646 0x1f443ec87d30eee 0x1f743eb873b0fc6) (w 0x150c50f431b8876 0x17b42bd857f0fbe 0x1f7418d84f9090a 0x1f5c3e984e90876)) (q (w 0x1f8c3db87cf0642 0x1be421080008637 0x1424283843502b6 0xa041ba866b11c2) (w 0x422191c7d7085e 0xb841758301076e 0xdc414782930c5e 0x19b432c886d06ea))))) (q (q (q (q (w 0x1f7c60586ab0d46 0xc6c0b68aa90646 0x1f6c27487cf0642 0x1edc3ec87d30eee) (w 0x1112147c7d70fc6 0x10ec21e82938fb6 0x21442fd8d1e85d7 0x204043826901fa)) (q (w 0x5cc1298dbf0d42 0x1f7c21985431816 0x13f43ab815305d6 0x13a439d843b0fba) (w 0x1edc3e887d30eee 0xf92040c7d70fc6 0x100a043c49909ca 0x1be4224803b0002))) (q (q (w 0x3cc3ab87df010e 0x13a4147808109fa 0x2063eb87b70fa6 0x16ec21e846108ad) (w 0x15ec50f87de81fb 0x178469985410ab2 0x13244fb8c75123e 0x3f427b8aa91a32)) (q (w 0x16ec3eb87db09d2 0xfca07ec057170e 0x3f4040425388c2 0x23ec6c140818fa6) (w 0xa3e30d866681fb 0x5ec175c0f71401 0x13cc333431b8e42 0x150c3de88911166)))) (q (q (q (w 0x150c2794371901e 0x3f2201c667076f 0xdc440840fd81ee 0x13ca1b8c815026e) (w 0x20a442e866703d2 0x108619088e31166 0xb5c1f782a70115 0xb5e2bf89d5125e)) (q (w 0x1d41408869090d 0x115e121867504f2 0x115c0f086b71181 0xb0416b88110a86) (w 0x13e439a81ab0a1a 0x1d7418d800109ce 0x1cfc09b87bd101e 0x13f421e8809102a))) (q (q (w 0x10f4222413797a2 0x133c1ba42d797a2 0x19d425a84a68637 0x230418181e101e2) (w 0xc8418d86650f1a 0xa7c0e444578486 0x1d43878d7d04f6 0x10cc0a9817307ca)) (q (w 0x1d34422876d105e 0x11fc16082cb08ae 0x139c27c84790356 0x13f421e84e90486) (w 0x2194175872c8393 0xbae3a4882b0ed2 0xbac21088e3105d 0x72401d80011306)))))) (q (q (q (q (q (w 0x1e720e4c4fd09d2 0x36fc03a80890502 0x1d54219854302e6 0x1ce43e087c70f92) (w 0x4dc16b81c90f9a 0x10ec04084e909fa 0x2244d387a0826f 0x36fc0b9828100ea)) (q (w 0x1d643f985430866 0x1f9c27484fd05ae 0x1fac3fb87f10e7a 0x4de21d8081026e) (w 0xa2c60580891251 0x21144178cb70eda 0x2241db890c8393 0x20ac3b081e90516))) (q (q (w 0x227c26142d79052 0x62c64642eb8d56 0x1994335885311c2 0x1d425484cb07d2) (w 0x89422a827f07c2 0x1b3414f821b044e 0x15fc140814d0596 0x2eac1b1835f075a)) (q (w 0xede121815f125e 0x21e4442855704c1 0x23da22bc3ab0a22 0x1c8421780f70502) (w 0x1ef41b888910eba 0xacc43e84f486e3 0x8c41f482610cca 0x17b42ba82810b86)))) (q (q (q (w 0x102243c57f085e 0x72416b842105d6 0x1f0447187c88083 0x2c341b884870082) (w 0xedc01d800108ae 0x13a4353812b07de 0x23cc55484fd09ee 0x1bea020c1370102)) (q (w 0xb2c366829f010e 0x7261218bab06be 0x7a41e880fd0e39 0x1fc40e4803b0002) (w 0x1d64353812b08ae 0x1043f387b90fd6 0x13a427e88f31552 0x2022020c081026e))) (q (q (w 0xa741e0405180a2 0x23cc2224137852e 0x2eac16581368393 0x4de479824306be) (w 0xd9423282851bb5 0x6ac1b0811709ae 0xabc15483c08357 0x102422880ba85af)) (q (w 0x59c02a857500b6 0x15621e836318f6 0x15c2175c5a917d5 0x2af427c83fd0812) (w 0xde4114805486e3 0xbac0d9832b05ae 0xb2c16a89e50b52 0x10f427e88f30356))))) (q (q (q (q (w 0x72409b800106e2 0x204020843d0876 0xa74366405589fa 0x90c1af8bab0596) (w 0x15ac699413791e6 0xdec4f281ab910a 0xba0e4c35f1aea 0x125c25183e10442)) (q (w 0xbac34785e90b5e 0x6bc1b18455014a 0x27941d6803d02e2 0x72416588bf0d9a) (w 0x23cc55484f709fa 0x4ac09b86a701e6 0x4040804100aa 0x20402a812b026e))) (q (q (w 0x88c3cd403d8082 0x2dc423f850e8083 0x19e63a806680ab 0x2eaa02ac5bb00a9) (w 0xf0411a8a6104c6 0x13346c4800113f2 0x20427e8bd100aa 0x49a02ac03d0b76)) (q (w 0x11e41fa84fd06ca 0x2d2421e8b7107e6 0xd141a6812106c6 0x1024264891f13f2) (w 0x1542ef85ed11e6 0x15601e85bb0102 0x161c2b58bd918e9 0x16ec69b89f7170e)))) (q (q (q (w 0x15453088f31552 0x2f2201ec081007a 0x5cc3508dbf04d2 0x1f7c2198c0b0a86) (w 0x10ec28687dd0526 0x13a439d8371087a 0x13f43ab87e30fa6 0x150435940558fae)) (q (w 0x21e42bd87df02b6 0xeac5118ab1081e 0x2063eb87d3007a 0x46c63585ad094d) (w 0x1a3c18b832d0e36 0x15fc191845f1566 0x1f4c3ed803d09d2 0xb4c6bf412b8fc6))) (q (q (w 0x14ac0f0831504fa 0x1b94347808f0a1a 0xa2c51e803b0af6 0x1be442889630502) (w 0x21c35086a51b7e 0x4ac3ef8c0b0a86 0x13dc55480810fba 0x13f43eb875700aa)) (q (w 0x1f6c3e987e30f9e 0xdaa040c03d09d2 0xf0404789e903e6 0x139c2ba8dcf048e) (w 0x10ec27c840907fa 0x330c2818bd106e2 0xd6a095c4fd007a 0x27a434d81f30356)))))))) (q (q (q (q (q (q (q (w 0x18445881251912 0x20409584f707b2 0x2a340c74081807a 0x3cc185844903be) (w 0x3c01d806900aa 0x2041b687db0fae 0x4940884055807a 0x35d4255806105b2)) (q (w 0xd7c66182430256 0xf4040805505a2 0x27dc5408c3480ab 0x13dc68c8aa90992) (w 0x1162034c7db0b76 0x1541538d270ede 0x2b5464f81e28103 0xec10881730852))) (q (q (w 0x1f6c2bf83a70102 0x10ec3eb83710e76 0x1d5c01e805500d2 0xf9437c825309fa) (w 0x10f421d875702a6 0x1a439d84fd0fae 0x16ec01e84e90fa6 0x11dc188406980aa)) (q (w 0x18246618c9f123e 0x1a42dd8b8505a2 0x9fa01ec03d00aa 0xb3c18681c50046) (w 0x1a61b3803a80ab 0x2060be826b0ea9 0x321a079ccb50f6d 0x7a403f4111805a)))) (q (q (q (w 0x4962de89f880ff 0x812095c8ff0929 0x2cf413d417d804a 0x32cc40e418f84f2) (w 0x1c020d5c75f0f7e 0xd144d141c999be 0x1ec0c641df86f2 0x8460f0895483c7)) (q (w 0x19ea129c5c714bd 0xd42134c4bb097e 0x162460d426b85ea 0x14241fb85968527) (w 0xb5e21c86a10d8e 0x2c2175cc6b0365 0x2a7c1ba40b18882 0xc8e695818c8617))) (q (q (w 0x95c00b432b80f2 0xdd41b982e70652 0x4ba00bc66d0c0e 0x25ea147c8b3051e) (w 0x31c0278019041a 0x6340c5827104de 0x66173889f0c0e 0x13e51b82631425)) (q (w 0x19b41ba801906e5 0xd241a188a68033 0x2ce0598182818f 0x2a520c1c1651629) (w 0xdca106c62310da 0x199413883751bbe 0x8cc31288530c8e 0xca614580890316))))) (q (q (q (q (w 0x1ab21b3c6a70fc1 0x151c23882ed0872 0x17742ed850b0a0e 0x199c335886d11c2) (w 0xa3e19688b3051e 0xb0e2dc864f0585 0xa04145813b1085 0x20dc035436b906e)) (q (w 0x211c260850680d7 0x229c5658bfd09d2 0x1ac69382b3055a 0x2e43b5406b8afe) (w 0x1cdc397882d09fe 0xace41b84c91042 0x13543f084e70001 0xe542c285f109f6))) (q (q (w 0x1cba159c2b3071e 0x13ec00088210172 0x1541894371905a 0xe9e12181ed061e) (w 0xfba0dcc8370371 0xe2c49784e70a2a 0xe9a1dbc5870f56 0x6e40f68bc70c6a)) (q (w 0x108c4a443c18486 0x2f4c1db892f0a26 0x1f841e082430b0e 0xf060fc8674876f) (w 0x7166b6809b0389 0x9045eb89b90015 0x3e00787ea87b3 0x2e0a199c3330621)))) (q (q (q (w 0x22403443f588b6 0x2e4c2d2406980ea 0x34cc2f243f78ab6 0x307c3b644098b92) (w 0x10861fe83ee881f 0x10e6005800718b9 0x2f644d1443b9862 0x1c7407d87b8888b)) (q (w 0xf4658683d08893 0x1e944b682010cd5 0x10a437f88090536 0x162c02781db1836) (w 0x2a7412987e70c22 0x33c18b8a5f0b92 0x16243648642819f 0x31d4006800b000e))) (q (q (w 0x33c221804f146e 0x94c54e85230b92 0xe5c655404f94be 0x267a067c8d70ab6) (w 0x168c12d8a610a26 0x33e60e857f019e 0x33a0edcaa916e1 0x234c56e40cf809e)) (q (w 0x111c36a84430b8e 0x676479819c8403 0x1a3a067c201019d 0x2eb2100c57107f6) (w 0x2e1c40942538536 0x110c53085128887 0x13e02780cf0afe 0x2f22067c0f711ed)))))) (q (q (q (q (q (w 0x165464f86c71122 0x1434407857b0b0e 0x144c3f3828b14c2 0x32743e944518a82) (w 0x1e9453085870ad6 0x144c48f893d08a2 0x110e02788110886 0x1724228cbd90bc9)) (q (w 0x110c02b881288af 0xcfc0f68c008887 0x29741e6853688b3 0xe2c031842088bf) (w 0x1242031c6990f56 0x14e2238c4b701f2 0x11de2b38ce91512 0x280a243c2391af5))) (q (q (w 0x197a24cc89f10d6 0x3d41bc44ab866e 0x3d60ee847d0956 0x168a0eec57b125d) (w 0x21a40c544b58896 0x12ee2a885a48973 0x82e128820b0c5d 0x9460ea81d90571)) (q (w 0x12f611a82971755 0x179a1dac0270769 0x35da135c5e104d6 0x218a25fc91f0e6e) (w 0x132614588b30112 0x16dc1f587350bdd 0x421684331106 0x208c27f8807102e)))) (q (q (q (w 0x55c0bf83788997 0x14445e988850cb6 0x133606e846682ff 0xa3a01bc2cb006d) (w 0x421687230102 0x208c3fd8819102e 0x132c0bf87e90f4e 0x5fe3ea851100ae)) (q (w 0xc94265c0010e45 0x15c41187bf02fe 0x7c40f28b4682ff 0x90c5e9865b03cb) (w 0x1f54288803702fe 0x7841d78c0c82ff 0x199c33484f312c6 0x1fa448985430636))) (q (q (w 0x15ec5c381371046 0x1f543df82430ae6 0x2a621d7c17f103a 0x208c48985431a0e) (w 0x133e3f482950fd2 0x13ca1d7c1d3075d 0x1c043338ce119f6 0x244c26785430636)) (q (w 0x5fc40e87bf1046 0x196c25e87e9046a 0x12f63ea8037075e 0x5f613d817d04f1) (w 0x196c11a84bd1606 0x5fc3ea8037075e 0xd7c6098aa2875f 0x2cba25ec7d50486))))) (q (q (q (q (w 0x13d63ea84f38486 0x133a25ec4bd0cb5 0x2f1c14e82271896 0x13d46708701097a) (w 0x5fc1d78243103a 0x100c18d43af8faa 0x31343f489131046 0x20742c887bf026e)) (q (w 0x74c13c821d03c2 0x1f5412183af02fa 0x94103413782fe 0xebe14580ce840f) (w 0x1c8c1d783790fd1 0x1e9c3df875f0002 0x22045058822875f 0x100e219831f11c6))) (q (q (w 0x100c3f481a906f5 0x403e87230e02 0x1e9c27f8807102e 0x62445b826c8807) (w 0xd841af814d0462 0xabc154865b0596 0xebc14080cf0fd2 0x72400087230102)) (q (w 0x7a43ea84030ebe 0x33e41087a70f7e 0x132a1d7c737123d 0x7a43f483a5063e) (w 0xde2201c7a70f7e 0x6c404081ab0502 0x1494201837b0352 0xd2201c0cf0f4e)))) (q (q (q (w 0x2c432582190796 0x9c432486130882 0x183433d4035851a 0xf2c096846f006a) (w 0x22ec32585090026 0x205c22082d70162 0x238430987fb1032 0xa34138887d0c92)) (q (w 0x4e3d381e90e02 0x8641e5846f04b1 0x192c2cb8509015e 0x110416b80b11176) (w 0x1b1c32488e10c26 0x205c146827110fa 0x4c182830705be 0xa34138864511ce))) (q (q (w 0x7a406784030e02 0x1efc3fd87851032 0x5fc41040138f4e 0x4e0098035903a) (w 0xc02057c4410a11 0xd40f4826d12e6 0x1e3443e828b0f7e 0x4c18b88b30cca)) (q (w 0x25aa01ac7d50f4e 0xe2c3a083f9035e 0x5340a9836312ea 0x6c459a40b19036) (w 0x2c420c40cf91ba 0x1efc0bf881d03d2 0x33c04083170f4e 0x1f5400980350fd2))))))) (q (q (q (q (q (q (w 0x1112058c821030a 0x6ac191817f0462 0x6140e487d50026 0x33e3d38701051a) (w 0x2a8a096cbcf0889 0x9c4322886d13be 0x5fc40e81e90a86 0xd0c46e8823025a)) (q (w 0xa340678081069a 0x1efc05887010392 0x1fa400983170f4e 0x2c60c287d5006a) (w 0x6a440b8be10e01 0xbd42b585b0819f 0x27941778d3317b2 0xc5c0bf881d019e))) (q (q (w 0x33e41187230faa 0x4b6140828d1a41 0x400980cf1041 0xd43f480b10ebe) (w 0x98c5308444819f 0x8f4222415384b6 0xd1432d87d514c2 0x10f41f941ab8696)) (q (w 0x12a40bf8d0f0b76 0x15ec12f8ad703be 0x54c57788170356 0xd1432d80a70e02) (w 0x1d7c09680cf0696 0x1f5401a87e90162 0x4e00987a70b22 0x142a01ac2430635)))) (q (q (q (w 0x4dc41040a78866 0x7644d140138026 0x33e0fe8d6c8163 0x17b2096c969084d) (w 0x34cc5d941379436 0x14ec1e683b482ff 0x15440f884bb04fa 0xa042a088708357)) (q (w 0x2a720e4c5a30b3e 0x15fc2f88bb30ede 0x144c2a888d703aa 0x8662bf8d3283bf) (w 0x196c1588c3f06f1 0xd6212cc013103e 0x1f541298b790002 0x94e009881f0bbe))) (q (q (w 0x17bc2d9848b1795 0xb7e16585c305af 0x1f54410825304b2 0x170c6778c6284a7) (w 0x207c3ea88210ce2 0x1dbc1fb42598026 0x23944cd430793f2 0x10a43618701102e)) (q (w 0x206c2f881c909d2 0x170441189130afe 0x207c3df85b70b76 0x94c3f488210026) (w 0x207a129c2590f4e 0x4e12980130ce2 0xd7a129c4790999 0xd0c49842598486))))) (q (q (q (q (w 0xdec1118038868b 0x12cc285434d86fa 0xe2e2888b3086b3 0xc3413f805b00a9) (w 0x1f8c19087ce80ab 0x211c19088b2876b 0xa421e5c7cb0fea 0x1c3a1e6c1d30b16)) (q (w 0x2d1a1f9c6eb064a 0x84c01943f78542 0x3d619880f48067 0x11f414b82350611) (w 0x13e174804e8427 0x204c25884fb1041 0x15e2184c8470866 0x2b1a201c3ed048a))) (q (q (w 0xac445343fb87f6 0xbd445342ab8556 0x11be1be837b0446 0x122e693822711ad) (w 0x68c62b89750699 0x1dc20d1c15d06c6 0x1cba05bc813016e 0x1aac05b806b0002)) (q (w 0x99c1b580190d1a 0x22441a88030f2a 0x534119406b9026 0xbcc140823106c2) (w 0x5fc5d98379026e 0x1ac3fa85ed0bbe 0x204c04487e10afe 0x62c2728b9880d7)))) (q (q (q (w 0x1aac350889f126e 0x22403588431816 0xf8c0ee406b9026 0x9ec10d8674816f) (w 0x318c3f0417f8486 0xd9c1d389a283bb 0x1c3422081730e96 0x2f1c150829f1086)) (q (w 0x1f84121882d114e 0x12e20eec1dd1676 0x1f2c0a682810642 0x6e41b18c63108e) (w 0x7740ea81d9113a 0x26620eec7e10486 0x211c3e582c10642 0x76444e81b906be))) (q (q (w 0x90c13d828102fe 0x77403a867503c2 0x32044d141b98fc2 0x5fc0dc843917aa) (w 0x90c41b81dd00ea 0x2d240e641b98fc2 0x90c0bf8099013a 0x1eac45341dd8fc2)) (q (w 0xd9c50d85ee86cf 0x90c0dc876b03ba 0x10c45d041b98fc2 0x13fc00088211026) (w 0xec1b5882d09fa 0x210a0eec76b0372 0xd8a0eec1dd1596 0x15fc6b7436782ba)))))) (q (q (q (q (q (w 0x10c62f883a78af6 0x204c0ee81b906e1 0x2b2c41688430866 0xdac36884308973) (w 0x10c625c81b90076 0x6404483711025 0xec1b581dd0862 0x20d440187950372)) (q (w 0x62403b82688033 0x1dac397870d0316 0x1d2c0d181ad035e 0x142c26f84ed09de) (w 0xe9c36788e10a12 0x20dc41a88030f2a 0x17bc23785f1105a 0x1f8400c87f50f56))) (q (q (w 0x1dac09f872e80ef 0x1c3440981a90362 0x1dc09fc4410866 0x11bc5658843105a) (w 0x643fa87ab0bde 0x258c09f859680ef 0x15ec41680770c4a 0x11bc56588430be2)) (q (w 0x643fa87ab0bde 0x1d2c0d7870c80ef 0x2eec44184ef0882 0x229c61088470982) (w 0xc5c06382f50e5e 0x11bc03b828106f2 0x17bc3d588430b6e 0x20b400c87f51596)))) (q (q (q (w 0x318c1b8876a8033 0x110438687e11982 0x349c42184331026 0x1eca03bc82d0852) (w 0x1dc3fa836b1632 0x1104219870d1026 0x1f842148d271086 0x316a09fc281105a)) (q (w 0x15ac4218a350a72 0x2ecc5f384c10af6 0x3084115821d108e 0x1cbc09f84e903aa) (w 0x934222823d018e 0xdac3fa8379105a 0xa0400c8c630076 0x33043b541a38fc2))) (q (q (w 0xa343a5870d08d2 0x8644ba884302e2 0x6e6140837d06f2 0x1cbc0dc81a3114d) (w 0x1f2c222823d018e 0xdac3fa8379049a 0x1aac44f8c630076 0x1f84140813f0a12)) (q (w 0x31e00c84e9105a 0x4fe3528963074d 0x1dc61085091766 0x31c00c84e9105a) (w 0x4fc28441a383aa 0x31c00c84e9105a 0x4d61b88134827f 0x210c64581b99026))))) (q (q (q (q (w 0x13a4416857b0afe 0x1aa0eec03b0032 0x13a4416806b86e2 0x5a134c0190076) (w 0x302c39786ab063e 0x210c0008c8b11c6 0x15c428981df0a4a 0x1e5409a88130842)) (q (w 0x13a44168837106a 0x91c118803b018e 0x5e00c81dd0fc2 0x1f8463181a30fea) (w 0xf2c02f872e8347 0x20b41858a9f065a 0x17e423836d018e 0x17c146c4330371))) (q (q (w 0x1f84123803b105a 0x17c651884280bf 0x2ff42f68d3305e6 0x68c1fc8c6303ba) (w 0x17e41b87e1047a 0xde403b813f1a65 0x68c1fc805f0fea 0x17e3f0823d106e)) (q (w 0x19ac47083090a0d 0x349c146884280ef 0x1f84631882d0852 0x95c10b862e8347) (w 0x10bc42185970b32 0x13e41cd82e702da 0xff4242837306ea 0x15d42f6866d12c6)))) (q (q (q (w 0x142409f86ab0d4a 0x20dc41a87950346 0x31c00c84e9105a 0x93422241a380be) (w 0x17c0d187f506f2 0x20b43f08c630076 0x10cc5cf81b880bf 0x15fc09f88430882)) (q (w 0x17c41689a3026e 0x2e8c3d941a38fc2 0x2d240d1824d12b6 0x1f843fa805f105a) (w 0x9bc09a82648347 0x1c3405786ab0c0e 0xaac1fc8843055e 0x31c00c84e9106e))) (q (q (w 0xec11e823100be 0x20b43f081a30486 0x13045dd40af8fea 0x6c409ac72f064a) (w 0x2ff42db846f108e 0x8f400c84e90bda 0x90c01d824d0f96 0x1fd441687e10346)) (q (w 0xa3409f41b9815e 0x20b42c882bb0372 0x68c121823d00be 0x6e605781d50fc2) (w 0x1dac2db81a70269 0x9a42f6884706f6 0x210c2bf85df0432 0x9343e580af0372))))))))) (q (q (q (q (q (q (q (q (w 0x1fd40d182430076 0x64274882d0fc2 0x70c53e87ca815f 0x211c0e481630642) (w 0xbcc2e486c306c2 0xfe42db848505ea 0x20dc00b85ed056e 0x2bc1b6805f0032)) (q (w 0x1dac3f082470afe 0x77c63a413584d2 0x1f8409a899f026e 0x38209ac57f106e) (w 0x1a64386804f07c6 0x4d4156808307ce 0x64274882d106e 0xec057836d00be))) (q (q (w 0xd9c035876a8107 0x15d424283fd09f2 0x1f8411e85870bda 0xec00c84e9105a) (w 0x268c0b28b7e80d7 0x5c134876b06c6 0x86c4e782510fc2 0xdb4041806b0572)) (q (w 0x181200bc05f015e 0x1f2a035c66b00ee 0x1ac1ba8321076e 0x31c00c84e9105a) (w 0x1ae00b8847015e 0x210c2bf81371765 0x1f8400b824300d6 0xa6c09b88a680d7)))) (q (q (q (w 0x1f84121857f0542 0x1084067868080ef 0x15cc49785150a26 0xacc22b40838486) (w 0x1c34409829f114e 0x161c09f84410866 0x2d2403b88430106 0x5c121806b1646)) (q (w 0x17c00c882d0fc2 0x662898bf0802f 0x2a6202fc0db1bad 0xf744e9406b8a86) (w 0x8ca03bc141028a 0xd841af814d0462 0x16dc5dd40838516 0x2b2c3a28670815f))) (q (q (w 0x33e07b89b0818f 0x2ba2059c0b50165 0x1d8205ac1050256 0xa6c36640e18d66) (w 0xb141bb82790257 0x4de1688016826b 0x207441480b90e55 0x3843b4413f8ece)) (q (w 0x20ac500874881c3 0x2f6c62c882a8347 0x1d9c19587088373 0x25741a083988393) (w 0x3e607c881683bb 0x3d607a81ed0279 0xa143c5824d1299 0xc4453e80f5124a))))) (q (q (q (q (w 0xf3c5b980f59242 0x77e09b85d10676 0x23cc09b80f5061d 0xcc4109816e81eb) (w 0x9344f9416f866e 0x84e19b83311962 0x1d425380f91aa1 0xdbc20581e10a6a)) (q (w 0x11c06e81b713d2 0x31940d9836509ae 0x35d421e84f9022e 0x17b45d985f10b82) (w 0x96c12f8231124a 0x6443b083390e4a 0xcdc1988361069a 0x23cc0b7821306be))) (q (q (w 0x9340ef80f5026e 0x3d4479816f0076 0x144c2b94047826e 0xbcc1878c9504ea) (w 0x17b42e18d331872 0x3e623e813c81eb 0x2ba0b7c4fb0079 0x5bc21680f9062e)) (q (w 0x3d44e180f90672 0x12ac2f685f109d2 0x2fe438a40af91e6 0xa8c19c815500a6) (w 0x2ea409e8281054a 0x3d6164801680a7 0x2b8a07cc331061e 0x17a43d8415597b6)))) (q (q (q (w 0x6cc06a80cd05f2 0xb1c61e81cb0622 0x604175406f80de 0x2644201850100b2) (w 0x170c17b85130af2 0x16618881930bde 0xbe40bb81330365 0xc440c980590bd2)) (q (w 0x13a4201815480b3 0x16416489b50a26 0x9d403781fb0502 0xa8c07c81f91262) (w 0x14c16c83311872 0x2bc290857b0956 0x14c19889310fbe 0x2bc255857b0a42))) (q (q (w 0x14e0578587008e 0x14e02980470fc5 0x345a02cc1890ed9 0xb24199406f89fa) (w 0x14c19d847c815f 0x3e6440871a819b 0x33602380cd0fad 0x14a099c0470fad)) (q (w 0xc4468082f314d2 0x4ca0aac3310266 0x4e4008417780a6 0x5dc02485c9093e) (w 0x12616c81550662 0xcec5b984ab0279 0x4cc06680530ba2 0x11e02383270092)))))) (q (q (q (q (q (w 0x1bda024c22117cd 0x22403d803b1afa 0x3ec249405380ea 0x27a2066c4b300f7) (w 0x232015c02d0056 0x12c42834025804a 0x23609b830e805b 0x232099c55b0b49)) (q (w 0x29e2046c1f3067e 0x48209cc2950f26 0x41ad41218a42 0x556459803a827b) (w 0xdba0bbc16f18a5 0xe5c4ea4193800a 0x72e4798adc836f 0x1520efc48b05f9))) (q (q (w 0x177c027405586ba 0x10e1c88042809f 0xf620f9c36d0899 0xa840d5416582ca) (w 0x4e621b81388357 0x10a109c4c1051d 0x2640b24043889e 0x11d406182c282cb)) (q (w 0x262c097830305ca 0x187c25b80fb064a 0x240c36c86970cb2 0x85e2a185f48187) (w 0x12c45dd423383d2 0x946052802e849b 0x220a12bc9ad0ea9 0x82a12fc4331352)))) (q (q (q (w 0x33da105c37505c2 0x13741f242658502 0x1994105830284d3 0x1064311885311ce) (w 0x82e07b83d70312 0x148441b803d0bd5 0x3c4108403d8a46 0x2a108c311061e)) (q (w 0x382130c261188e 0x1da43b6875d00ba 0x13042f8857b0afe 0x1c4c3b08d0f0eda) (w 0x1760b784fd09f6 0x3865f8899702fd 0x144413acbd504c1 0x168c026859e850b))) (q (q (w 0x1361ff85810402 0x26441b1428d9526 0x1d445d5428f9662 0x1f8a120c2410c6a) (w 0x2442151c71b065a 0x130412f42ab835a 0xe6c0708b6884bf 0x13ec5e9810704c2)) (q (w 0x41e168841f157a 0x16ac1d580c9094d 0x107c0b785ef0736 0xb0447c8d828193) (w 0x1b40c042ad81ee 0x6245c5873f029a 0x195c31388d108d2 0x13ec07b82ad01a6))))) (q (q (q (q (w 0x14fc0f0816f09fa 0x9cc118838a80db 0x3532069c6250c8e 0x2d2c0c58739029a) (w 0x1b43de805301a6 0x784168816f09f6 0x2b9c1b140538a7e 0x2b9c0c0406d84ba)) (q (w 0x2d2c388406d80da 0x1c8404480d300da 0x3b4001816f00a6 0x7dc36682d5157a) (w 0xecc29f81e1083e 0x41c26380010076 0x8627e802109f6 0x47c029cc730be1))) (q (q (w 0x128429b853f0442 0x107c0b780210b6a 0x245409e83108043 0x1eac08f406d808e) (w 0x128429b853f0442 0x34e20f816f0b6a 0x840b7846b0bdd 0xc34064410781a6)) (q (w 0x74c2c5858f0ace 0x4f60b785bb0be2 0x7d418984a50a7d 0x2af409e86cd02ae) (w 0x41c2d780d3083e 0x1f7c0ad8938827b 0xf8c03a87d70fa6 0x154462a8ab91512)))) (q (q (q (w 0x1b341168147057e 0x159a0c0c5390b76 0x16ec0c081d3009a 0x1b32026cac90736) (w 0x1274026822b155e 0x2b2429c853f0736 0x107c55e816f09f6 0x4f45b080d701a2)) (q (w 0x41c2d780d30042 0x6062a78af6809b 0x74c0f882490715 0x1b3455780c883ef) (w 0x16ec026818103ee 0x107c55e816f09f6 0x2d8406b80090b5e 0x34c0108107027a))) (q (q (w 0x98411c817c8013 0x372c1c680ee8043 0x10342008570809b 0x34e21987de8193) (w 0x35e23282d50b69 0x34607680d10719 0x3b6000811b04a9 0x1db2077c4a30809)) (q (w 0xed43db410784ae 0x56c0d881448237 0x21c53a86f90952 0x1f7c5f185430866) (w 0x2af402687570fba 0x37c2db87d301de 0x13627d84fd0012 0xa0414e80f30075))))))) (q (q (q (q (q (q (w 0x285c575826106f2 0x1343f140878f56 0x5bc27e84fb010e 0xd2413a404d8012) (w 0x22043f140ef8002 0x34c38d87dd01e7 0x13418b80ef0fbe 0x13627d80090fa6)) (q (w 0x28f4598854314f5 0x17c437c857b0116 0x22cc14082950076 0x258c3ee87cf06ea) (w 0x3be37186df0cda 0x46c3ef87d30212 0x13ec02680df0b6e 0x1363eb800902de))) (q (q (w 0x56c2a180ef0bb9 0x1f4c3ef87cf0546 0xcb444040ef808e 0x1f5c07787dc8213) (w 0x161c13080ed0fc6 0x30ac27d828d0d1e 0xa34004816f009a 0x1365c384fb007a)) (q (w 0x1cc2077c16f1a1d 0x1f3442287f7019e 0x4f60b785ee819f 0x13ec02680e10001) (w 0x35c27e8116828b 0x34543f94117809a 0x1f9c3f887f70e3a 0x2194106415b8fd6)))) (q (q (q (w 0x13240c58181908a 0x82c39041f78112 0x7dc40587810f7a 0xea0fbc3d102b6) (w 0x1c2105c1f701c2 0x74c2c4839b0086 0x1c4c12f87688087 0x82c3ae87610eda)) (q (w 0x17c40b6804307a2 0xd7c1188361029a 0x1bbc1928be08087 0x1d543b687130ed2) (w 0x31fa105c7610ece 0x220c42f886110e6 0x1c3c134877e845b 0x220a12bc20b045a))) (q (q (w 0x14412b884510ca 0x894128405197b6 0x293a112c29d0436 0x2f9c128c45507c2) (w 0x8941bc822b0452 0x73402189e5035e 0x34408b85f1124a 0x2af40b784fd028a)) (q (w 0x35c27d803d0012 0x128425180ef009a 0x27a2021c13d0b56 0x4f42d58043112a) (w 0xa3a021c04d0946 0xeb45274117848e 0xf455e8117117e 0x1342da811789f6))))) (q (q (q (q (w 0x14450687c0827b 0x31940d7820b1716 0x2bf20a2c0f1029a 0x20243e0872500d2) (w 0x5cc39c4225862e 0x22043904257941a 0x1a44078811102a 0x2a1c02e822504ae)) (q (w 0xe6c1f0842908aa 0x5bc27e81450b0a 0x13427d803d157a 0x3c42bd83170012) (w 0x3bc1aa89e50076 0xf408c859b051a 0x16dc2da82c109f6 0x129c2d7804d140a))) (q (q (w 0x1a45064145827a 0x51433b87830eea 0x35c27d803d09fa 0x13450285b50582) (w 0x4f425380f1062e 0x18d4000812680d3 0x4f425380690006 0x87411582290be2)) (q (w 0x35c0b784fd0446 0x1a60268043140a 0x9042da88bf0099 0x281400480010232) (w 0x20aa08cc04d0086 0x4f63b088090992 0x1f24396808915f9 0x4f40f987691022)))) (q (q (q (w 0xa34147823102b6 0xec2a085f10af6 0xde413e822f07a2 0xb0427d803d02de) (w 0x1a400480ef0b6a 0x49c00e80230052 0x35c0218a050232 0x68a034c4fd009a)) (q (w 0x4f4185805d10ca 0xf840ad84290166 0x161415e82310736 0xf4004828d051e) (w 0x2af4068804d09f6 0x17c427e803b0502 0x2ce07783d102de 0x2cc15882af04a1))) (q (q (w 0xf455e816f0be2 0x7425280f109f6 0x35c5028119024e 0x10c0348227009a) (w 0x13427d80e109fa 0x13427d80e0803b 0x17c408b804c80d3 0x7425385b502de)) (q (w 0xe946ec401d8086 0x82c5c5807100a2 0x2eea021c3d102b6 0xf4406781f709be) (w 0x1c61c4876c80a3 0x1cc0b680510ece 0x81c09e80430176 0xf44117815b03c2)))))) (q (q (q (q (q (w 0x17c42bd81d306aa 0x62a021c03b0002 0x227c32c8433030e 0x2eec37188b50c0e) (w 0x1fa028c5db1106 0x1f34420873101ee 0x6bc02e822500a2 0x8740178075014a)) (q (w 0x10c4f28379062e 0xa3c1188a33048e 0x12a427d803d12c2 0x16dc160849d093e) (w 0x240268a050b5e 0x125c2da803b02de 0xe3c43b80d109fa 0x426b83dd07b6))) (q (q (w 0x740778abd00d2 0x19941f4815a8087 0x9bc157887d07a2 0x28cc0178075014a) (w 0xec000828f0462 0x10c174821b0502 0x426b838f07ba 0x12742da8a0500d2)) (q (w 0x13f400e8497093e 0x13ec01e8009157a 0x1b32004c0ef009a 0x14c130401d8f56) (w 0xf40268009003a 0x1eaa004c16f09f6 0x760048c7502de 0x23c18a83df04f1)))) (q (q (q (w 0xa7c00481ed1b0a 0xa7c590402f803a 0x10e2b585f0807b 0xa7c004816f04f2) (w 0x3cc38d404d803a 0x1f743eb83d10fbe 0x14e08780e480a3 0x1f7c3e9843300a1)) (q (w 0x2db425340518fae 0x161435a887b0fba 0x14c14385f10c46 0x15ac13d4053821e) (w 0x14402980750be2 0x13ec3ab851d0a1a 0x73423284fd02de 0x2f9c10f81e1007a))) (q (q (w 0x134110821d1896 0x22c01780090a22 0xa7c631801d053e 0x15ac0c7402f803a) (w 0x49201ec5a30b4a 0x1ac3b6404d898a 0x293a028c759020e 0x16ec532804d13ee)) (q (w 0x74004851d02de 0x46c14a830a809b 0x1be43e787d70fbe 0x17c42d4856b06be) (w 0x240b7804d0bde 0x88c2094053805e 0x5a2034c1ed05ba 0x327c22c830f044e))))) (q (q (q (q (w 0x1f7a035c1ed03a6 0x1f8c15187dd01f2 0x1a43eb806b0f9e 0x13ec0dc805301da) (w 0xbc0048511003a 0x30042b58aaa80a7 0x1ce15081ed06ee 0x129c2548a7514f5)) (q (w 0x5bc4d588ab0b6e 0x166c01385410fae 0x15ac2b780a30b42 0x9e42b6827d0486) (w 0xa8402484fd09f6 0xbc004801d00a6 0x1cc01e804d0852 0x144400e80530542))) (q (q (w 0x2e0407e402f8012 0xf640487c10e4a 0x1d82024c16f1595 0x5ec1b44053999a) (w 0x203c4088721102a 0x1da4145805080ff 0x224028c767087e 0xf440ad805300fe)) (q (w 0x14602887608117 0x6ec26f85170651 0x13244718a9902e6 0x130a047c28b0866) (w 0xf403f808f0302 0xf440ad808b00a2 0x14440b784fb009a 0xbc000803b0012)))) (q (q (q (w 0x62a01ec04909fa 0xcb43ef820d077e 0x224396884510ca 0x22e044808e80a3) (w 0xc5c10882d10545 0x224028828b0116 0x3c0b784fb00fe 0x14c168808280a3)) (q (w 0x13ec028882b0fae 0x12400080090a22 0xbc01d803d001e 0x1db2028c04d09fa) (w 0x10fc3b487130212 0x13402887610ece 0x4004851109f6 0xec01e800f0092))) (q (q (w 0x3fa017c4fd005e 0x1474158848b085e 0xf6017801d0012 0x7400083490cbd) (w 0x6841434049805e 0x197c01740518866 0x10c5e34053803a 0x2400e816f00a6)) (q (w 0x1f5c0448050803b 0x13ec02e87df0fa6 0x1f8a021c03d0092 0x6e40438317045a) (w 0x16dc2bd87df0fae 0x27942f785f1035e 0x1240b784fb0086 0x24288804d007a)))))))) (q (q (q (q (q (q (w 0x13f401780470076 0x16a4310401d803a 0x5bc00e85ef0be2 0xc9468a40098012) (w 0x240b78afe803b 0xbe150812a8013 0x15e201ec1c504fd 0x119a021c5710242)) (q (w 0x39c408404992d2 0x14607d8a6a809b 0x19a029c9430929 0xe4c2688d89069e) (w 0x1fcc21987e680bb 0x16ec288817680ff 0x346402e4083802e 0x1eda02ec38f075e))) (q (q (w 0x27e403584a913fe 0x1ae00b80090faa 0x1ac0b584611b11 0x174554873b1a32) (w 0x1d5c05c871b0002 0xe843e984ff0fae 0x243ea80830fba 0x5c2dd81770fb6)) (q (w 0x3624554846080d7 0x1d5c05c871b00ba 0x243ea84ff0fae 0x17600b85bb0fb6) (w 0x11fc041c4d103b5 0x5c2dd87db1b12 0x19c40698050810f 0x1f5c6bb8c9f0f6e)))) (q (q (q (w 0x5dc00487d509d2 0x1743e980170b76 0x14202ec0870e36 0x1d5c3db84ff02f2) (w 0x1c6c6bb80b9193e 0x5dc00487d509d2 0x1f7c3eb8083002e 0x19c4fc830708fe)) (q (w 0x16ec3ed8d1900ba 0x4ca028c06b002e 0x1a2c531405d8542 0x5c0288d0e80cf) (w 0x203c606881480a3 0x452035c5970866 0x1f8a041c0a71232 0x2314529408780a2))) (q (q (w 0xa7c5d7408b981a 0x17c1af408f8532 0x16ec4fc405f86c6 0x1cb401a81548147) (w 0x18cc30b40358e3a 0xb8c01880e30746 0x186c097813108da 0x63451c86230196)) (q (w 0x186c0984031896e 0x6340188623002a 0xc9425b80f715fa 0x29652c85668063) (w 0x2a4a059c8bf1621 0x5a05dc57f1536 0x10461040cb8012 0x16ec16b8b2f0d9a))))) (q (q (q (q (w 0x3462dd84be819f 0x34e5928c270735 0x3a06bc0470f9d 0xf02007c03b008e) (w 0x1df400780e3813e 0x123a007c04701ae 0x1e43b440d78962 0x2e438140e58e16)) (q (w 0x39e38086ef0dd6 0x7fc1d88bbf002d 0x322419a897881db 0x2340ee80ef802e) (w 0x39c195807081e7 0x15ac2d089cd0392 0x22c4216803b0462 0x5641ad889701e2))) (q (q (w 0x275c4b8800505a2 0x3224023800101e6 0x1684024842680e3 0x332c2b5856f0c12) (w 0x5644b8807117b2 0x3224168802b13ae 0x3cc0008047004a 0x3c27f80e301da)) (q (w 0xea2024c003000a 0x158414884470ad2 0x8ac4b881590aca 0x3224168804913ae) (w 0x3b40798017004a 0x1402380e30002 0x109c2b788b0804b 0x20aa015c02b0126)))) (q (q (q (w 0x207a024c82f127e 0x22cc01a87690172 0x12428586ab0cda 0xac214844b027e) (w 0x418b8159085a 0x11c64482d109fe 0x940018005001e 0xae07680170076)) (q (w 0x9401581f91905 0xae09b8ad0804b 0xd6012808d01dd 0xd601a81dd0049) (w 0x19aa024c4fb00a2 0x22a400040718476 0x21c18b832d0e36 0x109c22380fe811b))) (q (q (w 0x237a049cc910222 0xf32071c24900e6 0x24c69980e304b6 0x15fc2b885751572) (w 0x1240018009006a 0x10b44b24093802e 0x3c0248b590002 0x29f2071c003000a)) (q (w 0x38a076cd330592 0x3b45d3843b00ca 0x108c20e848b1a4e 0x21c046857f0126) (w 0x2401a800f0fb6 0x3e0028003002e 0x15042a187b50fb9 0x196043800f0fbe)))))) (q (q (q (q (w 0xcb425b89051165 0xec1408cea8127 0x1b8c33688b306ea 0x1f5c3ea84b10bba) (w 0x1f3c0328009011a 0x11c00b87df010e 0x13ec012400f801e 0x27c2007c049001e)) (q (w 0xb44502815901ba 0x35412c8192804b 0x24012851105a2 0x19605c876c8093) (w 0x940da804913e1 0x5c00782d10012 0x2b142e18bea8093 0x8e418a81ed001a))) (q (q (w 0x2782046c2d31246 0x124028800f00da 0x23412481d303b2 0x70c00b804905a6) (w 0x225c006406d801e 0x161c49185c3011b 0x344c00640d585a6 0x248c18a8311043a)) (q (w 0x1de416985750b0e 0x38e007804900da 0x14ac35c88e10059 0x21c18a81e10fae) (w 0x38c27480490fba 0x3542d984650faa 0x15d42bf87df0a86 0x14443ee850d010e)))) (q (w 0x3c036877905a6 0x263c12640d58092 0xc5c3eb80090faa 0x12404384e90622) (w 0x15a42f882d30ad2 0x124007877901aa 0x1ab 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1425561),(3,1026919682631073927),(4,1990871),(5,1026919682631073931),(6,1026919682631073939),(7,13893034119),(8,1121530461996646552),(9,14362787926),(11,242),(12,8929260072851966648458),(14,36574175471427284128686105),(16,69520835506153645921394856),(18,1094498968627798199),(21,12550856877),(22,1585333595798208599),(23,8892357563211104788655),(24,164713615011443249617939259378048704847886),(25,9740205157030922625030),(26,963884132261617799),(27,1094498968627798197),(28,1026919682966642856),(29,1425454),(30,7637758287067730985106),(32,9187573055373639557289),(33,124258371403944),(34,8892123369431062618246),(35,1581239),(36,13893066935),(38,8855473096552094556231),(39,1121528813668892750),(40,2039994),(41,1616840100485316630),(42,6899906540717217112215),(43,16712098023),(44,10552654589738923278358),(46,1121528812326477993),(47,842266599411122319),(48,1094477526070435974),(49,113262248468653),(50,9150296695278270079001),(51,129661463581753731118129226),(52,1094477526070583465),(53,911198830801286066893874798640),(54,932345739656478858),(55,10671013966),(56,176485642805336),(57,1085492317048397993),(59,564567458592767445992035500180),(61,12617969311017995788313),(63,8855365002463449587776),(64,963870386419859479),(65,34155954870290006558785615),(67,1523832),(69,36574175493948582075613232),(70,68915524037110641659658387),(71,6641625099887354978334),(73,36574175475925385258328089),(80,932341891634380959),(81,136905506881705),(82,74962256293718160569720998),(83,1585329197751664719),(87,1094475326912929942),(88,1089973926376087722),(89,8965959889170763694214),(90,3210102802481504575502),(91,102816082141259),(92,53332152672281),(93,132506319560910),(95,1103507265045233832),(96,73450766901234358413500550),(97,1544801198480482329),(99,1085434037160050744),(100,15168282765),(101,215),(102,12618009843414642122777),(103,41377150588619934404333561109649129642),(104,75264598415572714405855416),(105,1094501718346637516),(106,8966140050749990813834),(107,12618117935304398225478),(111,9003105606937009897652),(112,1017926778034184361),(114,8855148803294063091727),(115,963857191877607440),(116,13758734493),(122,12282405043),(127,132506453680328),(128,11437823592292419944470),(129,1026919682631073951),(133,716158662683549838),(141,1116998273187889209),(142,824252750724522122),(143,1026919682631073959),(144,130304208887976),(145,824246153117778006),(148,837753100084895775),(150,72543408422209337580191886),(154,596756014607177867081553363110),(155,12550856883),(156,34156139256653302219358225),(157,16175104176),(161,34155733468823776118898735),(165,1974448),(167,123615100178952994481725446),(168,1085463728873529489),(169,9187320823554715820205),(171,127008761127081),(172,1094498968627724434),(175,1094477525533565062),(176,1022419930287661190),(178,8412557569709665673355),(181,8966144558197707735208),(187,134156727894237),(190,8486322025807343861928),(191,102816082632846),(193,102816283877515),(199,8597218666330316988586),(206,102816418201768),(213,72846304045474638944657577),(219,9150670557827942711496),(220,131955220938833),(222,8855504605810728960144),(223,2900067),(224,91819019944070),(227,124804368777350),(229,15839404232),(231,95117554827398),(232,99515601338502),(235,111225640025575111036100625),(239,1085492868481974417),(241,1288072926217814033),(242,1040455770481967273),(243,193520556769363),(245,136355684122803),(256,129757540393166),(257,1085473625417654417),(258,1035927981128999046),(260,73450139590326567721648266),(261,614090803521047510010643480606),(263,1040455771018895529),(265,2454451366717455073229086317027350),(266,4169432588352093814832),(267,36574175471421784959795225),(268,16174751925),(281,36574175471421784959868953),(283,8892118868581690892434),(293,134156727795883),(294,4464634536726975143992),(295,8855401009271242760281),(297,121510397894811),(298,824254950418882710),(300,12550815919),(306,96218407903247),(309,75264192533143952200892568),(321,8412557569709195894923),(322,8966158064598543360168),(329,1121528813870227632),(341,869290946961055897),(363,1099011914104004786),(365,188030850195478),(367,133605025603765),(372,132506453745868),(396,117660227412057),(397,11806758476523107786808),(398,8855473062466562695215),(401,1771099123350428106766),(407,1117024663345430617),(414,136353804664921),(418,1085473625216508057),(419,869290946692645017),(428,1585320400987488281),(436,36574175471422335386771481),(447,8486466157489234174016),(453,1094501716869857418),(463,436896997912944662),(476,569517707961641409315949715604),(477,69520134529876093897367686),(484,102816082665619),(488,1116998272919207993),(489,83571004612695),(501,1099011914909532372),(505,9150269686871960772624),(506,134152364752979),(507,1085494515534741673),(508,1026919682631098536),(509,7564079388915934544008),(513,124258706907275),(515,435806883542358030672054009992),(516,136905037119669),(519,1085462078800461854),(524,2066283055127776673814),(530,8523413689380864647334),(534,136353804386393),(540,8412526041763293757582),(541,8892357563210836279438),(542,14832705692),(545,1121515068297052238),(546,1089973926577488042),(548,7084369463005371957271),(552,9187577545776241746090),(553,128106460790951),(558,13873536877025380991032),(559,8560329705974331482318),(561,14832697501),(568,12618117929806504124441),(571,614090803558139187331616596134),(576,133605831155925),(579,96218878451854),(580,8486322008206566809616),(582,8966144543353965183130),(588,15975722638825163579417),(589,106115020071065),(598,122408203798455938494070850),(599,10551893424772149927961),(602,1085497266461343889),(605,1085494517749383337),(627,121509793718447),(632,123314123386407213708361757),(633,133603213615279),(642,8855473083357954695207),(665,9150548933146991378588),(691,9150666051479267508390),(705,132506319282349),(751,16712081601),(762,4464580488031405129753),(763,14499438098204019736582),(771,3547439),(772,1099011913835569335),(782,3514649),(783,3547417),(788,1589819052812132374),(803,3481903),(812,3547447),(817,80273610948675),(822,3547457),(824,1999089),(825,14942313105852063088706),(826,102816082608270),(834,164713781428663573040849641862955673337890),(836,3481935),(837,3514703),(839,129757540368588),(840,3449175),(842,3514711),(844,13557440685),(854,35364769950886800243834932),(858,3449191),(863,11142297321521979711530),(866,1116972981198831736),(873,222109201236019),(883,1896081970556502072),(923,1121521666105114777),(956,102264380407942),(959,4169319985712931749905),(966,3383607),(967,1022417731398590602),(1062,12322934001327489499206),(1064,3383655),(1065,3383583),(1070,1117019159009239136),(1078,3449209),(1082,299616552525258935523852427281),(1090,133605830910133),(1095,3088743),(1096,8486430115490425069607),(1097,3481959),(1099,100617260703894),(1100,3088695),(1101,74962256293719262832951494),(1102,16711909557),(1103,3547423),(1112,133603213631658),(1113,1441214007528063023),(1124,36574175493949131160223792),(1130,16375980203),(1131,16175136976),(1133,136905506832562),(1136,3514721),(1139,3449143),(1142,3579060207452397428761),(1144,31435871654542306642878486),(1145,229),(1152,3247018808627060531226),(1153,3383639),(1155,3209985700644520189978),(1159,26599578134329822517215302),(1160,106114617548960),(1165,1116998272918749241),(1166,6899915550115495256198),(1167,136905506881720),(1169,16309330098),(1174,102816149790886),(1175,129755929600175),(1178,133606502359210),(1179,3383631),(1181,1085494517078286505),(1186,3247018808625449869326),(1187,1044962120432017583),(1194,1771099121151404851214),(1195,68915671624570731414888598),(1200,132505715417264),(1201,3481969),(1202,72846488431799447537066040),(1209,12549775403),(1210,102816753819802),(1214,1693488165703065656),(1215,455616342022563348727372857480),(1218,1085497266461565104),(1221,13872496542762075086873),(1222,13208332681418425950255),(1227,15167774859),(1231,16175087786),(1232,1508768004556062768),(1233,1089973926376145066),(1235,102816149790862),(1244,96218677321870),(1245,958573),(1250,13208954238642357551174),(1251,684599925757370391),(1260,13872496542762007986201),(1266,9150454355355659141272),(1268,1094477526070509718),(1269,1094477526070542490),(1272,133603213631642),(1274,1585320401323089945),(1277,936861984002801742),(1278,3247018815222519644182),(1279,3579064714899308666909),(1280,436897544447172630),(1286,2066283061724846407694),(1288,206716307021912),(1290,3579064714900986707990),(1292,1094475876803010707),(1293,134702725243050),(1294,3579064711049407315990),(1299,1085494518957400233),(1302,3579064711052628934726),(1304,2066283061724846440470),(1314,111225344855148633803726895),(1320,1288077325875011610),(1321,13208413754460270772294),(1322,824254950418858126),(1325,8966162581944348033224),(1328,16712098028),(1341,136351187296376),(1351,12618009843415447429145),(1352,792729753094414482),(1356,4169432579004432842800),(1360,16174096465),(1370,132506990485680),(1372,133606502359242),(1377,133605830860978),(1378,133605830877365),(1381,1974492),(1391,1121529911972421813),(1392,1999053),(1400,1094477525197996179),(1405,100067437764751),(1407,16309256373),(1408,16309387445),(1413,129755929501835),(1414,1116992773347090489),(1416,102816284008602),(1425,12550791322),(1427,1085463729074946190),(1429,8486322025257252274310),(1430,1044962122311000233),(1433,106115020095641),(1441,1121529913046163637),(1442,869295894964723857),(1444,12550750355),(1448,1103514961828012178),(1450,1661885444017373222),(1451,571996609764109550677930729494),(1452,1117025214175502509),(1455,98416425255046),(1456,8966135548799832473746),(1457,1040432681274695830),(1458,788210208669253766),(1464,16376299676),(1468,132504104665261),(1469,127008760782983),(1472,1035927976296177703),(1475,16712098018),(1476,8892199938323725557814),(1479,13577312602188029493265),(1480,12617969311018801094687),(1490,68915892971992665942253714),(1494,102816149790893),(1498,864790096045736000),(1499,824256600088977543),(1502,8523413693231168536710),(1503,133606166544550),(1505,133606233923750),(1509,121510397894802),(1513,15168135341),(1514,15168037037),(1516,102816753819818),(1523,16175136944),(1529,124258371461295),(1530,102816753770665),(1531,100949106403997718168330257),(1533,1040455770549117063),(1542,13577348635934797389872),(1554,1117024664621359272),(1558,9150454355355390812312),(1561,119311374590104),(1569,114912791191690),(1571,1876174),(1573,136905507012792),(1575,1094475325906346131),(1585,12550799535),(1590,1085495068780265643),(1594,124806650757288),(1595,8412557571359201657000),(1598,9187451429043555442858),(1610,1040432681274720431),(1614,8375664084311025746090),(1627,9150620988537844391975),(1628,1085495067438227601),(1629,12322780866295170981919),(1630,11437373169657520111647),(1646,6457081089160232771719),(1649,74962256293718159898493070),(1657,132505044361386),(1662,963885233048445062),(1666,132504909906065),(1671,16712098012),(1673,14765465781),(1674,36574175471427284128694297),(1676,16712097965),(1686,8966158068998334627974),(1692,133606166421685),(1700,102816216883354),(1704,1734183115005848895502),(1707,188022327369750),(1711,932341341543014539),(1713,108202661326189092844003375),(1714,119311374639259),(1715,136905506840755),(1718,932341341542989959),(1723,9187577548526832779416),(1732,136903694655641),(1733,1121529913046384852),(1756,136355347628144),(1758,16174678097),(1767,129754922934453)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2076578 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x15cc56285870119 0x1de4169892301aa 0x5c007804900da 0x15040fa8bc280db) (w 0x10b41b480930fba 0x2400087d50e36 0x1f3c043801700a2 0x23601d80470092)) (q (w 0x15c4021857f0fbe 0x5c0248ac50806 0x4a2021c06d07da 0x1f5c27f87570002) (w 0x24e00b80090faa 0x150c18883171191 0x15fc00587df0592 0x15d414082630af6))) (q (q (w 0x26c52a824504f6 0x1f5c3ea84b10126 0x10c28887dd0012 0x5c04387db07da) (w 0x3032005c04900da 0x143414081e116aa 0x914201827b04fe 0x4a2021c5430136)) (q (w 0x10c036c779021a 0x21c005800f0af6 0x5c00487d50eae 0x12427f87d70126) (w 0x1f5403687d68087 0x3561f68b0a80db 0x2c007804300da 0x24c3ab80170012)))) (q (q (q (w 0x32021c04909fe 0x16d42d980730b86 0x3543bc8b5f01b2 0x10c3ef8b590afe) (w 0x14400787dd0126 0x12400b87db0016 0x2ae401c8984801b 0x14442bf899f144e)) (q (w 0xfb403640399a72 0x24005800f1572 0x5c00684ff0eae 0x83c212400b8092) (w 0x161c0b5808d03da 0x34e401c87df0016 0x1f6c004800d0a22 0xeea005c0170092))) (q (q (w 0x338a006c0030136 0xc4a007cb7b03fa 0x56201cc1ff014a 0x17d441740438592) (w 0x1b12024c7c10e4a 0x12c4249406d8136 0x8c33a40738742 0x12dc03d40238052)) (q (w 0x2361218a1a80f7 0x24e55a81cb0b45 0x31b204dc3410621 0xa840d583f70aa2) (w 0x3560468670814b 0x2b609880ad0a15 0xa6c64a8bd91769 0x11c3f7813507ee))))) (q (q (q (q (w 0x2682071c1fb04f2 0x10dc29e84170a82 0x24741f186fb004e 0x88c63b86990532) (w 0xa0433a80750fde 0xb3c01e87e704f2 0x90c07187f303f6 0x15459140e3808e)) (q (w 0x90c1af80e316c6 0x11c3d080470f9e 0x121423c85b280ab 0x3b65c3801681c7) (w 0xa7414b84f30339 0x2c2077c01718c6 0x30b2058c047047a 0x11c46a825b0b76))) (q (q (w 0xdf40a989e481e7 0x3e60ec804706f6 0x17c468781bd1859 0x207ec1d3008e) (w 0xff42bb410781de 0x5c42e085a909f2 0xaa413180fd0bda 0x3e4077837916f2)) (q (w 0x41c079835f06c6 0x34641ab40f38162 0x74c058810701e6 0x33a058c04703b2) (w 0x298402b8b870ad6 0x33e2ef80b111e6 0x25cc50640f3802e 0x85c38440f98646)))) (q (q (q (w 0x1e4375870f0912 0xc9439540e581ca 0x255407c8cb703d2 0x8cc3b340f981ca) (w 0x1c4c3aa87690eda 0x239c18b8cbc81fb 0xc74311837903d2 0x39407c818d0502)) (q (w 0x402072c04701fa 0x188c11880f991ce 0x4060f4818d1aa2 0xbd417782d7002d) (w 0x3cc023837b13ca 0x1c844488216820f 0x20443de880f102a 0x43616f80168213))) (q (q (w 0x20a441585430091 0x141a024c82f1702 0x43e07e80490c52 0xde418b84df120d) (w 0x11c07e80e5055e 0x39405c871881cb 0x67421682c1021e 0x20402480b1021a)) (q (w 0x3cc077803b01fa 0x79a072c0470026 0x6244fe88530d42 0x3f40728361029a) (w 0xec024842d0102 0x11c00980f301de 0x1f22087c4ff01cb 0x1caa088c72d01f6)))))) (q (q (q (q (q (w 0x45639886eb03ae 0x1f343e381d70ded 0x45e088811501f6 0xc744c589bb00d5) (w 0xe8408a87c71082 0x21b408b8a15009a 0x142c35286a312c6 0x6a408781090372)) (q (w 0x4c01d804901ca 0x3cc083842d008e 0x13fc390404981de 0x1a8449b8bf700d7) (w 0x2040d486eb0a16 0x10b4083803b0e56 0x3bc023801301e6 0x39421a806a81cb))) (q (q (w 0x11c04081a90dd6 0x2e2409d40e5820e 0x39407d801705be 0x11c009804911e6) (w 0x3944e387c081cb 0x1afa072c0470026 0x17dc118860b0066 0x534025807906c6)) (q (w 0x13fc3b084190202 0xf0c00a83a11012 0x4c42498491018a 0x191c30e8695025e) (w 0xc9418286550cae 0x1e243fe87c10e4a 0xec4178b811052 0x11c00980f3085a)))) (q (q (q (w 0x39a00ac0e501de 0x7a42fa85411972 0x11c00980490076 0x8640ce403381de) (w 0xad465c83790456 0x1c3c01987088097 0x12407980b10096 0x238427885068067)) (q (w 0xc1420c8657029e 0xc94042873f0a8a 0x202c08081af0bea 0x203c40a87f90f02) (w 0xcc3ae88910dfe 0x3cc21681070076 0x39407780470026 0x2b41384033802a))) (q (q (w 0x195c323861d11c2 0x103c19283050caa 0x142a042c1e90202 0x187447081310156) (w 0x103c19283050cae 0x2160f4808500f2 0x210403c80311289 0x6cc0b680850ece)) (q (w 0xec05880330152 0x3cc21681070092 0x39407780470026 0xc940634031802a) (w 0xc9420740339082 0x227c32c84af060a 0x7a41d084930d2e 0xec05880310066))))) (q (q (q (q (w 0x4c079842d0092 0x5407280ef008e 0xc145fb83f28063 0x1a5c34986590d12) (w 0x2160f483a10926 0x2a619284ff1029 0x1b6427f845d1029 0xc1432b878d11c2)) (q (w 0xec0f480850152 0x11c00980f3085a 0x6a400a80e501de 0x12401981070062) (w 0xc600a80f3085a 0x3940d4808500d5 0xec018872b002a 0x4c079842d020e))) (q (q (w 0x1baa019c0ef008e 0x22403c87210096 0x1cac01987130202 0x12401d80b10062) (w 0x1d52018c0e501de 0x4c38c80338172 0x1260188047002a 0x12e1d084351429)) (q (w 0x1bdc02584ff0f79 0xc43e380490352 0x10b408380e5002a 0x5602380f30026) (w 0x2f0a018cbc3002d 0x55c1bc821b044e 0x5c16f819d0a22 0x3bc00080150162)))) (q (q (q (w 0x12629180be802b 0x5a035c5c3002d 0xad45a2408591b6 0x16407c86228113) (w 0x2c3e681e109fe 0x9fa02cc363029a 0x2d2402c8d6d00da 0x1b6578801680b3)) (q (w 0x357c04f8b490d89 0x13ec41140a99372 0x1f3402cc059020a 0xd7c054883b18ee) (w 0x1f3445881ea8153 0xd7c054826300b2 0x1665a483631522 0x16602c84ff0ed9))) (q (q (w 0x2a62054c2cb002d 0x21142a08317086e 0x15409a894716c6 0x16440a883b04ce) (w 0x227c07b81e280ab 0x2e3c0a386d10e62 0x14f42a08845184a 0xa0402c88150ce2)) (q (w 0x1114387802318c6 0x268c17881d50f9a 0x1545a88243177e 0x318c1408243177e) (w 0x8e387876d0046 0x318c41d80d5005d 0x1dfc05b8138805f 0x641658ba50fee))))))) (q (q (q (q (q (q (w 0x53441d802f108a 0x2c8c63180db102a 0x90c02c870f0eda 0x244013801b0046) (w 0x318c3628277013a 0xd7c591805b01b6 0x2c28040198486 0x8e1538d048037)) (q (w 0x3c1ca859d0d1d 0x2d845e18d6708ce 0x145fd81fd02b2 0x9ea007c5110012) (w 0x265c44d868f0b3a 0x7441c88395048a 0xa1417982cd07d6 0x114c0f88511188e))) (q (q (w 0x5aa013c0091a5a 0x2401b85830aa2 0x86c25d402f8a22 0x344000835080ab) (w 0x17b4131858f175a 0x33c28e8c750bde 0xa6421c40098012 0x24d400b4059853e)) (q (w 0x1bc07d872080b7 0xb3400b406f8002 0x2ae2df80168123 0x5a056c5b1002d) (w 0x144400b40b18b66 0x2fe2dd8016816f 0x5a062c9e9002d 0x298400b40c79432)))) (q (q (q (w 0x3461f58016819f 0x5a06ac481002d 0x296c00b40db9686 0x39e458801681cb) (w 0x5a077cac3002d 0x312c00b40f38c12 0x3e656f801681ef 0x5a080c885002d)) (q (w 0x247c00b41079a1e 0x43e69c80168213 0x5a02bc057002d 0x37c00b41158412) (w 0x306060801681bf 0x5a08bc24b002d 0x18400b411982be 0x496246801680c3))) (q (q (w 0x5a093cd19002d 0x27ac00b40418082 0x4ae0b580168253 0x5a099cd8b002d) (w 0xe2c00b4037806e 0x4e60bb8016826b 0x5a09dc9f1002d 0xa1400b413d95fe)) (q (w 0x28e0518016827f 0x5a034c069002d 0x34c00b40438086 0x2ce059801681a7) (w 0x5a012c025002d 0x34b400b4145989e 0x38e0718016828f 0x5a0a7cb01002d))))) (q (q (q (q (w 0x3c00b40af815e 0x9e0138016801f 0x5a017c02f002d 0xc8404340098012) (w 0x91459540178f6e 0x28b204cc0030132 0x543dc41538866 0x55e05b813882ab)) (q (w 0x1f5c18c89ff0ead 0x56617d80130e76 0x1d5a0adc57f029d 0xe44072415f802a) (w 0x5a627f875481cb 0x1400381fd046d 0x2740fe827e800b 0x134c149839a800f))) (q (q (w 0x11ec5e585ee82d7 0x36627d80d908ce 0x1cda0b6c8f305d1 0x23cc4ab416f91e6) (w 0x5de47981de82e7 0x40a0bcc8f307f1 0x23cc092410391e6 0x5ee4798282824b)) (q (w 0x4aa0c0c8f30875 0x23cc07f412b91e6 0x596479816481ff 0x13a03bc8f300ed) (w 0x23cc08f404f91e6 0x34e47980d2823f 0x162017c8f3005d 0x23cc002405991e6)))) (q (q (q (w 0x5ae479816a800b 0x61e3fd810505b5 0x1fea0c5c0cb0029 0x2e438f40d781ae) (w 0x1f440a68b230002 0x355c34b889f14a2 0x64e27d87fb020a 0x6140cec0cb0a01)) (q (w 0x52a0c2c7fd0326 0xc841ba814b8502 0x61427f875a8327 0x117c02a80308343) (w 0x68401b802f0206 0x2dc2c181850eb6 0x1f42017c7d10196 0xe0405a80750cea))) (q (q (w 0x32f402ac1e1070a 0x41416d86970cb2 0x6163fd84ff0eb6 0x224c20a8aa10a51) (w 0xb6c0d0c6930d12 0x1ffc1c383830702 0xe040d041a3805e 0x6020d0c3870706)) (q (w 0x12c44028d8900ba 0x271202ec4a90ffa 0x1d420d86870d6a 0x123c1c3838300ba) (w 0x1761c083850342 0xa0415283750fc9 0x1ad4294854117ce 0x105434686870cda)))))) (q (q (q (q (q (w 0x3ec38f805d0852 0x1fec0c287f90346 0x1ffc1c383830702 0x1f4202ec0cb005e) (w 0x196418082c106be 0xe041c3852f0d76 0x1ffc02e87a303d2 0x52c1364181805e)) (q (w 0x1aec30381810462 0x1743d181e90a5e 0xbc3ff83870702 0x1f9414486fc80bb) (w 0xa042bf8379096a 0x1aec30386bf0297 0xe1c1c081e90a5e 0x17418b802f0ffe))) (q (q (w 0x2d427d87fa8303 0x269c05080750eb6 0x28612183850702 0x1f94190804f1009) (w 0x28667980a1054a 0x10440c087a30486 0x10d43fe40b580ba 0x1ae437e868b082a)) (q (w 0x15040c78529054e 0xbec1c383830702 0x606121802f0ffe 0x14bc17f80cb05b5) (w 0x10a420a86870d6a 0xe040d0818111ae 0x1ffc02e83870706 0xa046de4181805e)))) (q (q (q (w 0x181c34586bf082a 0x7a429786bb0d72 0x2d43fc81810f46 0x1ffc1c383830702) (w 0x3ec38f40b5805e 0x32c00087fb05b6 0x1f94101871e830b 0x63e18b8321064a)) (q (w 0x1c7c18f80890fc9 0x1f43ad86fd0002 0xc5c1c1841b1976 0x7a429786b90d16) (w 0x1ffc1c083870f46 0x13fc3fc407d805e 0x1e40a582708113 0x13c402818f0dfa))) (q (q (w 0x1d6c35d8607062e 0x8c43fc8cf30112 0x7a4297807d016a 0x1ffc3d18381070e) (w 0x1fe2017c05d005e 0x8c401781810142 0xbe3e8805d016a 0x21343fc84fb01ad)) (q (w 0x20041c283830702 0x24dc48187fd100a 0xe044c6404f805e 0x1a540c2405d870e) (w 0x1763d1805d0d72 0x17602e80570ffd 0xc841ba804f0cc9 0x1f94145805d100a))))) (q (q (q (q (w 0x13e3d1802f1002 0x15ec02d823d02f1 0x36c2a085550b2a 0x21343fe405d816e) (w 0x1f635c80798d16 0x13e3e8818b009d 0x1a4c44980550a5d 0x1fec27f875b030e)) (q (w 0x13c1c3838109f6 0x1f452940558ffe 0xe0c1c08051100a 0xbc40087ff070e) (w 0x1e203ec0550ff2 0xbc40083830702 0x2ca03cc0550ff2 0x26404e866302c6))) (q (q (w 0x1a1c34881870eb6 0xe0c33a80750836 0x1543fc804f05f6 0x14bc0f080cb00fa) (w 0xe041c380790d72 0x47c2b340558ffe 0x15c0808bd303ca 0x1f4403ac0b70486)) (q (w 0xbe02a804f005e 0x1c7c40280f10135 0x1a4425984b105b6 0x21342198687121e) (w 0x1eec1c283830702 0x9f2027c7fb005e 0x1e3c44b40558542 0x14046e78c750306)))) (q (q (q (w 0x1f4409b802b004a 0xbc3dd800b0afe 0x2c3fc40798196 0x32c02787fc80fb) (w 0x1eec09b80791002 0xbc3dd807d005e 0x9940c6402f8fa2 0x13e336889f06ea)) (q (w 0x81202ac1f100a9 0x2d9203cc67502fe 0x26e408581ef048a 0x664059407d84fa) (w 0x66403681c08113 0x269c4968243013a 0x69403e84068137 0x1f60e9803f012a))) (q (q (w 0x28c05f8ae102dd 0xd2c05f80108143 0x4ca008c0a10196 0x41a05ac0cb01aa) (w 0x27ea06ac0a308fe 0x195427f88931ac6 0x44405c83050ed2 0x20ac41e85050f92)) (q (w 0xb0404240d78e5a 0x1e34248830308b6 0x358c03740859206 0x20407d84ff0e56) (w 0x99c0658013010a 0x5a43de406f90a2 0x1f0438c8a450172 0x1994334896300de)))))))) (q (q (q (q (q (q (q (w 0x4c067857b1166 0x1fc285406f8196 0x2143ac86a109fe 0x1c7422487b90172) (w 0x143406b806f0fd6 0x142037c0cb0026 0xcfc037803b17ea 0xf541ed80f7062e)) (q (w 0x34c02080d509aa 0x12a461980b502da 0x4405080cb0146 0x20c27081528023) (w 0x4dc0c181148083 0x1ab2037c0c70196 0x1fe01784ed09d6 0x382041c09d0111))) (q (q (w 0x2f4c095817f0846 0xde065803717e6 0x2dc018897d0159 0xc0c18282c103c2) (w 0x2cca018c8e710da 0x94c6894085834e 0x1ac07a83110162 0x28605d8aca8113)) (q (w 0x31f2051c4ff00c5 0x90c051812b193a 0x4401b80990136 0x32740a440a389fa) (w 0x18c0c88197003e 0x26c59180790cea 0x1cc453d80370132 0x12a404380a30032)))) (q (q (q (w 0x4c25984b109fe 0x39200cc52509fa 0x1ac05680d1004e 0x3c5de81f1027e) (w 0x13f427f80b7006e 0x13f400984b11082 0x98c06740278032 0x3624010c1030042)) (q (w 0x9c00880570e56 0x13fc25484b30032 0x8200cc4fd0026 0x8602b84ff0022) (w 0xbbc29483f500a5 0x14342f2854101f6 0x3b4055826b0e4a 0x13f400987c11b12))) (q (q (w 0x20a41d080210022 0x8627e801300ae 0x1a3c35783f10959 0x9e017850d037e) (w 0xfc02480ef00b1 0x3241fd80d1017a 0x15c4100868f072a 0x121c0d284fd09fe)) (q (w 0x139c2f5403f812a 0x1b642ec87d70b6e 0x20bc42e8a5310a2 0x8c19740499052) (w 0x1f5a011c4fd0092 0x8c1f78053925e 0x2dc04c88290742 0x209427f8027007e))))) (q (q (q (q (w 0x13f4216882f0026 0xa04045832e8047 0x20a413d81510742 0x13f428680b70ad6) (w 0x9e2bd8095105e 0x9c01fc0370fad 0x8e27e80130046 0xe3c02481b7065d)) (q (w 0x13fc27e8c4307de 0x9e41483a100a6 0x15fc19782950115 0x20a41d080270af6) (w 0xfc28680b70132 0x20bc48d80230e06 0x643f584a90042 0x9aa00cc4fd0026))) (q (q (w 0x23c42a080218022 0x1fac18f88290742 0x4c3e0872501f6 0x174043402389fa) (w 0x22ca013c54d1056 0x9c18f86d10cda 0x9ac2a6882b0516 0x1fac39280230022)) (q (w 0xf4c01d84a90f82 0x64000842d0026 0x13a4083402389fa 0x9e1458433042a) (w 0x3b42bf84090011 0x93c2ad8087017e 0xf4c2548541004e 0x8427e8013085a)))) (q (q (q (w 0x10b401184b30e3a 0x12a400c803b0002 0x110a00cc4fd0026 0x12c427f881509fe) (w 0x13fc25480191012 0x176a00cc4fd0026 0x7ec0a240219132 0x6e065801a8047)) (q (w 0x176c28382e500fd 0x214c1de886d0d42 0x240450e89070c46 0x1fa013c10514a2) (w 0x177428382e5078a 0x214c43686a10bb6 0x62450e8a310c46 0x1260178684807f))) (q (q (w 0x84a029c02f0ce5 0x32c060402f805e 0x18e065811680bb 0x136396804d00f5) (w 0x1e621488e106b1 0x22e06580510859 0x26e19a812101cd 0x244ba825301f1)) (q (w 0x4e406585ed0136 0x41c08480bf0137 0x12a4008808b0147 0x1142045c0cb085a) (w 0x19aa055c243011a 0x15fc0c9896500f2 0x2b6044835a80f3 0x3c409d88970622)))))) (q (q (q (q (q (w 0xd403087411402 0x11c045819d0ebe 0x2ee06587d5026e 0x4ec44b8089023d) (w 0x60c0158123018a 0x32c3ea81370176 0x161c11f805a8057 0x43c0a3805d023e)) (q (w 0x1f3a001c0030196 0x16e0438047065a 0xe401d80230ef1 0x4d43ef811d0286) (w 0x1f4c05b80030142 0x1374516400389fe 0x143401cc4290092 0x1f7c2bf80a112ca))) (q (q (w 0xc3ee83a11a2a 0x13fc3e987770fb2 0xac023805b0f9e 0xe045801b010e) (w 0x1bc09d88970159 0x4dc02381830f1e 0xc015c0cb004a 0xd403040038036)) (q (w 0x259422380fe806b 0x3ca024c32d0afe 0x11c44ec85b708b6 0x4dc24c86970dc6) (w 0x10c09f405b865a 0x2dc27f80cb0046 0x8e27f80cb014a 0x13fc06580b708ee)))) (q (q (q (w 0xac3b0404383f6 0x32c40b87d700b6 0xc02387eb105e 0x4c05c87568007) (w 0x1a8a02dc0030196 0x7405387dd0062 0x1edc03c80fb0fbe 0x21c02d84ff0fa6)) (q (w 0xc009808b161a 0x2e40af401d8196 0x2dc5ab40318196 0x1cc1ce87dd00b7) (w 0x17619280fb019a 0x11cc369842b00a5 0xd642838a111316 0x1a8436c812f0606))) (q (q (w 0x1a5c481861f0cb2 0x13fc3e9839f00ba 0x1edc07d83250062 0x22c00e80870f9e) (w 0x7606580030026 0x276417683c700fd 0x4bc09885071422 0x240c30f86a10db2)) (q (w 0x3ec0668a150d2e 0x25c04789a68063 0x2e407e820b0076 0x334086839d00b6) (w 0x19401980c30092 0x4c045819d0102 0xc586801d0196 0xec0a188448067))))) (q (q (q (q (w 0x12640a80370142 0x21146dc814f02ed 0x23b4020870f0852 0x2dc42083a10096) (w 0x1f3440a80fb0092 0x1f22024c0cb0026 0xdc050803b0286 0xe44b2404b8f7a)) (q (w 0xe8468a87c90afe 0x12c28680b70f8e 0x4c3b987c30f7a 0xc6c01d40398196) (w 0x16dc017866d00c6 0x93402686ab0a36 0xe7426c805b13ea 0x30c0188a8f00f2))) (q (q (w 0x32c009803901f6 0xcc27f80490116 0xc586801d0116 0x2e400a8758805f) (w 0x7406580030026 0x543fb4033805e 0x16c00a837e8073 0x3ec1928031073a)) (q (w 0x13fc065801302aa 0x7401780390066 0x76065808b0006 0x106431185270dcd) (w 0x202427f876114a2 0x138c02d88290742 0x30c03d8491073a 0x20bc3e080fb064a)))) (q (q (q (w 0xc009808b003a 0x16dc01040038196 0xd8c16080630606 0xf4401f814d06c2) (w 0x1c9c38d80350e32 0x280438880cb0e62 0x202009c0030116 0x140400980cb0016)) (q (w 0xc38980cb0e4a 0x4c015871a8027 0x1d401d401d8006 0x28439681430e36) (w 0x1c74392808b016e 0xc00984ff0e42 0x2592010c01d07a2 0x1cb42bf819300e2))) (q (q (w 0x8439583a10082 0x32c39187310116 0x13fc390871d0e4a 0xf4400187190026) (w 0x5438d4013803a 0xe00180cb0026 0x4e02781e10609 0x3e45888d650155)) (q (w 0x14200ac0cb0152 0x2fc0838d770136 0xc00880030196 0x76231889c8007) (w 0x8600183450001 0x21c00581590f6d 0x4a005c19d0196 0x89c21240138cb2))))))) (q (q (q (q (q (w 0x2f5409581f1165a 0xb2015c0cb016e 0x1a5c3558b9109b6 0xcf408280270026) (w 0x1f3c3ec87e30236 0xc00087d70f6e 0x4e00d80cb0faa 0xc6c484d10039)) (q (w 0x6c093812a8037 0x32c00580130022 0x1ac0ab400b8eae 0x6740158013827a) (w 0x4aa00dc0030002 0x7615581ad068e 0xee401e8afb0259 0x3ac071847f0122))) (q (q (w 0x53c5b885690ad6 0x10f409c81b106f2 0x32c09e8b3300d6 0xd0c24d80470002) (w 0x6c0ce80210006 0x11c29940218016 0x8400e80cb0016 0x2c00180010196)) (q (w 0x4e42f7400b80a2 0x7c40a3401d80d6 0x10c065813f001e 0x13fc00180010026) (w 0x44c057400f8016 0xa8404940138006 0x45ac857f0206 0x56c007800b0006)))) (q (q (q (w 0x17744478a528043 0x1f7c00b85430742 0x1f3c04387d30fba 0x5c286801c802f) (w 0x32c00784ff0faa 0x2c00980190042 0xf8c03386b88027 0xe84286857514a6)) (q (w 0x1f7c5ea82390b0e 0x404387d30fba 0x13fc06587d50006 0x76010800f0016) (w 0x44c12a81030fae 0x4c00580030002 0x25402c807c804f 0x4ac43a80990df2))) (q (q (w 0x1f3c04387dd0fbe 0x16dc0018001003a 0x6400b850d01be 0x2c27f800f0042) (w 0x4c01380cb0faa 0x214005400f8fae 0x40a009c003001e 0x41a380131222)) (q (w 0xc005800f034e 0x32c086400b80a2 0x120c0b5400f8016 0x66c0a4814112c2) (w 0x5445938045032a 0x4ac00282350536 0x8c00580cb06a6 0x33f2002c0030002))))) (q (q (q (q (w 0xa8449d84bb013a 0x32c007800500aa 0x6c27f80030002 0x73c0b1806c800b) (w 0x32c0958235000e 0x2dc23b400782ca 0x14007800703e2 0x2c00180010196)) (q (w 0x2d2002c01b09fe 0x4405180bf0012 0x1602b8004800f 0x3640b381730019) (w 0x23458880b101ba 0xc0ea81d90152 0x3e11a80e68013 0x5f46a483c902cd))) (q (q (w 0x4ac11a800f001a 0x5fa004c0090196 0x674004824300be 0x1400580030002) (w 0x5e05482588027 0x2edc0948163038d 0xc0658025026e 0x9fc00f897e8033)) (q (w 0x6640cb81911656 0xd4c0be8d4902c6 0x32c09582350032 0x6e00b81650006) (w 0x6c0b2808302fd 0x2c0028013002e 0x672009c0030002 0x2c00180010012)))) (q (q (q (w 0x59400c80068013 0x5409582350012 0x406580130022 0x26002800b0006) (w 0x17c40ba817100ed 0xf4014800301d2 0xd7c0928353039e 0x5f4131817b0792)) (q (w 0x4ac11a819d001e 0x1400480170196 0x1c00180010016 0x5c065812b001e) (w 0x1e00180010016 0x5fc04f81610165 0x1c034800d006e 0x2c0028009033a))) (q (w 0xa002c0030002 0x67c0ae811919ba 0xc0008009000a 0x5818b0016) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h16 h45 h55 h59 h61 h94 h95 h97 h109 h112 h117 h119 h123 h125 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u57 := (R u63 (R u61 (R u45 Z3136 45) 61) 63)
  have u29 := (R u63 (R u61 (R u45 Z3140 45) 61) 63)
  have good : Claims4 f s2076578 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4095,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z964,(R u98 Z1938 98),Z3333⟩,⟨Z315,Z1182,(R u98 Z2157 98),Z3645⟩,⟨Z529,(R (R Z1363 u31 31) u59 59),(R (R u111 (R Z2430 u109 109) 111) u112 112),Z3907⟩,⟨(R Z722 u94 94),(R u34 (R u1 Z1663 1) 34),(R u117 Z2782 117),Z3993⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4121 u57 57),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1000 82),(R u111 Z1995 111),Z3460⟩,⟨Z346,Z1215,(R u111 Z2207 111),Z3758⟩,⟨Z555,Z1401,(R u98 (R u82 Z2586 82) 98),Z3928⟩,⟨Z805,Z1763,(R (R Z2907 u119 119) u128 128),Z4019⟩⟩,⟨⟨⟨Z185,Z4156,Z185,Z185⟩,Z1063,Z2031,Z3524⟩,⟨Z405,Z1235,Z2242,Z3816⟩,⟨Z612,Z1430,Z2647,Z3950⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1802 34),(R u126 Z2997 126),(R Z4041 u112 112)⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1114 82),Z2093,Z3603⟩,⟨Z455,(R u18 Z1293 18),(R u61 (R u45 Z2293 45) 61),Z3863⟩,⟨Z652,(R (R (R Z1496 u94 94) u95 95) u125 125),Z2695,(R Z3972 u112 112)⟩,⟨Z917,Z1850,(R (R Z3118 u123 123) u128 128),(R (R Z4062 u29 29) u57 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4105 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,Z970,(R u98 Z1948 98),Z3341⟩,⟨Z320,Z1190,(R u98 Z2163 98),Z3684⟩,⟨Z536,Z1369,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3912⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u34 Z1721 34),(R u126 Z2793 126),(R Z3999 u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4135 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1010 82),Z2011,Z3467⟩,⟨Z353,Z1222,Z2223,Z3763⟩,⟨Z564,Z1411,(R (R Z2615 u55 55) u59 59),Z3933⟩,⟨Z811,Z1779,Z2947,(R Z4025 u112 112)⟩⟩,⟨⟨Z194,Z1070,Z2044,Z3542⟩,⟨(R u1 Z423 1),Z1265,Z2257,Z3828⟩,⟨Z616,Z1437,Z2665,Z3957⟩,⟨(R u18 Z890 18),(R u34 Z1814 34),(R u126 Z3004 126),Z4046⟩⟩,⟨⟨Z275,Z1135,(R (R Z2115 u97 97) u109 109),Z3617⟩,⟨Z498,(R u18 Z1303 18),Z2329,Z3881⟩,⟨(R Z669 u109 109),Z1514,(R u117 Z2732 117),Z3977⟩,⟨Z935,(R u117 Z1881 117),(R u126 Z3220 126),Z4068⟩⟩⟩,⟨⟨⟨⟨Z88,Z4110,Z88,Z88⟩,(R u18 Z981 18),Z1958,Z3395⟩,⟨Z332,Z1199,(R (R Z2193 u47 47) u59 59),Z3719⟩,⟨Z543,(R (R Z1390 u95 95) u123 123),(R u117 Z2525 117),Z3918⟩,⟨(R u111 Z754 111),(R u98 Z1736 98),Z2859,Z4009⟩⟩,⟨⟨⟨Z159,Z4145,Z159,Z159⟩,Z1023,Z2017,Z3493⟩,⟨(R Z378 u16 16),Z1226,Z2229,Z3774⟩,⟨(R Z590 u16 16),Z1421,Z2623,Z3938⟩,⟨Z820,Z1791,(R (R Z2960 u123 123) u125 125),Z4030⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1087 18),(R Z2058 u112 112),Z3572⟩,⟨(R u65 Z440 65),Z1274,Z2269,Z3832⟩,⟨Z620,Z1441,Z2680,Z3962⟩,⟨(R u82 Z903 82),(R u98 Z1828 98),Z3071,(R Z4051 u29 29)⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1154 u31 31) u55 55),(R u34 Z2134 34),Z3632⟩,⟨Z512,(R u82 Z1322 82),Z2342,Z3898⟩,⟨Z701,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R u117 Z2747 117) u119 119) u125 125),Z3982⟩,⟨Z950,Z1905,(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128),Z4073⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4116,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z986 18),(R (R Z1983 u47 47) u55 55),Z3424⟩,⟨Z340,Z1211,Z2198,Z3726⟩,⟨Z547,Z1395,(R u34 (R u18 Z2560 18) 34),Z3923⟩,⟨(R u111 Z765 111),(R u98 Z1742 98),(R (R Z2884 u55 55) u64 64),Z4013⟩⟩,⟨⟨⟨Z175,Z4149,Z175,Z175⟩,(R u117 Z1053 117),Z2025,Z3500⟩,⟨Z401,Z1230,Z2235,Z3791⟩,⟨Z598,Z1426,(R (R Z2642 u119 119) u123 123),Z3944⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1796 u97 97),(R (R Z2990 u57 57) u62 62),Z4035⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1095 18),(R Z2063 u112 112),Z3579⟩,⟨(R u65 Z447 65),Z1285,(R u61 (R u45 Z2282 45) 61),Z3858⟩,⟨Z645,Z1445,Z2690,Z3966⟩,⟨(R u82 Z910 82),(R u98 Z1838 98),(R (R Z3093 u59 59) u64 64),(R Z4057 u29 29)⟩⟩,⟨⟨Z308,(R (R Z1177 u95 95) u119 119),(R u98 Z2148 98),Z3639⟩,⟨Z519,(R Z1337 u94 94),(R (R Z2377 u109 109) u112 112),(R Z3902 u29 29)⟩,⟨(R Z718 u94 94),(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R u117 Z2752 117) u119 119) u125 125),(R Z3986 u29 29)⟩,⟨Z960,(R u34 Z1923 34),Z3321,Z4079⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4097 u57 57),(R u65 Z24 65),(R u65 Z24 65)⟩,Z966,(R u98 Z1942 98),Z3335⟩,⟨Z316,Z1184,(R u98 Z2158 98),Z3651⟩,⟨Z530,(R (R Z1364 u31 31) u59 59),Z2446,(R Z3909 u112 112)⟩,⟨(R Z723 u94 94),(R u34 (R u1 Z1666 1) 34),(R u117 Z2783 117),Z3994⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4122,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1007 82),(R u111 Z1999 111),Z3463⟩,⟨Z348,Z1216,(R u111 Z2209 111),Z3760⟩,⟨Z557,Z1403,(R u98 (R u82 Z2587 82) 98),Z3929⟩,⟨Z806,Z1769,(R (R Z2909 u119 119) u128 128),Z4020⟩⟩,⟨⟨⟨Z186,(R Z4162 u57 57),Z186,Z186⟩,(R u117 Z1064 117),Z2040,Z3536⟩,⟨(R u1 Z414 1),(R (R Z1260 u29 29) u57 57),Z2247,Z3817⟩,⟨Z613,Z1432,Z2652,(R Z3952 u112 112)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1803 34),(R u126 Z2998 126),Z4042⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1115 82),Z2100,Z3613⟩,⟨(R Z484 u2 2),(R u18 Z1296 18),(R u61 (R u45 Z2295 45) 61),Z3864⟩,⟨Z656,(R (R (R Z1497 u94 94) u95 95) u125 125),Z2696,Z3973⟩,⟨Z922,Z1852,(R (R Z3119 u123 123) u128 128),(R Z4063 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4106,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z971 18),(R u98 Z1949 98),Z3352⟩,⟨Z329,Z1191,Z2166,Z3686⟩,⟨Z539,Z1370,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3914⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u34 Z1723 34),(R u126 Z2794 126),(R Z4000 u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4137 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1011 82),Z2013,Z3488⟩,⟨Z360,Z1223,Z2224,Z3764⟩,⟨Z565,Z1412,(R (R Z2616 u55 55) u59 59),Z3934⟩,⟨Z814,Z1780,Z2948,Z4026⟩⟩,⟨⟨(R u1 Z205 1),Z1076,Z2047,Z3543⟩,⟨(R u1 Z426 1),Z1268,Z2258,Z3829⟩,⟨Z617,Z1438,Z2673,(R Z3958 u57 57)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1815 34),Z3007,(R Z4047 u57 57)⟩⟩,⟨⟨Z282,(R Z1150 u31 31),Z2117,Z3618⟩,⟨Z501,(R u18 Z1306 18),(R u45 Z2330 45),Z3895⟩,⟨(R Z670 u109 109),(R (R Z1525 u29 29) u62 62),(R u117 Z2733 117),(R Z3978 u57 57)⟩,⟨Z941,(R u117 Z1888 117),(R (R u126 (R Z3224 u125 125) 126) u128 128),(R Z4070 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R Z4111 u57 57),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u18 Z982 18),Z1971,Z3397⟩,⟨Z333,Z1200,(R (R Z2195 u47 47) u59 59),Z3721⟩,⟨Z544,(R (R Z1392 u95 95) u123 123),(R Z2538 u97 97),Z3919⟩,⟨(R u111 Z757 111),(R u98 Z1737 98),(R (R Z2880 u55 55) u64 64),Z4010⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4146,(R Z164 u2 2),(R Z164 u2 2)⟩,(R (R Z1048 u29 29) u53 53),Z2019,Z3495⟩,⟨Z395,Z1227,Z2230,Z3784⟩,⟨Z592,Z1423,Z2630,Z3940⟩,⟨(R Z825 u112 112),Z1792,(R (R Z2961 u123 123) u125 125),(R Z4031 u57 57)⟩⟩,⟨⟨(R u1 Z213 1),(R u18 Z1089 18),(R Z2059 u112 112),Z3575⟩,⟨(R u65 Z441 65),Z1277,(R Z2270 u112 112),Z3848⟩,⟨(R u45 Z622 45),Z1442,Z2681,Z3963⟩,⟨(R u82 Z906 82),(R u98 Z1829 98),Z3086,(R Z4053 u29 29)⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1155 u31 31) u55 55),(R u34 Z2135 34),Z3633⟩,⟨Z513,(R u82 Z1323 82),Z2344,Z3899⟩,⟨Z702,(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R (R u117 Z2748 117) u119 119) u125 125),Z3983⟩,⟨Z951,(R u34 Z1910 34),Z3317,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4117,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z997 82),(R (R Z1984 u47 47) u55 55),Z3434⟩,⟨Z342,Z1212,Z2200,Z3729⟩,⟨Z548,Z1398,(R u34 (R u18 Z2561 18) 34),(R Z3924 u29 29)⟩,⟨(R u111 Z768 111),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2897,Z4014⟩⟩,⟨⟨⟨Z176,Z4150,Z176,Z176⟩,Z1057,Z2026,Z3505⟩,⟨Z402,Z1231,Z2236,Z3792⟩,⟨Z606,Z1427,(R Z2643 u119 119),(R Z3945 u29 29)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1799,(R u126 Z2992 126),Z4036⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1103 82),Z2064,Z3582⟩,⟨(R u65 Z449 65),Z1286,(R u45 Z2283 45),Z3860⟩,⟨Z646,Z1446,Z2691,Z3967⟩,⟨(R u82 Z912 82),(R u98 Z1839 98),(R (R Z3094 u59 59) u64 64),(R Z4058 u29 29)⟩⟩,⟨⟨Z309,(R (R Z1179 u95 95) u119 119),(R u98 Z2151 98),Z3641⟩,⟨Z522,Z1341,(R u127 (R u111 Z2425 111) 127),Z3903⟩,⟨Z719,(R (R (R Z1655 u94 94) u95 95) u128 128),Z2753,Z3987⟩,⟨Z961,(R u98 Z1932 98),Z3325,Z4081⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4099,(R u65 Z25 65),(R u65 Z25 65)⟩,Z967,(R u98 Z1943 98),Z3337⟩,⟨Z317,Z1186,(R u98 Z2160 98),Z3680⟩,⟨Z531,(R (R Z1366 u31 31) u59 59),(R (R Z2456 u47 47) u64 64),Z3910⟩,⟨Z724,(R u34 (R u1 Z1668 1) 34),(R u126 (R u117 Z2787 117) 126),Z3995⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4133 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1008 82),(R u111 Z2002 111),Z3464⟩,⟨Z350,Z1217,(R u111 Z2214 111),Z3761⟩,⟨Z558,Z1404,Z2594,(R Z3931 u112 112)⟩,⟨Z808,Z1770,(R (R Z2910 u119 119) u128 128),Z4022⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4163,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u117 Z1065 117),Z2041,Z3539⟩,⟨(R u1 Z415 1),Z1262,Z2252,Z3823⟩,⟨Z614,Z1433,Z2655,Z3954⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1811 34),Z3001,Z4043⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1121 82),Z2106,Z3614⟩,⟨Z486,(R u18 Z1297 18),(R u61 (R u45 Z2296 45) 61),Z3866⟩,⟨Z658,(R (R Z1499 u95 95) u125 125),Z2697,Z3974⟩,⟨Z924,(R u45 Z1854 45),(R (R Z3120 u123 123) u128 128),Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4107,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z972 18),(R u98 Z1950 98),Z3359⟩,⟨Z330,Z1192,Z2170,Z3688⟩,⟨Z541,Z1381,Z2488,(R Z3915 u57 57)⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u34 (R Z1729 u2 2) 34),Z2795,Z4004⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4138 u57 57) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1012 82),Z2014,Z3489⟩,⟨Z372,Z1224,Z2226,Z3765⟩,⟨Z574,Z1413,(R (R Z2619 u55 55) u59 59),Z3936⟩,⟨Z815,Z1781,Z2958,Z4027⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1081 18),Z2053,Z3560⟩,⟨(R u65 Z434 65),Z1271,Z2259,Z3830⟩,⟨Z618,Z1439,Z2678,Z3959⟩,⟨(R u82 Z901 82),(R u98 Z1826 98),(R u126 Z3010 126),Z4048⟩⟩,⟨⟨Z287,(R (R Z1151 u31 31) u55 55),(R u34 Z2126 34),Z3619⟩,⟨(R Z509 u66 66),(R u18 Z1308 18),(R u45 Z2331 45),Z3896⟩,⟨Z671,Z1606,(R u117 Z2736 117),Z3979⟩,⟨Z948,(R u117 Z1894 117),(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4112,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 Z984 18),(R (R Z1979 u47 47) u55 55),Z3399⟩,⟨Z334,Z1202,(R (R Z2196 u47 47) u59 59),Z3722⟩,⟨Z545,(R (R Z1393 u95 95) u123 123),(R u34 (R u18 Z2551 18) 34),Z3921⟩,⟨(R u111 Z759 111),(R u98 Z1739 98),(R (R Z2881 u55 55) u64 64),(R Z4011 u57 57)⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z4147 u57 57),(R Z165 u2 2),(R Z165 u2 2)⟩,Z1051,Z2020,Z3496⟩,⟨Z399,Z1228,Z2231,Z3787⟩,⟨Z594,Z1424,Z2636,Z3942⟩,⟨(R Z827 u112 112),(R Z1794 u97 97),(R (R Z2964 u123 123) u125 125),Z4032⟩⟩,⟨⟨(R u65 Z225 65),(R u18 Z1093 18),(R Z2061 u112 112),Z3577⟩,⟨(R u65 Z443 65),Z1280,(R Z2271 u112 112),Z3849⟩,⟨(R u45 Z631 45),Z1443,Z2682,Z3964⟩,⟨(R u82 Z907 82),(R u98 Z1836 98),Z3091,(R Z4054 u29 29)⟩⟩,⟨⟨Z300,Z1156,(R u34 Z2137 34),Z3635⟩,⟨Z517,(R u82 Z1329 82),(R u126 Z2374 126),Z3900⟩,⟨Z704,(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R (R u117 Z2750 117) u119 119) u125 125),Z3984⟩,⟨Z952,(R u34 Z1912 34),Z3318,(R Z4076 u57 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4118,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z998 82),(R u111 Z1986 111),Z3437⟩,⟨Z343,Z1213,(R u111 Z2201 111),Z3733⟩,⟨Z550,Z1399,(R u98 (R u82 Z2577 82) 98),Z3925⟩,⟨(R Z771 u95 95),Z1746,Z2898,Z4017⟩⟩,⟨⟨⟨Z177,Z4154,Z177,Z177⟩,(R u117 Z1058 117),Z2028,Z3517⟩,⟨Z403,Z1232,Z2240,Z3800⟩,⟨Z608,Z1428,(R (R Z2645 u119 119) u123 123),Z3946⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1800 34),Z2994,Z4038⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1108 82),(R u45 Z2065 45),Z3586⟩,⟨(R u65 Z450 65),Z1288,(R u61 (R u45 Z2284 45) 61),Z3861⟩,⟨Z647,Z1490,Z2692,Z3969⟩,⟨(R u82 Z914 82),(R u98 Z1840 98),(R (R Z3096 u59 59) u64 64),(R Z4059 u29 29)⟩⟩,⟨⟨Z310,(R (R Z1180 u95 95) u119 119),(R u98 Z2152 98),Z3642⟩,⟨Z524,Z1343,(R u127 (R u111 Z2427 111) 127),Z3904⟩,⟨(R Z720 u94 94),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R Z2778 u53 53) u62 62),Z3988⟩,⟨Z962,(R u98 Z1936 98),Z3327,(R Z4085 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4103,(R u65 Z26 65),(R u65 Z26 65)⟩,Z969,(R u98 Z1944 98),Z3339⟩,⟨Z318,Z1187,(R u98 Z2161 98),Z3683⟩,⟨Z532,(R (R Z1367 u31 31) u59 59),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3911⟩,⟨Z735,(R u34 (R u1 Z1669 1) 34),(R u126 (R u117 Z2788 117) 126),Z3996⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4134 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1009 82),(R Z2007 u119 119),Z3465⟩,⟨Z351,Z1218,(R Z2220 u123 123),Z3762⟩,⟨Z559,Z1407,Z2604,Z3932⟩,⟨Z809,Z1778,Z2946,Z4023⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4165 u57 57),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u117 Z1069 117),Z2043,Z3540⟩,⟨(R u1 Z417 1),Z1264,Z2253,Z3826⟩,⟨Z615,Z1436,Z2664,Z3955⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1812 34),(R u126 Z3003 126),Z4044⟩⟩,⟨⟨(R Z272 u2 2),Z1129,(R (R Z2112 u97 97) u109 109),Z3616⟩,⟨Z497,(R u18 Z1299 18),(R (R u45 Z2298 45) u47 47),Z3868⟩,⟨(R Z666 u109 109),Z1512,Z2699,Z3975⟩,⟨Z934,(R u45 Z1867 45),(R (R Z3122 u123 123) u128 128),Z4067⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4108,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z973 18),Z1955,Z3378⟩,⟨Z331,Z1197,(R (R Z2191 u47 47) u59 59),Z3716⟩,⟨Z542,(R (R Z1389 u95 95) u123 123),(R (R Z2513 u53 53) u57 57),Z3916⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1735 98),(R u126 Z2799 126),Z4006⟩⟩,⟨⟨⟨Z139,(R Z4139 u112 112),Z139,Z139⟩,Z1021,Z2016,Z3491⟩,⟨(R Z377 u16 16),Z1225,Z2228,Z3773⟩,⟨(R Z588 u16 16),Z1418,(R (R Z2620 u55 55) u59 59),(R Z3937 u57 57)⟩,⟨Z817,Z1782,(R (R Z2959 u123 123) u125 125),Z4028⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1082 18),Z2056,Z3561⟩,⟨(R u65 Z437 65),Z1273,Z2265,Z3831⟩,⟨Z619,Z1440,Z2679,Z3961⟩,⟨(R u82 Z902 82),(R u98 Z1827 98),Z3015,(R Z4050 u29 29)⟩⟩,⟨⟨Z288,(R (R Z1153 u31 31) u55 55),(R u34 Z2128 34),Z3620⟩,⟨(R Z510 u66 66),(R u82 Z1316 82),(R u45 Z2333 45),Z3897⟩,⟨Z681,Z1617,(R u117 Z2745 117),Z3981⟩,⟨Z949,(R (R Z1900 u97 97) u109 109),(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4115 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z985 18),(R (R Z1982 u47 47) u55 55),Z3412⟩,⟨Z336,Z1210,(R u111 Z2197 111),Z3724⟩,⟨Z546,Z1394,(R u34 (R u18 Z2557 18) 34),Z3922⟩,⟨(R u111 Z763 111),(R u98 Z1740 98),(R (R Z2883 u55 55) u64 64),(R Z4012 u57 57)⟩⟩,⟨⟨⟨Z172,(R Z4148 u57 57),Z172,Z172⟩,Z1052,Z2021,Z3498⟩,⟨Z400,Z1229,Z2233,Z3789⟩,⟨Z595,Z1425,(R (R Z2641 u119 119) u123 123),Z3943⟩,⟨(R Z828 u112 112),(R Z1795 u97 97),Z2965,(R Z4034 u29 29)⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1094 18),(R Z2062 u112 112),Z3578⟩,⟨(R u65 Z446 65),Z1282,(R Z2275 u112 112),Z3854⟩,⟨(R u45 Z633 45),Z1444,Z2683,(R Z3965 u29 29)⟩,⟨(R u82 Z909 82),(R u98 Z1837 98),(R (R Z3092 u59 59) u64 64),(R (R Z4056 u29 29) u112 112)⟩⟩,⟨⟨Z302,Z1161,(R u98 Z2145 98),Z3637⟩,⟨Z518,(R u82 Z1334 82),(R u126 Z2375 126),Z3901⟩,⟨Z710,Z1649,(R (R u117 Z2751 117) u125 125),(R Z3985 u29 29)⟩,⟨Z953,(R u34 Z1922 34),Z3319,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4120,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z999 82),(R u111 Z1989 111),Z3439⟩,⟨Z345,Z1214,(R u111 Z2203 111),Z3756⟩,⟨Z554,Z1400,(R u98 (R u82 Z2583 82) 98),Z3926⟩,⟨Z804,Z1751,(R (R Z2906 u119 119) u128 128),(R Z4018 u29 29)⟩⟩,⟨⟨⟨Z184,(R Z4155 u57 57),Z184,Z184⟩,(R u117 Z1059 117),Z2029,Z3521⟩,⟨Z404,Z1233,Z2241,Z3813⟩,⟨Z610,Z1429,(R (R Z2646 u119 119) u123 123),Z3949⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1801 34),Z2995,Z4039⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1109 82),(R u45 Z2077 45),Z3602⟩,⟨(R u65 Z452 65),(R u18 Z1290 18),(R u61 (R u45 Z2286 45) 61),Z3862⟩,⟨Z650,(R (R (R Z1495 u94 94) u95 95) u125 125),Z2693,Z3970⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1841 98),Z3112,(R Z4061 u29 29)⟩⟩,⟨⟨Z314,(R (R Z1181 u95 95) u119 119),(R u98 Z2154 98),Z3644⟩,⟨Z525,Z1349,(R u127 (R u111 Z2428 111) 127),Z3906⟩,⟨(R Z721 u94 94),(R (R Z1657 u95 95) u128 128),(R u126 (R u117 Z2781 117) 126),Z3991⟩,⟨Z963,(R u98 Z1937 98),Z3328,Z4091⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
