import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2572115 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 133051108442136) (lf 90119) (lf 90119)) (lf 100067236446375) (lf 15638012103) (lf 134156727894194)) (node (node (lf 113261375897743) (lf 12214796342) (lf 113261375897743) (lf 113261375897743)) (lf 1433647) (lf 5436465169) (lf 3178773)) (node (lf 84122774184073) (lf 12685090997) (lf 51133398212635) (lf 3277117)) (node (lf 86441664234464075638292494) (lf 11658617006051033448476) (lf 1876195) (lf 3408241))) (node (node (node (lf 40133315338247) (lf 10469965852) (lf 40133315338247) (lf 40133315338247)) (lf 15637749927) (lf 120410416455883) (lf 134706483601589)) (node (node (lf 7674638256168252833928) (lf 15704342595) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 96218677297294) (lf 133605361361107) (lf 3473695)) (node (lf 32437673631771) (lf 11437260579666835849238) (lf 6241869901) (lf 3342667)) (node (lf 2214846493) (lf 12685090977) (lf 8121032807) (lf 3506553))) (node (node (node (lf 5033517067) (lf 11677319203) (lf 5033517067) (lf 5033517067)) (lf 90067113590792198824411146) (lf 7315496973) (lf 1711436585663037532)) (node (node (lf 1243039678521868309) (lf 133055537627226) (lf 1243039678521868309) (lf 1243039678521868309)) (lf 1466419) (lf 7852433429) (lf 3309867)) (node (lf 120409073885339) (lf 66524279021593) (lf 121510263619740) (lf 3490139)) (node (lf 10805813393) (lf 827469) (lf 1630361895557480490) (lf 3506559))) (node (node (node (lf 25840603766799) (lf 11677769774) (lf 25840603766799) (lf 25840603766799)) (lf 7315267629) (lf 100948774286038799349235726) (lf 3350935)) (node (node (lf 10671562903) (lf 15436054630) (lf 10671562903) (lf 10671562903)) (lf 16308953267) (lf 14497136790) (lf 3424567)) (node (lf 103914386186389) (lf 11584834534455803985946) (lf 1585318751787155488) (lf 3408231)) (node (lf 1876149) (lf 15503794375) (lf 130307430383788) (lf 133050571571216)))) (node (node (node (node (lf 1006706695) (lf 10469269532) (lf 1006706695) (lf 1006706695)) (lf 1384489) (lf 15638143177) (lf 2007157)) (node (node (lf 44531361882121) (lf 119859250413626) (lf 44531361882121) (lf 44531361882121)) (lf 11142112670088899674150) (lf 5436416017) (lf 3211543)) (node (lf 119307817394325) (lf 16443220149) (lf 12765570287955624935450) (lf 3178821)) (node (lf 86441664369572064459407374) (lf 12685107357) (lf 1892455) (lf 3506545))) (node (node (node (lf 9740205152083657170950) (lf 100066161770526) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 12416524425) (lf 119860593524939) (lf 66528306077785)) (node (node (lf 1728661) (lf 119860592590926) (lf 1728661) (lf 1728661)) (lf 3288719377) (lf 1990867) (lf 3195173)) (node (lf 32437673615371) (lf 100617327796375) (lf 68725718605853) (lf 3457359)) (node (lf 18143888220177) (lf 1548449) (lf 66527500754985) (lf 3375485))) (node (node (node (lf 9887797112474236461066) (lf 14630469667) (lf 9887797112474236461066) (lf 9887797112474236461066)) (lf 129204361732267) (lf 15906480331) (lf 778303)) (node (node (lf 14295441557) (lf 15436914790) (lf 14295441557) (lf 14295441557)) (lf 63225878470707) (lf 16443416787) (lf 3440943)) (node (lf 14698373275) (lf 12416639145) (lf 6376087631) (lf 3318163)) (node (lf 417827) (lf 1745097) (lf 129758144512202) (lf 86871082516496))) (node (node (node (lf 43432789794827) (lf 133052584837166) (lf 43432789794827) (lf 43432789794827)) (lf 90673421238059478307651596) (lf 114912858300615) (lf 3514795)) (node (node (lf 10671562903) (lf 16241328242) (lf 10671562903) (lf 10671562903)) (lf 4094074931) (lf 5973385241) (lf 3211577)) (node (lf 6936696433977169445004) (lf 103916399583387) (lf 106993846205060452603936802) (lf 3539303)) (node (lf 56628003282983) (lf 5436416071) (lf 202317388120144) (lf 86871619387416)))) (node (node (node (node (lf 2617368583) (lf 10469531676) (lf 2617368583) (lf 2617368583)) (lf 7046766631) (lf 58829979623499) (lf 68727329415253)) (node (node (lf 79724190736521) (lf 128655343566906) (lf 79724190736521) (lf 79724190736521)) (lf 97318524510375) (lf 114912656949392) (lf 3522841)) (node (lf 6789122479188201341064) (lf 34638441930803) (lf 120960977617098) (lf 3293509)) (node (lf 720663361889681550) (lf 12684992669) (lf 1612345298024710182) (lf 3424627))) (node (node (node (lf 109962438246537) (lf 119857371365406) (lf 109962438246537) (lf 109962438246537)) (lf 1400875) (lf 5436448843) (lf 1693419988130267224)) (node (node (lf 1466523) (lf 128656685744206) (lf 1466523) (lf 1466523)) (lf 11879702701) (lf 6241820755) (lf 3326245)) (node (lf 10404224882845128286218) (lf 100617260679318) (lf 6241755165) (lf 3277139)) (node (lf 88521357631641) (lf 103366442483872) (lf 108807751456828358694338600) (lf 3473789))) (node (node (node (lf 112711552868493) (lf 16241279011) (lf 112711552868493) (lf 112711552868493)) (lf 128654538801323) (lf 14027432077) (lf 3195139)) (node (node (lf 117110136316053) (lf 16242221170) (lf 117110136316053) (lf 117110136316053)) (lf 102816619602099) (lf 16443482325) (lf 3178801)) (node (lf 51129237069837) (lf 833265998702641304) (lf 6241853521) (lf 3473761)) (node (lf 827437) (lf 1630279) (lf 1941613) (lf 102264245534736))) (node (node (node (lf 81605370723237347941498886) (lf 12214362166) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 15906218155) (lf 114363102478478) (lf 3211529)) (node (lf 1499287) (lf 3825639445) (lf 8120901657) (lf 3359035)) (node (lf 8117414155484147122316) (lf 103366643761306) (lf 128658297356515) (lf 3391851)) (node (lf 56628540137479) (lf 7047094345) (lf 1990771) (lf 102264782405656)))) (node (node (node (node (lf 4765048839) (lf 15369207836) (lf 4765048839) (lf 4765048839)) (lf 89464347826477860678582280) (lf 58829979607051) (lf 68727329169461)) (node (node (lf 6493974569610265067656) (lf 13825065027) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 792729753094504590) (lf 1522279351851835458) (lf 3522845)) (node (lf 7969822190145161576584) (lf 30239992635415) (lf 990912328639266970) (lf 3342663)) (node (lf 87421510402190) (lf 4228341791) (lf 127558852821158) (lf 3408249))) (node (node (node (lf 2885804043) (lf 128653464518686) (lf 2885804043) (lf 2885804043)) (lf 32438747488267) (lf 7315529805) (lf 68727329366109)) (node (node (lf 1220629) (lf 14630559834) (lf 1220629) (lf 1220629)) (lf 11879702673) (lf 7852466261) (lf 3326247)) (node (lf 102815008792731) (lf 31339772715033) (lf 121510733389981) (lf 3211609)) (node (lf 10805829785) (lf 811075) (lf 59930564976683) (lf 3383707))) (node (node (node (lf 1171471) (lf 102266258800686) (lf 1171471) (lf 1171471)) (lf 4094009387) (lf 1695823) (lf 3260675)) (node (node (lf 30238650343447) (lf 1876092) (lf 30238650343447) (lf 30238650343447)) (lf 133603213615283) (lf 14497235142) (lf 3162419)) (node (lf 85837127663781805736280084) (lf 33539064422427) (lf 1585318752055656528) (lf 3162467)) (node (lf 1482921) (lf 56630151012359) (lf 8389501005) (lf 9664503824))) (node (node (node (lf 113811198828687) (lf 15369420854) (lf 113811198828687) (lf 113811198828687)) (lf 12684992653) (lf 5436465229) (lf 3244303)) (node (lf 84628054144109948558278664) (lf 7852171285) (lf 14564270233) (lf 3506491)) (node (lf 18144022454287) (lf 68723570860077) (lf 827491) (lf 3539307)) (node (lf 100617059377319) (lf 7047028745) (lf 1666395641519685682) (lf 10201374744))))) (node (node (node (node (node (lf 286727) (lf 10201530392) (lf 286727) (lf 286727)) (lf 126455515512999) (lf 13490512009) (lf 134156727763122)) (node (node (lf 1187857) (lf 12214829110) (lf 1187857) (lf 1187857)) (lf 26941189349391) (lf 5436465169) (lf 3195157)) (node (lf 101715094462613) (lf 12416622741) (lf 50033349713947) (lf 3309885)) (node (lf 86441664369572614550798358) (lf 11658900734476825231388) (lf 1908965) (lf 3441009))) (node (node (node (lf 22541666230281) (lf 10469998620) (lf 22541666230281) (lf 22541666230281)) (lf 12416589993) (lf 129206509478091) (lf 134706416615636)) (node (node (lf 1237141) (lf 16241279043) (lf 1237141) (lf 1237141)) (lf 1450033) (lf 14698586323) (lf 3490079)) (node (lf 50029859676187) (lf 11437260579116744491030) (lf 8389369947) (lf 3457357)) (node (lf 18144022437905) (lf 1548473) (lf 7047274569) (lf 3539321))) (node (node (node (lf 1155085) (lf 12214255651) (lf 1155085) (lf 1155085)) (lf 90068884478223274941366282) (lf 100344827939109294114947084) (lf 1711436585663037500)) (node (node (lf 1243039680132481045) (lf 14630715482) (lf 1243039680132481045) (lf 1243039680132481045)) (lf 32439284441139) (lf 102762974726248130400632852) (lf 3457325)) (node (lf 12550660251) (lf 11511025036863824265240) (lf 778331) (lf 3539291)) (node (lf 10805780625) (lf 827477) (lf 130307900334283) (lf 3539327))) (node (node (node (lf 43432789811215) (lf 15369355310) (lf 43432789811215) (lf 43432789811215)) (lf 4094009357) (lf 12322848423588720623630) (lf 3416479)) (node (node (lf 12282175639) (lf 133056611369066) (lf 12282175639) (lf 12282175639)) (lf 16308986035) (lf 14094483606) (lf 3473719)) (node (lf 103914386186381) (lf 11584825526706189451290) (lf 1585317652275527712) (lf 3424615)) (node (lf 125356406571176) (lf 15503843527) (lf 7315726417) (lf 9664659472)))) (node (node (node (node (lf 1543577607) (lf 95667980976156) (lf 1543577607) (lf 1543577607)) (lf 3288670247) (lf 14564270217) (lf 68727597867123)) (node (node (lf 82209907429028706310520840) (lf 12483076154) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 11142112670088899674126) (lf 663569) (lf 3375385)) (node (lf 101715094446217) (lf 16443154581) (lf 12765570287405265141786) (lf 3195205)) (node (lf 88521357615255) (lf 103916399665309) (lf 1612345848116297798) (lf 3539313))) (node (node (node (lf 92919001391241) (lf 102265185058846) (lf 92919001391241) (lf 92919001391241)) (lf 15637881001) (lf 128656686547147) (lf 66528306077753)) (node (node (lf 1269911) (lf 13825253454) (lf 1269911) (lf 1269911)) (lf 3288702993) (lf 16309248211) (lf 3227941)) (node (lf 50029859659787) (lf 101167352135846) (lf 8389369941) (lf 3490127)) (node (lf 2214830105) (lf 1515697) (lf 8121032777) (lf 3391869))) (node (node (node (lf 9887797121271134789642) (lf 1876003) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 129205167038635) (lf 13758980237) (lf 25636356158)) (node (node (lf 12147990677) (lf 15704342629) (lf 12147990677) (lf 12147990677)) (lf 11289668611578937106466) (lf 14832836821) (lf 3457327)) (node (lf 1286173) (lf 12416639129) (lf 6376087583) (lf 3375457)) (node (lf 811043) (lf 1745101) (lf 129758144512170) (lf 9663963152))) (node (node (node (lf 25840603750407) (lf 11677925422) (lf 25840603750407) (lf 25840603750407)) (lf 11879686315) (lf 113813078204559) (lf 3547567)) (node (node (lf 12282175639) (lf 16241361010) (lf 12282175639) (lf 12282175639)) (lf 3557187605) (lf 66526426865689) (lf 3277113)) (node (lf 8117288054694580748428) (lf 102816351084699) (lf 106994141352965631956762658) (lf 3211625)) (node (lf 56628540153895) (lf 5973286983) (lf 202317388120112) (lf 10200834072)))) (node (node (node (node (lf 4764852231) (lf 113260167282716) (lf 4764852231) (lf 4764852231)) (lf 3825606697) (lf 58829040082955) (lf 68727329415221)) (node (node (lf 97316511015049) (lf 133053390143546) (lf 97316511015049) (lf 97316511015049)) (lf 97318524510351) (lf 1728595) (lf 3162395)) (node (lf 7969714099905612644488) (lf 31339772796967) (lf 990912328639266970) (lf 3342661)) (node (lf 87971601793174) (lf 851282596235411612) (lf 128108608643271) (lf 3309941))) (node (node (node (lf 109962438312073) (lf 10604027934) (lf 109962438312073) (lf 109962438312073)) (lf 32438747504683) (lf 6241755211) (lf 1693419988130267192)) (node (node (lf 1728667) (lf 133054732320846) (lf 1728667) (lf 1728667)) (lf 97318524526737) (lf 7852433491) (lf 3162407)) (node (lf 10404368998033204142090) (lf 1515577) (lf 8389369885) (lf 3342675)) (node (lf 88521357631633) (lf 581699) (lf 128108541542600) (lf 3506557))) (node (node (node (lf 112711552966797) (lf 983075) (lf 112711552966797) (lf 112711552966797)) (lf 128655344107691) (lf 15906611405) (lf 3219847)) (node (node (lf 954862087519273109) (lf 983141) (lf 954862087519273109) (lf 954862087519273109)) (lf 12282405043) (lf 14832803989) (lf 3211569)) (node (lf 51131384569883) (lf 1531963) (lf 6241853473) (lf 3490145)) (node (lf 827445) (lf 56630151028807) (lf 8389501035) (lf 9664225296))) (node (node (node (lf 96217938927759) (lf 113261912113206) (lf 96217938927759) (lf 96217938927759)) (lf 12685025453) (lf 114363102445710) (lf 3178765)) (node (lf 12282224791) (lf 7852204085) (lf 66526426767385) (lf 3391803)) (node (lf 8117414157133615890572) (lf 102816283967642) (lf 133056343867619) (lf 3441003)) (node (lf 88858040197222780681601030) (lf 5436416009) (lf 64329148424243) (lf 10201096216)))) (node (node (node (node (lf 1122313) (lf 126454307012636) (lf 1122313) (lf 1122313)) (lf 11879653543) (lf 99739700883462732043010058) (lf 112434528969722038816768052)) (node (node (lf 7674566190327676371080) (lf 14630469699) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 96768768688294) (lf 14698586323) (lf 3359007)) (node (lf 7969822190145161560200) (lf 11437260579666835947558) (lf 120410617757850) (lf 3424585)) (node (lf 1318945) (lf 4228309039) (lf 127558852591782) (lf 3424633))) (node (node (node (lf 5033287691) (lf 133051511095326) (lf 5033287691) (lf 5033287691)) (lf 58827831894059) (lf 5436448781) (lf 68727329366077)) (node (node (lf 29139004497941) (lf 15369715802) (lf 29139004497941) (lf 29139004497941)) (lf 11879686289) (lf 5973385237) (lf 3424553)) (node (lf 120407194837147) (lf 66524279136297) (lf 121510666338508) (lf 3359067)) (node (lf 10805829777) (lf 630857) (lf 1630362445917470794) (lf 3408255))) (node (node (node (lf 17043571204107) (lf 11677491246) (lf 17043571204107) (lf 17043571204107)) (lf 3020251149) (lf 44535523139599) (lf 3285391)) (node (node (lf 30238247673863) (lf 128658296356966) (lf 30238247673863) (lf 30238247673863)) (lf 16308936883) (lf 118761350283414) (lf 3277107)) (node (lf 85837127663781805736280076) (lf 32439015923739) (lf 12986931216839938277408) (lf 3309923)) (node (lf 1876137) (lf 12027628456416746422278) (lf 8389500973) (lf 15369109520))) (node (node (node (lf 95668115996815) (lf 126456051843126) (lf 95668115996815) (lf 95668115996815)) (lf 15906349229) (lf 5436465229) (lf 3375377)) (node (lf 84628054252200188107210772) (lf 12416622771) (lf 119311240331416) (lf 3522875)) (node (lf 18144022421519) (lf 68723570860061) (lf 860261) (lf 3244397)) (node (lf 127005338443943) (lf 99135754527527676485877768) (lf 1666395090623021106) (lf 15369175064))))) (node (node (node (node (node (lf 548871) (lf 10201563160) (lf 548871) (lf 548871)) (lf 126456052383911) (lf 14564335817) (lf 1099011914909499570)) (node (node (lf 18143082815497) (lf 12482797626) (lf 18143082815497) (lf 18143082815497)) (lf 26941189316623) (lf 663629) (lf 3227925)) (node (lf 101715094462601) (lf 16443187381) (lf 12765570287955625001034) (lf 3350935)) (node (lf 86441664369572614550798350) (lf 12685107381) (lf 1941733) (lf 3457393))) (node (node (node (lf 40133852274697) (lf 10603487262) (lf 40133852274697) (lf 40133852274697)) (lf 11879653513) (lf 129207314784459) (lf 134706416615604)) (node (node (lf 1269909) (lf 983107) (lf 1269909) (lf 1269909)) (lf 3288719405) (lf 16309248211) (lf 3522847)) (node (lf 50029725442059) (lf 101717107957927) (lf 6241869853) (lf 3359055)) (node (lf 2214846489) (lf 12685025441) (lf 7047274537) (lf 3187075))) (node (node (node (lf 24740957921293) (lf 12482723875) (lf 24740957921293) (lf 24740957921293)) (lf 90068884532266470469812234) (lf 14027432139) (lf 1711436585662906428)) (node (node (lf 1243039680132513813) (lf 14630748250) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 63225610018867) (lf 14564368595) (lf 3359023)) (node (lf 14698143899) (lf 12416639157) (lf 778319) (lf 3244381)) (node (lf 319523) (lf 11953940565911115726914) (lf 130307900334251) (lf 83572547584016))) (node (node (node (lf 43433863553039) (lf 126455514972206) (lf 43433863553039) (lf 43433863553039)) (lf 7315365933) (lf 12322848423588720590862) (lf 3449251)) (node (node (lf 1253527) (lf 15704457322) (lf 1253527) (lf 1253527)) (lf 1482805) (lf 1777753) (lf 3506487)) (node (lf 103914654638229) (lf 11584834533905444192282) (lf 1859683) (lf 3457383)) (node (lf 1368103) (lf 126457663258823) (lf 7315726385) (lf 9664692240)))) (node (node (node (node (lf 2617319431) (lf 100066027552796) (lf 2617319431) (lf 2617319431)) (lf 3825541159) (lf 1663051) (lf 66528306159701)) (node (node (lf 82209907429036952849072140) (lf 15369453626) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 11142112670088899641358) (lf 114912858316945) (lf 3424537)) (node (lf 119309428007061) (lf 9002857885867424759956) (lf 121510733439179) (lf 3227973)) (node (lf 88521357615247) (lf 103916399599773) (lf 1612345848116297766) (lf 3359091))) (node (node (node (lf 110511187435657) (lf 10603749406) (lf 110511187435657) (lf 110511187435657)) (lf 15637749897) (lf 128657491853515) (lf 66528305946681)) (node (node (lf 1466519) (lf 15369617486) (lf 1466519) (lf 1466519)) (lf 3288670225) (lf 1744981) (lf 3260709)) (node (lf 50031738740763) (lf 101167352135830) (lf 6241820701) (lf 3539279)) (node (lf 2214830097) (lf 1515681) (lf 8121032745) (lf 3416479))) (node (node (node (lf 95118293082253) (lf 15435874339) (lf 95118293082253) (lf 95118293082253)) (lf 129205167055019) (lf 14832771277) (lf 3162371)) (node (node (lf 99516339658901) (lf 15705350250) (lf 99516339658901) (lf 99516339658901)) (lf 11289920813158069854242) (lf 16443449557) (lf 3506479)) (node (lf 15944730714125) (lf 12416622745) (lf 6375989279) (lf 3408225)) (node (lf 434217) (lf 1876173) (lf 129758144315562) (lf 95667175669776))) (node (node (node (lf 43432789794823) (lf 11677958190) (lf 43432789794823) (lf 43432789794823)) (lf 12684992683) (lf 114363102478534) (lf 3383707)) (node (node (lf 12282224791) (lf 1015928) (lf 12282224791) (lf 12282224791)) (lf 7852171315) (lf 8120901705) (lf 3309881)) (node (lf 8117414157133615939732) (lf 103366643826858) (lf 106994141370980030466244642) (lf 3342697)) (node (lf 30239724199943) (lf 7047028807) (lf 202317387923504) (lf 95667712540696)))) (node (node (node (node (lf 2617434119) (lf 119857237147676) (lf 2617434119) (lf 2617434119)) (lf 7046832169) (lf 58829979639883) (lf 68727597867093)) (node (node (lf 97316510998665) (lf 12483231802) (lf 97316510998665) (lf 97316510998665)) (lf 97318524477583) (lf 63228026200147) (lf 3244315)) (node (lf 7969822190145161576596) (lf 31339772796951) (lf 120960977617050) (lf 3162439)) (node (lf 87971601793166) (lf 4228341815) (lf 127008828350631) (lf 3252619))) (node (node (node (lf 1006739467) (lf 15369224222) (lf 1006739467) (lf 1006739467)) (lf 58827026571307) (lf 5167996941) (lf 1693419988130136120)) (node (node (lf 1728691) (lf 13825409102) (lf 1728691) (lf 1728691)) (lf 11879702697) (lf 5704933397) (lf 3211559)) (node (lf 10404369013426366930954) (lf 31339772813337) (lf 105181121517887267174711324) (lf 3391829)) (node (lf 10805829789) (lf 614467) (lf 128108407095464) (lf 3539325))) (node (node (node (lf 112161729937549) (lf 1015843) (lf 112161729937549) (lf 112161729937549)) (lf 1417261) (lf 14832738445) (lf 3227907)) (node (node (lf 1237015) (lf 1876088) (lf 1237015) (lf 1237015)) (lf 133602945179827) (lf 14564352199) (lf 3244337)) (node (lf 33537050976269) (lf 34638710399019) (lf 6241787937) (lf 3514795)) (node (lf 10773348927599370633250) (lf 43435608825863) (lf 7315742765) (lf 113259361976336))) (node (node (node (lf 113810124972175) (lf 119858981978166) (lf 113810124972175) (lf 113810124972175)) (lf 11879686285) (lf 113813011087502) (lf 3244301)) (node (lf 1253401) (lf 4094074901) (lf 12691900403601361141784) (lf 3440955)) (node (lf 1302559) (lf 1548349) (lf 133056612303075) (lf 3457387)) (node (lf 88859811084653856798556166) (lf 7047159881) (lf 1666395641519816786) (lf 113259898847256)))) (node (node (node (node (lf 13745036271623) (lf 128653330300956) (lf 13745036271623) (lf 13745036271623)) (lf 12416524455) (lf 99740291179273090748661770) (lf 112434676543674628493180980)) (node (node (lf 7674638256168252850316) (lf 1876035) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 96768768688270) (lf 16309199059) (lf 3408159)) (node (lf 1269787) (lf 11437260579666835947542) (lf 1810525) (lf 3162443)) (node (lf 18144022470681) (lf 4228309023) (lf 127008761233574) (lf 3449251))) (node (node (node (lf 2885902347) (lf 10604183582) (lf 2885902347) (lf 2885902347)) (lf 58827026554891) (lf 7315628109) (lf 68727329235005)) (node (node (lf 46731190542357) (lf 126458467762266) (lf 46731190542357) (lf 46731190542357)) (lf 11879653521) (lf 7852499029) (lf 3162411)) (node (lf 12550643867) (lf 66524279136281) (lf 121510666338460) (lf 3391835)) (node (lf 88521223381137) (lf 696393) (lf 1630362445917470762) (lf 3441023))) (node (node (node (lf 43431850270731) (lf 113261375242286) (lf 43431850270731) (lf 43431850270731)) (lf 7315234859) (lf 43435743043599) (lf 3293443)) (node (node (lf 30238650327047) (lf 133056342933606) (lf 30238650327047) (lf 30238650327047)) (lf 12550856883) (lf 14497235094) (lf 3309875)) (node (lf 85837127663781805736230924) (lf 11584834534455804051498) (lf 1585318752055656480) (lf 3342691)) (node (lf 1482925) (lf 12027736542807803314182) (lf 110016824868412175078228012) (lf 126453501706256))) (node (node (node (lf 113260302041231) (lf 128655075131446) (lf 113260302041231) (lf 113260302041231)) (lf 15906218125) (lf 5436465225) (lf 3490065)) (node (lf 84628054252200188107210760) (lf 12685058227) (lf 1794139) (lf 3178813)) (node (lf 17044242358287) (lf 68723570810909) (lf 893029) (lf 3285391)) (node (lf 127005875314855) (lf 14027399367) (lf 133605898215603) (lf 126454038577176))))) (node (node (node (node (node (lf 1161964990027087878) (lf 86871887822876) (lf 1161964990027087878) (lf 1161964990027087878)) (lf 126456052433063) (lf 14027399305) (lf 133605831098546)) (node (node (lf 26939175837705) (lf 113262180548666) (lf 26939175837705) (lf 26939175837705)) (lf 25841409253391) (lf 663625) (lf 3277077)) (node (lf 119309428007063) (lf 12685058197) (lf 12765570287955625000986) (lf 3547567)) (node (lf 86441664369572614550765582) (lf 12685107373) (lf 2007269) (lf 3482023))) (node (node (node (lf 9740205143287027277830) (lf 95668115193886) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 15637815465) (lf 129207314800843) (lf 134705476960436)) (node (node (lf 1466517) (lf 1015875) (lf 1466517) (lf 1466517)) (lf 3288719401) (lf 1794259) (lf 3178789)) (node (lf 50031738724379) (lf 101717107957911) (lf 68725718605901) (lf 3408207)) (node (lf 2214846481) (lf 1548465) (lf 66527500755017) (lf 3219847))) (node (node (node (lf 42333143965709) (lf 13825064995) (lf 42333143965709) (lf 42333143965709)) (lf 102816082665643) (lf 14832738507) (lf 1711436585126035516)) (node (node (lf 10537345173) (lf 15435874405) (lf 10537345173) (lf 10537345173)) (lf 63225878454323) (lf 14832804051) (lf 3408175)) (node (lf 120409073901723) (lf 101717107974297) (lf 778271) (lf 3342685)) (node (lf 352291) (lf 1679561) (lf 129207851638955) (lf 85771570872336))) (node (node (node (lf 25840603750411) (lf 128654538260526) (lf 25840603750411) (lf 25840603750411)) (lf 7315234829) (lf 12322848423038629232654) (lf 3482023)) (node (node (lf 100615985504407) (lf 15704490090) (lf 100615985504407) (lf 100615985504407)) (lf 3825639475) (lf 8120901717) (lf 3522871)) (node (lf 103914386137229) (lf 103916399648939) (lf 63229100089443) (lf 3506535)) (node (lf 30239724216359) (lf 1646665) (lf 7047094321) (lf 85772107743256)))) (node (node (node (node (lf 1543626759) (lf 102265050841116) (lf 1543626759) (lf 1543626759)) (lf 2751782921) (lf 50033081294923) (lf 66528306159669)) (node (node (lf 82209907429036952849072136) (lf 126456320278586) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11142112669538808283150) (lf 114912858284177) (lf 3490073)) (node (lf 119309428007049) (lf 1499191) (lf 121510733373595) (lf 3260741)) (node (lf 88521357582479) (lf 12685058205) (lf 1612345848116068390) (lf 3391859))) (node (node (node (lf 110512261243017) (lf 113260301500446) (lf 110512261243017) (lf 110512261243017)) (lf 8560118009301034123400) (lf 1679437) (lf 66527500640313)) (node (node (lf 1728663) (lf 126457662455886) (lf 1728663) (lf 1728663)) (lf 11215841098488869093392) (lf 5973385299) (lf 3309861)) (node (lf 50031738707979) (lf 101167352037526) (lf 8389369933) (lf 3162451)) (node (lf 2214797329) (lf 1450145) (lf 7047028777) (lf 3441021))) (node (node (node (lf 112710479126669) (lf 15704342563) (lf 112710479126669) (lf 112710479126669)) (lf 102266259734699) (lf 15906513101) (lf 3187075)) (node (node (lf 117108525703317) (lf 16241279077) (lf 117108525703317) (lf 117108525703317)) (lf 11289920815357093109794) (lf 14564368533) (lf 3522863)) (node (lf 33537051025429) (lf 12416524441) (lf 6376071249) (lf 3440993)) (node (lf 434221) (lf 125358554317000) (lf 129207784521898) (lf 100065222246416))) (node (node (node (lf 43433863667727) (lf 102266795671606) (lf 43433863667727) (lf 43433863667727)) (lf 11611234445) (lf 936862535504150670) (lf 3178761)) (node (lf 1302679) (lf 4094107701) (lf 5973286937) (lf 3326265)) (node (lf 8117414157133615939724) (lf 103366643826842) (lf 133606435250403) (lf 3359083)) (node (lf 56628540203047) (lf 5973352521) (lf 202317119488048) (lf 100065759117336)))) (node (node (node (node (lf 4764917767) (lf 10469810204) (lf 4764917767) (lf 4764917767)) (lf 7046897705) (lf 50033081278475) (lf 68727597867061)) (node (node (lf 114910844559497) (lf 12483264570) (lf 114910844559497) (lf 114910844559497)) (lf 96218744414351) (lf 1522266157712302146) (lf 3490077)) (node (lf 7969822186296669536392) (lf 31339772698647) (lf 120960977551514) (lf 3211591)) (node (lf 87971601760398) (lf 4228341807) (lf 127558852821190) (lf 3375481))) (node (node (node (lf 1812062219) (lf 126454441230366) (lf 1812062219) (lf 1812062219)) (lf 58827831877675) (lf 6241787981) (lf 1693419987324829752)) (node (node (lf 945853788618670228) (lf 13825441870) (lf 945853788618670228) (lf 945853788618670228)) (lf 97318524493969) (lf 6241853525) (lf 3309863)) (node (lf 10671595675) (lf 66524279136309) (lf 121510733455517) (lf 3424597)) (node (lf 88521357598865) (lf 680003) (lf 1925227) (lf 3359103))) (node (node (node (lf 112161730035853) (lf 100067235512366) (lf 112161730035853) (lf 112161730035853)) (lf 3288703019) (lf 15906480269) (lf 3252619)) (node (node (lf 17044108140551) (lf 1015909) (lf 17044108140551) (lf 17044108140551)) (lf 12550840499) (lf 14564253847) (lf 3326257)) (node (lf 51129237020685) (lf 33539064487963) (lf 5973352481) (lf 3539297)) (node (lf 1417385) (lf 56629748359175) (lf 68726792478765) (lf 119856431841296))) (node (node (node (lf 113811198713999) (lf 12214640694) (lf 113811198713999) (lf 113811198713999)) (lf 15906250925) (lf 1712209) (lf 3326221)) (node (lf 48929945346057) (lf 7852236853) (lf 14564368537) (lf 3473723)) (node (lf 18144022454295) (lf 68723570860085) (lf 1876069) (lf 3506539)) (node (lf 88859811120682653817520134) (lf 5973286921) (lf 1666395641519816754) (lf 119856968712216)))) (node (node (node (node (lf 22541129293831) (lf 133051376877596) (lf 22541129293831) (lf 22541129293831)) (lf 11342766217) (lf 99740291233316286277107722) (lf 112434676557187076642734132)) (node (node (lf 7674638256168252850312) (lf 15435874371) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 96768768655502) (lf 1745107) (lf 3440927)) (node (lf 17044376608779) (lf 11437233557518980268054) (lf 6241869909) (lf 3244363)) (node (lf 18144022470673) (lf 4228243487) (lf 1908841) (lf 3473785))) (node (node (node (lf 5033385995) (lf 10604216350) (lf 5033385995) (lf 5033385995)) (lf 58827831861259) (lf 6241755149) (lf 68726792364093)) (node (node (lf 1243022086335823893) (lf 128657491050586) (lf 1243022086335823893) (lf 1243022086335823893)) (lf 797232803100295312) (lf 6241820693) (lf 3244331)) (node (lf 14698127515) (lf 66524279119897) (lf 121510666272924) (lf 3473755)) (node (lf 10805813401) (lf 696397) (lf 1630362445917274154) (lf 3473791))) (node (node (node (lf 43431850270727) (lf 119858445107246) (lf 43431850270727) (lf 43431850270727)) (lf 4094042157) (lf 12322848423588720623686) (lf 3326211)) (node (node (lf 1252030384833748998) (lf 15436021862) (lf 1252030384833748998) (lf 1252030384833748998)) (lf 133603213631667) (lf 118761350283414) (lf 3359031)) (node (lf 86322065875085) (lf 11584834534455804051482) (lf 1585318752055590944) (lf 3359079)) (node (lf 1876141) (lf 13893181639) (lf 130307900154029) (lf 128652524994576))) (node (node (node (lf 113261375783055) (lf 133053121708086) (lf 113261375783055) (lf 113261375783055)) (lf 8707709976289488486540) (lf 663631) (lf 3522833)) (node (lf 84628054252200188107194376) (lf 16443154611) (lf 51133398278171) (lf 3244349)) (node (lf 86440483642843358226989070) (lf 68723570745373) (lf 958565) (lf 3375473)) (node (lf 127005875364007) (lf 14564270279) (lf 134156727894226) (lf 128653061865496))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x117a477c4a509b1 0x23ce23f88f18a8a 0x23d61d983b90b15 0x23de0e281cb0b19) (w 0x11c247cc405079d 0xa2a47dc47507fa 0x1ee43af48fd80c2 0x24063dc869a91ff)) (q (w 0x240e3b1879d0d91 0x1684482c4f10ff9 0x2426055836e920f 0x1dc485c48d08e1) (w 0x241648288de921b 0x1e6a487c11d06dd 0x1e743c149118f3a 0x101427d47838f36))) (q (q (w 0x24562b785969227 0x1b1248bc4f9079d 0x1e743a746c58f72 0x246e2b089198f36) (w 0x1684318491d8c6a 0x22f4096888e923f 0x248e480874a9243 0x1f043254925830e)) (q (w 0x1a8c493c6690f83 0x192a495c1871253 0x1e5c496c66d0f6e 0x24c63dc8796925f) (w 0x24ce332879b0c69 0x1eda49ac7b90e95 0x192c49bc74b0f72 0x1e5a49dc5611273)))) (q (q (q (w 0x247c2c5893d91fe 0x1ee4378493f8b42 0x250e24587dc9283 0x1aba4a2c48b0f91) (w 0xf140ea87110e92 0x25264978634928f 0x16444a5c6670ec9 0x253e10e832c929b)) (q (w 0x1442498c9310dbd 0x8842da4951884e 0x2556497863292a7 0x23e24abc4a50a21) (w 0x256e2398959888a 0x1edc4aec7b90efd 0x168432585ef12bf 0x123424783ce92c3))) (q (q (w 0x38c170832c92c7 0x259e058860692cb 0x1a924b4c9190c69 0x1e543bd46a58cd6) (w 0x17761e285dd0e1a 0xa8233ec7550cf9 0x7bc144477b849a 0x25b616f832c92d7)) (q (w 0xdb24b7c6c50efd 0x1e1c350497185be 0x2ac0ca49738d96 0x50c1b74975832e) (w 0x934415497785c6 0x3541964979904e 0x122c0d7856092f7 0x25fe096818492fb))))) (q (q (q (q (w 0x20c24adc95b08e9 0xa2a4c0c5430a8e 0x209c41589838476 0x261e31785ee930b) (w 0x1b624c4c3e31179 0xb3435386d98f4a 0x13342ff42cd83aa 0x189a4c5c49d09ba)) (q (w 0xddc321498d860a 0x16b42f5498f8c2e 0x10142704991854e 0x25743af499387fa) (w 0x25cc0c249958bd2 0x69406c8186932f 0xeb40cb4999873a 0x12c1e081d49337))) (q (q (w 0x195c32d86750d5a 0x405f86850d0e 0x1b2c14643c18006 0x26760c386a10cce) (w 0x21c042839f0a8e 0x267e0058009001a 0x1a124d0c5d30bd9 0xefc06049a38f2a)) (q (w 0x433986810096 0x3044d18744877f 0x19ce25f843f0a6a 0x157a4d1c1ff0b31) (w 0x53404480850ce6 0xbe417a8643003a 0x7400f814d0782 0x12ec25f855a8ce7)))) (q (q (q (w 0x19d432b86850182 0x1ea433984410096 0x61c34d866d0e96 0x22404280090016) (w 0x1af4120812d0a8e 0x740a683bf0c9e 0x412d8003133e 0x193c35e82410732)) (q (w 0x412d899f077e 0x12e0a6801d0006 0x191c17b82630781 0xbe4322455b8c82) (w 0x156c13383c105ea 0x98c17a83c08ab7 0xefc0e780be84c7 0x7441e242f58d02))) (q (q (w 0x196c175870f0782 0x10fc060868706ba 0xefe1318005097e 0x19b43a580890abd) (w 0x198c37983bf0d36 0x2c2a381870d3a 0x4d41cc80850012 0xbd432786930002)) (q (w 0x8400f814d0096 0xe2444b404b803a 0x1a1c3be870e877f 0x30606083c50caf) (w 0x1fbc339c2dd06dd 0x61c1ce81bf0fe2 0x157c3a5866d0d36 0xefc0b481710a3a)))))) (q (q (q (q (q (w 0x1eac3d6874c8ceb 0x148c2ad855f0d0b 0x267c33a8822933f 0x21402180090016) (w 0x53408e80b90112 0x4b42a5801d003e 0x1ce427a404b8096 0x3a40c944f58ca6)) (q (w 0x1ce607481968ceb 0x6524d2c675104d 0x150c09949a780f2 0x7417a864f0d26) (w 0x26a6025814d0002 0x21ca4d5c0e90225 0x1ea24d6c85700f2 0x3a408849af8cda))) (q (q (w 0x23640f1834f1363 0x5a441f838f0722 0x26d63aa87529367 0x2e400d81bf1365) (w 0x214021899f100a 0x4cc00f811d0112 0x7417a864f0d26 0x26a4025814d0002)) (q (w 0xbd63c387288267 0x1f9c349c1b90ce9 0x7408e8133100e 0x1caa025c04b029a) (w 0x119436681338eaa 0x13943a68562829b 0xd3c3d5811b0cc6 0xe4441f81e30ab6)))) (q (q (q (w 0x20d40a580b9071e 0x1b8633286e08e53 0x7c04280890e51 0x14740b4801b003a) (w 0x1ca605c804302d6 0x6042ad89af0d35 0x248c2af472b8a96 0x6062a38181133f)) (q (w 0x2404280890096 0x147439489a98016 0x1ca605c804302d6 0x1425f843f0181) (w 0xbac12d83c0887f 0x1ca212dc35f06c2 0xe544154729837e 0x10d425a80c09367))) (q (q (w 0x10fc00285090a0e 0x12d63dc873a8183 0x157c060873b8e96 0x20c4419843f1302) (w 0x214010801d027e 0x1ca40a5804b0112 0x96e131825a8183 0x5fc34e86630de6)) (q (w 0x74004800b0732 0x52c0258085003e 0x22243958896936f 0x24005813f027a) (w 0x12c042801f003a 0xf02395c9b70296 0x1bca0e8c1d103a6 0xf0634e81d38f5a))))) (q (q (q (q (w 0x10fc394872b0181 0x840a5801f03a2 0x4fc44440c1803a 0x6c433a4729827a) (w 0x30409b80c10e57 0x96c324855e8183 0x19b433186f10e9a 0x20142ad87a90f56)) (q (w 0x840a581d1087e 0x12c0448085003e 0x5a212dc01d0182 0x6043f48389036a) (w 0x2c12d87f1027a 0x22404280430012 0x74421f804b0172 0x304010814b003e))) (q (q (w 0x10fc0c040c1803a 0x2400581d1100e 0x21400f8021003a 0x96e060804b0112) (w 0x195e1e286570185 0x15fc00284c105f2 0xf143308712936f 0x158c0ea84bb0d62)) (q (w 0x5fc1af883305d6 0x1bc43a6855f0c92 0x1eac33686630d36 0x1400186450f52) (w 0x26dc00f80090016 0x11b24dcc01d0042 0x1ef432549bb87c6 0x26fe0c0883e937b)))) (q (q (q (w 0x45a48bc4f7122d 0x20a24e0c34b01d6 0x26e44df49c38642 0x55c0aa80090016) (w 0x21412d8047008a 0x10fa12dc04b0112 0x1b2a0abc15703a2 0x55413141d18cce)) (q (w 0x98e349825a82ab 0x22ea21fc181100d 0x150c46249b98a86 0x271e3dc86de938b) (w 0x230a4e4c9310641 0x26dc2a1856312d2 0x13941998917085e 0x26e407481130222))) (q (q (w 0x5140dc80b90036 0x26e6160835e92d3 0x214131896904b5 0x7c01081570112) (w 0x19a43724263803a 0x26da4e5c6a30642 0x1140ea49cd808e 0x1aa406180bf0786)) (q (w 0xd0c37486530d06 0x1a7a05fc00305e2 0x19ac3c542f18dc2 0x11044db43c38bde) (w 0x1efa220c6450c8e 0x192c36586538f0e 0x442365c28d0d07 0x1b3a3c5c34b01ce))))))) (q (q (q (q (q (q (w 0x26dc31a49cf8cd6 0x6e44d549d1808e 0x274e0c088289357 0x1b7c336874b0abd) (w 0x6c4d5825a93ab 0x26dc49949d78172 0x24ce2af80470e9e 0xc824ecc80d1102)) (q (w 0x44419989d913aa 0x96c0dc80e90f16 0x214006800b0036 0x55c06080b90112) (w 0x98c00e8021003e 0x1eaa4ebc9d709ca 0x13944ec49db8f5a 0x96c0dc89ab0f16))) (q (q (w 0x2e404480850036 0x98c01081570182 0x7c4eb8395017e 0x19a4351425b803a) (w 0x19a60c0883c84c7 0x270a4ebc0790331 0x5fe34d86df02fe 0x1a6e40389d11079)) (q (w 0x1b6a4e1c9cd0c89 0x273635682cf0cb6 0x5540ab89c30ab5 0x270e38483c48ab7) (w 0x1ac24e8c8d903c5 0x19d2330c1d50cc2 0x1d3c2b146b18286 0x18d44ecc79b0cca)))) (q (q (q (w 0x2704272866913bb 0x2e4004800b0036 0x1d3c2af4669936e 0x19a24e0c79b0cca) (w 0x10fc023830f017e 0x8400f81570182 0x214044804b003a 0x180205fc00b0012)) (q (w 0x1e2a334c5810b0e 0x2e400d80bf0372 0x1e2e2ad89be817f 0x45a4dfc66d0f52) (w 0x277e00d80b901ca 0x1d3433187ab0f15 0x7c0ab84e50ac6 0x224025801d0042))) (q (q (w 0x1e2e0058009010a 0x277a4f0c9390abd 0x26fc0bf478b8f16 0x7c0ab80bf001a) (w 0x224025801d0042 0xccc0058009010a 0xbac32b417f8f16 0x20cc34d831f0976)) (q (w 0x19241ce89d51382 0x143c5833302fe 0x11c05f89d3001a 0x8400f8157087e) (w 0x22402580c1003a 0x2fe0058009010a 0x6e405c801b1361 0x25a4349417f817e))))) (q (q (q (q (w 0x203c4998894863f 0x6c4d584e50d62 0xc7c0dc825b0172 0x30400f8157017e) (w 0x7401080850112 0x1d2a05cc17f0666 0x137205fc28d0d8a 0x1c94232417f894e)) (q (w 0x9342e6425b8cda 0x96e12d874a863f 0x1104402443f8abe 0x1bc433687a90883) (w 0x840ab804b06be 0x2e400e801f02aa 0x195c16e87f08caf 0x1a6e16080b9003a))) (q (q (w 0x6043f480f3065a 0x12c010801f02ae 0x2c00480850112 0x158a025c0b9003a) (w 0x261c2b141818d0a 0x1b7c3a687810642 0x1ea43d5866d0cc6 0x3440288030ab6)) (q (w 0x8400f8157010e 0x1fbc00580850112 0x12e05c801d0096 0x1eac2adc55b1009) (w 0x19242af874d0cc6 0x55c04480850096 0x7401080b9003e 0x7c0ab89a88097)))) (q (q (q (w 0x2772362c01d0042 0x196c34380c30976 0x195c17581d50d5a 0x22404280031006) (w 0x1143fc801f02ae 0x3043f38047136e 0x192402583330042 0xdba022c0b9003a)) (q (w 0x3cc0c983a10d36 0x156a060c1430c92 0xc8436f866d0f52 0x1143f880c10fde) (w 0x2c32486c50fd2 0x2e400f8021001a 0x2e0258333003a 0x1d3433187ab0881))) (q (q (w 0x55c04480850abe 0x2c010801f02aa 0x172a005c01d0172 0x5140c9401f8ade) (w 0x1163dc87248043 0x1eb439e404b8e96 0x2261ef8472810b 0x1c2a05cc2f50d41)) (q (w 0x2162060c3c509ea 0x20aa061c8270732 0x30e061839f072e 0x20da0aac5a10b1d) (w 0x159c41c41578a8e 0x151c220c83b0743 0x13d62a388348977 0x156e2c085870bfd)))))) (q (q (q (q (q (w 0x137232bc39f1339 0xdb224fc4f7093e 0xcb232dc38505a2 0x38e071866385ba) (w 0x1732343c6670f09 0x178234dc26d04f6 0x1242362c585089e 0x1dba36fc3c90796)) (q (w 0x1e063cb86f18f72 0x1e0e2f487830c6d 0x1e161bd823b06c1 0x1e2e0eb81dd06a1) (w 0x24ce20684930a35 0x1dba4b4c79d0f21 0x1ee43c6498792ba 0x21d40f788bc933b))) (q (q (w 0x26ae37887a89353 0x26743bf49b18b76 0x1e364d7878c936f 0x16fa4d7c7970c6d) (w 0x1e5a4c3c5ed130e 0x19943d749bf9282 0x11ca332c79b0c8a 0x16843c1479b88ee)) (q (w 0xc041b749c18ba6 0x1e94326430185f6 0x75400386a713a7 0x8f611a823d13ab) (w 0x221c41580750fa1 0x277e278863493bb 0x1e3a4f1c60b1079 0xdd4321478f8f5a)))) (q (q (q (w 0x279e205803093cb 0x1a4f1c9e3107d 0x652326c64f0c9a 0x1dbc2de464f836a) (w 0x182c2fc466d8cda 0x27a613582528edf 0x27ae44a823b10d5 0x22a24f6c54510e5)) (q (w 0x136a4f7c5430a8a 0xcf43f449f187a2 0x1924164836493e7 0x19ae33586fa93eb) (w 0x1bee299837b0c89 0x277a4fbc4270b91 0x13c44ec89df867a 0x27e60f7859093b3))) (q (q (w 0x1ea22b9c5810ae5 0x14cc32049fb9282 0x199e33386e293fb 0x18da371c42708e9) (w 0x28062b189ff9232 0x280e24582a90bdd 0x1c92502c5a10c6d 0x151c417495d92ba)) (q (w 0x26042138a078a8a 0x282e126829c9413 0x1fa2506c48b0bdd 0x151c4144a0f8a8e) (w 0x284e0a2851a9423 0x52450ac4a70a35 0x28660578192942f 0x286e48b80e509b5))))) (q (q (q (q (w 0x145250ec547104d 0x151c41c4a1f8292 0x1dd63c387749443 0x9cc14e4a238dee) (w 0x86c14e4a2584da 0x199e33387648437 0x1dc2513c2c906bd 0x288c2de47718f5a)) (q (w 0x1e743b94a2386c2 0x19ac1ae47738f22 0x25be4b7828a8f23 0x2222514c1ef0635) (w 0x5140a18a2b8a86 0x28be2a188bc945b 0x1cba518c543117d 0x28ce384872f8f4a))) (q (q (w 0x280624585a11401 0x22da38ec7a50e39 0x5144614a358c16 0x28e615185ec946f) (w 0x146a51dc5d30c8d 0x1e743b14a3d894a 0x253e4a78202947f 0xf3a520c3e308e9)) (q (w 0x264c26e8a438996 0x1e42384a45889a 0x29261ef846c948f 0x1452525c3ff09b9) (w 0x5140cc4a4d888e 0x294626383ce949f 0x191a511c6491445 0x1dd42df49b19362)))) (q (q (q (w 0x295603c847494a7 0xcc21e1c3c30d9d 0x274c38446cf929e 0x744a7c3c5000e) (w 0x3ec07e80bd004a 0xb0c4ea41a98352 0x295e184862693a7 0xcc2511c23b1445)) (q (w 0xe1c1b84a5985be 0x26fe4df8a0494b7 0x21722b8c5810ae1 0xf2c29f4a5d8a8a) (w 0x122c2b0453d8a7a 0x297e3aa87888a7f 0x17fa530c4a509b9 0x128428a8a6389a2))) (q (q (w 0x299e213846c94cb 0x752525ca4b09c5 0xae414e49cd939a 0x1374266862694d3) (w 0x248c2ae4a6b8c06 0x2936526851a94db 0x15ca537c2df0c0d 0xb4c1964a718b2a)) (q (w 0x29d63d6869c94e7 0x157253bc60b1291 0x2143dd4a799272 0x29f6325850514f7) (w 0x253a53fc5430a46 0x1442540c40f082e 0xbc40c34a838856 0x12c2ac4a85863a)))))))) (q (q (q (q (q (q (q (w 0x16ea543c47f08c6 0x100c0194a898ba6 0x60a114c2291517 0x1cf2546c12d0732) (w 0x1424546873d94ea 0xc241b64a75825a 0x248c2b04a8f85fe 0xe6409081829247)) (q (w 0x13c448d86369523 0xf8c2714a938b42 0x2a5e2918508952b 0x157210dc21b0541) (w 0x1c8254cc5070e76 0x1c20e865f0e0a 0x6de0db81969537 0x297c3a94a9d80ea))) (q (q (w 0x168c24385e894bf 0x2a760748a9c953f 0x2a862b0804b08bd 0x2a8e18282fb0c05) (w 0x60a552c5251015 0x11fc2f449239246 0x2aa623e8560954f 0x1fb2555c4f10ab9)) (q (w 0x24a45464aad834a 0x2ac63dd864a955f 0x2aba559c53314f1 0x2ad641388590186) (w 0x1eea55bc52314f1 0x192c55cc7ab0f5a 0x148c55ec6411577 0xf1255fc60910da)))) (q (q (q (w 0x1ea432147138e26 0x2b0e1ce88569583 0x2b165378565127d 0x209c2a581a51569) (w 0x13c44328ac5156b 0x35407580f30fda 0x133426c84dd07a2 0x1d02562c86b0c12)) (q (w 0x194c3b24927924e 0x194e2d0858b0c96 0x2b14563c2e10c05 0x209c1ce8abe958b) (w 0x1e644ef87ed01d2 0x148c32087ab0f5a 0x182442b85d10a86 0x2afe26684dd10da))) (q (q (w 0x16842c5893d0c6d 0x138c1e88ac990ca 0x13dc3f680ad067a 0x1594301885709ca) (w 0x192a565cabf0bfe 0x194c4324acd8f7e 0x215c1ce85430ca7 0xcf45644acf904e)) (q (w 0x215c56780e90fda 0x2b3e26e84d907a2 0x155c2388059030d 0x1ee43bf85e908ee) (w 0x162c3aa875f0d46 0x21942e885a10f82 0x3a4413839d0a86 0x35456784f10fda))))) (q (q (q (q (w 0x2b2c26c84dd07a2 0x2afc2ff856510ae 0x1a8e42f8ac510d6 0x1e0a4cac9950b15) (w 0x215c19e85a108fe 0x2ad23c1c7ed0ba2 0x21ac3c182df01e6 0x133427b86030fda)) (q (w 0x138c26c80d509ca 0x24d42ac478390ca 0x11fc4ca47b78f6e 0x2ae432349358b42) (w 0x19ac3e14ab58c96 0x1e0a1b2c64b06ca 0x217c351885d07ca 0x1e0e05686028d47))) (q (q (w 0x132c2688abf89ba 0x1372351c6a30a22 0x181c2668ac5815a 0x1a8c2e18acb8bfe) (w 0x1a8e38386e68b87 0x1b9e325831d0f86 0x2ae63258ab90c85 0x1562567c37b06bd)) (q (w 0x17a2568c5e914be 0x2b4e23f88f312ba 0x23ca56ac2710bc1 0x19043d587ad0e4e) (w 0x173c20685d10a46 0xf441f1885d15aa 0x182443183cb09b2 0x15bc2ff886d099a)))) (q (q (q (w 0x1a8c19147278b86 0x1c9e393885e95ab 0x1c9c56bc0b114c9 0x170e2e1856f0c0e) (w 0x189a393c3e509b1 0xbfe2ff860705fe 0x1d44134ad990c6 0x192c245839d0f9a)) (q (w 0x1e1c3bf87bf0bd2 0x162c3af87650f72 0x11c41e8886b0b42 0x2b6e432885708da) (w 0x2b441e884e509b1 0x11fc43585a1126a 0xb844328adb10ba 0x24d62b285230a86))) (q (q (w 0xe5442c8a8f0c4d 0x2a3e43188570c96 0x1374272891f10d5 0x180c304886501e2) (w 0x1eb43cc87bb151e 0x180c30486410f56 0x174456c85c5126a 0x148c2a1844f0892)) (q (w 0x218c2e183cf10da 0x1eae27284dc8b8b 0xcaa3ddc92f123d 0xb7c42b492f8406) (w 0x217a49ac0c3073a 0x114c22485c50a22 0x171643185c3079e 0x1714547c56f05fd)))))) (q (q (q (q (q (w 0x157a2e1c8630b86 0x12a42e145c58e76 0x1cee4af864a8b87 0xf143ac87a50e11) (w 0x257e2d0858a8e13 0xf1256cc3490655 0x254c2ce470d8e1a 0x1eb455849538b2e)) (q (w 0x2b6e1b086f38de6 0x3bc0728aad104d 0x8c420685cc955b 0x2b7e096850895bb) (w 0x256c236848d00f5 0x1d8c2c583d109b2 0xe7432587bd0f3a 0x2da570c863104e))) (q (q (w 0x3bc3018a6b0616 0xe5442c82e30286 0x3a427d4a6b90c6 0x162c1e884d909c6) (w 0x192c3de879d0ec6 0x17242b28ae114d6 0x170c43183cf0846 0x3c44c6832c8ec7)) (q (w 0x1ef606182df0c06 0x136427180eb09f5 0x2a7424587cc94d7 0x137427284fb0ab2) (w 0x1efc32587bd01e6 0x1d943dc87870e96 0x29ac1e8858b0ebe 0x150c291876310ae)))) (q (q (q (w 0x17242b2886b0b42 0x170c43183cf0846 0x180c0ee86268ebf 0x29340a480b1049e) (w 0x108c2e6875f10be 0x1d7e43183cf0b86 0xf4c388c7110789 0x1594357858b0e92)) (q (w 0x185c10985ff03aa 0x18dc2f786090c2a 0x1e843b38789123e 0x15642ed87530eaa) (w 0x1d4e23f85a115a2 0x217c3b1c4250a21 0x13943a9851d0a46 0x1d7c42e8a5d0e4e))) (q (q (w 0x2194430884110b6 0x21ac43183cf085e 0x1d7e2a5864a8ea7 0x17723a9c75310d9) (w 0x246431845dd84c2 0x1d9e07287ec8ecb 0x1ef627284f109ba 0x157a3dbc7b70c95)) (q (w 0x18c3dfc4630096 0x28ce51983c494d7 0x1d02570c25b0ac1 0x132c28847418eaa) (w 0xdac1b2885895c7 0x173428d8231023a 0x1eec4324ae58582 0x1444213872695cf))))) (q (q (q (q (w 0x24d649a882695d3 0x1722575c39510b1 0x1bcc1af4aed8852 0x2bc64af886495df) (w 0x2b2419e82e110ad 0xf4407784e29593 0x69455b4ac99592 0x21ac5648827126a)) (q (w 0x2afc27289170fda 0x218c2ff86030aca 0x209a49ac7530796 0x3a40758ac39586) (w 0x194c49f84f10fda 0x181c1e8856510ca 0x133456284dd09b2 0x21ac3a989350c12))) (q (q (w 0x2c428a493590da 0x217c39384cb1593 0x2bce3018753126a 0xdac0a280c315c9) (w 0x2bcc21385cd0a36 0x180c49a885f0b86 0x13342688ae895cb 0x1d4c49a885f15ca)) (q (w 0x217c2138a128ea7 0x1d4c52e8a1d0a86 0x1d7c49b855e8ea7 0x29ec283475f8a46) (w 0xe241b749358c96 0x29ee0568192926f 0x2b961b3826d049d 0xf2c2148ad70c0d)))) (q (q (q (w 0x2ba61f184d895af 0x17242ff84cd15ae 0x2b5e3a985c30ade 0x29c2ac81711549) (w 0x1ee43a587bd0162 0x254c1e888f30e4a 0x217423f886310d6 0x1912392c60715ca)) (q (w 0x297439247b993f6 0x111c211844b10be 0x218c56b83cf084a 0x7c2b785c9081a) (w 0x163200fc5c30ea6 0x18c0c2472583ca 0x188e2c386228ea7 0x2632312c5870c49))) (q (q (w 0x161c31347bd8b0e 0x16ce2c185b28c4f 0x17822dac5830b69 0x134452b45e18b0a) (w 0x90e0e38242931b 0xf7230ec57f0c39 0xed420f43dd8766 0x10761da841c883f)) (q (w 0x91220dc3b50835 0x15ec2d84245838e 0x187e2bf861e8b63 0xb3a30dc57f0c35) (w 0x72416542cf8392 0x7ce0e281f28597 0x126224bc3b7092d 0x71c1204499876e))))))) (q (q (q (q (q (q (w 0x7de0e281f68483 0xf6a0fac1c503e9 0x72c2b543db8766 0x15a60e585688ad7) (w 0x26622b6c1cb0ad9 0x39424f49998a8e 0x295e2a58a8c893f 0xb3252ec543152d)) (q (w 0xed454d42cd8392 0x26160618984951b 0x2a1211ec1c70479 0xed45404a85873a) (w 0x2a5e2a28aa09503 0x248a54dc543156d 0x150c54c49238a8e 0x1d7e2a3875e9533))) (q (q (w 0x1a32ec65d000d 0x1944003465f8cbe 0x195632a80068ca3 0x752003c659000d) (w 0x1aa40ea46598d4e 0x1aa635581d48d4f 0x752355c6ad03a9 0x1aec10c41d58d5e)) (q (w 0x9a636182688433 0xf12356c70b0789 0x1c6c1fd43c58e1e 0x110e391844287f7) (w 0x130a357c7350985 0x1f0c32544c38e6e 0x1abe3d686ae8c97 0x862346c79d0d19)))) (q (q (q (w 0x1e741fd42198f3a 0x130e3ce84c287f7 0x110a134c78704d1 0x1d5434744438f0e) (w 0x1a5e3aa86968d1f 0x1a4233fc7070cfd 0x1c1c34c46918e0e 0x1aee3d287588d33)) (q (w 0x1aca361c7a50e29 0x1e9435e46b38f4a 0x19463d386508d7b 0x1ab2353c7a70d4d) (w 0x1e5432a46ad8f4e 0x1aa63ca86a88cab 0x1a383c7950e19 0x1df435540078efa))) (q (q (w 0xf163be83c48d57 0x1c4232ec7490cb9 0x1c1433b470b8e92 0x1ae638286b88cef) (w 0x1bba36bc7050dad 0x1c1432f46ef8e0a 0x15ae1dc856a8cbf 0x15b22b4c3b90ad1)) (q (w 0x15e42b5456d8772 0x15a62bc85688ad7 0x15d22b6c5790ad9 0x161c4c645758b02) (w 0x1c361cb87848e0b 0x29d2387c545150d 0x49c56747118a96 0x1c6e1f789468e2b))))) (q (q (q (q (w 0x1c8e2d385a9128d 0x94239ac0af0d9d 0x1cde1b9836f04da 0x1cec2f647498166) (w 0x1b7632e86dc8eab 0x181a3acc4c714c5 0x6123bec6010992 0x11b205cc4670172)) (q (w 0x124c3014785885a 0x219c2e98ab48f0f 0xb84076832c8f2b 0x1d562e987548f3b) (w 0x1e9608e84930a29 0x60a3d3c4a909c5 0x11923d6c7c104c6 0x1d823e1c05f07b2))) (q (q (w 0x17cc283476193b6 0x17824c6c6450e2a 0x29d62e78a6384e2 0x3542704a878b92) (w 0x16b412f89469543 0x17b4321898f0b56 0x2a963bf87a90bd2 0x18d24bdc2c112f5)) (q (w 0x17444fb46658cca 0x247c3c08a88956b 0x13723c0c60b0ace 0x2b3e28a8ab78156) (w 0x251a55cc5d31571 0x17a256bc5db0bb2 0x174c2f4473b8e76 0x2bce2138a8695cb)))) (q (q (q (w 0x263257ac49309b9 0x141a4c6c529024e 0x1cd257bc1230a52 0x1c5c1ee4735816a) (w 0xef61de849895f3 0x126257dc86303c5 0x105453e4a339466 0x2bf600983dc94fb)) (q (w 0x137257fc47f0f6d 0x5e44134b0181d2 0x1424231855f1602 0x21409989b50926) (w 0x105455887c114fa 0x172420685049607 0x2c1600f856f0926 0x118c22f871715f9))) (q (q (w 0x2c1e27685510d5a 0x170c434860b1579 0x84c31945c38ba2 0x15a2584c5ad0bde) (w 0xbbc2fb86330b42 0x1d6c58481d505d2 0x19142ed85d90e16 0x1a1c27684e70c82)) (q (w 0x2bfc4b4891113b6 0x182c4de8ab1159a 0xf645404b0b88fe 0x21943ad856d0ca6) (w 0x139c2078b050e16 0x2bfc53f808509da 0x7c24985c31562 0x21042918b0b10d2)))))) (q (q (q (q (q (w 0x170e433886110b6 0x2c2c582c5d30c81 0x2ac44ed85230c16 0x216c420886b10da) (w 0x15942fb4b0d90c2 0x4742498506961f 0x209c4d28b011623 0x2c4e2b485f6934b)) (q (w 0x21942b783e10b2d 0x219c2f4859f0b42 0x11fc5668b030d0e 0x185c19b8632962b) (w 0x17bc10581f303aa 0x194c2d083d90b1a 0x28fc420886110ca 0x2b3434389bd1222))) (q (q (w 0x1c2c2b2856f0d6a 0x176c2ec8aed0d5a 0x170c1e38b150ba2 0x216c4308b0310ce) (w 0x21b423f84fd08b2 0x21a427384ed09ca 0x21ac27887ed161a 0x118c57e845e8b87)) (q (w 0x170e2e18afe95fb 0x1722581c6150c81 0xbcc30e4b0d8ade 0x12742ff461d8c6e) (w 0x18743184b15899a 0x170c291886c8c3b 0x286650c85148b87 0x2c5e2f6825f0c85)))) (q (q (q (w 0x17dc17381d50bb6 0x16ac385875b0ad2 0x182c53b8b090c62 0x276c4de891112d2) (w 0x2c6656686871562 0xe0258dc6390c61 0x190c55282ef04be 0x902552c60b14ee)) (q (w 0x1d1429a4b1d931e 0x125c2fa47458e0e 0x2c863ad8568963f 0x14542128917156d) (w 0x144255bc8630a22 0x4fc28a4b23894e 0x1474593c4a5164b 0x17b2594c5331016))) (q (q (w 0x1c1c2e986ff154a 0x11fc48f85ab1632 0x2ca4434860b0c62 0x2184299852f0a56) (w 0x217c435884110b6 0x26f4488892d0b86 0x2b343438ab113b6 0x1034591470790da)) (q (w 0x139c42d8861160e 0x129c55b4aa58a3a 0x1fb4552856710ce 0x14bc42f851d09e2) (w 0x1f044b48133163e 0x182c4e1872f137a 0x13b442d88610a5e 0x10f42ee472f89ce))))) (q (q (q (q (w 0x17762d085e90bde 0x16ea552c3d109c1 0x21b255bc43d0866 0x21ac38385c30e5e) (w 0x2b3e2528ace8e5f 0x1394567872f10d1 0x170c42f851d0e0e 0x1cbe330876c8e0f)) (q (w 0x15723b6c70715fd 0x2c663228b078d0a 0x21842db8b0b10d9 0x1c1c435884110b6) (w 0x182c5824b0b90d2 0x2c2c433886d160b 0x2ac44ed886b10d2 0x2ab426e4b0b8e0e))) (q (q (w 0x26d42af8b0b094a 0x1394383847f0f82 0x170e3b685c310be 0x118a117c02b045d) (w 0x18243004707881a 0x167420085988edb 0x2c7e1e486269617 0x2bb2594c3090c4d)) (q (w 0x2cae2b78b0d088e 0xcb2596c99f0305 0x4744dc4b2f8162 0x1d22598c5150c06) (w 0x92c1b84749816a 0x17642f44b33870e 0x191223dc47b166b 0x35457a4b379576)))) (q (q (q (w 0xb0424985f89673 0x2cf620685169677 0x1db259fc2df0655 0x28c08d476d8aca) (w 0x14cc2af40a38232 0x2d0629787128237 0x2d0e29c8537079d 0x17242e7845314c5)) (q (w 0x209c556819294c7 0x6cc50c4b458336 0x1a143234a198276 0x202c09d8b448d0b) (w 0x2d1e1008598968b 0x93a5a4c4c512b1 0x177e2e485cf0bbe 0x23e6265844d11f1))) (q (q (w 0x3de04780f7030d 0xdc25a5c4a71649 0x9025a6c36d0162 0x17d25a7c6590d7a) (w 0x165a5a8c9bd12d2 0x12545404b538b3e 0xb7c125836c96ab 0x2d66255860696af)) (q (w 0x2d6e23f85d315a1 0x14425aec0d90305 0xf3a5afc4530892 0x11fc5724b61889a) (w 0x2d8e384856c95cb 0x141a5b2c2df125d 0x1aec32c4b6782fa 0x26325b5c56d16d3))))))))) (q (q (q (q (q (q (q (q (w 0x2d14413498d86f6 0x165a5a2c1a50356 0x2ab40cb4b6d87c6 0x6bc41387cd00ea) (w 0x6525b7c19b034a 0x13144a84b7180ea 0x2dd6138824e96e7 0x10725bbc0ef104d)) (q (w 0x187a38ec9c30e3a 0x187e2fa85fb05da 0x132626884c912a1 0xf445bccaad09c1) (w 0x6b42af4b7b8b16 0x297c2f64b7d8916 0x2e065a1851696ff 0x2e0e30982c50bed))) (q (q (w 0x138c06a818716ed 0x1a9425a85050926 0x2dbc2ae87570e96 0x108c02c89170fda) (w 0xf8c4dd8473081a 0x13942e1885d10c6 0x2dde05784e096df 0x2dca5c2cae907c6)) (q (w 0x2dbc5c24b738996 0x13825b7c5c310ba 0x1d9e27284f10ece 0x2dbc23b87b78f6e) (w 0x21ac2e1885d07c6 0x8342c74b6f90be 0x1d9c17783d115ae 0x18cc32084ed09ce)))) (q (q (q (w 0x21843058ae70c8a 0x21942d0884110b6 0x28fc49687a90f2e 0x2dbc434886d137a) (w 0x1edc435476790d6 0x109c4dd847707c6 0x1ede2e1885d0ece 0x173c1388a17049d)) (q (w 0x1edc2b984270b92 0x9c62e1885d0ece 0x109c4a880b30a2d 0x1ede30586448ecf) (w 0x254a5b7c4690a21 0x218c5c28b878812 0x15725c4c3e316da 0x2e2442e49199232))) (q (q (w 0x2e2613885750b86 0x1ab400c871707b5 0x121c242860d0b1a 0x21843298ae70b42) (w 0x28fc43285c310b6 0x124c2714b8b937a 0x11b42068505155a 0x108448b8b78955b)) (q (w 0x2d143f6886308da 0x1c5c24286ac968b 0x1d2c5c5855896f3 0x1ab438b4b8b925a) (w 0x157c5bc83da971b 0x16842c68b7b0032 0x170c42d88610ca6 0x28fc496874b10ca))))) (q (q (q (q (w 0x139c27684e5137a 0x2e2443285671716 0x21a4435827110ce 0x16a40f5858c84e3) (w 0xf7c254801e8b53 0xf7c00f4653955a 0x1c2c3c9861a96f3 0x2dee2238a428c37)) (q (w 0x1d042ac84771559 0x2a6c49687c10e96 0x170c42e83e310da 0x2d1423b8558955b) (w 0x217c4968a790e96 0x170c42e83e3155a 0x97c10982ae955b 0x219c3ca85d30bd6))) (q (q (w 0x121c38986530dae 0x18dc23b848b090a 0x1dfc3cb87410ab2 0x24b43e086150e96) (w 0x216c4308a9b15ce 0x21942d085c310ba 0xf2409f85408ca7 0x7c4a8851b078e)) (q (w 0x2b9a00fc4a5084e 0x7c2b885ff0c12 0x2174329885f094a 0x9c4435886d0b86) (w 0x2b24301401f955a 0x1f043a085088ca7 0xbdc25c861a8daf 0x12a407884dc955b)))) (q (q (q (w 0x191c556864095cf 0x12a45bc84d8955b 0x139413885c310ba 0x52428d4b45803e) (w 0x2e1442e4b798956 0x26925c4c4e50b86 0x5c009885f030e 0x163c1e883db11de)) (q (w 0x75438b820b0386 0x185c3e6870b0d5a 0x155c245848504be 0x28fc2f485eb0c82) (w 0x1dfc3d482630e82 0x24b43e089bd0f2a 0x21b45a288670ba6 0x13b4420885b10c2))) (q (q (w 0x139427887ed09ce 0x2e2443285a10b86 0x7e4358271003e 0x11b2105c4231215) (w 0x12a426e42718846 0x1e5621689ba8b87 0x202a485c3df0f09 0x182430149a5836a)) (q (w 0x2e261718372968b 0xb2a528c44714a1 0x1c2c3c946db8db6 0x17a452f85609717) (w 0x18c423b891a971f 0x177e2ef8af29237 0x14cc405851d1695 0x7c436852310be)))))) (q (q (q (q (q (w 0x2e460578ae8803f 0x2e4e05980ab1529 0x15825c3cb870b2d 0x7407c47658eca) (w 0x2e5652f85ee81f3 0xdba5cbc5a10bdd 0x3940894b9985c6 0x2e7607681929737)) (q (w 0x1dda542c0d91509 0x1a8c1904b9f8266 0x14cc342855c9743 0x122c5bf853e8d0b) (w 0x2e8e2998b1896ff 0x15a42fb83110595 0x198432c875d0db2 0xc4630586648597))) (q (q (w 0x90236cc075032d 0xdba209c5bd0826 0x2cee0a085151676 0x2e9630b861515ad) (w 0xb2a02ac44b00a9 0xdfc1be837b0b5a 0x2c1431a8631123e 0x1d2c4ce860b0c8a)) (q (w 0x1d3c488874d13b6 0x1aec1738b128597 0x16ac2e989c315ae 0x247c321852b0a5e) (w 0x182c32286350c62 0x1d344ed874b133a 0x18da589c74f1222 0x17ba5d3c5ad0682)))) (q (q (q (w 0x141a5d4c4870b56 0x15bc4a94bab824e 0x189c0ee85e092a7 0x2ebe49c853e975b) (w 0x1c7400586110985 0x17bc2e983f9151a 0x234047843516fe 0x103401f89bb08ee)) (q (w 0x19fc25a86870a0a 0x1d5c3a587510e9e 0x21d42918a990aba 0x124c25484a710fe) (w 0x21dc4218871152a 0x1684440400b88b2 0x14fc3a886870bde 0x1fc005887b0916))) (q (q (w 0x3bc15482810106 0x4dc406400b80b2 0x66c0d68193086b 0x138c235851a8987) (w 0x21d40a28bb1894e 0x1fc261800b0a86 0x2e07782810106 0x21bc299839714f1)) (q (w 0x64c09b8143101a 0x96c2ac4bb38376 0x14cc1e8847f04b7 0x4dc059880d09c6) (w 0x27b45d9819b0326 0x2c3e7807510e6 0x2e44180ef00b2 0x27b644084f10fdd))))) (q (q (q (q (w 0x137405981930372 0x2e077800b09ca 0x138c29283d1087d 0x514059880d10ea) (w 0x12042a28059026e 0x1f3c07784c3135a 0x10fe005885700e6 0x138c27283d115c1)) (q (w 0xdca570c54509ba 0x21f44378bb3849a 0x118c2838415024e 0x157c3a58045096a) (w 0x20325dac5450a4a 0x129c43a8bb5036a 0x130c5708493016a 0x26b403987cf0902))) (q (q (w 0x3bc21f819300b2 0x2202005c00b10ae 0x13c454d443f89e2 0x203409d88748987) (w 0x2ed615c829e935b 0x191a5dbc5231105 0x6ec0cb4bb986f6 0x2eee00587cf0156)) (q (w 0x26b629985231359 0x2ef62d585ad15ad 0x191417585f30599 0xb361bd836302b2) (w 0x8c4166814310dd 0xaac1568857053a 0x2c43b82a30552 0x276c3ab866b0d32)))) (q (q (q (w 0x51443a85070e9a 0x157c3a584b5023a 0x220c4d68bbb0916 0x21fc24a8bbc859b) (w 0x21ec3228b0d06fa 0x17442d585a1174a 0x210c43885ed0bde 0x16b44d0887d10ee)) (q (w 0x1a1c44082cd0bde 0x10343a689db0ea2 0x51443a85070a12 0x157c3a584b5023a) (w 0x220c4d68bbb0916 0x51443a42cd886a 0x2032166c2cd0a86 0x2eec1668137035a))) (q (q (w 0xbae0778198859b 0x197a166c00b059a 0x93453443638252 0x26b6095865c886b) (w 0x29a61b882fd06e5 0xdc25ddc87903c5 0x13143294bbf8282 0x194e3c284cb099a)) (q (w 0x3943c2c4a91529 0xf2c3294bc189f6 0x2a625e0cbc10ca7 0x15945a94bc38a4a) (w 0x2f16126837096a7 0xa825e3c56f1629 0xa825e4c21b040a 0x16624f4c29f13d2))))))) (q (q (q (q (q (q (w 0xb344144bcb83f6 0x10b6222842c979b 0x10a2222c2d906d9 0x2f3e2e785cb0892) (w 0x18725e8c04b08c5 0xfec3a7461d9716 0x9601281af0ac2 0x2eea1fdc1a51051)) (q (w 0x163a5c5c391071e 0x5ca49ec637127a 0x29d25e9c16f014a 0x190253acb0d0ade) (w 0x7ec14d4bd58c52 0xe1c1c28bba97af 0x10d603b843497b3 0xdb41ba8b091625))) (q (q (w 0x21fc30585f70582 0x210c43885650ade 0x24443a5899d10ee 0x1e264da87890e9e) (w 0x2f6e1a6834f1775 0x2f76091854b0309 0x201a5efcb93140d 0x29145b74be1835a)) (q (w 0x2ac28d4a4589c6 0xf3c24d8a4516df 0x2f8e27a8a071302 0x136447c80ab0a29) (w 0x281c5228be308d2 0x260427a83cf0936 0x11a6503848d091e 0x260224dc0ab0a25)))) (q (q (q (w 0x2652522c4dd16de 0x159c4f1893f0a9e 0x29122a7c83d0b42 0x13d44c083cf15c6) (w 0x26562888980927f 0x26ae51d89ab0b79 0x181c25d837b1445 0x26040a480b11056)) (q (w 0x174c2b885b7023a 0x1ee2511c1570b6e 0x180c1bd83610c12 0x8c40a480b11056) (w 0x288453185cd0ae6 0x201c28d811d1446 0x265428e8b4308a6 0x20fc49f890d143a))) (q (q (w 0x26ec4c084f50c92 0x281c5248a0708d2 0x1ea437d47b988d2 0x180c1b086091282) (w 0x1bee2e685730462 0x1ee64c084a70f71 0x24fe1e784cb0a29 0x80430181d90c4d)) (q (w 0x28762cb859b0aea 0x2812511c79713bd 0x2ac27149c99392 0x29161f18836940b) (w 0x181c2a7c54f1075 0x129c41f85d30162 0x2924532854e9493 0xf7c0ab8571079e))))) (q (q (q (q (w 0x108427a83d107c6 0x20fc2e98a071302 0x153e3dc8a091442 0x20f43c086071075) (w 0x136427184e5015a 0x10342c48571094e 0x1ee45048a211302 0x28723c0c54f107e)) (q (w 0x15d43298bc10812 0x138c07880ad170e 0x11cc03b84a7170a 0x194e4c08a0709ea) (w 0x153c329878102ad 0x55e23487b91412 0x20aa234c48b1381 0x126c4c0454f86de))) (q (q (w 0x284419e84688937 0x20fc0ab87c901e2 0x20f427184e51442 0x13d426c8917141e) (w 0x11b447c849a88d3 0x136427184690842 0x11a64c08a0709ea 0x60624581811475)) (q (w 0x20fc0a4882b06f6 0x201c0d6851d1442 0x281c23483df1686 0x55c3e484f51302) (w 0x260427289950a36 0x126c5b784dc8937 0x1134248449b9302 0xdd41bd854e8923)))) (q (q (q (w 0x2b441f85d31362 0x1d6440384dd0976 0x14742878b430996 0x10342c485711442) (w 0x13d41ef8421079e 0x281c23489810936 0x126c52485148937 0xf442c485711442)) (q (w 0x17a2234c4691302 0x278c2d085f5136e 0x12ec24585d3107a 0x11a424984a51076) (w 0x55c3e489811442 0x129c4c04157907e 0x299c47c84d888d3 0x1bec2e4449b92a2))) (q (q (w 0x132c1bd83cf16be 0x52405884dd1056 0xf7c5a188070156 0x254428d811d0936) (w 0x20fc0ab8a0908d2 0x260450384f50c92 0x15d45c341578b12 0x20dc1f184f51412)) (q (w 0x26042528a0702ae 0x126e5bb84d888d3 0x28443d1833d1741 0x283c06a80f10c62) (w 0x245c54a883d13c6 0x79424d84e508d2 0x15d42cb859d0b3e 0xf8c27a86491076)))))) (q (q (q (q (q (w 0x10845048157106e 0x288a234ca071302 0xc8430189c70c12 0x10242cd81e5015a) (w 0x132c50883cf067a 0x354078883d141e 0x2a5450289170a2a 0x108423484a511de)) (q (w 0xf8c4c084f50c92 0x11a65038157106e 0x126c47c84a70a25 0xf8c4dd898109ea) (w 0x20dc2348bdf140e 0xa2a0abc54702ae 0xf0c1464469939e 0x8ec4b743c38c92))) (q (q (w 0x293449f449b9342 0x138c26e83ff0977 0x144e0778a4e89eb 0xa722a7c3af053d) (w 0x3bc0ab4653875e 0x145c2638b608df7 0xff61fe87818a36 0x2f2410281d704a5)) (q (w 0x1bec52747a393d2 0x12a44b347b982ae 0x10b62168472927f 0x259e2398b4909c1) (w 0x190a4b7c1b909f5 0x1ee44f745d78bae 0x8607780208f73 0xffc1f2498182ae)))) (q (q (q (w 0x13d24cac4e309ba 0x55a4d8c0ef094e 0x55a4e0c9ef028a 0x27bc2a288ad1362) (w 0x13c450049b19382 0x271e0ff832e9383 0x55c4d880790a25 0x1e432981969403)) (q (w 0xcb2329c1571362 0x26fc4fa4a059336 0x1fdc51b88c1067a 0x108c2e389170c0e) (w 0x8c450288750f46 0x50c444811d0ca6 0x13945c98a2f0162 0x66445d80b309ba))) (q (q (w 0x28040ab89b100f2 0x168451b44238a86 0x1bdc2e886870bd2 0x23042b989f50b92) (w 0x11dc0a18889023a 0x27d62668626937f 0x8140ec89bf0c06 0x50c03c88750f46)) (q (w 0x2c452a83e3148e 0x194c1188a050166 0x2c405984dd0a9e 0x262403c8199032e) (w 0x28040ab842314aa 0x55c07789b10a86 0x3bc5c981928847 0x8022a7c9ef02ae))))) (q (q (q (q (w 0x194e2cb859d0442 0x3cc0c980b10d9d 0x1e8e2a7842302ae 0xaa41e185a11185) (w 0x1f5c42f81ef0916 0x27bc0ab805900ea 0x21d42a78a2f0846 0x13c44e443c38f46)) (q (w 0x1fdc32488c3067a 0xf0c0cb80d501d2 0x28bc3d1887503de 0x108c0ab885f0a9e) (w 0x2dd42e443c38a86 0x3bc0c9454f8b9e 0x26261f1859c8f47 0x16424dfc3510761))) (q (q (w 0xff423849c987a2 0x26041e143fd88ea 0x26061f186528787 0x19124f7c3ad065d) (w 0x159430485910ec2 0x251a3b0c6070c06 0x10ec13383f1042e 0x191432382f90982)) (q (w 0x5640ad85630636 0x26d437087a90b1e 0x1bd44a0894b0d2e 0xb241af86f70df2) (w 0x14cc1bd87611182 0x4740cd8649138a 0x226c42488b90786 0x108c2a1885f03de)))) (q (q (q (w 0x13942a1881510ea 0x1b3c27184dd07a2 0x4dc05880b3145e 0x108c0a28b93145a) (w 0x99e1e181570316 0x55c13386fb0331 0x158e19e89c084cf 0x1bd61d98b8d07b5)) (q (w 0x11d423883df0921 0x12463c785f887bf 0x1f5a37bc9cf0511 0x150c3fb46fb8a86) (w 0x27062a1885e8ec3 0x23224e2c2c90635 0x28062c0858316da 0x2702502c54310e9))) (q (q (w 0x259c54a49c18846 0x256a4b3c3e31482 0x2302503c4c509aa 0x15e44ea4a098a86) (w 0x150c46149d58772 0x28461f1859a941f 0x2876204840109c1 0x1ee2510c1ef0ad1)) (q (w 0x24cc2fd426784ce 0x298c28b47b98b82 0x288e13d85e09267 0x18ca516c4e51549) (w 0xf8425d4a498c16 0x25ba527c4e309ba 0x28742d9496f943a 0x287625485748b67)))))))) (q (q (q (q (q (q (q (w 0xf0c0c7818d1761 0x29560ab82671362 0x18da552c2a91381 0x168419e858f145a) (w 0x63c0dc8761141e 0x1b2451f89110786 0x1d437d8aa5051a 0x27040f781571362)) (q (w 0x295413380590c92 0x138c235854e8d93 0xb7417080b50ae6 0x28bc364800b0d9e) (w 0x26c41e1818f0846 0x1d861338a5502ae 0x2e142cd84c512dd 0x63c3b083e3152a))) (q (q (w 0x99c4d883c302ae 0x2a5450e859c8b37 0x27bc005476187c6 0x166c3b08a2f0d92) (w 0x26c41e1818f14aa 0x242a005c15704ce 0x1bea2cdc3c71326 0x55c1338075154a)) (q (w 0xea41b746c99362 0x15942fd82c91456 0x634211830f0ca6 0x282405a849307c6) (w 0x63c4d88a950952 0x1b1c3c783c302ae 0x2c0f286c9051a 0x99c02c86491382)))) (q (q (q (w 0x28141d6832c8d8f 0x63c54a80b50d8e 0x55c13389b10786 0x159c2a78a308d8f) (w 0xb7451781e50b22 0xf441708a090ae6 0x1b3c05a84e308d6 0x2c21186c7040e)) (q (w 0x26c41e18157031e 0x2a94146442384ce 0x1bec2118769139e 0x1d402c86491382) (w 0x99c4d8800b03ca 0x63c4d88bb102ae 0xf0c0ab8267031a 0x51405781988017))) (q (q (w 0x63e057860282af 0xe54161837706b9 0x194435a81f684cf 0x108e2b385f68787) (w 0x11262e584490b9d 0x11ae032806f0f91 0x11ac41780610fa9 0x1b1e23f8b8e88d7)) (q (w 0x1b261cf839b1051 0x158237dc06f1255 0x7a3b0c47f17a2 0x12942ff490b9452) (w 0x26c6299855c92df 0xdc24e0c47f08c5 0x27be22485cb1446 0x14223c8c7910c95))))) (q (q (q (q (w 0x171632485250b8a 0x906120865d0d81 0xdca502c2b90fc1 0xe5443a4a09828e) (w 0x26cc4144a0f9112 0x28760a286749367 0x21ba511c39b15d5 0x2b0a514c39d0732)) (q (w 0x6b457046c98d92 0x1f44407847f1457 0x1cc09b80b3110e 0x25d40c9805900f2) (w 0xe543588a2301c2 0x28a44d94a2f859a 0x29561238b4c9463 0x2f6a552c83503c6))) (q (q (w 0x28c4552839d14aa 0xe8c1d68a2f0d92 0x28be1a5834d069e 0x10544d0895d08c5) (w 0x20d40f1495d8906 0x2b0e059899494ab 0x1ef24aec64912b9 0x1eda570c6010efa)) (q (w 0x6623c6c5f70f1a 0x246431a4ae38286 0x2bae03c82029233 0x192424084150f7d) (w 0xcc40588b9c8f7f 0x2d7e2b785989693 0xa6a5b0c0b30c05 0x1632111c223043a)))) (q (q (q (w 0x1e42154b6f91fe 0x1efa5bac51b149a 0x103450a47bf8a4a 0x285602c864908c6) (w 0x2dde29185251045 0x1fa4cdc0f31335 0x2baa5c6c99503fe 0x11fc2324aeb952a)) (q (w 0x15743a58045171f 0x22244ee8ba18a4a 0x2f0602c8649101e 0x217c4058ba110b9) (w 0x1643248bc1072e 0x202c0d587ec9743 0x1fc40d5880e9783 0x2e845e0839717a3))) (q (q (w 0x4dc0ba808309ca 0x28bc1e884dd028a 0x2bac4ca81ff171a 0x2c4198899b043a) (w 0x266e07980b309c6 0x2bae41084f10fcd 0x2e3646184f10fed 0x266c07983ad0325)) (q (w 0x2e8627888949337 0x6bc5efc48b1525 0x1fb43e6886517c7 0x14944074be590d6) (w 0x2eec1ca888c97cf 0x266c1664be983c6 0x36c0d44beb872a 0x2c3420988908353)))))) (q (q (q (q (q (w 0xe040238443081a 0x10bc29785e10c8e 0x1afc35d870b0ad6 0x1aa432c81d50e02) (w 0x2ef45bf82ab0d56 0x182c30a85ab1126 0x277c31b8ba70c2e 0x1d3c37889db1222)) (q (w 0x223c3a587510e9a 0x225c5ef848b12fa 0x1e2c199864909e2 0x1fc4422888b110a) (w 0x21bc1cd8895145e 0x15aa023c99b17d6 0x117a209c6610eba 0x4dc3d14443882a))) (q (q (w 0x1fc40d7804697db 0x2652023cbeb145e 0x1cc4ba4bef8952 0x1f445f9c1bb17e3) (w 0x2fac4378a23008e 0x50c3d140479336 0x266e23f85c48f47 0x10ae28d8a4d0855)) (q (w 0x1ee6378899d0f71 0x124c2e087730bf5 0x147428b8515081a 0x159c3dc874b0abe) (w 0x2dd428947738c92 0x1ee61268147094e 0x11a5bac60b13b1 0x148c54c40478f46)))) (q (q (q (w 0x11e1d6804697d7 0x2fd642f839b10e9 0x2ddc40a85331189 0x2fe651a88b297ef) (w 0x2fee3f2860b0fc1 0x182c5fec6491231 0x2b41b74bff89e2 0x300e2b3887a9803)) (q (w 0x26404f845100ad 0x301e3d186c8980b 0x30263e6839b0f9d 0x172c43d84e70f11) (w 0x16845de85d1049a 0x26842f785ed10fa 0x122c2af87510d0e 0x167c2cc478985ca))) (q (q (w 0x278c41b86311817 0xbfc3d5883b0882 0x20f441a80c90152 0x6b42ae40c98aca) (w 0x45401584e50f92 0x28bc32480c90222 0x16f4072883f0a66 0x1ebc37889b51222)) (q (w 0x174c51d87a90f66 0xa6c11889791072 0x14cc1ba828106a6 0x110433640c9907e) (w 0x174c51d86070f52 0x2ecc11888390ae2 0x2ac05780ad06e6 0x303641f8533106e))))) (q (q (q (q (w 0x20e422085d31355 0xdcc5d986030462 0x29c31380a50152 0x303408c8111099e) (w 0x3240fd821f106e 0xe1441f8a550a66 0x301c1d88375070e 0x20ea064ca2f100e)) (q (w 0x25e42e5856f0596 0x20e42e8883709ce 0x26842f685a1177a 0x157c3a886870bde) (w 0x20fc29981ad0916 0x1f2452a82e5107a 0xa8c15a82b90562 0x20cc40387e90192))) (q (q (w 0x19241a98825105a 0x2eea064cc070502 0xae415887cf0f12 0x21c432482a3056a) (w 0x4423c4c8771086 0x15cc5c480ab014a 0x1f3a4bcc5d10b96 0x2a9c2458873086a)) (q (w 0x191c3d886870bd2 0x87c43d85a112f2 0x2204126829b17ae 0x2f641ba8c071106) (w 0xac04f44358762 0x122c43987cf00ee 0x26d42af847708fe 0x10d443e8a3b0f66)))) (q (q (q (w 0x1e241d8837517b2 0x220444181a10a66 0xe7440687ef145e 0x32660386490192) (w 0x78a070c0e10321 0xa4c15882b514d2 0x10d60d687be8323 0xdba064c7a30191)) (q (w 0x4e41c487bf94f6 0x3243f7839d0fd2 0x29541ce8bba92f3 0xec41498b4c9357) (w 0x28bc0648c070712 0xb5c4d5429392f2 0xe241d882b1056a 0x3244bc8c07145e))) (q (q (w 0x29ee09e836e92f3 0x25e6064838912f2 0xa4c4bc81390329 0x9345e740c98192) (w 0x1e1e30487868527 0x25e620a8483130d 0x19244e08b9f0b7d 0x2e7e05a836e930f)) (q (w 0x105441881490a36 0x20e42e98987081a 0x2f3e5a68231107e 0x21d402281491429) (w 0x261c2b084150e96 0x220c44085d309e2 0x2f3c1ce81a510fa 0x8c4064864908fe))))))) (q (q (q (q (q (q (w 0x1e8c6038b4d049a 0x1594605498780b2 0x1bc434385bd0bd2 0x1d2c3a8887b142b) (w 0x1f3c4be848b17be 0x22042e9807709e2 0x69443e88731106 0x1d425e7c649073a)) (q (w 0x25f441b874b142a 0x1f240d7848b17be 0x20bc27885d300ee 0x2f3c41e883f1072) (w 0x3243248297130e 0x93411883b10666 0x261e3d18c07169a 0x13c40d589e317f9))) (q (q (w 0x285641e88071076 0x220c4408bff10fd 0x2fdc50a839d034a 0x4f405981490c06) (w 0x26ac18082fb060a 0x1e2c4c3829f043a 0x3d460383b10666 0x21d24c3c7a30192)) (q (w 0x192424984ab15ee 0x18241718603073a 0x276c3db864510fe 0x15743a5874d096a) (w 0x6741ba864909e2 0x203444185330192 0x22044c38389073a 0x2ef431b4bcf873a)))) (q (q (q (w 0x185c4ed89110c8e 0x2ff43a6874f0c2a 0x14cc27881ab0aba 0x20f441f8807067a) (w 0x20a4412882d1066 0x261c1ba8389179e 0x261e3d180c90c92 0x20e25b0cb611731)) (q (w 0x6bc5bf8bcf8ba6 0x2d3441e824d09e2 0xa8c0648649107e 0xac415a89ab070a) (w 0x301c4c382b90f92 0x2fdc3c44bd98f46 0xdbc440813d0292 0xe7444187cf0346))) (q (q (w 0x26ac1c282d717b2 0x261c15c82b1056a 0x3263d180c9180e 0x1e2627881af16fd) (w 0x261e0eb81dd1549 0x84c17784370e35 0x190c32085e904be 0x34014471b8bd6)) (q (w 0x11fc2af402987ee 0x75c129822287ef 0x2f7e2d085ea97b3 0x118a5ffc02d0225) (w 0x152420a87c10266 0x302e20a8830980f 0x1452606c4150a11 0x174c39d4c0f8282))))) (q (q (q (q (w 0x8ac20485b48e77 0x304611d85bc8813 0xbfa609c5231061 0x30562b78bc7106a) (w 0x75c12485b5168d 0x45c4f98632982f 0x15244968c150f2e 0x17fc30483e3105e)) (q (w 0x20c260ac83d0ade 0x8ac1168c15149e 0x93c0fd85990b3e 0x8b62b7883514aa) (w 0x9245a38401182d 0x20a44d9822d03ae 0xb8405880a7015a 0xb8c2b780b505b6))) (q (q (w 0x8b42548606845b 0x2b4527422d8ade 0xf3c3be84a10162 0x20d4116844907c2) (w 0x8b422484290ade 0x29d2116c3e30ade 0x2b8419644018796 0x12a420082fe949f)) (q (w 0x8b6116856f106a 0x10062ff80b50c01 0x100431084a905fd 0x189a200c56f106a) (w 0x2d4310c6010efa 0x194a53ac56f0802 0x29d43034c1585c2 0x100452a8249182a)))) (q (q (q (w 0x24542b7859d0442 0xf244a94401845a 0x8b441a80b505fe 0x1df45d6422d8ade) (w 0x172c224822d0c02 0x11c2116c56f0802 0x1dc2384401884e 0x1df6056832a8b3b)) (q (w 0x25345664915865e 0x49c36b494d8ace 0x28bc08a46d7872e 0xd4c1668a3094eb) (w 0x3b45a44bad872a 0x305620a88e69693 0x137260bc77f0bd1 0x2d41964c198166))) (q (q (w 0x30760798c1b89ba 0x1fa460fc4f11079 0x13940238c1c9843 0x308e5d683991842) (w 0xcb40dc80a714e9 0x28bc27282cd01ce 0x46a53ac3951846 0x6fc3e488070916)) (q (w 0x306a08dc19b0386 0x29d44d98c1b81d6 0x13941cc8c23145e 0xe3c52a49b386a6) (w 0x2b7441c4a758722 0x12044c2828b08c6 0x209c3e4882f08d6 0x20ea4c2c0c30016)))))) (q (q (q (w 0x88414f4add845a 0x6745ae4221844e 0x15c40fd81e2833b 0x14545fb4b5d8b02) (w 0x100c0184c238a3a 0x309e2708119184b 0x178c5d2833b0c6d 0x15643228647090e)) (q (w 0x30ae23f88729853 0x2eee15d82bd1775 0x197a616c06f10e5 0x28a2617c71300ce) (w 0xd2c5ed4a298192 0xa6107802897b7 0x2bda107c54b15bd 0x15343a94adf8a96))) (q (q (w 0x25fe2a5897e8ea7 0x2752363c5450d8d 0x156c17f49d58396 0x28ce1db8a3285ff) (w 0x1c7230dc57f0c35 0x6bc2b1471d876a 0x9060e382408ac7 0x2b5a57bc54516b5)) (w 0x15ec5de4ad78afa 0x2e962be8ba496b7 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1805979736741068806),(5,95),(15,95663820357678),(16,14698152095),(18,257519941175107326044566396945),(20,1188999232510689289),(34,3383631),(35,12416442431),(37,2892111),(42,111611974123661),(66,3416411),(68,114363102470286),(81,972878685320454280),(92,1906742119637174596216205915406350),(95,13023680565607273906190),(96,297135835857880420980431011864),(97,102266259619903),(100,102816552321087),(112,720663361889706126),(113,102816686727321),(123,3189376806225323373304488776745499767196491790),(124,693273019548548698589418889223),(141,106391412689331964003205150),(153,3514703),(166,11179150291018728390670),(170,1612355193964904486),(171,120410684514446),(191,14698610838),(192,37782879880568483810115601),(199,134156727500951),(200,8412557568060398190735),(206,708130114515642441191771029529),(212,25577393810342749760629556947743772732714110763015),(219,716156463458951310),(232,3481903),(233,3416379),(234,14905419600110310195234),(249,10846928735012546469894),(250,10847144907794660253702),(251,10847144912192706764806),(261,1058459725644046478),(263,12765561280205473407007),(268,127243279689435022388150280),(269,96218677321870),(272,128104850071694),(273,101716571013289),(276,109413823348873),(278,1094503917570736158),(279,70124486732194071539032209),(286,264949393987766175309473579014),(288,19949416053143706691256326),(289,10994736874783114616842),(290,10994736881380184383498),(301,28413151358214101138980878),(305,3514655),(307,11585118260682304167978),(308,128452353101016640017219596),(312,1058460275534569670),(329,8670987648019868377263),(357,58654720914826119164822621346009989149),(358,12215115830),(359,1378164162030895155),(373,10671571086),(376,2547999),(378,3481935),(383,133605831114962),(384,102816753819802),(392,37783396492987540009615416),(399,1062978718233223343),(433,123615100291544634567647238),(434,3468267141473241481242),(464,8633787858466026315806),(478,185825116184649),(479,103914385932346),(480,2580767),(481,252559717282669742849288912902),(482,14794739153262386675778),(493,1468216364308684806),(494,1468229558448218118),(495,995409330659524750),(507,1585318752055582752),(509,819741997224173593),(510,8412701699742960402574),(512,1058466322915647630),(516,15638143161),(521,282281160255261575416230772770),(525,12175256455500821782538),(526,12175328513094859710474),(527,12175328519691929477130),(529,13651113095330943262770),(533,1053962723422486682),(534,8634058125027915120782),(538,32342123337931752686624782),(543,100061531258905),(544,8929278060856559296542),(545,100949253964441708053258310),(546,1094478076094881962),(548,129207784546474),(564,15975159617400802197518),(565,927828394320977935),(573,1657393389329047629),(584,1878064824006098994),(587,185823505580115),(588,185825116192851),(589,309517351538778067464444305422),(591,1745049),(602,3383643),(605,8412701705241055789210),(609,4612231004014239809561),(612,1103511116020621519),(634,1026941125657837718),(649,14698143886),(670,14832844956),(671,1585318751786762257),(679,1058470170803519662),(685,16309330130),(689,4464575987180556722193),(692,194620672491619),(693,194621209362531),(694,194621209395299),(696,15705358563),(697,16242229475),(698,16242262243),(717,1053962173465305238),(718,936862535503962257),(724,13208413748962376736809),(728,13282196222757367775272),(729,15638249622),(730,15638003880),(737,16309223574),(738,27506014208585616442236954),(747,14020088509751536091181),(750,500916249595990120877827675837286534676546),(751,71032730817082912136446126),(752,15906472108),(781,297140974714950986839901093940),(782,511805285337479959051515661745160391819330),(783,921139219441970303187357958226),(784,133605830852786),(785,16443654356),(786,16443654324),(787,16443408564),(805,28991799358),(806,1751936541212622854),(807,87421711761550),(808,1769950939722104838),(809,1040455772025569454),(810,1787965338231586822),(811,232747236229651964539936358414),(812,14315123789751604543522),(813,102816619602090),(814,1823994135250550790),(815,1842008533760032774),(816,15089887040847405711394),(817,102816686727318),(818,37783396497491139636985912),(819,2941239),(820,16309330098),(821,3547451),(822,1860046026913366058),(825,103366643867802),(826,87971601793177),(827,3350797),(830,3514641),(831,3547409),(833,20334755902),(834,37782916783063830483959837),(835,3481969),(838,3449113),(839,3514649),(840,3547417),(841,10671571097),(843,3514653),(844,3547421),(845,129206173802669),(849,3547447),(850,3547423),(851,14499591230488700059682),(852,14647165183078376472610),(853,14794739135668052885538),(854,14499591248083033849922),(855,126034796753829742013726740),(856,102815075917977),(857,3186983),(860,3350823),(861,3187043),(862,3186987),(865,3187015),(866,15906513068),(867,486445940266885152),(868,100067236364351),(869,3468267135425726169102),(871,1035928531555958934),(875,28413151371721600143843357),(876,932333094467453073),(877,1801471740409708595),(878,1382641371768242182),(879,14295900304),(880,3449143),(881,1058466322848465038),(883,3468267139824309649430),(887,3350841),(888,3383659),(889,21140062270),(890,30226244894692669781499910),(891,15975159617400802197542),(893,28412671625756449282711574),(898,16443482301),(899,12323339323644752551950),(900,13097638698481107927106),(901,14942313105852063088706),(902,94905289007684416478355482),(903,414379549531914254),(904,27808651491856696322809878),(905,15052993570294320398402),(906,94905288935628472513347613),(909,4237642504136466479389822913818292476390613026),(910,262473514573395310948597170186),(913,20106703344301110340738612848971055138),(914,1612380482799722594),(915,1035946675645563080),(916,86322065391674),(917,87421711761561),(919,13318999609771288756258),(922,126457998663854),(923,1053945129088696474),(924,87971601784974),(925,4612167960768430080062),(926,2842911),(928,3514715),(930,2515266406971510306941989988876316),(932,128657021952174),(937,86441110967250403264249873),(938,4612167955269932269616),(940,133605831188693),(943,4612095889978104741919),(944,3468384246060279922702),(945,1058466873409683661),(946,36574286156393677350109216),(947,129207382008015),(950,133602609111139),(951,13651153631026661179442),(952,3416427),(953,36390740160449585979688762501423775776),(954,3481963),(957,1058448728514674830),(958,101167352037527),(960,8412701700842472407194),(961,134156727763095),(962,133606166618262),(963,133602609111123),(964,4464598506277735440401),(965,101717040799896),(966,309521584107551004197323767858),(967,3416435),(968,3468267142023601340458),(970,8634116677870720508108),(973,113812742193233),(974,133603012305055),(977,12550668447),(978,120960976576539),(979,16309076118),(981,14094090329),(982,3468267126628559306774),(987,14020088512500852293692),(988,986391134476787871),(989,4464634540025644253246),(990,16443408569),(991,846779545021571226),(992,28723363902),(993,100949106390483070995275783),(1143,133605361385670),(1144,1504246261309063238),(1145,183623744045126),(1146,196819561537603),(1147,196819561537571),(1148,125359158403281),(1149,113813011112078),(1150,91276186993368266130579473),(1151,3383655),(1152,3383583),(1153,2941231),(1154,126454038577241),(1155,1035911485299957849),(1156,103366643826839),(1157,767575416430541658444316205106),(1158,932357836364963985),(1159,103366643826715),(1160,3449209),(1161,119311240405144),(1162,12349530278),(1163,125358889861273),(1164,36574286111356581564579872),(1165,63170838709404949778464800),(1166,36574286111354382004453408),(1167,1693419988130259032),(1168,8486484160886587252763),(1169,26599319789814406535397398),(1170,106691171848117653227094030),(1171,23287545918),(1172,19261014078),(1173,3468267126628559273998),(1174,27716730942),(1175,8486331036855090659496),(1176,3088695),(1177,1058470171944501402),(1178,3468402267056396288026),(1179,102816283861146),(1180,23690199102),(1181,423386748853665824),(1182,36573843430029008950460454),(1183,16309305499),(1184,3383611),(1185,126453501706321),(1186,86871082934302),(1187,2028448957264014187371642338213922),(1188,4464634535077439062072),(1189,3481959),(1190,34760565381074805980643366),(1191,247613398103517356855681695750),(1192,1058466873409683663),(1193,8966176092744169619654),(1194,4464634540575399854136),(1195,133605428519114),(1196,1026940026280878283),(1197,8412692695292820635790),(1198,309517351944683000478742749198),(1199,1612355193965133894),(1200,4464575988281746374704),(1201,1026937277300465809),(1202,133603012305049),(1203,1040456872140914830),(1204,3449203),(1205,91277699689437103546294314),(1206,1094477526137757846),(1207,134156727894235),(1208,1094478076094898346),(1209,2482463),(1210,10738720910),(1211,133603280773279),(1212,32644945142697761582694417),(1213,101167351095319),(1214,1585318751786704913),(1215,86441553689123015767613454),(1216,1040455772629549230),(1217,91277847263391892245962766),(1218,55501394696090505583584128617675096094),(1219,6936818041063988248606),(1220,127008761307302),(1221,133605831123094),(1222,63145348290970495287153816260730904605),(1223,14020088512500382261301),(1224,1657391190573965353),(1225,14027399318),(1226,126457931743382),(1227,91579599102934788543299598),(1228,1288059732078305294),(1229,27505977315097469023133722),(1230,3383667),(1231,1292584776276508704),(1232,1657393389530382384),(1233,1044962122311065775),(1234,783714856519188508),(1235,932341340871843994),(1236,8486484158686758821927),(1237,6715425585332479049791),(1238,122407096840658888262115334),(1239,1855549573910167608),(1240,12987070829527897997341),(1241,5973205051),(1242,3514721),(1243,3039601),(1244,11585361456711785209882),(1245,127007553347786),(1246,28186492990),(1247,56826228947475102713512088),(1248,1504253957890457614),(1249,14315123807345938333762),(1250,93695994050526330485137446),(1251,1040432681274695830),(1252,1612398074918617126),(1253,10588710352276196474902),(1254,282280554242613596177798856738),(1255,3547439),(1256,98967590600828),(1257,16616688732438838669006218255830958086),(1258,3652689537967054733318),(1259,932341340804694166),(1260,36574286102342783025283097),(1261,3416445),(1262,6862832853051513225232),(1263,1693419988129865753),(1264,423388947876921376),(1265,86869271273502),(1266,1711471770639171692),(1267,119308287082633),(1268,1053944579131490446),(1269,837765196256469035),(1270,100065759404086),(1271,1058470169796755610),(1272,118761349890119),(1273,5829855740959857762334),(1274,16443449524),(1275,1062978719844098255),(1276,13208332681418425950255),(1277,3121467),(1278,1711436585663037469),(1279,1589837195895308344),(1280,15369625702),(1281,202317119217681),(1282,1089968428347703312),(1283,1026940026213752974),(1284,986391134678106271),(1285,1058448728581857422),(1286,202317119225873),(1287,981886985562701887),(1288,127558852665510),(1289,120410617757855),(1290,599210737339797347705049825305),(1291,14698496187),(1292,990912325216346257),(1293,1026936177453219993),(1294,120407261962393),(1295,120960977617083),(1296,13060772240176380764199),(1297,102266258841655),(1298,103915594293390),(1299,94904919870141509616984090),(1300,100066296061983),(1301,63474139913321547382792206),(1302,10067058759),(1303,12416393279),(1304,102266796490815),(1305,4206308054953573843016),(1306,927808051544481870),(1307,87421577265242),(1308,202322018664528),(1309,1711436585058926652),(1310,133605361270938),(1311,3449191),(1312,127007486197902),(1313,1026942225639637192),(1314,932354534876692510),(1315,936862535503962271),(1316,13872514559911175979064),(1317,14094508182),(1318,120410617782426),(1319,1094498966547349654),(1320,1026942225236975816),(1321,1914089222441615402),(1322,810742502202261534),(1323,10551947470165694996502),(1324,1094477526070509718),(1325,102815948423322),(1326,1558314196654440474),(1327,3023201),(1328,133605361385622),(1329,129207784677578),(1330,1094498968963555482),(1331,1058466322915647686),(1332,102816485294234),(1333,232760535631337505000222089233),(1334,1292584776276574240),(1335,1094498968359362743),(1336,133056142303399),(1337,101167352160406),(1338,851272699154243614),(1339,37783396492988639521259576),(1340,423388948413792288),(1341,103366643826845),(1342,32342234076958386819817534),(1343,562999986703908926),(1344,247615514018881117783834509318),(1345,8634067138824709456076),(1346,232749654376493142173167067150),(1347,129207784538314),(1348,1630371791766306890),(1349,109412682498185),(1350,32039412254177977467748358),(1351,8966176092744169717970),(1352,86441664356061815668711446),(1353,36573806496004065898790937),(1354,127007687565462),(1355,3246987288378746650656),(1356,3394610785512663023642),(1357,562999987106463776),(1358,113810125037713),(1359,202317388111945),(1360,14497136663),(1361,133604757151925),(1362,56826413414915290053197854),(1363,202317388120143),(1364,12986931214640310984736),(1365,12987052815129656950809),(1366,517249969341432039186687935647780430217282),(1367,28413114347620815381717014),(1368,27918057534),(1369,4612109405175033364509),(1370,1058470171944542317),(1371,1630361895557636173),(1372,4612208494814343708732),(1373,25569247294),(1374,4612208495364099768382),(1375,134156727812306),(1376,1855551773738893372),(1377,126457662890134),(1378,14497235123),(1379,134156727763127),(1380,120960977617075),(1381,133605831123154),(1382,28454928446),(1383,133605428519128),(1384,3984965145965730922576),(1385,486445939662864454),(1386,15975159621249294188566),(1387,309517956149306867213540851746),(1388,100617260703910),(1389,3468267142023601274906),(1390,1058472916629209118),(1391,12765709898993713274909),(1392,133605830893746),(1393,102815008735374),(1394,1657393389530579023),(1395,16309223607),(1396,127008090243279),(1397,85772108242972),(1398,8707921672962785788108),(1399,3468267142023601340442),(1400,108207347141476079723135022),(1401,1058470171944542412),(1402,14496743507),(1403,4612167960768295927887),(1404,1765467133854670854),(1405,810743601982406702),(1406,827042477460491789297842208840),(1407,423388948413931582),(1408,118761349963929),(1409,14020088512500382531669),(1410,14020088512500852416604),(1411,1715923141249400864),(1412,13873608934620693921833),(1413,127008761258150),(1414,1094504467595583690),(1415,1666456664482406450),(1416,12766097243746845032539),(1417,58654720914826119164804594852671324194),(1418,133605831155925),(1419,114861530230041754171211821),(1420,37783211930971210739318816),(1421,113643639274789055085912152),(1422,63144374267366975972841018894749884426),(1423,16443318452),(1424,222108463186019),(1425,14765744330),(1426,120960977617053),(1427,133605428519069),(1428,16443408573),(1429,73450951463264434129682638),(1430,232760535631260920716745457686),(1431,101167351947414),(1432,6369280803736156874078513518837819),(1433,129205167038618),(1434,1657393389329055821),(1435,4612208487667383910460),(1436,14496194583),(1437,916142128071780891859564265587),(1438,120960977158219),(1439,1094477526137757862),(1440,123315045737121698873409602),(1441,1026942225773822109),(1442,133604757094517),(1443,8560329705972183711912),(1444,100616455323807),(1445,14765744285),(1446,12617998506),(1447,2028384577127457100133599765872650),(1448,4280162592940142247998),(1449,127006881423459),(1450,2332724719933924086383570313297926),(1451,8966176069101918019757),(1452,133605831172274),(1453,309521583849251543470790049826),(1454,8634098642579275219111),(1455,1094503917638443174),(1456,1099011912359174322),(1457,282282369181081207639739269186),(1458,73450729886136926427529384),(1459,856682920336854876226505072655),(1460,13097638680886774136866),(1461,282282369181081190045405478946),(1462,127558852821199),(1463,1860043827621675046),(1464,932333094467485841),(1465,1058466323519676623),(1466,309521584070553923360387235865),(1467,10469744731),(1468,133605361270971),(1469,1026942225639629000),(1470,1585318752055173137),(1471,3984920106667969085457),(1472,8412701696994047139994),(1473,13651153627726985224245),(1474,15503917263),(1475,1040456873416532166),(1476,133603213525146),(1477,851280396406726710),(1478,119856968712281),(1479,1504253957890424846),(1480,127008090218647),(1481,15503843483),(1482,194070782279728),(1483,1657391190238691376),(1484,133603280773274),(1485,972865490711117960),(1486,100616052662426),(1487,116011094728858),(1488,102260554547225),(1489,37783211930969009836785693),(1490,309521584144417456451582492706),(1491,1693419986250702873),(1492,202318260281392),(1493,104575551798932480008347677),(1494,12214329403),(1495,423386747645460497),(1496,986402128183607439),(1497,1058448728716075162),(1498,96218408689806),(1499,100061799997494),(1500,14020088505352482938909),(1501,819754100107386934),(1503,986391685037899933),(1504,783712107270357025),(1505,3357703783264471457818),(1506,1058449279075868826),(1507,1094503917571219669),(1508,1035927981598785678),(1509,1044962122311000233),(1510,12214255646),(1511,1053929182612791326),(1512,837755302798901281),(1513,990895282853224588),(1514,114852565094403134571905113),(1515,1040428282691272873),(1516,1053944579802652841),(1517,101716369547318),(1518,86441553689108172293513230),(1519,1657391190574424112),(1520,711654505246343185),(1521,4464575988280135458833),(1522,69519654779405142975774766),(1523,837755298839748666),(1524,6863008549519725232191),(1525,4612095894377493430298),(1526,10738720925),(1527,133606099501206),(1528,96218006151313),(1529,11745353873),(1530,981884786002575423),(1531,14631010397),(1532,1089984367642452046),(1533,1089950282781990928),(1534,36574286102347181608861728),(1535,65289410570967669760229521),(1536,103366643630231),(1537,8486321992267675230262),(1538,53199082463666751791022216),(1539,3948013103325701980174),(1540,819750799357239312),(1541,8043492043707663343646),(1542,104576031423286146071388186),(1543,990912328639144093),(1544,13355929156955920621615),(1545,981871588574732318),(1546,1053910488633172043),(1547,226506643931216),(1548,14496784534),(1549,118759605330073),(1550,118759605330079),(1551,86867391528985),(1552,86871619870750),(1553,115459191160925),(1554,109412682432649),(1555,65288783417701809146478736),(1556,34714856905844612331022797821853104417038557175842),(1557,113261912137782),(1558,7600878243190485016591),(1559,16617053857906804222925970538349322246)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2572115,get4 s2572115 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2572115 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c8a012c4890049 0x2c5f247238af6 0x25fe1cc897e977b 0xfda4e0c5451381) (w 0xb8c5b043f78a8a 0x1d862a2876096c3 0x29f257fc54515fd 0x13bc0124a7d8a92)) (q (w 0x46e0dc811a804b 0x2f9632a867900e1 0x78a618c1a11045 0x147428a4c33911a) (w 0x30de2b3858c986b 0x1a121fec42707f9 0x12043f246858c92 0x12044094c39916e))) (q (q (w 0xdec3424c3b8f8e 0xd140f14c3d9366 0x16145764c3f8692 0x2652620c581079a) (w 0x31161968c43816a 0xd1457d4c47808e 0x19245d14afb8692 0x31264ed8a3a9747)) (q (w 0x2cba625c1371739 0x2c2c2da4c4d808e 0xb842ba4b0b8b32 0x2c2c2c08c3f0492) (w 0x2eb419783310692 0x313e5d680f10536 0x15c41248c3f1229 0x181a628c29b0b02)))) (q (q (q (w 0x31441708331015e 0x20fa198cbad189e 0x1e5c37885bd0ba6 0x110441c85a10c6e) (w 0x26cc1cc883d106e 0x313c12480470666 0xcc6198829b0462 0x23540398be30fb5)) (q (w 0x30fc52a87fb1192 0x28bc1a483450662 0x2eb41cc86490666 0x2eb448a829f189e) (w 0x1a9c37483428663 0x20e4124827e8883 0x201c2e98a75009a 0x15843e481ab107e))) (q (q (w 0x11fc2f485d112fa 0x1e7c34389b30c92 0x20f42d087a1136a 0x28bc3f481ff106e) (w 0xcc40fc834514aa 0x20e213fc399175a 0x20fc14e85d30492 0x19244be87c900ee)) (q (w 0x1a1c2f483991366 0x1fa43d089b50f3e 0x7e41a28a55145e 0x168431b827f105e) (w 0x2eb419881ff106e 0x1e7e1cc883d1366 0x1dc14e826f0139 0x1e7c23b897d0f92))))) (q (q (q (q (w 0x1fa452a827f105e 0x7e43248a2f068a 0x26cc31b87a1136a 0x7fc41b883d0b42) (w 0x9fe1cc8bad0662 0x18542b683e90e11 0x199418885591476 0x201c29986470bb2)) (q (w 0xec41ba8a75107e 0x26d42c6858f04fe 0x1e643d088ff13b6 0x26cc32486370f2e) (w 0x20cc41681f903ca 0x7fc41b883d0b42 0x9fe1cc8bad0662 0x274188c44b00ad))) (q (q (w 0x1f2403b8a2508e2 0x11dc23f848b105e 0x84c1798b688ccb 0x16342f786450ada) (w 0x176c47f868713b6 0x1d443a682cb0ba6 0x19942ac8ad10e96 0x29d441f88070a66)) (q (w 0x9fc19983b106ea 0x20cc41e88370b42 0x26cc1cc8649104a 0xcc40ff81f903ca) (w 0xbcc5b5427f975a 0x1d3c488891f1626 0x23842d088ec8ccb 0x3b45978b9c8e13)))) (q (q (q (w 0x11c13f8bad0f33 0x11c3cc427f84fe 0x3b462681988f3f 0x311a589cbad00f2) (w 0x2eb419881ff01e6 0x2e9441f4b139626 0x17bc31b83d30426 0x23fc343891102aa)) (q (w 0x1b1c3a587510e9e 0x26cc32485610eca 0x2094416819b03ca 0x7fc41b883d0b42) (w 0x9fc23f8bad0662 0x2c4c41783991626 0x1dc2394b2f8732 0x14fc5b4c4770f92))) (q (q (w 0x1e841e889b50ac2 0xe643248637127a 0x24f62d0819b1366 0x158429f83d116d1) (w 0x1e8447f89b502aa 0x26cc1cc86490f2e 0x1d2c3328b6e96d3 0x30f42ae85d30bb6)) (q (w 0x26cc324837b0a66 0x25142f74b6b8b42 0x1d443f486870386 0x2dac2ae8ba70426) (w 0x26cc3248b690a66 0x20cc412882d0336 0x2da649e85a10732 0xaac2e9863b0cc9)))))) (q (q (q (q (q (w 0x1a1c2c685ef0bd2 0x1d943a5875111fe 0x1fa4245897d0682 0x201c0e081bf0f92) (w 0x66c4d9864916d2 0xe644198825105a 0x9fc0f2883f0b42 0xcc40ff8837107a)) (q (w 0x2cbc1cc8b13175a 0x20f441b8b2f127a 0x7940ff827f1626 0x9fe5d683990662) (w 0x1f3403a80ed032d 0x66c23f848b10ba 0x26cc324855d0ab2 0x9fc1a980c3175a))) (q (q (w 0x286442f40ed872e 0x147429985231016 0x4ec07381928663 0x202c42f8bbd036a) (w 0x3b429985230662 0x168431b87a1136a 0x30c5d689b30b12 0xe5c13f886b06a6)) (q (w 0x6d409d8b9c81cf 0x14cc291880b10be 0xc940da83b08663 0xdec2cc86011016) (w 0x21a4323856f06ea 0x16ac304860b174a 0x18dc31a859f0b5a 0x1d343a789db1222)))) (q (q (q (w 0x216c42089b301da 0xcc4073886510d6 0x2eb413f83530186 0x2e9c20947a1872e) (w 0x1d3c37889110b7a 0x1d404e493d8e96 0x11dc23f804d10ba 0x24f44be85590f9a)) (q (w 0xec45178afb0fda 0x263c1ba835506f2 0x26cc3248b051476 0x21ac4308841175a) (w 0x30c0da83970ba6 0x25d21aac35304fe 0x21743e68a1980ea 0x26d42ac847f0916))) (q (q (w 0x19240da83550f66 0xd4c06183311366 0xd561cb8bad04fe 0x66c5e08a2f0f31) (w 0x174c1aa880b187a 0xd4c06187a110ce 0x2eb413f839701ce 0x3fc043815c81cf)) (q (w 0x9fc073886c810f 0x93c2e540e7872e 0xf5c35a81f282bb 0x2dac353802503e7) (w 0xcfc5d185db174a 0x1f341bd8c3d0682 0x6e40dd880b0fda 0x26cc324819b036a))))) (q (q (q (q (w 0x216c4308841072a 0xd4c06180e710da 0xe5c13f886b0b42 0x2bc40f9858c86ab) (w 0x26cc5d286650d4e 0x216c4308841072a 0x23fc2ed886b0b42 0x276c32282f30e96)) (q (w 0xdd42e980ed0e9a 0xcc443283550762 0xd4c061886d0666 0x39c1cb8bad04fe) (w 0x16345d48b6283e7 0x18540f9820d0426 0x1a1c4ed87b70c8a 0x1d2c3a8874d11fe))) (q (q (w 0x21842ec85d301da 0x30c436833110b6 0x21ac2d08bad06a6 0x21941aa83b106ea) (w 0x39c199827f072e 0x58c13c805681db 0x11c40ca809d0896 0x122c42e87cd00ea)) (q (w 0x3b4568847708fe 0x21942d083550762 0xcc443589b30c92 0x30c43680e70666) (w 0xe5c5d6827f06a6 0x1d40dd897480af 0x122c42e87cd01db 0xf4401241f388fe)))) (q (q (q (w 0x1ba44a982af0686 0x1a9c43483e70da6 0x84c179860b174a 0x176c43385ef0c62) (w 0x218c1ca8ad10ba6 0x21ac42d88611082 0x1d3c48887510d0e 0xcc402b81f30ab2)) (q (w 0x39c3248bad10da 0x9fc1cb83530186 0x26941d840259366 0x18ac322837506f6) (w 0x15643a689db004a 0xccc436833103e6 0x9fc061886b01ce 0x26cc1cb83530c92))) (q (q (w 0x17c0474025975a 0x39e39785b080af 0x30c1d583af0f31 0x30e0128bad06a6) (w 0xac452a834514e5 0xe6401280c3056a 0x7ce5d680f1175a 0x9fe2e584490bc1)) (q (w 0xcc646e85a111d1 0xd5646d85a111c9 0xe5615882b503c5 0x244a1cbc8d503c5) (w 0x65a1ccc4dd0dbe 0xeac1d7832f052a 0x7cc0618025175a 0x960f98bad01e6))))))) (q (q (q (q (q (q (w 0x30e3228ba50c8d 0x2d320f9c4150b81 0x13c45fe4295849a 0x774128865a875f) (w 0x18ae1a0894687af 0x2b8232dc0eb0659 0x7f42b8466585be 0x70440346df8c42)) (q (w 0x1cbe5a28bfc8dd3 0x1d3e278853317f9 0x23623d0c581187d 0x236646a88d10c16) (w 0x16040f1494783c6 0xb4616881e292a7 0x26963f084831165 0x16842fb89b70bd5))) (q (q (w 0x9645a749b38ace 0x1aa437f8380936f 0x201c1ce880c8dff 0x1f246108b7e94e7) (w 0x6fc0e0819b0c92 0x2202568ca310192 0xe743e787ef0f12 0x29cc0e081bf15a2)) (q (w 0x192412f85db06fe 0x303a3c4ca310192 0x148c43a8141173e 0x66c324855f0a3a) (w 0x2b4624583750192 0x2c141f3861301cd 0x14745a187730bf2 0x146c28b887f0926)))) (q (q (q (w 0x17a420682ad147a 0x21f42e985bf1342 0xdbc118824d0582 0x3240cd814106e2) (w 0x122c43c88771086 0xab417b86fe81cf 0x942e989a10c82 0x184c14a887c8c27)) (q (w 0x1b2407388750a46 0x122c43b884306ea 0x1a1c3a5899d0de2 0x2b443a689db0ea2) (w 0x29cc06481c10f9e 0x20e23b9ca310f12 0x1a1c4ed8613052a 0x19242af87510e9a))) (q (q (w 0x1e241ba819b0d92 0x1f242458833104a 0x29cc0e08773073a 0x5c2309ca310192) (w 0x91c28b8055014e 0x20c40a0837106de 0xe74309851d0a46 0x1b2453981c10ee6)) (q (w 0x184e1ba8a310192 0x1dce418839d10e9 0x2202309c5330c25 0x2b4643f87898c16) (w 0xe74578c9e31075 0xe744174ad195a2 0xe7443d4afb90e6 0x16843194b13906e))))) (q (q (q (q (w 0x2b445b08a30965f 0x1fa2568c3750c12 0x26d4488811b13be 0x2b4432087b30f5e) (w 0x28c40648649107a 0x19023d7c8290c26 0x184c3a689db15a2 0x1f3c0e189ec95a3)) (q (w 0x2b442ae855f0916 0x66c32487af073a 0x184e3098a310192 0x1ebe41c839d10f9) (w 0xdd430985d3052a 0x28c2309c6c91462 0x168430d49ed969a 0xbe426083b307da))) (q (q (w 0x5642c8858d0c8a 0x12d434c894b0f52 0x47428487430e7e 0x2c4c2b985f11712) (w 0xa6c5eb852903ca 0xe241d289ab14e6 0x1dcc4f68387070a 0x3240cd8649084e)) (q (w 0xc7c20685d90c26 0x174412685cb0aca 0x1b242e987af1462 0x5244cd877285f3) (w 0x2f5c2b98b89023a 0xe241d289ab14e6 0x3240cd8387070a 0xc7c206824d0b96)))) (q (q (q (w 0x2d3457d86c91462 0x174c3d7824d05f2 0xbe651886c90ba2 0x28c41d2c3a90191) (w 0x197a30dca31169a 0x16743e7473f823e 0x103457d84770916 0x26d42df83f70abe)) (q (w 0x28ec3d487b30de2 0x184c064819b0c92 0x9343d7823105f2 0x1d0e3648a310c36) (w 0x1ea43788b3d0b7d 0x267434380e69337 0x1d2c3a882ab0de2 0x266c21f856116fe))) (q (q (w 0x5043e787ef0916 0x1dcc1c481c1037e 0x1474299852314e6 0x3240cd86490e86) (w 0x9343d7823105f2 0x39e3648a310c36 0x145a21fc0d70cbd 0x192408d47438282)) (q (w 0x39c1ce8a310192 0x11dc2ce8afa9337 0x1b24324855f07ee 0x167651880c90336) (w 0x16743e4848b0abd 0x1ea437885bf081a 0x3240cd86491476 0x1ebc11882f90c26)))))) (q (q (q (q (q (w 0x1b24518861b049a 0x14fa2cec0e7073a 0x19240e087c91842 0xe7451880c90336) (w 0x16724f6c0f501ce 0x16764f68a730a66 0x14cc3b9874314e5 0x28ec206851d0a46)) (q (w 0x1d3437889db0b7e 0xbe4309859d0e96 0x186c12687af0462 0x312217cc6c91462) (w 0x266c539874d0a66 0xe7417c87e9037e 0x186c12687af01ce 0x28c436480c90c26))) (q (q (w 0xbe63248b7c81cf 0x944158a2f01c5 0xb422cec7e901ce 0x184e1b98371071a) (w 0x186e15d82bd05a1 0xcb23b9c2cb0ab9 0x29541a487af81e2 0x266e16e8385070e)) (q (w 0x27b6012882b01ce 0x20f450a84f10e5d 0x6ac073832d0666 0x4f405980ab100e) (w 0x39c16e859d06de 0x16764f680251056 0x2954397c3871699 0x27b6012882b068a)))) (q (q (q (w 0x185c2ce86611681 0x2e9c2d5883f0c2a 0x209441686350c6e 0x9543f483331066) (w 0x2856517883d1842 0x10344188743100d 0x16fc28e85230a66 0x20ac41f85d30b3a)) (q (w 0x28543cb86f1004a 0x27b4118824b1072 0x94415834514aa 0x27b63248aaa8b3b) (w 0x137427183ff1485 0x16761a4859c942b 0x20ac2ce83ad0191 0x39c41f459d804a))) (q (q (w 0x2aae16e87ae945f 0x28bc16e859d0f5d 0x172a2cec0251056 0x1f22568c27f04ee) (w 0x103428d4afb8552 0x2d062498c349627 0xcb419781fd05a1 0x2aee55d87b685a3)) (q (w 0x1e1e28387870c89 0x1f0449687410f52 0x2d860058aba968b 0x2f5a5b1cabb1079) (w 0x185c0ea4b69856a 0x1e5c3d48c2896d7 0x2094416892d0e96 0x30a5b7c59d1066))))) (q (q (q (q (w 0x2dbc276892d0f52 0x29541048825105a 0x20f44148387070a 0x20fc1c488070a66) (w 0x2c4cd859d06ea 0x20ec11688388187 0x2dbe1268b689337 0x1fc25bec2c90639)) (q (w 0x78a5cec0250192 0x1d243014b9f8ff6 0x2e9e46681e29747 0xd245d4c9530c41) (w 0x2ef645681e2975b 0x2f0645781ef10e5 0x2ff600f802510b1 0x25fc614c1211029))) (q (q (w 0x159c45e4c35830a 0x941cd886e987b 0x30a60968c28987f 0x311e0f282310535) (w 0x3126437823b10f9 0x2c40084f114f1 0x6b40d587c4989b 0x271601289c4989f)) (q (w 0x3146093812d100d 0x1ff2629c123101d 0x78a62ac1ef01b2 0x10342df4c579192) (w 0x1bde37b864a98b3 0x249227ac4a509e9 0x2e262dc3f700de 0x9456640b98a9a)))) (q (q (q (w 0x2bbe0128aee98bb 0xd741af803d0485 0x63c1964c5f804a 0x2b40c74c6185c2) (w 0x318e22b85e0831f 0x15fc10682f303a9 0x195e037865698cb 0x14ea633c4cd0c45)) (q (w 0x31a60b68169009e 0x3042635c39f0b39 0xc9414d4c6d8ba6 0x3244434c6f86da) (w 0xb7c3014c71804a 0x31d605a8ac498e7 0x1c2a63bc1e51615 0x121459a4c798a56))) (q (q (w 0x31661188c58966b 0x31ee03b829d08e2 0x1c4a63ec0390489 0xa3263fc52f0a56) (w 0x25b263ec28918fa 0x29be3328a6f015e 0x31e2554c4ed1551 0x1d6c2b54c798a5e)) (q (w 0x182c30b84129903 0xa2c00881f69907 0xb5c1b741f78512 0x3202643c13d190b) (w 0x540fa4c8998f2 0x16641108b0a9917 0x2f565ea85588443 0xae463d4c8d98f2)))))))) (q (q (q (q (q (q (q (w 0xcec19b866098f7 0x324663c8640991f 0x8ac3bec77d138d 0x268e4d181ff1616) (w 0x19d231dc63b0bd5 0x1acc0fb4675826e 0x12ac50f46b38cb2 0x19b63368796938f)) (q (w 0x16f2649c3750761 0x148c2af4c958eea 0x326632f8c7e992f 0x326e32f871907b9) (w 0x2c0a64ecc8f0e25 0x2cd4243870b18f2 0x2c0e3d4877f0bd2 0x2c0c2f385ab1919))) (q (q (w 0x263c0ea4b038f52 0x1bc44da87a91606 0xa942e98c6d0eee 0x32361d48b4c9607) (w 0x317264fc1290c99 0x1422650c5d3192a 0x1e1a651c6470b72 0x7523c3c9db010a)) (q (w 0x122c64b4ca598f2 0x329e06e864c992f 0x130400783ef129d 0x157c322843b006a) (w 0x5640c281830aba 0x98c4da87a902b6 0xd7c37c89410d2e 0x941bd81210a66)))) (q (q (q (w 0x148c59640358a8e 0x5662a38025025a 0x17b20adc5251755 0x94513443b8916) (w 0x151e49487528983 0x1a5e012852513c1 0x1be619d81e70635 0x1d4e147817d0645)) (q (w 0x1db6608876d0c85 0x7b40f38c9f0cb1 0xd74133875306f2 0x19ac35189cf06ca) (w 0x274a133c0250c96 0x8cc11c81ed03ce 0x250627685589253 0x1e46012823b0f21))) (q (q (w 0x15a2513c2a71749 0x17da596c6590d76 0x1d6c0ea85690c1e 0x1ac033865c9953) (w 0x25ce4b9828a9957 0x26e4291812d0f0d 0x17323c3c025025a 0xd724dcc26b04ee)) (q (w 0x11f422f4cad8476 0x1c84389841f07a6 0x1df60ff877c88bf 0x25fa657c5671941) (w 0x944964cb180de 0x32d60fc89149967 0x61c0f280d5065d 0x182c4114cb7851e))))) (q (q (q (q (w 0x1b741674cb9903e 0x23b429188c2859f 0x195434a81348dbb 0xa1414f801e826b) (w 0xa16151805903ca 0x11ba167c1c9059d 0x148c3224cbb87a2 0x122c23f87d4997b)) (q (w 0x28bc1ce8882997f 0xb2c17c4a2f81ce 0x12044544cc18a66 0x15742b085231987) (w 0x2cde2918b36998b 0x61a616cc2d1051 0x7bc3654cc780de 0x10c40358c2e8d97))) (q (q (w 0x141c2848bdd095e 0x29e404283ef0d4a 0x149455889e10c96 0x156c4684c2f8246) (w 0x332e46881e29993 0x2e5623f8b9507ed 0x33363f285230fad 0x137a609cc13107d)) (q (w 0x14b438944df87ca 0xb04577452d8a62 0x333e0fe89148a63 0x33462bf857b0c61) (w 0x2f72669c2c10cb5 0x10c42844cd584c6 0x148455889e1010a 0x336654d888299af)))) (q (q (q (w 0x239266dc12d10dd 0xd8c63f49eb93d6 0x240e481828e99bb 0x196a06fc68901bd) (w 0x1bda1a3c34705aa 0x2d6c2f746898462 0x33862ca857099bf 0x442671c2c915dd)) (q (w 0x1a540984ce58056 0x11f44a041318caa 0x14245aa85068d2b 0x132c26981129283) (w 0x33a616c836e99cf 0xe361c6838b14a9 0x22fa675c5d31161 0xe0a676c8e70a46))) (q (q (w 0x147428c4cef94ba 0xb0464786e68a33 0x4ac20c850a99e3 0x33d60d0880e99e7) (w 0x30d267bc1ef186d 0x20c440a806f0342 0x225267cc8891152 0x2f7267dc88f165e)) (q (w 0x1f1a4cfc525133e 0x1c3267ec1a1034e 0x23b4410883d0242 0x2f7467c4cff912a) (w 0x340e0d387d09a03 0x20fa618cc31107d 0x1f22682c89712fe 0x20aa5f0ccfd17c2)))))) (q (q (q (q (q (w 0x20fa67ec88700de 0x2ff2683c82b0936 0x1b240dc80c9187e 0x342e2c281e29a13) (w 0x203a686c1a11521 0x30d661a8d019a02 0x3042687c1a70fb5 0x32c43f44c118ace)) (q (w 0x34463fa87f70fe2 0x6943e282bb173d 0x6843f34d13834e 0x6ac4034d15834a) (w 0x22d268bcd150fd2 0x30d268cc7f509e2 0x32c43eb4c3598d6 0x7141e14d1b8fa2))) (q (q (w 0xaa42f7828d0b5a 0x230c09688948787 0x347e45d81e29a3b 0x34646888cb11741) (w 0x13c43e24d11971a 0x157c68c84810fc6 0x19fc07b4d218aba 0x6bc3e340f78d4a)) (q (w 0x23b2627cc4f0fce 0x3402691c80509e2 0x1fc2680c82b19fa 0x14cc4104ba19742) (w 0x204c29988b69a4b 0x15742918c389a4f 0x148c6914d298ac2 0x34944764d2b9a42)))) (q (q (q (w 0x34a66958d289a4b 0x4740a081851061 0x22544d68b6a9a57 0x25fc06b8845110a) (w 0x2dae2bf8187030a 0x15742af847f1a31 0x69c0d787e89a5b 0x1f240d287c49a5f)) (q (w 0x1943eb4d319a5e 0xaa41464d339152 0x22da699c7d71a66 0xc945854d3599d6) (w 0x34e62918afe9a6f 0x34ee3fa81ab1025 0x22ba69ec5231009 0x1fd445a87d517c6))) (q (q (w 0x148c5368a569a7f 0x19c0358c9894db 0x211c455892b090e 0xaec1d84d419132) (w 0x332a6a2c1c11a87 0x178c3184d47871e 0x35264de8911157a 0x29b64438a6d1151)) (q (w 0x29ba30ec4bd0c39 0xe1c5ab4a6f8ade 0x353630d892e9a97 0x2d626a7cccf0ae5) (w 0x2c2c547898b0652 0x3546252855b0ade 0x1c9a6a9c2e10f5d 0x13ea6aac3c9099a))))) (q (q (q (q (w 0x35543de4b15962a 0x180c19389949aab 0x355625283279aaa 0x1ef41e584d11505) (w 0x356623f893a9aaf 0x2b1a6aacd511aa9 0x354c2528d551aae 0x355e056832e9aab)) (q (w 0x26526adc349199d 0x35542528d5b01e2 0x122c154849a9aab 0x355c497449b80c2) (w 0x13243de4d5b8406 0x12946a88d5b158e 0x35460788a94958f 0xbfc4c580ad16b1))) (q (q (w 0x2b1c6a8898b8ae2 0x13243134ac7894a 0xd246a8898b18c2 0x35542528ac703b2) (w 0x295c67c44c98502 0x262e3ab86a51a02 0x274461985230e21 0x262c69647119a3e)) (q (w 0x346a4c5cc6b17ee 0x273c352828d0552 0x32fc69f85610eae 0x33e2563cc6b08d6) (w 0x1a9425a8c3516ce 0x262c69687570e96 0x1c425b3cc6b17ee 0x347c5de8ba7082a)))) (q (q (q (w 0x23145c68cc48e23 0x30d66908d29199a 0x148c09684f11531 0x347c4e88c33072e) (w 0x34144624cc5834a 0x11ac4928c3499f3 0x3464536492598d6 0xe3c3884a6d916e)) (q (w 0x195c15183b10722 0x79449281c114da 0x262c196832b01aa 0xcb430380d50ade) (w 0x1c461c88d448caf 0xcbc536c59509c5 0x262c38889249a03 0x34041f08b14924b))) (q (q (w 0x249406a84e309ba 0x156c32b82d503c6 0x1ef42668ae68caf 0x12a432b82e10c06) (w 0x195e0d284c901ea 0x223c44a8b6b0f75 0xa34563812d0426 0x34440c28cf91a66)) (q (w 0xcbc4e786a503ca 0x11ac61a80d50eae 0x33143888255124a 0x69407a8c6b16ce) (w 0x78c06a89249317 0x262c249855b132a 0x3d4140892f05aa 0x132632b81a50992))))))) (q (q (q (q (q (q (w 0x195c26484a9064d 0x13262668604864f 0xc9e19383491aa5 0x15742adc48b1999) (w 0x4b446246058ac2 0x325c3f14657912e 0x3d469184f1171a 0x262e5c384e0924b)) (q (w 0x2a541f18a010bfa 0x249430245fd8b12 0x8a420584e0958f 0x15bc36742298066) (w 0x2fdc53c4b15949e 0x2c543c2857096cf 0xa0407882e1149e 0x148c4444327864e))) (q (q (w 0x1e166768cad112e 0x1843eb812d0fa1 0x13ea527c1870306 0x1b7c56c4b158796) (w 0xd145d646df83b2 0xb7c6a587af15b3 0x29642ca87a696d7 0x18842b887a781e2)) (q (w 0x296616f8b6b07ae 0x2392193c281064e 0xd44104bad99fe 0x229442988d311da) (w 0x24e43024cc5912a 0x1d86037876099ff 0x34164598a77116d 0x262e1f18a011315)))) (q (q (q (w 0x344644b823b11cd 0x346e23f8d41116d 0x347e3a58c6b1259 0x347c2ae8d1b0ac1) (w 0x2e1c5c84d1b98d6 0x2e462c483e31402 0x32ba2efc4270bbd 0x23a446f88e513d6)) (q (w 0xf7268fc89511da 0x208438c8b4307ce 0x47409083630a2e 0x61423280d71186) (w 0x1a9402281871962 0x158420687570e96 0x694037847f0ec2 0xf7642988d5114a))) (q (q (w 0x299c461812d17d5 0x124c27084c51226 0xf7445a8a9507c6 0xf762c481a501ea) (w 0x61469680d719b9 0x114352874b030e 0x1bc23f84650e5a 0x13841e883e31a32)) (q (w 0x23b41ee84e509de 0x2254452885311a6 0x22da1eec1a501ea 0x22ac42388991932) (w 0x15742b0847f090e 0x8a404f43e79272 0x5725f5c3ad0756 0x704388809b18c6))))) (q (q (q (q (w 0x34042718c231516 0x2fac19680b50162 0x15742b08477197e 0x3d414080811272) (w 0x3c41ee84f1034a 0x5b45b3409b98d6 0x2a419683ad0746 0x9c429d8b93016a)) (q (w 0x1384262891314ce 0x13c404d8a9507c6 0x31ac0d280f507ba 0xe9c04f409b81e2) (w 0x308c54581c102da 0x2d405880a709c6 0x11dc65f8beb065a 0x27e2ae85610a3a))) (q (q (w 0x1a94147803d0309 0x20404f8757139e 0x346c06b83e700ce 0x31ac07881a501ea) (w 0x15d458581e50502 0x262a04fc3270136 0x53414740d78b12 0x27ac037847f07a2)) (q (w 0x13942788d1909c2 0x2c2c0f280d7013e 0x3d4140809b0aea 0x26e0788c6b064e) (w 0x5b204fcd591169 0x2c4053832f0746 0x2fdc0e086cf0406 0xa0453c851d19fe)))) (q (q (q (w 0x1cd456486ce829b 0x69453c851d029a 0xa0404d80f118d6 0x9c639a84dc829b) (w 0x3c404d814d09ca 0x174c608409b8502 0x1f7c3f087e50fa2 0x7041ba816c829b)) (q (w 0x308c13f8ac70f0a 0x29c39a824f0a2a 0x3c419682c10162 0x29e44da866b0a3a) (w 0x69463587c10c96 0xd246678d4f03ae 0xf7614083270136 0x347c1f3c24f04fd))) (q (q (w 0x353c66783dd09e2 0xa0404d81d70692 0x341445a409b864e 0x1cd62c1859687bb) (w 0x19ca3c2cd591779 0x1d5c3528185023a 0xf74037847f0ac2 0x3c433183330746)) (q (w 0x694193809b18d6 0x11b42e38b4c8ce7 0x131433189130746 0x35c54a84e10aea) (w 0x3d433980f107c6 0x247a193c09b064e 0x13163f1894317f6 0xc9c07882dd0d9d)))))) (q (q (q (q (q (w 0xf72193c09b0502 0x7041d8467388fe 0x3c416846cf8712 0x1c1c28b491383ae) (w 0x1a845c6872905ea 0x61c28e85231a4a 0x1bc691835318b6 0x129c5c6470788fe)) (q (w 0x1143a58d2d0a46 0x137427083d108ca 0x1bc23f870701aa 0x3d46358d231a32) (w 0x13c4272809b034a 0xf8c270409b864e 0x139404d80f10e0f 0x3c4138409b864e))) (q (q (w 0xc9c27282810136 0x9c649689ae8137 0x1bc67e812d1151 0xc9e63581870306) (w 0x137427183ff09f5 0x262e2d082709273 0x22544478be30fa1 0x27ae5f38888935f)) (q (w 0x3532545c1c102d9 0x31ac6ac4ac7857a 0x3222564c09b105e 0x1cec57f8ca10b56) (w 0x8b441c823b08fe 0x20cc4168c6b0b12 0x2d9e2f8883d107e 0x2bfc4968639182d)))) (q (q (q (w 0x2f9e23f85a10f76 0x20f45f38b67106d 0x26c635883f1056 0x2fae69b8ae096cf) (w 0x29d45ad8a390761 0x1dfc3cb8ccf0c62 0x24b4199833f0a56 0x20ec4f18a7715fe)) (q (w 0x20f45f3883716ce 0x2b240cd8d1708fe 0x209441680f518d6 0x307c04d882f107e) (w 0xde46414a398136 0x31b44c88a3b0c82 0x1d34378868713b6 0x174c2ae874b0ea2))) (q (q (w 0x2d9e2528d509593 0x8b441c8ac91826 0x20f441f8833104a 0xde40ea4ac98b12) (w 0x1ea463c8ad70c86 0xd0419f84870a56 0x29dc49d8a79125a 0x20cc412882d13c6)) (q (w 0x304641e84f1107e 0x2f7c63c82a503a9 0x18e4243877f0682 0x29e449682710c2e) (w 0x20dc2d087bb1276 0x31ac608883b1592 0x20fc4198825105a 0x7da564c83d09e2))))) (q (q (q (q (w 0x1d7435c8661054a 0x1ea42b58991131e 0x24b465089cf0efe 0x20e42e9823b0c96) (w 0x31ac18785f1045a 0x20f441f8833104a 0x35242ac4c118b12 0x17b260bc7c1136a)) (q (w 0x305c295855515ae 0x29d42d583b10546 0x1dfc3cb8ccf0c62 0x24b41998341067e) (w 0x304441d89e314ee 0x20fc412882d18d6 0x66c68b883d09e2 0x26c4158a391592))) (q (q (w 0x318441d4a3981ea 0x9c430489e30666 0x28e441b85a10f76 0x26c635883d09e2) (w 0x1214243861c9473 0x24ec53c87bb0f2e 0xcb230ec5a1125a 0xb7c061836f0156)) (q (w 0xa9412c81f69593 0x2b5c0ea86430d6e 0x1ea4243852b18f2 0x29e41a0833f139e) (w 0x29dc325892d1276 0xc3c610883d13c6 0x209441680f518d6 0x28e4564883b1066)))) (q (q (q (w 0x7de2c4809b107e 0xaec15e8c8714a9 0x34bc1c487c90762 0x3d40fb819b1a2e) (w 0x1eea0fbca390136 0x20dc60f883d13c6 0x31ac564883b03ee 0x20ba0fbc09b1472)) (q (w 0x157423f8c1316ce 0x16f43bb89b50ac2 0x159441c82310ba6 0x20ec3328a6f12e2) (w 0xe1c1998c6b14ee 0x28e41a4834514aa 0x20fc0fb883d09e2 0xb7c53d43418136))) (q (q (w 0x345c53b883b12e3 0x20fc07a8c6b0682 0xd1452a83870666 0x20f42788a390692) (w 0x19921a0c09b03ee 0x20ec332cb570ae2 0xe1c278834114ee 0xd141a48a55107a)) (q (w 0x31ac41f81f70666 0x2fa04dca390136 0x2fe030853f0552 0x2fa0fbc277057d) (w 0x2fe075832f03ca 0x328437b856518ed 0xb043b642778476 0x2ac43c887a90ee2))))))))) (q (q (q (q (q (q (q (q (w 0xe4c1d84341925a 0x28e617e865a8edb 0x263c16385d31951 0x1bb453dc343039e) (w 0x18c42d585ad18f2 0x305c3cb87a90f1e 0x182c53b892d1562 0x1fc440288011006)) (q (w 0x1bb63fc87eb0fe6 0x11dc65f8a670c09 0x29c4496893b0e96 0xafc135891515a2) (w 0xb4c32d46058502 0x44406a87ac85a7 0x5cc0b68095023a 0x29e428e80c71593))) (q (q (w 0x6fc66783b10c0a 0x254c685815c8c0b 0x18145abc38f0722 0x354c3768281199e) (w 0xc3c635809b0b12 0xa34213846a8c0b 0x79460b81d1199a 0x26e448a860b18ba)) (q (w 0x1f843f187e50fa2 0xa8c6358281057e 0x162416986ec96cf 0x354c1878c6b0136) (w 0x7943448ad09823 0x1c44608891512a6 0x2d5c1d882a316ce 0x1bb40df8281199e)))) (q (q (q (w 0x31ac04d85891aa6 0x181630281a7061e 0x1f945fd8533182d 0x29e205fc0bf0f8e) (w 0x31ac5f080bf1a4a 0x1e144a985de817f 0xa0453c8bf705a6 0x70c1d882bb199e)) (q (w 0x16243768605017e 0x354c1878c6b0136 0x1e1666f85ec8d13 0x24b42aa852b0efe) (w 0x32e40f18c1705ca 0x208440c88091022 0xaec34481a11862 0x70c66783b10546))) (q (q (w 0x354c3768605017e 0xc3c635809b0b12 0x109c040809c8d13 0x29e449d8bf708ee) (w 0x28e41c9869b04f2 0x2fc0e18c6b0502 0xb1c6544081874e 0x176c5ad8c79058f)) (q (w 0x18c458486430b56 0x1dfc3cb87a90f1e 0x1554295892d1562 0x205c4088cb91576) (w 0x208440f880f1012 0xdd404081a11862 0x16246a986ed0d12 0x16dc1878c6b0136))))) (q (q (q (q (w 0x14745e940818c0a 0x31ac15f8a7904ea 0x8ec61942758502 0x147456480cd174e) (w 0x9d43888a790dee 0x2c2c0f283b10546 0x6fc66780810aea 0x26c2c48d530dda)) (q (w 0x274213ac30f18d6 0xe445d389471572 0x9d4302c375071e 0x31ac6a98081199e) (w 0x1f4413b87de84eb 0x9dc61946898fca 0x1c4468882d3174e 0xec415186f70d12))) (q (q (w 0x333c2ba8b0b03ca 0x9d430281a7037e 0x16246a986ed199e 0x2041878c6b0136) (w 0x207413b880e84eb 0x181637b8d110a66 0xcb408e80b51845 0x27402c80eb030a)) (q (w 0xec451c839304f2 0x98c23b86050546 0x7943e08a791276 0x70c66785751616) (w 0x1bb40408275017e 0x31ac04d85891aa6 0x27941d84279861e 0x9dc49682a30f52)))) (q (q (q (w 0x20744078cb90ba6 0x9e40d08c311042 0x20413a80bf0386 0xc3c6a98ccf0dda) (w 0x2062c4809b18d6 0x32da13ac0eb184d 0x2eb213cc1a700c2 0x1c32302cc6b0de6)) (q (w 0x2b9a344c69d03a6 0x541e1469b89ca 0x9e4495828d0472 0x69c030848b0552) (w 0x24b43bf8589061e 0x192c4e787c104c6 0x2e142ab8d2c8787 0xec415187850aa2))) (q (q (w 0x7045cf82e5071e 0x1dfc1e187c50e22 0x200c273892d0e96 0x2042728c6b199e) (w 0x1fc440287f30fd6 0x2e143fa43c38136 0xb0419680d518b6 0x34543f38533006a)) (q (w 0x1fcc3f888050786 0x26c63587f90fd6 0x306a196c08109ca 0x20419683c389ca) (w 0x196c05381148103 0x126c3e2432d81d6 0x1bb63f888050ffe 0x1dfc379c5a11405)))))) (q (q (q (q (q (w 0x200c3e287fd125a 0x2594386c09b18d6 0x9ac56849e58102 0x280e5ab83b1057e) (w 0x6fc50181d707cd 0x27942b9870d017e 0x1c341e182810102 0xb545cf40bf8102)) (q (w 0x176c54f470d925e 0xd0c37586ab078a 0x247c13886150c2e 0x1dfc2d08b350f2e) (w 0x1c34104869b125a 0x1fac3fc830f0e22 0xd0e40187fd0fe6 0x1f9c01a897b1a19))) (q (q (w 0x1fcc3f587f91a2a 0x1c6c2e8815c878b 0x182c3dd863309ce 0xd0c2b988010b42) (w 0x1ea413183c50e22 0x24b43e0877f0f2e 0x1fc440288030ffa 0xa043fc87eb0fe6)) (q (w 0x2fc040809b18d6 0x20840d08cc48687 0x75c15e876c8d37 0x25941a146eb83b2) (w 0x15cc38883e68edb 0x1bae3758d5a87cf 0xd0c0e1876d07ce 0x2fe05f80810502)))) (q (q (q (w 0x26c05f8c6b0dd9 0xaf464983408687 0x1c440e0870d0ba6 0x1fc463582810686) (w 0x26c05f87ff100a 0x48434443418102 0x20021a1c7e7078a 0x8ec1a18341195e)) (q (w 0x1fc440287ff0ffa 0xd0604080bf0136 0x238446d849b0fb9 0x174c5ef4343911e) (w 0xf9e3f287df078b 0x206a24dc9650681 0x213444f88c7006a 0x356a344c88f11c2))) (q (q (w 0x1bcc0a646ed8502 0x31c088414d8686 0x245410f865b0652 0xd0404081bf0dda) (w 0x1dfc3b8814c8687 0x31ac302892d1562 0xd0c24d8081017e 0x2fc0e186ea817f)) (q (w 0x20414083410686 0x11ac07589668103 0x1f242458d0700b2 0x2fe41a8c6b15f6) (w 0xd1c19781fd03c5 0x20d405f871101d6 0x8b441c809b0fd2 0x334c65640bf8102))))) (q (q (q (q (w 0xdec51d87b50cd6 0x20e405f88070a66 0x26c3f48c6b045a 0x2fe040882b107e) (w 0x1bdc418835b14b9 0x17dc0f2840d084e 0x26142b289151372 0xa0450181f7057e)) (q (w 0x317417a81d113c6 0x2ac43c787c10e82 0x20fc41d82771072 0x6fc1d882a31056) (w 0x26c3f48ccf14ea 0x5360408c6b017e 0x53438882d314a9 0x333c040809b0fd2))) (q (q (w 0x14cc1bd8b62829b 0x2fc41d814d100e 0x204415883f18d6 0x26c4b287e8817f) (w 0xf0c3dd414d8102 0x26c3f4883d13c6 0x20dc635814d1076 0x1aca040c081017e)) (q (w 0x1ea44c8898f1606 0x1de437889cf0efe 0x1ffc11d85d318da 0x16245f585650ade) (w 0x1fac3fc8c6b061e 0x2e7c12a88030fe6 0x1fc44028349068a 0x2fe04d80810696)))) (q (q (q (w 0x8641468009004d 0x19c40ea81e9054e 0x18cc356870b0c2e 0x139c27686f3166a) (w 0x9c43bf8797139e 0x1684496864b137a 0xccc63580bf0ffa 0x200c3f987eb0ff2)) (q (w 0xd241a28b9f04aa 0x26c040834b100a 0x31e41638ad6804f 0x1ea43058abb0c86) (w 0x2fe558878f125a 0x5360ea8ad71921 0xddc4c785d3017d 0x18cc2d085ad029a))) (q (q (w 0x139c27687970f52 0x20043058a77125a 0x1fe41998c6b004e 0x95440187f30fd6) (w 0x20141a48345173e 0x26c040834b0fe2 0x2a4452b8814804f 0x2fe04d88028103)) (q (w 0x38a0f4c5d31579 0x9c05f80e38696 0x7de56386ce817f 0x9e469582310c25) (w 0x7f66358061192e 0x1c4430d890905a1 0x7f43e286cf0433 0x1fec48983890ff6))))))) (q (q (q (q (q (q (w 0x1f04131892d0e96 0x31ac013864b139e 0xa0452c41fd8136 0x109c4dd422d804e) (w 0x11dc3ff8d2d04ef 0x27840f487f70e96 0x20043058c2f125a 0x7f43f38533045a)) (q (w 0x1fac3fc80bf18d6 0x7f604d88050fe6 0x1dfc37981f70f89 0x9c6358281125a) (w 0x7de04d87fd0ff6 0xb7c5b28b6b0dbd 0x1ffc4fb8d2c84f3 0x7a43fb874b0ba2))) (q (q (w 0x182c617892d157a 0x14cc13c88010ae6 0xa040fe81f70fce 0x1fe405f802718d6) (w 0x26c40287f30fd6 0x9e61258b4c83fb 0x148c192872906dd 0x1ffc2ba81e91616)) (q (w 0x2aea13cc35304f2 0x9e43f3853306fa 0x1ea431985ad029a 0x24b427384ed0f2e) (w 0x8b4400860b14ee 0x1fac3fc80bf18d6 0x95419988050fe6 0xd141a48b9f070e)))) (q (q (q (w 0x53604d802703fa 0x1994400860b12a9 0x5343fe85a1045b 0xd141a48b9f070e) (w 0x9c63581fd0666 0x53604d8805017e 0x7f668a838912e1 0x8661c482190761)) (q (w 0xd141a48279173d 0x7f4400860b0432 0x69c3e288050ff6 0x7f668a83890336) (w 0xd141a4822d173d 0x1ff42d081f70666 0x53468a838903fa 0x9c04d8c6b100a))) (q (q (w 0x2fe01380e3017e 0x78a0a6c9970515 0x6fc1d841f79032 0x250c4d041fd8712) (w 0x8b61c38d428433 0x1fa213cc43b0fc5 0x2fc013809b01c6 0x30e42998c3a804f)) (q (w 0x2fe24587c68137 0x3302071c93b1566 0x222c42288951742 0x2ebc3f242bf804a) (w 0xb463ce8026858f 0x9c169c1b51895 0x38e07182c6864b 0x9c07184e51839))))) (q (q (q (q (w 0x203a071c325189e 0x1f4444982bf05a6 0xb440718025112e 0x2bfc69d40e3804e) (w 0x6ec3cc42bf94f2 0x1e62071c0e3004e 0x38e01380e30372 0x1322163c9af0fe1)) (q (w 0xb4627189390b2a 0x1fa169c3ad01c5 0x3cc0c981971726 0xc9616980270502) (w 0xc94101c2031691 0xd24013828105a6 0x101c01942d381c6 0x2d22019c099013a))) (q (q (w 0xb842548ae705a2 0x6ec071834b01e6 0x6ec101802705a6 0xd24013828105a6) (w 0x182c3a742d181c6 0x225c4498895101e 0x945e880250fe2 0xd060dd8c4a864b)) (q (w 0x13941ee867304b5 0x2e4c27184dd07a2 0x1645fb82030166 0x3cc0c981970042) (w 0xb4c0dd8341064a 0xccc1a5834905a2 0x38e013828101c6 0x3192101c27d18c5)))) (q (q (q (w 0xe2c643425b838a 0x6c60d8867484fb 0xd82168c02506bd 0x941ae42d3804a) (w 0xd0e01287148683 0xe521a3c0251305 0x1524221435d9192 0x56e2a1815a86bf)) (q (w 0x24221b0c54b19e5 0xe740ce438b815a 0xf0e2a28aa8833b 0x2d3a1eec543192d) (w 0x71c4db4407838e 0x110e0d5874e8877 0x2e8a24dc1cb1905 0x72449444c985c6))) (q (q (w 0x16561cd86ca8a97 0xd21b2c02506c9 0x7244e940358342 0x184e2a686fa8c0b) (w 0x267a30dc02515b5 0x944c646718a86 0x151e2a685468ce7 0x2cc207bc1a301ed)) (q (w 0xe7c3a9454d804a 0x1ace2a187868ceb 0x1ce2365c543185d 0x192468446df8372) (w 0x1bae0128b7c8c93 0x1a52376c39b0df1 0x152460646958a8a 0x126e2bf849a8df3)))))) (q (q (q (q (q (w 0x184a2a1c543166d 0x6843384613873e 0x15262a489408ce3 0x1b2a22fc54508bd) (w 0x120423145458342 0x131624584c48d97 0x9c1d680f30cc5 0x9c07187a301c6)) (q (w 0x1f440d787f0804f 0x1f5c37988c281c7 0x50449b40f3917a 0x9c453b87088cc7) (w 0x1840cf8bdc8de7 0x20fc3f288c51046 0xe1466546fb98d6 0xe245df470d870e))) (q (q (w 0x1ca61c783b08e2b 0x26444c785790825 0x9fa209c5d318da 0x7fc585474f84f6) (w 0x174c2b3866c8ea7 0x1b6e00386da8cdb 0x1bce13886f30661 0xcaa3b6c3750f6d)) (q (w 0x1dfc16088ff0e4a 0x163400c86f48e4b 0x15c41eb86208ef3 0xaa43ee478785be) (w 0x18cc2d08c568f3b 0xf4455047b5928e 0x26cc3928bde906b 0x182c2b385a10ba6)))) (q (q (q (w 0x225c4498891111e 0x122c3e24725804a 0x289c2f448ff89e2 0x23d447b86330bde) (w 0x122c3b249138b42 0x1f4430585a109e2 0x24a6449888f0fe2 0x255a06bcb9101ad)) (q (w 0x484168492f881a 0x139457a494186f6 0x2596013886c92ab 0x1eea4b8c3491969) (w 0x25ee41e88370b3a 0x27a2129c2530535 0xeb4555498383ca 0x1dce2998772930b))) (q (q (w 0x1dca4c6c1a70a7d 0xd2c19647738342 0xcb627284f10fda 0x14742918b3b10bd) (w 0x1e5c0d283af133a 0xccc1a586350fda 0x1dcc40583891556 0x21a4305884110c2)) (q (w 0x7c3cf882712ca 0x2614013886b065a 0xcb45b58786865b 0xf5c3d38620875f) (w 0xcb416f83af14de 0xebe15e83b0865b 0x2ff21ebc3d112bd 0x1ed2196c32d004e))))) (q (q (q (q (w 0x2e9c62b89d10cda 0x8c41238ccb072e 0xd241d1829518de 0x18d619983450756) (w 0x24241c283871751 0xb7c4b68b3f03f2 0xe8c3328ad88cdb 0x2aac31a82df0cda)) (q (w 0x91c63742df865a 0x1df41d583a30f42 0xb7e19682df1346 0x18d601287251129) (w 0x23b447285d304f1 0x3084578897a84f3 0x168450683e68ccb 0x238410c88da87cf))) (q (q (w 0x1a1c13c821987ce 0x355a13cc635159a 0xa8c13c8ad10522 0x9fc13c46358ae6) (w 0x15cc31a832b0522 0xae415882a305be 0x1a1c5064279865a 0x78c2d08c5d0fb6)) (q (w 0xb54619835d072e 0xad415c82b10546 0xb7c19682790f5e 0x1d942728c7484f3) (w 0x224c2d0848b0c16 0x225444b888f0fa2 0x2444262893a8523 0x31d427282d5937a)))) (q (q (q (w 0xec40cd8291004a 0x203a195c2df04f2 0x222c42288930ee6 0x945d08025112e) (w 0xf4405a84e286bb 0xd744de8a3f0b1e 0x168448a81e50652 0x70c332869b0d12)) (q (w 0xb0419581c10376 0xb7c13c83b10336 0x2254494889684f3 0xb8413c87ae8653) (w 0xe3c0f142798f5e 0x343c0f1432b8722 0x196a1aec1f914ea 0xb52148c3290522))) (q (q (w 0xb5616f8291004a 0x14cc5c68b4b0fcd 0x23fc4f0875f0a3a 0x13c413a87e9100a) (w 0xea43cc82d509ca 0x9e4148802512e2 0x349213ac32d05be 0x1f8c24589e10656)) (q (w 0xa44012827511aa 0x9e416f832d12e2 0xd7419742759aa6 0x34c41c8838f01d6) (w 0xcb43cc827517c2 0xe5a075c2790752 0x315c61980250f76 0x139403b8a25128e)))))))) (q (q (q (q (q (q (w 0x1ebc17e8c75188a 0x354c48a81f901e2 0xb7c196827901d6 0x3ac3be832c81d7) (w 0x9d62d08a4881d7 0x241469187971002 0x9e6379892d09e2 0x182c0d2891b0141)) (q (w 0xb1c415804d0b42 0x224c3f88c331742 0x1e7c1928897111e 0x3c41148279004a) (w 0xeac1a2833305be 0x3ac1a4834b075a 0x180c26689388453 0x12a457382e101e2))) (q (q (w 0x3ac1a5822904f3 0x2494078817e8453 0x1f8c4be81af09ca 0x1d2c075834b1006) (w 0xb7c44a8025125a 0x27c0d28664835f 0x94401807700e6 0x9bc019409f912a)) (q (w 0x1d7c4614033853a 0x1994253847f034a 0x1cc04f89951a32 0x6bc078803300ee) (w 0xe5c1d683ab065a 0xd2c4018349068a 0xb7c44a802501d6 0xd2c13c822911da)))) (q (q (q (w 0xd2c13c403381d6 0xa6c3d082490aea 0xcc3a983ab03fe 0xce0758349065a) (w 0x2b5a04fc4771975 0x2b5a075c84f1142 0x1cc0db40f185de 0x148c5838cbc835f)) (q (w 0x109c5318b22836f 0x17bc2438ba483ff 0x23d447b87bb17be 0x28fc496877f0b42) (w 0x11fc1af4229937a 0xa4609c87be84f3 0xb1e06381bd0221 0x44216ac1bd02d1))) (q (q (w 0x17ea16fc11513ce 0xa72170c1c90396 0xfa42c742fd95a2 0xcbe66187d68653) (w 0x14ea1a2c56703e5 0x10c439143498eb2 0x185c30a855914ba 0x2524138874b010a)) (q (w 0xd2e291892d1562 0x221a1aec735170d 0xeb641788131282 0x1302262c4930edd) (w 0x24c437544c1823a 0xbfc5288a628c6b 0x174c075465b8eb2 0x600081a881d7))))) (q (q (q (q (w 0x2a0a0d4c0e9035d 0x170a250c3cb0942 0x129c215466581de 0x1a260f289c48cdb) (w 0x239c45b86f91189 0x1c8e51d88be8d37 0x1c96005812d0a0d 0x28ea39ac0630fc9)) (q (w 0x1ea42df86f906b2 0x1f0449687750e82 0x2c2e9802518ba 0x942988b448ea7) (w 0xf2429d45318016 0x1cf437c4765878e 0x7bc341828e8e7b 0x114c1a446838016))) (q (q (w 0x1d4a1a4cb2b0ade 0x49c2984753882a 0x124c55f477386f6 0x1824332882f0e4a) (w 0x2ac40428ceb157a 0x28ca3bec00b004a 0x83c39284e7081e 0x239441c8aff0d2a)) (q (w 0x1df433287531196 0x2ac43e08085136a 0x147400580250be2 0x7a4314873a8ea7) (w 0x1df6005847f15fe 0x1d4c45488c3117e 0x1c9a3a9c0250a3a 0xd243c3c7650952)))) (q (q (q (w 0xf445a947538ea6 0x1a1c1af85bb15ca 0x1ea43d880450de2 0x105451d85d308fe) (w 0x1ace0e986b28f33 0x199441f8927041d 0x14741a488e7082a 0x1d4c45b88c5004a)) (q (w 0x64a3a9c7870016 0x329c6784787826e 0x121c4e187130c06 0x182430a84190926) (w 0x305c10787250ab2 0x14c404289b506f2 0x21cc0968ab10f82 0x211c45a88b1105e))) (q (q (w 0x14ec21788ab1132 0x132c27d81b10066 0x1d4c272853d0eca 0x1e7e005851d004a) (w 0x13943cf802515fd 0x22a23cfc51d0ea6 0x14743cf87a195fe 0x1e7e3a984e5004a)) (q (w 0x3a44ca8b110325 0x11fc45447a78016 0x26d43d385590f5f 0x2c55887c1010a) (w 0xec415182288f4f 0xde41a583330676 0x2264012853106ea 0x21cc005812d108e)))))) (q (q (q (q (q (w 0x2bfc45a882f115e 0x6fc3d387a1004a 0x139401284fb0066 0x1d943cf83490016) (w 0x1d4c265851d0a7a 0x9428e8afe8453 0x1d4c11488b709ca 0x2c5c68a788453)) (q (w 0x76c2c18b468697 0x272c0c145318b02 0x31c5cd47538016 0x1e8623f882e8f3f) (w 0x20f444081230339 0x1e9e00588031042 0x1ec64098adf105d 0x1ed63ee81ef0f9d))) (q (q (w 0x1efe16c824703c5 0x184a3edc48114d5 0x2c3ed482781b2 0xdc43df836e8fb7) (w 0x2c39e81848f7f 0x23d617187368e7b 0x28ca47fc49313e1 0x134128490989ce)) (q (w 0xe240da8290922b 0x1ea45ea8ae48523 0x1ddc37889b50efe 0x1dde005847f0ba6) (w 0x22dc4588ceb0b79 0x249609e8b989237 0xbfa493c00b171d 0x2a242b287590952)))) (q (q (q (w 0x225c44a84150eee 0x1d6628e88871122 0x1d64494c3891249 0x22223acc53d0452) (w 0x14f411487591252 0x1f6e0d387da8eb3 0x1fc2498c34f03f9 0x2fc43e885630362)) (q (w 0x1b4c1574941836a 0x17bc2d486ad0bb6 0x139c276847b0bd2 0x2bfc0d3877f147e) (w 0x39c3af892d137a 0x222c43789411056 0x11fc1408897110a 0x1594019800b0b42))) (q (q (w 0x1d941a4865b111e 0x22343ac853d0a3a 0x2c1148895110e 0x131c265872681cf) (w 0x25061528c9c88f7 0x2bfc4b0891309ce 0x11ec29d842f08fe 0x1dfc3cb8a3f0d2a)) (q (w 0x1f0449689bd136a 0x223c013886f187e 0x39c5fe87650692 0x222c4428897112a) (w 0x8a428e8845110e 0xc7a073c00b0eb2 0x39a18fc453088e 0x31ca073c53d1252))))) (q (q (q (w 0x1632263c4c709a2 0x8c40f7806f1206 0x111c18f85cd10be 0x16842b2853b08a6) (w 0x20c451788bd08f6 0xa443b283490cb6 0x22ec3ac853d1186 0x21d411488891152)) (q (w 0x9c42f429181ce 0xa44263853b063e 0x8a43ac80e71112 0x2c69f40278016) (w 0x8a6005893481cf 0x22d2148cc0b1071 0x27ec3db431f97f2 0x2c48c434985a2))) (w 0x60e005818288f7 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,3122240455364105195389350213347628507411390471),(3,1805979736741068806),(5,95),(15,95663820357678),(16,14698152095),(18,516155),(19,133605495619790),(20,1188999232510689289),(25,1499230),(26,309515235402071392051897032733),(34,3383631),(35,12416442431),(37,2892111),(42,111611974123661),(43,673463562802440916150167601159),(64,708167594684214036332414230550),(66,3416411),(67,3167086949730206889318536343312767618132377617),(68,114363102470286),(77,927827294809727057),(79,932356183070220359),(81,972878685320454280),(92,195616893917576365164294520846),(95,85771571306524),(96,297135835857880420980431011864),(97,103916399476766),(100,102816552321087),(107,15503999183),(111,1765440742353985542),(112,720663361889706126),(113,837753103238774817),(115,8486430099002180091960),(117,70726772624412777812230184),(118,13892837521),(120,2535571096775121856218275600728098),(121,13577839586020957044783),(123,71946372038738822674740844661039046670),(124,693273019548548698589418889223),(141,12987232991552559890462),(152,163425615864568328805763072006),(153,3514703),(154,222849156487367541195838406662),(166,1906700021816972425492386522808334),(170,1612355193964904486),(171,120410684514446),(172,37782289530698984778358806),(173,1558295504352665629),(174,8707921672960638042284),(191,14698610838),(192,37782879880568483810115601),(193,10551816850933027127318),(199,16376553623),(200,8412557568060398190735),(206,86441664338046867269173273),(212,96217938993297),(215,788217356233130129),(216,10671595673),(219,37783211930970660983504928),(232,3481903),(233,3416379),(234,14905419600110310195234),(244,4612208494814343954494),(249,13355924648408021327914),(250,10847144907794660253702),(251,810742502202245148),(254,842274297200484505),(255,129207784661199),(257,1941645),(261,1058459725644046478),(263,12765561280205473407007),(268,13577857607016536547376),(269,96218677321870),(272,1040455770481934478),(273,101716571013289),(276,414381199000584218),(278,842274296999182481),(279,70124486732194071539032209),(286,264949393987766175309473579014),(288,19949416053143706691256326),(289,10994736874783114616842),(290,10994736881380184383498),(297,8633913992795529773222),(301,1819518574713471015),(305,3514655),(307,170157800717126471842226497721177003540511),(308,128452353101016640017219596),(312,4464580491881910616120),(314,13872514559911175970872),(315,1058472920723620047),(316,1504261105521385542),(318,12550840477),(319,129207784276138),(322,423372453121941519),(328,8634058098081557733406),(329,8670987648019868377263),(330,129205234262191),(351,62265435778903226459029566),(355,6789108968389319205000),(357,58654720914826119164822621346009989149),(358,12215115830),(359,34456821090472030252384262),(360,1414163272303001626),(361,1414163272302936090),(362,56825306493165181198278796),(367,55616786528941771532173456),(368,203417369329699),(373,10671571086),(376,2547999),(378,3481935),(380,1585317650597388305),(382,1058470168991449230),(383,133605831114962),(384,102816753819802),(392,111611974221965),(399,133054732345422),(402,8929061886978221924408),(403,47524322924691855586246767918727815190),(404,13208337187767570735142),(405,125357010518173),(406,12282347614),(407,981897978128842833),(408,133056342933609),(416,1414163272303001642),(417,11585118278274758623261),(418,109412029908202684592807978),(419,11142315338119512449038),(420,309521584070553912365539541018),(421,8043465013864300003360),(426,128658296356969),(430,127008761389254),(431,12322906976431257542726),(432,12765628834200420605963),(433,123615100291544634567647238),(434,423370803921633306),(453,12617998487),(454,6973711525362110013470),(458,125356406612143),(459,98967590600824),(460,945870830914683024),(464,8633787858466026315806),(466,103916399673407),(470,777488611213829415970521333810),(471,846777896358117521),(478,185825116184649),(479,103914385932346),(480,2580767),(481,1585333594590093344),(482,13577366654731286274096),(491,1612398076126617698),(493,1468216364308684806),(494,1585335794418319377),(495,995409330659524750),(499,13577857559735992901680),(507,193520221151264),(509,819741997224173593),(510,8670996655768945770638),(512,1058466322915647630),(515,247605539200129040543652315146),(516,15638143161),(521,4237642543515028428393852107909265964690407458),(525,12175256455500821782538),(526,12175328513094859710474),(527,12175328519691929477130),(529,13651113095330943262770),(533,1053962723422486682),(534,8634058125027915120782),(538,32342123337931752686624782),(541,247606446115881703097323814922),(543,123615100178952994213257226),(544,247605237042488134778759692312),(545,37783396497475194570645529),(546,1094478076094881962),(548,129207784546474),(559,555396320233986056471557229193251877568522),(564,15975159617400802197518),(565,927828394320977935),(573,4464634533977927385120),(584,1878064824006098994),(587,185823505580115),(588,185825116192851),(589,37783396502000237560561704),(591,1745049),(592,8966171583096624423118),(602,3383643),(605,8412701705241055789210),(608,11585253399457786454071),(609,4612231004014239809561),(610,13651540942794041221170),(612,1099011915446182062),(623,8486475166888452751510),(634,1094500068474699926),(649,14698143886),(652,986403780672307293),(662,15052993575241854238749),(664,127008962429102),(671,1585318751786762257),(673,563013731203137596),(674,247615513354721754540912402461),(675,2914864804417272758289),(676,57491443542417847953778846112267059206),(677,247607957310063223079140941863),(678,777500098112323837167787278395),(679,1058470170803519662),(685,119856431865937),(689,4464575987180556722193),(692,194620672491619),(693,194621209362531),(694,194621209395299),(696,15705358563),(697,16242229475),(698,16242262243),(714,3800452647788931833870),(717,1053962173465305238),(718,10603716638),(724,13208413748962376736809),(728,13282196222757367775272),(729,15638249622),(730,15638003880),(737,16309223574),(738,27506014208585616442236954),(747,14020088509751536091181),(750,500916249595990120877827675837286534676546),(751,8670987648569691291822),(752,15906472108),(766,1094501716937040022),(770,2028404386284037923462673126735878),(777,355810211233259542),(781,423371354281426970),(782,20605488388509700368824287919824420896),(783,921139219441970303187357958226),(784,133605830852786),(785,16443654356),(786,16443654324),(787,16443408564),(789,164713282643592123120496281013406914592793),(794,13909362977973501091862),(797,13577366652532061347888),(804,100067236323391),(805,28991799358),(806,1751936541212622854),(807,87421711761550),(808,1769950939722104838),(809,1040455772025569454),(810,1787965338231586822),(811,981886981669904411),(812,14315123789751604543522),(814,1823994135250550790),(815,1842008533760032774),(816,15089887040847405711394),(817,120409074057373),(818,16309223583),(819,2941239),(820,16309330098),(821,3547451),(822,128657558978714),(824,3357667743472269107214),(825,7708172398800109287982643586490397),(826,6288294709540321106910483858055195),(827,3350797),(830,3514641),(831,3547409),(833,3800308532600788828174),(834,37782916756028488824389661),(835,3481969),(836,11437733490063571353655),(838,3449113),(839,3514649),(840,3547417),(841,10671571097),(842,1585333595462557769),(843,3468397757407911215133),(844,3547421),(845,104580717454789896468922394),(849,3547447),(850,3547423),(851,14499591230488700059682),(852,14647165183078376472610),(853,14794739135668052885538),(854,14499591248083033849922),(855,126034796753829742013726740),(856,102815075917977),(857,126039482375444899532595231),(860,3350823),(861,3187043),(862,3186987),(865,3187015),(866,15906513068),(867,486445940266885152),(868,100067236364351),(869,12322848423038628798478),(871,842274297200484497),(875,28413151371721600143843357),(876,932333094467453073),(877,163425616602537183590800769030),(878,14630715485),(879,10671562894),(880,3449143),(881,1058466322848465038),(883,3468267139824309649430),(884,725166411156275228),(885,11437499272096421175318),(886,11437526291494759424041),(887,3350841),(888,3383659),(889,73148498133946209327890488),(890,30226244894692669781499910),(891,3468267135425726201894),(892,12765628834750780792858),(893,86446239594516636052193327),(895,247606446115881701997610811420),(898,16443482301),(899,127008090218646),(900,15436054633),(901,14942313105852063088706),(902,1089975026223218802),(903,414379549531914254),(904,101166680875153),(905,15052993570294320398402),(906,120409073991837),(909,4237642504136466479389822913818292476390613026),(910,262473514573395310948597170186),(913,114856586921469712085499964),(914,12765561280206010277919),(915,1035946675645563080),(916,828761849050955933),(917,87421711761561),(919,12550774954),(922,648586521364127759),(923,1053945129088696474),(924,87971601784974),(925,4612167960768430080062),(926,2170445636063934506370168323784718),(927,123615100178952994481725446),(928,3514715),(929,990912328102273181),(930,2515266406971510306941989988876316),(932,128657021952174),(935,1067482319471222954),(937,153521491862174761384094679062),(938,4612167955269932269616),(943,4612095889978104741919),(944,3246982782028527960095),(945,1058466873409683661),(947,129207382008015),(950,14020376745076430102620),(951,13651153631026661179442),(952,3416427),(953,8965680620359905665053),(954,3481963),(955,13392899213994190667855),(956,59485062437019639940388342522091995207),(957,1058448728514674830),(958,4612231012812346482750),(960,8412701700842472407194),(961,134156727763095),(962,7464236255726741517752486557253666),(963,87971601817750),(964,819723859510845494),(965,101717040799896),(966,309521584107551004197323767858),(967,3416435),(968,3948026603128125538351),(970,8634116677870720508108),(972,69820078250699005998260284),(973,113812742193233),(974,1035907085977919535),(975,972865490979594376),(976,113260301525022),(977,12550668447),(978,120960976576539),(979,86444911428943329501315163),(981,14094090329),(982,3468267126628559306774),(983,119860592590929),(984,856716772695067061192363753550),(986,8486322008206566809616),(987,14020088512500852293692),(988,986391134476787871),(989,4464634540025644253246),(990,16443408569),(991,73450656103665879947215002),(992,28723363902),(993,100949106390483070995275783),(1005,414374601393692689),(1043,2914833287466285522969),(1050,14496096279),(1132,16242221173),(1143,133605361385670),(1144,1504246261309063238),(1145,183623744045126),(1146,1094503364862263450),(1147,196819561537571),(1148,125359158403281),(1149,113813011112078),(1150,91276186993368266130579473),(1151,118757322809415),(1152,3383583),(1154,126454038577241),(1155,1035911485299957849),(1156,36574212351400234887774280),(1157,767575416430541658444316205106),(1158,932357836364963985),(1159,103366643826715),(1160,3449209),(1161,62481180615028041365966158995760021551),(1162,8633859946850014077069),(1163,125358889861273),(1165,13356496664934795034666),(1166,36574286111354382004453408),(1167,1693419988130259032),(1168,8486484160886587252763),(1169,26599319789814406535397398),(1170,133603280773277),(1171,183623744012302),(1173,3468267126628559273998),(1174,27716730942),(1175,133605428518987),(1176,842269898684211353),(1177,1058470171944501402),(1179,102816283861146),(1180,116562326651030),(1181,423386748853665824),(1182,32245729223884262799930292821476816203740468232217),(1183,16309305499),(1184,164713282643592123120496281015056517685282),(1185,126453501706321),(1186,86871082934302),(1187,1089970077414260853),(1188,4464634535077439062072),(1189,3481959),(1190,34760565381074805980643366),(1191,247613398103517356855681695750),(1192,1058466873409683663),(1193,124806650757288),(1194,10067058771),(1195,133605428519114),(1196,1026940026280878283),(1197,8412692695292820635790),(1198,309517351944683000478742749198),(1199,1612355193965133894),(1200,4464575988281746374704),(1201,1026937277300465809),(1203,1040456872140914830),(1204,3449203),(1205,91277699689437103546294314),(1207,134156727894235),(1209,10588710347877613125646),(1210,10738720910),(1211,133603280773279),(1212,32644945142697761582694417),(1214,1585318751786704913),(1215,10551947470165694996494),(1216,1040455772629549230),(1217,1053944579131293735),(1219,6936818041063988248606),(1220,127008761307302),(1221,4464575988282283245624),(1222,1585318751786754065),(1223,14020088512500382261301),(1224,1657391190573965353),(1225,14027399318),(1226,126457931743382),(1228,1288059732078305294),(1229,1040418382992457758),(1232,1657393389530382384),(1234,1089984369185931345),(1235,932341340871843994),(1236,8486484158686758821927),(1237,6715425585332479049791),(1238,122407096840658888262115334),(1240,12987070829527897997341),(1242,3514721),(1245,127007553347786),(1246,28186492990),(1247,56826228947475102713512088),(1248,183623744045070),(1249,14315123807345938333762),(1250,11437499272096421175334),(1251,133605428519099),(1252,1612398074918617126),(1254,282280554242613596177798856738),(1255,3547439),(1256,98967590600828),(1258,3652689537967054733318),(1259,932341340804694166),(1260,36574286102342783025283097),(1261,3416445),(1262,6862832853051513225232),(1263,1693419988129865753),(1264,423388947876921376),(1265,86869271273502),(1268,1053944579131490446),(1269,981886983817895994),(1270,12987052814028199165977),(1271,1058470169796755610),(1272,118761349890119),(1273,5829855740959857762334),(1274,16443449524),(1275,1062978719844098255),(1276,13208332681418425950255),(1278,1711436585663037469),(1279,1589837195895308344),(1280,15369625702),(1282,1089968428347703312),(1283,1026940026213752974),(1284,986391134678106271),(1285,1058448728581857422),(1287,981886985562701887),(1288,127558852665510),(1289,120410617757855),(1290,1026942225169875094),(1291,14698496187),(1292,113810192195729),(1293,1026936177453219993),(1294,120407261962393),(1295,120960977617083),(1296,13060772240176380764199),(1297,102266258841655),(1299,2535600817311067803251364384333858),(1300,100066296061983),(1301,63474139913321547382792206),(1302,10067058759),(1303,12215107647),(1304,102266796490815),(1305,4206308054953573843016),(1306,927808051544481870),(1307,87421577265242),(1309,1711436585058926652),(1310,133605361270938),(1311,3449191),(1312,127007486197902),(1313,1026942225639637192),(1314,932354534876692510),(1315,936862535503962271),(1317,14094508182),(1318,120410617782426),(1319,47524322875161557932398246693529968662),(1321,1914089222441615402),(1322,810742502202261534),(1323,10551947470165694996502),(1325,102815948423322),(1326,1558314196654440474),(1327,3023201),(1328,133605361385622),(1329,129207784677578),(1330,1094498968963555482),(1331,1058466322915647686),(1332,102816485294234),(1334,1040456322586566806),(1336,133056142303399),(1337,819742004069523484),(1339,37783396492988639521259576),(1340,423388948413792288),(1341,2476797177598539945268245632101397246910517682602154147864),(1342,3948017612972844769342),(1343,562999986703908926),(1344,247615514018881117783834509318),(1346,232749654376493142173167067150),(1347,129207784538314),(1348,1630371791766306890),(1349,8117414155484147122321),(1350,32039412254177977467748358),(1351,8966176092744169717970),(1353,36573806496004065898790937),(1354,127007687565462),(1355,3246987288378746650656),(1356,3394610785512663023642),(1357,562999987106463776),(1358,113810125037713),(1359,202317388111945),(1361,133604757151925),(1362,56826413414915290053197854),(1363,202317388120143),(1366,517249969341432039186687935647780430217282),(1367,28413114347620815381717014),(1368,27918057534),(1369,4612109405175033364509),(1370,1058470171944542317),(1371,1630361895557636173),(1374,4612208495364099768382),(1376,1855551773738893372),(1377,126457662890134),(1378,14497235123),(1381,133605831123154),(1382,28454928446),(1383,133605428519128),(1385,486445939662864454),(1386,15975159621249294188566),(1387,309517956149306867213540851746),(1390,1058472916629209118),(1392,133605830893746),(1393,102815008735374),(1394,1657393389530579023),(1396,127008090243279),(1397,85772108242972),(1398,8707921672962785788108),(1399,423371354281492506),(1401,1058470171944542412),(1403,4612167960768295927887),(1404,1765467133854670854),(1405,711647909250457630),(1406,827042477460491789297842208840),(1407,50583441104958),(1408,118761349963929),(1410,14020088512500852416604),(1412,13873608934620693921833),(1413,127008760987814),(1414,1094504467595583690),(1415,1666456664482406450),(1417,120410617364555),(1418,119310770569368),(1419,114861530230041754171211821),(1420,37783211930971210739318816),(1421,113643639274789055085912152),(1422,63144374267366975972841018894749884426),(1423,16443318452),(1424,222108463186019),(1425,14765744330),(1426,120960977617053),(1427,133605428519069),(1428,16443408573),(1430,262474119626695491017844785186),(1431,1693419988130259000),(1433,129205167038618),(1434,202318528970829),(1436,14496194583),(1438,120960977158219),(1440,120406858768467),(1441,1026942225773822109),(1443,8560329705972183711912),(1446,12617998506),(1448,4280162592940142247998),(1450,2332724719933924086383570313297926),(1452,133605831172274),(1453,309521583849251543470790049826),(1454,8634098642579275219111),(1455,1094503917638443174),(1456,4612231017210392854588),(1460,127005338452137),(1462,127558852821199),(1463,1058472918575866025),(1464,932333094467485841),(1465,1058466323519676623),(1466,309521584070553923360387235865),(1467,10469744731),(1468,133605361270971),(1469,1026942225639629000),(1471,3984920106667969085457),(1472,8412701696994047139994),(1473,13651153627726985224245),(1474,15503917263),(1476,133603213525146),(1477,851280396406726710),(1481,15503843483),(1482,468424944083402784),(1483,1657391190238691376),(1484,133603280773274),(1486,819743103312715800),(1487,810742502202212376),(1488,102264782659642),(1490,309521584144417456451582492706),(1493,104575551798932480008347677),(1496,986402128183607439),(1497,1058448728716075162),(1498,96218408689806),(1499,100061799997494),(1500,14020088505352482938909),(1501,819754100107386934),(1502,927840490828922958),(1503,986391685037899933),(1504,8486430115490425069607),(1505,3357703783264471457818),(1506,1058449279075868826),(1507,1094503917571219669),(1508,1035927981598785678),(1509,1044962122311000233),(1510,12214255646),(1511,1053929182612791326),(1513,990895282853224588),(1514,7708187196958688130282974318657616),(1515,1040428282691272873),(1516,1053944579802652841),(1517,101716369547318),(1519,1657391190574424112),(1520,86871888756769),(1521,4464575988280135458833),(1522,193138595101796550231355113478),(1523,37783396438945443992952894),(1524,6863008549519725232191),(1526,10738720925),(1527,133606099501206),(1528,96218006151313),(1529,11745353873),(1530,981884786002575423),(1531,14631010397),(1534,102266259095598),(1535,65289410570967669760229521),(1536,103366643630231),(1537,8486321992267675230262),(1538,53199082463666751791022216),(1539,3948013103325701980174),(1540,819750799357239312),(1543,990912328639144093),(1545,119857371389982),(1546,1053910488633172043),(1548,14496784534),(1552,86871619870750),(1553,115459191160925),(1554,109412682432649),(1555,65288783417701809146478736),(1556,981870484633411611),(1557,113261912137782),(1558,7600878300365559554063),(1560,86871888592929),(1562,106393515834328600525127712),(1563,13208386729564038815782),(1565,927827294809628700),(1566,8486484121854260568154),(1567,102266795712559),(1568,129207985979598),(1569,126457663086742),(1571,96768767647783),(1572,8633913996085943459883),(1574,73145620441881706022551584),(1575,85772108693537),(1576,711654509138894875),(1577,6862891406993494630427),(1578,69518842685763405895426071),(1579,1035926881885814886),(1580,1630414677014839403),(1582,28454928443),(1583,777516413555760094553181634604),(1587,16443654361),(1588,539805937133561809179447034001),(1589,10603716655),(1590,13356005718149585920047),(1592,927841589534507071),(1594,1769651),(1596,14942425704639981224002),(1597,109415461452999943349174379),(1598,6126025544605040431963892701560870),(1599,15053106169082238533698),(1600,222109000056931),(1602,103366643851418),(1605,10847144907794660253719),(1606,12550750369),(1607,123617129618052973334986786),(1610,1914089222441812010),(1613,30830265051111517839245318),(1615,117570471193471488694116358),(1616,4612167957469895024682),(1617,63145347823023719496319548222385512474),(1618,2535548816574497813501294384840738),(1619,117570471175457090184601610),(1620,549957784193497929607120731413282958934050),(1621,14942159963120948469775),(1624,86441553765684210439553055),(1625,27716730939),(1628,1089956879851757596),(1630,1711436585662898236),(1631,13825605713),(1632,2535600816706272924106666788757521),(1635,708130115142863273691581767702),(1636,15369650290),(1637,1089970077414260850),(1638,119856431865872),(1640,206716307021912),(1642,129660651740331165289259022),(1643,3468397755758845100058),(1644,6715024718779040317472),(1645,6863008500583537827867),(1648,128658095792295),(1649,4243174508307478405146),(1650,55616823422429918951276689),(1651,8154420235271450837128),(1652,1094478076094881946),(1654,128657491050589),(1655,7018496128474099116123375454617626),(1658,837755296490463263),(1659,108203104088588605979025455),(1660,86446239720618523787264014),(1661,13872987473606244515896),(1662,7600896314764337471503),(1665,837748699420696607),(1673,6641625096038660710431),(1675,86871888822305),(1676,113259898937422),(1678,981886981401468955),(1681,10201563225),(1682,10469965917),(1683,113260167405646),(1686,12987435652983955357728),(1688,86871620321313),(1690,128656685768782),(1692,562999987106603070),(1694,83569125580824),(1699,8929075406574271570034),(1708,423386748786556960)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2572115 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15820c3c00b030d 0x2c2ae44c78016 0x616005818489a3 0x25f20c4c00b0311) (w 0x2c284453b8016 0x141e00585068a13 0x157a282c00b0a09 0x2c2ac453d8016)) (q (w 0x142e005850a8ab3 0x1192231c00b08c5 0x2c23044658016 0x119e005846688c3) (w 0x29e22aec00b1255 0x2c29f455f8016 0x15860058a768a7f 0x1b9a32dc00b1525))) (q (q (w 0x2c49646e78016 0x1d9600589488eb3 0x26f2325c00b0c95 0x2c55849038016) (w 0x1f0600587c09233 0x2bf2494c00b1599 0x2c1b2492b8016 0x1eb600587ac86cb)) (q (w 0x1f0a339c00b0ce5 0x2c65947c38016 0x7e005801e925b 0x24ea49ac00b16fd) (w 0x2c485493b8016 0x1b5e00586d69217 0x1cea4a4c00b1755 0x2c4a6473b8016)))) (q (q (q (w 0x25960058b50929b 0x2f8a48ec00b1239 0x2c4f0496d8016 0x1eee00587ba92e3) (w 0x46a0cec00b0339 0x2c55e411b8016 0x25f60058bfc92f7 0x31724c2c00b15dd)) (q (w 0x2c65049978016 0x267e0058ca2933b 0x1d523c8c00b0f21 0x2c13347558016) (w 0x268e0058bd484cf 0x1bda34bc00b0d2d 0x2c2ca46f78016 0xa1600582848b2b))) (q (q (w 0x186a4d7c00b19ad 0x2c696461b8016 0x3de00580f69367 0x338a4dbc00b1509) (w 0x2c30e49b98016 0x536005814c8c3b 0x262a379c00b0de5 0x2c0f4498b8016)) (q (w 0x26f60058be683d3 0x202365c00b0d95 0x2c52740818016 0x26c600589b09397) (w 0x9c24e9c00b1869 0x2c19342718016 0x27860058ab2864f 0xca15fc00b057d))))) (q (q (q (q (w 0x2c0db40338016 0x27960058b18836f 0x25824f3c00b1ab1 0x2c19649618016) (w 0x27ee0058aae865b 0x2632501c00b198d 0x33543e0400b8016 0x28363a087c0931b)) (q (w 0x28960c18a5718a5 0x119251cc063030d 0x13bc3894835906a 0xf4423244ef89d2) (w 0x14f421e85ec9493 0x293e242874b0efe 0x14f2528c06f08c9 0x23a52cc4790a42))) (q (q (w 0x4840c24a6b8916 0x31fc01f865e94df 0x61a53ac53d08c6 0x131a4b9c06112e6) (w 0x11fc53bc9010e96 0x12fc4a74a799406 0x2a0e2538a94897f 0x1562542c04b0a79)) (q (w 0xd346654a91936a 0x2a8669c88b29527 0x2002549c34f1525 0x3bc41d81a501ca) (w 0x11344c983ce9553 0x5a4269810b0142 0x1341c8871102de 0x2302269c8d10576)))) (q (q (q (w 0xf3c3c0848d1542 0x1394202895911d6 0x224c08c80a1004a 0x332c15e89310056) (w 0x2a4c46880cf019a 0xac6a340cf89a6 0x2a4c067811102d2 0xebc66540cf89a6)) (q (w 0x2a4c0668167075f 0x2543948cca82cf 0x33c0b381110056 0x1f8440f84d31526) (w 0x64c41d81a70342 0x442067caa90336 0x58c0af83b1012a 0x22cc5148afe82bf))) (q (q (w 0x14745bd8471065a 0x5cc15c8093012e 0x1394665838f0762 0x44408a802b005a) (w 0xeba0b1ca9311a2 0x57c0b18161019a 0x23e4050415f9526 0x43c26e41618226)) (q (w 0x5cc059816102c7 0x1341c88711018e 0x57e468815f0576 0x207a0b3cce51995) (w 0x69c0d087e102be 0x57e0678aa90336 0x1a545dc8a270519 0x26d44e787a90a96)))))) (q (q (q (q (q (w 0x21fc30d89850a86 0xdec3e0864b0eb2 0x233c47588e9065a 0x9443488511146) (w 0x51444988c10a4a 0x6bc03a88b30286 0x4dc40f81ad0fc2 0x57c41d819700b2)) (q (w 0x2aa40cd80cf023a 0x20ec3c3881e819f 0x33c40081a50356 0x192a067c19b1552) (w 0x6260c4815f8d4a 0x86a196c9db1231 0x8ec1b243af849a 0x134e52484da891b))) (q (q (w 0x11fc263804b08c9 0x150e0dc819289b7 0x299a394c4f109a1 0x23f2202c40507fe) (w 0x1e060ba8c6b0552 0x11d23c3c1470a2d 0x2bc215442d885a 0xdd451d48fd8292)) (q (w 0x14f402586ca92b3 0x1a940c2404b8902 0xb2419146cb8e5a 0x1b2e36584628e5b) (w 0xb4a4c9c0610309 0x289444443c18782 0x147429e40818102 0x289e3438928944b)))) (q (q (q (w 0x24623b9c5290ee5 0x72c2e044918922 0x48c0ce4a29838e 0x2926213851a833b) (w 0x1342529ca531251 0xe241b84aa18a46 0x1cbe123872e9553 0x2b02555c7751251)) (q (w 0xa6a557c5d30eb2 0x148c1fb4ab1840a 0x2ae6245853c9567 0x142255dc47f098d) (w 0x4cc3e04abd8a4a 0x294e20a8a52957f 0x6140c380dd0e7d 0x2b1e128836c9583))) (q (q (w 0x25c24d8c9ff1361 0x32443749ff8a46 0x61c4144ac9804a 0x12bc01d894e959b) (w 0x1d044d78949041e 0x1f041318185001e 0x157c1f781210f5a 0x10c420d412192e2)) (q (w 0x106e0568bb2841f 0x275a218c53312e1 0x49c55e494981de 0x2af6305897a93af) (w 0x11c423983ff16f5 0xdf41bf865895a3 0x170655585c095b3 0x192a1d2c0330749))))) (q (q (q (q (w 0xb241b24aab95aa 0x1f1419e87e286cb 0xee42dd88a095ab 0x3544b34adb876a) (w 0xfac1ed4adf91a2 0x2bbe1ce859c95cf 0x2bc60a487490855 0x2ffa57ac06f1381)) (q (w 0x109c47d41bd837a 0x2bf656f88dc91f7 0x44408a840b1485 0x2c0e09e81689487) (w 0x28232dc47f0cb5 0x270445b4b078386 0x2c6623f87549623 0x2cae41b81a50ff9))) (q (q (w 0x20e44178ae5107d 0x2cc6609897095cb 0x172a196c32d1475 0x297c29e4b37849a) (w 0x2cee257871c94bf 0x86259fc15f12fd 0x119210cc9290d0e 0xfb42f44b458906)) (q (w 0x2bbc0c443e987d2 0x50c4a4418982ea 0x2d2e01288891693 0x55e03c81571425) (w 0x1e44d380ab032d 0x141c2498398934f 0x11dc29e874b096a 0x6ec5a5811d0316)))) (q (q (q (w 0x291c0da815713d6 0x944d381b90336 0x16720abc59d1292 0x167403c8ae301de) (w 0x1714444415782ae 0x2524012811d028a 0x6d43e8880f0916 0x2d244d3819b0376)) (q (w 0x16740128157081a 0x349c52f89a082af 0x62c5714399916e 0x2ef41c28bc5031a) (w 0x944438b6f0e5e 0x2d34118893c8317 0x174c66086170556 0x221c45588b70732))) (q (q (w 0x131c4098847004a 0x1fd419e891d12da 0xc3c638819b116a 0x25621ccc8b11a32) (w 0x22c41cc88b71a4e 0x39c3a689db0316 0x22d468c833d098e 0x1f540da819b197e)) (q (w 0x31c40dc87f50376 0x39e2ce8157061e 0x14945fa84270f0d 0x25dc43441578a3a) (w 0xe9443584f10596 0x21040ab8ab910da 0x66c32487ed10c2 0x6d440581bb0f9a))))))) (q (q (q (q (q (q (w 0xc3c01288590192 0x10454441578736 0xdfc49e849b0876 0x174c2b181810b5a) (w 0x13c44d8839b004a 0xcf422186170c16 0x14cc4f6874b0de2 0x19243f688611082)) (q (w 0x202c0dd87cd0336 0x9442c80c9036a 0x21b40ab8867061e 0xe6c42e886b0736) (w 0xcc166859d01ce 0xcc51740e78b3a 0x39e073817502af 0x15c20c0c1bb0db1))) (q (q (w 0x62e5ac84a514da 0x70c15e834f0761 0xe661cf8a02861f 0x29ba221c39b12d5) (w 0x10d40734563804a 0x1b664bc80e6886b 0x5323e6c95d01cd 0xe7c4e5414d873e)) (q (w 0xc9e0ba832690b3 0x1d4a42ec02513f5 0xe7c4b94753873a 0xe761ce8ac0927b) (w 0x1512000c0030001 0x940904003873e 0x15161cd86828243 0x21cfc39f14f1)))) (q (q (q (w 0x148c3cc4001800a 0x175e1bc85d6800b 0x157a341c735107d 0x20f204dc93b0136) (w 0x178457647298e52 0x20fc261883c8e6b 0x21d2261c7e91062 0xd2a3ccc7f701b2)) (q (w 0xd2e41887f7034a 0x2f5a4acc33d0ec9 0x221a113cbcb044e 0x257641788a9025a) (w 0x181a124c2491561 0x2cc24b5c4a905c6 0x30544624973945e 0x118a4bcc8b71622))) (q (q (w 0x4c32649b182f2 0x1d9448386329397 0x20f2483c9031222 0x4824f5c837165e) (w 0x26d43e041218a4a 0xcc51849ed9366 0xf261e484de93f7 0xb1a26fca770309)) (q (w 0x245c3cf42c781ca 0x280e29188b68f3f 0x22a232dc33d0cb5 0x11fc69a4a039406) (w 0x18aa509c5ef0bd6 0x13ae27584f3067e 0x139c27680f11979 0x131c23e8c7e81e3))))) (q (q (q (q (w 0xadc52a44f389a2 0x88c08842b38566 0x18ae05680a706ce 0x20ea517c0c3061d) (w 0x30841998561124a 0x66c68b883d0762 0x28bc41f82b30b3a 0x297e1c48d168567)) (q (w 0xd42159c1d90565 0x66c01983b104fa 0x345c15c8a5f0566 0xec41a68aa484fb) (w 0xe141c38a548567 0x9f415c8a2f0566 0x31c581427d8336 0x283650686f88567))) (q (q (w 0x203a517c41508c5 0x30a4444812318a2 0x29b611d861a94bf 0x162a537ccdb10e9) (w 0xcc40647798ef2 0x279c45a4a77867a 0x2b0651e802694f3 0x24ec61d8525065d)) (q (w 0x6ec61d432f8abe 0x29dc3f34ae3836a 0x85c106858c94ef 0x5464f866e95db) (w 0x61c0c28a6b0052 0x1a9433f80f7051a 0xa603082a9139e 0x26d455c81510119)))) (q (q (q (w 0x1372046c48b0cfa 0x2b2a07bc49d09ee 0x159c4474151893a 0x300c43e466f9122) (w 0x2dcc20283ce8cfb 0xfce1f984be94d7 0x2eca122c6c10489 0xe1467444bf85c6)) (q (w 0x11161c284449597 0xe02581c133145d 0x1c4c38084950e4a 0x176419d8c8f0d56) (w 0x2af4319826505de 0x1d643cb860b16c2 0x2c92392c7c10e82 0x27aa251c4a31686))) (q (q (w 0xf1447149eb93c6 0xf1646e88e911d6 0x2c4602a82030b91 0x2be05780ab1491) (w 0x142c28484b10931 0x26bc3e08a8d0e82 0x26c4284449981ce 0x26c623988128a17)) (q (w 0x2a3628e851717ed 0x1c6439983bd1255 0x170a1dec5050cbe 0x139c57f4505831e) (w 0x2c6c1f445c38a56 0xfa634a84ed0b56 0x24fc2558a6505fd 0xb6c0a886268957)))))) (q (q (q (q (q (w 0xb6e25485ff0c0e 0x181e2cc822b1615 0x26c623b847f1361 0x299628e8b2317ed) (w 0x2c2e23b8c7b017d 0x202c58589a30e75 0xdd45a6880f0476 0x174c4108a651476)) (q (w 0x1d643d487c1136a 0x103411889290eea 0x24a43ba8a890b7a 0x25c2585c5650ba6) (w 0x1dc2e38a6517c2 0xa8c14f829b00f2 0x29963ac877f0bde 0x299405f80771361))) (q (q (w 0xf440f281ef1016 0x240c51f895f0b1a 0x1684019880d0aca 0x20742b7881b1042) (w 0x26c616d88131616 0x2e942ed8c8f165d 0x2cd42f485a90e26 0x1dfc3cb8a3f09da)) (q (w 0x1d6448189bd0b86 0x205c2b7881b0b42 0x159441088111012 0x11fc019880d05b6) (w 0x24bc5444a659362 0x1df43ba851d17ee 0x26c4532881d1252 0x208c16d85651042)))) (q (q (q (w 0x3240dc8a7285b7 0x24be012880f0066 0xcc1d2897714e5 0xb6e16d8025101e) (w 0x1d7c39285e312f5 0x208c65c8bf7100e 0xcc4978543101a 0x205c25380b3102a)) (q (w 0x207c41088111012 0x3943d580e505b6 0x1c964108aeb09da 0x2b5a3afc4930921) (w 0x1dfc3cb82e91612 0x1d645b08abd0922 0x154c07284dd0926 0x32e427384ed0aae))) (q (q (w 0x20444048aeb1046 0x139441082db103e 0x24bc57542e98e4a 0xcc06442e985d2) (w 0x1c96012880f0336 0x29cc65c8ae31239 0xb6c53b80330192 0x9440782e91042)) (q (w 0x24bc39280e708b2 0x2d6c58b8c8e8e4b 0x11fc57f85c318fe 0x16ac3d4877f066e) (w 0x24be3ac87970c62 0x1d2c2ac85e31579 0x52464249b18eb2 0x17b405f830f03ee))))) (q (q (q (q (w 0xdd41bc825f101e 0x2d6c647864304aa 0x26c45fb852b18fe 0x1e5c3d486310b56) (w 0x1d6453b83370efe 0x20344118cb90ac2 0x207c17487250066 0x202440b882105b6)) (q (w 0x1d3c2e542559022 0x110c6558c8085b7 0x15aa174c23b068e 0x75435d8cab0a8a) (w 0xba415282a70cb2 0x20fa174c23b18da 0x36452b43478e76 0x164c05684e28e4b))) (q (q (w 0x7522c9c5ff0c06 0x168c2d287130c32 0x3245118ac88b47 0x1d3e61f897c8c33) (w 0x13a405e86110d5d 0x1f0c1e98b551502 0xe6c16644e98902 0x21aa357c03302ae)) (q (w 0x1fb401988570cb6 0x66c07386af0c92 0x194a404c0330c32 0xf441de85f10aea) (w 0x28bc1af812500be 0x11443384150df2 0x210442d874b096a 0x3024240853d1016)))) (q (q (q (w 0x6d45fb80e70376 0x55c30c819b09fa 0x1abc019880910ca 0x21a42b7896a877b) (w 0xef443584f10596 0x120429e880910ca 0x2fdc07381bb1812 0x21843a7819b09fa)) (q (w 0x202c32487ed1082 0xcc30c81b50d5e 0x93464642cb82ae 0xef616580330192) (w 0x66c0dc89d90fe1 0xc92329c03310de 0x22544378b9d067a 0x2cc5154325804a))) (q (q (w 0x6a42a180590fa2 0x194c19280e90dbe 0x39c44a860b08fe 0x224c0ab814b0066) (w 0xc9629182cb004a 0x15bc0a884a9151d 0xef4446888f064a 0x6d45f64325804a)) (q (w 0xef4404c80f0d5f 0xc960ab8025064a 0x39c22c8ac30331 0x150a1dec15701de) (w 0x13a42a487f1023a 0x12d43e1846507a6 0x14f43a5874d008a 0x148c0ab81ad0096)))))))) (q (q (q (q (q (q (q (w 0x1204012888b108a 0x2fbc449880901ce 0xef402c80730fa2 0x11640ab802501de) (w 0xc942c482cb01ce 0xbf422285728097 0xbf61268a0b072a 0xa4c2b9818d097d)) (q (w 0x12c0648c4105fa 0x55c27e83250b12 0xb2c01980e708b2 0xf4407784e08097) (w 0x148c57b8ad309ca 0x174c073841502ae 0x940258891031b 0x194a1dec59f064b))) (q (q (w 0xdd412c83b10936 0x223c54485bf000a 0x16b4291877708fe 0x10540ab83250b42) (w 0x22442e9889501ce 0x812002c0250096 0xad401982a10b2e 0x23c454483d10aca)) (q (w 0x8c43bf80450de2 0x1f3436c89a100b2 0xa8c15c87d10906 0xb2c2e983bd000a) (w 0x940258891082a 0x160ab804701ce 0x3fc02e80bd129d 0x401185af011e)))) (q (q (q (w 0x13c447240238af6 0x8541be843a808f 0x191c00980390262 0x28a456d85bf0bda) (w 0x276c1af8a2f0df2 0x11425a86f10d0e 0x943a587510e9a 0x12c165828102ea)) (q (w 0x32fc27e81b517ee 0x1406484590376 0x10542bd81570066 0xfdc02ec5d301ce) (w 0x12c0738047011f 0x3240da8bf70336 0x13f40ab8033000a 0x12c0c68046817b))) (q (q (w 0x1740c640bd817a 0x66c02587ff0a7a 0x13f40da8bf70372 0x39c22c81bb197e) (w 0x55c01980050192 0x193406d80f880bb 0x66c04780e681b7 0x1406481b517ee)) (q (w 0x23e27e81570066 0x2a5c38781251395 0x193207cc0e70b8a 0x1c4c1f6892700be) (w 0x36a02fc57b0966 0x105c02f8bc3029e 0x196433080f9081e 0x19041bf837d042a))))) (q (q (q (q (w 0x32fc0cd8685126a 0x17405e80e708b2 0x2284427887d0af6 0x1d2c02287570d22) (w 0x207417c874d13b6 0x12c04781bb0fbe 0x1406481b517ee 0x17e27e81570066)) (q (w 0x16c200ec01d00ad 0x3fc2d1861707f2 0x2b6419a80bb036e 0x197432f876b0cb2) (w 0x15e2bd86510c9a 0x39c20b81250b89 0x21f405e805681b7 0x176c34888a1109e))) (q (q (w 0x17c2f2801d0bb2 0x2fdc17c87570cfe 0x36c02e87df09fa 0x12c0da808f103a) (w 0x39c22c81bb197e 0x14064819b02ae 0xce4011401d8066 0x17c2ec85e5003a)) (q (w 0xbe43ab867f0d22 0x213c450881d0fbe 0x66c025808f10fa 0x32fc27e81b517ee) (w 0x32407384590376 0x2f40ab8033000a 0x2ec043401d80ba 0x4326865915b2)))) (q (q (q (w 0x419e88e48003 0x176415686910d32 0x36c5ca87570bb6 0x20743ef82f90d8e) (w 0x21f442788a11196 0x17405e801d031a 0x12c0738459197e 0x6d45fb81bb0336)) (q (w 0x55c01980050192 0x7cc427400189fa 0x1aa200ec1c70396 0x16ec0e38041163a) (w 0x1aec35e856b0b7a 0x168415786d10daa 0x276c12f82150af6 0x24643aa873b0eea))) (q (q (w 0x31fa011c5d31252 0x12e2af893b090e 0xa5202bca270f09 0x2d3202ec24d05b6) (w 0x15cc1268b6f0e1a 0xe941b7405f80ba 0x10aa043c0251126 0xe6c434805f016a)) (q (w 0x4460803310fe 0x39c22c808711d6 0x23aa043c0251126 0x2bbc0a388c10002) (w 0x224c043803310fe 0x6ec0ca4087804a 0x6ec3d1408f80ea 0x2ae40da8c228177)))))) (q (q (q (q (q (w 0x2ec3f080cf0326 0x2b405a87c1136a 0x2bf205ec0870286 0x21fc043855d0b2a) (w 0x36e15480610066 0x146c28e840d0fb5 0x207c33888c10a2a 0x184c06c8801037e)) (q (w 0x184019887f010e 0x36c45989a50336 0x2d4058883b10d2 0x66c05e807b0fc2) (w 0x36e06780da81f3 0x26dc07fc33d11d1 0xcba092c03310fe 0xc411281fd0976))) (q (q (w 0x44408a840b09ca 0x2302098c08711a2 0x2bc44d287c11606 0x4c45498b3311c6) (w 0x22cc06781251002 0x1ec03080f901b6 0xb0443480870fc2 0x2b405880bd1076)) (q (w 0x1bca06dc0a7016a 0x23a42ba86070f56 0x2a4c1a78b330402 0x3e601980870666) (w 0x70c07c822d02cd 0x49619986e681f3 0x3fc06c80870dcd 0x29c06d80f91002)))) (q (q (q (w 0x2c405682d7016a 0x20ec160803310fe 0x23436640bd817a 0x1841548781029a) (w 0x1a94043864a811b 0x3e60cf899281b7 0x1c341d183a7045d 0x1eac4f0861c81ff)) (q (w 0x81c07f836f0166 0x22cc4b388dd0b66 0x60c02c806f01aa 0x3e43f080cf030a) (w 0x21c46888cf1146 0x23a405e803310d2 0x4f449b40db81b6 0x36e05e80db103e))) (q (q (w 0x46448b84a71499 0x21c468818701aa 0x9dc46e40f9819e 0x14f40f788b308ee) (w 0x7443a5828f07ee 0x16407c86a11202 0x23040158c050e6e 0x14cc04681230fc2)) (q (w 0xea41d183a70462 0xdcc40f83870e1a 0x23ac067893706de 0x21a404380db023a) (w 0x23605e803310fe 0x20ec06dc1b90d61 0x3642ae408d811a 0x2004019887f010e))))) (q (q (q (q (w 0x2ae405d87e081f3 0x2ee04387c1136a 0x6ec3f0848b1275 0x20ec47484f10f46) (w 0x234400808701f2 0x3fe154893c81f3 0x23aa07cc0cf01f1 0x4e432741198a66)) (q (w 0x33c05d8119103e 0x1eb205dc0f900b2 0x67440f8389121e 0x2f4043864b0d4a) (w 0x33c019887f01b2 0x23440080bb1076 0x4743d641199182 0xff439b4131810e))) (q (q (w 0x2f446881190262 0xcc43f80d900b2 0x20ec03780cf1166 0x200443480f90176) (w 0x12e437a408d811a 0x148c2e9864109da 0x23ac02581550932 0x237439881ef11d2)) (q (w 0x19c56f80070cbe 0x28fc4ed8059001e 0x246459f87ad135e 0x228c42880cf1206) (w 0xcc43f8087119e 0x20ec434812d1166 0x2ee460808d1126 0x8e411d83ef1675)))) (q (q (q (w 0x157c4d782290dae 0x2374292854512e2 0x4740d88b93103e 0x1b7c07480590326) (w 0x21fc04388cf0372 0x2f645980cf0066 0x23aa07cc4f111d1 0x33c04380f91536)) (q (w 0x200205ec0bd1002 0x2f446040f981f2 0x23444988690176 0x207c29283f68177) (w 0x1f044da80cf0d5e 0x33c65840bd810e 0x98c460808d1126 0x21c43480bb0f82))) (q (q (w 0x46405e883a8233 0x1caa05dc8c10176 0x14cc40f80bd8276 0x24ec07c80bb11d6) (w 0x11fc04380cf12e2 0x10cc1f589c281f3 0x27041fb8a51096e 0x327c037847f13ce)) (q (w 0x4cc4da80dd030a 0x33c3e0855d04c6 0x214407c883b00de 0x21fc04388cf1146) (w 0x21a404688930066 0x207c05e883a81f3 0x122c29f84310052 0xa604388a310a2))))))) (q (q (q (q (q (q (w 0x46627280e50e0d 0x2c8c636842711c5 0x147463c875b0ad6 0x46449d855f090e) (w 0x21c46788a30b12 0x4664cb8775019e 0x99c033806b0c09 0x8ec15282a70a8a)) (q (w 0x15cc2ef88e3078a 0x287441d811911ba 0x214401487e10386 0xcc43f88cf1146) (w 0x2ec07c88b3019e 0x224c4cb86870c96 0x21a43e089b511d6 0x122014c087011a))) (q (q (w 0xa2c30d8269006e 0x19dc2f386610466 0x24ec02582711322 0x185c31c863d0a76) (w 0x13c419e85330a5e 0xa44008c4d13be 0x1a1c0e889b51222 0x23ac4cb87c11206)) (q (w 0x23444980cf11d2 0x228c428803310fe 0xa64348087119e 0x24ec28f847d0e25) (w 0x26d452c84ef0abe 0xf8c46e40498f82 0x147459e89c0811b 0x147454284628177)))) (q (q (q (w 0x3e628d8515081a 0x10343a58a250a21 0x4740c286cb1202 0x11fc21840f981f2) (w 0xa42458a048233 0x20ec0318b448263 0x2db40d880231166 0x165c4008aaf07a2)) (q (w 0x23a419884f10c52 0x10c439d881f0b3e 0xa042ba88e311d6 0x24ec49482f50052) (w 0x224a011c0cf010e 0x97c14a81d506ee 0x8542f2864306ea 0x4e601488cf10a2))) (q (q (w 0x317c1618b5b11d1 0xcc02f887f1126 0x21442f6863f0bb6 0x1dfc01482811146) (w 0x21c48c81d30eb2 0x23a20a6c8eb0b6e 0x1ea40a681390c52 0x8c49d84b70eb2)) (q (w 0x25c44518c790d82 0x23ac46780cf010e 0x224c1618c5e8273 0xa04019805f10fe) (w 0x24640e985b70052 0x2c24474405f810e 0x98431c805f0cc2 0x4e42f485ef0c7e))))) (q (q (q (q (w 0x214463c8c7f0d82 0x240c48888cf1146 0x21c4b887590efe 0x8e4758023019e) (w 0x24ec01184ed11d1 0x22ca011c0cf010e 0x23202fc02308fe 0x11cc0f283d102aa)) (q (w 0x28fc0148077053e 0x4c423b80871206 0xa602f802311d2 0x8c014848b0fc1) (w 0x934538829a8047 0x18c41a402980ba 0x43fb405f9472 0x12942a64087900a))) (q (q (w 0x2d82067c023011b 0x182c557413186f6 0x53655f835e8273 0x53e4e28c470681) (w 0x59e28f85211385 0x1fd20c6c23b04cd 0x29240cec40d15ea 0x1f04099813f147a)) (q (w 0xb0c174419f894a 0x6344e787750592 0x8a0dbc64b1252 0x1e9424841f396b2) (w 0x6720fec2c906ca 0x17dc2b2854f0bbe 0x1f04481813312d2 0x344c4df419d8fda)))) (q (q (q (w 0x2a2a103c0330336 0x1892116c30b027e 0x8b6116822f964e 0x8b6116838f045d) (w 0x1fb40f4819f0ffd 0x1ef431183b10572 0x8b428e85370e0a 0x20140198b9d0c12)) (q (w 0x67e0cd8bed0fd2 0x1294116c7831429 0x129c49c422f8ff6 0x3540924261815a) (w 0x129c0658a15061a 0x1fd2065c5390ff6 0x496272840515fe 0x1fc416482610195))) (q (q (w 0x32e3f780230a6e 0xdbc160875f1589 0x1ffc09280cb0282 0x8bc011860b03d2) (w 0xcc4018805173a 0x14e43fd8b430a3a 0x139c5ad89a28197 0x158431985570aa6)) (q (w 0x1ea43cb874b0c16 0xb240ce41258eb2 0x1aac380838106a6 0x2d844bd87ff04ca) (w 0x52c3fc87eb03d2 0x67630580330fde 0x6742aa852b00ad 0xcec1d882a30572)))))) (q (q (q (q (q (w 0x1fcc3f581250666 0x1fbc0cd8805173a 0x32c59380230066 0x67c5f687e91006) (w 0x8b202bc2e50336 0x129459380cb8a72 0x2c3c2cc419d8ff6 0x4944838969058a)) (q (w 0x674011860b1206 0xec4199821d0456 0x15c4018207057a 0x2e743f787f30fd6) (w 0x2fb43f488050066 0x23202bc19f0336 0x2361ba84a50196 0x2d842fc811d1681))) (q (q (w 0x8c30582c91372 0x240c3358969011a 0xe243f888030c96 0x1fec0cf805706ea) (w 0x20140198b9d0fde 0x8469840578336 0x345a02bc19b00ae 0x15e0cd80570042)) (q (w 0xafc09984e509a5 0x2cc3fa847f0f82 0x65c0c9805900ea 0x1f9c68b852501de) (w 0x1fdc0cd8033173a 0x27c4528408d80ae 0x124c09984e501aa 0x8a43e08aff0312)))) (q (q (q (w 0xcc3f7806f08fe 0xbbc32c40cb8fd2 0x181465389850636 0x151415382570472) (w 0x2a543fe8c550b2a 0x1fac0c480d501ba 0x192c35187f90fe6 0xf440aa8802832f)) (q (w 0x29043fe81ef08ea 0x1424206819700b2 0x1f0451f84930e82 0x2e743f789030452) (w 0x1fdc096819b0066 0x2e7406587f500ae 0x1fdc096819b0066 0x2345f687e900ae))) (q (q (w 0x1acc01140cb8336 0x67609689b9032f 0x241c15785a10c75 0x1a9c5af86d30ffa) (w 0x824115821d17b2 0x1d643bf87f90fd6 0x2e7a0cfc3330fda 0x494011819f1546)) (q (w 0xddc1d883330f16 0x124c0ce837506f2 0xae440285230452 0x20c3f987eb0fda) (w 0x2fb43f4812d06a6 0x200c02b87f71232 0xcc5ce87ef011a 0x34f4065419d8336))))) (q (q (q (q (w 0x32e02b87f7033a 0x6763f180631169 0x1f5a0cfc59d1275 0x1f8a07fc83101fe) (w 0x2602103c83d034e 0x1884011422d8502 0x9863008022845f 0x2f220afc15f0309)) (q (w 0x98c0c280590066 0x1164073811d0f82 0x9962c48143107a 0x20f413281a11041) (w 0x237a132c13d0286 0x20f2132c2651726 0x39c02c8079030e 0x64414d426988b2))) (q (q (w 0x64610d88d504ca 0x245c52686dd0abd 0x18ac08b819b09ca 0x39c46a80d91006) (w 0x45e05380b508b2 0x66c0d181111005 0xc8c372826304d2 0xb0405680a7022e)) (q (w 0x11640738b4d06e6 0x1f8c03c883d0446 0x99410f81e500ee 0x6440fc88810436) (w 0x9cc54a8ab0822f 0xb7405680b5072e 0x9945a6837314d2 0xae43f14117822e)))) (q (q (q (w 0x68e2668b288323 0x7e64728c071185 0x2d405681171329 0x1cbc1cb422386e6) (w 0x88a132c24d14d2 0x996126826516de 0x1f0413181a10309 0x47402c813d1042)) (q (w 0x55c1328143107a 0x2202132c2650286 0x230a134caef0066 0x6d441084350cda) (w 0x239402c80330192 0x1f8c13480e708b2 0x99413480730286 0x10ac05a8a088193))) (q (q (w 0x120c33681f884d3 0x1cc0a188b50fc6 0x324132805900f2 0x9940a4866c84e7) (w 0xab65c4802284ef 0x32402c847f03f1 0x7e61328277116a 0xe2a13bcbef0045)) (q (w 0x136427186030346 0x25aa0d1c2e30952 0x7e413283e30ae2 0x174c47641a38346) (w 0x159c49487750b7a 0x262446f80c90046 0x23940d18575052e 0x7e408b823104ca))))))))) (q (q (q (q (q (q (q (q (w 0x68e3d584d08193 0x57a0fcc4150a15 0x1444b415f80de 0x25ea002c025141e) (w 0x2aaa132c5270bb2 0xe6c1b282c9050e 0x1ed40328bc0852f 0x182428e847a855f)) (q (w 0xb2e25280228587 0x8a16cc2d90045 0x180c01142dd8bfe 0xbe62b7802285d3) (w 0x8a185c5f10c45 0x17c42ba42e385c6 0xcbe24e8022864b 0x8a198c4a90045))) (q (q (w 0x28f4011433992ee 0xe5e2f8857286bf 0x8a17fc2ff0045 0x2c3401143a7951e) (w 0xf164778022877b 0x8a1e9cb790045 0x2c9c01143f9978e 0x102e5cc8022880b)) (q (w 0x8a207cae10045 0x17c446c441792de 0x10ee2f88946886b 0x8a23aca610045) (w 0x1324011447b89ea 0x63e0c780228907 0x1bca24cc9c70045 0x17f4011449b8be2)))) (q (q (q (w 0x129649f8022893b 0x8a013c0270045 0x128401144a9924a 0x12ee4ab80228943) (w 0x8a264c7bf0045 0x1dcc01144d38cca 0x13a647a802289b3 0x8a18fc5f1063d)) (q (w 0x17c463344f596be 0x62e0c580228a17 0x8a288c6690045 0x2b04011451b959e) (w 0x14de4b580228a4f 0x8a29dcacb0045 0x164c0114445888a 0x141628280228a87))) (q (q (w 0x8a25fc4bf0045 0x3dc011415182a2 0x8e255802281ef 0x12fa014c5f10051) (w 0x1cbc4a98b6f072e 0x174126814314d2 0x21d400088828957 0x15361d4840a8a93)) (q (w 0x9a625587b904d1 0x1641398b7512f1 0x274c3a5804505d6 0x2fdc4f68549010e) (w 0xcc4a48cbf04d2 0x6ec0da819b0956 0x21e3d1854d0372 0x9a600085291419))))) (q (q (q (q (w 0x10aa043c143010d 0xc1c06942738596 0x2dc08484cf02ca 0xb8c205833109ba) (w 0xb4a05bc0ef0f46 0x49c294837b133e 0x24a42b38c9481a7 0x39c45788b10213)) (q (w 0x294c61e85bc824f 0x217a0b2c9290eea 0x6436801f0002 0xb4e448894d111d) (w 0x30da183c9450bd9 0x1643cd440b8b42 0x133e4f388868957 0x153640e81a11071))) (q (q (w 0x157a2a9c2c90919 0x6ac4f0456b8a3a 0x18c410b84410adf 0x1d64177837f0f2e) (w 0x220c3c4856116c2 0x147442188771102 0x13ea2b9c80d09ca 0x150404383c70c92)) (q (w 0x13ee2b984cb02ae 0x118c20687870a91 0x194263874b008a 0x1b240dd87cf0902) (w 0x9443784e510ae 0x196564819b01ce 0x1942b9c08702ad 0x196012886f09f6)))) (q (q (q (w 0x13ee03284e50abd 0x203427d85331105 0x20a406d87ee89f7 0x203427d81a10356) (w 0x13ee1e38b1481b7 0x220c098c5330261 0x203406d886f1102 0x2a40b6406580ca)) (q (w 0x303c1c480650282 0x1fbc0d2856b00ca 0x5ba06dcac909ca 0x14e45c0844b0712) (w 0x50443c891709f2 0x18c206dc0db00ca 0x2edc44187891362 0x1e5c4408ac909ca))) (q (q (w 0x36c43a8ac90eb2 0xddc22040db9052 0x2d84318821706f2 0x210c43b87890ac2) (w 0x694441888109ca 0x1d642af87970897 0x20a456484e50a3a 0x157a2b5c0db10de)) (q (w 0x1d643cb84e50896 0x176c321444b9592 0xfc4389866106f2 0x21dc0d2833f1276) (w 0x85c3d488711086 0x13943ac87970c62 0x1c2c3778a7a867f 0xcfc3dd85ab0e26)))))) (q (q (q (q (q (w 0x14bc2958631042e 0x112c44187890ac2 0x1394438884310ee 0x1d643d487971102) (w 0x20a4564890312d2 0x2f3206dc0db10de 0x6844144217834e 0xb1c19fc80d059a)) (q (w 0x2e2c0b081728897 0x21e41a6834f1776 0x434083833f0336 0xcfc43c8917009e) (w 0x2c417441078896 0x2f6a295c0b3021b 0x15d6225833f009a 0x2e2c2c9c0ab02d1))) (q (q (w 0x40c19f819b069e 0x44a081c5750896 0x66c0838103018e 0x31c0b44103867e) (w 0xcfc5c5833f0336 0x2e2c0b183b0820f 0x66c08380ab0166 0x244049802b067e)) (q (w 0x2e2c19f40918206 0x382083c1030056 0x24419f819b026e 0xec404a859281c3) (w 0x41c0cd81050202 0x3062080c103067e 0x5a408080e10ad6 0x3860cd8107067e)))) (q (q (q (w 0xf3c4b1844708e1 0x244070802701ee 0xb443c833f1686 0x290a048c1010206) (w 0x244027804d17b6 0x40419f819b10f2 0x42c5dd83b08123 0x38619f819b019a)) (q (w 0x13404a8bdb0761 0x41c070809102e6 0x24619f819b0206 0x24604882170f9d) (w 0xfea070c2c105d1 0x24604887ef059a 0x1562080c63912e1 0x1842ca410388ee))) (q (q (w 0xc6c17689cc820b 0xc74645831a820f 0x58e14b81888217 0x19640f382a70519) (w 0xa2a0bdc17b194e 0xd64177838304be 0x15a412d85f683cf 0x79c1a087910466)) (q (w 0x7b432e875b0e06 0xc8c094817903de 0x273c16481630dce 0x25a4325866b0d46) (w 0x28842fb41e79206 0xbbc17b89c503db 0x8e432e817b0eb6 0x12344dc83650466))))) (q (q (q (q (w 0x25a40f380dd02ee 0x192c48189cf0d46 0x2b423d41778592 0x79e43c81f3094a) (w 0x16461689e910ad 0x1094439818b0172 0xffc26683cf0842 0x138c23a82e907a2)) (q (w 0x2ac058882913f6 0x103408e8499028a 0x21e404884bb0a2a 0x182407040b98596) (w 0xdec4f282d101c3 0xf4c441809110de 0x2dec4068527023a 0x19ac28e82cb1686))) (q (q (w 0x21e405c8abb0eae 0x62e04884e510e6 0xf1c265814b0a81 0x2aa20f9c0b90316) (w 0x1034544887d0b8e 0x20340a0888306be 0x1bc40f3856503e6 0x13944398abb0e96)) (q (w 0x2444f641f38122 0x13e428e886f004a 0x62e0f980b90316 0x11ec06a80ef1599) (w 0x13443ab86a50a1e 0x1474272809110f2 0x62c22c80e70172 0x51441441f380b2)))) (q (q (q (w 0x7cc1af811d030a 0x1a9447c8ad100b2 0x24443c84d10eae 0x39c05c851d09ca) (w 0x15c20c5c18b08b2 0x79c1658ae9015e 0x11d20f9c18b08ea 0x13ba10bc18b0156)) (q (w 0x11e403680690cbe 0x1d2c478846709a2 0xa5e350890105ea 0x27ec3ac874b07ed) (w 0xa5c1cc8857097e 0x244438884310ee 0x3541e880b90a3a 0x10340f983c510e6))) (q (q (w 0x3bc41480e50fde 0x62c23a821706be 0x1ecc4da83f6842f 0x21cc28e80910c8a) (w 0x2d0c406837b03e6 0x79c2b883e11106 0x2e443c818b078a 0xb0401a8bcc852f)) (q (w 0x21bc14b860905d2 0xb2c438884310ee 0xf844418b43101a 0x62c1e281e70ae2) (w 0x23f410b80b910f2 0x7cc0c58475042e 0x70424587ce806b 0x139449d806501b6))))))) (q (q (q (q (q (q (w 0x2e603286af0122 0x19456481b502ad 0x29c0b640658172 0xe6c2a440b986de) (w 0x2444f3887281b7 0x53e164814e8317 0x4220f3c1b91439 0x21c43141f38ba6)) (q (w 0xcc43c89ab0736 0xa5e0f28598842f 0xbb62c2858113ed 0xcfe28880b51991) (w 0x165c45683d104f1 0x160c2c088c91402 0x1c4c647891284f3 0x1c2c38183808683))) (q (q (w 0x2a7c208812304be 0x29fc1148a5517be 0x3324249808704f2 0xcb458286170c2a) (w 0x15dc45d852303d2 0x1dfc46a8353113a 0x24a417a87590f52 0x77c0ed89d10ba6)) (q (w 0x2c1420b427983c2 0x76c4e885870b02 0x1ea446a81e103be 0x31641b843818eb2) (w 0x20641c481410e86 0x1dc41c0851d0a66 0x76c4e885d31232 0xc6a1c0c1e103be)))) (q (q (q (w 0x2a7c1608b351282 0x14442d081ef17be 0x7a45828c570c2a 0x9e4291801f168e) (w 0x16042e983811176 0x227442585830aee 0x76c4e8803310f2 0x1dfc46a81e103be)) (q (w 0x192c35187590f52 0x1254276871284f3 0x11dc16e865f0ab2 0x29742398493006e) (w 0x22ec39a852314fe 0x15dc1e685870b02 0x76c4e8889d1096 0xb7602c81e103be))) (q (q (w 0x11fc2e183e90681 0x4c16e82ed115a 0xa9459a815507a2 0x151422185a103de) (w 0x14c4118840d18ae 0x2cdc2e585c9003e 0x28fc0428279119a 0x1d2c3bf8797139e)) (q (w 0x1d6432589031232 0x212c2c285770b02 0x27440198879113a 0x23540f081df03b6) (w 0x77c0ed821684f3 0x17da10bc27903c2 0xb2450085670876 0x25a44468879067e))))) (q (q (q (q (w 0x77c10b8be91206 0x9e60ed81e10066 0x263c2d585d71949 0x15dc46a84350efa) (w 0x8543d4889d1096 0x22b45538be91632 0x2234496877f04f2 0x174c0198217067e)) (q (w 0x7840ef81db13a2 0x18cc19d80f084f3 0x1eec55e87970f52 0x212c500892d0b42) (w 0x2fa44468879113a 0x85c19f843511aa 0x2bcc45d85230066 0x16041e68279119a))) (q (q (w 0x7840ef81db13a2 0x15dc497856081e3 0x274443c889d1096 0x76c0f081df17d2) (w 0x85c19f843511aa 0x9e607888ad0066 0xcdc3178ad7154d 0x170c43c889d1096)) (q (w 0x7840ef8be913a2 0x1dfc3cb8b0903b6 0xcfc21a888d125a 0x22b423f8033042e) (w 0x235413c84ed01e2 0x271414b88c881e3 0x1e5c35180f1165e 0x235421a892d0c96)))) (q (q (q (w 0x85c4468be9067e 0x77c0ed858103c2 0x3c601988790b06 0x1572082c2a90209) (w 0x122c1a341db80c2 0x5aa0efc8390f92 0x69c0ed41e1837e 0x11c3ff41db8fba)) (q (w 0x304c0f4883e808f 0x9e619280d6842f 0x1f2c3ef81b70fc9 0xa5e3e887d30fb2) (w 0x21d440685251571 0x13dc4ad42dd8f9e 0x340a176c0f109ae 0x2440f783230592))) (q (q (w 0x1f0413181db10b2 0x1cb20edc9030dc2 0x20dc414882b03de 0x76e48186e103b6) (w 0x220a19fc1551129 0x24443a886f02b2 0xabc23441599052 0xf3a157c6f70c96)) (q (w 0x3c448b434181e2 0xe060788a1a868f 0x78a1ccc0f1074d 0x3c447c41e381e2) (w 0xf1e0788b42874f 0x281a1e6c0f112cd 0x3c45bd43cf81e2 0xe56078839487a7)))))) (q (q (q (q (q (w 0x11ea1f0c0f11429 0x3c45c043e981e2 0xffe07884c887f7 0x2b420b0c0f102c1) (w 0x3c44b1441181e2 0xff607883fc882f 0xbf2195c0f10655 0x3c425142fd81e2)) (q (w 0x10ee0788a6a886b 0x2842078c0f10f3d 0x35c65f444b83ca 0x3ec1f980fc88d3) (w 0x2f2c41b43f3886e 0x16f42cf85a10aca 0x20e441f8bcf15ca 0x24643b887590efe))) (q (q (w 0x29545a682310b3a 0xa560618295130e 0x50412f813907fd 0x31e440381d5071a) (w 0x16ac2d685331826 0x209439d87550efa 0x20fc41688330b3a 0xa5417281d91072)) (q (w 0x2e1212fc7a1105e 0x4fc0b6429589ca 0x25921ffc3c7071b 0xede1db83b90c16) (w 0xe6c442808710b5 0x27e223dc02515de 0xfa224cc3b90766 0xedc17c44a381aa)))) (q (q (q (w 0x2e141f1835d114a 0x1264544889f1142 0x240c4948a3f0eea 0x229c1cd83b9076a) (w 0x2afc479435d90b6 0x22641cd83b50766 0x26021aec85b06ba 0x257c45243b785f2)) (q (w 0xee41d98903147e 0x227c22c80e70933 0x227c0128498894b 0x1dec56d4499910a) (w 0x23c40f280590bc6 0x1dd42c5859108ce 0x240c4948a3f05ea 0xd741dc83b50766))) (q (q (w 0x12642528899113e 0x12641ae808715de 0x129623d87c08933 0x24a43ba8a89114d) (w 0x69439244bb9142 0x1fcc44d8885105a 0xbb4371841b01de 0x1294131835d079a)) (q (w 0x12645c983e3170a 0x20b400587d28837 0xd7420d807900ee 0x2e1427284a5136a) (w 0x23cc44c435d8932 0x4cc1da83b306ba 0xee41da84bb094a 0xbe4011435d88f6))))) (q (q (q (q (w 0xd7401988708767 0x2e141d389ba86bb 0x25421dcc517076b 0x4ac0c2441b876a) (w 0xd7421f447b80d2 0xfb401f8c9a887f 0xe7c26d84df002e 0xd7423f806f0ec2)) (q (w 0x162c47f85fa802f 0x126628683e0873f 0x1fa21afc42706bd 0x13c42af44a58e52) (w 0x137426589388977 0x9260eb82488993 0x157a1e0c3c10305 0x1d643a584c70ab6))) (q (q (w 0x135e0d2883e899b 0x157c49d85250f5d 0xcc40a8839889b7 0x3541e6415185f2) (w 0x374576831c8733 0x16ec12e8241080e 0x159c2f985030b82 0x28fc37089190ee2)) (q (w 0x101e1ae812b1206 0x1fba000c0db0001 0x36e32487ed0736 0x218442084f11981) (w 0xb341cd886b10da 0x6ec0da8c0904aa 0xcc364861901b6 0x28c2166c57301b7)))) (q (q (q (w 0x38a1cdc03303ce 0xcf448e819b17e2 0x225423f8ba10c16 0x28c444b839b0fe2) (w 0x9406d82cd10de 0x1406dc03301ce 0x21c00040e38066 0xcc06d80e302ae)) (q (w 0x36e01a88748003 0x15cc36483a50671 0xeca071c0010066 0x116413941578002) (w 0x55c0a2800101ce 0x601980e31462 0x25b2073c5710045 0x2fcc3f887d1067a))) (q (q (w 0x4447886f03ce 0x14518874f112a 0x601280e30066 0x11f423d8ca702cd) (w 0x1f0449d855f04c6 0x532002c00106ba 0x42a8816707d6 0x11f457c402586ba)) (q (w 0x37423184670ca2 0xd743e0855d0266 0xbc40c140e38002 0x1f020abc001063a) (w 0x453f42738002 0x29341f08514859b 0xc76000875885e3 0xd9219cc0010abd)))))))) (q (q (q (q (q (q (q (w 0x39426e439b8462 0xa36000828c874b 0xa22145c0010515 0x414742898002) (w 0x60e0008182851f 0x6120c3c001030d 0x419041858002 0xc6e000831a8643)) (q (w 0x1572191c0010645 0xd7411e43e18002 0x119e0008560847b 0x1b9a26fc0011535) (w 0x449144ef8002 0x1436000876489ef 0x192a287c00115fd 0x448145118002))) (q (q (w 0x149e00089188a4b 0x29f2298c0011251 0xd7432a45498002 0x1e1ae80068aa3) (w 0x197a2aec35d0cb9 0xd742ee455f86ba 0x15ae1ae87448ac3 0x270a2b9c35d0e15)) (q (w 0xd74389457586ba 0x16061ae86ac8aef 0x19422c1c35d0c99 0x43d6458586ba) (w 0x164e1ae8aac8b0f 0x7a2cbc35d15ad 0xd745ad401f8002 0x168e1ae89ac8b3b)))) (q (q (q (w 0xd8a2d7c35d1749 0x449d436386ba 0x16ce000890a8b63 0x2532120c35d0481) (w 0xd7438d45bd8002 0x171600089708b87 0x1eea2e3c35d0e7d 0x463e45dd8002)) (q (w 0x17961ae8c788bc7 0x31fa2f7c00116c1 0x43aa45f186ba 0x117e1ae845e8be7) (w 0x329a133c35d04cd 0xd7430245fd86ba 0x18061ae8c9e8bff 0x152a2a3c0010a8d))) (q (q (w 0x437b454b86ba 0x14b61ae852c8c07 0xa1209ac35d0269 0x44d742858002) (w 0xe1ae80028c0b 0x1872167c35d059d 0x126a30cc35d0002 0x44c5449b8002)) (q (w 0x7a600081e88c3b 0x9c2310c0011379 0x44f042718002 0xafe00082be8c47) (w 0x2582312c00113cd 0x4114462b8002 0x18be000873c8453 0x29d2040c0010101))))) (q (q (q (q (w 0xd741ce463986ba 0x18ee0008abc873b 0x2632060c35d0181 0x42e0463f8002) (w 0x19260008a528b83 0x10c2090c35d0241 0xd745f244318002 0x26e000809a8c97)) (q (w 0x862248c0010921 0x453c42198002 0x193e00089ec8c9b 0x2562275c35d09d5) (w 0x459f46518002 0x130e00084c28ca7 0x13ca1a5c0010695 0x44c944f386ba))) (q (q (w 0xd7400080488cab 0x19761ae86da8093 0x12e1ae80010095 0x46207cc00101f1) (w 0x40db41198002 0x413241b786ba 0x57e000815e84cb 0x7f20b3c35d02cd)) (q (w 0x40a641fd8002 0x17e000805e829b 0x4961ae80010249 0x63209cc0010271) (w 0x40ef418d86ba 0x76e00081da83bf 0x4c2157c001055d 0x40f941318002)))) (q (q (q (w 0x85e000821683e7 0x133a2b7c0010add 0x44ff44cf8002 0xcb6000832c8cbf) (w 0x592084c0010211 0x416941658002 0x41e000810685a7 0x5ee1ae800102f5)) (q (w 0x62a085c0010215 0x40bb418b8002 0x4080417786ba 0xa5e00082968203) (w 0x11ea1aec35d07e5 0x400b43f38002 0x11ee00084ba802f 0x13321e0c0010781))) (q (q (w 0x466c44bb8002 0x136e00084da899b 0x13ba000c001080d 0x297a070c50d01c2) (w 0x684090440782ea 0x199623b85f28243 0x1f22334cab90f9d 0x10c441f4297852e)) (q (w 0x3540c34671900e 0x19fe16585148cef 0xca2342c5830ae9 0x4fc61843298b4e) (w 0x2ca408645a787d2 0x436063817303c2 0x434013844d0821 0x30c40d387e5009e)))))) (q (q (q (q (q (w 0xcc452584dd0682 0x201407b883f0336 0xa3a343c5a709ae 0x17343b48231139e) (w 0xbfc2b285710b22 0x2434470801f03de 0x9c2238453152a 0x13c019810d1106)) (q (w 0xf4461881a70fca 0xcc452584e30682 0x201407b883f0336 0x9ca086c05909ae) (w 0x1a1a223c9790266 0x2f4a086c5a7021a 0x143c0bb851d077e 0x6840cd885511ae))) (q (q (w 0x114e0d387e5009e 0x11fc2298a2d08c9 0xbd441f806f1862 0xe6c14e44538a62) (w 0x119444b805902f2 0x2f4a014c3d10052 0x66c04c802b0656 0x1f9402781a5100a)) (q (w 0x266618883f034e 0x147406380b303c1 0x138c27084e50a1e 0x114c00f82b90052) (w 0x14c417a847f009e 0x69c3f281a5100a 0xa60868c31107e 0x7841ba84c1077d)))) (q (q (q (w 0x25e21cdc0c717a6 0x13c02c839b0a72 0x144433580331106 0x27422680988737) (w 0x69c3f2804f0336 0x66c1cd8c31107e 0x1f940d288051862 0xa429882f5034e)) (q (w 0x22dc41f80331106 0x16e41454099821a 0x11fc03784630bda 0x26415182b9003e) (w 0x14c44e7877f05ea 0xa44738511063a 0x220c0d387e5116e 0x1042014c83f0066))) (q (q (w 0x45408881730126 0x27441c7834d019a 0x2660cd82bd0576 0x5a404ec10f1831) (w 0xac063832b0762 0x66c20b80990142 0x2014618804f0796 0x20fc0d387e5034a)) (q (w 0x127c1a040298052 0x30c426e80a9037a 0x135c4028029068e 0xa40d387e48053) (w 0x28b40aa4029907e 0x199c190404f8c3a 0x11d41e880d502aa 0x9741204099878a))))) (q (q (q (q (w 0x3f40048134821b 0x4ac1ae41bd806e 0x266426884c70012 0x98c4da80fd0306) (w 0x2606c81a50d1e 0x97645a833d0fe9 0x143a17ac5830cb1 0xe6e40287f70a46)) (q (w 0xbec09282f9081d 0x8141c783b10666 0x1fac4ba829f1a2e 0x201417281d90066) (w 0x34c2102c8030336 0x1fd4102807900ee 0x1cc03c87d4840b 0x1e623f80f880e7))) (q (q (w 0x7942cc859f04e1 0x144207cc3250642 0xcf407c83c58d46 0x1664344889681f3) (w 0x9c441f859f010e 0x3e406c83c508ce 0x10ea07cc33d064a 0x55a1e5cb8509f6)) (q (w 0x59a207c33d01b2 0x26d41f983c30bfa 0x148c42a88d704c6 0x15dc20c855e8877) (w 0x161c3028509001e 0x9cc3a081230c7e 0x113608e82288833 0x10fc1f0806d0abd)))) (q (q (q (w 0xfcc42188770092 0x1712024c27304c6 0x4cc23c84630866 0x160c0b3443384e6) (w 0x23c4231801307d6 0x18ea21fc3f30a02 0x139c19c44538a46 0x15d2280c5750983)) (q (w 0xfcc2fe800509ce 0x20aa002c27304c6 0x69441e453999ea 0x119c26b45999006) (w 0x135e0198091067a 0x132459583f90941 0x2b1406a85b31272 0xb2c17480e10582))) (q (q (w 0x38628886a30122 0x33c070825f1055 0x147431e8c1315ba 0x143c33586091656) (w 0x20bc28886510c42 0x2442cc833d1842 0x308426b81a5107e 0x33e01981a50b32)) (q (w 0x1f8c56a84f104e1 0x2bac5fb82be81c3 0x33c0d5819b17da 0x6ac0cd80208357) (w 0x13c432840cf819e 0x97e0cd8bec8357 0x33c68b80ed189d 0x129c09f8a4881db))))))) (q (q (q (w 0xcc4233883e857f 0x308430e8b2b152a 0x97c2cc833d034a 0xcc04880cf01da) (w 0x2cac225832087f3 0x9c430e86a30b3e 0x30841fc80d50a22 0x97c2cc833d034a)) (q (w 0xcc04880cf01da 0xddc11c817a819f 0x14444dc8365139e 0xcc048817702c6) (w 0x3b41bc89b881db 0x4b4019809102ee 0xcc3c5871081db 0x20140cb852682c7))) (q (w 0x1b3c1d887f106ea 0x8a20bbc7f7057a 0x1bd40bc891f0966 0x155423f84850026) (w 0x163c2ca83290aae 0x1e5c0f785a10c56 0x5e62928a3f063a 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,10688513161489111981268767336894274006150851846171),(1,3689758668148806246429),(2,164713282785576419195440857789105092943895),(3,220454363152390),(4,8701401335480732963349955216662553),(5,193519952322577),(11,259998239105312797957019664415),(14,1630431714076123171),(15,1425454),(16,14698152095),(17,15168397426),(18,117269752556261899925921871),(19,121510666289266),(20,86871485939745),(25,183),(26,120408737988662),(34,3383631),(35,128653061865561),(36,55009482455701102111481881),(37,1837537374155505696),(39,13208544363247510683686),(42,111611974123661),(43,120406724059160),(46,129207784399023),(47,827030392408090240864179445777),(50,119309226369078),(57,788217355561451536),(60,8080619703639388446734),(64,86446239720617418101612566),(66,3416411),(67,12550791327),(68,114363102470286),(70,702645114484563992),(71,113810125045905),(72,12214255649),(76,542283023665881283205089648678),(77,927827294809686048),(78,833251153483579529),(79,932356183070220359),(81,972878685320454280),(87,129207314800791),(91,102815008768114),(92,8117414171977224265882),(93,12323411414225011728398),(94,120407194837145),(95,85771571306524),(96,36271464338120168576712728),(97,103916399476766),(100,102816082419832),(101,684626861913022488),(103,10200817689),(105,940939013525403961419945697309),(107,15503999183),(109,100063209275446),(111,1765440742353985542),(112,5608458773932340879376),(113,2069001396465834431184783072673802),(115,128658297282674),(117,70726772624412777812230184),(118,2332724719933038498530301573324828),(120,918822295451148424),(121,13577839586020957044783),(123,117108257243250),(124,579425760308546138068708941849),(127,539789615011368220744575352854),(128,563014282167058464),(129,193528072994904),(130,463901001343295505),(131,421969577253844349444863903249165602570274),(132,517973337956999210),(133,767611684168065468537604784168),(134,4021651442138722942982),(139,932347938948333688),(140,68724778598429),(141,1585355589789130782),(144,3689758674745876013085),(146,37783396492967746384183329),(147,70730646877534465519370282),(152,563016481592795165),(153,3514703),(154,27202970916779489044283398),(156,563016481593188412),(166,481935193277063238),(167,6369444191570174390306302847287351),(168,15772475506),(170,1612355193964904486),(171,16926990841650492131721238),(172,65893320177534708943863830),(173,1558295504352665629),(174,8707921672960638042284),(175,355810211233259546),(176,4482848325663525781442146834940040),(177,95118293139601),(178,69521277926230652866912298),(179,1747451637243011144),(187,36225195266978125548192132780171452440),(188,2454426607916447955145762070077471),(191,14698610838),(192,113810125013137),(193,1288047087694594070),(194,1288047087694594062),(195,1288047087694561294),(196,247715023680618510),(197,113261912195126),(198,2535566149850188328264132368547871),(199,16375799922),(200,97318524092432),(206,927820696128839695),(207,711617125005131806),(209,1585382527622414368),(212,96217938993297),(213,66528238559257),(215,788217356233130129),(216,10671595673),(219,309517352276634317414853787679),(222,3122226844069063249712495222002964139801231375),(232,3481903),(233,3416379),(234,14905419600110310195234),(237,4665494006918778561878724394213398),(239,1053929183887818782),(240,8117274542246364086412),(241,12081004712),(243,14698143897),(244,68727262240860),(246,7505368049962024103468111245991975),(249,563013182521401386),(250,10847144907794660253702),(251,810742502202245148),(252,7018540699151880886181826398527519),(254,66499000275189672045895722),(255,129207784661199),(257,1941645),(258,581886528851508418621414318104),(259,86871083253793),(261,1058459725644046478),(263,12175256457150223441930),(267,981871587970867230),(268,1053968766306558000),(269,96218677321870),(272,1040455770481934478),(273,8486344543255389225080),(275,1040455770481967273),(276,50583642456090),(278,1040455772629549103),(279,124256894992498),(286,32342455257719094366240774),(288,2140029502325308604422),(289,10994736874783114616842),(290,14905446625006609326090),(292,8671005642625155195053),(297,8633913992795529773222),(298,1277980),(301,1819518574713471015),(302,927825091356991543),(304,134155586650226),(305,3514655),(306,68727262109773),(307,2535548806298001085418097323819039),(308,4612167953620597448730),(312,66527433523256),(313,428),(314,13872514559911175970872),(315,126457662849138),(316,128658364293235),(318,6899870500373311791134),(319,129207784276138),(322,3288653839),(324,1360113478899417126),(325,1360113478899417102),(326,1360113478899384334),(327,1360112928808026126),(328,8634058098081557733406),(329,8670987648019868377263),(330,15503843417),(331,70729023347899136326623248),(342,102815746965618),(343,69520835506133846121111594),(345,6936818032816577257612),(351,129207314800797),(353,9039899958161688690720),(355,828748653367795848),(357,14698569842),(358,68725584314442),(359,4206118886174890213382),(360,1414163272303001626),(361,70730646787462470421659686),(362,56825306493165181198278796),(364,102816485367922),(365,129207784415402),(366,106393515726244408491163680),(367,55616786528941771532173456),(368,203417369329699),(369,12550824050),(372,134154512908402),(373,10671571086),(374,977394928861765774),(376,120410617364630),(378,30225064149929771279663110),(380,129208120270962),(382,1058472368820052110),(383,124259042738290),(384,102816753819802),(387,13577515286163439878174),(389,16443408499),(391,103365435662481),(392,111611974221965),(397,1396146674501828646),(398,413),(399,113257550340174),(400,1396146674501730326),(401,1396146124410372118),(402,15705333875),(403,708167596529302768272017711126),(405,12684951709),(406,68726658138172),(407,14295916658),(408,1728626),(412,6174736416),(415,13208706482936276795430),(416,14228750536),(417,11585118278274758623261),(418,109412029908202684592807978),(419,14564294809),(420,309521584070553912365539541018),(421,981871590386663514),(426,128658296356969),(430,3122240456195116118808366857746743039795216390),(431,1058466322848104562),(432,12765628834200420605963),(433,15089702383366206349318),(434,517946396431958042),(448,115462412746905),(453,12617998487),(454,8117553784115428565140),(458,12081045679),(459,15436898419),(460,127007485706263),(461,981868287556706328),(462,1012721392360838498943123038222),(463,7505377983706775189520537713655858),(464,8633787858466026315806),(466,14497235097),(467,14832836817),(470,777488611213829415970521333810),(471,1058448728514699406),(473,129208120205426),(474,127008425763018),(475,8671010159969080557682),(476,1040451924339015834),(478,1062978720179503218),(479,103914385932346),(480,18136064199188913963876374),(481,1585333594590093344),(482,311),(483,121510733349021),(484,8486475168537988677782),(485,1058472920723611800),(486,127007485771918),(487,119311173279886),(489,121510599155912),(491,1612398076126617698),(493,1468216364308684806),(494,1585335794418319377),(495,995409330659524750),(496,17594266599438),(499,13577857559735992901680),(500,120406859235442),(505,10551947481160811274251),(507,193520221151264),(509,986399382491603098),(510,1058466322848104590),(511,8080574727575089422484),(512,1058466322915647630),(514,120960977182834),(515,981886983817388059),(516,15638143161),(517,13208413755560050876454),(519,36572035410388216220696601),(520,995414828620832910),(521,4237642543515028428393852107909265964690407458),(523,116562259992721),(524,17780452912392088357414299801762390045),(525,8671010166568029642954),(526,12175328513094859710474),(527,12175328519691929477130),(529,13651113095330943262770),(533,1053962723422486682),(534,1053962173465280654),(536,68724845707293),(537,43435876941838),(538,120410819068061),(541,8701453329566956643176049119846423),(543,3724613747799608054975243769990684050920300571),(544,247605237042488134778759692312),(545,11142297321521979711530),(546,102816485294194),(547,1053962173397565454),(548,129207784546474),(550,85218325913682),(553,563016481593196635),(559,67797402372312751034125638329254379530),(560,12322785372643846045710),(561,1504246261309063182),(562,1504246261309030414),(563,563016481593032760),(564,127008760791121),(565,927828394320977935),(570,120411019985010),(573,66526627758105),(577,1099006964489633906),(582,481917599077490714),(584,63779392602162),(587,185823505580115),(588,995415927863992470),(589,1035894442466934840),(590,1040445325389774962),(591,1745049),(593,120406858940439),(594,12987219480201706864670),(596,103366643654770),(597,113812741693455),(602,3383643),(605,119856431824928),(607,1058448728514576498),(608,66526628192288),(609,981871590386171934),(610,13651540942794041221170),(611,193519952724000),(612,121510128976022),(614,819705165866516512),(615,927843783725760544),(616,193520221224992),(617,14496817266),(620,563012631691485213),(621,981897974370271261),(623,68725584363552),(628,1053945128820097138),(629,299611715936415142285970522137),(631,30790016974870),(633,123323420671525002253295648),(634,1058473471284396146),(635,3246987262537337356310),(637,14564303000),(640,117270269065095413030780960),(642,16376332402),(643,1558296054712647706),(644,1558296054712582170),(645,16443449459),(646,66528238829624),(647,6174736463),(648,432),(649,14698143886),(652,986403780672307293),(653,120960977666162),(658,420),(659,416),(661,16375832690),(662,1837523629790265373),(664,424),(667,15168135282),(668,837756402578964513),(669,102816485163122),(670,193520221159456),(671,193519952330769),(673,1099006417686904946),(674,463901001343385614),(675,355801964828901393),(676,481935743771099215),(677,30225322453892447301099559),(678,1053929184693141537),(679,1058470170803519662),(680,218255339896838),(681,4243233054552609906714),(684,193520221225040),(685,119856431865937),(686,222653386407942),(687,224852409663494),(688,61147003124510512802469198710606266440),(689,10551803340134145040398),(692,194620672491619),(693,307039356319764441765379637276),(694,194621209395299),(695,68725382553625),(696,15705358563),(697,1824012830304206920),(698,1747451636638908488),(699,1837523629186318408),(704,1769969634775760968),(705,213857293385734),(706,216056316641286),(707,17594266632214),(713,63140865398124028221031242144504447048),(714,463901001410535438),(715,37782953631507184999530530),(717,1053962173465305238),(718,37783396465973088802471970),(721,14942272545964605792262),(724,13208413748962376736809),(727,37783396502004084039286818),(728,5906235424),(730,15638003880),(734,517972787932479526),(736,58830449360938),(737,517290344743221005784890492409459530735650),(738,6174670880),(739,15089589791726120427526),(747,14020088509751536082989),(750,66528238952536),(751,8670987648569691291822),(752,15906472108),(753,747805852612901954708832616486),(754,1824026575273435208),(759,563016481593065532),(760,1837537374155546696),(761,68726658039856),(766,14351814606019314769930),(767,247605841542286926641138581510),(768,14351832620417824284678),(769,26391433527334),(770,50032946708506),(771,127008761127078),(777,355810211233259542),(780,37481165033586331208056864),(781,32989308600346),(782,66527366414392),(783,921139219441970303187357958226),(785,68725382578205),(786,5906227232),(787,16443408564),(789,66527366348848),(791,264946977058585738679398121486),(794,13909362977973501091862),(796,3925385792954811919891434392708540014956494854),(797,563016481593196636),(799,409845160357371918),(804,486447589735653418),(805,23575750736071234615853062),(806,113257751445536),(807,113259898961952),(809,409860003831472142),(810,10551749296938616569873),(811,981886981669904411),(812,14315123789751604543522),(813,4464575980033731199001),(814,17531416866987304116371462),(815,68725584298016),(816,15089887040847405711394),(817,120409074057373),(818,114907354587184),(820,12987327562194717425696),(821,3547451),(822,128657558978714),(823,8634112156672665083962),(824,711654508400476190),(825,940939013525403965817992208413),(826,6288294709540321106910483858055195),(827,1288112508703596558),(830,8634112154473641828406),(831,120960977158258),(833,711647914283884559),(834,30226244885683268952866822),(838,3449113),(841,10671571097),(842,1585333595462557769),(843,409871550515511325),(845,104580717454789896468922394),(849,3547447),(850,3547423),(855,1302685),(856,102815075917977),(860,3350823),(861,3187043),(862,3186987),(865,3187015),(866,15906513068),(867,486445940266885152),(871,842274297200484497),(878,14630715485),(880,3449143),(884,725166411156275228),(885,11437499272096421175318),(886,11437526291494759424041),(892,12765628834750780792858),(893,86446239594516636052193327),(895,247606446115881701997610811420),(900,15436054633),(904,101166680875153),(906,120409073991837),(910,262473514573395310948597170186),(913,114856586921469712085499964),(915,1035946675645563080),(919,12550791341),(923,1053945129088696474),(924,87971601784974),(928,3514715),(929,990912328102273181),(932,128657021952174),(937,16926990787607296603275286),(945,1058466873409683661),(947,129207382008015),(950,14020376745076430102620),(951,13651153631026661179442),(952,3416427),(954,3481963),(956,7261360160768999016160686343028808),(960,1360112928807968785),(964,819723859510845494),(965,101717040799896),(966,309521584107551004197323767858),(967,3416435),(970,8634116677870720508108),(972,8043600154838469697559),(974,1035907085977919535),(976,113260301525022),(977,12550668447),(979,86444911428943329501315163),(981,14094090329),(984,856716772695067061192363753550),(986,8486322008206566809616),(987,14020088512500852293692),(990,16443408569),(1043,2914833287466285522969),(1050,12323397862743259406350),(1070,409860003831472150),(1145,183623744045126),(1147,196819561537571),(1149,1058466322848489614),(1152,3383583),(1154,126454038577241),(1156,36574212351400234887774280),(1160,3449209),(1162,8633859946850014077069),(1165,13356496664934795034666),(1167,1693419988130259032),(1168,8486484160886587252763),(1171,183623744012302),(1173,100957333674368742474727496),(1174,3383355),(1176,842269898684211353),(1177,1058470171944501402),(1179,102816283861146),(1185,126453501706321),(1186,86871082934302),(1189,3481959),(1192,1058466873409683663),(1193,124806650757288),(1194,10067058771),(1198,8043708259925788049435),(1199,1612355193965133894),(1204,3449203),(1206,544992183518961681),(1209,8043600158136333500446),(1215,10551947470165694996494),(1216,1040455772629549230),(1217,1053944579131293735),(1223,14020088512500382261301),(1226,126457931743382),(1229,1040418382992457758),(1230,563008783870550058),(1235,113811198836895),(1236,8486484158686758821927),(1241,1585380328733376544),(1242,3514721),(1243,16926990841650492131713038),(1244,517946946456313882),(1245,127007553347786),(1248,183623744045070),(1250,11437499272096421175334),(1252,1612398074918617126),(1255,3547439),(1257,12987489725870190493728),(1258,3652689537967054733318),(1259,1558295503815794717),(1261,3416445),(1262,6862832853051513225232),(1263,1693419988129865753),(1265,86869271273502),(1268,1053944579131490446),(1269,13872987458213014601758),(1271,1058470169796755610),(1273,5829855740959857762334),(1274,16443449524),(1276,13208332681418425950255),(1278,1711436585663037469),(1281,119860592615502),(1288,127558852665510),(1289,1657453319558070320),(1291,14698496187),(1292,113810192195729),(1295,120960977617083),(1303,12322906976431257542670),(1305,4206308054953573843016),(1306,927808051544481870),(1307,87421577265242),(1309,1711436585058926652),(1311,3449191),(1314,932354534876692510),(1315,936862535503962271),(1316,1058466323049865370),(1317,14094508182),(1318,120410617782426),(1319,226504563097632),(1322,810742502202261534),(1324,1585317101915709472),(1325,102815948423322),(1326,1558314196654440474),(1329,129207784677578),(1331,1058466322915647686),(1332,102816485294234),(1334,481918149437284378),(1335,8043618185727237677083),(1339,702645112874147868),(1345,127008291545238),(1347,129207784538314),(1348,1630371791766306890),(1349,8117414155484147122321),(1350,111061144649821),(1352,235851418894416),(1354,127007687565462),(1356,3394610785512663023642),(1358,113810125037713),(1359,202317388111945),(1360,1585335794418778144),(1362,56826413414915290053197854),(1363,202317388120143),(1364,102815746990234),(1369,1585335794418704416),(1370,1058470171944542317),(1371,1630361895557636173),(1372,193520220766225),(1373,193519952715808),(1377,126457662890134),(1378,14497235123),(1379,8633923006042299809964),(1390,1058472916629209118),(1394,13577857593823336398878),(1395,1468222412025290758),(1397,85772108242972),(1400,1053962723153895598),(1401,1058470171944542412),(1405,711647909250457630),(1408,118761349963929),(1410,14020088512500852416604),(1411,7674638252319962136712),(1416,1058470168789909645),(1417,120410617364555),(1423,16443318452),(1424,222108463186019),(1430,262474119626695491017844785186),(1431,1693419988130259000),(1434,202318528970829),(1436,14496194583),(1443,8560329705972183711912),(1446,12617998506),(1454,8634098642579275219111),(1460,127005338452137),(1464,932333094467485841),(1467,10469744731),(1473,13651153627726985224245),(1474,15503917263),(1481,15503843483),(1483,1657391190238691376),(1487,810742502202212376),(1488,102264782659642),(1496,986402128183607439),(1497,1058448728716075162),(1498,96218408689806),(1500,14020088505352482938909),(1503,986391685037899933),(1504,8486430115490425069607),(1508,1035927981598785678),(1510,12214255646),(1511,1053929182612791326),(1513,990895282853224588),(1515,1040428282691272873),(1520,86871888756769),(1526,10738720925),(1531,14631010397),(1536,103366643630231),(1538,53199082463666751791022216),(1545,119857371389982),(1548,14496784534),(1552,86871619870750),(1553,115459191160925),(1554,109412682432649),(1555,65288783417701809146478736),(1557,113261912137782),(1558,7600878300365559554063),(1560,86871888592929),(1563,13208386729564038815782),(1569,126457663086742),(1572,8633913996085943459883),(1575,85772108693537),(1576,711654509138894875),(1588,539805937133561809179447034001),(1594,1769651),(1597,109415461452999943349174379),(1607,123617129618052973334986786),(1620,549957784193497929607120731413282958934050),(1630,1711436585662898236),(1631,13825605713),(1638,119856431865872),(1640,206716307021912),(1648,128658095792295),(1650,55616823422429918951276689),(1651,8154420235271450837128),(1654,128657491050589),(1655,7018496128474099116123375454617626),(1659,108203104088588605979025455),(1660,86446239720618523787264014),(1661,13872987473606244515896),(1662,7600896314764337471503),(1665,837748699420696607),(1675,86871888822305),(1678,981886981401468955),(1681,10201563225),(1682,10469965917),(1683,113260167405646),(1688,86871620321313),(1690,128656685768782)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2572115 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13ec40286650f29 0xcc1db8b850ffe 0x17441de87fe82f7 0x27042f68a2f081a) (w 0x5ec3fa806f08fe 0x1dfc09981790ffa 0x1fdc3fc831d04e6 0xec415c801f0546)) (q (w 0x200c0bb8b9f071e 0x15c3f480330122 0x345c69881630336 0xbec1744177819e) (w 0x32c3f8417b860a 0x65e0678d310197 0x5e459782a5020d 0x87450887fd03de))) (q (q (w 0x1fac3fc82090456 0x41e19980570fee 0xc040bcc4930899 0xd4c083835102f6) (w 0x14443cb86a3032e 0x200c3f4801f063a 0x148c0bb80330122 0x33c02b87f7100a)) (q (w 0x984670842c820f 0xd4418282fb040a 0xae403b829f043a 0x15c0198459020e) (w 0x41e0bb8d31019e 0xc0c0bd817902d9 0x8a408e8c6882f3 0x2a6249832f0152)))) (q (q (q (w 0x2b143938b1f05d1 0x8ac10e84f50152 0x7e43ff8179173e 0x13942ab81330e82) (w 0x1fd4013839b04e6 0x58c3f4819b020e 0x148c0bb8d311a2e 0x33c02b87f7100a)) (q (w 0x2a41c480ca8153 0x2a66988d17019e 0x4b416485230691 0xdd41c487f1100a) (w 0x2cbc2b98ca88197 0x176c16284ed09ce 0x994233879712d2 0xc742928453024a))) (q (q (w 0x2014291860b03d2 0x2a43f587f90666 0x24402b87f71006 0x58c5cf82090066) (w 0xec469880cf1a2e 0x58c0cd8b9f057a 0x200c05480cb1a62 0x15c3fb8d170fd2)) (q (w 0x41e0198091019e 0x114c19d85db0dfd 0x201429181250bde 0x345c0a587eb0ff2) (w 0x7c07680330122 0x1fe40cd83b10572 0x32c0a58d310fd6 0xcc0488d170fd2))))) (q (q (q (q (w 0x1fac09288048197 0x2a417280cb0666 0x41c02b87f71006 0x2346274057819e) (w 0x66c067805717da 0x160c2bf865880af 0xb2411982390bee 0x952046c9d5038e)) (q (w 0x1c5a054c5ef0a52 0xd3c16340cb8b0a 0x582067c0570056 0x1345e982d5013a) (w 0xd3407280c703c6 0x66c02b804d8762 0x276067832b019e 0xc342858411004d))) (q (q (w 0xffc5e981690162 0xb40498095012e 0x33407282c7022a 0x256285830c805b) (w 0x15c0f1834d0059 0x27415d80cf0336 0x2952016c0cf0656 0x95204bc1f70342)) (q (w 0x92204ec1a1005a 0x4c419688391336 0x14cc552853906f6 0x139404c40cf900e) (w 0x26626c861d1062 0xdb416083c50635 0x7bc04c882b0496 0x3b641e8add106e)))) (q (q (q (w 0x494083c37d0bdd 0x120c41541618a66 0x7a4196860906f6 0x7c0b080ed0a9a) (w 0xccc6188533019e 0xcc0488807104a 0x27415d83b1107a 0x15c18780970336)) (q (w 0x7bc04c4097805a 0xdec196899b106e 0x266412853302c2 0x7bc02780d50641) (w 0x20f44f1878c809f 0x15942e58838813b 0x276164809d065a 0xba405880e507d1))) (q (q (w 0x20c432282cb0c12 0xdd418e84d90f52 0x14e4299809d019f 0xe1c136827b1862) (w 0xdd402b80330122 0x2760168807012e 0x25c01680c30725 0x68412a4097813a)) (q (w 0x18ea04bc02d012e 0x121c2cb409d8a66 0x185404c862b0676 0x266c3238645106e) (w 0xc7419681310f52 0x14cc1bd8825107a 0x3b6098883c8133 0xa8c15c8099003d)))))) (q (q (q (q (q (w 0x14cc07680cf0762 0xcc048819b1056 0x15c04b834d05ca 0x6840168c3104aa) (w 0x20da04cc02d04aa 0x2b1c1188add0886 0xe140ee82d9088a 0xc4c0f640cf803e)) (q (w 0x19643ae86bd0bc6 0x2c141bf833b191e 0x33c30585ef024a 0x14943d489cf12d2) (w 0x20f4299831d0a22 0xcc0488833104a 0xa8c618835305ca 0xec415c801f04aa))) (q (q (w 0xd3404c819b070a 0x25e0168057012e 0x2663768b2d0bed 0xb412a81a1012d) (w 0xf341768b84805b 0x76407282de812f 0x66c066834d019f 0x3360168be100ae)) (q (w 0x3b65f0819b0719 0xa7c129876700f9 0xb7c08882b5043e 0x39402b41258336) (w 0xe8c1c4812482c3 0x15c076839102c2 0x186a076c02d17c2 0x69c3e887d7025a)))) (q (q (q (w 0x304c5488272824b 0xdd41188125128a 0x139449883b10536 0x44408a82b5043e) (w 0x2f8402b819b05be 0x1372092c161005a 0x78c0598053068e 0xd3c1d1816d02e6)) (q (w 0x15c0cd8161024a 0x3b4066802d17c2 0x44411283b081db 0x30941c04163869e) (w 0x58c0f1805301e2 0x5b40b981610166 0xb45f080570336 0xaa40454053819a))) (q (q (w 0x11ac65f831d0cf6 0x115c2e68471052e 0x10e021805508a2 0x17bc4dc8d031825) (w 0x47405980b105d2 0x27d4103804302d6 0x1ec1a78115068e 0x2441958029049e)) (q (w 0xdd4076801f0066 0xe4400d81610712 0x3340168be100a6 0x44200dc19b00ae) (w 0x14c0b0801b0746 0x2f8200dc0570336 0x1541fd4029827e 0x444017802903c2))))) (q (q (q (q (w 0xe440b083a305be 0xb45f080570336 0x66c00d838d0036 0x138200dc02d17c2) (w 0x58408980298806 0x15c0cd83c709f2 0xbe00d802d17c2 0x1562014c4f90051)) (q (w 0xf7a021c51d197e 0xc743a5804300f6 0x45409284e507a6 0x66c0148031069e) (w 0xbc00d802d00ae 0x126c174402982c2 0xed423684d50162 0xf4c1d384e50666))) (q (q (w 0x339c27c87bd040e 0x44c1a3845502d2 0x4441d18be10036 0x15c01681610052) (w 0x143c18f40318336 0x147401880270a1a 0x81c2728333005e 0xa4088801b0226)) (q (w 0x15c016819b02c2 0xb45f08057018e 0x1a4c313852a8037 0x15c00d80e901ee) (w 0xc2404983b08053 0x2942958111019e 0x66c39c8029069a 0x15c00d80e90d26)))) (q (q (q (w 0x23b433982548053 0x50c09b8a37112a 0x126c3d487410cd6 0x284418e82730a22) (w 0x1a4c39c807f0402 0x66c00d80290066 0x139402b834f0666 0x6b4039402d8812)) (q (w 0x6c45fb82550a1e 0x1ce4272802d0042 0xb602b819b0036 0x1445fb81030141) (w 0x254c3a580210362 0x1d41f28b47063a 0xd1c087802d035e 0x137427185b509ca))) (q (q (w 0xd3c1d580b31496 0xcc07486930e72 0xb60cd80570036 0xdd428789b9110d) (w 0xaec03a83b1005f 0x2940f18bf705be 0x3a439c80210362 0xc63d18693023a)) (q (w 0x6c4052839302c5 0x1a4c07481d70f46 0x13940598b008087 0x1a4c01680430062) (w 0x6c01480330122 0xc32016c19b00ae 0xc2c2728075005e 0x127c5fb8115019e))))))) (q (q (q (q (q (q (w 0x840d880a50162 0x3a4016834d0f46 0x1a4c08e819b0e72 0xcc04880570036) (w 0x105c238401b8052 0x20ac53688388053 0xbe14c801e805b 0x9da018c077003d)) (q (w 0x6cc5f6404381ca 0x13841e784e280a3 0x46454e88b080a7 0x6c440e801b11ce) (w 0x6c24585b080ab 0x1a4a02ac0550fbe 0x15e2728b010166 0x17c42ed8c8f0c65))) (q (q (w 0x13b42b085e90202 0x232c42788e506aa 0x1ce25b88db0036 0x8a202ac05700a9) (w 0x239a03ac5871672 0xe94249807b8ede 0x224416485270f1e 0x22e472803310fa)) (q (w 0x124c293878f00f5 0xfc1fb871c80f7 0x1d427684e70872 0x137c32f8641059a) (w 0x22fc4738ced0c16 0x124c03d82c10cc6 0x20e400d88cb074a 0x1ea43a588e500aa)))) (q (q (q (w 0x18ca03dc08b063a 0x3ac2ce808b8676 0x188c4fe84ed09ce 0x1e5c00d884f0c16) (w 0x1242048c31d0f52 0x41c04840938926 0x1ec40e88e70a66 0x1ee472803310fa)) (q (w 0x35c048c6251161 0x1ec27283250036 0x177430588e68163 0x139447280b111b6) (w 0x8c676407b80f6 0xfda058c01b0672 0x15b43bc847f00e6 0x13b427385750d76))) (q (q (w 0x232c47380b1166a 0x15c4472887d0036 0x1e5c3bf874b06aa 0x236c2928a3f063a) (w 0x12039c07b0066 0xc743a5885d14b2 0x22fc16583a48163 0x13b45c288b10162)) (q (w 0x6c465884f09ca 0x15441c803310fa 0x2244039807b11ca 0x10844bf88be8163) (w 0x25c4dd834700b2 0x189423b88b1170a 0x20e400d80b10b62 0x98c448807300aa))))) (q (q (q (q (w 0x139404840b184e6 0xb2c0728475152a 0x246039807b0036 0x148421f80050b0d) (w 0x13b42e282630266 0x22c4312847f04e6 0x31e00d88cb109e 0x47409189371039)) (q (w 0x2a5424e84931532 0x19dc5c284e50036 0x33b426887570d4a 0x2e1404b84e500b2) (w 0x2c404888bf018e 0x6c472807b00e6 0x15441c803310fa 0x1ce23f85c480ab))) (q (q (w 0x1ee25380ef09b9 0x11a048c06d06c5 0xb0c0c7404780aa 0x3e45c98a830cfe) (w 0x189430e88b111b6 0x239419e80470036 0xcc43e80550ffe 0x6c26f88e6812f)) (q (w 0x11c04b88bf0163 0x239427880b0808f 0x15aa04bc0550ffe 0x12f41f884370c7a) (w 0x1d2c4ef863709a2 0x1a7c48083c11222 0x55c3a981830a96 0x364278833d09ee)))) (q (q (q (w 0x21f40d588e48163 0x33602a87ff0066 0x31407d831d0d15 0x213c03586010d02) (w 0xcf4023801f0036 0x21f406c88e509e2 0x31602a87ff0066 0x131c268800d06b9)) (q (w 0x1b843a580fd0642 0xcf434f89010d1a 0x1854062400d89e2 0x61c47380cd0c2e) (w 0x25c0588129001a 0x232c4728047003e 0x21f441c80d9109e 0x6c02a87ff0066))) (q (q (w 0xdc0358134801b 0x198c160840f136e 0x213c41c800d1122 0xcf4023801f0036) (w 0x1ffc472803310fa 0x25c45f881d00aa 0x1474305867e801b 0x1d2c3cb84d113be)) (q (w 0x3409d88e7063a 0x21f400d8097117e 0x1ffc47284f10066 0x239a006c81d00aa) (w 0x2394278801b0c46 0x3602a87ff001a 0x11e00880130b79 0x15601e803f0b81)))))) (q (q (q (q (q (w 0x25e109820d0511 0x7a058c72f003d 0xebc00f40c5848e 0x33e28e8338819b) (w 0x922075c45d1511 0x1ada076c0330562 0x622078c1f50aba 0x1ad42c280690252)) (q (w 0x1bac191833b03ea 0x3e628886a30592 0x160c32581671571 0x3f624385b081f7) (w 0x4060e381c5051d 0x15b4081c55f0eb9 0x43e14e801e820f 0x1422088ccd111a5))) (q (q (w 0x12089c5c508b6 0x225443780058786 0x9cc4da8a591116 0x148c21d8882824b) (w 0x6142c381130dba 0x17a089c27304c6 0x139c2bb405f89ca 0x1a544848548826f)) (q (w 0x2a8444588951122 0x4b432b8a590a46 0x55e14a83388277 0x14f20b0c0651709) (w 0x1b020b1c4790a5e 0x17a0b5c2430aba 0x9cc2d886a50266 0x118202fc4810a22)))) (q (q (q (w 0x1794036847d07aa 0x17ec2b4875b0aba 0x145428b8493081a 0x221a0b6c5b70a3a) (w 0x15f4553407380e6 0x139c27941738af6 0x5de0b183c30aee 0x18cc4e282110215)) (q (w 0x6340bb86b9191e 0x5e6164860b0bae 0x161c28e811d0cfd 0x139454a80d50672) (w 0x61a0bdcb850596 0x2442c3418981ba 0x3742af409187c2 0x594093418f8122))) (q (q (w 0x180445c8658832f 0x1a40c241a5825a 0x139c2768560834f 0x1cc31281ab8efe) (w 0x221c23f888b063a 0x1d04096811280e7 0x131428a411384e6 0x18ec321851d06ae)) (q (w 0xfda0d6c11d0c16 0xd020d7c47f087e 0x3dc044c4170112 0x1f7406c820b0ffa) (w 0x146a0d8c0d510f6 0x2aec1fb84e50a3a 0x137c27280748367 0x15f432141d78a46))))) (q (q (q (q (w 0x255455041d98afe 0x2404042874b0a0e 0x17f20f0c5230d3a 0x6ac2e241ed86c2) (w 0x15820d5c31d0c4a 0xbfa0fbc3bb086e 0x24b43bf41f98aca 0x197c44b420182e6)) (q (w 0x11fc44342059112 0x6260368188840f 0x941ec83f30b05 0x16c40a685c504c6) (w 0x221c103889104e6 0x5364458845111e 0x1d5c3528835030d 0x22da022c74b008a))) (q (q (w 0x267442a420983ae 0x8460e381cb109e 0x3c610681c501e1 0x34e45880d31025) (w 0x2443a581771189 0x217445c8849063a 0x83642e88c31152 0xc742c3874b0275)) (q (w 0x834444888702a2 0x63c1b181a68277 0x212445c88c502ee 0xc743a581131186) (w 0xcc0c7c27304c6 0x257410441a781ba 0x4ec0ba81a71152 0x22240928886841b)))) (q (q (q (w 0x4ec1068125908a 0x30ac0ac413b8066 0x5da0acc1750066 0x12d4007874b0abe) (w 0x78452e862f07e6 0x21f420a88830a46 0x56406a888102a2 0x21dc537887310ea)) (q (w 0x4ee019813b1086 0x2574424801101f1 0x217419383231a3a 0x98c0ba83e10b0e) (w 0xb2429286e104e6 0x32a42a9810a82b3 0x75c1c181cd066e 0x69c45a88ab0242))) (q (q (w 0x16142ae86fd0d6a 0x71c12c80390bfa 0x4b432983651372 0x14944b486e10b12) (w 0x22a2085c0dd0592 0x56406e810b031e 0x42e09d85890066 0xfcc2c181670a01)) (q (w 0x221c1e18a590312 0x222c42288951112 0x9cc3a582630216 0x44c43a410b863a) (w 0x42c019886f10e6 0x1a0c3ec81788217 0x1afc15c8243033a 0xe402c8551053a)))))))) (q (q (q (q (q (q (q (w 0x6140e3823104b2 0x3740ba83651372 0x24b43d487970e96 0x1494370827304c6) (w 0x18444764113803e 0x15fc23e85750c1a 0xb842fc84650c02 0x1374270849307a2)) (q (w 0x14944b482730266 0x56627286248277 0x44c0be84330276 0xb2406e80d50b12) (w 0x12dc29a405f80be 0x8040db862507ee 0x1c843a380e3083e 0x10cc2b183630252))) (q (q (w 0x17c037810102be 0x14443a58263139e 0x13f42c4892d04e6 0x81c31c405f81ba) (w 0x5dc2af8069030a 0xf0c422888b112e 0x9cc3a582630266 0x17c44a80dd063a)) (q (w 0x3e40c8405f8216 0xc8c0f281c5053e 0x164031806d003e 0x14941f086130dc2) (w 0x225a031c5890592 0x1a4036855f02ee 0x222c18e83e10e96 0x17c0318895108a)))) (q (q (q (w 0xd1c09f8a4c80bf 0xeb43b7849309ba 0x221c16488b5116e 0x1444335852512d2) (w 0x15a411c810280c7 0xc7c0c682670bee 0xb2442388ab116e 0x1fd2071c52512d2)) (q (w 0x5d406a80d900c6 0x7d2031c05f0216 0x442c286b501c6 0x13bc19180370676) (w 0x1b8403183e10b0e 0x221c42382c90a4a 0x17e2c4805f116a 0x42c06a815908e9))) (q (q (w 0x349c19c406380be 0x1394031813f01c7 0x17c06a83e908ea 0xecc21540638216) (w 0x42c2c3811d0596 0xc8a02fc06300be 0x18e16486eb01e2 0x354019806502fd)) (q (w 0x220a078c05f0216 0x1d2c078809102ee 0x21dc4398881063a 0xcc02f884310de) (w 0xcc085805f006a 0x17ec2b280d680bf 0x35454a84930592 0x1a12048c52512d2))))) (q (q (q (q (w 0x1f44095851f0912 0x37403b80911112 0x124c292896905c2 0x16c419c8437152a) (w 0x1641398263030a 0x2e1427280d5079a 0x182c67c409180be 0x2444c085650bea)) (q (w 0x25a408881851a3a 0x9cc292879704c6 0x13940ba8033063a 0x1645c28a950926) (w 0x2a0c02f80d5079a 0x16c2048c05f01aa 0xf8c272847308ee 0x3c61f08059170a))) (q (q (w 0x16c2048c09100be 0x3e61f183e10956 0x17c019809102c1 0x3541988a948123) (w 0x2e14272809101f2 0x3540bf405f80be 0xcf431a89de8123 0x230c3fb88c50c16)) (q (w 0x34a085c7990207 0x2164ed808503a6 0x220a02fc01b00bd 0x19f443e8c49133a) (w 0x231c0c688e081a7 0x154c33a81c503de 0x1b8411d80d30592 0x17c28889cf0a4a)))) (q (q (q (w 0x2382069c00d0066 0x17fa088c8c7036e 0x39a089c2a7054a 0x7c069813b80be) (w 0x21d40eb888281a7 0x34c0acca6f027f 0x22e40db41618066 0x5e609686571092)) (q (w 0x44c2bd85790b19 0x7242928a3f0222 0xc64033823b0c06 0x161c246818501ba) (w 0x584139826302f2 0x34c00f800d00be 0x124c28c40d38036 0xd6420685fb1476))) (q (q (w 0x19f40f98a8906b6 0x34011811d10f6 0x14944b4831d0f52 0x17c2b885270ee2) (w 0x2f22088c0331106 0x34c00681f30462 0x16402f803310f6 0x220c08881850046)) (q (w 0xcc2b8827304c6 0x169417a411180be 0xb442fb839f05ee 0x19ac2928969147e) (w 0x5620b0c0d50a22 0x237a088c0330222 0x17c47085d3035a 0x14944b4831d0f52)))))) (q (q (q (q (q (w 0x17dc259849682b3 0x5642b381798bf6 0x25a406e83630e66 0x844164812d0a4a) (w 0x175411b810882b3 0x18c2b385f704b6 0x1bac19180110aba 0xa04108815907c2)) (q (w 0x4a429289690dc2 0x342b880230592 0x4602f811101a6 0xfdc1ac820f0b7d) (w 0x1c842f887230b8a 0x1dc418e87a90e96 0x18e2e988b90a4e 0xf8400981551a39))) (q (q (w 0x18c1b180dd03e2 0x195c42485d3153e 0x4b409480111242 0x28fc18e877f001a) (w 0x4602f81110a4a 0x237c30585ad0115 0x231c47083770cb2 0x1c39881790ace)) (q (w 0x9640e3823f0b06 0x8c4dc82c906ca 0x25a418e879709fa 0x75c47040638a4a) (w 0x1b7419c408b917a 0x58432c84e50b52 0x17dc2fe857f05ee 0xd942b38259047e)))) (q (q (q (w 0x25a451f89b90592 0x5662c380dd0a4a 0x17c41fb8ab900e1 0x1c62a8855f0cf2) (w 0x1c401d80390b7d 0x174c0eb8a9f1172 0x1dc418e877f0e96 0x9cc13181850a4e)) (q (w 0x28cc0f685748077 0x23b430c84ed09ce 0xec46288d70c0a 0xa04006821102b2) (w 0x161c06e82730e82 0x161c06e80630116 0x34c00685710022 0x4600d805f0222))) (q (q (w 0x109c457816d07ed 0x4741cb82c91266 0x1d2c42688c70252 0x25a41398133063a) (w 0x22ba031c8e10a4a 0xc743a5835f0366 0x21ec08e806300be 0x4402f89210066)) (q (w 0x270418f81fc80c7 0x4cc06a817d0932 0x672069c40d04e6 0xa145da8cbf172e) (w 0xf84191805903ca 0x1b84496877f01a6 0x18c11882c90a4a 0x109421380ed04fe))))) (q (q (q (q (w 0x17c1cb811d1266 0x1eac31840d38022 0x1dbc30580e50926 0x18c68e810b0b42) (w 0x14944b4892d0f2e 0x34c32b82c90066 0xfac03840d3825a 0x62c4e0806d11e6)) (q (w 0x24cc206842710e6 0x21dc4218a6f1106 0x9cc3a5813301a6 0x17c0198397125a) (w 0x4a408e80110502 0x1474021864e80db 0x1c602f835f0cfe 0x15b427684e70ef1))) (q (q (w 0x63c1b1875d0096 0x22e44248525147e 0x1dfc2d08b35025a 0x4c0aa404b863a) (w 0x28fc06e81f107c2 0x347402580138a4a 0x4742db80710cae 0xcc008806d00c6)) (q (w 0x18e01a8a6e8097 0x12e019806d0096 0x1b624281f70b89 0x71c01c825902d5) (w 0xe600789b906ca 0x13ac276858101bd 0x18c45978b3509ce 0x21dc44087890b42)))) (q (q (q (w 0x186c1bc80331086 0x3b413f88830462 0x24b43cb877f072e 0x61401c887b001e) (w 0x17c2c3827304c6 0x442db82810096 0x25444ca40398066 0x11d427283390a3a)) (q (w 0xe42c380d50596 0x1c6008804b00be 0xf4419881f90b15 0x22a407b85a100a6) (w 0x34e06a87991186 0x23b430c83310f55 0x28fc06981d711ae 0x1642c380d50a4a))) (q (q (w 0x22c1398263030a 0x3c038818f01a7 0x161c1398263030a 0x12c02f80330072) (w 0x1c40258033027e 0x184c5e083228073 0x22d404980788097 0x84c4ea833705e6)) (q (w 0x15142ca89c50466 0x1ccc0bc856903de 0x5f408083630eba 0x273c4b485b70252) (w 0x12c06e84fd0a22 0xb2400883970bbe 0xe400f85250dc2 0x22d2038c03300be))))))) (q (q (q (q (q (q (w 0x271417786590dda 0x2f0403382330bfa 0x26e41b288471156 0x12c038815f030a) (w 0x7c00880330bbe 0x1494370827304c6 0xb2402f83970072 0xa8c16d83b080e3)) (q (w 0x8c419981c30b2a 0x27143eb817d0f32 0x26a408283230cea 0x7c019812d1242) (w 0x14444e785250dc2 0x24e164805f072e 0x293c090841d19dd 0x23206fc8d31186))) (q (q (w 0x1c7c17780df0dda 0x160c2a889c50dfa 0x71c11982870506 0x26e41b280dd00ce) (w 0x24c0af8587030a 0x442db82c900e2 0x1d04131831d003e 0x14944b486e104e6)) (q (w 0x44c22140718072 0x22bc455808d86b6 0x16403583fd0096 0x4a425183e10c26) (w 0x273c29286e1023a 0xd1c3fa404b8a22 0xce428e89510ec6 0x36423a82cb09ca)))) (q (q (q (w 0x12c0af858701aa 0x69419b8d1c8097 0xd6c11982a70636 0x5f406e85450b2a) (w 0x26a449085250dc2 0x4b4424803300be 0xc8c035808c8127 0x26a445c809307c2)) (q (w 0xcc09681291242 0x14444e785250dc2 0x72c083408d80be 0x16342d088b48127) (w 0x149451f88af1782 0x7bc4e440df82be 0x24c06f81b100a6 0x35406e805900ce))) (q (q (w 0x23432a8587030a 0x16dc01980710096 0x9cc131801f0022 0x17c01c8525147e) (w 0x30b405d83f68097 0x47453785df10e6 0x3f2038c01f02ea 0x2204342808d89da)) (q (w 0x21d43028089095a 0x1ac033820b0bbe 0x61443987cf00b2 0x4cc038815f0caa) (w 0x24b4139874b04c6 0x21dc02f801f072e 0xd2038c0331086 0xcc09f40bb8066))))) (q (q (q (q (w 0xe403880630176 0x6c019804b0022 0xe61e880528023 0x4d423283eb0a59) (w 0x53410384cf07ee 0xc743a5888b110e 0x157c0be82730266 0x19bc02a886f01ba)) (q (w 0xf6a025c8451122 0x223c1698c3707da 0x9042e040539122 0x5e40008503039e) (w 0x14c18c85f70bf6 0x1cc438b804b08b2 0x222c06e80070b0a 0x28fc437888f108a))) (q (q (w 0x19bc02a852512d2 0x4342dd40019122 0x147428b840d0b82 0x221c0a683f71112) (w 0x149c3b8831d0e96 0x22441f080470cde 0x1e02f8011111e 0x30dc55c83ed0a59)) (q (w 0x192c2af813505a6 0x222c27e89e903ca 0x28fc18e874b108a 0x19bc02a82810a4a) (w 0x22441f0804700b2 0x187a025c459111e 0x13fc28f816709da 0x160c0058ab907ba)))) (q (q (q (w 0x22242d187930c96 0x11c00384590096 0x19bc02a800107c2 0x224444788451116) (w 0x14944b4831d0e96 0xa04008805f0066 0x2a7c09b4001823a 0x225c2e984df112a)) (q (w 0x222402f888f1116 0x166c1a0842f0022 0x3dc095855f024a 0x36425187f11112) (w 0x21bc42280d501ba 0xcc18e877f1122 0x1e000811d0022 0x6bc28e867f1111))) (q (q (w 0x222c443862507ee 0x98c18e874b108a 0x2e08e82730266 0x192c24280130b25) (w 0x197c26f8523153e 0x1dfc3a585d307ba 0x222444b831d0f52 0xdc00584590276)) (q (w 0x222c000800707c2 0xcc437888f108a 0xa04008889100be 0x15d41e188948003) (w 0x1a425b8ab70bfa 0x222c44384cf07ee 0xc743a58891108a 0x98c0c285270ee2)))))) (q (q (q (q (q (w 0x21bc000858704e6 0x4402f866f0066 0x260c01c82d2800f 0x1642c380d5000e) (w 0x9cc1318001030a 0x225a003c05f0022 0x37400380230076 0x211414080010b0e)) (q (w 0x22442b8886f111e 0x6008805f0066 0x1e06e80cb07b5 0x28fc448840b1129) (w 0xcc43781ef0a4a 0x163a023c05f111e 0x197c54f85e7000e 0xc3c026404b8ba6))) (q (q (w 0x1654151804b077e 0x21140be84070256 0x28fc18e877f1122 0x1fc40e181ef0a4a) (w 0x223c08287d101b2 0xcc43780231112 0x44023805f0ae2 0x12c0eb88968097)) (q (w 0x8c444812508b2 0x11c019805f0ae2 0x12e0088001003e 0x19c026c2e7059d) (w 0xf84191832100d6 0x7c0f780470096 0x1b84437888f0002 0x4402f80330a4a)))) (q (q (q (w 0x13419040018036 0x138c1e8833e808f 0x222409581d68097 0x12c2c682cb0126) (w 0x2222025c525147e 0x11d42af80d30256 0x16bc2728577154e 0xc5c59782710972)) (q (w 0x168459a804b03d6 0x37444a8897011a 0x223c422888b01aa 0x1dfc00085b710de) (w 0xcc008831d0f2e 0x11c191404b80be 0x11e01b81ef00d6 0x2254009808d01f5))) (q (q (w 0x11641fe8889008e 0x4740058059006e 0x1b84025858707c2 0x222c18e85250e96) (w 0x21bc02f888f108a 0x6c00080110066 0x95c2ae82448017 0x5f42a28595007a)) (q (w 0x2342ba403d81ba 0x22242568605112a 0x82c2fe85df0112 0x61402c806719fa) (w 0xa0408287d1007a 0x223c422888b02ea 0x2c1cb80010b6e 0x21bc02f827304c6))))) (q (q (q (q (w 0x552025c0110066 0x28fc0468007800e 0xafc407404d8a4a 0x4ac08f80539112) (w 0x211422c8895009a 0xcc437805f111e 0x117a026c0010022 0x6bc25b803f0abe)) (q (w 0x133c1fb89c10866 0x222c0be804d110e 0x42db888f108a 0x4cc131831d0e96) (w 0x21bc06e805f04e6 0x552026c0330022 0x28fc44788950072 0x61402c80d50a4a))) (q (q (w 0x441398263009a 0x5dc039403980be 0x1a4031c55f112a 0x1340c28039110e) (w 0x16dc44788451116 0x98c18e874b0002 0x21bc06e805f04e6 0x1b201cc0110066)) (q (w 0x14a026c31d0efe 0x14e42285c70256 0x1b614f82b90fa1 0x14c0c2805900b6) (w 0x1342ba85770bfa 0x23430e84b90c16 0x2114445889519f6 0x1e5c00585b7111e)))) (q (q (q (w 0x17c1398263063a 0x4025801f01ba 0x21bc01c831703ca 0x2702029c0330022) (w 0xfe0348185007e 0x6bc4e08433083d 0xfc18e874b02fa 0x16e13982630266)) (q (w 0x6142a3805900d9 0xfc2a8871f00b6 0x7940298887099e 0x374025801f0072) (w 0x16dc43788451116 0x9cc09982630002 0x225201cc0330022 0x225c1ee864b0026))) (q (q (w 0xa043a5888f108a 0x16408e83fd1112 0x161c01b84590002 0x21bc02f831d07c2) (w 0x4e01c80330022 0xccc38885e102b9 0x7bc0ed83210416 0xff40408013003e)) (q (w 0x4437888f02ea 0x9cc131800b072e 0x16408e85250dc2 0x4401c858707c2) (w 0x18a005c05f0066 0xdc00588870312 0x222c01c858707c2 0x16dc437888f108a))))))))) (q (q (q (q (q (q (q (q (w 0x98c18e874b0002 0x17c019801104e6 0x11c0c340018036 0x2e35286a30306) (w 0x464548085116d 0x1dc16583970a9d 0x4e2138a4907fa 0x441589dd0329)) (q (w 0x109c1dc8012806f 0x39424981a28027 0x139c242871d059a 0x304c0978aa10cbe) (w 0x16dc00988310986 0x20f4419811d08b2 0x13940674013907e 0x6b40738b850cfe))) (q (q (w 0x14944b4831d0f52 0x157a01cc83d023a 0x15dc18d84ef002a 0x1854316848506ae) (w 0x4bc550865f1476 0xe44188c13042e 0x2340098839179e 0x20cc412883d107e)) (q (w 0x408e803716e2 0x1a8c13989b508b2 0x20c18e87a90a22 0x1d9c28e85c48027) (w 0x291200aca6708ee 0x7c2ef856513f2 0xf440008525147e 0xe621a8670806f)))) (q (q (q (w 0x100447d802908ee 0x400a803700ee 0x2bc0c04029884e 0x3943d540298052) (w 0x304c55082290926 0x441884c3107e 0xa40098273136a 0xe420b40299432)) (q (w 0x1dc463d8477091e 0x39a01bc0010a4e 0x154c1bc84130b12 0x2f3c01b801f005a) (w 0x2094415883d107e 0xc743d4877f0002 0x3400985270ee2 0x5145b840138052))) (q (q (w 0x139428240138026 0x85c550860913c6 0x9cc4da8831107e 0xa400680131432) (w 0x124c20d40138002 0x173c2b283970bf6 0x25a416483650462 0xa6213882b0a4a)) (q (w 0x7bc3da83dd11c1 0xde14a84ba805b 0x22243e883dd112d 0x17a42b28ab48073) (w 0x20dc2d0877903be 0x1394273852f170a 0x20fc0cf85c5011a 0x1164419883d128a))))) (q (q (q (q (w 0x149451f831d0efe 0x40098021008f 0x1f241ee883e8097 0x30640c940539062) (w 0xb4272832301aa 0x269c00f80f30976 0x1dfc28886a30066 0x9cc4da8053063a)) (q (w 0x26d401c82c90002 0x134a01bc03704e6 0xdc25d805b89ca 0x413989b500a6) (w 0x2f32009c04b0026 0x2f3201bc0330002 0x4e00080330026 0xcdc19d8597154d))) (q (q (w 0x20f44f583c30b42 0x1e5c2e284b7107e 0x1e84312874b0efe 0x20ac4178837125a) (w 0x32fa025c001104a 0x17e32785c50352 0x12e00980210095 0x18e01987a112e5)) (q (w 0x2e8426740698002 0x1c65f68bf680db 0x3a4561405f80be 0x9b41d8878b0d26) (w 0x10a4224824f04d6 0xe5c019805f0a9e 0x12e009804b00d2 0x17da034c2070409)))) (q (q (q (w 0x20fc4f185e51642 0x149404685c512d2 0x20ac41e87a10592 0x842c480011066) (w 0x12e009804b0b6e 0x1c419c80571365 0x2dda02bc273136a 0x274c08189b300a2)) (q (w 0x18a039c0d501d2 0x12c000801300ae 0x20541bd83488097 0x64c357811d17ee) (w 0x15e46188c501de 0xce203bc4a70749 0x1d6c2f28573095e 0x278c3b785f70ad2))) (q (q (w 0x25a4419883d0786 0x26d441f81630a4a 0x1754330408184e6 0x12dc55385770c1e) (w 0x2342d48ab70bee 0xe8431283f70b42 0x20bc41b883d0592 0x26d441988251056)) (q (w 0x28fc18e877f04e6 0x149c3b8852512d2 0x28bc02c87388107 0x2224443820700da) (w 0x22d451a8422810b 0x840414093915e 0xfda057c001001a 0xb2404980bb80e2)))))) (q (q (q (q (q (w 0x404180af00d2 0x25a413989b5001a 0x1a602580130a4a 0x20ac03681e70109) (w 0x1b0c495406d8002 0x4cc4188291004a 0x308403b883304e6 0x18941fb808d09ca)) (q (w 0x26d441787a1107a 0x1fd2012c58904e6 0x277c12a8a03017a 0x22dc51a8131160a) (w 0x1be402b4077916a 0x1cc0c9811d00e2 0x401280770042 0x1ea43cb89b50e82))) (q (q (w 0x1a403682c9063a 0x12c00682730266 0x6cc41840258026 0x17140d589b50a46) (w 0x266c41b883304e6 0x43d0882f0b6e 0x40128013107a 0x12c02f80210097)) (q (w 0x1342ba40578026 0x136046861909ce 0x2cd42f284c10ae5 0x15b43ad86bb009a) (w 0x15c00f81ef0b1a 0x22ac45a808d0b42 0x16dc0128013115e 0x149451f831d0efe)))) (q (q (q (w 0x9cc4da81b2809b 0x26d402580250176 0x940a8804d04e6 0x263c2eb81d4804b) (w 0x174c2d686290bca 0x2b9431283c307ee 0x20ac417883d107e 0x9cc4da8833104a)) (q (w 0x12e18e87a90efe 0x4c00680010042 0x14465f4021804a 0x22dc45480110cbe) (w 0x2ea008c527110e 0x12c0088273136a 0x4c010800d0002 0x40198bcd004a))) (q (q (w 0x145c08e80288023 0xe5a009c4270002 0x109c0098a63076a 0x10424a871c8027) (w 0x56c1b28605090e 0x201c628869713ae 0x8613987411066 0x7043e48c210a7d)) (q (w 0x9cc4da8021037e 0x20ac2db84590022 0x4e00980011062 0x1724579844f148d) (w 0xe5a010c4270bbe 0x4c0dc80210796 0xd0c3eb40218022 0xe4164848b0fca))))) (q (q (q (q (w 0x17144da866b017e 0x965fb82730a22 0xa62728b851209 0x6d40dd80210049) (w 0x2ee2009c0110026 0xcd40a740218a66 0x17c400f866106ee 0xa8c57d82150556)) (q (w 0xc1c55c853f07ea 0x201c0e087c903be 0x2f3c08d87e90042 0x19ac3bf87a9107e) (w 0x144418e89b50d46 0x20cc412882b04e6 0x4e00980110002 0x10c2010c5d30041))) (q (q (w 0x225c3e8880f0916 0x2fc29987e48073 0x13942d883390a7e 0x10613989b500f6) (w 0x13624580210fc9 0x6d40dd80410049 0x3082009c0110026 0x26d4008883f0236)) (q (w 0x4417862504e6 0x46469140258026 0x26c2e28d2704aa 0x6ec65f81b50372) (w 0x4e0098011004a 0x1fa441b833d0c39 0x9656e883d1842 0x206c4108a7712d9)))) (q (q (q (w 0x92020c7c70fce 0x20fc13989b50236 0x9600080130022 0x1462d884311a45) (w 0x1f8c3e285a101c1 0x10402889430916 0x1060dc81bb036a 0x142012c011004a)) (q (w 0x6ec0da825508d2 0x9456e82f90372 0x4e00080130022 0x20fc0ef80210dd1) (w 0x20dc18e85a10f52 0x34008882b107a 0x4402080130002 0x201c0e08046804b))) (q (q (w 0x12c0ab80211826 0x34000882b107e 0x142000c31d0f52 0x8618e87a9009a) (w 0x8457580bf0b61 0x6e40dd81b50072 0x4c00680110002 0x1d9c5fb4001804a)) (q (w 0x9cc4da84d10a3a 0x124c58985c08023 0x4e29289690bf6 0x7a010c2b9003d) (w 0xa0403f4025849a 0x10614d801e8073 0x942023c29f003d 0xa8400f404b8502))))))) (q (q (q (q (q (q (w 0x15e15a801e809b 0x7a02fc1fb003d 0x86c00f4069856e 0x1c6140874880db) (w 0x7a039cbd7003d 0xe5400f40778526 0x1fe5ae801e80f7 0x13a2041c2810e6d)) (q (w 0xa0448a40858502 0x2be5d9801e8137 0x7a05dc28115e1 0x89c00f40bd84fa) (w 0x32e25f801e817f 0x7a02ec05d003d 0x88c00f40cf85fa 0x326064801e81a7))) (q (q (w 0x7a06fc117003d 0x21c00f40e18442 0x7e5b4801e810f 0x601b801b0001) (w 0xde2bf85790bed 0x1e2072cbf70b89 0x5c36340e98596 0x3b61a98000802f)) (q (w 0x3de000839700b9 0x3dc00081490195 0x11741ce852c8197 0x10343a140fb87ee) (w 0x174c31d85bf0a3a 0x4c2b388df11c2 0x1dd40a086630582 0x285a07ec0010a62)))) (q (q (q (w 0x8c42b385c1081a 0x174c04e41038002 0x23b204ec10311c2 0x274081c8df03e6) (w 0x3407e82550462 0x68405e409d8462 0x20fc42a80fa817b 0x17044af857d1106)) (q (w 0x159c08481f31236 0x1444352831d0e96 0x23429887751296 0x238408c88ae81f7) (w 0x2f8207dc0fb020f 0xa8c1f340bd817a 0x79402680410062 0x2efc12a40418816))) (q (q (w 0x182c09c89fd06ea 0x37c02088e10ba6 0xc743d4877f0002 0x2026c5311296) (w 0x15412041098e2a 0x95c0178059030a 0x284c0f280190546 0x1684205895f15ca)) (q (w 0x1a9418e877f0ace 0x3b4298894b0a22 0x200cc0fb020e 0x34941fb402f817a) (w 0x9540178019116a 0x1d2c006804d0212 0x136065809d063a 0x202ac1f3107d))))) (q (q (q (q (w 0xe14000409d85ae 0x41e1258000817b 0x2012c0250001 0x524000410985c6) (w 0x4360a080008217 0x2088c1470001 0x50c000411386d6 0x46e1c48000822f)) (q (w 0x208fc13d0001 0xdbc000412186e2 0x4a61b98000824b 0x2062c0c50001) (w 0xda4000412d86ce 0x4c63588000825f 0x2038c0710001 0xab40004137943e))) (q (q (w 0x4f64f780008277 0x209fca5b0001 0x1e8c000407780ee 0x50e60080008283) (w 0x20a2cb4d0001 0x3b409a40c38186 0x51e3678000826b 0x20a4c4a90001)) (q (w 0x20c000414d9262 0x21604280008107 0x20a7c7430001 0x2aa400040af815e) (w 0x56649b800082af 0x2066c0cd0001 0xe2c00040bb8176 0x2c6058800082b7)))) (q (q (q (w 0x20aec5370001 0x111400041618a76 0x59e076865c82c7 0x202ec05d0001) (w 0x198c00040cf819e 0x34e069800082d7 0x20b6ca690001 0x37c00040c98192)) (q (w 0x2e605c800081bf 0x205bc0b70001 0x285c0004087810e 0x5de07681bc82eb) (w 0xf2000c2b30001 0x3b4005403d81da 0x1b603681e28017 0x13602680cb01cd))) (q (q (w 0x132017c14b005d 0x139c20c404d8066 0x215446288d709da 0x2fdc12a87b70672) (w 0x1ea41ba80c30236 0x7cc69140cb863a 0x51c2ad40e78052 0x126c2d883390666)) (q (w 0x39e081814d01ce 0x78c0738bf70345 0x1d2c0a1809d016a 0x8c400680c5063a) (w 0x39e1cb805d024a 0x39c15180210431 0x13400681030196 0x39e1cb805d0462)))))) (q (q (q (q (q (w 0x3b66668b050fc9 0x50e1a6834f03c5 0x22f447085d308a5 0x21ec0f98882828f) (w 0x39e00d80e68297 0x174c2b5834511c1 0x2340b284e7087a 0xdc049862507ee)) (q (w 0x14c43ba831d0e96 0x24e081852512d2 0x5360df81c113a5 0x46c04982c10249) (w 0xe5c02e80fb04aa 0x174006801b0206 0x13411880e7072e 0x3402081468127))) (q (q (w 0x34c1cb805d0083 0x14c44a5831d0efe 0x640ab825481cf 0x6c069839700ba) (w 0x39c1cb805d001a 0x57200cc04d0126 0x24e012805d8ae2 0x6600c813b0032)) (q (w 0x220a069c1731155 0x39e61588750cbe 0x1642b383d70859 0x144435281850116) (w 0x85a07dc5311296 0x3408180fb13c6 0x47402680250462 0x24e00d80930032)))) (q (q (q (w 0xc743bf804101bd 0x24c07b85311296 0x6140294041809a 0x2c403680590062) (w 0xc74352874b02c6 0x47402680410a22 0xc600d80930032 0x18c0c28059019d)) (q (w 0x47402685110d4a 0x1a6a020c0310032 0xec46288b70876 0x9cc3a085a111ee) (w 0x161c06e85311296 0x214c01d88ec80a7 0xee2c380dd00a6 0xec47280c7117d))) (q (q (w 0x10403180e70116 0xc400c811d009a 0x7421f40198036 0x1a9423f862507ee) (w 0x4cc18e874b0a22 0x34c298877504e6 0x49a00ec31d0efe 0xcc00c40319a6a)) (q (w 0x943364019810e 0x61c31f87988077 0x20e2020c27304c6 0x22fa026c83700aa) (w 0x14e45e88c503e6 0x20bc4188bcf0c91 0x21f202ac839107e 0x4e4441406d8296))))) (q (q (q (q (w 0x161a049c88110fa 0x9cc1318185001e 0x31e08188e4801f 0x33e017815904a9) (w 0x34e19280d70031 0x27d42a140df815e 0x1fc5c28a110662 0x640ae80af02c2)) (q (w 0x32203fc0c501be 0x17c01d80e10196 0xc9406280bd03c6 0x1fc092800d0032) (w 0xfda01dc0cf015e 0x1dd4206891b151a 0x9cc29885c1136a 0x9540068565005e))) (q (q (w 0x2bc0b08159045e 0x4a4118807f0076 0xee01280d2805f 0x1042648a8b04a9) (w 0x11c02c807d061e 0x78c02a805f00ae 0x29c04e80ad0856 0x94118803b016a)) (q (w 0x64017812d018a 0xec2020c02f0212 0x78c02f80570c0e 0x4b40628019013a) (w 0x11c1928108808f 0xbc01280410336 0xbe05881e2804b 0x10600c801f02da)))) (q (q (q (w 0x32fc29e814d17ed 0x960128040808f 0x139426d40418216 0x156059825509ba) (w 0xec01280ab023e 0x9201dc01b0082 0x15202bc0191726 0x4bc08581490156)) (q (w 0x6c01d8057004a 0x1a403e80cc8077 0x2f44a9405580e6 0x1dc00c80550162) (w 0x514020803b00ae 0x15e06980558076 0x16c41a684e5184d 0x1ec0238cbf13a6))) (q (q (w 0x35413989b50042 0x61402c810f017e 0x9408e80190b0e 0x98c02083250076) (w 0x8602a805704e6 0x20fc134811f100d 0x8441c8831105e 0x47402a804100ae)) (q (w 0xba010c01b004a 0x8400c801f02c6 0x1d200cc0330076 0x6200fc4e50246) (w 0x1e043da4019810e 0x11ac157828f15f6 0x230a010c53103a2 0x1e6407f40258f4e)))))))) (q (q (q (q (w 0x943db85291062 0xa3c03080ec805f 0x1b4006802d0206 0x1ea413989b5009a) (w 0x14c29881d1063a 0x943db8d228077 0x70c051404197ee 0x139402081430056)) (q (w 0x78c06181a10022 0x1ea41398263020e 0x95408d8375063a 0x1061cb81ff0236) (w 0x2a2c63484cb18e9 0x11e09280a70382 0x12941a587eb0005 0x945fb8d1708f6))) (q (q (w 0x26d4131804704aa 0x41c0f1830f04e6 0x25a409282c1006e 0x7fc02080258a4a) (w 0x10e40604041872e 0x1edc1f780f50c22 0xbc0798cbd0c8e 0x2f845fb80e50022)) (q (w 0x1bec0ec82550efe 0x1ea413982630236 0x1422017c375063a 0xd2c206802d0cea) (w 0x147453184c30cd2 0x5a40b8819b037e 0x74413989b50e82 0xb0429286e10a62)))) (q (q (q (w 0xb44d44047824a 0x5f40eb80f2805b 0xa3c301832315f6 0x2f845fb8669005a) (w 0x98c1cb80470df6 0xc743bf8273136a 0x1494370853103a2 0x170a023c1250582)) (q (w 0x29c02340558b2e 0x104588802f024a 0x8c41cb810703fe 0x159c58288e0805f) (w 0x1ea407e80131846 0x4e00680c7063a 0x2152020c1c102d1 0x14c5fb8003160a))) (q (q (w 0xc743d4800d0026 0x14944b480c7006e 0x2d4053804104aa 0x9bc11880830582) (w 0x34c2001c04b04da 0x3f401d819b0002 0xb040094001801a 0x2f8401d808300e2)) (w 0x9bc13680030002 0x64017804d0096 0x18462 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,569514986697865568295440302195),(2,479137679226583892740415189155276554231831),(3,487304456093501456117074746980442778558474),(4,8701401335480732963349955216662553),(5,1072090532207275337998464704534),(6,1917034),(7,17594266632199),(8,1058459722355245088),(10,1058466322848464928),(11,267425879341025079606414409759),(12,46),(13,33),(14,70729760915885174003327003),(15,3394610786059063386141),(16,69520835506141549144956970),(17,15168397426),(18,319901650182110964681894058635336061181999),(19,121510666289266),(20,113809654857817),(22,7139977698796631696544592413646880),(24,8634112167667781189674),(25,183),(26,120408737988662),(27,203417369485362),(28,113259362508847),(30,262474420197709230964178378775),(31,12323713114164265476107),(33,126457662873714),(34,106695672934762270240792590),(36,55009482455701102111481881),(38,8634112141279501828126),(39,108210298381827194577412143),(40,83568252682269),(42,34714767393885933318021884050347961799492711546914),(45,10671243353),(46,15705358450),(49,981897979067891742),(50,119309226369078),(54,8634112154473641459754),(56,15705202735),(60,8080619703639388446734),(64,391223812942663241679377793054),(65,128654807089199),(66,128653196148783),(68,954876934147416206),(69,8486484114702401265690),(70,8120770592),(71,113810125045905),(72,14698610711),(73,1053942376080834614),(74,65591162518627196704292979),(75,1360118426701742121),(76,276895188119542529707702894009510433681369394770706466),(77,8633846428353745231919),(78,1482931),(79,932356183070220359),(84,5755947167478973161532),(91,10671571058),(92,990895282853224602),(93,128657558978607),(94,1548469),(97,12684869662),(107,15503999183),(109,100063209275446),(113,927827291051507744),(115,981897980678684704),(116,8080187358075160879118),(117,109412398843081409199398927),(120,1040445315523797014),(124,8523328055557337899030),(128,166029410197518),(129,1035893892711276586),(130,463901001343295505),(131,15772000427),(132,1466482),(133,1794203),(134,14698127515),(136,14698143899),(137,12013887643),(139,1302683),(140,68724778598429),(141,1548445),(143,1286299),(144,12617859226),(146,12617924762),(148,11946770586),(151,12684976283),(152,10738720921),(153,3514703),(154,3320567071050024697862),(155,14765744338),(156,563016481593188412),(158,129207784259738),(159,11611226266),(160,1310879),(162,1540266),(167,120960977551517),(168,15772475506),(170,1612355193964904486),(171,11409793178),(172,11946664090),(173,1540247),(175,355810211233259546),(179,1992482575181083131910),(181,14698299549),(186,1794250),(187,381131206551394364065346872511855413346319),(189,8523382164179311132703),(191,14698610838),(192,113810125013137),(193,1288047087694594070),(194,1288047087694594062),(203,579425459663894030720105799722),(232,3481903),(234,14905419600110310195234),(235,562999983348113434),(241,12081004712),(244,68727262240860),(255,129207784661199),(257,1941645),(260,7600468428817527201818),(261,1058459725644046478),(278,1040455772629549103),(286,32342455257719094366240774),(298,1277980),(302,927825091356991543),(305,3514655),(313,428),(314,13872514559911175970872),(316,128658364293235),(319,129207784276138),(325,1360113478899417102),(326,1360113478899384334),(327,1360112928808026126),(328,8634058098081557733406),(365,129207784415402),(366,106393515726244408491163680),(373,10671571086),(376,120410617364630),(391,103365435662481),(392,111611974221965),(398,413),(399,113257550340174),(402,15705333875),(408,1728626),(412,6174736416),(419,14564294809),(459,15436898419),(460,127007485706263),(464,8633787858466026315806),(466,14497235097),(473,129208120205426),(484,8486475168537988677782),(496,17594266599438),(507,193520221151264),(514,120960977182834),(517,13208413755560050876454),(537,43435876941838),(544,247605237042488134778759692312),(547,1053962173397565454),(561,1504246261309063182),(563,563016481593032760),(565,927828394320977935),(609,981871590386171934),(614,819705165866516512),(623,68725584363552),(629,299611715936415142285970522137),(631,30790016974870),(648,432),(649,14698143886),(658,420),(659,416),(664,424),(670,193520221159456),(674,463901001343385614),(687,224852409663494),(692,194620672491619),(695,68725382553625),(696,15705358563),(697,1824012830304206920),(707,17594266632214),(714,463901001410535438),(734,517972787932479526),(737,517290344743221005784890492409459530735650),(738,6174670880),(750,66528238952536),(754,1824026575273435208),(759,563016481593065532),(760,1837537374155546696),(761,68726658039856),(769,26391433527334),(777,355810211233259542),(785,68725382578205),(797,563016481593196636),(806,113257751445536),(807,113259898961952),(810,10551749296938616569873),(813,4464575980033731199001),(815,68725584298016),(818,114907354587184),(824,711654508400476190),(830,8634112154473641828406),(850,3547423),(855,1302685),(866,15906513068),(880,3449143),(900,15436054633),(928,3514715),(950,14020376745076430102620),(951,13651153631026661179442),(952,3416427),(954,3481963),(964,819723859510845494),(972,8043600154838469697559),(974,1035907085977919535),(976,113260301525022),(984,856716772695067061192363753550),(1043,2914833287466285522969),(1167,1693419988130259032),(1171,183623744012302),(1177,1058470171944501402),(1189,3481959),(1204,3449203),(1242,3514721),(1248,183623744045070),(1255,3547439),(1265,86869271273502),(1269,13872987458213014601758),(1273,5829855740959857762334),(1309,1711436585058926652),(1311,3449191),(1318,120410617782426),(1326,1558314196654440474),(1347,129207784538314),(1348,1630371791766306890),(1354,127007687565462),(1360,1585335794418778144),(1369,1585335794418704416),(1373,193519952715808),(1395,1468222412025290758),(1405,711647909250457630),(1411,7674638252319962136712),(1431,1693419988130259000),(1473,13651153627726985224245),(1474,15503917263),(1481,15503843483),(1496,986402128183607439),(1504,8486430115490425069607),(1531,14631010397),(1538,53199082463666751791022216),(1552,86871619870750),(1557,113261912137782),(1558,7600878300365559554063),(1569,126457663086742),(1631,13825605713),(1650,55616823422429918951276689),(1659,108203104088588605979025455),(1681,10201563225),(1683,113260167405646),(1690,128656685768782)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2572115 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1642318bc1051d 0x10340508c0508ee 0x11fc69340038622 0x70c009c64f00a2) (w 0x14c409981d10006 0x193a001c25504e6 0x80c3628bf7160e 0x68400185c91266)) (q (w 0xe12a83970186 0x46c0ac815b1885 0x6840158012805f 0x8415e80c30006) (w 0x41c0f182550032 0xe000802f0462 0x29342a084cb0791 0x840178025026e))) (q (q (w 0x49405a815b0462 0xe00c80010006 0x236c47085d3032d 0x2ec018806f0a8a) (w 0x4001806d009a 0x4f2000c2310032 0xce2001c001072e 0x1ea40068a3b1a46)) (q (w 0x70c6724013863a 0x2fdc0094021869e 0x55c01082f10036 0x29c038813f03c6) (w 0x4a40a28375015a 0x4e00c80030002 0x8609c80a9117d 0x20f446f81050fc5)))) (q (q (q (w 0x239c3848cf6804b 0x147409b402b91c2 0x9401580210bde 0xdd403880930026) (w 0x252c0008157028a 0x600c80030a62 0x612001c02b1105 0x98c08083e1007a)) (q (w 0x4e29881d104e6 0x16ac25884370ae5 0x17b42f5863b0eb6 0x17dc15285db0ad2) (w 0x1dfc305876f0132 0x25a401b86e1063a 0x27409240218a4a 0x1102000c001017a))) (q (q (w 0x170c2ec85db09d6 0x2cbc2ee8097095e 0x22043c485a10ede 0x180a012c8771086) (w 0x744145402b83de 0x34408a402f8a62 0x2241a681c3068e 0x22bc3ee87fd0416)) (q (w 0x201413a88028063 0x137201bc333069a 0x44c05980a5012a 0xdc05e81dd04fe) (w 0x1e5c1cb80d90062 0x35432a815f063a 0x98c0c280590b0e 0x64000811d04e6))))) (q (q (q (q (w 0x8c40b380248063 0x210c43d888304fe 0x3c0c280670062 0x774000811d072e) (w 0x1dfc139826305ca 0x74418e87a90f2e 0x6429289690a62 0xfac2738054804b)) (q (w 0x16840aa833b0bba 0x7bc41e89e313d6 0x20cc41b8829107e 0x1ea44a58025104a) (w 0xc74298877f0f2e 0x2972012c2e50032 0x22f4018ca87081a 0x22bc3ee81ff0416))) (q (q (w 0x1394008403791c2 0xee08f80b309ba 0x22d448f8ae702a9 0x211c2af8719063e) (w 0xe5c01b81ef0076 0x1e5c3a0800f02be 0x354298894b063a 0x19c02c86550b0e)) (q (w 0x4741398263030a 0x21d201bc0190002 0x1f3c0ff820b0062 0x16401b888310e6) (w 0x98c3a08655030a 0x4741cb827302be 0x512018c0190002 0x27cc4f5403785b6)))) (q (q (q (w 0x78c57d830f107a 0x8c409781070056 0xdc18e8797106e 0x6401280311052) (w 0x22a012c001072e 0x8f2015c11d0216 0x40c5c1857b0b4a 0x342b38cf70816)) (q (w 0x3c298894b0006 0x7bc08e852512d2 0x6400080250056 0x179c2f2853c8007) (w 0xfb413989b50b2a 0x8d40ea81ef0b7a 0xe845c18833009a 0x20942928969107e))) (q (q (w 0x252c41c8cf70b4a 0xc41b80250a62 0x1994237400f8032 0x103400780590506) (w 0x14c43ba804d1512 0x16f41e8883f0742 0x20dc0f780251072 0x3a015c0190006)) (q (w 0x1dd4015882f01d6 0x16f441f83a10a62 0x20dc0f780251072 0x1642001c0190006) (w 0xa0c2f6840d013e 0x1b42e98a89050e 0x149451f831d0efe 0x21ec33e85270ee2)))))) (q (q (q (q (q (w 0x21cc441805910fa 0xc414815f030a 0x9408e85110d4a 0x161a000c0190002) (w 0xc5401040038732 0x22da007c467066e 0x9cc4da800f1576 0x5fc012c4e50c9a)) (q (w 0xf844e780d50202 0x642db85890a22 0x4cc493402b8002 0xb040ac403184e6) (w 0x22d43b787b1006f 0x124c01888b71152 0x1d0427084dd07a2 0x94292896904e6))) (q (q (w 0x4041f080d50b6e 0x1a940c2811d139e 0x642c4802b0a22 0xb040b540258002) (w 0x18c3d080810ce2 0x1624012802b905e 0x1db2012c0010b6e 0x22dc0ac81251a4e)) (q (w 0x13bc19b80208063 0x60c08e80310582 0x9cc13188470b6e 0x8645b831d0f52) (w 0x75c27280911151 0x1624010817d001e 0x1bc45b88470b6e 0x6403788b50002)))) (q (q (q (w 0x1624015400f804a 0x3e00780010b6e 0x111c010c0bb0031 0x5bc04d8120804b) (w 0x7401f81348057 0x9cc09982630232 0x37428889cf0202 0x9cc131818507c2)) (q (w 0x2e200ec0250032 0x54c1ba8813037e 0x1fd431d86430a3a 0x22dc69a831f116a) (w 0x61406c811d003a 0x1ea4139826307c2 0x2342f8401d863a 0x22ac03580670abe))) (q (q (w 0x22d469a863b108e 0x3c00e806f116e 0xa444e0401d8032 0x19c4206814e804b) (w 0x4cc01287a11382 0x7a428e882f04e6 0x20fc007883913c6 0x43405c400f803a)) (q (w 0x19c428e811b0382 0x20bc3d083f700c6 0x3c2358273136a 0x42007c019003a) (w 0x159427285fb006e 0x2a5406b8b850926 0xf840c280d5023a 0x14944b4827304c6))))) (q (q (q (q (w 0x5f4078401d84f2 0x3c00e80590006 0xc9411640038002 0x137c00a8830803b) (w 0x3c1f18b8509ca 0x740018001107e 0xe0008019001e 0x3e43984a700f1)) (q (w 0x30ac00ac0451565 0x220c032800f10ea 0x20a400c8c2d10e6 0xc0328b850006) (w 0x600d80330002 0x400c803905d5 0x3e5d885128007 0x7600c80ad0105))) (q (q (w 0x400181bb0281 0x492001c001022e 0x9654a83a9016a 0x1e72018c42702e9) (w 0x26d401782dd0a8a 0xc409e82730462 0x60402c8025072e 0x1abc07781410332)) (q (w 0x400180330032 0x3e00e800e804b 0x1e742e285e719ed 0x26d416e802d051a) (w 0x28fc28889cf04e6 0x66402c8bf70a4a 0x3c04786af01de 0x94192800d045a)))) (q (q (q (w 0xc01980010032 0xc08b80008007 0xe0a880018036 0x2da007c51d0809) (w 0xf40eb401d8222 0x3643f588050ffa 0x2c45740258f32 0x6400085110c26)) (q (w 0x1ff40378012805b 0xbe06c802c8027 0x16dc01780130fe9 0x20f2009c0030032) (w 0x1fa441788370cb6 0x39a009c0030026 0xcc0008013006a 0x2acc07487f68027))) (q (q (w 0x400b84e5008a 0x11fc00c806f0fd6 0x139400a8874806f 0x6423f8017006a) (w 0xda00ac8430002 0x162441388050ba6 0x5e0098019001a 0x161c311868b02ed)) (q (w 0x9cc278800907c2 0x97445b80d9063a 0x22ac42387f5116a 0x174c00a4009802e) (w 0x30b4439888310fa 0x6400980330012 0x308455d40098b12 0x24417831d0e96))))))) (q (q (q (q (q (w 0x1e6421980048013 0x40401187f91006 0xb43a581d101b2 0x15c4000831d0a62) (w 0x1600c806f0066 0x1fbc01a804910e9 0x240098001000a 0xbc43940058066)) (q (w 0xcc00480050fea 0x1401184c2800b 0x400980090ae2 0xa406c80f8800b) (w 0x1fda004c0050b12 0x244028aa102f6 0x1624014831d0e96 0x201a004c001000a))) (q (q (w 0x130c2b78339001e 0xa400487e9107e 0x2600080050b12 0xa400484cd01b5) (w 0x1401980010b12 0xa426f88bc8013 0x94005400f91c2 0x640188511001e)) (q (w 0xcc00480050002 0x401140138b6e 0x4e00480130ae2 0x137c09584ed000d) (w 0x1fac402880303ae 0x7bc00580d90f32 0x144451f8013001e 0x116400080190a4a)))) (q (q (q (w 0x160198009000a 0xcf43708a3f009d 0x1fa441b883d0a4a 0x160048019000a) (w 0x220c27884df01b5 0x400287ef1102 0x16c19c40058066 0x745fb8001000a)) (q (w 0x1600280010d5e 0x23143eb82a90be5 0x1600d8004800f 0xe92004c0010765) (w 0x2e00080050662 0x82007c2091151 0x402140098012 0x2600280090027))) (q (q (w 0x22a2009c0130009 0x565fb80e3003e 0x52009c0030025 0x5200bc4470232) (w 0x4c00c801700de 0x2403182550012 0x70c0158018802b 0x3a00bc11b000a)) (q (w 0x9c00b811d02be 0x4c03180010032 0x3e00d80150012 0x32fc223865f000d) (w 0x11ac009800d0012 0x1e00d800f0032 0x1c00281b90261 0x645c98084800b))))) (q (w 0xe00280030002 0x1400884e50015 0xe000800300ba 0x4084811f02b1) (w 0x1b0006 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h48 h55 h56 h59 h61 h67 h69 h73 h95 h96 h107 h123 h128
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2572115 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3937,(R u1 Z8 1),(R u1 Z8 1)⟩,(R (R Z964 u67 67) u81 81),(R u98 Z1828 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R Z4048 u124 124),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,Z1129,(R u48 Z2020 48),Z3412⟩,⟨Z593,(R u82 Z1325 82),Z2285,Z3602⟩,⟨Z746,(R Z1521 u32 32),(R u98 (R u82 Z2577 82) 98),Z3827⟩⟩,⟨⟨⟨Z148,(R Z3959 u124 124),Z148,Z148⟩,(R u82 Z1000 82),Z1880,Z3001⟩,⟨⟨Z405,Z4093,Z405,Z405⟩,(R (R Z1181 u95 95) u119 119),Z2096,Z3464⟩,⟨Z621,(R Z1366 u59 59),(R u48 Z2331 48),Z3670⟩,⟨(R u48 Z781 48),(R u96 Z1644 96),(R u56 Z2652 56),Z3863⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3981,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1044,(R u34 Z1924 34),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4130,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,Z1235,(R u34 Z2137 34),Z3524⟩,⟨Z654,Z1414,(R (R Z2381 u112 112) u126 126),Z3739⟩,⟨(R u96 Z817 96),(R u34 Z1724 34),(R (R Z2726 u55 55) u61 61),Z3885⟩⟩,⟨⟨⟨Z308,Z4026,Z308,Z308⟩,(R u18 Z1089 18),Z1980,Z3328⟩,⟨⟨(R u73 Z539 73),(R Z4157 u126 126),(R u73 Z539 73),(R u73 Z539 73)⟩,(R u73 Z1277 73),(R (R (R u107 Z2221 107) u111 111) u123 123),Z3575⟩,⟨Z703,(R Z1471 u61 61),(R (R u48 Z2460 48) u64 64),Z3786⟩,⟨(R u82 Z914 82),(R u107 Z1780 107),(R (R Z2805 u120 120) u126 126),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3941,(R u1 Z89 1),(R u1 Z89 1)⟩,Z970,(R u98 Z1839 98),Z2965⟩,⟨⟨Z366,Z4055,Z366,Z366⟩,(R Z1151 u55 55),(R u48 Z2029 48),Z3424⟩,⟨Z604,(R u82 Z1332 82),(R Z2300 u61 61),Z3632⟩,⟨Z750,(R u96 Z1529 96),Z2594,Z3831⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3964,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1010 82),(R (R Z1900 u69 69) u97 97),Z3085⟩,⟨⟨(R u73 (R u65 Z441 65) 73),Z4104,(R u73 (R u65 Z441 65) 73),(R u73 (R u65 Z441 65) 73)⟩,(R u56 Z1192 56),(R u107 (R u73 Z2106 73) 107),Z3489⟩,⟨Z632,Z1381,Z2339,Z3684⟩,⟨Z788,(R u128 (R u96 Z1648 96) 128),Z2656,Z3873⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3997,(R Z269 u2 2),(R Z269 u2 2)⟩,Z1053,(R u98 Z1937 98),(R u63 Z3246 63)⟩,⟨⟨(R u73 Z489 73),Z4142,(R u73 Z489 73),(R u73 Z489 73)⟩,Z1248,(R u98 Z2151 98),Z3539⟩,⟨(R u73 Z663 73),(R u96 Z1425 96),(R u63 Z2396 63),Z3756⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1736 98),(R (R Z2747 u119 119) u125 125),Z3897⟩⟩,⟨⟨⟨Z315,Z4031,Z315,Z315⟩,Z1100,Z1985,Z3337⟩,⟨⟨(R u107 Z545 107),(R Z4165 u124 124),(R u107 Z545 107),(R u107 Z545 107)⟩,(R u18 Z1293 18),(R u48 Z2236 48),Z3582⟩,⟨Z718,Z1481,Z2511,Z3792⟩,⟨Z924,(R u34 Z1800 34),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3947,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z974 18),Z1860,Z2971⟩,⟨⟨Z380,Z4060,Z380,Z380⟩,Z1156,(R (R Z2063 u112 112) u120 120),Z3439⟩,⟨Z612,Z1342,(R (R Z2323 u111 111) u125 125),Z3639⟩,⟨(R Z771 u95 95),(R u96 Z1540 96),(R (R Z2620 u55 55) u59 59),Z3837⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3971,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,Z1023,(R u34 Z1906 34),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u73 (R u65 Z449 65) 73),Z4109,(R u73 (R u65 Z449 65) 73),(R u73 (R u65 Z449 65) 73)⟩,(R u96 Z1210 96),(R u34 Z2122 34),Z3496⟩,⟨(R Z639 u9 9),(R (R Z1393 u95 95) u123 123),(R u48 Z2344 48),Z3703⟩,⟨Z804,(R u96 (R Z1653 u95 95) 96),Z2671,Z3877⟩⟩,⟨⟨⟨Z289,Z4011,Z289,Z289⟩,(R (R Z1072 u69 69) u81 81),(R u98 Z1944 98),Z3319⟩,⟨⟨Z501,Z4148,Z501,Z501⟩,Z1262,(R u98 Z2160 98),Z3545⟩,⟨Z680,(R Z1444 u124 124),(R u48 Z2446 48),Z3761⟩,⟨(R u18 Z896 18),Z1746,Z2753,Z3902⟩⟩,⟨⟨⟨Z323,Z4036,Z323,Z323⟩,(R u82 Z1109 82),(R (R Z2008 u111 111) u119 119),Z3352⟩,⟨(R u107 (R u73 Z554 73) 107),(R u18 Z1302 18),(R u48 Z2242 48),Z3589⟩,⟨Z722,(R (R Z1497 u95 95) u125 125),(R (R Z2537 u81 81) u97 97),Z3803⟩,⟨Z937,(R u34 Z1811 34),Z2912,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3954,(R u1 Z104 1),(R u1 Z104 1)⟩,Z995,Z1872,Z2984⟩,⟨⟨Z400,Z4079,Z400,Z400⟩,(R Z1176 u95 95),(R (R Z2088 u9 9) u43 43),Z3458⟩,⟨Z616,Z1355,(R Z2327 u125 125),Z3651⟩,⟨(R (R Z776 u95 95) u111 111),(R u63 Z1569 63),(R (R Z2642 u119 119) u123 123),Z3859⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3976,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1037,(R u34 Z1917 34),Z3194⟩,⟨⟨Z459,Z4125,Z459,Z459⟩,(R u96 Z1216 96),(R u34 Z2131 34),Z3506⟩,⟨Z647,Z1402,Z2364,Z3726⟩,⟨(R u96 Z809 96),(R u34 (R u1 Z1669 1) 34),Z2710,Z3881⟩⟩,⟨⟨⟨Z300,Z4018,Z300,Z300⟩,(R u18 Z1081 18),Z1958,Z3323⟩,⟨⟨Z518,(R Z4152 u126 126),Z518,Z518⟩,Z1268,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3553⟩,⟨Z694,Z1455,(R (R u48 Z2456 48) u64 64),Z3765⟩,⟨(R u82 Z907 82),Z1765,(R u56 Z2767 56),Z3910⟩⟩,⟨⟨⟨Z346,Z4043,Z346,Z346⟩,(R u82 Z1119 82),(R u48 Z2013 48),Z3385⟩,⟨Z587,(R u18 Z1308 18),(R u107 Z2258 107),Z3595⟩,⟨Z726,Z1509,(R u34 (R u18 Z2551 18) 34),Z3809⟩,⟨Z948,(R u34 Z1815 34),(R (R Z2935 u59 59) u61 61),Z3932⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z3938 u124 124),(R u1 Z10 1),(R u1 Z10 1)⟩,(R (R Z966 u67 67) u81 81),(R u98 Z1829 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z353,(R Z4049 u126 126),Z353,Z353⟩,Z1132,(R u56 Z2021 56),Z3413⟩,⟨Z594,(R u82 Z1328 82),Z2294,Z3603⟩,⟨Z747,(R Z1526 u32 32),(R u98 (R u82 Z2583 82) 98),Z3828⟩⟩,⟨⟨⟨Z158,(R Z3960 u126 126),Z158,Z158⟩,(R u82 Z1007 82),Z1881,(R (R Z3012 u124 124) u126 126)⟩,⟨⟨(R u73 (R u65 Z434 65) 73),Z4097,(R u73 (R u65 Z434 65) 73),(R u73 (R u65 Z434 65) 73)⟩,Z1182,(R u73 Z2097 73),Z3465⟩,⟨Z622,(R Z1367 u59 59),(R u48 Z2332 48),Z3675⟩,⟨Z782,(R u128 (R u96 Z1645 96) 128),(R u56 Z2653 56),Z3864⟩⟩,⟨⟨⟨Z247,Z3983,Z247,Z247⟩,Z1046,Z1929,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R (R Z483 u2 2) u9 9),(R Z4131 u124 124),(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,Z1236,Z2140,Z3531⟩,⟨(R u73 Z656 73),(R Z1415 u32 32),(R u63 (R u48 Z2385 48) 63),Z3741⟩,⟨(R u96 Z820 96),(R u34 Z1726 34),Z2732,Z3886⟩⟩,⟨⟨⟨Z309,Z4027,Z309,Z309⟩,(R u18 Z1093 18),(R Z1982 u55 55),Z3331⟩,⟨⟨(R u73 Z541 73),Z4159,(R u73 Z541 73),(R u73 Z541 73)⟩,(R u73 Z1280 73),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3577⟩,⟨Z705,(R Z1472 u61 61),(R (R u48 Z2461 48) u64 64),Z3787⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u107 Z1789 107),(R u56 Z2871 56),(R Z3916 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3943,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u18 Z971 18),(R u98 Z1840 98),Z2966⟩,⟨⟨Z376,Z4057,Z376,Z376⟩,(R Z1153 u55 55),(R u56 (R u48 Z2031 48) 56),Z3432⟩,⟨Z605,(R u82 Z1334 82),(R Z2302 u61 61),Z3633⟩,⟨Z751,Z1532,(R (R Z2615 u55 55) u59 59),Z3832⟩⟩,⟨⟨⟨Z184,Z3965,Z184,Z184⟩,(R u82 Z1011 82),(R (R Z1901 u69 69) u97 97),Z3086⟩,⟨⟨(R u73 (R u65 Z443 65) 73),Z4106,(R u73 (R u65 Z443 65) 73),(R u73 (R u65 Z443 65) 73)⟩,(R u56 Z1198 56),(R u73 Z2109 73),Z3491⟩,⟨Z633,(R (R Z1389 u95 95) u123 123),(R u48 Z2341 48),Z3686⟩,⟨(R u48 Z790 48),(R u128 (R u96 Z1650 96) 128),(R u56 Z2664 56),Z3874⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4002,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1058,(R u98 Z1938 98),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u73 Z491 73),Z4143,(R u73 Z491 73),(R u73 Z491 73)⟩,(R Z1256 u9 9),(R u98 Z2154 98),Z3540⟩,⟨Z671,(R u96 Z1426 96),(R u63 Z2398 63),Z3758⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1739 98),(R (R Z2748 u119 119) u125 125),Z3898⟩⟩,⟨⟨⟨Z317,(R Z4032 u124 124),Z317,Z317⟩,(R u82 Z1103 82),Z1997,Z3339⟩,⟨⟨(R u107 Z548 107),(R Z4166 u126 126),(R u107 Z548 107),(R u107 Z548 107)⟩,(R u18 Z1296 18),Z2239,Z3585⟩,⟨Z719,Z1490,Z2512,Z3794⟩,⟨Z926,(R u34 Z1801 34),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3949,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z981 18),Z1862,Z2972⟩,⟨⟨Z385,Z4062,Z385,Z385⟩,Z1158,Z2064,Z3441⟩,⟨Z613,Z1343,(R Z2324 u111 111),Z3641⟩,⟨(R (R Z773 u95 95) u111 111),(R Z1551 u126 126),Z2623,Z3848⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3973,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,Z1025,(R u34 Z1910 34),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u73 (R u65 Z450 65) 73),Z4111,(R u73 (R u65 Z450 65) 73),(R u73 (R u65 Z450 65) 73)⟩,Z1211,(R u34 Z2125 34),Z3498⟩,⟨(R Z640 u9 9),Z1394,(R u48 Z2345 48),Z3706⟩,⟨Z805,(R u34 (R u1 Z1663 1) 34),(R (R Z2694 u120 120) u124 124),Z3878⟩⟩,⟨⟨⟨Z293,(R Z4013 u124 124),Z293,Z293⟩,(R (R Z1074 u69 69) u81 81),(R u98 Z1948 98),Z3320⟩,⟨⟨(R Z511 u66 66),(R Z4149 u124 124),(R Z511 u66 66),(R Z511 u66 66)⟩,(R u73 Z1264 73),(R u98 Z2161 98),Z3546⟩,⟨Z681,Z1447,(R u48 Z2448 48),Z3762⟩,⟨(R u18 Z898 18),Z1752,(R u56 Z2755 56),Z3904⟩⟩,⟨⟨⟨Z334,Z4038,Z334,Z334⟩,(R u82 Z1113 82),(R (R Z2009 u111 111) u119 119),Z3372⟩,⟨(R u107 Z557 107),(R u18 Z1303 18),Z2243,Z3591⟩,⟨Z723,(R (R Z1499 u95 95) u125 125),(R (R Z2538 u81 81) u97 97),Z3805⟩,⟨Z938,(R u34 Z1812 34),Z2922,Z3926⟩⟩⟩,⟨⟨⟨⟨Z141,Z3955,Z141,Z141⟩,(R u82 Z997 82),Z1874,Z2989⟩,⟨⟨Z401,Z4083,Z401,Z401⟩,(R (R Z1177 u95 95) u119 119),(R u107 Z2091 107),Z3460⟩,⟨Z617,(R Z1363 u59 59),(R (R Z2328 u111 111) u125 125),Z3654⟩,⟨Z777,(R u63 Z1571 63),(R (R Z2645 u119 119) u123 123),Z3860⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3978,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1038,(R u34 Z1918 34),Z3195⟩,⟨⟨Z471,Z4126,Z471,Z471⟩,(R u96 Z1222 96),(R u34 Z2132 34),Z3510⟩,⟨Z648,Z1403,(R (R Z2376 u112 112) u126 126),Z3733⟩,⟨(R u96 Z811 96),(R u34 Z1719 34),(R (R Z2721 u55 55) u61 61),Z3882⟩⟩,⟨⟨⟨Z302,Z4020,Z302,Z302⟩,(R u18 Z1082 18),Z1962,Z3324⟩,⟨⟨Z520,Z4153,Z520,Z520⟩,(R u73 Z1271 73),(R (R u107 Z2218 107) u111 111),Z3559⟩,⟨Z695,Z1464,(R u48 Z2457 48),Z3773⟩,⟨(R u82 Z909 82),(R Z1768 u43 43),(R u56 Z2768 56),Z3911⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4044,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,(R u82 Z1120 82),(R u56 Z2014 56),Z3392⟩,⟨Z588,(R u82 Z1316 82),(R (R Z2275 u112 112) u124 124),Z3596⟩,⟨Z729,Z1510,(R u34 (R u18 Z2557 18) 34),Z3813⟩,⟨Z950,Z1824,(R (R Z2938 u59 59) u61 61),Z3933⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3939 u126 126),(R u1 Z11 1),(R u1 Z11 1)⟩,(R (R Z967 u67 67) u81 81),(R u98 Z1836 98),(R Z2962 u123 123)⟩,⟨⟨Z364,Z4051,Z364,Z364⟩,Z1135,(R u56 (R u48 Z2025 48) 56),Z3415⟩,⟨Z599,(R u82 Z1329 82),(R Z2297 u61 61),Z3613⟩,⟨Z748,(R u96 Z1527 96),(R u98 (R u82 Z2586 82) 98),Z3829⟩⟩,⟨⟨⟨Z159,Z3961,Z159,Z159⟩,(R u82 Z1008 82),Z1886,(R (R Z3013 u124 124) u126 126)⟩,⟨⟨(R u73 (R u65 Z437 65) 73),(R Z4099 u124 124),(R u73 (R u65 Z437 65) 73),(R u73 (R u65 Z437 65) 73)⟩,(R u56 Z1186 56),(R u107 Z2102 107),Z3467⟩,⟨Z627,Z1369,(R u48 Z2333 48),Z3680⟩,⟨(R u48 Z784 48),(R u96 Z1646 96),(R u56 Z2654 56),Z3866⟩⟩,⟨⟨⟨Z261,Z3985,Z261,Z261⟩,Z1048,(R u98 Z1932 98),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R Z4132 u126 126),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,Z1239,(R u98 Z2145 98),Z3536⟩,⟨(R u73 Z657 73),(R u96 Z1421 96),(R u63 (R u48 Z2390 48) 63),Z3745⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 (R Z1729 u2 2) 34),Z2733,Z3895⟩⟩,⟨⟨⟨Z310,Z4028,Z310,Z310⟩,(R u18 Z1094 18),(R Z1983 u55 55),Z3333⟩,⟨⟨(R u107 (R u73 Z542 73) 107),(R Z4160 u124 124),(R u107 (R u73 Z542 73) 107),(R u107 (R u73 Z542 73) 107)⟩,Z1288,Z2223,Z3578⟩,⟨Z709,(R Z1473 u61 61),Z2488,Z3789⟩,⟨Z917,(R (R Z1795 u67 67) u97 97),(R u56 Z2872 56),(R Z3917 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3944,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z972 18),Z1852,Z2968⟩,⟨⟨Z377,Z4058,Z377,Z377⟩,(R Z1154 u55 55),Z2041,Z3434⟩,⟨Z607,Z1337,Z2307,Z3635⟩,⟨Z752,Z1534,(R (R Z2616 u55 55) u59 59),Z3833⟩⟩,⟨⟨⟨Z185,Z3967,Z185,Z185⟩,(R u82 Z1012 82),(R (R Z1903 u69 69) u97 97),Z3087⟩,⟨⟨(R u73 (R u65 Z446 65) 73),Z4107,(R u73 (R u65 Z446 65) 73),(R u73 (R u65 Z446 65) 73)⟩,(R u56 Z1201 56),Z2117,Z3493⟩,⟨Z634,(R (R Z1390 u95 95) u123 123),(R u48 Z2342 48),Z3688⟩,⟨(R u48 Z792 48),(R u128 (R u96 Z1651 96) 128),(R u56 Z2665 56),Z3875⟩⟩,⟨⟨⟨Z287,Z4005,Z287,Z287⟩,Z1064,(R u98 Z1942 98),Z3317⟩,⟨⟨Z497,Z4144,Z497,Z497⟩,(R Z1259 u9 9),(R u98 Z2157 98),Z3542⟩,⟨Z676,(R u96 Z1432 96),(R u63 Z2402 63),Z3759⟩,⟨(R u18 Z891 18),(R u98 Z1740 98),(R (R Z2750 u119 119) u125 125),Z3900⟩⟩,⟨⟨⟨Z318,(R Z4033 u126 126),Z318,Z318⟩,(R u82 Z1107 82),(R (R Z2005 u111 111) u119 119),Z3341⟩,⟨⟨(R u73 Z550 73),(R (R Z4167 u124 124) u126 126),(R u73 Z550 73),(R u73 Z550 73)⟩,(R u18 Z1297 18),(R u48 Z2240 48),Z3586⟩,⟨Z720,(R (R Z1495 u95 95) u125 125),Z2513,Z3800⟩,⟨Z934,(R u34 Z1802 34),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3951,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z983 18),Z1866,Z2977⟩,⟨⟨Z391,(R Z4063 u124 124),Z391,Z391⟩,Z1161,Z2070,Z3445⟩,⟨Z614,Z1344,(R (R Z2325 u111 111) u125 125),Z3642⟩,⟨(R (R Z774 u95 95) u111 111),(R u63 Z1566 63),Z2636,Z3854⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3974,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1027,(R u34 Z1912 34),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R u73 (R u65 Z452 65) 73),(R Z4112 u124 124),(R u73 (R u65 Z452 65) 73),(R u73 (R u65 Z452 65) 73)⟩,(R u96 Z1213 96),(R u34 Z2126 34),Z3500⟩,⟨(R Z643 u9 9),Z1397,Z2354,Z3708⟩,⟨(R u96 Z806 96),(R u34 (R u1 Z1666 1) 34),(R (R Z2699 u120 120) u124 124),Z3879⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z4015 u126 126),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1076,(R u98 Z1949 98),Z3321⟩,⟨⟨Z512,(R Z4150 u124 124),Z512,Z512⟩,Z1265,(R u107 Z2198 107),Z3547⟩,⟨Z688,Z1449,(R u48 Z2450 48),Z3763⟩,⟨(R u18 (R Z900 u2 2) 18),Z1753,(R u56 Z2757 56),Z3906⟩⟩,⟨⟨⟨Z335,Z4040,Z335,Z335⟩,(R u82 Z1114 82),(R (R Z2010 u111 111) u119 119),Z3375⟩,⟨Z565,(R u18 Z1305 18),(R Z2247 u43 43),Z3593⟩,⟨Z724,Z1500,(R (R Z2539 u81 81) u97 97),Z3806⟩,⟨Z940,(R u34 Z1813 34),(R (R Z2933 u59 59) u61 61),Z3928⟩⟩⟩,⟨⟨⟨⟨Z146,Z3956,Z146,Z146⟩,(R u82 Z998 82),Z1875,Z2990⟩,⟨⟨Z403,Z4088,Z403,Z403⟩,(R (R Z1179 u95 95) u119 119),(R u107 Z2093 107),Z3462⟩,⟨Z618,(R Z1364 u59 59),Z2329,Z3661⟩,⟨Z778,(R u63 Z1572 63),(R (R Z2646 u119 119) u123 123),Z3861⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z3979 u124 124),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1039,(R u34 Z1922 34),Z3196⟩,⟨⟨Z472,Z4127,Z472,Z472⟩,(R u96 Z1225 96),(R u34 Z2134 34),Z3517⟩,⟨(R u73 Z650 73),Z1404,(R (R Z2378 u112 112) u126 126),Z3735⟩,⟨Z814,(R u34 Z1720 34),(R (R Z2722 u55 55) u61 61),Z3883⟩⟩,⟨⟨⟨Z304,Z4022,Z304,Z304⟩,(R u18 Z1083 18),Z1971,Z3325⟩,⟨⟨Z529,Z4155,Z529,Z529⟩,(R u73 Z1273 73),(R (R (R u107 Z2219 107) u111 111) u123 123),Z3560⟩,⟨Z697,(R Z1469 u61 61),(R (R u48 Z2458 48) u64 64),Z3774⟩,⟨(R u82 Z910 82),(R Z1770 u43 43),Z2778,Z3912⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4045,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,(R u82 Z1121 82),(R u48 Z2016 48),Z3397⟩,⟨Z590,(R u82 Z1319 82),Z2276,Z3598⟩,⟨Z735,Z1519,(R u34 (R u18 Z2560 18) 34),Z3823⟩,⟨Z952,(R u98 Z1826 98),Z2958,Z3934⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z3940,(R (R (R u1 Z18 1) u2 2) u9 9),(R (R (R u1 Z18 1) u2 2) u9 9)⟩,(R (R Z969 u67 67) u81 81),(R u98 Z1838 98),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z365,Z4053,Z365,Z365⟩,Z1141,(R u56 (R u48 Z2028 48) 56),Z3417⟩,⟨Z601,(R u82 Z1331 82),(R Z2299 u61 61),Z3620⟩,⟨Z749,(R u96 Z1528 96),(R u98 (R u82 Z2587 82) 98),Z3830⟩⟩,⟨⟨⟨(R Z163 u2 2),Z3963,(R Z163 u2 2),(R Z163 u2 2)⟩,(R u82 Z1009 82),Z1892,(R (R Z3017 u124 124) u126 126)⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R Z4101 u126 126),(R u73 (R u65 Z440 65) 73),(R u73 (R u65 Z440 65) 73)⟩,(R u56 Z1189 56),(R u107 (R u73 Z2103 73) 107),Z3488⟩,⟨Z628,Z1370,Z2337,Z3682⟩,⟨(R u48 Z786 48),(R u128 (R u96 Z1647 96) 128),Z2655,Z3868⟩⟩,⟨⟨⟨Z262,Z3993,Z262,Z262⟩,Z1051,(R u98 Z1936 98),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u73 Z486 73),Z4141,(R u73 Z486 73),(R u73 Z486 73)⟩,Z1242,(R u98 Z2148 98),Z3538⟩,⟨Z660,Z1423,(R u63 (R u48 Z2392 48) 63),Z3749⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1735 98),Z2745,Z3896⟩⟩,⟨⟨⟨Z314,Z4029,Z314,Z314⟩,(R u18 Z1095 18),(R Z1984 u55 55),Z3335⟩,⟨⟨Z544,(R Z4161 u126 126),Z544,Z544⟩,(R u18 Z1290 18),(R u48 Z2235 48),Z3579⟩,⟨Z714,Z1478,Z2499,Z3791⟩,⟨Z922,Z1799,(R u56 Z2878 56),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3945,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z973 18),Z1854,Z2969⟩,⟨⟨Z378,Z4059,Z378,Z378⟩,(R Z1155 u55 55),Z2044,Z3437⟩,⟨Z611,Z1341,Z2311,Z3637⟩,⟨Z755,(R u96 Z1538 96),(R (R Z2619 u55 55) u59 59),Z3835⟩⟩,⟨⟨⟨Z187,Z3969,Z187,Z187⟩,Z1021,Z1905,Z3091⟩,⟨⟨(R u73 (R u65 Z447 65) 73),Z4108,(R u73 (R u65 Z447 65) 73),(R u73 (R u65 Z447 65) 73)⟩,(R Z1203 u32 32),(R u34 Z2119 34),Z3495⟩,⟨Z638,(R (R Z1392 u95 95) u123 123),(R u48 Z2343 48),Z3697⟩,⟨(R u48 Z795 48),(R u128 (R u96 Z1652 96) 128),(R u56 Z2666 56),Z3876⟩⟩,⟨⟨⟨Z288,Z4007,Z288,Z288⟩,(R (R Z1070 u69 69) u81 81),(R u98 Z1943 98),Z3318⟩,⟨⟨Z498,Z4147,Z498,Z498⟩,(R Z1260 u9 9),(R u98 Z2158 98),Z3543⟩,⟨Z677,(R u96 Z1437 96),(R u48 Z2440 48),Z3760⟩,⟨(R u18 Z894 18),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2752 u119 119) u125 125),Z3901⟩⟩,⟨⟨⟨Z320,Z4034,Z320,Z320⟩,(R u82 Z1108 82),(R Z2006 u111 111),Z3351⟩,⟨(R u107 (R u73 Z551 73) 107),(R u18 Z1299 18),(R u48 Z2241 48),Z3587⟩,⟨Z721,(R (R Z1496 u95 95) u125 125),Z2525,Z3801⟩,⟨Z935,(R u34 Z1810 34),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3953,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z985 18),Z1867,Z2978⟩,⟨⟨Z398,(R Z4064 u126 126),Z398,Z398⟩,Z1167,(R (R Z2086 u9 9) u43 43),Z3456⟩,⟨Z615,Z1349,(R (R Z2326 u111 111) u125 125),Z3644⟩,⟨(R (R Z775 u95 95) u111 111),(R u63 Z1568 63),(R (R Z2641 u119 119) u123 123),Z3858⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3975,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1032,(R u34 Z1916 34),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R u73 Z455 73),(R Z4113 u126 126),(R u73 Z455 73),(R u73 Z455 73)⟩,Z1214,(R u34 Z2128 34),Z3505⟩,⟨(R u73 Z645 73),Z1398,Z2362,Z3710⟩,⟨Z808,(R u34 (R u1 Z1668 1) 34),Z2700,Z3880⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4017,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u18 Z1077 18),(R u98 Z1950 98),Z3322⟩,⟨⟨Z517,(R Z4151 u126 126),Z517,Z517⟩,(R u73 Z1267 73),(R u107 Z2205 107),Z3551⟩,⟨Z689,Z1453,(R u48 Z2453 48),Z3764⟩,⟨(R u82 Z906 82),Z1756,Z2762,Z3908⟩⟩,⟨⟨⟨Z336,Z4042,Z336,Z336⟩,(R u82 Z1115 82),Z2011,Z3380⟩,⟨Z574,(R u18 Z1306 18),(R u107 Z2253 107),Z3594⟩,⟨Z725,Z1507,Z2541,Z3808⟩,⟨Z941,(R u34 Z1814 34),(R (R Z2934 u59 59) u61 61),Z3930⟩⟩⟩,⟨⟨⟨⟨Z147,Z3958,Z147,Z147⟩,(R u82 Z999 82),Z1877,Z2991⟩,⟨⟨Z404,Z4091,Z404,Z404⟩,(R (R Z1180 u95 95) u119 119),(R u107 (R u73 Z2094 73) 107),Z3463⟩,⟨Z620,(R Z1365 u59 59),(R u48 Z2330 48),Z3665⟩,⟨Z779,(R u63 Z1573 63),Z2647,Z3862⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z3980 u126 126),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1043,(R u34 Z1923 34),Z3197⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4128,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,(R Z1231 u120 120),(R u34 Z2135 34),Z3521⟩,⟨(R u73 Z651 73),Z1410,(R (R Z2379 u112 112) u126 126),Z3738⟩,⟨(R u96 Z815 96),(R u34 Z1723 34),(R (R Z2724 u55 55) u61 61),Z3884⟩⟩,⟨⟨⟨Z307,Z4024,Z307,Z307⟩,(R u18 Z1087 18),(R Z1979 u55 55),Z3327⟩,⟨⟨(R (R Z536 u9 9) u43 43),(R Z4156 u124 124),(R (R Z536 u9 9) u43 43),(R (R Z536 u9 9) u43 43)⟩,Z1274,(R (R u107 Z2220 107) u123 123),Z3572⟩,⟨Z702,(R Z1470 u61 61),(R (R u48 Z2459 48) u64 64),Z3784⟩,⟨(R u82 Z912 82),(R u107 Z1777 107),Z2789,Z3913⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4047,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,Z1126,(R u56 (R u48 Z2019 48) 56),Z3399⟩,⟨Z591,(R u82 Z1323 82),Z2283,Z3601⟩,⟨Z745,Z1520,(R u34 (R u18 Z2561 18) 34),Z3826⟩,⟨Z961,(R u98 Z1827 98),(R (R Z2959 u123 123) u125 125),Z3935⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
