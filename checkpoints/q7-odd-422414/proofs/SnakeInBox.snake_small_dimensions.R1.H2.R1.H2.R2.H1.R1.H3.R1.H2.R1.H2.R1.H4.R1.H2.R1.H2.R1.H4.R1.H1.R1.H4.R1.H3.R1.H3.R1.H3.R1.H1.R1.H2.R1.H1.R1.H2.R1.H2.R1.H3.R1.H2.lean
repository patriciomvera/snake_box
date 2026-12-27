import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2501412 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 13825064990) (lf 548871) (lf 548871)) (lf 15906218125) (lf 6510223439) (lf 2007157)) (node (node (lf 5570224147) (lf 13825253454) (lf 5570224147) (lf 5570224147)) (lf 31339772796967) (lf 972895731106496662) (lf 3293473)) (node (lf 121508719730843) (lf 4094124077) (lf 6510321749) (lf 3359063)) (node (lf 56628540203047) (lf 14027399305) (lf 1612345848116297766) (lf 3416479))) (node (node (node (lf 1269901) (lf 1876003) (lf 1269901) (lf 1269901)) (lf 96218677297294) (lf 1008921229187940496) (lf 1693419988130267192)) (node (node (lf 47830836371475) (lf 128657491050586) (lf 47830836371475) (lf 47830836371475)) (lf 100617260679318) (lf 66526963769369) (lf 3440943)) (node (lf 10551681742394114621454) (lf 175925887434800) (lf 1008927826794610844) (lf 3375457)) (node (lf 7046766631) (lf 14698520779) (lf 66527500754985) (lf 100065222246416))) (node (node (node (lf 17043571204103) (lf 102266795671606) (lf 17043571204103) (lf 17043571204103)) (lf 97318457376912) (lf 6241820755) (lf 2040033)) (node (lf 84628054252200188107210760) (lf 101717107875993) (lf 136903761928345) (lf 3522875)) (node (lf 18143888220177) (lf 125358554317000) (lf 53332287299617) (lf 3178857)) (node (lf 1400875) (lf 15906480331) (lf 129207851638955) (lf 100065759117336))) (node (node (node (lf 1187857) (lf 12483076154) (lf 1187857) (lf 1187857)) (lf 4094074931) (lf 48934106587207) (lf 3178761)) (node (lf 32437673631771) (lf 103916399648939) (lf 121510733439131) (lf 3211591)) (node (lf 417827) (lf 126457663258823) (lf 15705342179) (lf 3359091)) (node (lf 15772115115) (lf 12322848423588720623630) (lf 130307430383788) (lf 102265050841116)))) (node (node (node (node (lf 2617368583) (lf 827422) (lf 2617368583) (lf 2617368583)) (lf 26941189316623) (lf 6510223433) (lf 958549)) (node (node (lf 99516339658901) (lf 136353267253326) (lf 99516339658901) (lf 99516339658901)) (lf 1396146674501828646) (lf 53332287348821) (lf 3227941)) (node (lf 8117288054694580748428) (lf 499757) (lf 6510321693) (lf 3539287)) (node (lf 88859811120682653817520134) (lf 1663051) (lf 128108608413863) (lf 3359103))) (node (node (node (lf 1400975) (lf 100067235512366) (lf 1400975) (lf 1400975)) (lf 3288719401) (lf 6107603027) (lf 16712016057)) (node (node (lf 47832447049751) (lf 126458870415456) (lf 47832447049751) (lf 47832447049751)) (lf 3825655833) (lf 123709622509781) (lf 3162419)) (node (lf 10551960965571011592206) (lf 581699) (lf 6510338079) (lf 3490145)) (node (lf 7046897705) (lf 15772278987) (lf 136904835915977) (lf 117657408552976))) (node (node (node (lf 43433863553039) (lf 119858981978166) (lf 43433863553039) (lf 43433863553039)) (lf 3691421747) (lf 7852499029) (lf 3195139)) (node (lf 88520954929289) (lf 136901614182553) (lf 52233044189267) (lf 3440961)) (node (lf 6509830173) (lf 56630687899719) (lf 12986944728738332016672) (lf 3359083)) (node (lf 58827831894059) (lf 14027432077) (lf 129758144315562) (lf 117657945423896))) (node (node (node (lf 114908697043081) (lf 136351925076026) (lf 114908697043081) (lf 114908697043081)) (lf 4094074901) (lf 52232641470487) (lf 3211543)) (node (lf 50029859659795) (lf 103366643826858) (lf 120960977617050) (lf 3162443)) (node (lf 1417385) (lf 5973286983) (lf 893029) (lf 3539315)) (node (lf 4094009387) (lf 114912858267791) (lf 7047094321) (lf 119857237147676)))) (node (node (node (node (lf 4765048839) (lf 16643981342) (lf 4765048839) (lf 4765048839)) (lf 1360113478899384334) (lf 114912858316945) (lf 136355885383892)) (node (node (lf 116560313417877) (lf 15369683030) (lf 116560313417877) (lf 116560313417877)) (lf 101717107957911) (lf 53332287348761) (lf 3162407)) (node (lf 8117414157133615890572) (lf 103916332548268) (lf 123709890977997) (lf 3391835)) (node (lf 127005875364007) (lf 58829979639883) (lf 1044962122311188646) (lf 3473791))) (node (node (node (lf 1663147) (lf 117659421818926) (lf 1663147) (lf 1663147)) (lf 3288719377) (lf 6107586579) (lf 7852630077)) (node (node (lf 12215058583) (lf 15436914790) (lf 12215058583) (lf 12215058583)) (lf 3825639449) (lf 136904298930391) (lf 3424567)) (node (lf 2214846493) (lf 630857) (lf 6376054863) (lf 3260771)) (node (lf 15637749927) (lf 6241755211) (lf 1117020815994978472) (lf 15369109520))) (node (node (node (lf 43433863667727) (lf 126456051843126) (lf 43433863667727) (lf 43433863667727)) (lf 3691405331) (lf 14295916693) (lf 3326211)) (node (lf 119309428007061) (lf 33539064487979) (lf 51133398212635) (lf 3547567)) (node (lf 87046200935750735069642768) (lf 98530627489893313900199942) (lf 15101272273) (lf 3285391)) (node (lf 102816082665643) (lf 1695823) (lf 893035) (lf 15369175064))) (node (node (node (lf 7674566190327676371080) (lf 15033172035) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12148170901) (lf 12617996333166656798742) (lf 3359007)) (node (lf 10404369013426366930962) (lf 102816283967642) (lf 1810525) (lf 3457359)) (node (lf 1876141) (lf 7047159881) (lf 1941733) (lf 3424633)) (node (lf 7315365933) (lf 114363102478478) (lf 202317119488048) (lf 126454307012636)))) (node (node (node (node (lf 109961364504713) (lf 13825064995) (lf 109961364504713) (lf 109961364504713)) (lf 96768768688294) (lf 123709085556881) (lf 66528306077753)) (node (node (lf 30238650343447) (lf 123159932829786) (lf 30238650343447) (lf 30238650343447)) (lf 101167352135846) (lf 53332287332377) (lf 3309867)) (node (lf 18144022421519) (lf 4094107697) (lf 123709890928797) (lf 3244381)) (node (lf 126456052433063) (lf 120410416455883) (lf 8121032807) (lf 85771570872336))) (node (node (node (lf 13758505101) (lf 15369355310) (lf 13758505101) (lf 13758505101)) (lf 97318524526737) (lf 14631469267) (lf 208914994790460)) (node (node (lf 48930482233367) (lf 16644874360) (lf 48930482233367) (lf 48930482233367)) (lf 8120639513) (lf 136903762043033) (lf 3359035)) (node (lf 53328528793625) (lf 1876169) (lf 1843297) (lf 3408231)) (node (lf 12416524425) (lf 7315628109) (lf 1630362445917470794) (lf 85772107743256))) (node (node (node (lf 13892722831) (lf 113262180548666) (lf 13892722831) (lf 13892722831)) (lf 12215287987) (lf 16443416725) (lf 3482023)) (node (lf 7969822186296669536392) (lf 1414163272303001642) (lf 12765570287955625000986) (lf 3260741)) (node (lf 123705863905425) (lf 127007486189767) (lf 1859683) (lf 3457393)) (node (lf 129205167038635) (lf 52232238784583) (lf 7315742765) (lf 10469228572))) (node (node (node (lf 7674638256168252833928) (lf 16643981379) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12685058197) (lf 119311441649815) (lf 3490079)) (node (lf 14698373275) (lf 4094124061) (lf 53332555816989) (lf 3293521)) (node (lf 30239724216359) (lf 15638012103) (lf 57731273482279) (lf 3187075)) (node (lf 12685025453) (lf 53331750412365) (lf 203417436569682) (lf 11677319198))))) (node (node (node (node (node (lf 1161964990027153414) (lf 14362001438) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 1433647) (lf 53331750412305) (lf 991349)) (node (node (lf 3422773267) (lf 15369617486) (lf 3422773267) (lf 3422773267)) (lf 31339772796951) (lf 118761685827734) (lf 3326241)) (node (lf 121508719730837) (lf 4094124061) (lf 53332555767837) (lf 3408215)) (node (lf 56628003266567) (lf 15638143177) (lf 1612345848116068390) (lf 3441021))) (node (node (node (lf 1400973) (lf 15435874339) (lf 1400973) (lf 1400973)) (lf 1450033) (lf 1728595) (lf 1693419988130136120)) (node (node (lf 47832446984211) (lf 136354072559706) (lf 47832446984211) (lf 47832446984211)) (lf 1515577) (lf 103971162662587912732344344) (lf 3457327)) (node (lf 10551960966121102983190) (lf 175925887434784) (lf 6510338139) (lf 3408225)) (node (lf 3825606697) (lf 15772262603) (lf 8121032777) (lf 102264245534736))) (node (node (node (lf 43431850270727) (lf 12214362166) (lf 43431850270727) (lf 43431850270727)) (lf 97318323159184) (lf 7852433491) (lf 2031840)) (node (lf 84122774184073) (lf 136901614297257) (lf 9150593986187843240088) (lf 3350935)) (node (lf 2214830105) (lf 1630279) (lf 12986944728738600517712) (lf 3211625)) (node (lf 32438747504683) (lf 13758980237) (lf 129758144512202) (lf 102264782405656))) (node (node (node (lf 44532435656719) (lf 15369453626) (lf 44532435656719) (lf 44532435656719)) (lf 7852171315) (lf 48934106587159) (lf 3211535)) (node (lf 50029859676187) (lf 103916399648923) (lf 120410684874907) (lf 3293511)) (node (lf 811043) (lf 126458200129735) (lf 1876069) (lf 3391859)) (node (lf 1053944579064430763) (lf 12322848423588720590862) (lf 7315726417) (lf 10469531676)))) (node (node (node (node (lf 4764852231) (lf 1875998) (lf 4764852231) (lf 4764852231)) (lf 25841409253391) (lf 6510223377) (lf 958517)) (node (node (lf 117108525703317) (lf 119861129461846) (lf 117108525703317) (lf 117108525703317)) (lf 1396146674501828630) (lf 66526426882133) (lf 3260709)) (node (lf 8117414157133615939732) (lf 499741) (lf 6241820701) (lf 3211609)) (node (lf 100617059377319) (lf 50033081294923) (lf 127008828350631) (lf 3383707))) (node (node (node (lf 1663119) (lf 102266258800686) (lf 1663119) (lf 1663119)) (lf 3288719401) (lf 6107619411) (lf 136904835801273)) (node (node (lf 47832446984199) (lf 128657893703776) (lf 47832446984199) (lf 47832446984199)) (lf 8120639543) (lf 136903762043093) (lf 3277107)) (node (lf 1318945) (lf 614467) (lf 6376087639) (lf 3514795)) (node (lf 11879653543) (lf 15772377291) (lf 136904835915945) (lf 119856431841296))) (node (node (node (lf 25840603750407) (lf 123157516910646) (lf 25840603750407) (lf 25840603750407)) (lf 3959857203) (lf 14564368595) (lf 3227907)) (node (lf 101715094462601) (lf 1116994424628740264) (lf 52233044189259) (lf 3473729)) (node (lf 2214797329) (lf 56630687948871) (lf 123709890961617) (lf 3391851)) (node (lf 10994520702001000833058) (lf 15906611405) (lf 1062978719843958954) (lf 119856968712216))) (node (node (node (lf 114910844559497) (lf 13825065027) (lf 114910844559497) (lf 114910844559497)) (lf 7852236853) (lf 47834326425623) (lf 3490073)) (node (lf 50031738740763) (lf 103366643826842) (lf 120960977551514) (lf 3195211)) (node (lf 1482921) (lf 7047028807) (lf 958565) (lf 3252619)) (node (lf 7315234859) (lf 113813078204559) (lf 202317388120144) (lf 123155772080156)))) (node (node (node (node (lf 9740061028098951421958) (lf 11677319203) (lf 9740061028098951421958) (lf 9740061028098951421958)) (lf 1360112928808026126) (lf 123709085573321) (lf 136355885383860)) (node (node (lf 1237015) (lf 126458199326806) (lf 1237015) (lf 1237015)) (lf 101717107859607) (lf 66526426882121) (lf 3309863)) (node (lf 18144022454295) (lf 103916332548252) (lf 123709890977949) (lf 3440987)) (node (lf 100067236446375) (lf 12175256455500821782594) (lf 127558852591782) (lf 3506559))) (node (node (node (lf 909820593553129612) (lf 119858445107246) (lf 909820593553129612) (lf 909820593553129612)) (lf 401453) (lf 102157552558725185994768402) (lf 7852499005)) (node (node (lf 14362542231) (lf 15704342629) (lf 14362542231) (lf 14362542231)) (lf 8120639541) (lf 123709622509721) (lf 3506487)) (node (lf 53328528793629) (lf 11953940565911115726914) (lf 6376054815) (lf 3309923)) (node (lf 12416589993) (lf 7315497035) (lf 1925227) (lf 126453501706256))) (node (node (node (lf 9961593097067841052678) (lf 128655075131446) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 3959840787) (lf 14832836821) (lf 3350935)) (node (lf 6789122479188201341064) (lf 33539064487963) (lf 52232909905995) (lf 3178821)) (node (lf 88521223381137) (lf 98531217785703672605851654) (lf 15101272225) (lf 3375473)) (node (lf 11745468587) (lf 44535523139655) (lf 7315742797) (lf 126454038577176))) (node (node (node (lf 7674638247921714299016) (lf 1876035) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16443154611) (lf 12617996332616565440534) (lf 3408159)) (node (lf 12550643867) (lf 1548349) (lf 53332555817045) (lf 3490127)) (node (lf 1876149) (lf 99135754527527676485877768) (lf 2007269) (lf 3449251)) (node (lf 11879686315) (lf 114363102445710) (lf 7852548179) (lf 128653330300956)))) (node (node (node (node (lf 109962438246537) (lf 14362001443) (lf 109962438246537) (lf 109962438246537)) (lf 792729753094504590) (lf 123709085524113) (lf 66528305946681)) (node (node (lf 47830836387863) (lf 14630559834) (lf 47830836387863) (lf 47830836387863)) (lf 101167352135830) (lf 66526426865689) (lf 3326251)) (node (lf 52229017165847) (lf 4094107681) (lf 123709890863261) (lf 3342685)) (node (lf 1384489) (lf 129206509478091) (lf 7047274569) (lf 9663922192))) (node (node (node (lf 13758603405) (lf 126455514972206) (lf 13758603405) (lf 13758603405)) (lf 97318524493969) (lf 14631485651) (lf 208914994659388)) (node (node (lf 48932092911641) (lf 128658296356966) (lf 48932092911641) (lf 48932092911641)) (lf 94300641405253634983526424) (lf 123709622493337) (lf 3391803)) (node (lf 2214846481) (lf 1745101) (lf 53332555800657) (lf 3424615)) (node (lf 15637881001) (lf 6241755149) (lf 1630362445917470762) (lf 10200793112))) (node (node (node (lf 113811198713999) (lf 117660227125306) (lf 113811198713999) (lf 113811198713999)) (lf 12483723443) (lf 9003002018649834406036) (lf 3514795)) (node (lf 7969822190145161576584) (lf 1414163272303001626) (lf 12765570287955624935450) (lf 3293509)) (node (lf 123156108083344) (lf 127008023060679) (lf 7181492323) (lf 3482023)) (node (lf 12550791339) (lf 44535523106831) (lf 893005) (lf 10469269532))) (node (node (node (lf 1812111379) (lf 117661569302606) (lf 1812111379) (lf 1812111379)) (lf 16443220149) (lf 118211661586583) (lf 3522847)) (node (lf 119859250954395) (lf 499771) (lf 6241869909) (lf 3162451)) (node (lf 56628003282983) (lf 13490512009) (lf 57731273252903) (lf 3219847)) (node (lf 11879686285) (lf 5436465229) (lf 203417436569650) (lf 12214255646))))) (node (node (node (node (node (lf 1006706695) (lf 14630469662) (lf 1006706695) (lf 1006706695)) (lf 26941189349415) (lf 5436465169) (lf 8121131093)) (node (node (lf 5570256915) (lf 126457662455886) (lf 5570256915) (lf 5570256915)) (lf 31339772698647) (lf 118211594469526) (lf 3178789)) (node (lf 121508719730829) (lf 4094074909) (lf 6510321741) (lf 3424599)) (node (lf 56628540137479) (lf 15638012041) (lf 1612345298024710182) (lf 3473789))) (node (node (node (lf 1663117) (lf 15704342563) (lf 1663117) (lf 1663117)) (lf 3288719405) (lf 50033618231379) (lf 1693419987324829752)) (node (node (lf 30238650327047) (lf 15033213024) (lf 30238650327047) (lf 30238650327047)) (lf 3825655861) (lf 103972048106303450790821912) (lf 3506479)) (node (lf 10551960966121102983182) (lf 175925887369248) (lf 6510338135) (lf 3440993)) (node (lf 3288670217) (lf 129207314800843) (lf 8121032745) (lf 9664225296))) (node (node (node (lf 25840603766799) (lf 113261912113206) (lf 25840603766799) (lf 25840603766799)) (lf 1466419) (lf 6241853525) (lf 3162371)) (node (lf 101715094462613) (lf 136901614297241) (lf 9150593986187843141784) (lf 3375425)) (node (lf 53328528777241) (lf 47834058006599) (lf 12986944728738600517664) (lf 3309929)) (node (lf 58827026571307) (lf 14832771277) (lf 129758144512170) (lf 10201096216))) (node (node (node (lf 82209907429036952849055752) (lf 126456320278586) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 4094107701) (lf 52232775720983) (lf 3244303)) (node (lf 50031738724379) (lf 102816351084699) (lf 120960977617098) (lf 3342663)) (node (lf 368681) (lf 1646665) (lf 827491) (lf 3424627)) (node (lf 1417261) (lf 12322848423038629232654) (lf 7315726385) (lf 113260167282716)))) (node (node (node (node (lf 2617434119) (lf 15435874334) (lf 2617434119) (lf 2617434119)) (lf 1360113478899417126) (lf 101553310987325458780586000) (lf 8121131093)) (node (node (lf 117110136316053) (lf 123159664394326) (lf 117110136316053) (lf 117110136316053)) (lf 1396146674501730326) (lf 53332287348809) (lf 3309861)) (node (lf 8117414157133615939724) (lf 103916399665309) (lf 105180088500219139439820828) (lf 3342681)) (node (lf 127005338443943) (lf 58829174317131) (lf 127558852821190) (lf 3408255))) (node (node (node (lf 1400987) (lf 11677491246) (lf 1400987) (lf 1400987)) (lf 3288719377) (lf 50033618214931) (lf 1121530463204868280)) (node (node (lf 84023517546404981246148614) (lf 136354475212896) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 66524279136297) (lf 119311441764505) (lf 3359031)) (node (lf 18144022470681) (lf 680003) (lf 6376087631) (lf 3539297)) (node (lf 12416524455) (lf 1679437) (lf 136904835670185) (lf 123154966773776))) (node (node (node (lf 43432789794823) (lf 12214640694) (lf 43432789794823) (lf 43432789794823)) (lf 32439284424723) (lf 14832804051) (lf 3260675)) (node (lf 119307280507017) (lf 1116994424494424216) (lf 51133398278219) (lf 3506497)) (node (lf 6509830169) (lf 47834057990151) (lf 15101305049) (lf 3457387)) (node (lf 10994736874783114616866) (lf 15906480269) (lf 129207784521898) (lf 123155503644696))) (node (node (node (lf 114910844690577) (lf 14362001475) (lf 114910844690577) (lf 114910844690577)) (lf 12416622771) (lf 12617996333166656897094) (lf 3244315)) (node (lf 10404224882845128286226) (lf 103366643761306) (lf 990912328639266970) (lf 3342667)) (node (lf 1876137) (lf 5973352521) (lf 1876195) (lf 3375481)) (node (lf 4094042157) (lf 114363102478534) (lf 202317388120112) (lf 10469810204)))) (node (node (node (node (lf 92919001391241) (lf 12214255651) (lf 92919001391241) (lf 92919001391241)) (lf 96218744414351) (lf 114912858284177) (lf 134705476960436)) (node (node (lf 17044108140563) (lf 128657222615126) (lf 17044108140563) (lf 17044108140563)) (lf 100617327796375) (lf 66526426882073) (lf 3162411)) (node (lf 18144022454287) (lf 103916332482716) (lf 121510733455517) (lf 3490139)) (node (lf 126455515512999) (lf 12175328513094859710530) (lf 127008761233574) (lf 3539327))) (node (node (node (lf 10537279629) (lf 123156980039726) (lf 10537279629) (lf 10537279629)) (lf 401449) (lf 120410953392339) (lf 7315628093)) (node (node (lf 14362787991) (lf 15705350250) (lf 14362787991) (lf 14362787991)) (lf 3825541145) (lf 136903762043081) (lf 3522871)) (node (lf 18144022437905) (lf 1679561) (lf 6375989279) (lf 3342691)) (node (lf 11879653513) (lf 6241787981) (lf 59930565173323) (lf 128652524994576))) (node (node (node (lf 9961593105863934074886) (lf 136351656640566) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 92484965266054652776169490) (lf 16443482325) (lf 3416479)) (node (lf 7969714099905612644488) (lf 33539064422427) (lf 50033349713947) (lf 3195205)) (node (lf 123705863938201) (lf 98531217821732469624815622) (lf 15101206689) (lf 3408241)) (node (lf 129204361732267) (lf 52232238784587) (lf 7315742765) (lf 128653061865496))) (node (node (node (lf 7674638256168252850316) (lf 15435874371) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12685090997) (lf 119311441748167) (lf 3440927)) (node (lf 14698127515) (lf 4094124085) (lf 53332555817037) (lf 3539279)) (node (lf 125356406571176) (lf 14027399367) (lf 1892455) (lf 3473785)) (node (lf 12684992683) (lf 113813011087502) (lf 7852548147) (lf 136349911810076)))) (node (node (node (node (lf 109962438312073) (lf 14630469667) (lf 109962438312073) (lf 109962438312073)) (lf 96768768688270) (lf 1008921229322191048) (lf 66527500640313)) (node (node (lf 47832447000599) (lf 15369715802) (lf 47832447000599) (lf 47832447000599)) (lf 828762948696850582) (lf 66526963769417) (lf 3359023)) (node (lf 52229017165839) (lf 4094042145) (lf 1008927827197329612) (lf 3162463)) (node (lf 3288670247) (lf 13893214411) (lf 7047274537) (lf 9663963152))) (node (node (node (lf 112710479126669) (lf 128654538260526) (lf 112710479126669) (lf 112710479126669)) (lf 97318457409704) (lf 1744981) (lf 208914457788476)) (node (node (lf 48932092846089) (lf 136354877866086) (lf 48932092846089) (lf 48932092846089)) (lf 101717107974297) (lf 136903762026649) (lf 3473723)) (node (lf 53328528793617) (lf 1876173) (lf 53332555800609) (lf 3457383)) (node (lf 15637749897) (lf 14027432139) (lf 1630362445917274154) (lf 10200834072))) (node (node (node (lf 13892968591) (lf 119859250413626) (lf 13892968591) (lf 13892968591)) (lf 1482805) (lf 1761367) (lf 3547567)) (node (lf 7969822190145161560200) (lf 1414163272302936090) (lf 12765570287405265141786) (lf 3342661)) (node (lf 319523) (lf 127008023109831) (lf 106993846205060452603936802) (lf 3506545)) (node (lf 129205167055019) (lf 43435743043599) (lf 892973) (lf 95667980976156))) (node (node (node (lf 1812127763) (lf 119860592590926) (lf 1812127763) (lf 1812127763)) (lf 9002857885867424759956) (lf 118761685926086) (lf 3178785)) (node (lf 1286173) (lf 33539064504349) (lf 6241869901) (lf 3277139)) (node (lf 56628540153895) (lf 14564335817) (lf 56631493189671) (lf 3375485)) (node (lf 15906250925) (lf 53331750412361) (lf 203417436438578) (lf 12482723870))))) (node (node (node (node (node (lf 1543626759) (lf 15033171998) (lf 1543626759) (lf 1543626759)) (lf 26941189349391) (lf 6510223437) (lf 8121131061)) (node (node (lf 5570453523) (lf 128656685744206) (lf 5570453523) (lf 5570453523)) (lf 30239992635415) (lf 1777753) (lf 3195173)) (node (lf 6936696433977169445004) (lf 499765) (lf 53332555702301) (lf 3490135)) (node (lf 88859811084653856798556166) (lf 8560262142083443769480) (lf 128108608643271) (lf 3539325))) (node (node (node (lf 1269903) (lf 16643981347) (lf 1269903) (lf 1269903)) (lf 3288719405) (lf 5839167571) (lf 16712016089)) (node (node (lf 47830836371463) (lf 15369764960) (lf 47830836371463) (lf 47830836371463)) (lf 3825655849) (lf 103972048137830297449857048) (lf 3522863)) (node (lf 10551960966121102950414) (lf 175925618933792) (lf 6510338127) (lf 3473761)) (node (lf 7046832169) (lf 14698537163) (lf 108807751456828358694338600) (lf 113259361976336))) (node (node (node (lf 43432789811215) (lf 117659958689846) (lf 43432789811215) (lf 43432789811215)) (lf 32439284441139) (lf 7852466261) (lf 3187075)) (node (lf 119307280507029) (lf 136901614280857) (lf 1794139) (lf 3408193)) (node (lf 2214830097) (lf 56630151028807) (lf 12986944728738600452128) (lf 3342697)) (node (lf 58827831877675) (lf 15906513101) (lf 1062978719843958954) (lf 113259898847256))) (node (node (node (lf 114908697059465) (lf 128655343566906) (lf 114908697059465) (lf 114908697059465)) (lf 7852204085) (lf 48934106488855) (lf 3490065)) (node (lf 32437673615379) (lf 846779546229620890) (lf 990912328639266970) (lf 3424585)) (node (lf 10773348927599370633250) (lf 5436416071) (lf 860261) (lf 3473779)) (node (lf 3288703019) (lf 114912858300615) (lf 7315529777) (lf 117658213859356)))) (node (node (node (node (lf 4764917767) (lf 15704342558) (lf 4764917767) (lf 4764917767)) (lf 1360113478899417102) (lf 123709085573325) (lf 8121131061)) (node (node (lf 116560313385109) (lf 14362124374) (lf 116560313385109) (lf 116560313385109)) (lf 1396146124410372118) (lf 66526963769431) (lf 3326245)) (node (lf 8117414155484147122316) (lf 103916399599773) (lf 123709890978005) (lf 3359067)) (node (lf 127005875314855) (lf 58829979623499) (lf 127558852821158) (lf 3441023))) (node (node (node (lf 1663131) (lf 113261375242286) (lf 1663131) (lf 1663131)) (lf 401455) (lf 5839151123) (lf 7852630109)) (node (node (lf 118209782161559) (lf 15435874405) (lf 118209782161559) (lf 118209782161559)) (lf 66524279136281) (lf 123709622509769) (lf 3408183)) (node (lf 18144022470673) (lf 811075) (lf 6376087583) (lf 3162467)) (node (lf 11342766217) (lf 5436448843) (lf 1049465172316979368) (lf 9664503824))) (node (node (node (lf 43433863536647) (lf 15369420854) (lf 43433863536647) (lf 43433863536647)) (lf 3959873587) (lf 16443416787) (lf 3293443)) (node (lf 119307280490633) (lf 1531963) (lf 51133398278171) (lf 3522881)) (node (lf 6509830161) (lf 56630151012359) (lf 15101305041) (lf 3539307)) (node (lf 10994736881380184383522) (lf 8707854109071898132620) (lf 1941613) (lf 10201374744))) (node (node (node (lf 6493974569610265067656) (lf 14630469699) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12685058227) (lf 12617996333166656897046) (lf 3277083)) (node (lf 10404368998033204142098) (lf 846779546229620890) (lf 120410617757850) (lf 3359055)) (node (lf 1482925) (lf 7047094345) (lf 1908965) (lf 3408249)) (node (lf 7315267629) (lf 936862535504150670) (lf 202317387923504) (lf 15369207836)))) (node (node (node (node (lf 110511187435657) (lf 12482723875) (lf 110511187435657) (lf 110511187435657)) (lf 792729753094504590) (lf 123709085573265) (lf 2039929)) (node (node (lf 17044108140551) (lf 136353804124246) (lf 17044108140551) (lf 17044108140551)) (lf 828762948696850582) (lf 66526963769429) (lf 3244331)) (node (lf 52229017165851) (lf 103915929829532) (lf 121510733389981) (lf 3539291)) (node (lf 126456052383911) (lf 12175328519691929477186) (lf 1908841) (lf 83572547584016))) (node (node (node (lf 11611021453) (lf 11677769774) (lf 11611021453) (lf 11611021453)) (lf 401425) (lf 14363033811) (lf 208914994790492)) (node (node (lf 1253401) (lf 16643981413) (lf 1253401) (lf 1253401)) (lf 8120639529) (lf 119311441666201) (lf 3211577)) (node (lf 2214846489) (lf 1745097) (lf 105784551419033653416149022) (lf 3359079)) (node (lf 15637815465) (lf 7315529805) (lf 58830516477995) (lf 136349106503696))) (node (node (node (lf 11745239183) (lf 12482797626) (lf 11745239183) (lf 11745239183)) (lf 102816619602099) (lf 14832803989) (lf 3449251)) (node (lf 7969822190145161576596) (lf 32439015923739) (lf 12765570287955625001034) (lf 3227973)) (node (lf 123705863938193) (lf 118211393167559) (lf 1013430876934635680) (lf 3441009)) (node (lf 12550774955) (lf 44535523139599) (lf 7315742797) (lf 136349643374616))) (node (node (node (lf 7674638256168252850312) (lf 15704342595) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12416622741) (lf 119311441748119) (lf 3473695)) (node (lf 120409073885339) (lf 4094124077) (lf 6510321755) (lf 3244369)) (node (lf 1368103) (lf 14564270279) (lf 57731273482311) (lf 3539321)) (node (lf 15906218155) (lf 1712209) (lf 7852417075) (lf 286750)))) (node (node (node (node (lf 1171597) (lf 15033172003) (lf 1171597) (lf 1171597)) (lf 96768768655502) (lf 941365585509941392) (lf 1693419988130267224)) (node (node (lf 30238650327059) (lf 126458467762266) (lf 30238650327059) (lf 30238650327059)) (lf 101167352037526) (lf 53332287234073) (lf 3408175)) (node (lf 17044242358287) (lf 3825606689) (lf 995415378645057692) (lf 3318163)) (node (lf 3825541159) (lf 129207314784459) (lf 66527500755017) (lf 95667175669776))) (node (node (node (lf 1171471) (lf 136351119769646) (lf 1171471) (lf 1171471)) (lf 97318457409680) (lf 5973385299) (lf 3129438)) (node (node (lf 84628054252200188107210772) (lf 136355146301546) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 136901614297269) (lf 123709622395033) (lf 3506491)) (node (lf 6509830175) (lf 1876181) (lf 53332555735073) (lf 3539303)) (node (lf 8560118009301034123400) (lf 14832738507) (lf 1630361895557480490) (lf 95667712540696))) (node (node (node (lf 113261375783055) (lf 123157785346106) (lf 113261375783055) (lf 113261375783055)) (lf 3825639475) (lf 52232775721043) (lf 3383707)) (node (lf 1269787) (lf 1414162721943142426) (lf 121510733439179) (lf 3162439)) (node (lf 352291) (lf 117661570236615) (lf 15436906723) (lf 3539313)) (node (lf 15772016811) (lf 12322848423588720623686) (lf 130307833233580) (lf 100066027552796))) (node (node (node (lf 3422740499) (lf 123159127523406) (lf 3422740499) (lf 3422740499)) (lf 1499191) (lf 118761685926038) (lf 3244321)) (node (lf 103914386186389) (lf 4094124085) (lf 6241869853) (lf 3342675)) (node (lf 30239724199943) (lf 15638077641) (lf 1612345848116297798) (lf 3391869)) (node (lf 15906349229) (lf 5436465225) (lf 203416228479026) (lf 548894))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23063d682311069 0x230e11b822f0f3d 0x2316200852707bd 0x231e0ae81630b01) (w 0xfc2464c37d0681 0x17c2465c3f506ea 0x11410748cd9186 0x23463c58736919f)) (q (w 0x1b14338c78b0ce1 0x22a42cc88ac91a7 0x235e3c586c491ab 0xfc246cc0eb0245) (w 0x237602d88db8822 0xc9c367c65d0d9d 0xc9c32d86cc91bf 0x37c17546cd8cf2))) (q (q (w 0x238e3b9877091c3 0x1dcc3ab48e58d92 0x8dc19348e78ee2 0x23ae075885e91d3) (w 0x1a72476c4b70681 0x1dcc392469d8f16 0x14a42a447258ee2 0x166430f4771827e)) (q (w 0x227c075886491df 0x23ce338872091e3 0x23d632f87890c7d 0x1c8247bc78b0ed9) (w 0x1e2c3c448f98f16 0x23f631f872111f7 0x23443b648ff8a92 0x24062cc88ef0afe)))) (q (q (q (w 0x1e6a481c78b0d71 0x239419349058816 0x196439e49078c46 0x1db2484c5850e7b) (w 0x242e31f88fb91f6 0x1ab2486c76d0c41 0xe9427248f791ee 0x24460d885b0921f)) (q (w 0xfcc489c3bd1191 0x245e3c58752922b 0x10541a049198f12 0x197433d491b8822) (w 0x247e0e085c4923b 0x882333c72b0ccd 0x604106492183ba 0x24960e082ec9247))) (q (q (w 0xc9a493c69d0ea5 0x1e4c31f4929845e 0x18fc32e87949257 0x1d6c33b467b8cf6) (w 0xd0c1fa492d8d46 0x24c61a1846c925f 0x24ce19182f90fd1 0x24d63fc81dd0ff9)) (q (w 0xa8249bc0930535 0x49249cc58502ee 0x24541fa493b81d6 0xfd401384ea922b) (w 0xa6249fc3a7127b 0x63c2c989418376 0x23362cc88cc9287 0x251629185291009))))) (q (q (q (q (w 0x251444c852f100d 0x251e0e4820e928b 0x252609f813b0f59 0x15244a5c61d0be1) (w 0x1b143908753064e 0x222c1ae889e929b 0x254620b83f2929f 0xa22354c7790d51)) (q (w 0xbec19049538556 0x183c17f863892ab 0x8ac2d285ec92af 0xdd41be848292b3) (w 0x1cde48b873692b7 0x257610e802b0b91 0x49a470c2f311c1 0x1b124afc1390132))) (q (q (w 0x1a8c10849619206 0x49c33b89638cb2 0x244e22589128cef 0x1c644b2c76b0dad) (w 0x163a38cc50d0666 0x234c09349678322 0x1e043914969864a 0x197c3be496b8efe)) (q (w 0x25be395872892db 0x1bca4b8c75b0de1 0x195c35846f38e56 0x1ac647985468caf) (w 0x23ce3bf87810d8d 0x14ac4024973864a 0x1c3e3c5870e92eb 0x19cc4bbc7810d75)))) (q (q (q (w 0x3cc07a885c92f3 0x25f6387877c92f7 0x1a3c19986530db9 0x2606209834092ff) (w 0x26024c1c35d07d9 0x1e3c31f49818a22 0x23b625688ec930b 0x261e29685311115)) (q (w 0x1b2a4c4c6590d45 0xa8c146496392c6 0x263620783409317 0x263e400853310f5) (w 0x263c29a85311005 0x26463c586ac931f 0x1b124c9c8e50c45 0x1dcc38249959322))) (q (q (w 0x1c024ccc675132f 0x195c33a499b8f16 0x17c432e875e933b 0x1a8c3ad8790933f) (w 0x268610886a38c7e 0x8444d1c65d0d4d 0x269e0e9821c934b 0x26a642382ab112d)) (q (w 0xa3a4d5c1910541 0x1e043bf49ad849e 0x19e632d8678935f 0x1b1432f86b905b5) (w 0x1c0646b87009363 0x26ce42582ab1159 0x59c35b877b0d0d 0x26de4488174936b)))))) (q (q (q (q (q (w 0x1a3a4dcc6d30665 0x882329c1670ca6 0x26ee0ed868f80ba 0x26f632a87630bf9) (w 0x13aa4dfc0270441 0x196c49549c1874e 0x14cc29288068cb7 0x271623d83f49387)) (q (w 0x271e175802d05d1 0x1c824e4c8fd0a8d 0x17224e5c2110d3a 0x25dc35749cd83ba) (w 0x274612782da939f 0x1f5a4e9c24505d5 0x258c19249d58c82 0x275e3c586ee92c7))) (q (q (w 0x1e0438849d98e42 0xfca381c70313b7 0x40c04849dd86ae 0x20c24efc27908ae) (w 0xfb24f0c7f90a66 0x22424f1c3f30056 0x1fe24f2c80b0a66 0x200a4f3c82f0a6a)) (q (w 0x14bc445497592ea 0x13924bac9750a66 0x64411049e9874e 0x227a4f6c03113d7) (w 0x235c3c449ef8856 0xc2c46bc63f064a 0x26ee4dd87fc93e3 0x228a4f9c30b0fb9)))) (q (q (q (w 0x160a4fac8110a5e 0x14d444449f78b32 0x14cc44b49f99022 0x1b3409349fb9022) (w 0x26d64da82ba8d9b 0x270c44685291005 0x22a4294880c93fb 0x28062ad880e93ff)) (q (w 0x14a4501c55b1155 0x9c40484a059402 0x202c29488a6940f 0x1fac07188989413) (w 0x28360ed821c9417 0x9cc12d4a0f80ba 0x203407087f09423 0x1cac3c94a1390ca))) (q (q (w 0x285633d81268f27 0x158250bc6590eb1 0x20fa50cc02f0b92 0x226250dc831091e) (w 0x172250ec7eb09fe 0x178250fc1f503fe 0x1082510c571078e 0x1d22511c3370676)) (q (w 0x28963b687498f16 0x289e18181c905b9 0x13ba514c22d064d 0x1dcc3b24a2b8846) (w 0x8c014806e8ecb 0x28be5128620945b 0x1b14518c78b0ec1 0x5a40b782ca9467))))) (q (q (q (q (w 0x28de301863a946b 0x18ec51cc8f30645 0x21240c0889e9477 0x16e43a4877c947b) (w 0x29065188752947f 0x290e3b187810d5d 0x18924b6c96d0ec1 0x9d41754a458eda)) (q (w 0x26bc3b74a4784da 0x292e31086371493 0x19124d8c9b10645 0xc3428a4d8ef2) (w 0x29460e28a4f82ce 0x1d8a529c6031021 0x28c43b64a558f02 0x17ec521828a94af))) (q (q (w 0x188c232828a94b3 0x197c32a876d0d5e 0x188a232c7610ec6 0x11a422f828b11ee) (w 0x161222fc4650bfa 0x1e0439c446582ee 0xaac45f44698ec6 0x5dc12282968d5f)) (q (w 0x191c3228002852f 0x191e1ba83628c8b 0x17f239cc9af0ea9 0x191c1f847618c06) (w 0x156c2df464787ea 0x1aec3c0869e8ec7 0x296e127828a91ef 0xc8c362865f0d5a)))) (q (q (q (w 0xaa415587d68d5b 0x21a40e4883e94bb 0x2986155882894bf 0x161232ec65d0d81) (w 0x15b42af46c18302 0x298e481877c8abf 0x2996016802f0b99 0x1732533c3a507e9)) (q (w 0x117a534c0290056 0x1892535c24f0c06 0x245c3774a6d8b32 0x245e32c86ca8ddf) (w 0x29be29385291001 0x29bc43f8535100d 0x29c64a283a514df 0x1d62539c1c10441))) (q (q (w 0x245e1938759922e 0x1fea4e7c9cf0511 0x17fa53ac84b0a52 0x165c1c34a77849e) (w 0x1bec3bc8684870f 0x14a43fc4a7982ce 0x203a53ec83514f7 0x1d3253fc8ab0a52)) (q (w 0x2a0e35e8a818eb6 0x7d60fa81f90439 0x1d2a542c1ab0439 0x2a0c2dd474b8f02) (w 0x197416c4a8385ba 0x249e493820e950f 0x1ba237dc7790df5 0xe4c36986e98ef2))))))) (q (q (q (q (q (q (w 0x143c4c04a898666 0x2a2e1d284ee9303 0xd02546c5d10c79 0x121423f83570952) (w 0x11fc1bb8360951f 0xd5c2414a91890a 0x17442f74a93895e 0x1cee3b9873a952b)) (q (w 0x2a5e0ca81ad0535 0x13aa54cc35d07e9 0x9c1f84a9b8a22 0x2a7e2888340953b) (w 0xd02550c51109c9 0xd5c1f64aa388a6 0x2a9e0b78242954b 0xd02489c9130905))) (q (q (w 0x16ea554c4a9095e 0x1d342f6820d0af2 0x195432c87530d3e 0x1ae435d86bd0cbe) (w 0x72418185d105ba 0x19662878a9e8cab 0x197e30184950c45 0x8fe1208169047d)) (q (w 0x10e2120c3e708f9 0x77c11046b9889a 0x1af651f863c8d77 0x83a3a6c4131319) (w 0x267c353498d9312 0x267e54b82a08d4f 0xccc0018a4d0da5 0x91c1268a4e8da7)))) (q (q (q (w 0x29360e48a82947f 0x261c43e852b10f5 0x2a0e4bf8166930f 0xd7a54bc44b086d) (w 0x102c2a44aab86ee 0x1d76395875c955b 0x1e82557c3a507d9 0x230a558c829008a)) (q (w 0x48a559c223043a 0x157a55ac5330136 0x1e043394ab78b16 0x18fc47d86229573) (w 0x151255dc60311f7 0x276c3c648fd91fa 0x2afe31f84d7157b 0x1b4a560c52309ee))) (q (q (w 0xdd42c94ac38716 0xbc2724ac586fe 0xc2c1914ac789d2 0x264e4c983229593) (w 0xb5e2df82d70bfd 0x72565c5d10b71 0x2ae43884acd86f6 0xccc4b286f69573)) (q (w 0x10fc2a08965881a 0x10943694acf86da 0x12ec1a04ad1885a 0x38c26d4ad3897e) (w 0x3840914ad58722 0x2b661e284ea95af 0x17410e83f1005a 0x4bc3dc4adb874e))))) (q (q (q (q (w 0xd742424add8f2e 0x2b8627b84da95bf 0x2a72542ca850441 0x1e3431f4a9d805e) (w 0x187438684a695c7 0x17c419386c306e2 0x207c001822f0ca2 0x17bc31a8324894f)) (q (w 0x111425384171186 0xfd41fb834308da 0x1364195838907e2 0x1d4c388870509ba) (w 0x1e2c3c087730d8a 0x18fc3c4878d0f1e 0x48c01f804b0142 0x37c2158125156a))) (q (q (w 0x196c38a44a78cf6 0x35c0dc801a8cb7 0x155404580d50373 0x1f743a68551082e) (w 0xe2427f83f11196 0x24c32d84dd09b2 0x2ad4091803f0f7e 0x20e441a867b024a)) (q (w 0x129e06f842b094e 0x1b1420b88c3064d 0x1e24243878b0aae 0x1bb232dc63f1576) (w 0xc1ca86510d86 0x1c163ae87288cf7 0x17b2388c39911b5 0x1a340b3859d046a)))) (q (q (q (w 0xc2419986db0e3e 0x18dc31e844704d6 0x18e2394c7530efa 0x17aa3aec3070c16) (w 0xc9a3c5c59b0812 0x1b1411a85ed0352 0x111c4bf478f8ea6 0x20b43c7854502ce)) (q (w 0x101c39088371026 0x29ec3be86370812 0x1e3c183863c8f1f 0x1df43908a7b0a8e) (w 0x25fe17982ec8f1f 0xca53dc4010bd5 0xff42a44ab5806a 0x2b9e0d5819495cb))) (q (q (w 0x1e4e31f87930e0d 0x142447e4ae988e2 0x2bb627b88fc95d7 0x1dfe3bf87810f19) (w 0x1e3631b87818c7e 0x1efa36ec6dd0665 0x1df431c4aef81ae 0x2bce05787be95e3)) (q (w 0x150a57ac8f30c79 0x15fa3c4c78911f2 0x1c1a47cc5eb0e6e 0x1dfc31e47078e56) (w 0x2a45744af78c7e 0x2be632e879495d3 0x17aa16fc63f05be 0x1ad257dc8ef11ce)))))) (q (q (q (q (q (w 0xa2c3ca86b58da2 0x1dfc31c46d18c7e 0xba4415477f8c7e 0x2bfe35a828e95fb) (w 0x11f2580c36108f9 0xd8c1f64b03890e 0x2c1e20085ee960b 0x2bf2485c90b11dd)) (q (w 0x48a57ec2f305f6 0x246431f4b098152 0x2c2e0ac87be9233 0x15fa586c8c30572) (w 0x5643cf4b0f8b32 0x2c4e0d9829e9623 0x163a58ac3890b99 0x1b5c1994b17831e))) (q (q (w 0x2c661af858c8daf 0x24442ca4b1b8b2e 0x165c2f549118b1a 0x2a861cf8aa0963b) (w 0x15fa58fc1b10b5d 0x3ac26d4b218ab2 0x1b6e36d83329647 0xc8a592c2b90f7d)) (q (w 0x187a593c2b90286 0x4fc3fc47258e4a 0x1e263c4863e9653 0x13ba38ac72b0e29) (w 0x2be431f4b2b81f2 0x2cb6054828a95f3 0x116a597c90b1075 0xc42e1445b8116)))) (q (q (q (w 0x13f431b4b318b8a 0x2be416d4b338bb6 0x298415c8af2966b 0x2396472832295e7) (w 0xfdc2028b110aad 0x18fc55e84d89623 0x2cde287890e957b 0x231259cc34b07bd)) (q (w 0xd7423e4b3b8696 0x2cfe0238124967b 0x120c378834307c5 0x28543c880930eb6) (w 0xaa419346f18c7e 0x2d060d7801c8eb7 0x1852308c5730c21 0x15cc30946158ae6))) (q (q (w 0x16be2b785ae8c27 0x17822d8c56f0b61 0x15c42ef45e18ae2 0x7360af81cc8bbf) (w 0xe5a1aac32906a9 0xcac1ca43978656 0xe4e1958392872b 0x169a0e7c15f039d)) (q (w 0x58412a45a78ace 0x10ce196843284ab 0x6220e5c15f0395 0x5740c3418982ba) (w 0xd4e1948352830f 0x15721a8c32906a1 0x14a44af455d82c6 0x236629788d892bf))))) (q (q (q (q (w 0x2b3a570c52315c1 0xcac33d4acf865a 0x29460af8a508cf7 0x2bb2561c32b1585) (w 0xcb45684aed8a46 0x193e327800295a3 0xa328c6510005 0x192c00146498c92)) (q (w 0xe32680028c97 0x59a326c68502cd 0x1a240b346858d0e 0x1a2634581668d0f) (w 0xcca0b3c68d02cd 0x1b64199468b8daa 0xdce37383728667 0x18fa29bc71d0a6d))) (q (q (w 0x1e4431f468d8f2a 0xdce3b983728c7f 0x1cba335c72b0cd5 0x1de436f46d58ef2) (w 0x1a463bc86908db3 0x14da34ac7790d29 0x1dec37545378ef2 0x19263bd86488dbf)) (q (w 0x1a2a342c77b0d09 0x1dac325468b8ef6 0x1a1e3b586868c97 0x1cc236bc76b0dad) (w 0x1d4400146e78ea2 0x1a263a886888007 0x1a02199c7510665 0x1c7c37146818e3e)))) (q (q (q (w 0x1bae38f86f88dc7 0x1b6a327c71f0c9d 0x1b0c34146db8e3e 0x1a6e361869a8d07) (w 0x1572328c6c30ca1 0x15822aec565065e 0x14cc58445618ada 0x1be60168a188d87)) (q (w 0x1b6a38ec53315d1 0x11b438fc4930916 0xfdc20c88cc8e57 0x1cc61a183ec8e5f) (w 0x1374239811f07c9 0x18fc4ed899712e2 0x2ce23a8cae3130a 0xc64310476b8722))) (q (q (w 0x26bc3b685ed0c72 0x18fc57188f5142e 0x1de617c83228ee7 0x2a0a3bdc2b91591) (w 0xae4193479186da 0x167c2d08a828f2b 0x2ba647a86c49433 0x276c31d88e109b1)) (q (w 0x238647a8ae30efa 0x17ba584c9190bdd 0xe645824b398eb2 0x2b2c540863e9687) (w 0x230c2f74b45907a 0x2d261fb8417168f 0x2d2e05380a10ca1 0xc925a6c3090ca5)))))))) (q (q (q (q (q (q (q (w 0x24425a7c8c313e6 0x1bcc2ac83df0686 0x2d4641c892b168a 0x2d4e1a683450da5) (w 0x2d5617d87590649 0x2d5e2d285a31505 0x1f744f984ff15ed 0x2d6e574832696b3)) (q (w 0x55c3df88c30572 0x20fc5ac8b5d82aa 0x156458d4b598256 0x43413c808e9637) (w 0x2ce659c832496bf 0xc9239cc7390c71 0x194437f4b618446 0x2d960bb859296c7))) (q (q (w 0x2da61a18b678b2e 0x2bda5b5c1c71505 0x2c2257bc83d0ba2 0x3dc4154b098ba2) (w 0x2b2419187dd05f6 0x2db409b87f896db 0x19e40914b6f8572 0x10c45614b719256)) (q (w 0x14b426c84db16e7 0x2dde1a183de96eb 0x27cc5bcc7810c75 0x180c28c84f116f7) (w 0x1fe25bec8390682 0x20cc5be8b7f8a5e 0x2df641c83410a1e 0x13625c0c6cf0645)))) (q (q (q (w 0x1c0c237497d92fa 0x10ac24a809b09b2 0x2e164798ac89707 0x1fe25becb7d107d) (w 0x2e1e21584d901c6 0xc8a5c4c5cf1661 0x19045be4b8b95d2 0x3944be863a96fb)) (q (w 0x1c3c5c3497d8606 0x1bbc1ef4b878efa 0x9142fe4b8d8bd6 0x238657188e114aa) (w 0x26c2378701064d 0x1efc3fc84950572 0x4ac0ab81551186 0x7dc58a8b8c8e03))) (q (q (w 0xd2c59885cf0bc2 0x20bc41d855f0b32 0x1ccc1a1872a962b 0x17e42ac855d1222) (w 0x2b8c4958a550e0e 0x38c5c1472b8aea 0x2e0e0ac87f90f7e 0x13fc1858b870c75)) (q (w 0x2cca5c3c83f0c06 0x2c5447a872b0efa 0x16cc41688371072 0xfdc41f86030856) (w 0xfd41a18472962b 0x1b34362803f1336 0x20a453080a9064e 0x1efc045810a94c3))))) (q (q (q (q (w 0xc9c19282b905e6 0x2e362e785c29667 0x17e431b83890ab2 0x1c3c51889af09ae) (w 0x2cca5c7c6c50d8e 0x14e43fc813b094e 0x2ba42ab84170f3e 0x105c4618b870fba)) (q (w 0x20e41a08557162a 0xc92253c83f16fa 0x13fc5c18b8f1186 0x4ac38087dd13e6) (w 0x20fc2158603094e 0xc2c4b9863a894f 0x11f24b9c60309fe 0x2c5621184cd16ee))) (q (q (w 0x17840fb8afd0c71 0x9142ac8b310b9e 0x188257ec5fd0bf2 0xc1c18485db16ae) (w 0x11fc31d863715e6 0x1bcc57e8423162a 0x24ac3b6877d14aa 0x20dc41788f515c6)) (q (w 0xd0421e8813105a 0x155c1fb86031072 0x7dc2f04b3396fa 0x2e0e2e185cd16ef) (w 0x11f459e83e70abe 0x2bcc15c8aee970f 0x4ec3fc4aef8546 0x11445778ae9064e)))) (q (q (q (w 0x105c3cf88c3170e 0x20e41a085571666 0x20fc253883116fa 0x1b3c3bd87be894f) (w 0x18ec461878702b2 0x180c27f830b12e6 0x2d743ee477b8256 0x20fc253812b0ef6)) (q (w 0x1dee488883a894f 0x20ea4b9c0930905 0xe445a84aef9632 0x2d2441d882f15e7) (w 0x23d43b987530b32 0x180c5be855707ee 0x129c41e85d1107e 0x129c41e85d116b2))) (q (q (w 0x2cce1228936894f 0x6525a4c2b91575 0xa6c1508911035a 0xd0c12285591052) (w 0x17f42fc8093013a 0x266c518846f08da 0xae430186230eda 0x12ec3df8487107e)) (q (w 0x129c25488310856 0x2b0a253c8390682 0x2d661a68b51868a 0x187a5aec6db0e89) (w 0x13aa58dc5f91636 0x28945654b8f874a 0x2896301855b11de 0x20f25b7cae916dd)))))) (q (q (q (q (q (w 0x18e42e785d10b86 0x138e27180f513e6 0x20e41a1834b0ef5 0xe2427184ea8ef7) (w 0x17e42ac877b07be 0x1d943798ac70846 0x23d44c2892b0efa 0xfdc41f8603105e)) (q (w 0x24442ad883a89c7 0xf9c41e8561168a 0x139448783890ef7 0x1d4c4a54b919072) (w 0xa625c9c8f50cb6 0x6bc07c8b9584b6 0x2e5e06e801b02d6 0xfdc3fc813b1725))) (q (q (w 0x155c20b88c30f3e 0xe943bd4b9396fa 0x196a3bdc8390712 0x29843df8b970546) (w 0x2e4c3fc8b490276 0x108c228877b09d6 0x105c3cf88c31722 0x20fc41c834109c6)) (q (w 0x129c4198b7d0aae 0x196e21a8ac689c7 0x1f745648b0d13e1 0x1b1456384230e02) (w 0x1dee095883f11ea 0x1dfe41e85d10efd 0x196c418877b09c5 0x20cc5be88390682)))) (q (q (q (w 0x2dbc27444e3894e 0x138c22584bb0f7e 0x20e41a084a71066 0xfd2253c83f16fa) (w 0x2dfc41944bb805e 0x138c32d89e089c7 0x2df441c8341094e 0x1dee27f897c894f)) (q (w 0x25f62ee85db1505 0x17ea530c5611221 0xbec4c94ac9848a 0x24642f54b0d8572) (w 0x2dfe2e885ea96fb 0xd4a5c8c42b1061 0x13aa5c9c6510dca 0x2e661c48b9781be))) (q (q (w 0x2e6e211838909c9 0x11fa5cec3a51705 0xbec46b4b9f8846 0x2e8e32084a69743) (w 0x2e9607184ff09b1 0x55446187950f7d 0x274a3cac1570256 0x238c58d4ba781be)) (q (w 0x2c6e59789850eca 0xd5255fc391157d 0x5dc2c74ba98016 0x1e2620087889757) (w 0xf841ef86e11751 0x2eb624e853b0d16 0x18825d7c9af0c6d 0x2ec62d285f10346))))) (q (q (q (q (w 0x151a5d9c5d10c6d 0x2ede2008bb59652 0xc8a5dcc7710ff1 0x181c15985fd04c2) (w 0x2534119823502ce 0x127429e8b150db6 0x13cc5dc84871436 0x23d42008bb709ea)) (q (w 0x1b3c495896f0de6 0x20fc4c287650d1a 0x98641b882d1026 0x17ea58ac43908f9) (w 0xd6c2c64bb78ab2 0xf845d483de9773 0x2eee05784829753 0x2ef61da83b107bd))) (q (q (w 0x2efe1f180070ca1 0x2eda5e0c28304a9 0x7b431c4bb7848a 0x97c0b385dd0bde) (w 0x1b6c399855d0bf6 0x2aec5d8861f0b46 0x261447187650c06 0x18fc50b8ae3135e)) (q (w 0x17ac317861e9787 0x20dc2d98bc2978b 0x2aea5e3c813105a 0x2f262e885ef063e) (w 0x18fc50b8bc7107a 0x14142808bc50b32 0x18fc50b898511c6 0x1004495896f0a92)))) (q (q (q (w 0x2f1e1d584e4978b 0x2f1641f8a1b1789 0x17ec2fc80870865 0x2f3607a84ea9797) (w 0x2f0a5e7c39707bd 0x10042a488ef1792 0x20dc28285010c06 0x238c41f8813105a)) (q (w 0x285c495896f130a 0xe245e64bc98c7e 0x11744168837175a 0x2f325d6c4f1092e) (w 0x156c41e8bd18756 0x141441984f1175a 0x1bcc5e585090fba 0x1bec4c2892b0eca))) (q (q (w 0x20dc28286031372 0x125c24e845d105a 0xee41d885b8975b 0x9845d68bc497a7) (w 0x1d1a130c83f1792 0xeac2e147478ca6 0x21c5b14bad8b9e 0x2d8e2fc85fb1796)) (q (w 0x2ed6495896f1769 0x2eca130c40104c2 0xeac2754bc58c06 0x281c06c4bc981f2) (w 0x16541bc858e81b3 0xbb4137825897ab 0x1ac40914bd785e2 0x2f6636283268d63))))))) (q (q (q (q (q (q (w 0x7845edc0f305d9 0xcec21b8aa097bb 0x1f741818b7897bf 0x20fc30184f10a26) (w 0x2f1a5f0c261106a 0x129c19b8be1086e 0x2f1e130883517be 0x121c41d872f0aad)) (q (w 0x18fc50b8b1b0e56 0x20e45d183ad0e02 0x20d41e8882d106e 0x16cc41f860304c2) (w 0x1c0641888330856 0x2b8c3b289af15f9 0x180c3808335130a 0x20fc41888330856))) (q (q (w 0x180c3bd87018fba 0x20fc41888330856 0x1364169863a8e57 0x1d944ed89af0bfa) (w 0x13c43bdc98515c6 0x2f1c419842b0e56 0x1cae41f86031062 0x174458dc2fb0c71)) (q (w 0x26bc41f8bc78c06 0x20ac395883d15c6 0x2f861a1858c8e57 0x2f8e11a82b712a9) (w 0x11b25f2c5e50c41 0x16645774be78696 0x15842e887730b2e 0x1c02577c603107a)))) (q (q (q (w 0x10ac47084f109fe 0x2e8c5778bdf1066 0x180c395883107a2 0x1c061308835107e) (w 0x12fc577cb251575 0x11841ef4b25890e 0x109c2728bc30712 0x176c2ac85f90846)) (q (w 0x20ec2f7858d0ba2 0xdfc1ba88cd1186 0x20b441b83f70836 0x20c413088351026) (w 0x24ac37989850eca 0x20fc301863f142e 0x1f7446189f09787 0x2fa6095815502b2))) (q (q (w 0x155a5a4c4951691 0x1efc5f48b251786 0x20d441f88311692 0x27cc31d4bc384c2) (w 0x26bc5e184f10a26 0x20d441f860315c6 0x2d1a5e1c70104c2 0x2c442ab85d10836)) (q (w 0x238457e84f1107a 0x2fa45e188330856 0xcd45928b490f7e 0x20d441f86030e02) (w 0x1d94395883104c2 0x285c57189af130a 0x27cc59347018c7e 0x51c5a7472b8fba))))) (q (q (q (q (w 0x2c2a57ec79f0fba 0xc82395cafd0e56 0x18344be82b7046a 0x2bf631e863b0c1e) (w 0x2382395c7950e55 0x155a470c6030856 0x17aa585c38306fe 0x155a588c3fb0bb6)) (q (w 0x156425985c3078e 0x108c5b785f90f7e 0x180c1cf8aa109d6 0x17e2592c9850eca) (w 0x20ec211858d0ab2 0x106c1ba88cd08fa 0x2aa4585855707ee 0x285c3958b25094e))) (q (q (w 0x261431f86cf0eca 0x20d438088390d1a 0x233641f860304c2 0x2bbe24384b315dd) (w 0x1b8c27583891751 0xfdc415816701ee 0xc1c2cc85a50b46 0x155c17d89f30612)) (q (w 0x174439586390ee6 0x1b3c4d786f315de 0x20f43468ae31256 0x11744098837119a) (w 0x180c13088350e02 0x144c5bd48cd907e 0x98441a88cd09e2 0x2dd2466c83f0c06)))) (q (q (q (w 0x10c21484d5099a 0xf8c1ef85a30bf2 0x170c1a185f10ab2 0xef458a879f1186) (w 0x20dc19d8419078e 0x10e1fb88331026 0x2c2e19b83751629 0x10c41d8af31079)) (q (w 0xfdc5858ba30e5e 0x1bcc50b872b0aae 0x2bbc367876513b6 0x2614571892b0c7e) (w 0x98441a87010d1a 0x2334419883f0c06 0xcdc1ad8b148087 0x1cbe2af8b308e57))) (q (q (w 0x173c28d84a70e56 0x18ec31b883d13e6 0x2b8c57789af178a 0x180c466804309e2) (w 0x98441a8701107e 0x9860498b9e8087 0xd02253c55d0bf1 0x2dda380c5170a2a)) (q (w 0x23362e185cd0796 0x1a1e34386970399 0x1a5e5e786e91371 0x169a579c2530bf9) (w 0x14042828b0b96ba 0x151c2a481a706e2 0x285c4b785eb0bde 0x17ba0d3c63f1256)))))) (q (q (q (q (q (w 0x25ac31e4b258dde 0x25ae28483030a8e 0x96a593c1930b1d 0x2d1e150829f04da) (w 0x2d2621780a108e5 0x2d3e25a84ab0681 0x15745e784610bf1 0x18bc4dc86d50dd2)) (q (w 0x1dc42a38489091a 0x1d944b8896f0bb6 0x261431f892b034e 0x1632230c13f0802) (w 0xd041a18b5d8b52 0x170c1c4839f118a 0x2dbc2ac8b6296df 0x1342a385010c5e))) (q (q (w 0x1d944b8896f0b9e 0x18fc49581a70de2 0x10042ba8617130a 0x16a62d48bb88de3) (w 0x20dc41c865b0de1 0x20cc3fc8813105a 0x1bc641888350086 0x59c4f982330649)) (q (w 0x25404b864f179a 0x2db409182b50562 0x13ac367891d01be 0x1dc41cf87bf0e5a) (w 0x1bc42438b4f0972 0x100409f84611062 0x204c41688371072 0x16cc3fc88350c2e)))) (q (q (q (w 0x118602185751066 0x1bc628084890a85 0x2d8e26084bd0681 0x1b742ce82330ca5) (w 0x1e2c3ae85eb0bde 0x2eb4409882d106e 0x4fc2a385010a0a 0x18fc50b8ae3135e)) (q (w 0x20d4200892b12de 0x20ec2af88330ff2 0xf14464446188c2 0x4fc2a3475d88a6) (w 0x20d4200892b12de 0x11863fc846109e2 0x69a464c43709c9 0x185c4168837027e))) (q (q (w 0xbec19141a78aea 0x2dbe1d08bcc96db 0x10c20085d1034d 0x2dde17d832496eb) (w 0x17ea5bacb751079 0x194c0e5860b0496 0x2dee40988370d36 0x1b7428086090c6d)) (q (w 0x17bc0f3859d16f6 0xe343c585bb0bd6 0x20dc5a284010ba2 0x1df43a9855b105a) (w 0x1d2c4c2876511ea 0x2dd441d883d15c6 0x118623087f9106a 0x18f25bac25905d1))))) (q (q (q (q (w 0x19443764b7b8bce 0x2d241f18bcf009a 0x1a540e54b9f8696 0x1d942fc4bad8c9a) (w 0x11c3664bb9930a 0x2f0e2cb858c8d9b 0x1186021864108c1 0x118427b84011769)) (q (w 0xe245c64461906a 0x9ee13d8614971b 0x2e8a5f4c01501b5 0x17c25f5c3370676) (w 0x19040214b5596aa 0x15642e2404388c2 0x2fb61c485ca88c3 0x2f9a5b9c42916e5))) (q (q (w 0x13925f3c7930856 0xd025f7c3cb0782 0x10045bf4bf1878a 0x2fd60fe807297e7) (w 0x11b45fbc3890e61 0x135a5fcc42b1582 0x266c387846d17ee 0x233419d88c89337)) (q (w 0x112c4644bfb973a 0x2ffe08987f897fb 0x1c1c2a183f717f1 0x2fe647a892b0e42) (w 0x2c12600c35d0b19 0x243a601c3ed06ee 0xe644644c058896 0x121c59488fc980f)))) (q (q (q (w 0x156c2bf4c09906a 0x303602c83f49817 0x303e02c83a907e9 0x131c1ae8b151446) (w 0x26e437483949823 0xd0c5ff84729827 0x1641f84bff87da 0x260c01583f2982b)) (q (w 0x2c7260cc35d182f 0x1c9c2e88c01142e 0x30442a3883d0ac2 0x20cc41a8c1907ee) (w 0x1744598883c8e4f 0x102420387290b9e 0x2bb447a87210a8e 0x2ca4393883b0abe))) (q (q (w 0x20bc409882d106e 0x20cc60488350086 0x151c2038c128e4f 0x1c841c484d917fe) (w 0x265c4ed848d0912 0x2b8c5fc88f51582 0x20bc4168837130a 0x18b2394c42b0086)) (q (w 0x2fe63008b1d8546 0x1e3a394c5b30e51 0x174447a83091652 0x1ca43c7c83d15ee) (w 0x1ca41fb8bb48e53 0x20d441987271062 0x1ca61fb89c88e4f 0x151c2058c150f3d))))))))) (q (q (q (q (q (q (q (q (w 0x10c41788f50e42 0x2ed61d28bfa95ef 0x20bc1d28b2915ed 0x1e3c59487290086) (w 0x13aa393c8350e4e 0xea44c147298e02 0x11b400783528f1f 0xd5c58a4af788de)) (q (w 0xa41f84bfb866e 0x30125ffc3a90b9a 0x2a742754c0588a6 0x260a608c3a51813) (w 0x1a2c3704c1b874e 0x8cc11a8652983b 0x16840be8580983f 0x3086140862082fb))) (q (q (w 0x266a611c0a9024d 0x11dc316499b8856 0x309e1c483f0984b 0x2a8a614c00b06a5) (w 0xea41f84c2b877e 0x236a617c059185b 0xe6c1f648db8736 0x237e46f872c9863)) (q (w 0x20aa619c0a911b1 0x9523bdc8e10ef6 0x1e2c544482b8d56 0x156c31f8b45142e) (w 0x1744021882d106e 0x30a450a48e1907a 0x2d2c4c2899708e2 0x102436e89b90db2)))) (q (q (q (w 0x2d1628285010a76 0xd025a5c3a51799 0x196c60c837f16de 0x1584470883b1802) (w 0x140427888391696 0x20cc28487dd0a0a 0x20bc41a872709ee 0x2d142a44b6f8086)) (q (w 0x1c9c409882d106e 0x23d43908043106a 0x14ec0d38a1a968b 0x23842e8883b168a) (w 0x2dbc4188b4b107a 0x14042788043105e 0x1f7427b88330a0a 0x1fe441a87270a12))) (q (q (w 0x1c9e2258438834f 0xe0c48847f995be 0x1c942a448e18b1a 0x286e02c83f28e4b) (w 0x2d725a2c02707e9 0xf1c1a04b4b86b2 0x2dbe0f4865296bb 0x152431285e9064d)) (q (w 0x23d44b788e30d8a 0x17c2614c92b130a 0x2ca40d34c358e0a 0x10ac23741a7906a) (w 0xd745c884dc9653 0x2e461f883f30712 0x10ac1a1879308d9 0x133c23688308f27))))) (q (q (q (q (w 0xfcc5c8834306ba 0x11b2267c7150e0e 0x2f1441e4b918856 0x2e8c4cd839b0efa) (w 0xfc41ae83771062 0x20e45f5874d12a2 0x266e320883f090e 0x180c59784cf1255)) (q (w 0x10c4178beb0e9a 0x69c320883f1072 0x180c4c944cf890e 0x1c441bb8ba29327) (w 0x266c5974c3792a2 0x10c41784cf0c06 0x121c0d38641107e 0x2fac3a6855700b2))) (q (q (w 0x10c41781571072 0x16461b44cf834e 0x1d342ab84cf1066 0x20e4021882f17d6) (w 0x25f2267c1a702ae 0x135c0cd82b3084a 0x1c5411e83270bda 0x88c0fd86c50ea6)) (q (w 0x1c42cc88f51256 0xe2441d883100ee 0xfc41ac835706f6 0x204c416883712a2) (w 0x10c4178beb0e9a 0x69c320883f1072 0x10c417805906ca 0x146c5d184f102ae)))) (q (q (q (w 0x69c26785131066 0x18c45678b2e83f7 0x17b457e84d70bb6 0x1d4c3be87150be2) (w 0x23d449582230d8a 0xe2441d80770b32 0x25441f8835906f6 0x1d34409882d106e)) (q (w 0x20e4021882f17d6 0x69c320883f00c2 0x20cc0fd805906ca 0x13c428d85131746) (w 0x20bc0d38157099e 0x1c0c23941fb8086 0x20fa212c42b09ae 0x133e0d3864115de))) (q (q (w 0x24441f6839b0ac1 0x241a3c9c793066a 0x2b4c3df814b0572 0x2cbc26788310f26) (w 0x20bc5f5874d090e 0x20fc30188390086 0x1dea3c9c1a70c82 0x69c320883f0c06)) (q (w 0x2e8c5fd88310856 0x1e4c2ab84f10a36 0x10c4178beb0e9a 0x69c461879f1072) (w 0x1e523bdc1fb1066 0x190441f877b15d2 0x24c4418477b834e 0x133c2c684870882)))))) (q (q (q (q (q (w 0x20ec2ab83b50e32 0x168c3ca85ef178a 0x1df438385970b32 0x24ac3b986c50ea6) (w 0x20dc301856111ea 0x2fac3a68539105a 0x3f441c8043105e 0x20f42e88641107e)) (q (w 0x131c2898c11034e 0x1d340fd88c30ef6 0x10c41781a717d6 0x13fc5bc41fb9072) (w 0x7ec4f987dd1066 0x69c320883f0c06 0x2e8c1ac855e899f 0xe9428883ed119a))) (q (q (w 0x180c267877f1822 0x1d34320883f13e6 0x10c41781a717d6 0xa62021c1fb1072) (w 0x197416e41a7848a 0x133e1c48b3a83f7 0x1dee307860d12f9 0x1dfe3268695039d)) (q (w 0x17223c9c2fb1081 0x4fc3fd479583be 0x204e25984828f3f 0xbc2417c2b910a9) (w 0x16944be483383ba 0x180c42a48378b46 0x20ee02e83f09073 0xc8a41ec0e70ca1)))) (q (q (q (w 0x18ea41fc2b3060e 0x241e183832304ce 0x24c611282290c99 0x193a4cdc2f3146d) (w 0x14641a049f381d2 0xac41914acf8a36 0x8a40b34aef85ea 0xe6c46e4225844a)) (q (w 0xbb413782f091bb 0x2cee4278174965f 0xbb25d1c5591785 0x157c2e64bc383ba) (w 0x30de301861e9823 0x88261cc05d07e9 0x2a7a61dca85032e 0x1c0c2364a9f88a6))) (q (q (w 0xcdc262470389ba 0x6d456644c38986 0x2942262c07100ea 0x4842ff89070106) (w 0x247451889af041e 0x1d4c3aa86cf1346 0x29fc5028a950ebe 0x5ec0c180930b9a)) (q (w 0x20d4241855f0846 0x174278875d09de 0x21c449f8029004e 0x201c2ba88a5114e) (w 0xfdc01f894513fa 0x13ba090ca6f07da 0x27f44a2847b004e 0x17fa41aca6f07d6))))) (q (q (q (q (w 0x230c19086c51462 0x91412d82ed05e6 0xa7c15082a304da 0x6042e68a75140a) (w 0x13bc53e855f0846 0xa402c802700ba 0x27fc1f58177128a 0x20d44fe8a6f06ba)) (q (w 0x26cc25c87cc87d7 0xd745a24a758552 0x1f62566ca6f13fa 0x3e407a87fd0caa) (w 0x170c2758a7f01be 0x256c21083c7078a 0x157c030894513fa 0xfac10846558aea))) (q (q (w 0x29fc54a875f1346 0xfb41f8803f17fe 0x29bc2ba855f0caa 0x108232ac8070816) (w 0x260c566895b15b2 0x2b664a28a6f13fa 0x18456c865513fd 0x5dc111821a8cab)) (q (w 0x289c2c28a9514fa 0x281448188d1142e 0x29fc546877d0f0a 0xb43fe8303170e) (w 0x27fc1a183e901f2 0x37c566847d0fb2 0x13bc27884530e02 0xd0421a83f709ca)))) (q (q (q (w 0x28244fe8a6f128a 0x10544a28a6f074e 0x29321f4ca6f0822 0x298c5464a4d8606) (w 0x29ba531c303144e 0x25121f4c3e9182a 0xe9c1f44ad989de 0x8421f4ca6f128a)) (q (w 0x1cec2c04b4582ee 0x1d7401384e6970f 0x30f61d383ed07ea 0x11f44a28a6f1412) (w 0xf142104c3f93fa 0xd5c1f48ad9153a 0x27a44fe8a6f187e 0x25141d3894514de))) (q (q (w 0x93c2fd4ad994de 0x290652085ea9883 0x204452985990bf2 0x182c3048a829887) (w 0x28c42dd85f9038e 0x11a42fc4c458e92 0x311e1d383ec88d3 0x17e2624c6010c59)) (q (w 0x1b3c51888e917f2 0x8dc54a875f0ea6 0xd045a7837f029e 0x24fc5374c4b8816) (w 0x282462583c5128a 0x108c1f4879b100e 0x311c4fe8945086a 0x1e6c2058c4314de))))))) (q (q (q (q (q (q (w 0x29fc2e8880707d2 0x2b642118945140a 0x16140bb89ba9887 0x29f43a988d1188a) (w 0xeb411b8655152a 0xd042ce859b073a 0xd0c1ab847b11f2 0x281420585d11886)) (q (w 0x29fc56c8423086a 0x251453789fd1412 0x201c40487ff0fee 0x2ffa32ac3e90f36) (w 0x28241ab8341078e 0x29c453785c313fa 0x26ec5108aae9377 0x157c2e185cd03ee))) (q (q (w 0x251453789fd086a 0x1d7423e4ad994e2 0x3042621c90f155e 0x251453884ef005a) (w 0x19562ba865515b2 0x17ba608c245138d 0x17243a98c478b9e 0x8442b08c4b8d3a)) (q (w 0x2512626cc010462 0x1482627ca6f074e 0x13ac21a83cb0e02 0x16542b08c430b92) (w 0x2b344c18a09158a 0x313c1fa8029128a 0x195440689fd06ba 0x312c108452194de)))) (q (q (q (w 0xd041bf8c4c9887 0x260c1fb84eb078a 0x28241ae83f5007e 0x251456683e90f36) (w 0xfd402e8a7d0052 0x20344fe835d189e 0x14840bb8a6f0caa 0x148661e8b3c87d3)) (q (w 0x20341ae83e9086a 0x29bc4fe8a090caa 0xd7429043e9928a 0x251453789fd1412) (w 0x18b422a89e88a43 0x18ec18187ea8cab 0x2dfa566c4f10a2a 0x1d4c41a83f107ee))) (q (q (w 0x19542cb857f11a2 0x27fc5028a7f0686 0x29bc61f83a70a42 0x27f4255847f128a) (w 0x139c28a87ea8cab 0x2e1241ac0df01c2 0xbec3f58a8d0262 0x29bc4f484f10a2a)) (q (w 0xa8c1f48529128a 0x29e232aca7f0caa 0x2f2c0e3824b0b42 0x28c416e82db0afe) (w 0x1df4181865d11a2 0x145456687eb0f0e 0x22944a284c71386 0x10f41f48529103e))))) (q (q (q (q (w 0x195445689e90c06 0xe9c595885f106a 0x27fc4a28a7f140a 0x29bc61f83430a42) (w 0x13ba2d0c3e90a52 0x168453885cd005a 0x1486290855f128a 0x13bc27283c51539)) (q (w 0xd5c29083410732 0x251450489fd187e 0x8142dd452194de 0x1cf454085ed0b02) (w 0x1a9c10845a1942e 0x2a540e489268cab 0x29bc49e89448d4f 0x2b6c3628b60906b))) (q (q (w 0x16742cd8a7d188a 0x174418188f9149a 0x207c452887114de 0x14a44a285210846) (w 0x4bc4ff83ad07d2 0x3e407a885f0fd6 0x29fc50284eb01be 0xd744ff855f1376)) (q (w 0x10443d688350686 0x10d41a08a6f07ee 0x28244a289fd0a42 0x29bc60483e90a52) (w 0xd5c49e412f928a 0x25144fe8a6f025e 0x4be4a28a6f074e 0x84241ac05914dd)))) (q (q (q (w 0x29f439f89a31182 0x20d41f5805d0b0a 0xfb41f88343007e 0x260c4ff8ad9140a) (w 0x27f41f4852914de 0x2514290812f09be 0x1d7c09089a487d7 0xd5c1fb8a950276)) (q (w 0x1eb453e80451182 0x29bc26f88cb082a 0x10d409783c50682 0x27f44a283eb1412) (w 0x148456c8a7f13fe 0x310a090c3e90a52 0x1634562856102ee 0xa4090837f07ee))) (q (q (w 0x23041ab84df1196 0x10543d68a7d008a 0x10d409783c50682 0x28244a289fd0a42) (w 0xfa42948a6f07d6 0xf141a083571872 0x10d409784df07d6 0x27f453789450a42)) (q (w 0x9bc18b41219412 0xc4275412f83f2 0xfae0ed82ec87d3 0x2fc2290c7270905) (w 0x1cfe27784eb089a 0xb461d483586ea 0x23e6162829a9183 0x18e2489c91307e5)))))) (q (q (q (q (q (w 0x7a452749278bb2 0x25160ed8bd6927b 0x13ba4d2c191053d 0xc461d49bb88f6) (w 0x270e1f983f106ba 0x16342ca81b10325 0x27fe127828893fb 0x212a502c1c90419)) (q (w 0x273c16d4a0994ea 0x29361e585e0939f 0xfc2537c35d0b29 0xd0241ac3f5106a) (w 0x5dc5624a7186b6 0x29e61ae89fc94eb 0xa6a53ec4230bfd 0x6540b581ad04b6))) (q (q (w 0x14842424a7f968e 0x2b362ad85f88a43 0x172256cc24f0bf9 0x157c2e34adb8b9e) (w 0x2e1634a864c96c3 0x2fc61948c1d06a1 0x22c260ec9a30419 0x30fe2b6856f1802)) (q (w 0x15823adc22f0eb5 0x244c56f4c438752 0x293a489c35d1532 0x18b2622c32f0aca) (w 0x80401945af8b5e 0x23342754c4b83ee 0x313e0ff85e0989b 0x238c628c6030c41)))) (q (q (q (w 0x13ac226843698a7 0x2b6a62bcb2b18ab 0x285c10785ef0382 0x2b6e3b487671346) (w 0x2a5262cc3f70bdd 0x31542774c5b8816 0x309e1fb8c2698ab 0x83416c8177034d)) (q (w 0x18e262ec9a30cba 0x6044544a499492 0x3186185899298bf 0xbfe12382ff05b1) (w 0x96a631c37906c5 0xddc1b14c6584de 0x31a62ad85fa98cf 0x31ae2e283c10b99))) (q (q (w 0x31b602480510f35 0x31b440080450f4d 0x31be4f3804298db 0x17c2638c34b07c5) (w 0x14450a4c73880a 0x317e62f884a98eb 0x1faa63bc0a908dd 0xe7c54d4c798616)) (q (w 0x200407087e49537 0x10041f04c7b90b2 0x171462782ec98fb 0x2a1c3464c4f98d6) (w 0x2c944624a8785f6 0x17342e283890b9e 0x193c34c4b258802 0x9c10e4c7f8396))))) (q (q (q (q (w 0x320e12c82e69903 0x5d2642cc8105d9 0x29243104c879016 0x32265ea835e9493) (w 0x862645c27505d1 0x16520d6c1b3035a 0x7d41764c8d8686 0x9b464541f583a2)) (q (w 0xd8419b84389917 0x1f2a647c7270906 0x1f82648c8a30942 0xf7a649c85f09f2) (w 0x28c42fe4c958722 0x326621c847e992f 0x326e27b85090fd1 0x173264ec55b10a1))) (q (q (w 0x15bc58c4c9f83ba 0x147a19cc56d0672 0x287228fc335066e 0x17444074a1d9936) (w 0x328e058847e9943 0x76c652c0570439 0xd02654c23b194f 0x1e42655c4190836)) (q (w 0x7b40d18265076a 0x17b431c86370bd6 0x32b620085468f23 0x8bc657c5990bd9) (w 0x97c03f8bc09963 0x32ce36c864c9783 0xe4449586f307c1 0xe4426d4cb58a5a)))) (q (q (q (w 0x32e607b84e8996f 0x2df2234c4690afd 0xe0c2d84b7d8ba2 0x16ea1c1c62b0376) (w 0x13dc402462b8392 0x32f61d283f09977 0x32fe20b805b07e1 0xc4e189816f0629)) (q (w 0xc562ad89090c7d 0x125642a84950f81 0x107a484c37f0b61 0x18e2660c3370676) (w 0x330e2fc896d92da 0x10e2662c0290431 0x1744e14cc7889e 0x25760ef895c9387))) (q (q (w 0x27ba662ccc5043d 0x332623784710696 0x159c19483451615 0x1a2c00081889617) (w 0x169c3a087430d22 0x201a000c5670342 0x6864a4879b029e 0x3723a0c4011089)) (q (w 0x14442249498112 0x2a7e2578a9e9997 0x2c7a13dc45504f5 0x14bc5914b1f8ade) (w 0x31de2998c769647 0x1be2594c52b1651 0x14b456a46f98ada 0x1dae296876a95ab)))))))) (q (q (q (q (q (q (q (w 0x2cfa5d2c52f1749 0x14943784b3f8a6a 0x1bc6297893a8a4b 0x308a49dc5331691) (w 0x14a44954b498a66 0x31160b18c449847 0x2f9a609c32b1825 0x57c63f4be78a5a)) (q (w 0x2c2e1a58b0a98ff 0x25f25a1c3351685 0x14ac381497d8ad2 0x20de2b388368e07) (w 0x28623bdc5690ef5 0x14d43a84a198ace 0x2e7e29a8b9e8ea3 0x2fea5c8c52b1721))) (q (q (w 0x149c63e4ccd896a 0x32b62938cac98fb 0x2afa3c4c5270f11 0x14ac2124abf8a5a) (w 0x192c3328054884b 0x333e1d28cbe8ccb 0x1602668c4f109d1 0xe9441a4cd38ab6)) (q (w 0x335e2e98a8299ab 0x158213ec31304f9 0x9bc14d431383aa 0x1c8c4d78a8c99b3) (w 0x336e63282988e47 0xfc41a183890e05 0x33760168c808e07 0x337e2c78bd50b61)))) (q (q (q (w 0x169a670c18f1729 0x31ac2f047478e8e 0x166445f4c6b8b8a 0x22e40ba4ce39176) (w 0x3226644859499cb 0x311a673c3a90c8d 0x2ca44464c47942e 0xe442df4ce99132)) (q (w 0x33b60ee8c8499d7 0x17e2677c0af0535 0x146c5544cf18856 0x33d630188b899e7) (w 0x15b40ba4cf782ea 0x33ee12b817499f3 0x2eb267ec44f0c29 0xbc1764cff83d2))) (q (q (w 0x125624a88469a03 0x32b2681c5990c41 0x25c32847238e46 0x341607b84ea812f) (w 0x33ea683c3ab1655 0x342617882ed061e 0x342e186825705cd 0x1b72686c7051529)) (q (w 0x19044034d0f983e 0x344e01382ec9a23 0x11fc24283771545 0x345607b87d89547) (w 0x185268bc02713d5 0x3cc685461584ae 0x346605787ba9a17 0x171268dca550bf5))))) (q (q (q (q (w 0x1e6a68ecc6b03fa 0x6dc66f4d1f8462 0x348e0c882989a43 0xfc2668c42319a1) (w 0x28da692c0290062 0xd2c40047818f02 0x20dc249861e9a4f 0xf642f54d2992fa)) (q (w 0x1e144688a17161e 0x180c2cc86390efa 0x25b64b685fa9a57 0x6b664581ad19f1) (w 0x25b617d824f12d9 0x322e49586f307c9 0x34b623e84df07d9 0x23d44d786c515f9))) (q (q (w 0x6044224d2f95c6 0x3843f44d31910a 0x21fc1c888989a67 0x34ce0758d329a6b) (w 0x1f2269bc1971989 0x214a69cc0a90132 0x42a69dc8410392 0x1f6269ec1110042)) (q (w 0x200269fc0e501d6 0x1f826a0c52d0a5e 0x26c4234d4381c6 0x5d26a2cd390f82) (w 0x22c40ba4d47914e 0x352e1c485bc9a93 0x22f260ecc1d0d19 0xf926a6c8550302)))) (q (q (q (w 0xa326a7c34b00a2 0x24f41064d518152 0x8bc48b8cb09aa7 0x35560e0820c922f) (w 0xa3a6abc22f0649 0x73416c424d849a 0xf361e685e09ab3 0x15ac0cf826702cd)) (q (w 0x3576028887e9ab7 0x42c083803d0a39 0x33a63838ce89abf 0x22ea56cc42b15b1) (w 0xf8c1f0834b0722 0x214c0c088ba9ac3 0x25526b1c211128e 0x17443154af595ea))) (q (q (w 0x1c40da823c9acb 0x4dc4064d6780ea 0xaac5ad4d698fa6 0x8040fe807496b7) (w 0x35b6278810c9ad7 0x173c2da85c31129 0x22522dac3890ab2 0x15640e085b70b9a)) (q (w 0x2d0c5ce4d6f8712 0x35c61fb840110f6 0x200a6b9c6b512a5 0x35de4468d75827e) (w 0x18e26bcc5010db5 0xe944454d7b8c06 0x1b3c6ba83249afb 0xc1c5a64d7f8d1a)))))) (q (q (q (q (q (w 0x155c2788d2e969b 0xc941fb836d0256 0x1a3450b86cf0be2 0x1b22697c4870c7e) (w 0x25f2629c32118a6 0x18e42f8844506da 0x1b2c4d78a170c76 0x10645a14d818d8e)) (q (w 0x263c09d8b9d0f52 0xc946c1c80312ea 0xadc30d82b31b02 0x223c4368d2f18a6) (w 0x225444b85591036 0x180c4774c538c86 0x242a697c6c911c6 0x34bc1928d830c06))) (q (q (w 0x22542ba855918a6 0x314e32188970b32 0x34be0ee8d1d1909 0x360617982fb10b6) (w 0xbcc1858bdd0fcd 0x361e17d885b1b0b 0xc8a629c89518a6 0x1db436788f51b06)) (q (w 0x180c32186210eee 0x360e44a88970ab2 0x36264ba8bb5131d 0x105c1b483df10f5) (w 0x16d42f3855712fa 0x25c42788487088a 0x18fc3c0890b0ee6 0x180c32181591b12)))) (q (q (q (w 0x1f2444a855910da 0x1ea46c182b30572 0x15d42cc8235046e 0x3604629881b112e) (w 0x8bc41888950ab2 0x7fc6424c5398a6 0x7742e28c6b1a3a 0x13c424385569b07)) (q (w 0xfc40e08d4a9b17 0xc9a6a5c05b043a 0x156c6294d8d9aea 0x363e0908ae898a7) (w 0x2dda6c8cc530c82 0x2e242f64d939aea 0x48447a87530ab2 0x35f26cacc530c82))) (q (q (w 0x2c9406f887b15c2 0x7046b785cd189e 0x22342bb8579041a 0x314c6c188310c82) (w 0x268c38a8d950ab2 0x1904090868d1256 0x36446c9885b18a6 0x22546298641111a)) (q (w 0x1df45bd89c895c3 0x92c4be4b2591ea 0x23140e08369150e 0x21b42e785b50b8a) (w 0x25c444685591036 0x314c32081210c7e 0x1e2c2bb86968b6b 0x2ed443d85b50bd6))))) (q (q (q (q (w 0x25c450b888f10da 0x222c6b881210c7e 0x314c320888d112a 0x35c447f85590aea) (w 0x13dc28285011116 0x8d40908575164a 0x22346ba8d8310b6 0x8bc4188d810c82)) (q (w 0x156444a8c5315c2 0x2ddc29f8a8c8b6b 0x2a543be86c505f6 0x140436e46978ea6) (w 0xfdc6a54ae18a0a 0x156c2da4b7b90f6 0x7940e08c6a8b6b 0x35be6ac82d918a7))) (q (q (w 0x194c0f281df18d5 0x223c4aa8be30566 0x1cd444a85591036 0x190444b85b50aba) (w 0x35f65c486389ae3 0x190444b85590c06 0x22546b886c7135e 0x1b6a6b8c85b05f6)) (q (w 0x17bc30685a3076a 0x173c31c863d0bda 0x1b2c4d78a171662 0xfc44c74d918d8e) (w 0x2cc4534868d1442 0x70c6358c5d0062 0x26a4159865303ca 0x36444aa8be30546)))) (q (q (q (w 0x216c17d8d711062 0x156440d888f10da 0x157439a8733112a 0x35c632088970b6a) (w 0x18e26c8c5591661 0x36442e78959169a 0x157439a881b111e 0x20c432088970b6a)) (q (w 0x156444a8d711b06 0x1b2c50b86c7135e 0x365630188969b23 0xeac2e64d978c82) (w 0x36466cb8d909b33 0x194c0f281e118d5 0x206c44782b70566 0x157439a88950ab2))) (q (q (w 0x366e32088970b6a 0x18826cec1cf0419 0x367435088e31b2e 0x66c2d28cdf02ee) (w 0xc8418383090ca6 0x360c4188d911b36 0x206c4478d71059e 0x1a6c44a88930ab2)) (q (w 0x225c2da855d0e6a 0x127457246a18c82 0x35c62828d7895cb 0x1a844468d8f1b25) (w 0x48447a4d7990b6 0x364e36286a11b23 0x35d46c2cd850649 0x22346bc8d931b2f))))))) (q (q (q (q (q (q (w 0x255a350c8950d42 0x307c30182b317ca 0x223c6c78641112e 0x16d42ae87351036) (w 0x238c36389af0d42 0x8bc4184d798d92 0x22543508d8f9b06 0x35e66bc885b0ab2)) (q (w 0xc8c12f8af91ab1 0x8bc1198c1f1aea 0x223c3208121111a 0x2be617d869b1036) (w 0x163c1228941108d 0x19740c68d6f05fe 0x7040ea8777136e 0x173c2f285c50c42))) (q (q (w 0x1a6c44a88930ab2 0x20c42da855d0e6a 0x91c423494184ba 0x165c32e89671ade) (w 0x25044ab8a490f0e 0x223c60f86030566 0x225444985591036 0x2be444b82fb0d36)) (q (w 0x157439a86a11af2 0x33124a0c8310b6a 0x8bc4a04d6f8322 0x363c42d49418d42) (w 0x1a8444a85591282 0x25063208d908d43 0x2f1a6bcc5d11af5 0x250444b86c7135e)))) (q (q (q (w 0x35e26c7c6a10d8a 0x250444b86c7135e 0x17f26c9c6a10d8a 0x13ec220897b13a6) (w 0x2f1430183b50dba 0x17b42d185a50ca6 0x1b722fec5d1152a 0x18841d884450b46)) (q (w 0x2f1430185bd0c46 0x307c4188c850382 0x17f41118319045e 0xc2c18487e70ba2) (w 0x216c6c982f3060e 0x285c4a088971b1e 0x1d2451889af11c6 0x1b1436386c90d96))) (q (q (w 0x1a8440d888f10da 0x250434b888c9b1f 0x2f1c44b4d938c82 0x20c25e3c6a11b26) (w 0x163c4b38177140a 0x268c50b85ed0b2e 0x26a45e387870f0a 0x224c2ac89551b26)) (q (w 0x1a842e88d8f0b6a 0x2df41b888fe940b 0x99c60f8ae10812 0x35d454686390646) (w 0x2504090888d0efa 0x206c447886d0c82 0x26a44ff4bc78ba2 0x33140bb8191108e))))) (q (q (q (q (w 0x225c6bc87870d6a 0x88c1178831178e 0x1a842da8893140a 0x281642d82fb1b1e) (w 0x22346ba8bc70649 0x4744014d9b8c82 0x5dc4188d9f8422 0x17b42cb858f12ce)) (q (w 0x1e144d188f5142e 0x180c31c87870efa 0x156419283211352 0x366c44b85b51126) (w 0x368635085d11b1e 0x5dc146811b1005 0xc8c52485970b1e 0x23d46b788471352))) (q (q (w 0x180c3c3877d0d6a 0x88c1178d791062 0x224c2ac85d11b42 0x363c6cd88970b6a) (w 0x6a43a3411b8d42 0x363454a85ed0812 0x35e62e8881b111e 0x2dee6568b7b0a8d)) (q (w 0x13c427b8d051115 0x7042de838916f6 0x8dc41887a9190a 0x2a046bc8223045e) (w 0x1d4c6ba85d10c7e 0x2504090888d0e42 0x36545bdc6170c82 0xc1c184830b0fce)))) (q (q (q (w 0x363c502811b05e6 0x128a6bcc6a10b6a 0x211c386828d0172 0x163c4b3865302ee) (w 0x11142cb85a30b4a 0x223c18d86230c42 0x16d444985591036 0x259c0c88d208173)) (q (w 0x238c05c4d219ade 0x21b42fe86370eae 0x225c167881b111e 0x35e432185390ba2) (w 0x224c69089a9064e 0xc2c3f38b7b0ab2 0x46c17983070612 0x363c2da86a1140a))) (q (q (w 0x261a05cca311322 0x146c289834106b2 0x121c2c685570a32 0x17b431183f70b2e) (w 0x1e0c50b88e3152a 0x225c47a80b90f0a 0x4ac6bc85d10c86 0x224c69089a9064e)) (q (w 0x1f9c5bd88910ab2 0xbcc18383090616 0x16d43508a050236 0xfdc6c540b99b1e) (w 0x1df454a86230c6e 0x4ac05c87530eda 0x35e469089a9064e 0x190c44b88930ab2)))))) (q (q (q (q (w 0xc2418587e716f6 0x281408d82f3060e 0x1a842e885b51b1e 0xf4408e85368173) (w 0x1b7458c821109fa 0x194c326837502ee 0x16942ab858f0b1a 0x121c22285970b46)) (q (w 0x4ac18d86230c42 0x1a7432185390ab2 0x180c31b84f111ea 0x238c2e880b91062) (w 0x225c16785fd0eae 0xc2418587e716f6 0x281408d82f3060e 0x224c3508a311b1e))) (q (q (w 0x21b4447881b0b6a 0x42c0458436823b 0x5544ba80f71972 0x47419382b90f92) (w 0x1744321863709e2 0x2dec44b860311ea 0xbcc183830b0fce 0xc242da86a11b1e)) (q (w 0x25d208eca050236 0x8340e082ed01f2 0x17b42cb858f02ee 0x23d408e8785142e) (w 0xbcc44985590d3a 0x17442da8a050236 0x47605c88310d42 0x70427d897b05d9)))) (q (q (q (w 0x5dc1da820d0dba 0x1da42c786371346 0x165c2d186030ca6 0x2a542f689590bfa) (w 0x20c408e87530efa 0x223c43685d10172 0xb3c44985591036 0xc2c3f38b7b112e)) (q (w 0x46c17983070612 0x16d43508d8f140a 0x83c00481888173 0x144c682411d841a) (w 0x23d42de89750712 0x105c1af41898e92 0x13c42c6855706ea 0x18845e284870b2e))) (q (w 0x6243b6877d0c46 0x180c64281570382 0x8bc11b88310f52 0x224c2ac86430ba2) (w 0xc2c3f38b7b112e 0x281417983070612 0x88c2da86a11b1e 0x2e608d80b90632))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,297137347494770285183347638311),(1,1805979736741134342),(33,11677712430),(75,123615100178952994213257234),(92,14362107990),(108,534854176828931903333271257224),(142,747804643539490373091471999016),(144,1835103),(151,103915862761628),(179,14905419600110310195234),(190,13208413748962376736809),(195,10847144907794660253702),(208,15033565217),(211,101167352037427),(214,8375664084311025746090),(220,534850549165912247018506551433),(229,1342104577880981547),(230,1342130966160048171),(231,1342130966965354539),(250,842269349196808334),(253,1950091627960025114),(274,14905419600110645796898),(287,11879694480),(288,7969961829225159319755),(294,11437247068317056942099),(298,11289668611578937106450),(304,118761684885527),(317,16443482301),(318,73751338014049648795418772),(331,828762946816860199),(363,916185040805901156987932467227),(367,423370803921633306),(383,1414162722278776874),(393,124806315221163),(394,481941791286280230),(409,14794739153262386675778),(412,127008962691278),(424,12027664488512367419398),(425,12027736546106405347334),(426,12027736550504451858438),(441,127243279833567804797796360),(449,15638143161),(451,7969930299079226622057),(457,1486237360290627659),(458,1486246156383649867),(459,1486246157188956235),(486,15906209933),(500,120960977297562),(501,103366643802266),(530,3394610784962370650134),(537,12470404365078758055954),(557,73752592536779443454320793),(559,36574286115857430265389106),(560,129758144053347),(562,1612380482732572742),(564,4280113056093288677446),(586,9150548930945954291766),(595,13652184952591946137682),(605,113812742299790),(609,1117015867454570648),(610,62871485144761566481203340),(615,12323339328593695793231),(625,119858445148206),(655,121510666248348),(656,119861197455510),(658,1585320400987529296),(686,194620672491619),(687,1884387),(688,1917155),(720,128452353312716612721983535),(723,13282196222757367775272),(724,1121523315976626377),(727,75264635318065311360942248),(728,136355079848104),(751,15906717868),(752,15906472108),(776,16645005524),(777,16645005492),(778,1103498469489172659),(789,13355929156955920621615),(799,3473502),(802,1751936541212688390),(803,1035945575932575886),(804,1769950939722170374),(805,1787965338231652358),(806,14315123789751604543522),(807,1823994135250616326),(808,1842008533760098310),(809,15089887040847405711394),(810,3837283081693209870350),(811,3449143),(812,1026944424931451080),(813,120960977658069),(814,3547451),(815,1693419986183716889),(818,193138595101796551330933891078),(819,3514641),(821,3514649),(824,3383583),(827,232747236229651964539936358414),(828,3514655),(829,32039412254177977467813894),(832,3318049),(833,3350817),(834,14499591230488700059682),(835,262473513392659557448776220706),(836,14794739135668052885538),(837,14499591248083033849922),(838,3539038),(839,113811198918822),(840,3186983),(842,3186987),(843,1855541876858773552),(845,3350827),(846,3383599),(849,2482270),(851,3947963552182848315406),(852,3186995),(854,2213875032013177880598),(855,1117021357562339383),(856,240188780772685932243049463830),(858,3547447),(860,14832845011),(861,129204361674894),(862,3984978658963636174908),(864,13208332681418425950255),(865,10551929453568162258970),(870,232756605736840407239085965329),(871,3547457),(872,423369154989801494),(873,247613398103517356855681761286),(874,3187043),(875,14647165200672710262850),(876,3187015),(877,14942313105852063088706),(878,15052993570294320398402),(879,3219787),(881,3318087),(883,3285347),(884,3187019),(885,3318097),(887,3023183),(888,10551947470165694996494),(889,3514703),(892,15839551643),(893,3187027),(896,1026942225773822109),(897,4219253764885110406635521900691482),(898,3023201),(899,3514711),(903,3383643),(904,986402131606118542),(906,3514715),(908,2028478672963555933725056765018140),(910,396364600662482975),(911,122408203798455938494070850),(913,3948040131520535953440),(914,299616552193190518950048956448),(915,14631510227),(916,8412701696994047139994),(917,1040451375187288265),(919,15839617254),(920,114363102478407),(923,3023207),(924,202867680837692),(925,3449191),(926,3481959),(927,8412701700842472407194),(928,927841585306673206),(931,2434149150677748454006948261855266),(932,3383659),(933,3416427),(934,1026944424327389391),(936,27506272499040244306853919),(940,3023169),(941,1441182120482701337),(942,125359158403281),(944,203417771982898),(945,1630361895893024810),(946,3449203),(949,100949254004974105169363023),(952,1585320401054597151),(953,544999333834850398),(956,1441184320109936669),(957,36574323072387726801436706),(959,262473513614047507931055063074),(960,66526762467388),(964,53332488683599),(965,1657384043413250121),(966,63778922938460),(967,1058472920455184591),(968,517290344560659511102323449399971143950370),(969,102266795696182),(970,129758144315567),(975,100062068129825),(1020,8523377666084021330070),(1033,1013428126947156118),(1045,14757656497436332810258),(1047,1116992766971658265),(1049,1058448728716075162),(1050,8412701699742960402574),(1051,36574027906474746008993826),(1052,136351656615990),(1053,114363102478511),(1054,123615100291544634567647238),(1055,175929981050912),(1120,1035927981598662798),(1121,11678122033),(1122,1504255607157899334),(1123,196819561537571),(1124,990912328907784394),(1125,113813011112078),(1126,129207784677578),(1127,11142049619144025038865),(1128,3383655),(1129,2629919),(1130,1117019166458323040),(1131,51681073430560),(1132,10551947470165694996502),(1133,1058459725644046478),(1134,1058459725644292241),(1135,194067560792096),(1136,9150625517433354133702),(1137,3449209),(1138,207261968826400),(1139,3088753),(1140,175925618802705),(1141,8264979067335235330075),(1142,1026940026482163865),(1143,1693419988130259032),(1144,8486484160886587252763),(1145,3121473),(1146,3383390),(1147,2580783),(1148,1121496924475826326),(1149,544999332895195192),(1150,436900847076180000),(1151,436900846807679008),(1152,4464634540025912688710),(1153,3383611),(1154,79171347423262),(1155,1711543786435682336),(1156,136355079921832),(1157,544999333499224152),(1158,1855549574715605048),(1159,1058466873409683663),(1160,9150625517433353994438),(1161,8523422700980246069390),(1162,8412692695292820635790),(1163,4464598511226074816544),(1164,3022942),(1165,1026937277300465809),(1166,3547423),(1167,129758144512043),(1168,1058448728514674830),(1169,11142297321521979711530),(1170,103366643630123),(1171,1711431637256339501),(1172,175925618925600),(1173,3506270),(1174,2482463),(1175,113813010628679),(1176,14315123789751940145186),(1177,96722109052197495193927712),(1178,1058439924568932382),(1179,101167352135703),(1180,108205613165563492789141574),(1181,1540278906014392339),(1182,2028404386888390116774549011972102),(1183,120960977592518),(1184,3383545),(1185,1040440377856114857),(1186,102816552444058),(1187,11142315338119512449038),(1188,65288783476248604570755208),(1189,13577348622738778431536),(1190,124523823969273488976773152),(1191,8043712770668483002454),(1192,1013423728900579470),(1193,1396182408629731366),(1194,175925820325936),(1195,1711434386102509621),(1196,1657391190573965353),(1197,118211527385238),(1198,129758144102575),(1199,10551974489564368805902),(1200,2629947),(1201,2213825487468333629454),(1202,2028478670243140771177216585777168),(1203,1044962122311065775),(1204,28411970586423007132172302),(1205,32644576221327636767703069),(1206,522476936980029495),(1207,3514721),(1208,3481935),(1209,118761685827607),(1210,14631485535),(1211,3416379),(1212,2580767),(1213,86322065391674),(1214,32946327961798488759795746),(1215,102815746965565),(1216,8412728729038447321295),(1217,1040449725382910154),(1218,3440734),(1220,3481903),(1221,1396217593001721878),(1222,1914056233065988110),(1223,14362984543),(1224,3383607),(1225,544983937450442784),(1226,2629943),(1227,3449175),(1228,2810143),(1229,208919893844060),(1230,2547999),(1231,1035928531555958934),(1232,423364756406321166),(1233,3547439),(1234,1040432681274695830),(1235,96768768712846),(1236,1117010367546572857),(1237,1040432131183337622),(1238,1396148323769171990),(1239,3416445),(1240,2213875032012842336282),(1241,1117015865104793657),(1242,2434136757675242939008448914014232),(1243,963869287847886934),(1244,14315123807345938333762),(1245,8080642289268698595479),(1246,229255959691314),(1247,96218677297307),(1248,120960977592474),(1249,968388282986971311),(1250,7933050325029493072014),(1251,12617998514),(1252,436900847076114464),(1253,1589797059895279630),(1254,1062978718233223343),(1255,18136064262251954405949466),(1256,1414163272303042586),(1257,103366643630131),(1258,123705259655192),(1259,3383631),(1260,2892111),(1261,3416411),(1262,968388282987126926),(1263,14832607381),(1264,117659421892654),(1265,13960339654),(1266,15369683039),(1267,113261375381550),(1268,120960977617103),(1269,1040432130981970062),(1270,1040443126635159694),(1271,1035947767908458579),(1272,51680267993117),(1273,122407096840658888262115334),(1274,136354072559711),(1275,1612355193964904486),(1276,136353267253343),(1277,136353804124255),(1278,1040455772025569454),(1279,1396148323836420134),(1280,128649773473822),(1281,1053965465020031072),(1283,116560246309013),(1284,8265118744350733107257),(1285,8265123215508995563547),(1286,102816149790862),(1287,113812004274351),(1288,16443195571),(1289,1035930179346415643),(1290,423355959239426062),(1291,3481969),(1292,2454431560583041301546289728946210),(1293,114363102445713),(1294,123159933321309),(1295,129206173802669),(1296,15906513068),(1297,123159598211216),(1298,544994385696849994),(1299,11585037195888474431514),(1300,1441182670238515217),(1301,120410080493651),(1302,792727553399988360),(1303,1634873192974450744),(1304,3383667),(1305,3039553),(1306,136351858475181),(1307,208915330203708),(1308,209460992081952),(1309,522468138336845856),(1310,8486484158686758821927),(1311,2028404386284037923462673126932486),(1312,203966655561808),(1313,3039543),(1314,1855549573910167608),(1315,102816753819802),(1316,4464634542775094181944),(1317,4464634542775094444088),(1318,15906611372),(1319,247607957051759260403119570950),(1320,2170465435547780508135207559380998),(1321,16643956766),(1322,3416435),(1323,3088755),(1324,4280086008654115258390),(1325,1396148323836420118),(1326,136349642858551),(1327,9150422825756194070571),(1328,9150639029881637765318),(1329,3948017595378309505050),(1330,15772434587),(1331,1058466322848465038),(1332,15772434575),(1333,4464539955635027378231),(1334,1693419987257720888),(1335,1040455773166624934),(1336,8523422700980582056135),(1337,96218408665131),(1338,127007620407335),(1339,1666385743700254775),(1340,8523413693780991590574),(1341,1657384043480358991),(1342,203423811911730),(1343,1035930181158944918),(1344,3481963),(1345,2028448957264014187371642338213922),(1346,96218677321870),(1347,51681006338090),(1348,247615211787421711076870914114),(1349,1058466323049865370),(1350,208914390679612),(1351,68917073721256414755258518),(1352,1035946125889749142),(1353,1013428127551529110),(1354,202317320814640),(1355,14564376787),(1356,1040449725315760270),(1357,1058469622188712090),(1358,13960339611),(1359,8412728729038447386839),(1360,1058469622188753101),(1361,8412710711340798935190),(1362,968388282987135177),(1363,99517681959056),(1364,1026944424662982860),(1365,119311374598343),(1366,12986944728738331623441),(1367,1058466322915647686),(1368,6715398548333900587023),(1369,93468153200689),(1370,7453250304037310570638),(1371,15235342503),(1372,2842911),(1373,66526762434616),(1374,423388948615282714),(1375,481935743771099215),(1376,53332421525578),(1377,2028466290842674116885172300431366),(1378,127007620407462),(1379,14765744338),(1380,203421664575586),(1381,199018786078794),(1382,1666395640982986834),(1383,1026944424931295389),(1384,247615514129579597174357114886),(1385,1026944424662892697),(1386,104576031414278396255133725),(1387,86441664356061815668711446),(1388,13651113082135461191735),(1389,112136540648742607858819086),(1390,5756068777307792465944),(1391,1040449725517127830),(1392,15052993577442286829634),(1393,3407966),(1394,106389936675054051289276448),(1395,126455716888743),(1396,2629726),(1397,436900846807285789),(1398,53332421574688),(1399,1441184319908610073),(1400,226507180834876),(1401,1666395639304904723),(1402,3984911084076289949744),(1403,6937391252185562137352696987500616),(1404,1012731675388452612508962218033),(1405,36574286174413574424428624),(1406,7708107967586473211003917939736610),(1407,1950088878576943126),(1408,8486475169637500305608),(1409,118211594469465),(1410,8486466158589753508040),(1411,1657384043010449456),(1412,58830180974640),(1413,297137346941367964621597106216),(1414,4464634531776957775897),(1415,1612355193965133894),(1416,202317119479885),(1417,824256049930616982),(1418,981903480452710598),(1419,1044962122311065769),(1420,8560329705974331457736),(1421,208914994790459),(1422,1121530463204868153),(1423,128108541313191),(1424,1612413468148555846),(1425,12765561280205473407007),(1426,3579091739246187651104),(1427,8560329705972183711912),(1428,1540281106246066198),(1429,120410617757883),(1430,11437373169657520209951),(1431,102816485294234),(1432,15839617250),(1433,101167351095319),(1434,423371354281492506),(1435,8670983144970466771151),(1436,486432744248049696),(1437,819754099772031030),(1438,1040450275608510671),(1439,10551893412126692425745),(1440,109962371203209),(1441,8486488679886492393677),(1442,1360178899908419598),(1443,102266863665302),(1444,10551929453568162258958),(1445,1121523315976560841),(1446,1842027227269890082),(1447,1121521666105204940),(1448,16617195862012337906097615151594356742),(1449,2028456387322359838346025126608914),(1450,468418345671458848),(1451,2454431559676346936835317847916578),(1452,2028466291749552967052931537059858),(1453,544987235649716256),(1454,1067478470241165512),(1455,544757696257672149703024877708),(1456,1062978720112394410),(1457,1121521666105114777),(1458,127558852591655),(1459,127006881423399),(1460,127000640020519),(1461,145657470096019569166547312004427082432546),(1462,175925820325920),(1463,123616354679158742481960994),(1464,423355959239458838),(1465,247615513981987629636415406086),(1466,846779546498138282),(1467,175925820260384),(1468,63777983397948),(1470,58830852178000),(1471,202317321011280),(1472,238048294404128),(1473,129207784538314),(1474,11031603344631304355874),(1475,1896072624640639014),(1476,15772434541),(1477,51681073496096),(1478,129207783759947),(1479,1058466873409659034),(1480,1540281106246066246),(1481,252563344724350999822212415494),(1482,837770698043064486),(1483,120960977551387),(1484,120960976511003),(1485,120960976576587),(1486,1058470171944542412),(1487,3813882063805303186184610490907454391804248095),(1488,51681006321696),(1489,127006881423459),(1490,1558295504352436253),(1491,103366642786331),(1492,6775131975356348764950071230414920),(1493,127558852821031),(1494,247605539200129040543652315170),(1495,229255959904348),(1496,13873608934620693921833),(1497,208914994782300),(1498,1058470171944599759),(1499,203424886317172),(1500,63778251849810),(1501,972895730301067417),(1502,12322848430735546228806),(1503,67963555842068352477073370509482319890),(1504,1378133375638200343),(1505,1058449279075868826),(1506,208915330326620),(1507,96723253011548191234424881),(1508,129207382007995),(1509,111838108835818465202454612),(1510,120960977551517),(1511,6775141880085588885621298107613254),(1512,129207382007965),(1513,1630361895557636173),(1514,127008761258150),(1515,102816552403098),(1516,226503153811488),(1517,103366643761309),(1518,129205234262173),(1519,1058469622188785869),(1520,127558852821063),(1521,175929981100073),(1522,13872496542763484381233),(1523,463920795304517711),(1524,65288783422205408773849233),(1525,123709353738286),(1526,1062978719843696715),(1527,130306826453197),(1528,247614002861602096447494873094),(1529,1657383493724545103),(1530,71636529436903901433528456),(1531,114363101438023),(1532,1121523865060548665),(1533,981903480452669641),(1534,8117553800061971488970),(1535,129207784571087),(1536,1044962122311327951),(1537,8486479672687237652682),(1538,1058466323519676623),(1539,8117553798412569796813),(1540,990912328505090250),(1541,1612347497450889286),(1542,113813011087505),(1543,129206509420689),(1544,12617998387),(1545,32040223946947669793529928),(1546,114363102478481),(1547,1040449725382910150),(1548,127008023118031),(1549,1040451924875935951),(1550,423364756406353958),(1551,1842027226665984034),(1552,113643491678315715204898855),(1553,28723388447),(1554,75264635327071961598066839),(1555,113808983597131),(1556,4464548966684518973472),(1557,1026942225639629000),(1558,129206576603278),(1559,129206576603281),(1560,1058460275534569670),(1561,86441553801713007995387935),(1562,194070782279728),(1563,206716307046488),(1564,113813011087535),(1565,1035927981598785678),(1566,8412701705241055846598),(1567,125908511481958),(1568,1666395640378646583),(1569,15235408075),(1570,3652689537967054798854),(1571,233662126358576),(1572,1121523865061097589),(1573,1067464173972308110),(1574,1058470171944501402),(1575,1058470169796755610),(1576,206716307046456),(1577,129207783235627),(1578,120410886193306),(1579,986405979695833242),(1580,202324166148144),(1581,1657383493254381585),(1582,1072111691360620170398830813226),(1583,8486511180284925698087),(1584,544983937181810717),(1585,128108541427911),(1586,12685099187),(1587,126458401571015),(1588,1666395640982986802),(1589,129207784276138),(1590,113259361722383),(1591,13825851438),(1592,100949106390486919353589774),(1593,1657381842778980369),(1594,3468343696068628963350),(1595,12617969311018801094687),(1596,123155772080189),(1597,927843788289327131),(1598,1504255607157899278),(1599,19949416053143706691321862),(1600,96768768688283),(1601,6936818044912748806298),(1602,846779546095444138),(1603,98967590600734),(1604,1040455773099507878),(1605,423381800648753166),(1606,127008760971335),(1607,8486484176836822155414),(1608,9150566928848098377817),(1609,8264979100320718872634),(1610,100949253964441708053258310),(1611,227056936435762),(1612,981903480452710550),(1613,119857237205085),(1614,1035927977034801206),(1615,1058470170803527855),(1616,15704367134),(1617,972895731106365592),(1618,96768768688273),(1619,102816149790865),(1620,102816082632849),(1621,1026944424327389329),(1622,1585320401323024416),(1623,1657391190574424112),(1624,1657391190574424111),(1625,12064621012759039246370),(1626,481935193277063182),(1627,104576031423286146071388186),(1628,990912328639144093),(1629,119853277749278),(1630,1058466322915647630),(1631,1013423729169260689),(1632,117112015798416),(1633,522476936980217916),(1634,11812593830),(1635,16443457747),(1636,846820508149031752095234646038),(1637,7600878243190485016591),(1638,1121516168412782793),(1639,8670983144970063831185),(1640,120406858768467),(1641,1612347497450889254),(1642,8670996655768945770638),(1643,18112901908010467452966108524538298402),(1644,851281496925184150),(1645,851282596503937190),(1646,11812593819),(1647,1117019716348870822),(1648,8523233532751855911081),(1649,1117021365884239977),(1650,1116991675178483832),(1651,1058472370632253582),(1652,129665559276916373820473366),(1653,13355924648408021327914),(1654,1058449279075877039),(1655,968375087236792473),(1656,1666395640378908759),(1657,8412728729038313152669),(1658,16644874357),(1659,1116991675178483829),(1660,124806650757288),(1661,8412557571359201657000),(1662,16443400372),(1663,247606446115881703097323814946),(1664,111613048217770),(1665,1693419988130259000),(1666,990912328102273181),(1667,129207314825403),(1668,68915671624569631903293594),(1669,842273747780321437),(1670,194070983606320),(1671,247613398103517356856889974818),(1672,16710893598),(1673,103366643761295),(1674,986391133133455388),(1675,1040432130981970075),(1676,968374535332282392),(1677,229255959822386),(1678,129207784317098),(1679,79168125919262),(1680,1117019716348993711),(1681,1040432681274720431),(1682,13960339627),(1683,927798153926205470),(1684,62476170260688123431504759353724174370),(1685,36573991003987097862922300),(1686,66801232180508277658476742),(1687,1058470169864003759),(1688,8486430115490425069607),(1689,981870484633411611),(1690,8265123242997524987979),(1691,1035927981665935528),(1692,963853886832238615),(1693,8633913996085943459883),(1694,990895282853224596),(1695,85768014356507),(1696,13825204315),(1697,6862891406993494630427),(1698,963870386016215063),(1699,1008905284121591904),(1700,1035926881885814886),(1701,896331460222980056011221336171),(1702,9150620988537844391975),(1703,826975079550868842794516340767),(1704,11437373169657520111647),(1705,3367548648892260790728930442054176270729756678),(1706,1360181098931675174),(1707,175925887361056),(1708,777516413555760094553181634604),(1709,14905496164052754554914),(1710,8265069139324829949967),(1711,4543799557155107736773363735101585),(1712,6774904233074746505169469876854798),(1713,747786514375139103323181146126),(1714,1630361895557357615),(1715,62870562861605474578579596),(1716,126454038577185),(1717,8744693534779314937998),(1718,6936696433977169379421),(1719,127005875372207),(1720,14942313113000029519938),(1721,1950125162796302374),(1722,117654254436385),(1723,123159664312353),(1725,208915330334780),(1726,1711497066184605756),(1727,7895643364394361389104),(1728,8670987645818763919421),(1729,129207784399023),(1730,96722736502758107831992352),(1731,129206978265149),(1732,129207784620127),(1734,11806880030826456088624),(1736,3383520),(1737,9187442377857257922608),(1739,96722736502758108570501168),(1740,129207784661162),(1741,11807037721136253812796),(1742,747805852612901954708832616486),(1743,747780464764987778664119975969)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2501412,get4 s2501412 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2501412 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x367208dc00d030d 0x235a0c4c20d18a6 0x22346ba81211b02 0x29cc2dd45378c82) (w 0x1d4c644874900ba 0x259c0c885970bda 0x14042008a888b6b 0x2a543c584f70a0a)) (q (w 0x26bc50b8acb151a 0x1a5c36386cb0e92 0x17f62e882fb16ee 0xc1c184859d1759) (w 0x2a0419285ed0b76 0x23d431f86c50ea6 0x16d444985fd0ba2 0x35d429b88950ba2))) (q (q (w 0x21b43208121111a 0x80c05c881b111e 0x17b430187388b6b 0x16646c08b310b9e) (w 0x16d444b8d211126 0x13c4272888a8bfb 0x2f1421184d30712 0x28c44d78acd1596)) (q (w 0x1d4c3aa87730e92 0x22542e885ed0c06 0x224c2cc80b90bfa 0x134e2da88971a42) (w 0x16ec15382a519fd 0x1b145408d8d064a 0x206c44788f50c7e 0x22546c985d10172)))) (q (q (q (w 0x4844468d750a6e 0x14de42382030c82 0x25f42e281c105fd 0x168c2d285cf088a) (w 0x188431c863b0c46 0x240c4d788e30c06 0xc8436286c70d92 0x21b46c18d8110b6)) (q (w 0x14dc44b88471036 0x71c3068b5685ff 0x2f4c31c89570bda 0x1d244d78a170b76) (w 0x2bd436286c70d96 0x16d62e882fb12aa 0x18341ea85a31511 0x2a542f684cb0762))) (q (q (w 0x285c5658a8d0c72 0x1b2c3a488f5135e 0x174419086c50d8e 0xbb407b89748bfb) (w 0x1d2447a85bb0382 0x17445d685ba8d2f 0x1ad460882888d43 0x163c0bb86a10e9e)) (q (w 0x165c2cc85a51126 0x1f9c34b87530bda 0xbcc183830b0612 0x17442da885b0bfa) (w 0x223c43682ff112a 0x211c10180b91036 0x14dc4d48537112e 0x2b2414c42ff89a6))))) (q (q (q (q (w 0xc940bb82a30c62 0x2954362820d1b1a 0x18fc57188f51312 0x22346ba81210172) (w 0x20c42e785c50382 0x126447e44d38c82 0x1adc6b886db0576 0xc1c184868502ce)) (q (w 0xc941b784070352 0x1b142f685ef1b1a 0x21b431f88f5142e 0x48430b881b111e) (w 0xaee320888d1aea 0x23d2269c27f09a6 0x186431c45379b12 0x173c35bc5ed0d0b))) (q (q (w 0x1d4c3be83211662 0x134c44b85370d8a 0x35fa269c2ff1b0e 0x31aa29bc88d0242) (w 0x163c0b481771aaa 0x190429b4739964e 0x17b431885fa8a6f 0xa0444987390b2e)) (q (w 0x268c52a81890302 0x211c05c868d15c6 0x25043a986410242 0x193434a8831112a) (w 0x25043628d8d054e 0x2234423881b111e 0xbec18483070c82 0xdb43bd41898a6e)))) (q (q (q (w 0x165c31086250be2 0x6040bc88930e72 0x173c2e281c1041a 0x211c418881b10da) (w 0x1b2c50b86c911c6 0x224c2cb87388a6f 0x285c29b8cb10bda 0x2e3a29bc8310d96)) (q (w 0x263c289874f81ee 0x1f9c47a895792ea 0xc844aa830b10b6 0x17b229bc69d0a6e) (w 0x1ce24c3c6210c62 0x165c2cc88930d46 0x216c3f38957130e 0x1db419089550616))) (q (q (w 0x190c29b86c50ea6 0x134c0c488971352 0x62617f8831112a 0x10342c780631689) (w 0xf542cb85a31126 0x2a542f68cb1075e 0x1b3c50b86eb064a 0xadc3c3878502ce)) (q (w 0x21b42fe86390566 0x174405c881b111e 0x1a5c3f340638a72 0x180c03182f30616) (w 0x35942dd885b038a 0x1a743a488f51596 0x174415d88970172 0x1a142fe406384fe)))))) (q (q (q (q (q (w 0x10dc65c43d58ba2 0x10f427d888b09a7 0x18dc27883b50db6 0x59c42d87e70c06) (w 0xc1c17d830b0612 0x17b44ac85a307aa 0x18c3a9877d152a 0x21b415d88970c86)) (q (w 0x20c405c881b111e 0x9fc0c485d105fe 0x1e3422388fc80c7 0x10240b38d710db6) (w 0xa9c1528309080e 0x35d46c68d9b152a 0x48444686c50ea6 0x223c43686411282))) (q (q (w 0x1da15dc5d11036 0x540d58079003e 0x1ea43e48b270b1e 0x4ac1fb85971126) (w 0x17b4658813b026e 0x1d4c4018929152a 0xc2c3f386970d8a 0x16d42fe885b05e6)) (q (w 0x21b415d88971352 0x20c405c881b111e 0x211c0c485d105fe 0x1a4408e406380c6) (w 0x174490411d8c9a 0xaee0ef868e8313 0x18e43108441106d 0x1b244d788e3146e)))) (q (q (q (w 0xa8c17fc3210d8e 0x17ec122824b0532 0x21b40c886030bf2 0xf5617d80b91036) (w 0xf6443d8aaf12e9 0x200a1ecc34307ee 0xa6412282db022e 0x1d7c36783210546)) (q (w 0x5dc1ec8b550be2 0x224c2cc8b0f0b02 0x2e417d88f507aa 0x225c51888d11206) (w 0x6244c741179282 0x216c47a855f0322 0x45e4188895022e 0x225c0c4c6031881))) (q (q (w 0x2e447a81210c82 0x32f21eac8471462 0x102c43d87a900b6 0xbfa1ecc3f70802) (w 0x91412482e905e6 0x21b430185f90bf6 0x1f9a17fc0b91036 0xbfa29bc30b12ae)) (q (w 0x190444b81dd1462 0x364432089a91b22 0x45c42383d510b6 0x45e44a80631062) (w 0x17c443d83ff0665 0x10cc41b890f0dfa 0x13c426484411116 0x285c31c863b0bb6))))) (q (q (q (q (w 0x21b436386cb135e 0xbfe211881b111e 0xa8c14c81771b3d 0x92c17f8b770642) (w 0x17e42fd8087048a 0x28c434e80b90c06 0x23d40908641112e 0x341c4ba43d585f6)) (q (w 0x14de29b81208993 0x180c2fc84230991 0x48432088970172 0x28c447a83d510b6) (w 0x14dc17f832087ab 0x17ec42d80870492 0x2e430181890bf2 0x26a40908641112e))) (q (q (w 0x28c447a81210c82 0x225408b83d5108e 0x45e2d98560810f 0x263a043c063010e) (w 0x222c5dc88c9074a 0x2e421e84fb0882 0xdb430f42ff89e2 0xbfc41b86dd0be2)) (q (w 0x18e41dc85dd0ca6 0x223c4368603146e 0x2f8c15982ff9036 0x1db43a98641112e) (w 0x1b144aa82fb0efa 0x1b145bb8d77010e 0x10fc5dc43d5810e 0x22546cb888c8993)))) (q (q (q (w 0x14dc26488368b6b 0x21b41908623060e 0x28da264c0b91036 0xbb444582f309f6) (w 0x10dc0f086f91a0e 0x13241598837087a 0x21b42f785f10b9e 0x1db43a986c51036)) (q (w 0xf5442d80870efa 0x132603188970c06 0x121c2ab84f10f19 0x188c29b812b0bc6) (w 0x225c19083270c42 0xbfa29bc3f70c82 0x361415b82b30636 0x225c30184c90a6e))) (q (q (w 0x1d4c36285b50c82 0x216c043877d0eda 0x18c08b889507aa 0x17ac3178bca80c7) (w 0x1bfc1ec88ff06e2 0x140457c888b0dba 0x1b3c52a84f70a0a 0x1a345718b25142e)) (q (w 0x223c43682fb0c7e 0x22346ba81210172 0x18c11788310c82 0x7746524087912a) (w 0x20c4111808710b6 0x18c11b87a9045e 0x17944864087912a 0x26a40c4896d1462))))))) (q (q (q (q (q (q (w 0x225c30180b9108e 0x225c5c48a48822f 0x128c1b48b0e8313 0x2ee4485873d0882) (w 0x1c346c4863f0f02 0x62415c82b3183e 0x45c69088930b32 0x2e440d888f0c06)) (q (w 0x225c031822f1062 0x225417d86430a72 0x157a0c4c85b010e 0x8bc41882231ade) (w 0x216c08b818900c6 0x18e20c4c08700c6 0x26144d788e317ca 0x6444d4860315c6))) (q (q (w 0x157c44b822f1062 0x874179805b131e 0x360c0ee8c850432 0x8bc41882230312) (w 0x225403182370f52 0x77c10e4087810e 0xc1c17d8cfe8313 0x1b145408bc70b76)) (q (w 0x4842e889410c7e 0x2e440d888f0c82 0x21c0318235045e 0x1d2420b8d4a85ff) (w 0x18e4695877d10f6 0xbec32186030ee6 0x20c411180b90ba2 0x18c11b87a9045e)))) (q (q (q (w 0x21c17f88970b32 0x8bc4188d211126 0x1a821eac2ff00c6 0x29243be82b30e92) (w 0x1a821ecc5d10c72 0xf641838319145e 0x2e440d888f0c06 0xf5411a822f0466)) (q (w 0x20c469088930b32 0x225c0438063045e 0x16c4c743d585fe 0xf5408b806287b3) (w 0x183c31c411785fe 0x2a044d786a1060e 0xf562e8863f15c6 0x223c1ea83d91419))) (q (q (w 0x8d411980b91036 0x216c17f8897010e 0x88c11b87a9022e 0x1584031822f1062) (w 0x269a031c0870b66 0x2a042dd408780ae 0x45e27b85468173 0xd5217fc05d0439)) (q (w 0x25f21aac6510dca 0x69a1eac497093a 0xbc20d3c1910546 0x2e431f43d983b6) (w 0x7ec34644c98ba2 0x14a409f8b8a83f7 0x263c1d289748a6f 0x178e11b8c728b6b))))) (q (q (q (q (w 0x17f619d8511180d 0x191208bc40b022d 0x70410d4685814a 0x3ac27b86b08437) (w 0x101c68746978a52 0x1a46348864c8d43 0x2cd2351c7350ab9 0x8bc5d046cb849e)) (q (w 0xab40bc82888dd7 0x1bf60738644855b 0x27c34247398c9a 0x1f2636283208d0b) (w 0x59c2ae86070bf5 0x12c327481b8e66 0x24360e1820c9063 0x17bc2f6836f0b4d))) (q (q (w 0x200a4a0c1ed03e2 0x1a1432649579a8a 0x24b6496820e92db 0x1734534802d1069) (w 0x1a2c38584a4934f 0x7cc0fe85c89353 0xd1c1fe83de940b 0xd1e37686dd072e)) (q (w 0x307c1cbc24b1ab1 0x156c2ff4a0d8d36 0x29260dd8b16945f 0xfba539c1770539) (w 0x62c5ca4a898712 0x9bc13a82989593 0x5dc049829e95eb 0x251c47b82dc95f3)))) (q (q (q (w 0xaac3ef48f78392 0x2c9627b88a2962f 0x2d5e186830f1675 0x2f6a5bdc9f302cd) (w 0x3cc6844b8983b6 0x2e3e1a185929717 0x3c25e3cc610fb1 0xbaa078c64b0cda)) (q (w 0xcb4239499b9336 0x87c0214bdb8652 0x88c01f81770412 0x301e1a183ee97cb) (w 0x18ea608c05d1509 0x1144b44c4189ee 0x318618587e498a7 0x3c2642c2a50c99))) (q (q (w 0x10ac5d24ca5809a 0x314e1168c52997b 0x1852683c5ab0b25 0x13dc5bc4d0f88aa) (w 0x34ae11c821c96f3 0x332c3fd41d183a2 0x297441787c09997 0x2e3e0bb8b8e905f)) (q (w 0x11746a2809d0f75 0x352e576887c813b 0x87a6aac051024d 0x235a6acc23b0316) (w 0x118c26c4d65845e 0x24642f84d718e2a 0x35d61d8867a9233 0x2e424d0c1811341)))))) (q (q (q (q (q (w 0x35c45b84d778686 0xc526b8c8fd1256 0x1e826bcc1810696 0x2c1a6bfc7b70556) (w 0xeac2e44b07845e 0x2c1c3828cac9b03 0x32b43828a7a9b0b 0x100461a8cac8e0b)) (q (w 0x141c28186dc986b 0x141e0758d708a07 0x1bc26b8c0eb16e1 0x2e840fd8679040e) (w 0x361e07582fb1256 0xc9c0bb82a3053d 0xe443da4d898422 0x222c05488489b17))) (q (q (w 0x363e07486d29b1b 0x136a6c8c36906a5 0x2b8c4e489db075e 0x2d3457043af89ea) (w 0x365607588409b27 0x4226cbc03d0211 0x145628a8d9b8116 0xa7a6cfc08901a5)) (q (w 0x297c45f4da1835e 0x2fa61608be894bf 0x35a056c6690159 0x8bc5ad46698112) (w 0x369601a80709b47 0x3b2646c5591919 0x1362076c64b0cda 0x1612325c4db16e6)))) (q (q (q (w 0xc34643466d8696 0x17444434b73861e 0x2c5e58b87f49b4f 0x36a642282ab1111) (w 0x36ae59d82ab19c9 0x3726d6c6cf0641 0x10ac2ff4daf8116 0x36ce2ac8db1849e)) (q (w 0x226c40e886f1505 0x36d60d781949507 0x273a6dbc4f71141 0x368406d49cf849e) (w 0xfba6dcc2c11b43 0x13c42764dbb807e 0x1b4a6dec38909db 0x13e456a4dbf884e))) (q (q (w 0x2b560f9817489f3 0x22fa6e0c18119a5 0x21a26e1c8bb1a06 0x289a6e2c8651a06) (w 0x21a43fa881101c2 0x2bc06c8cee944f 0x32606481be81b3 0x371e42c80510ff9)) (q (w 0x1e9a6e4c6a70ff9 0x15c45984dcb8462 0x4fc0a687ba9b9b 0x1f1c25088889b9f) (w 0x374e20088fe9ba3 0x375645180eb10d1 0x21a26ebc89d02e9 0x1ec40ba44a18942))))) (q (q (q (q (w 0x128625087c29bb3 0x15142a384011ba1 0x1f1c0a287e49ba3 0x369c31e41458f12) (w 0x43422b808e9bb7 0x20dc2f74ddd820e 0x29a46734ddf8be2 0x378e47084829bc3)) (q (w 0x1143d580eb0f45 0x22fa6f2c1270246 0x3d42734a27944e 0xd7461f8de289cf) (w 0x242460d872a9bc7 0x30fc60088e11222 0x378a484c57506ba 0x5ac6704c1b8aea))) (q (q (w 0x378e2b7858c99c3 0x120a6f3ca210b91 0x7842e64de986ba 0x291647a8a449bd7) (w 0x324c42e4ded8b32 0x2aae23c8aaa9927 0x11fc06b8451140d 0x29fa503c0af19de)) (q (w 0x166448c4def815e 0x2b5c46c87e89233 0x37ce2e8878c9be3 0x163a6fac0351ad9) (w 0x1e626fbc18f036e 0x124442d4df98816 0x51447e44918f86 0x36c6d0801a828b)))) (q (q (q (w 0x1d41c0801c9b43 0x8041e6438180de 0xf360ae8d5a8403 0x272043c239010d) (w 0x14c4638409d84fe 0x32562968c9498e3 0x2b926a7c5311a9d 0x148c08b4ae58a4e)) (q (w 0x336613a8cd8822f 0x2eb23a3c5670e8d 0x57c67f4bad82be 0x314e09d8c5299ff) (w 0x3582294c5290d61 0x5944a0452b8a56 0x1ac60b08a3e82cb 0x35e24a0c53518e9))) (q (q (w 0x5a469b45318a62 0x31d62968c8a947f 0x2de2645c52d196d 0x14b432545238a46) (w 0xd1e29383468a5b 0x1ed2293c02b18ad 0x7dc0ba464b978a 0x2de62e888aa83ef)) (q (w 0x23da65bcd271019 0x4d43cc48f78606 0x2b7656e87ba826b 0x4b656e812d0269) (w 0x21b209ac34b113d 0x3945314bdb97b6 0x298e0ff8c6a81cb 0x239e65788e711dd)))))))) (q (q (q (q (q (q (q (w 0x20aa693c19119bd 0x174673482b8006 0x16040088bf09a6f 0x25ce1a1897297e3) (w 0xb726adc6e506a1 0x5ac5644d618382 0x1e464be87909593 0x300453781b11211)) (q (w 0x20042028dc88363 0x31b44078d1f0f36 0xc0c07082da9213 0x201427f80e48607) (w 0x3963fe880f0fb2 0x1e6a6bcc9a3128d 0x4b456e87d90282 0x33942478d46825b))) (q (q (w 0x34cc4024141936e 0x4f45564add9a7e 0xea46f38c2c9a8f 0x379e018821c9b93) (w 0x8320c4c0570311 0x1b3c4944dfb845e 0x37fe29c86429bfb 0x2d841f881fd1441)) (q (w 0x77c1d4805d043a 0x380e02c8ce69c03 0x1f62702c0f50e51 0x5dc5a34e0781e6) (w 0x36660ef8d989c13 0x1f62705c153020d 0x2002706c149027e 0x4fc4064e0f827e)))) (q (q (q (w 0x384e0798e0c9c23 0x28a270ac459021d 0x323c5484a2995d2 0x5840b185fe95d3) (w 0x29a468e821c82c3 0x28be2158a2e991f 0x315a647c1df191d 0x1d8268ec2ed0062)) (q (w 0x9c3234e178846 0x13c42724e19805e 0x203c64588009c37 0x387e2ad8cea9c3b) (w 0x36fa710c13f1015 0x14cc44a4dbf885e 0x1cfc5574e23901e 0x14d443e4e25874a))) (q (q (w 0x220a6a0cd41100a 0x2212713c80b0a6a 0x1f1a714c80d0a6a 0x14d43e34e2b826e) (w 0xc2c3f04e2d8f76 0x227c297880c9c5f 0x202c297889c9c63 0x38d651987609c67)) (q (w 0x1eea6e6c56d1b99 0x203271bc7cb0a5e 0x315a449c8930a66 0x143c21b4c5781f2) (w 0x386409084ef09d6 0x38e64c78975074e 0x187c1a184231605 0x28c44718b0f159a))))) (q (q (q (q (w 0x156c3be878311a2 0x9042724b038b32 0x28965128e308483 0x234471dc55b161d) (w 0xfb453683430eda 0x289471b83890572 0x350471884870966 0x14bc4074a6d8242)) (q (w 0x14bc3d54e3d9142 0x1d340b882429c7f 0x2a1441d8cbf1902 0x9c01689c514fe) (w 0x27a4275843501f2 0x20ee1d38e390242 0x22e44e2cb031789 0x22c445a89e999ea))) (q (q (w 0x2a744dd83ec9c83 0xe9c71c81210a9e 0x19044f449bb9076 0x2a4c1a088b1116a) (w 0x13c4288850f1376 0x20ee71c81211076 0x11dc55483a109c9 0x156c56549bb8242)) (q (w 0x17442f587530e92 0x203c29a888693d3 0x28c42118acc9c87 0x17ac1c4875309ca) (w 0x17442cc860313d2 0x5dc6624e459c86 0xc9c2c08c6f0446 0x4ac36788d10b42)))) (q (q (q (w 0x155c3bb876d0eea 0x391415c83f70c42 0x19044fc85990c06 0x48405789bb1c5a) (w 0x156c2e88e271c72 0x168641d8e291c86 0x180c5668a5711dd 0x48424384b113f2)) (q (w 0x166430184689377 0x120c1a1864113f2 0x168454884231376 0x390c2ad8e390242) (w 0x2712234c83b1c52 0x19044fc45a18c06 0x390c23484f10b42 0x38e4090883b1c52))) (q (q (w 0x157c53284ea88d3 0xeac46684690756 0x2fea234c55f08d2 0x1d34536483b895e) (w 0x350471c81210952 0x11a44fa8e3d1c66 0x38dc1768dee9377 0x245c19282b905e6)) (q (w 0x155c54e8d250256 0x1b3c1178d410242 0x38c42718cb10ebe 0x166415c8c50922f) (w 0x6c22880d4938b 0x2bc6d082c1151e 0x15544e2c9c51c6e 0x245c20b840f0e9a)))))) (q (q (q (q (q (w 0x138c658875711c6 0x350441d8e331c62 0x1cdc65749178242 0xd0c0bb822313ee) (w 0x34941f98221043a 0x238c4e24a5780ba 0x1d342aa85eb0eae 0x295c1fb8417081e)) (q (w 0x20ec71989bb122e 0x16640908e391a82 0x38f42e88e3113ea 0x13c42d0491788d2) (w 0x38c471c89f5122e 0x48432084691c7a 0x103c62585e0922f 0x2ffc5348a650b86))) (q (q (w 0x11a46a089170752 0x2402234c55f0242 0x174457d490197ee 0x245e2cc88b519ea) (w 0x26ee2e88a411599 0x27161188e3f1a3d 0xf0619d83c11191 0x23261d080f909d5)) (q (w 0x2f1c17d853510b1 0x30224c9c2b91326 0x263c4ba8a41874e 0x29a6117821094af) (w 0x2f544d189e102ee 0x18f42ac87871a42 0x14cc3ec830b0d7a 0xfc2e8864100c6)))) (q (q (q (w 0xfb41f98e230712 0x144c1a08359155e 0x295c27885110a1e 0x263c4f289750242) (w 0x378c47046bd88d2 0x1af460c846891c3 0x372c47b885893c3 0x242429a8c7b0fca)) (q (w 0x298247bcc6d1c86 0x14d43fe490988ea 0xae46fe4a5790b2 0x2bc2f68e2d0ebe) (w 0x11a42c684830b2e 0x298611789e10d7a 0x5642ef8b4117e9 0x9c01088f7079e))) (q (q (w 0xe845a384eb01ea 0xd6c23d83411192 0x158469089e714c2 0x4ac2a98ac7086a) (w 0x27e471386bd08d2 0x27840908e430ba2 0x12bc4848ac68bbf 0x11a42ef855711ef)) (q (w 0x4844f08e270d7a 0x2ddc71783248bbf 0x279c3b4822f0d9e 0x15644f586030bf2) (w 0x299407a8027005a 0x2f2427284eb0846 0x2784234812b0756 0x264c038812c94c3))))) (q (q (q (q (w 0x3d401380211682 0x2a6c5508477168e 0x12bc5548e2d1192 0x29842ab84870966) (w 0x389c35e81210bbe 0x17b2096c9e113f2 0x165c50b85df845e 0x34842c6878513ce)) (q (w 0x390c2b085d1178a 0x20da4c9c9f908d2 0xc2c18387db0fc6 0x188431b863b0936) (w 0x28c43b6877d0c46 0x264c46685590bf2 0x137c71686030572 0x120c23e80af0846))) (q (q (w 0x144c554834106b6 0x4b427885110a1e 0x11a40908e2713f2 0x48432089e10d7a) (w 0x1e6a096c9e11a82 0x107a24dc7a70a6a 0x268c464821114ea 0x17bc353875f14ae)) (q (w 0x279c655822f18da 0x2b1c2e88d21086a 0xfdc2348e430ac2 0x48409686411c4e) (w 0x330a35ecd41131e 0xbec2e485590b9e 0x295c211802d14ca 0xeac5e484e509d6)))) (q (q (q (w 0x19044fc86030d7a 0x4842a78d410242 0x10d43a646bd825a 0x8445b385f09327) (w 0x1da43b389a3142e 0x278609683f708d2 0x216e42d85330ff9 0x1d3455484351679)) (q (w 0x30fc090812d081e 0x27824f3c4690aea 0x30e401f84e31186 0x180c1d485f91532) (w 0x6c44fa85590ac2 0x108c1ae84170c82 0x15d461f8aa9167a 0x1af4090812d081e))) (q (q (w 0x278635e89e708d2 0x18e417d8c570ff9 0x24443aa83e7135e 0x388c2b085d1152a) (w 0x25d4209846907ee 0x105c3cd823713ca 0x14cc301812d0d7a 0x48432089fb00c6)) (q (w 0x1be462387668eab 0x13ac21185590bf2 0x1d542da890f173a 0x14cc3cd82370c06) (w 0xfdc320806313f6 0x4b435e840f082e 0x16d64f089750242 0x30fc59e89810d71))))))) (q (q (q (q (q (q (w 0x4842a584690aea 0x27944c04469825a 0x4b4090846912ea 0x3382096c5b50d7a) (w 0x14d442244699492 0x23da29ac12d0ff6 0x152e4c781211c4e 0x16462cb81770b21)) (q (w 0x27f22daca390c71 0xd041ad80f907d6 0x295c56384351192 0x4ac2da82f305f6) (w 0x389c096854b0aae 0x19044fc82ab0c06 0x174429a898f0242 0x108c563454b9c86))) (q (q (w 0x18843b68a31159a 0x15842a58e290b32 0x27e415586031c86 0x152e29a81210c82) (w 0x2a843b68423192d 0x4842438aa90c46 0x11fc5188e168b6b 0x1ab419180930d8a)) (q (w 0xbec2da85570256 0xaac3018121049e 0x1ab651985f88b6b 0x16d435ecbc914ad) (w 0x48432089f90a96 0x152e29a8e27131e 0xd041ad837f0b19 0x16d6713898f1192)))) (q (q (q (w 0x1d7c52b86cf12a9 0x8dc7148a950b6a 0x19044fc8e450556 0x2b1c21a8cab0936) (w 0x263c0908e430ac2 0x152c1fb85351c4e 0x93c71a89548b6b 0x126c11b86bd0556)) (q (w 0x2b1c21184351956 0x263c090864113f2 0x16d42a585351c4e 0x152e1558a6a8937) (w 0x126a2dac9171161 0x14cc42346bd9482 0xbaa3aac12d0ff6 0x1d9e179830b1a2a))) (q (q (w 0x22e45ce81b10b69 0x121c2588aa90ada 0x16644dd45b58242 0x22e467a88b51162) (w 0x211e21184350e9a 0x2e7421a856d0e99 0x90247bc40f121e 0x158432081b1108e)) (q (w 0x103c1fb85b511ee 0x906090849b0d7a 0x315a1f3c3e718ad 0x104c48845b5874e) (w 0x15841f3812113ca 0xf9e24d82410d7a 0x16644f48b9b1375 0x27ec30186bd07ee))))) (q (q (q (q (w 0x216a423c2411c46 0x224c1f380630a96 0x9044fd8755108e 0x1da43b38dac87cf) (w 0x17e411b824510b6 0xaac3cd845f14d6 0x108c2ac80630a66 0x180c1f3890f176a)) (q (w 0x1af43aa841713f6 0x1904120849b0242 0x14bc42442418242 0x2892096c12d0ff6) (w 0x156c3018d411202 0x132c54143e79c62 0x5f45658bd306d2 0x1db446887490afe))) (q (q (w 0xaac18383090c42 0x168458184450c72 0x38c42cc855b07ce 0x35044ba81b10ba2) (w 0x38f44fa8603025a 0x31a21f3c5610482 0x28c447185811842 0x17ac3a9875711a2)) (q (w 0x174471885990ab6 0x15841f383f70362 0x4b46a089751c7a 0xf9e12089f50c06) (w 0x1e8a22fc39b1551 0x18e418e8b0d11d2 0x17342e781dd11ce 0x60427188dd0b86)))) (q (q (q (w 0x23444d78aa913ee 0x1dbc15783430d9e 0x38dc1f687770eda 0x121c259845f11de) (w 0x4b471989750242 0x14bc3fe42af9a82 0xbcc17d8ced10ba 0x24a4191822309c6)) (q (w 0x18843bb86cf064e 0xabc2ab812b0556 0x1e3c718855f0b32 0x4b46a089750242) (w 0x9041f389f50c06 0x25d45548120855f 0x271456d445f9c66 0x30e454c84e3007e))) (q (q (w 0x156421185f90752 0x25d40d8835d167a 0x117e120845f1a82 0x8dc3d5852f0f35) (w 0x18843ba8a170be2 0x117c71885990556 0xabc1fb8417081e 0x4844fa860307ce)) (q (w 0x1904120812d1a82 0x2744ab412d8242 0x190415589f8813b 0x1882120c5350242) (w 0x1ad4471828d0b22 0x2f1404987870f06 0x4b4278835b0906 0xabe3018e430a6a)))))) (q (q (q (q (q (w 0x27e415785a11c51 0x158472182410c82 0x14441a08aa909e2 0x389c090812d0a1e) (w 0x1df44cd8a56855f 0x29645188245049e 0x24c46685590bf2 0x120c21184df09c2)) (q (w 0x2aa429a84f108fa 0x48430185111c4e 0xeac46643e7825a 0x27e41f3835b0abe) (w 0xd0415782410c82 0x4b428785111c4e 0x1e3c2b042418242 0x2e7472042af8362))) (q (q (w 0xabc1ab855f0682 0x13c4320854d1a5a 0x904090850f0a22 0x153c0964241825a) (w 0x1d52120c2410242 0x2eba157c2410556 0x1884711876f0ba2 0x224c2af8599176a)) (q (w 0x4b4301898f09e2 0x165c52543e78482 0x1584711858d0ba2 0xabc1f38359155e) (w 0x263c4c084f10c06 0x143c28889e50682 0xabe1208121025a 0x484157864113f5)))) (q (q (q (w 0x168471842418482 0x13c471e85610362 0x4b44ba8d4113ea 0x157c5ff42af8482) (w 0x25d46a082af0f1e 0x4b4090854f0482 0x278a090c1210c82 0xc2c3dc412d86ae)) (q (w 0xabe0ed8c3a8483 0x2421f3c55f14c9 0x24606a80db04ee 0x228222fc12111e9) (w 0x4c43cc449b951a 0x2643e844cb8276 0x3ac26c44e1909e 0xaa436644e38242))) (q (q (w 0x1f0c3d182370132 0x484095815502ae 0x1446707887e8a1f 0x2012297c13f1155) (w 0x14bc4074533827e 0x201409887e88a5f 0x152e09b87b88a6b 0x16f464582d51519)) (q (w 0x23d454087150efa 0x4842e8863f1256 0x126e17d849a8b23 0x168619a83370a39) (w 0x1642299c5331131 0xd0c5d145918722 0x285c64a85b917e6 0x1df43c289d70e92))))) (q (q (q (q (w 0xe4454685d10802 0x1b361628cee8d7b 0x21f22a5c1310a95 0xe4456547498802) (w 0x200409d87a68eab 0x5b42b78b268eaf 0x4c440347678ada 0x20023b4ce0d0fd6)) (q (w 0x8bc190476f8802 0x1dde587880c8eeb 0x1f623c1c5590ea9 0x50e2a587bb0286) (w 0x152e3f28ba51001 0x1e163d981810f41 0x36120c6c18d1a0d 0x8bc61a47879942))) (q (q (w 0x1ecc09d880c8f1f 0x11342298b00908f 0x216e636820e88a7 0x224e19e833f0a39) (w 0x51e3ec81470f35 0x2346456813f1021 0x2af23cfc79f1095 0x132c0a348e78242)) (q (w 0x2c042298438828f 0x23a630188888997 0x23d65678cf30e55 0xa8415182451361) (w 0x48a47bc191134a 0x48409341238242 0x11b6090846c824f 0x15122a4c1210a91)))) (q (q (q (w 0x48409245458242 0x4a60908128824b 0x136226dc12109b5 0x48426b44d98242) (w 0x151e090854689af 0x11c22a1c1210a85 0x48423944718242 0x11be090846e88e7)) (q (w 0x253226ec12109b9 0x4841f049018242 0xf8e09083e287c3 0xf921efc12107bd) (w 0x4844b443e58242 0x25360908a14922f 0x27c233bc1210ced 0x48447e49578242))) (q (q (w 0x25a60908aac91fb 0x2b5a4bac1211575 0x484368498f8242 0x23ee09088fa8da3) (w 0x1a323b9c1210ee5 0x4844c2468d8242 0x266e0908ae2930b 0x18fa495c1211255)) (q (w 0x4845e7463f8242 0x26ee0908ba89363 0xb7a4e2c121177d 0x4845b842df8242) (w 0x27960908bbc93c3 0x10a4b5c12112d5 0x48457b40438242 0x27a60908ba093cf))))))))) (q (q (q (q (q (q (q (q (w 0x2a1a47fc12111fd 0x4845be49f18242 0xc56090831493eb 0x1c924fcc1211771) (w 0x4844e447258242 0x242e090890a9393 0x1e023c6c1210f19 0x48459a47818242)) (q (w 0x28560908b5a93f7 0x2c22264c1210991 0x4843754a258242 0x235e09088d68dd7) (w 0x141a519c1211839 0x4844d045078242 0x28e60908be49343 0x7ea1d7c121075d))) (q (q (w 0x48462941fb8242 0x292e0908dd09493 0x368a52bc1211b0d 0x4846b24a598242) (w 0x1b2e09086ca94c3 0x37ca535c1211bd9 0x4846644a6d8242 0x2a0e0908df094eb)) (q (w 0x2912543c1211bc9 0x4845754a458242 0x5160908144951f 0x28a2556c12117b5) (w 0x4846e94a298242 0x2af60908c289577 0x35c248cc1211231 0x4846aa4acd8242)))) (q (q (q (w 0x4860908d4695af 0x132a56dc7151255 0x8740214ae38cb2 0x2bde383847095d7) (w 0x2766a2809d0ff5 0x10a57dc42308e5 0x26642394b03843e 0x2c260e488a09333)) (q (w 0x21ec43e842b0a95 0xe442958894961b 0x48c46c8d428a57 0x2d060238126966b) (w 0xf8a1ccc3991305 0xd4084497392e6 0x23d628988f496b7 0x126624c849f0db9))) (q (q (w 0x10a5b3c34307c5 0x2df61118b719ade 0x32225cdc3251aae 0xc4e11c82190626) (w 0x1d4c2a383b90bdd 0xf8a5d0c4070e42 0x13d42a34ba380a2 0x9cc67e4ba587f2)) (q (w 0x2a32139c29b08fe 0x3840924ba989e2 0x2ee607b8d08975f 0x49a5dec1b31591) (w 0x1c842a4492d925a 0x2b5c2008bbf8ce2 0x110404286d295af 0x8360cf820c978f))))) (q (q (q (q (w 0x1f4006819f1279 0x49c0928211041e 0x24f6132891d1346 0x1d1a5e4c9d90a8d) (w 0x83408e4bcf8352 0xc9c49e8324841b 0x1ec091493d8d9e 0x362203dc095017e)) (q (w 0x18b25eac6cf1346 0x2c7c14f427384e6 0xb14241827306f2 0xbd41904bdb8972) (w 0x70c3278167054a 0x844107817902fe 0x150a5f2c6cf1346 0x2fd6247892b12de))) (q (q (w 0x4a45ffc91d0d19 0x1a0634081669813 0x2bf260ec3c70b91 0x1a3422f86cf0efa) (w 0x1646d24afd85f6 0x30a64d7899a9843 0x178410081ff0221 0x4240678078986b)) (q (w 0x117c3e44c47807a 0x312e367868c8f93 0xb7a629c71b0a19 0x27641f14c6f8392) (w 0x355a4ecc4010a92 0xddc5574c7b8616 0x8c44674c9786fa 0x330e27b84d6919f)))) (q (q (q (w 0x2ea2377c6ef07c5 0x6442ca4ba985e6 0x33ce21588e69993 0x1372683c42b09b9) (w 0x8440214ab99572 0x1bd448e81249a2b 0xb2416381749a5b 0x350601f8a888593)) (q (w 0x315a6a1c3891a0d 0x10ac2394d478062 0x34b669683e09aab 0x359626e811f08e5) (w 0x2f620f1cd4703c5 0x26844204bd988be 0x13626a3cd6310ca 0x109442e4d638856))) (q (q (w 0x36164cb8d549ae3 0x282e4e48a0b13c1 0x2a0e5418b3510b9 0x261259ac14b1451) (w 0x13c42a34d878eca 0x36861228b2c9b13 0x17c46d1c45f0ea5 0x2c641ba858c9b5b)) (q (w 0x279e21589e69b97 0x252a6e8c2370bdd 0x252e31f8bd9142e 0x2f62695c1d51a55) (w 0x14ac1f04dd3845e 0x26f64de899a8a57 0x363c26e4de38856 0xd144ed84fd09f6)))))) (q (q (q (q (q (w 0x1d444cd8abf069a 0x15944fc4d8f8722 0x58c2df4de58ad6 0xca46c74ded82be) (w 0x37b421587511bca 0x363e1c8899b0e96 0x11ca6f2c0510251 0x37b626e812907ba)) (q (w 0x2a325c0cb810d19 0x146c6cb4def9852 0x37c627b85449b2f 0x8f26f9c8d30245) (w 0x48a11ec16b02de 0x2a0431f4dfd81be 0x174422f8af09c1b 0x2d9e5b3859295e3))) (q (q (w 0x1522707c40b0a8d 0x8dc62d4e178802 0x388e379892a98b7 0x27223a7c7010e9d) (w 0xe4426e4e2789ee 0x214c716c42b1c53 0x203a718c849108a 0x38b640088051c5a)) (q (w 0x31dc52d861b15b1 0x265c38b86b50152 0x1c4e21587130eca 0x18f238bc9a31a8d) (w 0x71c5274ad99852 0x278409282dd000e 0x266c4bb892b0cf2 0x122424686dc9c67)))) (q (q (q (w 0x1dae711876a9c6b 0x38de1ff83fb0db9 0x24aa71cc5091391 0x38f61a58af795ee) (w 0x293a71fc78110a9 0x69400281ed04d2 0x304193807b017e 0xbec56c4005824e)) (q (w 0x2fe301878c80f7 0xfc41f983771855 0x69609887788183 0x90a002c0050645) (w 0x7b6662822100ae 0x26fa134cdf30645 0x4c44ab4377852a 0x21bc57e88a28ef3))) (q (q (w 0x35c4212889b103a 0x25240318093148e 0xd9400b835701aa 0x155c2788acf0a26) (w 0x5d40448d9715a6 0xd0c65f83890c82 0x109620b805b07e6 0x9f24dfc3a70a3d)) (q (w 0x270c05a427d85e2 0x9f606b827d052a 0x14d42158adb09ad 0x9f415e89c300c6) (w 0x115c0ba80310442 0x26fc32c834108aa 0xe2427883bf0182 0x109420b805b197e))))) (q (q (q (q (w 0x26fe383892a8183 0x1c4429a842b08da 0x121c2598ad300c6 0xd0c21280c10aae) (w 0x30620b805b07e6 0x16fa212c4ff0fe5 0x105c54e47119c1a 0x293e56985569387)) (q (w 0x2e442388d8d1009 0x35c6155886895b3 0x30620b8a9d0181 0x37ce65f839d15a5) (w 0x9f4706c2a317b1 0x2b3c1a0845508ae 0x941108071002e 0xefc4e180c11a4a))) (q (q (w 0x5d465f84170aae 0x16c11c82231be6 0x1c5c34640c18476 0x1fa459187e084fb) (w 0x14d449943bf8fb2 0x38c26d471790ba 0x276c38b83bf1267 0xa8c346899b0d9e)) (q (w 0x24cc29a49c381ca 0x24744ed8a83077e 0x35c049868d1336 0x7e468080e51386) (w 0x13c422b8beb1ace 0x5c2ab8acf0682 0xe741d4807115a6 0x105c0158031004a)))) (q (q (q (w 0x3061d383890182 0x30606084171829 0x1a32072c1310fe9 0x180c2fd43bf95fe) (w 0x270e0e089f09267 0x347a16fc24f05bd 0x268c48e820f024e 0x25e64bc830295ff)) (q (w 0x265652d899516d9 0x2c1a1bec37d0841 0x1ce409247598eb2 0x29415282a705ee) (w 0x25345ec88d7123a 0xbd43264beb8d1a 0x305608f868505b6 0x278436886fd1909))) (q (q (w 0x1a3432e86b1182a 0xea40ef85cc982b 0xa9c0268c149be7 0xc941938beb05ee) (w 0x269a5f5c45f0d8a 0x1d646ab49a7874a 0x39062508e168eb3 0x77410e81ab1241)) (q (w 0xb0415e8dd69c87 0x375e02883e48583 0x3916111822f1605 0x235a5c3cb871309) (w 0x331411183eb05e6 0xa5402b81a1004e 0x10045124e478c82 0x216e117885a9c93))))))) (q (q (q (q (q (q (w 0x21ea639cc730f35 0x21f44438885145e 0x1f3409b88069c97 0x280c4544e4d9b9e) (w 0xc944798c409407 0x201c4a0887e9c9f 0x203c5f988009ca3 0x23f4668846e9ca7)) (q (w 0x2a52668c985132e 0xad45bd4a95845e 0x2f644f08309060e 0x226409b8a61045e) (w 0x21c440f88070f9a 0x32842f64b7b914a 0x395e1a58d549cab 0x3072639cc731001))) (q (q (w 0x2d8c0594c1d877a 0x31a44504e59969e 0x343c70a861498d3 0x396e5bc85de9c2b) (w 0x1d947258a7500c5 0x397649589850e0e 0x2caa68dcd1b1335 0x347607c8d1d08ee)) (q (w 0x201a72fc3a30b91 0x201c65d88010f1e 0x398665d88068f1f 0x2014727c22f1c9d) (w 0x393c43e4e63900e 0x398c4a08e4f90fe 0x1904300809305e6 0x343c12b8cfd158e)))) (q (q (q (w 0x399e04989e09ccb 0x398e3ec830b1cc5 0x39a606f80f31cce 0x318417680231c29) (w 0x393e3008e4f05e6 0x2b1c7348e6505d9 0x180412b8cfd1a1e 0x25047314e658c82)) (q (w 0x399417080231c2a 0x18040498e691c9e 0x95c67e8ac70c82 0x3cc5ad4e4f9a1e) (w 0x399609587690342 0xa540ed8e470441 0xbb41798a609c8f 0x10a735c0431cd3))) (q (q (w 0xbcc7238e6d94c2 0x39c601382ed1cdf 0x22c06386150c59 0x12ac3164e738522) (w 0x39cc059808f08b2 0x396a739c29104ae 0x1bcc3a98c711c22 0x2c54031892b08be)) (q (w 0x313c1fb841d0676 0x6dc2af836100f2 0x34242d685ab037a 0x39cc2cb856f0c4e) (w 0xfc02184eb1cca 0x17c00f80270056 0x14443b4812b1c8e 0x2ca02fc6411ce2))))) (q (q (q (q (w 0x6f439480dd0996 0x189c68485ad0b56 0x277e17689df0ade 0x149e01385271cb9) (w 0x313c29380af1c99 0x121c55585930abe 0x17c13d89df0c5a 0xbb4738812b0ed2)) (q (w 0x24c122802b004e 0x17e32082950522 0x4144538c2b0065 0x4163b48dcf1cca) (w 0x2982293c4f710f9 0x41617682f3020a 0x31e24efc0511019 0x28743b48a61028a))) (q (q (w 0x23c08280f901e6 0x190405784b50956 0x299472e4105890e 0x229a0a2c55f01f2) (w 0x30ac5308c799c42 0xbcc72e84e91656 0x10dc0a282ed189e 0x41405984bd0982)) (q (w 0x121c55585930abe 0x41602186410126 0x185472784591cc9 0x391c02186411a1e) (w 0x6f40db806e828b 0x6840798d09006a 0x13062b7812b0ed2 0x17c72386411cd6)))) (q (q (q (w 0x3e44f0878e8c2b 0x165c260861501be 0x391c02186410126 0x414316461580be) (w 0x95c122805f0c2a 0x51472382950522 0x6fc4968c8680bf 0x8fc1178c6d0032)) (q (w 0x1e1a00cc0430342 0x41640088071cc2 0x4144a08d4b10fd 0x4ac6af8768820b) (w 0x12ac0478019020a 0x347472e80af096a 0x24c316858f090e 0x68200cc5610086))) (q (q (w 0x2722082c12b00de 0x2cc72881531936 0x1cfc20e833b162a 0x24c516807307ee) (w 0xd8401880230052 0x24b43af8c7280e7 0x1cc1178c6d15fe 0x16ac0de81b7020a)) (q (w 0x15bc31381750b5a 0x8c01880190b2e 0xb8417281d703c2 0x51402f81c10052) (w 0x9143208e470086 0xa54148809304ae 0x151c1178d0c8033 0x27240258b7a80bf)))))) (q (q (q (q (q (w 0x13dc4a74073929a 0x1cec72d8db71816 0xd0c22f89850ea6 0x39844e4414580e6) (w 0x2bc0a28807037f 0xfdc2d58c6308ba 0x349441a817507ea 0xb940eb81e10062)) (q (w 0x6404982570052 0x165c72380430c82 0x17c40741458ade 0x1d4c72d405f900e) (w 0x39a225ac45f1392 0x165c25a83f7153a 0x3e40798a1c896b 0x190425a8e690b5b))) (q (q (w 0x7fc17644b58086 0x16ac1fa8175004e 0x17246f5855f0b0e 0x15bc0a284b50752) (w 0x516723801904ae 0x18b430089e11cc5 0x37c54e8c1d1cb2 0x15c404982ed17ba)) (q (w 0x7fe0f083a90b92 0xf2c11f80c90211 0x5d42f080591ce6 0xb8c50f8033062e) (w 0xd740598c5703fe 0x15c4100855f0b26 0x7841d485c91bd6 0x6414a829104ae)))) (q (q (q (w 0x51472380430c82 0xec01a84208193 0xee46583f10066 0x2cac62b8cfd1849) (w 0xfdc505805e83ff 0x3e40798a9d0b5a 0x398c50e807280bf 0x2bc31686011c2a)) (q (w 0x191c0ff83f708f2 0x8c0188d2507ea 0xa4412b82ed0052 0x17c0a285610b1e) (w 0x190472380430192 0x39bc04982950032 0x224c3ae862c80bf 0x39cc1d38e6504f6))) (q (q (w 0xc3c260803b1ace 0x4ac723829105c2 0xd400c805901e6 0x190402f87690342) (w 0x115c0f1851c8077 0x75c69283c5015e 0x2f740868ddd020e 0x3cc01a803b05da)) (q (w 0x17c09587690342 0x6412b86411c8e 0x29bc6218a988033 0x20345008d1a8077) (w 0x1ce5328c4e80bf 0x171201bc0370701 0x2ffc37840c983ba 0x105c4418340828b))))) (q (q (q (q (w 0x8bc2f841dd8836 0x7fe27b850683c7 0x2f3a11fc40507c5 0xdac2f5425786de) (w 0x77c4f5427b86ce 0xb44f58e188523 0xfd41de83f285c3 0xc5e4bc898e85c7)) (q (w 0x422210ca1d1519 0x17dc620445781be 0x2ccc4fd44b589c6 0x162458f44c193c2) (w 0x6600c829e89c7 0x15122c4ce2b1001 0x6414c45ad891e 0x7de2b881f68033))) (q (q (w 0x365a0eec41903b9 0xf2c1e0461582ae 0x3060ac80c08783 0x114a01bc169006d) (w 0x57c3434453866e 0xb9617283768d0f 0x2f1a170c02705c1 0x54c6234377865a)) (q (w 0x1e3e22e8ad88f0f 0x37fa449c32d1b7d 0x2bc5ed492d8c2e 0x1af627b86bc929f) (w 0xf624bcc34308e5 0xaac3fd43d981f2 0x287e51c8d509417 0x28e64658b5d07e1)))) (q (q (q (w 0x222a180c301124d 0x4d629583e3026a 0x14ae6ec8047190d 0x20444068cb713ed) (w 0x10ac3b049279006 0x2cae402881115b3 0x137426b80df1ad9 0xde61bc84e29667)) (q (w 0x25aa271ca25101d 0x25ec3f04b5d8ba2 0x131c278850909d6 0x22a45018b8696f7) (w 0x9c015873e970f 0x2f6e21184d8978f 0x2122605c5e11661 0x442612c7cb0132))) (q (q (w 0x21a207dc0fb0042 0x2162615c7c30572 0x3106400887d01d6 0x2c4a621c0eb1c51) (w 0x1bcc1f04b138356 0x4ac0868768988f 0x31ce11b894a98c7 0x210267eca0b1021)) (q (w 0x340c4084d0d9ae2 0xa9460f4d0f901a 0x34761558b6c9a37 0x1e6a6a5c2390311) (w 0x2efc0924d5f846e 0x35b611b88d6977f 0x257a6aecd5d100d 0xbec717495f807e)))))))) (q (q (q (q (q (q (q (w 0x3ee07d810a9ae3 0xc9a6cbc34b08d9 0x1b740b38c1f056a 0xaea6dfc9a90db6) (w 0x7dc2e64dcf8322 0xe9c70241f78b86 0x17fc12289aa8b87 0x20322e6c5590abe)) (q (w 0xf92702c8510152 0x77c0f64e15807e 0x32bc39b8b0e83db 0x388646188d68e6f) (w 0x15142a483fd15c1 0x38ae1b88ae09c53 0x38be16c81e70d0d 0x391e3dd82b91021))) (q (q (w 0x321a727c2a319de 0x2bc2728c2390476 0x180c5784e5994a6 0x39761dc87189cb7) (w 0x396640786411cb1 0x19046148a530c71 0x39ae1858e589cc7 0x29542fd864114a5)) (q (w 0xba42ac82451336 0x80c735893518d6 0x398a49ac239059e 0x2012635cca105e6) (w 0x20443c084ff01f2 0x9bc63588330c82 0x329c728893505e6 0x2e22137c7d90ed2)))) (q (q (q (w 0x9be1378ca916e6 0x1e0249acd5f11ad 0x13c432088110616 0x31ae4058acf0fb2) (w 0x209c43c8cd7117d 0x159c2cc859d0b36 0x322a654c5f10bde 0xe441f04cd795b6)) (q (w 0x38ee1a58e3a9ca3 0x9de06d827701a9 0x21740718d3f0fc1 0x7244434d339a66) (w 0x398e0e481fa9a7f 0x4d2568c04d15a1 0x4ec3d041359c46 0x39be09d87aa9cd7))) (q (q (w 0x35526cacd951091 0x21f26aac805196e 0x1fc2738c87b1bc6 0x1dda739c7f51216) (w 0x17ba3bbc811196e 0x38ec44f4e75845e 0x222e45188a11116 0x10ac6798ba71379)) (q (w 0x2fc65f8857e974f 0x39de4448abb1159 0x151c3b8848d0a05 0x39ee17c81fa9cf3) (w 0xa9c498890d0c99 0x28c126490d854a 0x6a40cf8580849b 0x219c2ad88649263))))) (q (q (q (q (w 0x327664e88529cfb 0xd0273fc48f11fd 0xf92602cc05192e 0x39ac3fd4c978de6) (w 0x12fc20985569cd7 0x3a0e1d48c389d03 0x189e2c6862711c1 0x2d7a742c4f717e9)) (q (w 0x3ac26e4b5f806a 0x17fa744c42b1d0f 0x3a361228e8b9b0e 0x11ca5ffcbff0249) (w 0x11449e492f925e 0x112c06a4e8f845a 0x22ac5018aca9d23 0x3a5618587f09d27))) (q (q (w 0x223a314c6290031 0x15ac2b2889b19e2 0x33c6247846c911f 0x2b663d58ad90f6d) (w 0x343a74bce6f1009 0x28bc4074e9994a6 0x33a274dc80d100a 0x2f62674c92b11fe)) (q (w 0x4dc4084e9d9186 0x384446a4e9f8fae 0x23441178dad1232 0x3a8e0f88e749d43) (w 0x19e47238dfd05d9 0x29844958bd905e6 0x3a3c3464dfd845e 0x3a9e375885e9d4b)))) (q (q (q (w 0x234e5b688d311b1 0x3a426cfc2bd1b3d 0xea43ca4e9188a2 0xabe02e82ae8f2b) (w 0x281c16287811021 0x12cc3ec830b0256 0x1f6427f87690286 0x202c09887ee9d53)) (q (w 0x1c545d1854a9d57 0x21c021892b0de6 0x10d429a8ea902ea 0x105c20d84190682) (w 0x2fa4409834307ee 0xaf423f8423028e 0x12cc09580af140e 0x152e75581430ed2))) (q (q (w 0x2bc32c86b908fd 0x12cc2a58eab0aae 0x1ae63b4812b0286 0x113435c837b0121) (w 0x204c259855708fe 0x1da4095854b015e 0x349401940918286 0x16454e839d0072)) (q (w 0x1d401283f08073 0x4ac20b80590182 0x3aac0a381430ed2 0x5dc1a589f6873b) (w 0x1ae669182990fe2 0x109c31c8be31a51 0x33ec3b08d710fc2 0x97415e86b9048a)))))) (q (q (q (q (q (w 0x15c0438d5902ea 0x1b3c47187e30fb6 0x261452a89af0e7a 0x180c4cd863f0d1a) (w 0x2441ce80630fca 0x3940a381431d56 0x1fca15ec7690c82 0xe743f246b993ea)) (q (w 0x27242f3807a940f 0x33740214d5993d2 0x3aa61928d570446 0x11ca756ca250fe5) (w 0x25fc5464eaf937e 0x117c03d877d0fc2 0xe9c758ca1d0ba2 0x349402c87f307e2))) (q (q (w 0xfdc6fc8c2f153a 0x1fca6fcc6410fd6 0xc41d483a71d62 0x1082758c641005e) (w 0x337450788351ae2 0x1df4021879900ae 0x117c111822f046e 0x37e432087ef144a)) (q (w 0x19043b444219d62 0x13c42758c9a941f 0x2baa759ca0f1392 0x37242e78a051cea) (w 0x3acc01680270b92 0x10843f9845f0ea6 0x37e432087eb1d62 0x37e620089c88843)))) (q (q (q (w 0x19043f584210fca 0x8bc5754eb1941e 0x1fcc5128eb38446 0xac7588c9b0756) (w 0x10843f284010062 0x3aa2758c6410fd6 0x13ac07c87691ae2 0x19043f584f11936)) (q (w 0x326e758868d0d9e 0x100464d87691391 0x19043f584210fca 0x326e01f894c8843) (w 0x10843fa89af1af5 0x311a754c99b0ba2 0x2b4c2ab892b07ee 0x4ac3ec814300a2))) (q (q (w 0xaf43ec4c478fde 0x10841908325162e 0x235a75acc4b1d63 0x3acc75a8043188e) (w 0xe8c01580310712 0x190c2788ea90fe6 0x10843fa87810842 0xa3405286b08747)) (q (w 0x1f843ec817712a6 0x10c3cc8ca7198a 0x8bc11b82350466 0x1b3c35a83210446) (w 0x1fb43ef8b170d1a 0x1ac621087f50fc6 0x17442f583d30b79 0x1fcc2cc89f70382))))) (q (q (q (q (w 0x15c0c487f11d66 0x33143cc81770322 0x10843fa8223046e 0x266c3a5845f0ea6) (w 0x1b3c758863f0e7a 0x35ea4a9c6b10d1a 0x7243f985c90b9e 0xc841518c5d0382)) (q (w 0x1a3422f86cf0efa 0x1fd44a98043045e 0x311e1d186b10842 0x1441088af90251) (w 0x34a257cc0df1c0e 0x35ec3c087e909f6 0x2443f38c570c06 0x1df419082b3056e))) (q (q (w 0x117c53086cf0eda 0x1f8c3ed822f0d1a 0xe8c35884210fea 0x10a048cc470fc2) (w 0x2a9a048c09112a6 0x1d4c73a43a382d6 0xbc2e4845f0b9e 0x28943f981e105da)) (q (w 0x8bc04882f31ae2 0x8bc4a588fe8d63 0x83457c89249297 0x9fc4ba88ef0546) (w 0x1db4346891d1346 0xadc4c3492588be 0x10fc71b8b4d0b4a 0x117c3a9876d124a)))) (q (q (q (w 0x1f6c3f68603137a 0x8bc21087f50fc6 0x271c12283070612 0x24417986b11ae2) (w 0xab44b687d8887f 0x1fb4368868d0d6a 0x10843fa87e30fb6 0x1f7c58b89c7048a)) (q (w 0x35c41848307087e 0x10fe04882f30842 0x88434681771ae5 0x271c1768245004e) (w 0xbcc3fa8d7103b6 0x1f7404884210fbe 0x118c3f346b1887e 0x26f44f08e7315d2))) (q (q (w 0x91430182bd13d6 0x37c07c802705ca 0x76c1f589c70fb2 0x10fc3ee86b11ae2) (w 0x10843fa809105e6 0xa45eb409187a2 0x105c0a38b38857b 0x10843218eb31ae2)) (q (w 0xb407c82e587ee 0x1f943f7883507e2 0x2fa1f5c5d10122 0xfac01384eb09e2) (w 0xfae21087f50ba2 0x10fe27885cf017d 0x9c01484eb0b92 0xfac3f984210fea))))))) (q (q (q (q (q (w 0x17242e782e48d63 0x20d41f8802d01f2 0x2443f287ef0d62 0x1fc2172c3eb0fe6) (w 0x173c2c585590e6e 0x1e5415d8df31d66 0x1f9421087f503be 0x3a9215dc3430122)) (q (w 0x1f8c3ed87ed028e 0x16402187d90f32 0xfae04887e500ba 0x10843fa822f1231) (w 0xacc18383208b17 0x1d34117843d1bbe 0x117c3f586c50ea6 0x1fc454c87e71d0a))) (q (q (w 0x1f8c3ed87ef0b16 0xfc41fb84210fea 0xaec11b8eac8b17 0x3a143f584170f32) (w 0xfdc21087f50fce 0xfd42c587dd07e2 0x1f9417287e907d6 0x166435c42bb8122)) (q (w 0xaec1ae87f11c02 0xfd41fb858b0fba 0xb943f483eb07e2 0x2443f284210fea) (w 0x235c4bf87e08577 0xbc7598a0713d2 0x24415d80310056 0x163c0dd8cde8123)))) (q (q (q (w 0xe140de85b08577 0xc9c50f8b48837b 0xb96367891d0d6a 0x183447d84450c6d) (w 0x1b141908b4d0dba 0x17b42d1845f0efa 0x31ca1c2c45f0ea6 0x179431c43eb880a)) (q (w 0x1e422c5c3210843 0x183615982b70c3a 0x171230ec25f1035 0x8dc3da463794c6) (w 0x30fc17183408d63 0x15744fc46b986ba 0x193c56187330c12 0x2adc29047378722))) (q (q (w 0x58c67588248a43 0x335c43f479182be 0x17d44f847999156 0x18fc54085d10b76) (w 0xa2a2fac2fb15e2 0x91c5b689fb0226 0x1a3435a86cf054a 0x3ac286424785f6)) (q (w 0x93c4e884090606 0x197460f871b0dba 0x1ec1da82fb0d1a 0xdbc5b5450d848e) (w 0x17b415383b50bea 0x18fc50b8955144a 0x2bc4224868d0d9e 0x1c6e2e8807b05f6))))) (q (q (w 0x11b444481b100c5 0x1bcc2db85f307be 0x1c23845b78e0e 0xe4c219864f07c6) (w 0x17fc56584cd010a 0xdc42cd88bd0b6e 0x21e441386dd06d6 0x24ac38386f3116e)) (w 0x266c52a863f1502 0x1ec17d8af10892 0x1bfc37688690ba2 0x99b))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,297137347494770285183347638311),(1,1805979736741134342),(2,3568508561317665567577733999289327619426951190),(12,1121499123901980838),(27,6494033124652429222030),(28,114363102503057),(29,1040449725315465358),(33,1425454),(47,1053968764426928158),(49,1753174),(57,129207784399018),(61,7248511035),(67,11745468561),(72,1277980),(75,123615100178952994213257234),(78,117659959230487),(86,118477903405421912725274630),(92,1914089222441812010),(95,8121057372),(96,8412728721339046895761),(100,1062978719843836079),(108,534855084556336815274632355976),(114,1116978477548183583),(118,163425615864568328805763137542),(120,222849156487367541195838472198),(125,66498963705999737239085204),(130,8264934056631018258465),(139,1585320401255530513),(141,10847144907794660253719),(142,411078048925814595148352666896638757109794),(144,1585320401054195729),(145,1288047087694594070),(146,1288047087694594062),(147,1288047087694561294),(148,1288046537603203086),(150,118211460325577),(151,103915862761628),(154,70730646931632084994351118),(160,74961665921321318558793817),(161,10470228001),(162,409860003831472142),(163,10470162465),(176,24830951459),(178,13578425000093626638381),(179,14905419600110310195234),(190,13208413748962376736809),(195,10847144907794660253702),(196,129204428857489),(198,1121523314097250473),(208,15033565217),(210,1441184320109928477),(211,1040432130981044275),(214,8375664084311025746090),(216,1117019716349255887),(220,534850549165912247018506551433),(222,16644907145),(223,8265123183072328810526),(229,1342104577880981547),(230,1342130966160048171),(231,1342130966965354539),(232,842269349196734606),(238,1013426478417846350),(241,202317119488047),(246,1058442131243597990),(250,842269349196808334),(251,1058470170803470504),(253,32989308600346),(255,3579078225698459222047),(256,1941645),(262,411078048925822023393198867443441444667426),(269,792729752825872427),(274,14905419600110645796898),(286,12148154542),(287,1504245710948802574),(288,85772108013592),(291,32439284441119),(294,11437373171306787553299),(298,11289668611578937106450),(299,297137347494756763937762803746),(304,118761684885527),(308,2213861508018545573910),(311,842269347316768798),(313,75264192533156596718952598),(315,7969808679346279465096),(317,202317387866183),(318,70730646787499302584705038),(328,1058472918307430542),(331,828762946816860199),(342,11437526291494759424041),(343,1035941726299537583),(349,1117019716349010086),(350,102816552272015),(352,8043613682685285965914),(356,1121521663957368985),(363,916185040805901156987932467227),(367,32439284351002),(368,963884131993116827),(369,113813212414094),(370,15975272211790069760031),(383,113811266068650),(384,1711431637256331309),(385,1414162721943052317),(393,69823362217046124644319377),(394,58830784872486),(395,2176940998273362272278),(409,14794739153262386675778),(412,127008962691278),(419,555396320233986056471815510634630555992130),(424,12027664488512367419398),(425,12027736546106405347334),(426,252565762575990229080561827846),(441,127243279833567804797796360),(443,247616118444883924500303011846),(444,15637995687),(446,1008925627570028688),(448,53198934889711963091353740),(449,15638143161),(450,2454438987316287456170293789524002),(451,7969930299079226622057),(457,1486237360290627659),(458,1486246156383649867),(459,777516413555760094553382961196),(460,8523382168583667310797),(462,13892812833),(465,12148154512),(471,436899196801646618),(479,30239925518358),(480,130306826485965),(486,1819518574713471015),(490,299614436314715732124461498402),(492,120409074057391),(495,1504246261309063238),(496,1504246261309063182),(497,1504246261309030414),(498,1504245711217672206),(499,15772467355),(500,120960977297562),(501,544984488481128465),(528,1711431637122121777),(530,1053928081825964123),(537,12470404365078758055954),(543,15906611321),(553,1035949424760234190),(555,8117288054694178029595),(557,73752592536779443454320793),(559,413),(560,129758144053347),(562,1612380482732572742),(564,1040455771220271273),(566,1540279456911474758),(567,1540279456911474710),(568,1540279456911376406),(569,1540278906820018198),(584,7896044216647773003834),(586,9150548930945954291766),(588,123314123386405014953541657),(589,14020579458185006104635),(592,9150422813660022513722),(595,13652184952591946137682),(602,7708172333214665980675061126160415),(605,113812742299790),(608,55617339480852335115362330),(609,1117015867454570648),(610,62871485144761566481203340),(612,7181451306),(613,69521389070625237620080840),(614,37272807990438389314657328077571612812927171911707),(615,12323339328593695793231),(617,8117553798412569632925),(619,1558296054712647754),(620,1558296054712647706),(621,1558296054712582170),(622,1558295504352788506),(624,1031424380426772503),(625,128648229552158),(627,990912328639266973),(630,986403780672307293),(636,104576031436796394391986205),(641,123314123386407213708361757),(643,29319845736439718850330655),(646,17946606392055139234270832810287972383),(647,557129238669591904271804588063),(648,123159127375905),(650,66196547657538609962229900),(655,121510666248348),(656,1022436976610304150),(657,63778184716348),(658,1585320400987529296),(659,981897974974750798),(660,29319845686869884500394006),(661,6641602578039987363855),(662,7017961338679986557122570189225990),(663,128657893703713),(664,3948067150369521066031),(665,123159932780577),(666,119857237147681),(667,53330340937759),(673,1585320401323098192),(674,1585320401323098144),(675,1585320401323032608),(676,1585320401054597152),(677,968388831131959329),(686,194620672491619),(687,1884387),(688,1917155),(708,113259898847265),(709,14020966711678739120184),(712,481935743771074619),(720,123160135155913),(723,13282196222757367775272),(724,1121523315976626377),(726,12987052816778924843040),(727,75264635318065311360942248),(728,136355079848104),(730,120410886234299),(737,1026941125456887965),(742,13651613032277540520018),(751,202317388120111),(752,15906472108),(753,202317119479825),(762,7181131818),(766,1013430327044595917),(774,517290344662091364951878697095259794907170),(776,16645005524),(777,16645005492),(778,8301958157414907936913),(782,549957784193475645477413794324276052295714),(787,127008761389254),(788,1121524412870746278),(789,13355929156955920621615),(795,129207784415402),(799,424),(802,1751936541212688390),(803,1035945575932575886),(804,1769950939722170374),(805,14020579417505022050320),(806,14315123789751604543522),(807,1823994135250616326),(808,1842008533760098310),(809,15089887040847405711394),(810,3837283081693209870350),(811,3449143),(812,1026944424931451080),(813,120960977658069),(814,3547451),(815,1693419986183716889),(818,193138595101796551330933891078),(819,3514641),(820,65288783476248604570755222),(821,3514649),(822,13208332681419566997542),(824,3383583),(827,14508844000472858901004302),(828,3514655),(829,32039412254177977467813894),(832,10662668463157113323554),(833,3350817),(834,14351864157160289329175),(835,32040223802814887383883816),(836,14794739135668052885538),(837,14499591248083033849922),(838,432),(839,113811198918822),(840,10884029392041627942946),(842,3186987),(843,29319808793396580555415574),(845,3350827),(846,3383599),(848,2028481146123219314910669719347234),(849,224307486441571),(851,3947963552182848315406),(852,3186995),(854,176479401689170),(855,1117021357562339383),(856,128652524994609),(858,3547447),(859,114861530212022954393804848),(860,69823399137573463825432678),(861,129204361674894),(862,8522877700546362990652),(864,13208332681418425950255),(865,10551929453568162258970),(869,32989308706842),(870,1121514516997619865),(871,3547457),(872,30790016974870),(873,247613398103517356855681761286),(874,3187043),(875,14647165200672710262850),(876,3187015),(877,14942313105852063088706),(878,15052993570294320398402),(879,3219787),(881,3318087),(883,3285347),(884,3187019),(885,3959808032),(887,1661872248266997774),(888,10551947470165694996494),(889,3514703),(892,15839551643),(893,3187027),(894,117570471193471488694116358),(896,1026942225773822109),(897,4219253764885110406635521900691482),(898,3984965147614998290464),(899,3514711),(903,3383643),(904,58830449360938),(905,104878779373510317423648799),(906,3514715),(907,11806898094157930905656),(908,2028478672963555933725056765018140),(909,264949393987797704905515728930),(910,396364600662482975),(911,122408203798455938494070850),(913,3948040131520535953440),(914,36574286156395326617550880),(915,14631510227),(916,8412701696994047139994),(917,1040451375187288265),(919,15839617254),(920,114363102478407),(923,138851822899592524519265221660140227411974),(924,16616688732437931716369072554770653190),(925,3449191),(926,3481959),(927,8412701700842472407194),(928,927841585306673206),(931,297137347494716228791800496162),(932,981897974974726225),(933,3416427),(934,1026944424327389391),(935,71032804604059206840443037),(936,27506272499040244306853919),(938,1630361895557619791),(939,113259361976353),(940,3984933612519854301216),(941,1441182120482701337),(942,125359158403281),(944,203417771982898),(945,1630361895893024810),(946,3449203),(947,127008962429102),(948,15033663521),(949,3948067152569081397327),(951,113256207884318),(952,1585320401054597151),(953,66528238993512),(954,175925887434799),(955,108208011476511041644060702),(956,3221479453),(957,36574323072387726801436706),(959,262473513614047507931055063074),(960,8120926268),(961,1630427866859266127),(962,8486322008206566809616),(963,4462667441652123926058495919726737),(964,53332488683599),(965,1657384043413250121),(966,7785513052),(967,12618554831197564493894),(968,1630431714076123171),(969,102266795696182),(970,129758144356527),(972,70730425516595134570651674),(975,123157516566561),(996,4026990640),(1020,8523377666084021330070),(1033,1013428126947156118),(1045,163425616602537183590800834566),(1047,136351656902713),(1048,122406174417886809864421391),(1049,1058448728716075162),(1050,8412701699742960402574),(1051,36574027906474746008993826),(1052,136351656615990),(1053,1013429777355890889),(1054,123615100291544634567647238),(1055,175929981050912),(1059,126453501706273),(1069,1360200346827612202),(1093,886440030163260558108099559503),(1095,203424282624101),(1097,30226355597675110175358982),(1120,1035927981598662798),(1121,11678122033),(1122,1504255607157899334),(1123,196819561537571),(1124,120960977576123),(1125,113813011112078),(1126,129207784677578),(1127,1360112928807968785),(1128,136354475212833),(1129,3357573164581626568726),(1130,1117019166458323040),(1131,4026925088),(1132,10551947470165694996502),(1133,1058459725644046478),(1134,1058459725644292241),(1135,194067560792096),(1136,1117019716349272262),(1137,3449209),(1138,207261968826400),(1139,50583642456090),(1140,136353267228750),(1141,8264979067335235330075),(1142,1026940026482163865),(1143,1693419988130259032),(1144,8486484160886587252763),(1145,3121473),(1146,8523422706478744264861),(1147,571983612963129055019895357466),(1148,1121496924475826326),(1150,53332488683552),(1151,53332220182560),(1152,15200662105623265411104),(1153,3383611),(1154,79171347423262),(1155,1711543786435682336),(1156,614088990169418774236980994248),(1157,66528238952536),(1158,7870322672225898957079418149060642),(1159,1058466873409683663),(1160,9150625517433353994438),(1161,8523422700980246069390),(1162,8412692695292820635790),(1163,2213825479221526577166),(1164,66527366348848),(1165,1026937277300465809),(1166,3547423),(1167,129758144512043),(1168,1058448728514674830),(1169,11142297321521979711530),(1171,108208011476515446937927710),(1172,175925618925600),(1173,428),(1174,991329),(1175,103370795438902506085302294),(1176,1612345298024603689),(1177,203417772113970),(1178,79168863993886),(1179,101167352135703),(1180,108205613165563492789141574),(1181,1540278906014392339),(1182,8782530966338077492384473463119886),(1183,120960977592518),(1184,355810211233259542),(1185,1040440377856114857),(1186,102816552444058),(1187,11142315338119512449038),(1188,65288783476248604570755208),(1189,544988886594871328),(1190,17594266599438),(1191,1121522765482352793),(1192,1013423728900579470),(1194,175925820325936),(1195,3221487645),(1196,1657391190573965353),(1197,118211527385238),(1198,129758144102575),(1199,10552181678238582693913),(1200,2629947),(1201,2213825487468333629454),(1202,2028478670243140771177216585777168),(1203,1044962122311065775),(1204,1585320401054203921),(1205,3984933613069542883357),(1207,3514721),(1208,3481935),(1209,100953275899579284265820174),(1210,8120893496),(1211,3416379),(1212,1540340479806816278),(1213,86322065391674),(1214,32946327961798488759795746),(1215,102815746965565),(1216,8412728729038447321295),(1217,1040449725382910154),(1218,420),(1220,3481903),(1221,1396217593001721878),(1222,1914056233065988110),(1223,10551803340134145040406),(1224,3383607),(1225,68917073739273562312286415),(1226,265743168031686678),(1227,3449175),(1228,1292580927314640918),(1229,416),(1230,2547999),(1231,1035928531555958934),(1232,463901001410535438),(1233,3547439),(1234,1040432681274695830),(1235,1058471271926030543),(1236,2434136767347830231678982132613144),(1237,1040432131183337622),(1238,1396148323769171990),(1239,3416445),(1240,827043686533867342118183862342),(1241,1117015865104793657),(1242,2434136757675242939008448914014232),(1243,963869287847886934),(1244,14315123807345938333762),(1245,827042477460455760500823244872),(1246,7785300018),(1247,343),(1248,120960977592474),(1249,11476099122),(1250,8296332496021207130562548075782162),(1251,12617998514),(1252,53332488618016),(1253,1589797059895279630),(1254,1062978718233223343),(1255,2213875032013177929754),(1256,1414163272303042586),(1257,103366643630131),(1258,123705259655192),(1259,3383631),(1260,3579064710502268796942),(1261,3416411),(1262,968388282987126926),(1263,1035883994690215951),(1264,17594266632214),(1265,13960339654),(1266,1504253408134668358),(1267,846849518089044367295929499720),(1268,3959816224),(1269,1040432130981970062),(1270,1040443126635159694),(1271,1035947767908458579),(1272,3959832618),(1273,122407096840658888262115334),(1274,7181500496),(1275,1612355193964904486),(1276,7785431122),(1277,32989308665882),(1278,1040455772025569454),(1279,1396148323836420134),(1280,128649773473822),(1281,1053968771675086944),(1282,129206173704365),(1283,85767141728284),(1284,8265118744350733107257),(1285,100063678767134),(1286,67963150223592884314586267566001717282),(1287,16711385121),(1288,16443195571),(1289,1035930179346415643),(1290,66524144861216),(1291,3481969),(1292,2454431560583041301546289728946210),(1293,114363102445713),(1294,123159933321309),(1296,15906513068),(1297,123159598211216),(1298,7181303856),(1299,94909827478753528008081455),(1300,30789479956497),(1301,120410080493651),(1302,792727553399988360),(1303,13651072556336153288754),(1304,3383667),(1305,26391433527334),(1306,136351858475181),(1307,208915330203708),(1308,8744783628215493673102),(1309,522468138336845856),(1310,8486484158686758821927),(1311,1035927981665935533),(1312,120960977600719),(1313,3039543),(1314,66527433523256),(1315,102816753819802),(1316,270241818246037521),(1317,106394622638973019944091680),(1318,15906611372),(1319,68917073743773313178796185),(1320,2170465435547780508135207559380998),(1321,16643956766),(1322,3416435),(1323,409860004838113311),(1324,66524144853024),(1325,1396148323836420118),(1326,136349642858551),(1327,9150639005139001606187),(1328,4026916896),(1330,15772434587),(1331,1058466322848465038),(1332,166029410222094),(1333,66527366414392),(1334,7785504860),(1335,1040455773166624934),(1336,8523422700980582056135),(1337,828762948696719399),(1338,103371644061157803948630038),(1339,1666385743700254775),(1340,8523413693780991590574),(1341,1657384043480358991),(1342,203423811911730),(1343,1035930181158944918),(1344,3481963),(1345,86446239720617418101612566),(1346,96218677321870),(1347,708167595791243854139286085654),(1348,936862535235256395),(1349,1058466323049865370),(1350,208914390679612),(1351,53332219789341),(1352,1035946125889749142),(1353,1013428127551529110),(1354,202317320814639),(1355,14564376787),(1356,1040449725315760270),(1357,1058469622188712090),(1358,13960339611),(1359,8412728729038447386839),(1360,1058469622188753101),(1361,8412710711340798935190),(1362,968388282987135177),(1364,1026944424662982860),(1365,119310837670039),(1366,188030850195478),(1367,1058466322915647686),(1368,6715398548333900587023),(1369,93468153200689),(1370,7453250304037310570638),(1371,15235342503),(1372,1292583126337929242),(1373,53332220174368),(1374,544988887131815968),(1375,481935743771099215),(1376,53332421525578),(1377,2028466290842674116885172300431366),(1378,127007620407462),(1379,14765744338),(1380,837770698043023529),(1381,199018786078794),(1382,409860003831472150),(1383,1026944424931295389),(1384,16617195862012035674647215643683971087),(1385,1026944424662892697),(1386,1026919682966642856),(1387,29319698108421941600968726),(1388,111834788881277648040771600),(1389,347),(1390,119857236893723),(1391,1040449725517127830),(1392,15052993577442286829634),(1393,569521335145023207765188395208),(1394,12987052816778052313120),(1395,126455716888743),(1396,1035947775492735126),(1397,96768432914478),(1398,53332421574688),(1399,1441184319908610073),(1400,7785504828),(1401,1666395639304904723),(1402,103916131229862),(1403,48384350666774),(1405,1540347076876484630),(1406,36573695806528027011538978),(1407,130871532847269110891069454),(1408,8486475169637500305608),(1409,96768164479022),(1410,8486466158589753508040),(1411,1657384043010449455),(1412,8634058060696819982379),(1413,297137346941367964621597106216),(1414,12766128801387346362446),(1415,1612355193965133894),(1416,202317119479885),(1417,100617193595030),(1418,981903480452710598),(1419,1116992773615460380),(1420,8560329705974331457736),(1421,208914994790459),(1422,1121530463204868153),(1423,128108541313191),(1424,1612413468148555846),(1425,12765561280205473407007),(1426,1117012562409168989),(1427,8560329705972183711912),(1428,1540281106246066198),(1429,13651707627105262387230),(1430,11437373169657520209951),(1431,102816485294234),(1432,15839617250),(1433,856711332602670283501880361034),(1434,30789479899153),(1435,8670983144970466771151),(1436,486432744248049696),(1437,819754099772031030),(1438,1040450275608510671),(1439,10551893412126692425745),(1440,10551893412126692392977),(1441,8486488679886492393677),(1442,1360178899908419598),(1443,102266863665302),(1444,10551929453568162258958),(1445,1121523315976560841),(1446,1842027227269890082),(1447,1121521666105204940),(1448,16617195862012337906097615151594356742),(1449,2028456387322359838346025126608914),(1450,468418345671458848),(1451,6973711533059362496566),(1452,2028466291749552967052931537059858),(1453,8117288054694580748433),(1454,3948040124922123780125),(1455,544757696257672149703024877713),(1456,1062978720112394410),(1457,1121521666105114777),(1458,127558852591655),(1459,100953866267494516076961806),(1460,127000640020519),(1462,175925820325920),(1463,123616354679158742481960994),(1464,127005875372078),(1465,851283145185796126),(1466,846779546498138282),(1467,175925820260384),(1468,128657893728352),(1469,8080583733670604152890),(1470,127005874331694),(1471,202317321011280),(1472,4026990624),(1473,129207784538314),(1474,11031603344631304355874),(1475,8634112177562647789606),(1476,103366643802269),(1477,8412557571358597644445),(1478,129207783759947),(1479,127558851551271),(1480,1540281106246066246),(1481,252563344724350999822212415494),(1482,837770698043064486),(1483,120960977551387),(1484,120960976511003),(1485,1441278886632980512),(1486,1058470171944542412),(1487,3813882063805303186184610490907454391804248095),(1488,1855536377958367264),(1489,12322785372643577421855),(1490,12986944727088460570656),(1491,6936818008622958862423),(1492,208922041884779),(1493,127558852821031),(1494,30225285546890752019488808),(1495,10551803340134145040398),(1496,13873608934620693921833),(1497,208914994782300),(1498,1058470171944599759),(1499,203424886317172),(1500,68916852234211894783967389),(1501,972895730301067417),(1502,837770147884556457),(1503,29319698112917294823981070),(1504,1378133375638200343),(1505,1058449279075868826),(1506,208915330326620),(1507,1026941125591105679),(1508,1508759207657734176),(1509,111838108835818465202454612),(1510,120960977551517),(1511,297137347494716231541116469282),(1512,129207382007965),(1513,1630361895557636173),(1514,130872972157180921396854798),(1515,102816552403098),(1516,3758489632),(1517,1558361475721682970),(1518,129205234262173),(1519,1058469622188785869),(1520,127558852821063),(1521,175929981100073),(1522,71946493676244855658828510660783128590),(1523,463920795304517711),(1524,65288746528717261354746001),(1525,2028436574840827119644608366379039),(1526,1062978719843696715),(1527,130306826453197),(1528,59485062437019639940397353020015870024),(1529,1657383493724545103),(1530,544988887400505424),(1531,114363101438023),(1532,1121523865060548665),(1533,981903480452669641),(1534,8117553800061971488970),(1535,17594266632206),(1536,1044962122311327951),(1537,8486479672687237652682),(1538,8670996655769617293516),(1539,936862535503691847),(1540,17044175241230),(1541,129207784538284),(1542,113813011087505),(1543,129206509420689),(1544,113811198918825),(1545,32040223946947669793529928),(1546,136123914096138964260731154650880610000902),(1547,1040449725382910150),(1548,127008023118031),(1549,9150625516333104226454),(1550,129206643695786),(1551,1842027226665984034),(1552,7674777867757506666632),(1553,28723388447),(1554,8043600154838469697559),(1555,113808983597131),(1556,381),(1557,1116994972370288697),(1558,129206576603278),(1559,129206576603281),(1560,1058460275534569670),(1561,86441553801713007995387935),(1562,8744747595017273712788),(1563,206716307046488),(1564,113813011087535),(1565,1035927981598785678),(1566,8412701705241055846598),(1567,125908511481958),(1568,981897980947316763),(1569,104576031409769848825667615),(1570,3652689537967054798854),(1572,1121523865061097589),(1573,321),(1574,1058470171944501402),(1575,1058470169796755610),(1576,206716307046456),(1577,123313975794438577060413468),(1578,120410886193306),(1580,202324166148144),(1581,202317320953873),(1583,8486511180284925698087),(1584,113260167282749),(1585,8265132240304329556001),(1586,12685099187),(1587,126458401571015),(1588,111834272372428192084607026),(1589,123709890822174),(1590,113259361722383),(1591,481917599077490714),(1592,12322888959833724805134),(1593,544984488548237329),(1594,409871001766641678),(1595,12617969311018801094687),(1596,15369764897),(1597,175925014822941),(1598,1504255607157899278),(1599,19949416053143706691321862),(1600,96768768688283),(1601,6936818044912748806298),(1602,117269494108169190139822114),(1603,98967590600734),(1604,1040455773099507878),(1605,12765628834750780792858),(1606,127004733890631),(1607,15772434607),(1608,9150566928848098377817),(1609,8265123232005697019962),(1610,12322906976431257542726),(1611,1932087675817869326),(1612,981903480452710550),(1613,78617229123606),(1614,1053968768856514614),(1615,1058470170803527855),(1616,15704367134),(1617,972895731106365592),(1618,14955417426364607916704153666395979791),(1619,102816149790865),(1620,7464540823129261119710281981100076),(1621,1026944424327389329),(1622,1585320401323024416),(1623,1657391190574424112),(1624,1657391190574424111),(1625,12064621012759039246370),(1626,481935193277063182),(1627,1035941169831927838),(1628,990912328639144093),(1629,119853277749278),(1630,1558295504687980573),(1631,1013423729169260689),(1632,117112015798416),(1633,1558298803491717194),(1634,11812593830),(1635,16443457747),(1636,1040455772025577647),(1637,927841582420713487),(1638,1121516168412782793),(1639,8670983144970063831185),(1640,66194370657973198062354454),(1641,1612347497450889254),(1642,8670996655768945770638),(1643,481935743771074586),(1644,103916131229846),(1645,851282596503937190),(1646,11812593819),(1647,1117019716348870822),(1648,1040433780853498025),(1649,1117021365884239977),(1650,1116991675178483832),(1651,1058472370632253582),(1652,67707889642654075285930006),(1653,13355924648408021327914),(1654,1058449279075877039),(1655,968375087236792473),(1656,12618117935304398225478),(1657,50583642497050),(1658,16644874357),(1659,1116991675178483829),(1660,124806650757288),(1661,8412557571359201657000),(1662,136351656124446),(1663,30225396254380090710122536),(1664,111613048217770),(1665,1693419988130259000),(1666,990912328102273181),(1667,1558295504688332826),(1668,68915671624569631903293594),(1669,842273747780321437),(1670,1116994974383554617),(1671,13873068562588792979486),(1672,16710893598),(1673,103366643761295),(1674,1360182748199043086),(1675,1040432130981970075),(1676,968374535332282392),(1677,15089887043596923052066),(1678,1441218405171912736),(1679,79168125919262),(1680,1117019716348993711),(1681,1040432681274720431),(1682,13960339627),(1683,9150625516330956480680),(1684,62476170260688123431504759353724174370),(1685,1058442131310518414),(1686,24181431311140196295327758),(1687,1058470169864003759),(1688,8486430115490425069607),(1689,981886983817388059),(1690,8265123242997524987979),(1691,1058472370632253615),(1692,963853886832238615),(1693,8633913996085943459883),(1694,990895282853224596),(1695,8634004010904221769771),(1696,936862535234707471),(1697,1558357077608030234),(1698,963870386016215063),(1699,747786514375157185341655736334),(1700,1035926881885814886),(1701,129204361732241),(1702,9150620988537844391975),(1703,100949106358957323512569887),(1704,11437373169657520111647),(1705,3367548648892260790728930442054176270729756678),(1706,103371644061222675134267414),(1707,175925887361056),(1708,53332488445984),(1709,15052930516600733884422),(1710,1008919572671488015),(1711,9664077854),(1712,1414224295265525786),(1713,1558296054712688666),(1714,7018560501356621665831275204960271),(1715,62870562861605474578579596),(1716,126454038577185),(1717,8744693534779314937998),(1718,4026794001),(1719,127005875372207),(1720,12483526717),(1722,32039965665507388009103366),(1723,1540340480075300951),(1724,15975362285431414972430),(1726,1711497066184605756),(1727,1116992772810154000),(1728,129758144454826),(1729,129207784399023),(1730,1896065476741087254),(1731,371),(1732,1585388571379499040),(1733,8633724794875492786192),(1734,8043744286519219970071),(1735,481935193746825247),(1736,12027736552154121953286),(1737,247617327739620402908436430882),(1738,8043618185727237677083),(1739,12618036865563303231567),(1740,129207784661167),(1741,66498779112442267255906444),(1742,747805852612901954708832616486),(1743,55315034689386229911437448),(1744,11437787517865735675935),(1745,369),(1746,7674566196924947480712),(1747,128656685768782),(1748,1117005969499996217),(1749,9150404814659709632569),(1750,6979977264),(1751,65289853400915678606860424),(1752,13651032017342168522807),(1753,13651612981694099316791),(1754,126455515504777),(1755,1053962166686457949),(1756,7969817691493806317718),(1757,936862535504150543),(1758,986403777450582091),(1759,29231370927457706375785904184748718557442733260832),(1760,13208350699117684908079),(1761,113648177682804466787369016),(1762,113648177664765879021682744),(1763,927843781712404495),(1764,1058459723429658766),(1765,8560329705974331482318),(1766,1925349),(1767,1058472919918108847),(1768,202317387923473),(1769,3758481440),(1770,9150566947541339070491),(1771,12322780866295170981919),(1772,810742502202146832),(1773,14020579451587936239676),(1774,56826155070416369027842188),(1775,911160442019496553499058372642),(1776,1058472371437617359),(1777,63777782030386),(1778,10551893420373029634070),(1779,111612242813070),(1780,1040450275608486038),(1781,129207784521915),(1782,57496048109911269118111202800784588822),(1783,7181402172),(1784,1585320401255989280),(1786,6936696433977169420381),(1787,1040455771018895529),(1788,53332488609824),(1789,166029410254886),(1790,74960300664086078895161366),(1791,2031713),(1792,129208052998319),(1793,1058472370632253585),(1794,1035927976699158551),(1796,102266863534119),(1797,56825306493165181198278796),(1798,12415533088),(1799,1585320401322639377),(1800,126450683093025),(1801,102814739865633),(1802,1504280895925338182),(1803,1585320401054588960),(1804,126458200187035),(1805,120410617757789),(1806,104580717400684026562592794),(1807,13355924651156800397354),(1808,95667175784480),(1809,335),(1810,71032804604059206840533146),(1811,53332421509152),(1812,1010265461218782103974638534688),(1813,123314307867360950118719554),(1814,104580717454789893985386522),(1815,52174349017582079009859655311515041832),(1816,856725237389638863758914142234),(1817,1193225992035504769351963476334033625973735442),(1818,123314123386405015691821122),(1819,15052993570294656000066),(1820,53331682918429),(1821,13208413751161735798863),(1822,463919145969901590),(1823,1116992769320517686),(1824,871584747920597216432744775712),(1825,1058448728514699406),(1826,11141234737),(1827,136349642858526),(1828,58830382293040),(1829,916146359718113035518801985586),(1830,15033630753),(1831,9150553435097082044446),(1832,12322906976431257542670),(1833,13577857593819712462878),(1834,1657453312712507422),(1835,12618036867212570648598),(1836,128657960435742),(1837,8121049148),(1838,2211030263823540322784191168659484),(1839,129758144340138),(1840,123159932805150),(1841,481918149437284378),(1842,1008927275360616481),(1843,83015275634714),(1844,842266599141793824),(1845,100065222246433),(1846,11677433888),(1847,981863889644036127),(1848,8043744299715104718898),(1850,202317387923503),(1851,9150593980134220038176),(1852,67797767440828522424378892325744795677),(1853,32438411829274),(1854,1053968769124950074),(1855,544988887064903712),(1856,8302025738900263403673),(1857,129206509420719),(1859,12765556771658043711519),(1860,12765556774406822780959),(1861,6577340466),(1862,12013289554),(1863,1072086299601811589398001868817),(1864,7859263322892843270280),(1865,13356496678137390432330),(1866,126454307012669),(1867,119856431841313),(1868,1693489814768648222),(1869,111834272426527461632000030),(1870,95667175751712),(1871,136349643374625),(1872,9150621011624904220705),(1873,1657368647431479341),(1874,30225580672271335360290833),(1875,1008908577555210272),(1877,15369207841),(1879,47834259308566),(1881,11409670193)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2501412 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcc45e9855b0e8d 0x18fc54085e9099a 0x21a42e88c1f00f6 0x8d4413823302ce) (w 0x14344084331916e 0x27442b0833113ea 0x209c38d85f5049e 0x1a3432e88b710f2)) (q (w 0x1ec17d8af10892 0xcc643488bf0ba2 0x21a419882471021 0x179c1ea8724848f) (w 0x2bbc39c43318bca 0x8c44e58e0e87ab 0x8a415a8bd8899b 0x12641dd80648453))) (q (q (w 0x199c4e488ff017a 0x20426e40659256 0x24ac38a80e913c2 0x13c45e483e0817b) (w 0xeee27784e90712 0xe243908d8909c9 0x37c0928d2d0ce2 0x100471c43bb8776)) (q (w 0x10b40508dec8a1b 0x100423383e2885b 0x9b44d545b79576 0x179e01883f484db) (w 0x2d3457882671701 0x6ac2c945f3983e 0x103c61841ab836e 0x32e454d8908836f)))) (q (q (q (w 0x17d625884af01ee 0x1b420d6c1f90359 0x199e4f08b8105a6 0x86469181ad05d1) (w 0x2ea417641ad8322 0x16ec1c481c109d6 0x242a392c5d11596 0x1f4c39cc7d70c06)) (q (w 0x2aa4243839b1306 0xe6e3e384b10fa2 0x18fc39e8731161d 0x12a43e887c70e9a) (w 0x10a3a3c4b10fae 0x88c10282198432 0x7ac0bb83671952 0x160458785b90382))) (q (q (w 0x1cf45408bf10e22 0x181c30283890ea6 0x242c3a3845f0c7e 0x1f3c3e9855b0b32) (w 0x12c43eb848708ba 0x1f543e88aa9075a 0x12c42b081b08c0f 0x1d341cd87c70c0e)) (q (w 0xe6e25487d10f8e 0x12c43e984870e71 0x10a436a84a68c0f 0x180c0f888370c9a) (w 0x13ec5a686dc894f 0x1ef413284a7017e 0x26143b287cf0f8a 0x1872253c5a30352))))) (q (q (q (q (w 0x13ec2ee88370db6 0x1ef4253863b0c72 0x1df430187cf0f8a 0x6a44c2876508be) (w 0x156447044a78b46 0x2a8421184750bf2 0x1d9430f84a70f96 0x25d422f89850eda)) (q (w 0x2aa41d684870c06 0x181c2ba85b30fa2 0x325223ac4b10fae 0x244431f834312e2) (w 0x2a043c1461d880a 0x396a30ec63f0c3a 0x131236ac7c305f6 0x156431383431c2a))) (q (q (w 0xe444b88a810eaa 0x2fa262c03d0c7e 0x1e5a313c5d109fe 0x189c3dc84c50c3a) (w 0x1f5c3e88aa9095e 0x154c2a8839b0962 0x1b521cdc4750faa 0x1f5c3e88aa90bea)) (q (w 0x11d43ea854d0962 0x396a1cdc39b0f96 0x1f5c1cd80910616 0x181c23a87d50962) (w 0x11d61228d228737 0x374a257ce231929 0xbe436544c58546 0x8dc09d89e88aa7)))) (q (q (q (w 0x10c111895c8beb 0x1f5417d8a6111ae 0x188418f85f08c0f 0x162c25387188c3b) (w 0x10f430e85990b46 0x4c42ab83f71956 0x173c2ed86070256 0x1db43be84f10c72)) (q (w 0x1e0450b87970d8a 0x180c31f85f508be 0x19043eb82fb1cb6 0x14e43e887cf0f8a) (w 0x129e3e187bb0736 0x181e278878113a9 0x14b236ac55b0ea9 0x5ec0c1816713e6))) (q (q (w 0x1efc11780510422 0x1d2c36a87d51b06 0x1a344cd87151346 0x1f4c2af87c71256) (w 0x1f2c1b288f517f6 0xc1c3dc8513159e 0x1ef4303830b0612 0xe6c3e887cf0f8a)) (q (w 0x60e27884a70f76 0x8bc296cca70085 0x181e2538a250446 0x8bc0c4c1890085) (w 0xc2c46b87398446 0x4ac0ab87b90e8f 0x162a3c1c6070faa 0x2f7441b82f30566)))))) (q (q (q (q (q (w 0x1df43dc85ef0be2 0x117c3bc86cf0ea6 0x1f143de86030d1a 0x32ac39c87d7087a) (w 0x181c3ea87830aae 0x129c3dd839b0fa2 0x1f52303c6410306 0x1ee418587471cb6)) (q (w 0xfdc2ab812b02ae 0x1f5c1cd81830c0e 0x34843e941838c82 0x3a3c3b980430b32) (w 0x1ef42b0868d0c06 0x28543e087cf0f8a 0x174409d87d7046e 0x235c1798bdd0faa))) (q (q (w 0x235c12082370276 0x60c3cb82370276 0x60e3dd84a70c82 0x90602389731681) (w 0xe6e29e846309b1 0x129e0fd831d1465 0x26e2303c0830bfd 0xb6227ac4f309ea)) (q (w 0x1ce612789ff040a 0x1b2a3a3c31d063e 0x11c422478385e6 0x11c44447b98f42) (w 0x2640c147bf8f6e 0x1f5e1a18a888f9f 0xbf617e824b05b5 0x18a3eec34d1889)))) (q (q (q (w 0x1f3c69c47e38906 0xd740178c388f9f 0x1b0c6c286748fcb 0xfd442a83430152) (w 0xb8444b80e51146 0x3e4079805d005e 0x19d606f87e51022 0x157c18a8c9f117d)) (q (w 0x88461c81770686 0x19d445e805d005e 0x33940fc82fe8ceb 0x19d46088b2f05da) (w 0x18fc54086d485ff 0x19d46c188be8ceb 0x157c45182ff1112 0x36f45654675917a))) (q (q (w 0x2a042ff8423151a 0x117c31f87650efa 0x366445f855b130a 0x91417682f30cea) (w 0x27e233ac55f117a 0x2a042dc8abf0c5e 0xbc236ac3910c7e 0xe441f246758cea)) (q (w 0x1edc09d88108fcb 0x33f46af8bd88fcf 0x16c40dd80dc8fdb 0xc7c52241bb837a) (w 0x1d4c2d183ff0be2 0x25f435b41bd88be 0xc8619082b3056e 0x2ffa1ffc6dd183e))))) (q (q (q (q (w 0xbc6cd45b180a2 0x1eca40dc0251956 0x25543fe48e18276 0x24263618e3091f7) (w 0x24963cd81370f2d 0x24940a5813b0f75 0x24960ec8b748297 0x10ac4a9c60313f1)) (q (w 0x3ac17d82da92bb 0x27941d9878c92db 0x13432886ed1362 0x24ac37983df07c6) (w 0x13f42ed878c930f 0x10b6074842c9397 0x38ba4eacb5907c1 0x287e0d1824f054a))) (q (q (w 0x2d72531c0571569 0x1c042734a9b8266 0x264c27244e7874e 0x4b24c9c3a71482) (w 0x4b64c986591302 0xb7c127820b077d 0x230e4618d14877f 0x245c524803f1605)) (q (w 0x6bc0da8d3d05e6 0x35c06e80930036 0x37ea0d7c13b0116 0x245e42e88a10392) (w 0x2e024c9c4ff19ad 0x121c3164a418552 0x8ec11c81749493 0x2a9e32e8d609543)))) (q (q (q (w 0x1b4255ac82f17b1 0x156c05c4abf849e 0x221444380b98c7e 0x2d662cc8cd295f3) (w 0x5dc0c889170085 0x17bc12b85ec922f 0x21946e0884084af 0x10243504b5d90ce)) (q (w 0x2dae27888fc8d43 0x2dd642f8abb10b1 0x31ba5d4cabb1089 0x1340944bc9849e) (w 0x304609987fa97f7 0x1392618c48711f9 0x30445474bfd97fa 0x19043ef84871096))) (q (q (w 0xc2c2108778951f 0x215441789748843 0x187c21087fa9823 0x1df454788551072) (w 0x121c3ef845f0eda 0x19142ee864c8843 0x396a547c2fb0c72 0x1b9c344855d0612)) (q (w 0x15dc54782550d56 0x2134235876113f2 0x1d943be8843102a 0x1db430f81a9130a) (w 0x25d4159860308be 0x11ae05080a7090e 0x2104344c2fb15e1 0x2f7c2118cb910a6))))))) (q (q (q (q (q (q (w 0x1b9e031878f08da 0x1b7438c8b4d0f01 0x11ac594846f084e 0x2b3c1d686e706d6) (w 0x12cc25f8ad300c6 0x213c4218815109a 0x1fec29c842101fa 0x187c0d4892b0e0e)) (q (w 0x25d4301845f0eda 0x397431c43ad890e 0x20ba235c603146e 0x121c30b8975075a) (w 0xeb43208854875b 0x12fe4df8b28875b 0x42c047827105d5 0x1b9e225842101ee))) (q (q (w 0x33424dfc4871821 0x2d3a547c0631a8a 0x23c08489bf0786 0x32e422586e7061a) (w 0x108407b884f1a0a 0x1f0409c8a8f16d6 0x3dc1d6884b090e 0xbcc72d408f8842)) (q (w 0xf0c4298139821a 0x145c3948855073e 0x213c47684b70972 0x23e047842101ee) (w 0x23f42788a971971 0x10841d6884b090e 0x23c1d6884b027e 0xeb409f884a811f)))) (q (q (q (w 0x1b9e06780708787 0x212c24383c315d9 0x23c42487fb075a 0x30c4425408f8ff6) (w 0x212c09f84f1075a 0x194a1e1c7fb075a 0x27a4570863903de 0xacc15b861905f6)) (q (w 0x21044218815109a 0x23f422f877d10aa 0xdbc24383ad1096 0x21544208b6d186e) (w 0x121c22f876d0d8a 0x117c390813f0ee2 0x1fec1d6884b090e 0x1c842a1408f811e))) (q (q (w 0x1f7c09887fa8ee3 0x2a3c0958da4951f 0x32ac2a88dae96d7 0x213c5b585518f3e) (w 0x2a3a5b5ca8f0256 0x1546427812b0aa2 0xd401383c30211 0x2dac547812b01ba)) (q (w 0xbb43c987808787 0x155c42a84f10206 0xa4013879f0c82 0xf0c2a8812b018e) (w 0x1e7a081cb6b151e 0x4ac08180db075a 0x6cc13a8b3a8207 0x146c51a80790222))))) (q (q (q (q (w 0x4ac42786411956 0x3443cf833b151e 0x25d442a40d18206 0x213c06883c396c6) (w 0x34608184870546 0x213c068803d0785 0x40c24382a3151e 0xf0e655855681a3)) (q (w 0xc4228dc035151d 0x424088827501e6 0x4ac3208519146a 0x7e41884551951e) (w 0x146c2a8879e8f27 0x38fa2a8c103018a 0x42432082f309e2 0x4ac013879f1c16))) (q (q (w 0x40c28d80c5151e 0x1c4655879e818b 0x4ac4278551018a 0x6cc03c40c58a36) (w 0x1e7c3208cab0596 0x9dc28d8103109e 0x4ac06280d50116 0x155a062ca8f01a2)) (q (w 0x190456780d1811e 0x4ac42780670f3e 0x19e0628017151e 0x214a081c2750595) (w 0x3acc2e48ccb0d4e 0x3374016802f1052 0xfdc20b8419186a 0x9de547812b00ea)))) (q (q (q (w 0x210413b806b01a1 0x19c00a80ff16ae 0x5c567812b0c82 0x19e4278a8f018a) (w 0x2b3c04580cf0785 0x1a452740d1802e 0x1a600b8acf007a 0x1a408880670211)) (q (w 0x4ac4278acf01a2 0x1e7c0628017151e 0x4dc3fd40679cd6 0x2f0a062c0670f82) (w 0x2782068ce4316ae 0xbec5c040ff81be 0xb2e42080c504ef 0x2760498de90139))) (q (q (w 0x173c2e88b3110a5 0x215441c85990ee6 0xf0e428855f0c82 0x17e42ff82631055) (w 0x13544f987330aba 0x39441f0807d001e 0x2d0459f823f028a 0x210c40a87a10f72)) (q (w 0x1bcc33c8845018a 0x146e4c287651256 0x3c26a882b0ec1 0x4941f183e100fa) (w 0x210c40a894d028a 0x1bcc33c8849018a 0x13564c287651256 0x70442082fb03f5)))))) (q (q (q (q (q (w 0x34ac2f085c9139a 0x15461c4839110a6 0xf7c68383430fc5 0xfc049811f0aa2) (w 0x214c1198a248aa3 0x37c4f980d102ce 0x154456689e11082 0xfc665804d1052)) (q (w 0x20e45d8883f09aa 0x146c320841910aa 0x210c40a884d07ee 0x15d41d687fb018a) (w 0x1b1442488450786 0x1bcc22f876d0ea6 0x2102068c92b0e2a 0xbcc17d84d5974e))) (q (q (w 0x23d441c878100c6 0x19042ab885509e2 0xf0c1d6884f02ae 0x101428d45519092) (w 0x154228dc8450f42 0x1fec424851b01a2 0x25d2068c3c30aea 0x20bc3d0885507d6)) (q (w 0x155c0aa81570c82 0x144c42283ad018a 0x2e641f043eb81a2 0x3143d087b9167e) (w 0x19e428988450ff6 0x10d465c451b8de6 0x20bc4ba82cb092a 0x2f442b0449590aa)))) (q (q (q (w 0x22c0dd865b1632 0x1904655841b092a 0x213c495851b02ae 0x34428983c3075a) (w 0x6ba068c3eb07ee 0x190411b8ab51c1a 0xeb43fd80c50aaa 0x2b3c20b87a10e9a)) (q (w 0x6be42780d10826 0x2bf442482f309a9 0x3a0427885130f02 0xfc4a6809d02aa) (w 0x21341b2835907e6 0x1fec0628843102a 0xf0c1d68c1900c6 0x6bc320883910aa))) (q (q (w 0x20bc32f409d81a2 0x2b3c2ab81550f82 0x215422f876d013a 0x6bc60c80630c82) (w 0xf0c1d6884f01a2 0x19c44eb8240813b 0x6be0e08eb281a3 0x6ee17d89e903f6)) (q (w 0x2682120c1a91b25 0x27fc3fe43c3808a 0x239431043eb9aa2 0x46c14444958556) (w 0x29c44fe411b8516 0x146e1df8c0889ab 0x15463f481331131 0x19340bc822b0421))))) (q (q (q (q (w 0x170a115c1190d0a 0x196e2108335109e 0x213c5a788ed137d 0xd0422584e68ce3) (w 0x16e2353c421109e 0x17444298c9d0726 0xd945a589b90dd2 0x214c4228843109a)) (q (w 0x211460286a70ac2 0x266c3a588ff076a 0x212447e8501109e 0x121c1d6884b15da) (w 0x31447f8401018a 0x1a9e1d6884b090e 0x1126213844913f1 0xdbc0d48d931cb5))) (q (q (w 0x213441c89750c3e 0x212c2438843102a 0x30144298855075a 0x21144278aed1092) (w 0x121c06288ff11fa 0x261447183ad1096 0x1a9c047436f8d4e 0x1e84201836e811f)) (q (w 0x19c4261808f02a6 0x121c06288ff0842 0x23e35383ad1096 0x2124047865b1751) (w 0x212c24380c515da 0x9c412c408f875a 0x212a1b7c2eb0216 0xeb606288451576)))) (q (q (q (w 0x2f52201cc8d0bfd 0x2c9445644218126 0x63c00c8ce08987 0x19c615583228cb7) (w 0x26f2353c4ff1ac5 0x10ac3658cf30c66 0x174405c479f849e 0x1f062ad895c8f73)) (q (w 0x15c406487e3916a 0x15dc31247e98ada 0x91414f85ff0546 0x24c5c8899f032a) (w 0x26dc21588b9097e 0x26143b2899711c6 0x5cc0b681711a92 0x20a60f581ce8aef))) (q (q (w 0x233c10780510819 0x1b5c34d86f71052 0x32bc48c83b70dba 0xb3c29c88730ac6) (w 0x15dc24584930f82 0x26243f48043045e 0x321c44e863f142e 0x26dc6a486411172)) (q (w 0x10360b6817302e2 0x341c1c48b610fc5 0x266c0fd89db0382 0x3ac17d8d490ae2) (w 0x5cc0b889b710c6 0x321c44e840d02da 0x5b40b886411172 0x396c45a440d82e6)))))))) (q (q (q (q (q (q (q (w 0x7ec0e085c50aef 0x15b443182fb01d6 0x22e4643889d0ae2 0x5cc0b681710c82) (w 0x654166829e8def 0x5b40b9847f0966 0x78409b8dfc832b 0x65404980af0fa2)) (q (w 0xcfc06480430872 0x5c43208c870ae2 0x1bdc206817302da 0xae43e841958ada) (w 0x2c5424384b30c4a 0x22d42ad8b0f0686 0x22e419f8599032a 0x1cec471840d0c82))) (q (q (w 0x5b40b88d49130a 0x4ec752419582e6 0x21cc41085630f62 0x8445c78ba2859b) (w 0xfdc16681dd00a2 0x259c021822f067e 0x8420eec56d0ade 0x15bc2b680511756)) (q (w 0xe242158d64859b 0xd0c108803f07e2 0x163c2c689b702ee 0x77416688831802) (w 0x265c4ed898912e2 0x8bc4c2899b0c7e 0x321c0ca89670086 0x5cc0b6856f0ada)))) (q (q (q (w 0x36aa0cac89d02e2 0x121c6a882a30c5a 0x15cc4c2871d0cae 0x5c40b9816d0ade) (w 0x5b460089b7109e 0x5dc0ca817102e6 0x7762b6856f0b1e 0x12cc64584f10aad)) (q (w 0xa34270811f02b2 0x266c1fb865713b6 0x227445a8c95130a 0x5b40b981710a56) (w 0x3ac4e742cd909e 0x15b4064886305f6 0xb32206c89d0ae2 0x19046d5840d1c46))) (q (q (w 0x5b40ee88830672 0x5dc427817102e6 0x15bc0ca87670b1e 0x15bc2b68be10ada) (w 0x24c40984e083bb 0x5b43208dab051a 0xb36427817102e6 0x5b40b986411b55)) (q (w 0x1ad4346433982e2 0x7743f2888289c3 0x77644e88b1187e 0x77445a840d0ecd) (w 0x1cec4b889f71162 0xb341a189850c7e 0xce42708d511122 0x65442786411172))))) (q (q (q (q (w 0x352467a8d0283bb 0x5b42b681730b1e 0x238c0bb856f02e2 0x19040ee88b9130a) (w 0x65640581950672 0x22e4155827710c5 0x96c67741dd8c82 0x2e0415182b90fa2)) (q (w 0x218c17d86411172 0x3242bb42cd82e6 0x15c446b822f0086 0x15b416686411172) (w 0x108c12289bc881b 0x144c07b8cb905d6 0x1034179830b0fde 0x5cc0b682cd19ee))) (q (q (w 0xb360ca864102e2 0xc2c0218b890fdd 0x28545c0822f05e6 0x77432083391172) (w 0x1b42166c2cd109e 0x3dc64380a913a6 0x2e04179830b0fde 0x65413f833903ba)) (q (w 0x5cc0b882cd136e 0xcfc21b41dd82da 0x10362898cb88673 0x255a270c339158d) (w 0xce420687ef045e 0x22d2295c195059a 0x14ac02180c91bde 0x1fbc18584e109e2)))) (q (q (q (w 0x15c42b68339081a 0x22e219cc2cd032a 0x333c44144e18c82 0x2d644fb88b50696) (w 0x5dc11b8dd909c2 0x235c151873b172a 0x259c6a48b81130a 0x213c0ca856f0ada)) (q (w 0x26dc43182fb03ba 0x5b40b98171059a 0x218c17d8e6d0672 0xfdc2ab41dd8672) (w 0xce675581dc859b 0x4ec6ec80350271 0x22d432088b9190e 0x77409580f517a2))) (q (q (w 0x144c0b9817102da 0x235a09cc1950672 0x2af20cac13918f2 0x31e20eec2ab091e) (w 0x31e46ac43398272 0x218c09c88a709ee 0x1f44154884e89c3 0x11dc25c825b0536)) (q (w 0x13c415184e90c5a 0x15cc19c8d5916da 0x1b140b988a70ade 0x4e4321886308be) (w 0x53401381ba8a57 0x213c12286cd0fa2 0x14ac06f86cb13f6 0xbec09c88a70c86)))))) (q (q (q (q (q (w 0x536270889d10c6 0x17442f9878b15c1 0x229c43988210ac6 0x220a0ddc2350272) (w 0x22d45ce81f7099e 0x2ddc27b889d0376 0x229c19e856d1ab2 0x24ac37988630272)) (q (w 0x26dc63c817302da 0x117c3628753029a 0x5c40b681391a92 0x8bc0ca414d82e6) (w 0x29242a441958086 0xa2419c86a10546 0x213c0bb824f0e36 0x15cc2b689670b1e))) (q (q (w 0x21cc410856f0ac6 0x22e4495896f029a 0x2bc430585011cb6 0x22d46f7868d0d6a) (w 0x229c43182fb1b9a 0x218c17d81950272 0x8d42f98e2a829b 0x392455d8cad17e6)) (q (w 0x229c43988210ac6 0x65622f87530272 0x2f642f681a91699 0x158c0dd8ae111ae) (w 0x1d4c3c588731042 0x4e445385d108be 0x111c2038dbe8377 0x23f42a389070612)))) (q (q (q (w 0x1e2c0dd8def14da 0x17440ca8883187e 0x117443988210ac6 0x321c611896f0672) (w 0x229c0b8817302da 0x1df43a986c50272 0x15b406488b508be 0x7de30b814d0ae2)) (q (w 0x220c61f81bb1789 0x1df40fb88b9032a 0x321c611845f12de 0x15c42b680c9116a) (w 0x229c0b8817302da 0x32619c814d0272 0x121c316892d1171 0x229c2b7857311fa))) (q (q (w 0xce46e982a30272 0x9020cac0c90086 0x18d473a85ed0812 0x229c43988210ac6) (w 0x374c530822f0272 0x10c22f87530672 0x3742064c1950192 0x134c3f741958816)) (q (w 0x13c427b8509113a 0x53409c88a7067e 0x1a84706414d8192 0x50424489070c5a) (w 0x2724362877d090e 0x158c2b9845f11fa 0x229c43988210ade 0x5c406489b70272))))) (q (q (q (q (w 0x31e40a6816d02e6 0x8c41e140c98272 0x18fc116898c8273 0x50601f80590f36) (w 0x2bfa0a6c0590341 0x2414158806516de 0x2cd43468a610452 0x1fdc3ff8809007e)) (q (w 0x34643cd814f045a 0x19602e80430126 0x994108817b1369 0x28a446b81e91312) (w 0x2cc0a080b70c7e 0xfc406892d00ca 0x8b43fb880904fe 0x1e6c0a7805d0086))) (q (q (w 0x9c62a843a80cb 0x5dc266416d8056 0x38942758ac509e2 0x9c01f8a23162a) (w 0x1e6c1ae814f0a72 0x11dc021802b1306 0x32402e806502da 0x5dc2cb865482e3)) (q (w 0x15820b9ca6f1802 0x260c1fb817302e2 0x8b4032816d0056 0xfc02e80430f36) (w 0x15ec2e785ec80cb 0x203c239821116c2 0x7243a989971312 0x50422f89850c7e)))) (q (q (q (w 0x10c014802b045a 0xfc02c805d0f36 0x200c40684230126 0x37ec2bd8e548283) (w 0x11cc673880f0392 0x18fc3a989971312 0x10c116845f130a 0x200c40684230126)) (q (w 0x5b63cd87fd0282 0x5c661c83a70875 0x5b20b9c5b50875 0x265c239834302e2) (w 0x24c2118803130a 0x11cc1a1895102e6 0x108c4018985132e 0x165c4fa416d8126))) (q (q (w 0xfdc48d844f0c5a 0x11cc24383431436 0x203c4c2899708de 0x32440184231c06) (w 0xfcc511843682e3 0x26144cb84730686 0x2044162817100ca 0x108c0498807125a)) (q (w 0x5040b641719006 0x2cc0b987fd02e2 0xfdc1178dac8283 0x25e20b6c04313c6) (w 0xc44c283f5132e 0x3720b8c05d13d6 0xa4c639801b0256 0x11443cd8811031e))))))) (q (q (q (q (q (q (w 0x1d3420b86410b26 0x278c2cb83f70826 0x11cc243834302da 0x5c44c2899708de) (w 0x108c40181410166 0x1920a0c0c90126 0x11cc1a183f500b2 0x10ec1d38985132e)) (q (w 0x108c0498141100e 0x391c5ec41419006 0x105c0a58d5f0c82 0x504057847b13c6) (w 0xfd41d484e282db 0x5c41fb8a1a82e3 0x24140b8417380b2 0x201c23d817300ca))) (q (q (w 0x30e2032c14102da 0x8bc02c80431bce 0x11ec03282231abe 0x246c1f740658282) (w 0x4b40d0414180b2 0x24c58a894d0192 0xfc0328c0d08ee 0x194049894c82db)) (q (w 0x4240a34171807e 0x7c0b881738256 0x11342288c0d004e 0x1144a6416d82da) (w 0x5b60b683f482e3 0x2a1c0bdc0eb1571 0xc9a0ddc7ab0f46 0x1b1452882070562)))) (q (q (q (w 0x8a405e87110096 0x1ed42ad894d08be 0x1ecc1d383a90f56 0xe243d787a50f2e) (w 0x11433b41f782e2 0xbc40dd4229845a 0xec0bb82950452 0x7dc1d38031005e)) (q (w 0x5b40a583890846 0x6ee0498065015e 0x1e8c0bdc17b11b1 0x1eac46b82f305ce) (w 0x56c228874c83ef 0x34cc2788b33021e 0x32421184dd09ae 0x1041ea410f95b6))) (q (q (w 0xc9c0938123056a 0xbdc34686cf123a 0x207444d87cb10ba 0xbcc173810f10de) (w 0x52c46b410f8296 0x7dc1f98025021e 0x8741118221052a 0x10c1d38031005e)) (q (w 0xe24057814b0376 0x24c211806502da 0x374a087c16d0056 0x88420b80431c9a) (w 0xa4c15180af07e6 0x5b4018810f00b2 0x18b42cb81e28377 0x1d942ff8a031bfe))))) (q (q (q (q (w 0x91422f89850ea6 0x88401d82990086 0x113c1fb84770846 0x22a42cc8b8683ef) (w 0x2c7c3168dff115a 0x13dc42f421d82ee 0x1c3c48b817b09ae 0x78c3af87531346)) (q (w 0x3004021859705e2 0x7dc14a821d13d6 0xfdc23b84230126 0x10547268561089e) (w 0x1941f984171236 0x1640dd8389015e 0xc41d483a7021e 0x43e064816d005e))) (q (q (w 0x5b6013801f02e5 0x5ce012802f0211 0x43c21d415582aa 0x506064814082f7) (w 0x5ec21b844d127d 0x2e5c091410f821e 0xe720bdc3a70126 0x2474064817b0b86)) (q (w 0xcdc22684730e12 0x108c0498063086e 0x43c23d834300ca 0x5ee0a98b5a80cb) (w 0x6ee20b81590aad 0x43c23d80650875 0x1146bf8bd880cb 0x1ed2087c417045e)))) (q (q (q (w 0x78e3d087b31b82 0xfd20fbc0650169 0x389a10ec3a91936 0x20141d483ed07ee) (w 0x24c0d0821d100e 0x11ec60781f708f6 0x5a4510421d83ee 0x157c2e48ac50326)) (q (w 0x269c7418029178e 0x3245578a67074a 0x7dc23d8065043a 0x241468f8a24843b) (w 0x1eda114c80f100e 0x2d642cb89f91892 0x4e43da81e30ab6 0x78e0c089850e76))) (q (q (w 0x1a3435a81811316 0x22a409e8170845b 0x2ac44a6413d8f66 0x8a409e822d018a) (w 0x50461c804314f2 0x11dc03284230126 0x7dc2b0843508f6 0x204209ec3a7043a)) (q (w 0x165c30c82a30c5a 0x10c0c08dc1051a 0x2b041c483f500ba 0x108c6638a0113f2) (w 0x1a3435a8805101e 0x24c40689850e76 0x8740fb847b08ee 0x201c03287fb027a)))))) (q (q (q (q (q (w 0xfdc4fa880e8283 0x305c2b0858d0b2e 0x8740fb847b0282 0x5c669989e08283) (w 0x6664a28a790331 0x5ec0cc876902e1 0x288c02c83f5005e 0x19404980b113c6)) (q (w 0x114410e85610282 0x11dc23d8b15089a 0x1da20b8c13d03ee 0x8820ccc12b02e6) (w 0x8a602e821d8bce 0x8b6543817b1505 0x4240b9801f07e9 0x13641df8c928463))) (q (q (w 0x8c469985510252 0x8b6116812b018a 0x1c5411680270975 0x8a4021892b0cf2) (w 0x50421180930162 0x11ec58a844d08a2 0x7dc0b8813d08ee 0xc45eb417180ca)) (q (w 0xfc1fa89e101be 0x11340b88e65129a 0x1940498b1508a2 0x7dc09e847b08ee) (w 0x43c4a6413d8282 0x43e20b80430fda 0xfd20a0ccfd1ba5 0x43c0b6814702aa)))) (q (q (q (w 0x105c3a6854f08a2 0x11ec049864113c6 0x194058813d03ee 0x6c461d410f8192) (w 0x30e401885610c82 0x4f40878e8300ba 0x19603281f708f6 0x2452087cbbd0485)) (q (w 0x4f60648479095a 0x11f20b8c0f509dd 0x135413e41f780ca 0x8a606480430ac2) (w 0x8b619d85170871 0x2452118c0c90681 0x32447642418192 0x9f6064874c8487))) (q (q (w 0x2442149c0c91551 0x32456942958192 0x5d6064817485cf 0x1d7219cc0c9169d) (w 0x324380433d8192 0xd060648c3c867f 0x1cfa1e1c0c91225 0x32441a44158192)) (q (w 0x113e0648caa8877 0x33ea23bc0c91301 0x32468444798192 0x13360648aa28977) (w 0x1962267c0c90e51 0x32456744d38192 0xb2606482c889ab 0x2ee2270c0c915c5))))) (q (q (q (q (w 0x3243a7452b8192 0x30606480c08aa3 0x246a2b1c0c915a9 0x3244d3456d8192) (w 0x15c60648b8a8adf 0x33522b9c0c91471 0x32447a45778192 0x170e064881a8af7)) (q (w 0x4b2273c0c909cd 0x324550412d8192 0x1a606480688bcf 0x41a064c0c9153d) (w 0x368417546198112 0xf8a312c2f30636 0x357c192465593aa 0x19de13781a08cb3))) (q (q (w 0x355a366c28517b1 0x7040e4885712fe 0x1b1409280df0b7e 0x1a9434e874b0cf2) (w 0x1a7e197832b0d3e 0x215c73480df17fd 0x1a7c10781c1128e 0x21b40548aac8d3f)) (q (w 0x2cf40328de88d4b 0x29da380c3390def 0x375a38ec32d065e 0xcac74347299c46) (w 0xca4394473f865a 0x1d3643587298656 0x1d3e196832f12a5 0x1d76196832b1985)))) (q (q (q (w 0x1d9e19783290d81 0x1e9631f8a811595 0x1d6a3a7c74f10f1 0x12e425887c51c9a) (w 0x1a943b388750dee 0x1ca44cb873b10d6 0x1ffc22f86c5130a 0x1dfa258c74f105a)) (q (w 0x361c38e46a583d2 0xcb41948cf08e3b 0x1c7638e88568eb7 0x37c26e80f910dd) (w 0x1d9e196832b1066 0xcac3b387a510ed 0x12c44958715065e 0x1c74196832f1d1a))) (q (q (w 0x6de0db82928963 0x1d7427b870f0ee1 0xcb41978e8a8e3b 0x215a3b3c2450ebb) (w 0x2f6416982a30032 0x21c43ff813f11ae 0x1cec2c281770eba 0xcbc2588843130a)) (q (w 0x20b23b8c8750652 0x1dc41118209043e 0x16140bb892d10f2 0x25344f0873b007e) (w 0x4fc1978329130a 0x24c43a88710ffe 0x91439d89388ee3 0x21d43b8875d130a))))))))) (q (q (q (q (q (q (q (q (w 0x12c4421832f0652 0x1ffc56d873e865f 0x2adc262829c8e7f 0x1ffc09f803f14ce) (w 0xa76258884310e2 0xa7409282d31735 0x1a3433c82450d9e 0x1ffc09f8c230eba)) (q (w 0xcbc43884b11086 0x2a2a14ec73f10de 0xa74049806501fe 0x21bc43887ff027e) (w 0x1cfc437856f0e7e 0x3fe3ff874d10ae 0x260a14ec7290ffd 0x3154262c6f7067a))) (q (q (w 0x21ac07c83a509d6 0x3fe07f832f053a 0x21ba14ec7f90ded 0xcb419580ff1582) (w 0xca475740ff90e2 0x1c74437432d865a 0x121c4f1834107ee 0xcb443686f706ba)) (q (w 0xcbc438809300ca 0x4fc117869e8683 0xf0c01f88710ffe 0x21e234fc32f10ee) (w 0x9143e2875b11f2 0x24ac3ae809b0e0e 0xd0434f886d065a 0x12c442187ff10e2)))) (q (q (q (w 0x3fe3ff874d01fe 0x388c19583291189 0x1d9c4d5432990e2 0x210c19780ff105a) (w 0xfc01d432b8962 0x24c196812710da 0x2474194886b0656 0x3fc41681910d1a)) (q (w 0x12c442187ff027e 0x90201dc32f10e2 0x3fe1ae86f70952 0xee01d86410e9d) (w 0x25e01d8095012d 0x1f4007836b06a9 0x14456b89d9177e 0x2f62007c03b0802))) (q (q (w 0x1202120c2370276 0x15fc2ff83430846 0xcae28985568653 0xcb621a845309d1) (w 0xcbe21a844f0aad 0x34c21a0c4350461 0x1134266435593be 0xddc23744818a3a)) (q (w 0x13365af86148963 0x14760a788df1c1d 0x24f230acda91ba5 0x8440ae86cd109a) (w 0x2624346894100a2 0x8bc67e803b0c7e 0x191234fc6151ba6 0x1a1238ec03b009e))))) (q (q (q (q (w 0x24c1e146858076 0x2e4a39fc0630e53 0x3abc24680e90016 0x10ac25f894d13c2) (w 0xda430f474d8076 0x2b222cfc59f0afe 0x2794369474f8586 0x124c2458ac309ae)) (q (w 0x208a369c03b0856 0x19b60ae81630cda 0x14ec27a8369095d 0xec5a9453b8076) (w 0xa2c4ce81228eb7 0x164149837c8ebb 0xdf61fa83ed08fa 0x1d9e37b84b90361))) (q (q (w 0x24923b8ce231745 0x784039477f861e 0x2bdc1ed88fe80e7 0xf340c2864e8f4b) (w 0xec0548b2d051e 0x26409b8994879b 0x15644fe47b18552 0x1bcc32a47c18686)) (q (w 0x1d23e2c3f71256 0x105c060807700d2 0x1de01d8a5080d3 0xa38fc03b0e3d) (w 0xec32740038076 0x194601d86508c9f 0xcca36bc03b0dad 0xec36d43338076)))) (q (q (q (w 0x1f4601d89b88db7 0x1a2a36ec03b0db9 0xec322468b8076 0x192601d86488c8b) (w 0x2e7a3f1c03b1389 0xec38c47e58076 0x1fa601d897c8e33 0x27ca3f6c03b106d)) (q (w 0xec3bd47ef8076 0x1fe601d883c8ef7 0x28623ffc03b18fd 0xec694480b8076) (w 0x208601d8d529037 0xd1a416c03b15c1 0xec41843478076 0x1bf601d86fc9063))) (q (q (w 0x3c2281c03b0a05 0xec65240f18076 0x3b601d80ec906b 0x24f241bc03b1bbd) (w 0xec24c48398076 0x20f601d8afc8933 0x38ca421c03b17c9 0xec60a484f8076)) (q (w 0x1601d800490af 0x2592431c03b17d5 0xec4d4486b8076 0x21be01d8e3490db) (w 0x1992438c03b1c6d 0xec35046658076 0x21ce01d8e288d43 0x3a9243ac03b1cf1)))))) (q (q (q (q (q (w 0xec38d48778076 0x183601d860c8e37 0xf521c2c03b0709 0xec39b43d58076) (w 0xcc601d83308e6f 0x364a415c03b1055 0xec27a48798076 0xffe01d83fe89eb)) (q (w 0x261a190c03b0641 0xec23548838076 0xee01d822a88d7 0x83a115c16f0efd) (w 0x268c092832505aa 0x24ac34686790d9e 0x224611188d68eff 0x22766b88e6d19ba))) (q (q (w 0x50c20b80c100e9 0x22740958769028e 0x1da2010c0270042 0x35c453040c19cb2) (w 0x22761ce805d0086 0x10ea453c0e103f5 0x8444e88b1874e 0x22760328a7e8043)) (q (w 0xe9c45ac05d0875 0xdf245cc02101ea 0xe9c273833506ae 0xe9c62a889d06fb) (w 0xe9c62a44e781ea 0x233e01080f5113b 0x56c14d8c650219 0x158460087670706)))) (q (q (q (w 0x112c5e8827d00ca 0x260c1be8059003e 0x233c54c86f7098a 0x8407a88b909ce) (w 0xbcc710401f874e 0x164014814d05da 0xe9c2da843b025a 0x3e445a801f01f2)) (q (w 0x230400fc3a7003e 0x8602e83a71532 0x235c19182371afd 0x10ea032c68d0d9e) (w 0x8602e83a70042 0x3e43b48d7111ad 0x56e66e822301ea 0x3a446a2882f04d1))) (q (q (w 0x13946b88147126a 0x134c13e85550036 0x2a140ad8cbf0c82 0xe9c02e83f11196) (w 0x3e407a802d01be 0x6e010801f016a 0x8605489990d85 0x112c22881b91d21)) (q (w 0x1f7c54d884a82b7 0x10ea0dcc8531082 0x6e1d3805d0036 0x1e82134cc7b0fb1) (w 0x78a1bec84b1c1e 0x201c45482a31412 0xdf40218e0f1d3a 0x22fa0f1c92b12de))))) (q (q (q (q (w 0xdf642988671a3a 0x2274096814d1161 0x11dc552889c825b 0xe0e1d389c109a6) (w 0x268c0f187851185 0x16401f80430d1a 0x15bc1c1812d1162 0x4b600f801b0abe)) (q (w 0x4b20f1cd710f01 0xe9c27584f1098a 0x31541d384ef0846 0x157c2b7412d874e) (w 0x201c71c87d88707 0x1bb42e983928877 0x2104328862b0e22 0x205464e88531a76))) (q (q (w 0x266c3a580a90142 0x210417c82dc8727 0x3d406f8d3b0fbe 0x4b407c868d0cba) (w 0x6c0218383003e 0x166c6ad831485bb 0x205c5ae81810ca2 0x1fca225cbc910ca)) (q (w 0x27c22588670aa6 0x494003839305ba 0x26144f086790e76 0x37c26383d11256) (w 0xe0c00d804301ea 0xb7600f812d01f2 0x1fec4078bc90ff9 0x11de70c812c8727)))) (q (q (q (w 0x6042258251051d 0x302443288670096 0x1cec34686b50a36 0xbf401d44c5930a) (w 0x22cc43387f3044e 0x4642258d47104a 0x1174262809f014a 0x268c32e873b08ee)) (q (w 0xb74062868d130a 0x7c1e883830726 0x3d406f801b0086 0x217a01dc12d01f2) (w 0x1f843d18133082e 0x37c60483bf008a 0x10c07a83f101f2 0x18c06280a90036))) (q (q (w 0x9c1d3803b1532 0x1ff2099c01f025a 0x31409987d90aa6 0x4b407c80f501be) (w 0x25ac4034133803e 0x361c2ff8423166e 0x17242ac85cf0ae6 0x2f24127880f0ade)) (q (w 0xb406f801b0086 0x1fec09983f107ee 0x1f6401383a7003e 0x4b407c87fd01ea) (w 0x1f7c73d8840844f 0x278216ec0431a76 0x6c16e82fd8152 0x4cc07c80f501be))))))) (q (q (q (q (q (q (w 0xec54c8063044e 0x7c0968027074e 0x217c127831685bb 0x2cdc27885290fd6) (w 0x2a40108423121e 0xd0c07c80f501be 0x4cc1f883f707ea 0x15cc54c8063044e)) (q (w 0xe9c16e802d0b92 0x8601d812d004e 0xee20b8ab117fd 0x210401d896b1095) (w 0x17242e780210fbe 0xfdc099822705ba 0x3d401380f907e2 0x6c09680df005a))) (q (q (w 0x1ffa00dc3a7003e 0xe4467585b903d6 0x334c39e863e803f 0xd9c1da83768043) (w 0x188c2fb828a8077 0x5dc18a412d8556 0x89e09588d68267 0x1932145cd5f11f5)) (q (w 0x235c5ec8309056e 0xb7622f86c5107e 0x20d218bcd551005 0xe0e72b834b1276) (w 0x323c2ac84650441 0xa0c4f0439383be 0x22470543bf93f6 0x1914326444b8bce)))) (q (q (q (w 0x11de09f87fc88cb 0x33ca262c2c501ad 0x10041dd44e789e2 0x13be2e887048777) (w 0x2d229ec53d19e5 0x2244a480d30966 0xd2c64b892a816b 0x154e0ef8d8081a7)) (q (w 0x2f3a2aac0af1c8d 0x385c132857386e2 0x1b143908325064e 0x15e62bc85fa8b6b) (w 0x19c2136c26d1349 0x20aa2dcc9d112c2 0x174e4a68acd009a 0x17c42f781f10b69))) (q (q (w 0x25604a864e83e3 0x188e026834f07c9 0x2c1b4864509e9 0x3a426883df07c2) (w 0x2b632480ac8c57 0x10a382c4f7017d 0x20e434647858b62 0x227611c81a0905f)) (q (w 0x42400a808902e9 0x15c0958cdd020a 0x22c63b481a1006a 0x36b4379859716cd) (w 0x60c3e648b59256 0x1e0427f80909173 0x1b8632486e09183 0x230e28d8dc71811))))) (q (q (q (q (w 0x1bcc31c8ba31b4d 0x24ac3018e610efa 0x10c72f878108be 0x12141a18057145a) (w 0xf1c1de84150e4e 0x1bc03c83f70822 0x5425b8243007a 0x1bf43428c08807b)) (q (w 0x70c0bc817f0c9a 0x1a344d1820f0422 0xf0c09e86f6882b 0x1c9e1ad8230827b) (w 0x1a32267c3a1099d 0x233e455885f1af2 0x217a46fce111151 0x6cc2b1447788ee))) (q (q (w 0x1da20d9c21f0442 0x105402148e5979a 0x2afc5318267063e 0x45408981c10c76) (w 0x117c4fd89f10efa 0x229440382fb049e 0x68423b8769103e 0x17c41a1838684cf)) (q (w 0x1e401f822307c6 0x2d9446f438780e2 0x1a344d189a10422 0xfc4e18032882b) (w 0x1da401a822f082a 0xbcc22540338342 0x298c0e08a2d05b2 0xdfc1ba80330086)))) (q (q (q (w 0x1bcc32e8401070e 0x117c495868d0ea6 0x11dc095824f04ce 0x393400b8769006a) (w 0x10a019c5110342 0x88c2e48dff119e 0x7cc0fe803f00ae 0x5d4162807100f2)) (q (w 0x367c5f480db12b6 0x4ac01980c5015e 0xd428b824309e2 0x684726833f002e) (w 0x1da407a88e50036 0x43404487928067 0x11f20f9c03502f6 0x1bc1ba81f309be))) (q (q (w 0x90c118801700e2 0xd401583a10a2a 0x6843b48e4d0256 0xce3b4803301ea) (w 0x2acc0218c6d0451 0xc442c680af147e 0xdfc1ba895b0f26 0x113c044841f021a)) (q (w 0xef401880250056 0x2b1c275843502aa 0x3d42b084b30aae 0x6c2898bd10256) (w 0x114456340258066 0x52c01a810916be 0x4ac28980f5004a 0xcbc27240258066)))))) (q (q (q (q (q (w 0x3043c083ab09e2 0x190404881311022 0x50c25981470256 0xcc0128d7100df) (w 0xce24386f6804b 0x1c403a81b50039 0x30617d8780803b 0x1ff20aac22f0f91)) (q (w 0xbcc06f86cb026e 0x328c22880fb0212 0x50c012812b018a 0x3a7c72d880e836b) (w 0xbcc37c85cb026e 0x4ac22880fb186a 0xb4012802f0286 0x1ff417d815483fb))) (q (q (w 0x55602181371c8e 0xb40fe8b0113d6 0xc443c9803683fb 0x7f4086810904f2) (w 0xde0a180350256 0x6d401b805702a9 0x60c28c8641006a 0xa4c227841b0286)) (q (w 0x1dc444340378832 0x21646e38cb482ab 0x6d606f8e6312f6 0x10c0da8155101d) (w 0x120c1a1836113d6 0x22c07d82f3015e 0x55601285190256 0x35c06a80150205)))) (q (q (q (w 0x1b2c46187fc81ab 0x1ac13a80b48207 0x5ec0438cdd0622 0x21e22785190116) (w 0x24c04381030085 0x17240aa80c501aa 0xbcc06f8027005a 0x170c07d817b186a)) (q (w 0x4ac28c86410116 0x113c20d83f7004a 0xde01b84190526 0x1ff2043cadd0d95) (w 0x31404387e10262 0x9401b8d710a96 0x33042598c98806f 0x1b2c18d8abe810f))) (q (q (w 0x3ac0438093016b 0x9474b813b0f46 0xa2a06ac0370296 0x40e3208cfd1896) (w 0x35613f803701aa 0x35406280af1931 0xdc0a584b31982 0xcec21c4037804a)) (q (w 0x10e419d841c81ab 0x393425c864282ab 0x7f61e3841c836b 0x7cc01480c30209) (w 0x10741e28c1d02f6 0x39340958b310df2 0x7f40d08769006a 0x11fa0fec03706ea))))) (q (q (q (q (w 0x6d41ba81fd02aa 0x14ba0aac037004a 0x14cc1fb8155095e 0xd0c01b8511004a) (w 0x90c06a848482ab 0x88c08240d59c9a 0xaac17980270f92 0x31c06280fb0212)) (q (w 0x4ac06a80cd015e 0x23440aa8769004a 0x90c1e4833d0972 0x2d2063c0371c9a) (w 0x11f4049844d08ae 0x2c52066c12b0906 0x3560aa80c7004a 0xd406a808b0199))) (q (q (w 0x31423b81a10ed2 0x39340aa80c71776 0x2c845984037806e 0x150c436859b06d2) (w 0x1cec2e78ca10bb6 0x24ac4c2807b12de 0x37fc65d86171012 0x10f405b845d027e)) (q (w 0x31e72686f711be 0x1b2c03380af0989 0x1da4045812b05f6 0x27da033ce4d01d6) (w 0x1c340bb84a306d2 0x98c0e08c1f042e 0xc7c4fd81fb148a 0x187402d8223063a)))) (q (q (q (w 0x3a8446a80430be2 0x1db439d806711a2 0x3ac22f89850ea6 0x31c40f88a5100e) (w 0x90c21e86f711be 0x14cc05b84110ada 0x117472681a108ee 0x19e01b83f7004a)) (q (w 0x27d40e08b610f69 0x1edc075859903f6 0xfdc09d87a30f66 0x30d425986f71d2e) (w 0xbcc3208173081e 0x4ac20984d501f6 0x52c0a3827d0116 0x940338037082e))) (q (q (w 0x203448c8810818f 0x1bdc1fb80c71abe 0x105c0a586410966 0x7da01bc067006e) (w 0x1354033ca9306ae 0x51c25980c78aae 0x336095814b0342 0x135406ac1310121)) (q (w 0x4ac2ab806718d6 0x5341f84155806e 0x24ac38a8b230712 0xa8c67789b2836b) (w 0x7f602d804283ef 0x7dc3e487751d66 0x27ec0fd82450382 0x21aa10bc45f0d8a)))))))) (q (q (q (q (q (q (w 0x29ac1db836d088a 0xc7418d85f10bda 0x1841e888d5042e 0x6d4452845f0ea6) (w 0x2344066813f01d6 0x32ec06041b591be 0x11dc01b81b5100e 0x55446880250a66)) (q (w 0x12b401c823082ab 0x55401b80cd096e 0xe414980c682ab 0x3340aa8e4d0286) (w 0x25d2063c0370256 0x164424d40cd8572 0x155c6e28dc309e2 0x1db406684870176))) (q (q (w 0x180c4cd845f135e 0x60c2c480250256 0x3a7c0638e4d006e 0x155c21f8b308177) (w 0x2ec2af80cd090e 0x4ac72681831d3e 0xac6b540bb806e 0x155c59888cd1816)) (q (w 0x15e02b804282ab 0xd403c82231a8e 0x268c0aa8da5007e 0x362c1f241558d1a) (w 0x11c32541b5847e 0x10a0dac1b50f7e 0x233464783891bae 0x3a5c3ab8103036a)))) (q (q (q (w 0x26bc57480af02aa 0x266c1a1837b0de6 0xcd428f8b151256 0x155c27884e108a6) (w 0xdc012812b0966 0x40e2af80bb018e 0x1cba0aac6031635 0x117c3be81550b9e)) (q (w 0x6d6081847711a2 0x202c29181f70c41 0x10a4122824b05a2 0x176470f86d50bf6) (w 0x14bc3c8855b0bae 0x180c4cd8a550e96 0x1df40aa81b511a2 0x237c22f876d11a2))) (q (q (w 0x9429980c70a22 0x2ee05d810308ee 0x10a063c6530db9 0x88c2f3803f1342) (w 0x224061807900e2 0x9c03a4103806a 0xd407d817b0f26 0x2bc08180c4836b)) (q (w 0x9c0f941038256 0x7de01a807900e2 0xd8408481030905 0x12e446f814d004e) (w 0x1da40fb8017006a 0x2ec32081a11c9a 0x6d2081c12b006e 0x65c0618221047a))))) (q (q (q (q (w 0xb41b08bbb0906 0x40c03a81f3153a 0x940fb8015002e 0x1da401a8e4d0972) (w 0xdc05d86410342 0x32c2d740758256 0x8c4240801508aa 0x168426580391842)) (q (w 0x6843b4802500ea 0xdc3208e4d0972 0x31aa03ac0bb0256 0x35463540bb8262) (w 0x4ac2ab872b0af6 0x32e03a8037004a 0x2d1a081c78111a1 0x2eec162827306f2))) (q (q (w 0x85e0628197815e 0x13c423b81030d96 0xbec29980eb0196 0x40e065802508ee) (w 0x21b41c483691189 0x176c37986090b92 0x148c3c481c10b9e 0x93c4f8807b1256)) (q (w 0x14bc10b82fb0f02 0x201c3c088d10d7a 0x2dc17d81031012 0x13c4288853308ee) (w 0x1d422e80250dee 0x9d40da40758196 0x10e404580d701f6 0x9409580af08fe)))) (q (q (q (w 0x32c0d08769006e 0x37c3c140d780ea 0x7da081c10901f6 0x22c21c847f0186) (w 0x6843b480370256 0x40c01280750196 0x9409580d7018a 0x6843b4803508ee)) (q (w 0x1b9a012c0750196 0x4ac6318111004e 0x30203ac1a10ed2 0x11dc01b807509e2) (w 0x1da401a84b911a2 0x1d601284b30342 0x1e1a061c4f1146d 0x266c4d780c303e6))) (q (q (w 0x30e0d087690256 0x12dc1188037004e 0x12cc25c88d1095a 0x35e03a82f3004a) (w 0x40e2e78c2902a9 0x1da401a8199079d 0x40406141558342 0x1c4067810302aa)) (q (w 0xd403a82f301ae 0x68423b823111a2 0x12b425b84b90ed2 0xdc09580250966) (w 0x3a7c24380cc804b 0x39340c186410196 0xc340834025804a 0x15c464140378112)))))) (q (q (w 0x5a418780f303ae 0x1d63b4802502de 0x2fa4589833d00f1 0xdc0868c83015e) (w 0x1e600a812b004a 0x4ac0578b130079 0x23443b482f30342 0x25d201ece4d0972)) (q (w 0x173c24387051412 0x14bc2678e5f0a66 0x90c468803d1cb6 0x5d407984b70972) (w 0x941798e4d00ea 0x3d8ed2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,297137347494770285183347638311),(1,220454363217926),(2,435608955238972847604334823373357428449302),(7,17448186490643560464836796347494694943),(12,1121499123901980838),(13,1794255),(14,62871522038249713900306572),(15,7342497225312352008643822783447046),(16,58830852251686),(18,14429929505),(25,127008023109721),(27,56523960509000859153277068),(28,114363102503057),(29,247616118444906441948684050438),(30,67707852753725059543416865),(33,1425454),(43,9731956782),(47,1053968764426928158),(49,1753174),(50,1116992772810178592),(51,1013428677844263113),(52,68009715026031669142495374),(55,8302021239695661826081),(57,15772434619),(58,123159732133921),(59,264949393471234821048244518918),(60,35726815900675796864208805986395324449),(61,7248511035),(67,557138912068631438271821562000),(71,14564114486),(72,1277980),(74,14942015839136175546374),(75,1841990941372784663),(78,123707273224246),(86,25993897523210070901538822),(90,265742616799428630),(92,59380809392170),(93,1013431425615274013),(94,409868250168680467),(95,8121057372),(96,8120926267),(98,12214255649),(99,247613398103517349159771635746),(100,1013431426891849943),(104,1022603762376443580140264611857),(105,463918595677175822),(106,10469253151),(108,534855084556336815274632355976),(114,1116978477548183583),(118,17530678898132519078739974),(120,27202970916779489044348934),(125,66498963705999737239085204),(127,1040455223410811022),(130,8264934056631018258465),(135,6863013051470286520464),(139,1585320401255530513),(141,767611684168065468537604784168),(142,411078048925814595148352666896638757109794),(144,1585320401054195729),(145,1288047087694594070),(146,1288047087694594062),(147,1288047087694561294),(148,1288046537603203086),(150,113650464570084781338320918),(151,103915862761628),(153,91816402411590),(154,70730646931632084994351118),(156,463901001343295505),(158,1040449725315358862),(160,1116992766300389406),(161,10470228001),(162,409860003831472142),(163,10470162465),(165,10201727009),(166,123159195017249),(173,64383085321286005657092240),(176,24830951459),(178,13578425000093626638381),(179,14905419600110310195234),(182,990873291546812449),(184,120410617757853),(185,990903529190432916),(186,12081004712),(189,8117274542246364086417),(190,13208413748962376736809),(193,123709487775768),(195,10847144907794660253702),(196,129204428611630),(198,1121523314097250473),(202,202317388062737),(203,9187451444436852465817),(208,15033565217),(210,1441184320109928477),(211,1040432130981044275),(213,127006882013353),(214,69823841746828046554751146),(215,9529860139),(216,1117019716349255887),(217,833264898855452814),(219,8670983143871089336518),(220,579423645094464924205984432159),(221,8302025743848468324497),(222,544983938725650465),(223,8265123183072328810526),(229,1342104577880981547),(230,1342130966160048171),(231,1342130966965354539),(232,842269349196734606),(238,544988887064698912),(241,102265051357276),(246,1058442131243597990),(248,560846487607654415443412557146536387297312),(249,544749838867047465567797846161),(250,842269349196808334),(253,32989308600346),(254,113809185431598),(255,3579078225698459222047),(256,1941645),(262,411078048925822023393198867443441444667426),(268,96768433111086),(269,792729752825872427),(270,932353986262253710),(274,14905419600110645796898),(275,10805018672),(277,1058448728984494237),(278,121510196519069),(280,14228750536),(286,12148154542),(288,3758350353),(291,1117021362931564599),(294,11437373171306787553299),(298,11289668611578937106450),(299,7464223872398003729398358012690466),(304,118761684885527),(308,1441237645819904030),(310,1040432131384664214),(311,842269347316768798),(315,3959881760),(317,202317387866183),(318,123709286916303),(328,1058472918307430542),(329,123709622509772),(330,1117019716349132998),(331,828762946816860199),(334,1040451375120113814),(342,11437526291494759424041),(343,1035941726299537583),(349,1117019716349010086),(350,102816552272015),(352,8043613682685285965914),(356,136901614207129),(357,102266795655222),(358,1013430876934242385),(363,916185040805901156987932467227),(366,14315218391732326776864),(367,32439284351002),(368,963884131993116827),(369,113813212414094),(370,15975272211790069760031),(371,123709622419609),(382,391843406298734618),(383,9150517408498885935224),(384,1711431637256331309),(385,1414162721943052317),(393,69823362217046124644319377),(394,58830784872486),(395,103371644061227081166733334),(400,7708226869975078860560408076746786),(404,7505377983709173423876106913333298),(405,8302021240248908120221),(406,8486488680436583743642),(408,2454458797077773816584460008964128),(409,1805998431794724936),(412,136903762043084),(414,14832836817),(415,121510733349021),(416,986406530055766216),(419,67797402372312751034157166825516425292),(424,12027664488512367419398),(425,12027736546106405347334),(426,69520835506110756309753871),(439,66497856896849516015362202),(441,127243279833567804797796360),(443,247616118444883924500303011846),(446,96723216208175473514856480),(448,53198934889711963091353740),(449,465523393523054796384341419085523652362255),(450,299614134193882740616442740770),(457,13208927198905268756550),(458,1486246156383649867),(459,777516413555760094553382961196),(460,8523382168583667310797),(461,856683826994317094600625569815),(462,13892812833),(465,12148154512),(470,1008919578443186230),(471,436899196801646618),(477,66196436693304502038814734),(479,18136064266755552825303066),(480,130306826485965),(481,1040449725315334286),(486,51509958133631061579194132508990234642),(490,435578046205519662110949182453532078579718),(492,120409074057391),(495,1504246261309063238),(496,1504246261309063182),(497,1504246261309030414),(499,15772467355),(500,120960977297562),(501,11437819043063127269414),(511,517290348698303255478769461793977274892322),(513,13651631037323959394354),(518,1013430326775996573),(528,130872971697813208642543630),(530,1053928081825964123),(534,856757880895007686586643243027),(537,12470404365078758055954),(541,1008892083806928926),(548,53882311598165),(551,123709286916241),(557,73752592536779443454320793),(559,413),(560,129758144053347),(562,30225064149929771279728646),(564,1040455771220271273),(565,7707615261103829493724513462353948),(566,1540279456911474758),(567,1540279456911474710),(568,1540279456911376406),(569,1540278906820018198),(570,1040432681274695731),(571,123157785034785),(572,842273747646120104),(584,7896044216647773003834),(586,4464634540573118095392),(588,15052993577442018426905),(592,9150422813660022513722),(595,2176927492972508094490),(599,481935193277063238),(600,465522895184273126349768142905644115214342),(602,7708172333214665980675061126160415),(605,6899906535768945041562),(607,50033685356566),(608,55617339480852335115362330),(609,1117015867520909405),(612,7181451306),(614,4564086918519543738016916707672209),(615,986401031759044762),(617,123709890977992),(618,123709890822301),(619,1558296054712647754),(620,1558296054712647706),(621,1558296054712582170),(622,1558295504352788506),(625,128648229552158),(627,121502142488602),(630,986403780672307293),(631,3948071659467579187232),(634,14315123814493904920648),(636,104576031436796394391986205),(641,15052993577442286829597),(643,29319845736439718850330655),(646,53331615809565),(647,557129238669591904271804588063),(648,123159127375905),(653,2176963524517836308502),(654,436899745148305425),(656,1022436976610304150),(657,63778184716348),(658,1585320400987529296),(659,981897974974750798),(660,29319845686869884500394006),(661,8080516178031825715357),(662,102816149545006),(663,128657893703713),(664,3948067150369521066031),(665,123159932780577),(666,119857237147681),(667,53330340937759),(669,960673812940915499691307376719),(670,3579078226799849906202),(673,1585320401323098192),(674,1585320401323098144),(675,1585320401323032608),(676,1585320401054597152),(680,8670956116774760177821),(681,129758144454831),(682,9150553435095270105118),(686,194620672491619),(687,1884387),(688,1917155),(689,98967926169768),(694,116562259992721),(695,129207784661199),(697,297137347494792792734781767714),(699,1058466322848104590),(700,13651113089833116254247),(701,1040455223813529757),(709,14020966711678739120184),(719,113652235457531251960594505),(723,13282196222757367775272),(724,1121523315976626377),(726,12987052816778924843040),(728,355810211233259546),(730,68457675932073845092351129108810580000),(731,100948884998028436179181582),(732,4464382314254637989914),(742,13651613032277540520018),(745,15121570896125348696441392511888572434),(751,202317388120111),(752,15906472108),(753,202317119479825),(755,98967926202513),(761,123616613109214510414315552),(762,3959676945),(766,1013430327044595917),(771,1666385743699992595),(774,63145794026134199823227380016511131682),(776,16645005524),(777,16645005492),(778,9150512902143968927776),(780,56826191963904516446953612),(782,113652604392412726218588193),(785,12322888955435275247623),(786,767579347320991775760293568543),(787,66527634874397),(788,1121524412870746278),(789,454633859523945114543345161980447652306971),(795,129207784415402),(799,424),(802,213857293451270),(803,1035945575932575886),(804,216056316706822),(806,14315123789751604543522),(807,222653386473478),(808,224852409729030),(809,15089887040847405711394),(810,55497297290311987246705503494408912910),(811,3449143),(812,1441231049622552606),(813,1121523313157791913),(814,3547451),(815,1693419986183716889),(818,23575750736072334194630662),(819,2176968032515577339926),(820,65288783476248604570755222),(821,3514649),(822,1612415116274950179),(824,1441218405239021600),(826,74961887160650264221007992),(827,1008909132612509726),(828,3514655),(829,32039412254177977467813894),(832,10662668463157113323554),(833,3350817),(834,1751930493898842135),(835,32040223802814887383883816),(836,7785504827),(837,1769969634775760968),(838,432),(839,113811198918822),(840,10884029392041627942946),(842,3186987),(843,29319808793396580555415574),(845,3350827),(846,3383599),(847,1117005969499742240),(848,30226724537062931430776866),(849,224307486441571),(850,262473513724754998369123106850),(851,1558295504687964186),(852,3186995),(854,176479401689170),(855,1117021357562339383),(856,128652524994609),(858,3547447),(859,114861530212022954393804848),(860,69823399137573463825432678),(861,129204361674894),(864,13208332681418425950255),(865,10551929453568162258970),(869,32989308706842),(870,247724370401951767),(871,3547457),(872,30790016974870),(873,3858483556694606079812073033871099106724823046),(874,481939042305982543),(875,1787984033285242952),(876,3187015),(877,1824012830304206920),(878,1837523629186318408),(879,3219787),(880,179772432990214),(881,3318087),(884,3187019),(885,3959808032),(887,1661872248266997774),(888,10551947470165694996494),(889,3514703),(891,127008090284239),(892,15839551643),(893,3187027),(894,14351832620417824284678),(896,1121523315238363340),(897,4219253764885110406635521900691482),(899,3514711),(903,3383643),(904,58830449360938),(905,104878779373510317423648799),(906,3514715),(907,11806898094157930905656),(908,247617025508246573941046968348),(909,32342455289248690408390690),(910,14351922699557398528015),(911,14942407690241203429452),(913,3948040131520535953440),(914,114861309292490270379434082),(915,1040449725651321031),(916,1040449725315268631),(920,114363102478407),(923,16949685412547915590730617876287471622),(924,777520038636113978410867761199),(925,3449191),(926,3481959),(927,1040445322906222615),(928,927841585306673206),(931,94912114086816708009779233),(932,981897974974726225),(933,3416427),(934,2069045967446364228017054028128278),(935,1121498574078992553),(936,27506272499040244306853919),(938,1630361895557619791),(939,113259361976353),(940,3984933612519854301216),(941,247614305093061503704348508178),(942,16926990841650492131721238),(944,203417771982898),(945,1630361895893024810),(946,3449203),(947,1040455773166624921),(948,15033663521),(949,3948067152569081397327),(951,113256207884318),(952,360331405596942367),(953,66528238993512),(954,175925887434799),(955,108208011476511041644060702),(956,3221479453),(957,4464639046922329718818),(959,2176931999320511864846),(960,8120926268),(962,783669768019501082),(965,1657384043413250121),(966,7785513052),(967,12618554831197564493894),(968,1630431714076123171),(970,129758144356527),(972,70730425516595134570651674),(975,409875398806396954),(978,29319698144468330805903375),(984,32439284260889),(988,7181492266),(992,1040431581158465607),(994,4239271222677328702707396220436494),(996,4026990640),(999,1013393482733314071),(1000,1747451636638908488),(1003,936862531476611143),(1006,245138424829987260424484356114),(1009,1012735900393213761052850970642),(1010,465561775366858299094801085315851365924895),(1011,136349106503713),(1012,4021768550023289962530),(1014,4464603015927092903970),(1015,14942272545964605792262),(1020,15089702383366206349318),(1023,2140029502325308669958),(1033,1013428126947156118),(1037,7626485627525405692322357379924002),(1040,411077715827796721407849408258558233034758),(1044,1342132619454136363),(1045,17531416866987304116436998),(1046,1837523630058872904),(1047,30224916589484681816432654),(1048,14942074387581001416719),(1049,1058448728716075162),(1050,1825612476385536330874805383479311),(1051,111225639894958074438746146),(1052,1072086298937728802744458010638),(1053,1013429777355890889),(1054,4464562476382815739938),(1055,175929981050912),(1057,8782530964222715566986650928168974),(1059,126453501706273),(1063,145657469609199642671983077534381105168402),(1067,16616546745664767841152858179516882950),(1069,1360200346827612202),(1073,247611886318976968973818789919),(1077,247617025176164644919093821456),(1078,297135835857889432578000748568),(1079,15052993577442018517068),(1080,1837523629186359375),(1081,123323420558933362301591584),(1082,8276094658304262991257186722897949),(1083,3689560502618242146321),(1084,30226724577590380878692386),(1089,2353021984515705045999965473857554),(1093,886440030163260558108099559503),(1095,203424282624101),(1096,11878760480),(1097,30226355597675110175358982),(1102,1008903635055517729),(1107,270248416054075421),(1112,67707963258541419214872609),(1114,8523143403577723453454),(1116,118207701319704),(1120,85770027884604),(1122,1504255607157899334),(1123,196819561537571),(1124,120960977576123),(1125,113813011112078),(1127,70730425426523139070091278),(1128,136354475212833),(1129,3357573164581626568726),(1130,1117019166458323040),(1131,4026925088),(1132,10551947470165694996502),(1133,1058459725644046478),(1134,1058459725644292241),(1135,126458870415393),(1136,1035907085977788447),(1137,3449209),(1139,50583642456090),(1140,136353267228750),(1141,8264979067335235330075),(1143,1693419988130259032),(1144,8486484160886587252763),(1145,3121473),(1147,571983612963129055019895357466),(1149,1441254139098431518),(1150,53332488683552),(1151,53332220182560),(1152,15200662105623265411104),(1153,3383611),(1154,79171347423262),(1155,1711543786435682336),(1156,57494912166266088324436131545224568858),(1157,66528238952536),(1158,7870322672225898957079418149060642),(1164,66527366348848),(1166,3547423),(1167,129758144512043),(1168,1058448728514674830),(1169,11142297321521979711530),(1171,108208011476515446937927710),(1172,175925618925600),(1173,428),(1174,991329),(1175,103370795438902506085302294),(1176,1612345298024603689),(1177,203417772113970),(1178,79168863993886),(1179,101167352135703),(1181,1540278906014392339),(1184,355810211233259542),(1185,1040440377856114857),(1186,102816552444058),(1187,11142315338119512449038),(1189,544988886594871328),(1190,17594266599438),(1191,1121522765482352793),(1192,1013423728900579470),(1194,175925820325936),(1195,3221487645),(1196,1657391190573965353),(1198,66527030894679),(1199,10552181678238582693913),(1201,2213825487468333629454),(1203,1044962122311065775),(1204,1585320401054203921),(1205,3984933613069542883357),(1206,1414180314733232159),(1207,3514721),(1208,3481935),(1209,100953275899579284265820174),(1210,8120893496),(1211,3416379),(1213,86322065391674),(1218,420),(1220,3481903),(1222,1914056233065988110),(1223,10551803340134145040406),(1224,3383607),(1225,481935193209544730),(1226,265743168031686678),(1227,3449175),(1229,416),(1232,463901001410535438),(1233,3547439),(1234,1040432681274695830),(1237,1040432131183337622),(1238,1396148323769171990),(1239,3416445),(1240,827043686533867342118183862342),(1241,1117015865104793657),(1245,827042477460455760500823244872),(1246,7785300018),(1251,12617998514),(1252,53332488618016),(1253,7785373773),(1254,1062978718233223343),(1256,1414163272303042586),(1259,3383631),(1261,3416411),(1262,968388282987126926),(1264,17594266632214),(1265,13960339654),(1266,1504253408134668358),(1267,846849518089044367295929499720),(1268,3959816224),(1269,1040432130981970062),(1270,1040443126635159694),(1271,1035947767908458579),(1272,3959832618),(1274,7181500496),(1275,1612355193964904486),(1276,7785431122),(1277,32989308665882),(1278,1040455772025569454),(1279,1396148323836420134),(1280,128649773473822),(1281,1053968771675086944),(1282,129206173704365),(1283,85767141728284),(1284,8265118744350733107257),(1285,100063678767134),(1286,67963150223592884314586267566001717282),(1287,16711385121),(1288,16443195571),(1289,1035930179346415643),(1290,66524144861216),(1291,3481969),(1294,123159933321309),(1295,6368939089060312379136007819632686),(1296,15906513068),(1298,7181303856),(1299,94909827478753528008081455),(1301,120410080493651),(1302,792727553399988360),(1303,13651072556336153288754),(1304,3383667),(1305,26391433527334),(1309,522468138336845856),(1310,8486484158686758821927),(1312,32989040082969),(1313,3039543),(1314,66527433523256),(1315,102816753819802),(1316,1121530463204606041),(1317,106394622638973019944091680),(1318,15906611372),(1321,16643956766),(1322,3416435),(1323,409860004838113311),(1324,66524144853024),(1325,1396148323836420118),(1326,136349642858551),(1327,9150639005139001606187),(1328,4026916896),(1330,15772434587),(1331,1058466322848465038),(1332,166029410222094),(1333,66527366414392),(1334,7785504860),(1335,1040455773166624934),(1337,828762948696719399),(1338,103371644061157803948630038),(1340,8523413693780991590574),(1341,1657384043480358991),(1342,203423811911730),(1343,1035930181158944918),(1344,3481963),(1346,96218677321870),(1348,936862535235256395),(1350,208914390679612),(1352,1035946125889749142),(1354,202317320814639),(1355,14564376787),(1358,13960339611),(1363,1950152650922614810),(1365,119310837670039),(1369,93468153200689),(1370,1116992773346951200),(1371,15235342503),(1373,53332220174368),(1374,544988887131815968),(1375,32439351566358),(1376,53332421525578),(1377,2028466290842674116885172300431366),(1381,199018786078794),(1382,409860003831472150),(1384,16617195862012035674647215643683971087),(1388,111834788881277648040771600),(1391,1040449725517127830),(1394,12987052816778052313120),(1395,126455716888743),(1396,1035947775492735126),(1397,96768432914478),(1398,53332421574688),(1399,1441184319908610073),(1400,7785504828),(1401,1666395639304904723),(1402,103916131229862),(1403,48384350666774),(1404,8634112167667311427626),(1405,1540347076876484630),(1409,96768164479022),(1410,8486466158589753508040),(1411,1657384043010449455),(1412,8634058060696819982379),(1413,297137346941367964621597106216),(1414,12766128801387346362446),(1415,1612355193965133894),(1416,202317119479885),(1417,100617193595030),(1418,981903480452710598),(1419,1116992773615460380),(1422,1121530463204868153),(1427,8560329705972183711912),(1428,1540281106246066198),(1429,13651707627105262387230),(1430,11437373169657520209951),(1431,102816485294234),(1436,486432744248049696),(1441,8486488679886492393677),(1442,1360178899908419598),(1443,102266863665302),(1444,10551929453568162258958),(1445,1121523315976560841),(1446,1842027227269890082),(1448,16617195862012337906097615151594356742),(1450,468418345671458848),(1452,1612355194233610278),(1460,127000640020519),(1462,175925820325920),(1464,127005875372078),(1465,851283145185796126),(1466,8265069188805604884512),(1468,128657893728352),(1469,8080583733670604152890),(1470,127005874331694),(1471,202317321011280),(1472,4026990624),(1473,129207784538314),(1474,11031603344631304355874),(1478,129207783759947),(1479,127558851551271),(1480,1540281106246066246),(1482,837770698043064486),(1485,1441278886632980512),(1488,1855536377958367264),(1490,12986944727088460570656),(1494,30225285546890752019488808),(1495,10551803340134145040398),(1497,208914994782300),(1498,1058470171944599759),(1499,203424886317172),(1501,972895730301067417),(1504,1378133375638200343),(1505,1058449279075868826),(1506,208915330326620),(1509,111838108835818465202454612),(1510,120960977551517),(1512,129207382007965),(1513,1630361895557636173),(1514,130872972157180921396854798),(1515,102816552403098),(1516,3758489632),(1517,1558361475721682970),(1518,129205234262173),(1521,175929981100073),(1523,463920795304517711),(1524,65288746528717261354746001),(1526,1062978719843696715),(1527,130306826453197),(1528,59485062437019639940397353020015870024),(1530,544988887400505424),(1531,114363101438023),(1532,1121523865060548665),(1533,10551893411576601034759),(1534,990912329109127370),(1537,8486479672687237652682),(1539,936862535503691847),(1540,17044175241230),(1541,129207784538284),(1545,32040223946947669793529928),(1549,9150625516333104226454),(1551,1842027226665984034),(1554,8043600154838469697559),(1555,113808983597131),(1557,1116994972370288697),(1558,129206576603278),(1559,129206576603281),(1561,86441553801713007995387935),(1564,113813011087535),(1565,1035927981598785678),(1568,981897980947316763),(1569,104576031409769848825667615),(1572,1121523865061097589),(1574,1058470171944501402),(1575,1058470169796755610),(1576,206716307046456),(1577,123313975794438577060413468),(1578,120410886193306),(1580,202324166148144),(1581,202317320953873),(1583,8486511180284925698087),(1584,113260167282749),(1585,8265132240304329556001),(1587,126458401571015),(1588,111834272372428192084607026),(1590,113259361722383),(1592,12322888959833724805134),(1594,409871001766641678),(1595,12617969311018801094687),(1597,175925014822941),(1598,1504255607157899278),(1600,96768768688283),(1601,6936818044912748806298),(1602,117269494108169190139822114),(1604,1040455773099507878),(1608,9150566928848098377817),(1614,1053968768856514614),(1616,15704367134),(1622,1585320401323024416),(1623,1657391190574424112),(1624,1657391190574424111),(1625,12064621012759039246370),(1627,1035941169831927838),(1629,119853277749278),(1630,1558295504687980573),(1631,1013423729169260689),(1632,117112015798416),(1634,11812593830),(1636,1040455772025577647),(1637,927841582420713487),(1638,1121516168412782793),(1641,1612347497450889254),(1644,103916131229846),(1645,851282596503937190),(1647,1117019716348870822),(1649,1117021365884239977),(1652,67707889642654075285930006),(1654,1058449279075877039),(1655,968375087236792473),(1657,50583642497050),(1660,124806650757288),(1662,136351656124446),(1663,30225396254380090710122536),(1664,111613048217770),(1665,1693419988130259000),(1667,1558295504688332826),(1669,842273747780321437),(1670,1116994974383554617),(1671,13873068562588792979486),(1672,16710893598),(1673,103366643761295),(1675,1040432130981970075),(1676,968374535332282392),(1677,15089887043596923052066),(1678,1441218405171912736),(1681,1040432681274720431),(1682,13960339627),(1683,9150625516330956480680),(1687,1058470169864003759),(1688,8486430115490425069607),(1689,981886983817388059),(1690,8265123242997524987979),(1691,1058472370632253615),(1695,8634004010904221769771),(1696,936862535234707471),(1697,1558357077608030234),(1701,129204361732241),(1702,9150620988537844391975),(1703,100949106358957323512569887),(1704,11437373169657520111647),(1707,175925887361056),(1708,53332488445984),(1710,1008919572671488015),(1711,9664077854),(1713,1558296054712688666),(1715,62870562861605474578579596),(1716,126454038577185),(1718,4026794001),(1719,127005875372207),(1720,12483526717),(1722,32039965665507388009103366),(1723,1540340480075300951),(1726,1711497066184605756),(1727,1116992772810154000),(1729,129207784399023),(1734,8043744286519219970071),(1735,481935193746825247),(1736,12027736552154121953286),(1738,8043618185727237677083),(1739,12618036865563303231567),(1740,129207784661167),(1742,747805852612901954708832616486),(1745,369),(1747,128656685768782),(1748,1117005969499996217),(1750,6979977264),(1752,13651032017342168522807),(1753,13651612981694099316791),(1754,126455515504777),(1755,1053962166686457949),(1756,7969817691493806317718),(1757,936862535504150543),(1760,13208350699117684908079),(1762,113648177664765879021682744),(1763,927843781712404495),(1764,1058459723429658766),(1765,8560329705974331482318),(1767,1058472919918108847),(1769,3758481440),(1770,9150566947541339070491),(1773,14020579451587936239676),(1774,56826155070416369027842188),(1776,1058472371437617359),(1777,63777782030386),(1778,10551893420373029634070),(1781,129207784521915),(1783,7181402172),(1784,1585320401255989280),(1786,6936696433977169420381),(1787,1040455771018895529),(1788,53332488609824),(1789,166029410254886),(1791,2031713),(1792,129208052998319),(1793,1058472370632253585),(1794,1035927976699158551),(1796,102266863534119),(1799,1585320401322639377),(1801,102814739865633),(1803,1585320401054588960),(1805,120410617757789),(1806,104580717400684026562592794),(1807,13355924651156800397354),(1811,53332421509152),(1814,104580717454789893985386522),(1815,52174349017582079009859655311515041832),(1821,13208413751161735798863),(1822,463919145969901590),(1824,871584747920597216432744775712),(1826,11141234737),(1827,136349642858526),(1828,58830382293040),(1829,916146359718113035518801985586),(1830,15033630753),(1831,9150553435097082044446),(1832,12322906976431257542670),(1833,13577857593819712462878),(1834,1657453312712507422),(1835,12618036867212570648598),(1837,8121049148),(1840,123159932805150),(1841,481918149437284378),(1843,83015275634714),(1847,981863889644036127),(1848,8043744299715104718898),(1850,202317387923503),(1851,9150593980134220038176),(1854,1053968769124950074),(1855,544988887064903712),(1856,8302025738900263403673),(1860,12765556774406822780959),(1865,13356496678137390432330),(1866,126454307012669),(1867,119856431841313),(1868,1693489814768648222),(1869,111834272426527461632000030),(1871,136349643374625),(1872,9150621011624904220705),(1873,1657368647431479341),(1875,1008908577555210272),(1879,47834259308566),(1881,11409670193)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2501412 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x943b480f317ad 0x30c0578be88187 0x39340d0807502ea 0x5d403c803d0256) (w 0x3cc01b81a100ea 0x4ac0128e4d0ed2 0x88c1fb8a24807b 0xa4516852f00e2)) (q (w 0x5d400a803d03c2 0x9409580f3006e 0x1d40d087691c9a 0x563b481a1006a) (w 0x1882014c4f10f01 0x1144227403d8b16 0x10e203ac5570212 0x1d603a85130a32))) (q (q (w 0x5ec2ab808b089d 0x5c15e807080f3 0x2bc03c854f09aa 0x3cc01a807508fe) (w 0x5425980250256 0x1f9c48c8846802f 0x5b408480231566 0x105c13e814b0116)) (q (w 0x4ac26a855707ee 0x2ec0dd40238c82 0x8c0a181470122 0x8e00a86f700ce) (w 0xa4c0a184cd0295 0x8c25984a90a9a 0x51a011c0150256 0x8c0798a9d082e)))) (q (q (q (w 0x10a011c015004a 0xfa45eb406790b6 0x76c03340718872 0x4ec67e40678382) (w 0x19c17840759afe 0x1a3436889a3048a 0x2eec038847c80cf 0x52c259802506ea)) (q (w 0x8c00a8cc10a9e 0x19c049808680e3 0x52c32080c500ea 0x330403882311192) (w 0x9400a854f0046 0x1e40578db880f3 0xdc086830f02ea 0x330403882310792))) (q (q (w 0x3cc011812b0a9e 0x540a584b3004a 0x31403a806680e3 0x15ec5748093015e) (w 0x12cc038832b0aae 0x1904011812b0296 0x8e01280f3002a 0x15ec2af80731941)) (q (w 0x1f22033c4f1017e 0x8bc033810d05e6 0x4dc15c826f0086 0x5c01a81831d3e) (w 0x9409580f30046 0x14d200bc0150c82 0xc2c408806f1182 0x190400b80910262))))) (q (q (q (q (w 0x8f41c04015802a 0x8bc417401782d6 0x70c14082d88047 0x210c38e864d121a) (w 0xc7c15382a50636 0x98447340259346 0xd9c2a4406793c2 0x1414416886f08e2)) (q (w 0x1f4436c835280df 0x1ce02687f880e3 0xc5203cc0e913c1 0x1f8a043c0090016) (w 0x2e0205dc0a108ce 0x7d402140c38546 0x33659488a28197 0x832067c7a51299))) (q (q (w 0xbdc19240d785ee 0x20446c788888203 0x11ba081c8a3117e 0x238c32b8997025a) (w 0x2c1da84b08213 0x253447e870706ce 0x22644958af713c2 0x12fc40e889b19d2)) (q (w 0x220440c803a825b 0x2c06788fd11fe 0x1c1c23789e1129a 0x50e57b803b9256) (w 0x11c20aac2fb1735 0x38f4383887f0076 0x33c454403b9256 0x199201dc03b110a)))) (q (q (q (w 0x21e4520416b8016 0x279c36c84f482db 0x23fc3838b9106ce 0x20120bdc92b11fa) (w 0x200c406880117ce 0x6d637d87d08333 0xee01d8cb715ed 0x27941fe88931b2d)) (q (w 0x23fc053899712e2 0x38f44c2863f11fa 0x193c34941d78696 0x23ac44c4187830e) (w 0xebc33d8d0683eb 0x287a0fbc92b0e2a 0xb1c33442178632 0x265c08480cc8453))) (q (q (w 0x4262348d26819b 0x1f9211ec0a91359 0x32b4200834b13ca 0x204467e8abc847f) (w 0x199427a8e0e8487 0x29c32842618c8a 0xebc43780a104c7 0x21120bdc17b0e9a)) (q (w 0x2134054881503ae 0x2aec44242678152 0xee133803a84e7 0x15fc32285670fa1) (w 0x24ec638855b009a 0xd2c200823f13ca 0x23fa133c66d195a 0x111c56142758812)))))) (q (q (q (q (q (w 0x203c21586d484f3 0xa2e4018a01100a 0x1b144f4821716d9 0x85e4cd897708be) (w 0x2744248cbd0fbd 0xaf637582168527 0x121c08984e70aad 0x1c1c0958b911d5e)) (q (w 0x84a163c42b1256 0x155a188c15f02ba 0x2743ef431989aa 0x212c6ca817a863b) (w 0x10ac4cd8a5502c2 0x1b0c3a681f4865f 0x223c0b0832f0152 0x24ac4cd867914aa))) (q (q (w 0x2692197c0630856 0xbec6f743358366 0x39846ac43539cc2 0xd9e3b7843a86af) (w 0xdd665685ad1111 0x21ba08dc6910235 0xbec73140bb8176 0x644136833486f3)) (q (w 0x27241eb84da84db 0x24c01f826c866b 0x24ac33c89e1024a 0xe061118d6e86ff) (w 0x19e409284f70669 0x15744ae43359256 0x19121c3c6510e6a 0xbec4e843a1817a)))) (q (q (q (w 0x24c47b43b790aa 0x234c0d3896c877b 0x69e46c867312ee 0x69a1e2c2fb0b71) (w 0x69e07582fb077a 0x18a1dec03f0e51 0x347442240338066 0x25d21e3c8591112)) (q (w 0x5121e4c8691a1a 0xfb21decacd077a 0x1c0c1f943cf9aee 0x295c0d3804287cb) (w 0x30cc01f873e87d3 0x1afc33c86f111b2 0xfb60758855076e 0x1bcc021862b06fd))) (q (q (w 0x2aec495894b1392 0x2164434885f0802 0xff642e8861102e 0x103e07581a70f09) (w 0x2f21bfc37f0085 0x1ba40e48411872a 0x5ec326820d015a 0xacc15b82f71346)) (q (w 0x1a341d7804b0572 0x8c6e98a61159a 0x22240d38043045e 0x15d420788811032) (w 0xdfa0d3c0eb04fe 0x69c43f837f8b62 0x6445a341a781d6 0x32440218063015e))))) (q (q (q (q (w 0x100455d894b1cfe 0x69c43e88a31132 0x100471341a787fa 0x19321fec85910be) (w 0xbd411a84158d0a 0x27ec4318acd05ee 0x22dc4138855049e 0x114407d441981d6)) (q (w 0x10760a9847f0872 0x3ac49587150669 0x22241e28844866b 0xff40758335078b) (w 0x8d442b4335834e 0xbdc0528145142a 0x22b412785b90eba 0x212c4d9881f114a))) (q (q (w 0x69c1fe80eb066a 0x24c179841c866b 0x1c5c03187ab09e2 0x121c64886d11702) (w 0x77436782371392 0x100455d824f0556 0x2264424868d142a 0xcd443e885d1146)) (q (w 0x156408441a7834e 0x25042e980430bf6 0xcd61bf80e904fe 0x10c0848bb71355) (w 0xcd4049811f0046 0x29541bf8603107e 0x21a4346899b0d9e 0xfa4430881710b2)))) (q (q (q (w 0x2fc26889e0866b 0x179438f86851376 0x193437285a30bd2 0x2d344e5862102ce) (w 0x1db41e48603060e 0x2e043798233046a 0x34344958a1508be 0x205c42c88691082)) (q (w 0x27446043e990c2 0x3ac20c82fb0d96 0x15d40d3833507d2 0xcd41f480eb078a) (w 0x55442e41a78aea 0x212219ac68d0d9e 0x1a3436783351a3a 0x69e0d3885d1146))) (q (q (w 0xcd611b840b1201 0x1f0c61584a10009 0x1d3401f8063027a 0x21841e88575129a) (w 0x24ac33c866b102e 0x9b2002c68d0d9e 0x47c011804300b6 0x205c43080050126)) (q (w 0x21a422f83350f46 0xf0c0bd8062800b 0x4940bdc093007e 0x24ac33c800513c2) (w 0x205c43083d10aea 0xe8c5ca400590be 0x10c15181911ade 0x21843d188770482))))))) (q (q (q (q (q (q (w 0x17044f543c5902e 0x32fc084805b0ac2 0x5640348d7087d3 0x8c6e9803f1856) (w 0x2e6c1e283e90086 0x205c430868d0d9e 0x160d3885d000a 0x15d40a2817b1599)) (q (w 0x5520bdc0eb07a2 0x140aac68d0d9e 0x343455e885e800b 0x1bdc24383bd10d2) (w 0x69c1e88575065e 0xcc55e43bd800a 0x226442481dd0556 0x140d383bd1146))) (q (q (w 0x7761f688688067 0x6de37b835d036d 0x2a423982e50e11 0x3fc1a180630856) (w 0x1e8c20b805b07e6 0x343452c80430482 0x1401981dd1082 0x30cc18e41dd834e)) (q (w 0xfc17c80ff00c6 0x1a340a28065123a 0xfc46a1806280cb 0x51438a803f01fe) (w 0x19420b80eb1256 0xcc00281a703ba 0x3fc6c6899480cb 0x10c12087ab00b6)))) (q (q (q (w 0x228c42482ab14b2 0x14019806510ba 0x15646be4005834e 0xce22f895d0efa) (w 0x3794108809314e5 0x91469180431aba 0xa8c18d831f13f6 0x1a3448e89a3027e)) (q (w 0x24c3ad8eae80cb 0x4242ac85cd0892 0x17fa07fc01500c6 0x29c16886510d46) (w 0x8bc6f28775041e 0x19407f80431aba 0x229440f80630aea 0x24744d186cf027e))) (q (q (w 0x2d2032c0150d1a 0xe2c03280c50152 0x295421684dd1886 0x33cc48e87070e2a) (w 0x10ac346892b1336 0x144423b853303ea 0x1400a813f00c6 0x193c1a68b9080cb)) (q (w 0x10b42ae87330e3e 0x180c6c7895d1396 0x24ac48e87070e2a 0x205c42c88690d1a) (w 0xfdc16341a790c2 0x1d6c021877103bb 0x222421684fb01fe 0x1c54383868d123a))))) (q (q (q (q (w 0x266c52a81611256 0x3fe00a80630856 0x2572168c00b0c89 0x1c21dec1090ab2) (w 0x4a41b4800b0916 0x24746f28eaf097e 0x1c5426e83b10d1a 0x1c6679842b1256)) (q (w 0x29c0508947070d 0x10c11780710232 0x5841d880ff077a 0x1c5452a84dd111e) (w 0x24ac4cd8cf31346 0x69c075842b0d1a 0x1400a806300ca 0x11d42fd40658aea))) (q (q (w 0x42418985590582 0x9c407d40ff8322 0x3ee14c8b9519b6 0xa8c07d80511689) (w 0x3fc021822f0eea 0xbec301878109e2 0x266c36789a314aa 0x14d474b87cb0d1a)) (q (w 0x19443e885d1146 0x1400a81370256 0x69c07580b480cb 0x2d600a80630152) (w 0x228c07dc2ab157d 0x31405480b510ba 0x54031857500ca 0x251c33d4065800a)))) (q (q (q (w 0x1c408c80a70142 0xef41d88043045e 0x33cc4d1871509ba 0x10ac2ba868d1256) (w 0xf4405ac01500c6 0x229440f88d108ee 0x16c49740ff827e 0x1acc02183890e0e)) (q (w 0x1c4c52d851b09ba 0x3fc06289b30152 0x14cc0d081f50856 0x4fc031847711a2) (w 0x3fe0328005002a 0x1f0c094c05900d1 0x69e1ce812b0f46 0x1edc20b8731058d))) (q (q (w 0x223c0b08389016a 0x266c38a8a5509ba 0x18c21583d11256 0x3fc0d380eb002a) (w 0x1409d813700ca 0x27e43e08eae816b 0x1f0c034805b0c06 0x2b620d3c8690f46)) (q (w 0x18c03a8a5b1486 0x1d6062824f002a 0xfcc24383590631 0x1d420b805b07ca) (w 0x69c075851b0086 0x2d406280a9140e 0x4ec031812b0856 0x1400a81370262)))))) (q (q (q (q (q (w 0x1d607f806507a2 0x14d474b81290f95 0x4dc03280ff00ea 0x17c2002c0050256) (w 0x17b2032c4010b6a 0x186203ac5670ad2 0xb401a80b315ea 0x87c4f5826d0bce)) (q (w 0x21aa05ac05b0322 0x1a207fc4930916 0x16e3d187c300b6 0x4a61fc85050a8d) (w 0xac4329849910e5 0x14243c041a78252 0x1a6210fc7e11ae2 0xac60e682718c9e))) (q (q (w 0x2bca160c75300c9 0x1b744f080810c0a 0x193432986fd0c8a 0x102402582f714aa) (w 0x266c15982b7080e 0x374c4a5802314c2 0xe1e200894a8633 0xe7645b82bd10a9)) (q (w 0x186c42688150c19 0x42402143b18556 0xbd411a811a877b 0x4a443743e585ee) (w 0x278402687210ff2 0x33e4a680cf08be 0x8cc11a804d10ad 0xb021f6c863129a)))) (q (q (q (w 0x12080c6c50202 0x2a44ca42c18036 0x13c428981e287fb 0x13ac06f837e83c7) (w 0x21a220cc85903c6 0x3841bf441d82aa 0x23cc31d441f8122 0x35c420f88e91736)) (q (w 0x107e00284f10a26 0x10a21dc02d1a2d 0x13ac21d843f8dd6 0x190c20e8419083e) (w 0x106600283ab000a 0x21a220ecd711701 0x10f4227439d873a 0x1bfc2ab855d1796))) (q (q (w 0x307c3d1850f0e6a 0x121c3b283071ae2 0x2e045ec82410c06 0x34340f183c9130a) (w 0x218440b88591082 0xe740028643098e 0x11742ba85b30832 0x120c0708e6683c7)) (q (w 0x144c064835b0122 0x1a1a064c00509a6 0x7ec11982350566 0x16c442689e90596) (w 0x2446b880e10b72 0x142d98bd10597 0x211430a8216883f 0x78c064841f1102))))) (q (q (q (q (w 0x16cc20c839d0c86 0x78e12888348193 0x27844a686d101fa 0x210468680a9083a) (w 0x1076263881710b2 0xb2c04e80a901f5 0x21146d483fc81f7 0x324031841d01f6)) (q (w 0x142d98419073a 0x326002801b0c86 0x13c419f83651079 0x11dc0028bd10ed2) (w 0x229440f876911a2 0x2afa07dc0c9027e 0xb2e06289b30152 0x11241cec24b1035))) (q (q (w 0x117c3b686030bf6 0x2f421fec9850eca 0x32409880910a26 0x217a064c0fb000a) (w 0x289a07dc869043e 0x88c6b780430f02 0x35c434688d70cba 0x217a10fc4f10192)) (q (w 0xeda20cc8591bf2 0x197458b80e10f02 0x3ec6b8868d1702 0x2eea07dc21f09e2) (w 0x10c7538a4b096e 0x22b210fc35b1992 0xdd445583b7978a 0x1c843be821f00c6)))) (q (q (q (w 0xeda10fc56108be 0x1df41e3837d195a 0x87c22f86c50e42 0x32400280fb067e) (w 0x30446840fb89e2 0x30627880fb08ee 0x3d427484cf0681 0x87e23d8b4681f7)) (q (w 0x21543fa824f0605 0x1a74107434190d2 0x297c028822f0202 0x209c4448869115a) (w 0xe1c42f43758086 0x8bc3bf438790b2 0x206418c43b780a2 0x8a18cc3b71102))) (q (q (w 0xf1e40f88a51aba 0x10c1ba83870632 0x3242b085750212 0x120c1ad80fa8633) (w 0x24c054806306b7 0x39dc1a083ed090e 0x209c444886910aa 0xdd6346865d116e)) (q (w 0xc162818305183d 0x54c4bd80350219 0x1e8c17983050fc2 0x390419a8a150ce2) (w 0x217c420841915ca 0x131c430881710b2 0x43622f87210d8a 0xc162b3856914f5)))))))) (q (q (q (q (q (q (q (w 0x2aec22283b116d9 0x1c843628ae5195a 0xcd622f877d0ea6 0x14dc193824f07c9) (w 0x20646d488450c2a 0x117c36283351102 0xcd62ba89850cae 0x285412783e50ce1)) (q (w 0x229442589b314b2 0xdd40868335103e 0x117c4c286c50cae 0x30400285750632) (w 0x11dc16580628183 0x8bc467410d802a 0x434084804300a2 0x15840608511027e))) (q (q (w 0x306002801b0192 0x38417c83bf0349 0x49a086c45f0d8a 0x5746fd41a5814a) (w 0x253403989e08597 0xc66028802280e7 0x218440b8dc70045 0x42402186eb066b)) (q (w 0x29a21bac0c90ac2 0x34fc25343879b8e 0xe1c534811500a2 0xe121c3c68d1346) (w 0x337a1d8c3fb12b2 0x10c1c3817708d2 0xdd406485610212 0x78c42c41098582)))) (q (q (q (w 0x1b444a689e1102e 0xd020f1c0fd157e 0xd6a160cd711cb6 0x2a43e780630966) (w 0x91c15581e30126 0xdf41608513013a 0x117c34686c50cba 0x3040648005098e)) (q (w 0x1fc42741e38212 0x263c426881504be 0x68c070810d0606 0x35c45c088d7162e) (w 0x1a3432e892b0cf2 0x304420809d10a6 0x1a3212fc1090192 0x6c40318d0d05ca))) (q (q (w 0x42412f856103c6 0xaac12342c18192 0x2a41608667048f 0x15840d8806304be) (w 0x32220f1c0c903c6 0x261432b83eb02ee 0x314123856100c6 0x121c0dd425f802a)) (q (w 0x2afc3d187c30792 0x91c048851304be 0x2a409d8131026e 0x424062801500c6) (w 0x1406480c103c6 0x3063cc8898800b 0x7da084c2f9114d 0x1b7c1ca41e38142))))) (q (q (q (q (w 0x199402a80bd0cc6 0x1bf444d864c80ab 0x2846ba41f781d6 0x97e0038cf31d12) (w 0x3662160c2370a39 0x1992172c0430abe 0x80c1fa8389017a 0x1f4217cc03f07a2)) (q (w 0xd0605e86450852 0xd4210ec21d0085 0x88c10d435b9966 0xf7402185f10b7e) (w 0x1d4c43f83c707b6 0x25b210dc03f08be 0x240c38789af096a 0xdd617d86c50d8e))) (q (q (w 0x125c24e860d0c41 0x242c3a9876d0efa 0x21942cc860308be 0xdf6430881710d2) (w 0x9141c3ccef00c5 0xae4717881b0f9a 0x8d422282a30566 0x2e04425876d0cba)) (q (w 0x117c34689e90f02 0x166417d8773092a 0x22a475386031216 0x217c40f88a5115a) (w 0xe5600285b31bfe 0xefe0e385d90b75 0x17441e3c78b1059 0x22fc54683c98be6)))) (q (q (q (w 0x1d4c45b8827117a 0xcc21f2c45f0efa 0x20fc31c8e5b104a 0x2db40d183e50c06) (w 0x1b143be82fb13d2 0xe54002837d08be 0x2f4c22080c68663 0x20fc2cf83010346)) (q (w 0x1cec3a58b810f02 0x27e4362876d0efa 0x26144cd82fb13d2 0x22b4454860308be) (w 0x22ac42f881f114a 0x141ca83311406 0x1c12982b0818f 0xc0c0af820703ce))) (q (q (w 0x19e4084898f175e 0x426346865d1256 0x622103cce30be1 0x88c2fa87b70dd6) (w 0x15fa0c4c86913d2 0x182436e859b04f6 0x37bc57885f317a6 0x62445f85d10ab6)) (q (w 0x285c39e8a810346 0xbec31f89e91702 0x22dc41388bd10d2 0x27dc14b87608313) (w 0x2eec23f83430846 0x59c38f8063015e 0x30ac15b85db0bba 0x1dcc41f82a31a1a)))))) (q (q (q (q (q (w 0x1db439d87650c42 0x26142cc84870d8a 0x205c432890b08be 0x18a13dc60310c2) (w 0x60c47781670e3e 0xe1a0c1c7bd0fa6 0x38bc30f82450e3e 0x208c37585e502ce)) (q (w 0xa5e0f7856905f6 0x1114122881b070d 0x16644778e2f118e 0x24404e82970dd6) (w 0x261439d876d0212 0xa8c0d1868d0cba 0x15a45c082b30556 0x1df431c87810772))) (q (q (w 0x62430182fb08be 0x7bc0c185d113d2 0xae431c85690772 0x1db43be81a30566) (w 0x117c4f48b810f02 0x62413d82fb0c06 0xfd2063c005018e 0xa427441098712)) (q (w 0x27e42fd842305a6 0x37c4c287650c06 0x15b44ee82308053 0x8d411988568307) (w 0xa8c260418990c6 0x7be2438a6a8347 0x19a0d1c1a31701 0x19e27b8aed090e)))) (q (q (q (w 0x20c4322822505b9 0x89622f86c5107e 0x9ee2b585690c71 0x1b444a680831069) (w 0x395c05386d2852f 0x19e45f3834b085a 0x24ac38a87070de6 0x68400a8e028563)) (q (w 0xb74501895c85bb 0x1446f82b10a22 0x4fc452881f11a2 0x14cc063801500c6) (w 0x395c4514301818e 0xbec2354303917a 0x122c4788e5710ba 0x310453a83030926))) (q (q (w 0x4fc09880630226 0x24ac383845f0efa 0x544c28765111e 0x111408c87c48663) (w 0x395c2168be7058e 0x228c444834b19e6 0x19e40318827117a 0x223c49587150e0e)) (q (w 0xdf600a89850eca 0x22ec17d86030065 0x219444f89ef1886 0x54495871500c6) (w 0x31c180833106fa 0x122c3064033800a 0x340c1cac493070f 0x106630183e59216))))) (q (q (q (q (w 0x1d4c031866d0066 0x1cec22f877d0eda 0x544c28765111e 0x31c180833106fa) (w 0x2f8c1ce4033800a 0x1d8427d85990ee6 0x20642158cf30c06 0xcc42c887d110a)) (q (w 0xc04031833106fa 0x1d9422f876d0d8a 0x140638015130a 0x8442be895c8067) (w 0x10c20b822f058e 0x4ac02d87a310ba 0x4dc09d801500c6 0x3fa02dcd33022a))) (q (q (w 0x18e4485861d0bb6 0x3fe2cc82fb0c06 0x18c4788dd500b6 0x1d4c180813f0276) (w 0x268c22f877d0eda 0x26143b2888f0d1a 0xf440638015000a 0x3a04582405b8066)) (q (w 0x341c20b84f10712 0x3a7c45187b719e6 0x24ac38a80630256 0x2fdc1634137802a) (w 0x238444f84171a0e 0x155a198c01500c6 0x4ac0a584171806 0x166430e439d802a)))) (q (q (q (w 0x3a0458283f70c06 0xe2400a812b073a 0x18c6798d0709e2 0x117c3b68753002a) (w 0x21721cec92b0e2a 0x4dc198839d01fe 0x223c01983d100b6 0x1db43be87150eca)) (q (w 0x117c49589850ea6 0x4ec002801500c6 0xce18080c7027e 0x32ba02dc3b50bd5) (w 0x23bc535862f063e 0x18c24981bc81ff 0x183c01e4137802a 0x111407f403d8566))) (q (q (w 0x4dc588883d0e32 0x166422f876d0ea6 0x6f600d851081ff 0x237c40f88a501fe) (w 0x2344098813f098e 0x31c002813f10be 0x2bec27443018066 0x5403180df0226)) (q (w 0x21c457888828663 0x11cc32884270bee 0x1c1c49d867917f6 0x2ff4195439d9256) (w 0x31c406983f70712 0xcc44fd839d0232 0x222417d85130696 0x209c45e886901ca))))))) (q (q (q (q (q (q (w 0x131c031812b116e 0x24ac38386f30066 0xc0400280c7002a 0xa42ee87dc81cb) (w 0x2f8c01e86390662 0x221417d80e70a26 0xcc03188651426 0x117c3be876d0d8a)) (q (w 0x31c00a892b0e0e 0x3943018301000a 0x121c1fb832a8053 0x18c0958e3d18e2) (w 0x122c2354331802a 0x216448582fb0926 0x45401483311102 0x131c09f80630226))) (q (q (w 0x24ac379845f0efa 0xc040988091002a 0x3943018033018e 0x173c48f88ba8053) (w 0xbec31c8e5b03f6 0x157c22f877d10ca 0xa40728603000a 0xcc61c3890a8053)) (q (w 0x1d4c4308dc5026e 0x19b422f877d0eda 0x5403189850e76 0xbec13d80fe870f) (w 0x4fc031866d070e 0x1cec22f877d098e 0x31c0988015130a 0x39430180050066)))) (q (q (q (w 0x122c3f440ff8052 0x242c3b982b30926 0x20645f185991a06 0x180c01480ff10b2) (w 0x117c3b686c500c6 0xa607280c7002a 0x105c0dd8b4305cd 0x144c00a88e11ad2)) (q (w 0xb9a072c1310122 0x3a7c3db81bb0bfa 0x1ed207fc513002a 0x23ba0ddc7a30d12) (w 0x6ec20b832b090e 0x157c5da80ff0c06 0x5422f876d0256 0xc0401480e50122))) (q (q (w 0x31c098813b000a 0xc4441c40298066 0x1c0c440339346 0x226442583ed028a) (w 0x217c40f88a510fe 0x3fe6d18304818f 0x149c17d83751735 0x4ee3a4840110b2)) (q (w 0x217c43f840f1131 0xb9e11a83268377 0xc062cb83810be1 0x2e6c71382fb10b9) (w 0x6ec09d845f0d8a 0x2164127896c8277 0x1d2434684010cba 0x389c42e41bb8e82))))) (q (q (q (q (w 0x11fc3878bda8623 0x151c049808f0e42 0x13dc34b86cb00c6 0x7da0ffc0eb03fe) (w 0x8d411980a5054a 0x1b2c43183ed1702 0xbec0ff881d1092 0x7fa0fbc31101fe)) (q (w 0xc440fb887d05f6 0x4ec063c0c70376 0x6ee20088588277 0xda41b88b7f1361) (w 0xb9a0fbc6df0d16 0x1340d241ff854e 0xb9e0dd8e26834b 0xc9e17380eb00cd))) (q (q (w 0xe4429d834f0741 0x219c47f84af1392 0x205c43288590376 0x21bc5c8437590c2) (w 0x28412f875b0ca2 0x5141d784f3000e 0xb9c0758507159a 0x24ac38a87070b66)) (q (w 0x10ac4c2876502c2 0x9cc1a48b9084bf 0x28432886dd10de 0x5141d784f3000e) (w 0xdd40758507159a 0x1d94447816104be 0x10ac49589850e0e 0x51609d832700c6)))) (q (q (q (w 0xd1c1b487e300e5 0x1c2c07381a7094a 0x7dc0d182350466 0xbec4f48b6d0252) (w 0x111444d881d0c2e 0x24ac37988ff1392 0x1b142d9823f0b66 0x1bcc22f87530e42)) (q (w 0x1ce40e892b0e0e 0x2bc45b6859717f1 0x99a0b0c2fb13ea 0x22820d3c063091a) (w 0x1b14243807302c2 0x1d2443e845f11fe 0x4ec0a2885d113e 0x25cc09340738052))) (q (q (w 0x1c844eb872d123a 0x217c17d81a2828b 0xc42039c07303ea 0x1cc063423f8376) (w 0x331450281ec80e7 0x64410f818d0756 0x151c1c48b7a818f 0x20e437a872d07c2)) (q (w 0xeec0638043045e 0x31e40b88610052 0xfc6e382910085 0x1cc0dd8859018e) (w 0xc041a186ee818f 0x1d7a0c6c9671992 0x10c1178a951072 0x63640b8861031a)))))) (q (q (q (q (q (w 0x87c01684ed09dd 0x33244f589ed0b2e 0x371c021819112ce 0x219c2b0818d007e) (w 0x1cc0dd8859018e 0x35c40a981f2805b 0x12440218b9b1ade 0xcd436280df09e2)) (q (w 0xdfc1e289c911fe 0x6ec42c802d08be 0x31e5328c4c805b 0xb20a9c22f16a9) (w 0x47c0d1402d82aa 0x19b445782fb019e 0x75a0c6c9850e76 0x181c32841d790de))) (q (q (w 0x49c4f0804d06ee 0x39f45e98499012e 0x1f0c6cc849f10ce 0x205c430855f032e) (w 0x6ec47f84871392 0x26143b2892b0cf2 0x1c1c39d874b034e 0x10c22287210de6)) (q (w 0x117c49589851336 0x6ec19a89c911fe 0x25e263802910ca 0x127c4f48c1f1059) (w 0x58441287d515de 0x2aec1828487032e 0x117c3a986c50802 0x25c2af8d991bf2)))) (q (q (q (w 0x65e0148073005a 0x25c0cb83b70085 0x25320cbc073005a 0x69e49586f30b6e) (w 0x9ec0eb418d831a 0x13432882fb0252 0x1c841a5893b034e 0x24ac383845f0efa)) (q (w 0x261439d866d031a 0x1cc04b819700c6 0x30c14d4097805a 0x108c2ff824505a6) (w 0x253409280931522 0x26143b2892b0cf2 0x68c07386648187 0x30c04382fb0bea))) (q (q (w 0x80c6cc88870ab6 0x206442c88850abe 0x59c04a89e0831b 0xad417a82f707aa) (w 0x374c53087c70096 0x634021894f0046 0x206444080730052 0x25642c845f0d8a)) (q (w 0xd242cd840906e5 0x1414416801310de 0x27a42fa8d59046a 0x26c37e87f90cc2) (w 0x22144a68125014e 0x261440c88591102 0x2832009c92b0cf2 0x47c332806f010e))))) (q (q (q (q (w 0x35640d1823301ce 0x4c17d89e90bea 0x1c8440c88810406 0x1c1c42c888508be) (w 0x18c346865d1256 0x10fc0168097012a 0x217a009c09710b2 0x1ee2016c01302aa)) (q (w 0xfc037c9e9035e 0x36644558a030186 0x207c03983190086 0x217c2af887f114a) (w 0x256009802d1152 0xe34224859b0e31 0x280c7498a8d0afe 0x68c0708d991156))) (q (q (w 0xd2c18c804305f6 0x1cec3a5809500c6 0x117c3be89851336 0x131c01688a90abe) (w 0x229440f885f00e6 0x2782009c01310fe 0xfe443a402d852e 0x3abc1c186511126)) (q (w 0x1b0c0d2848d1276 0xec1a580a91692 0x205c43288591082 0x19e422f872110c2) (w 0x85a04ac92b0e0e 0x9ec06740979166 0x117c3be80a905f6 0x21bc49d82628137)))) (q (q (q (w 0xec1a58129019e 0x19b404d8851109a 0x24ac383845f0e42 0x235a01dc9850e76) (w 0x30e22f875303e2 0x34611b80d10201 0x6940c487f90249 0x1aea080c92b0cf2)) (q (w 0xeec23e803f156e 0x352c2f041898ac2 0x384553418d8aa6 0x32b43ef85c90e5a) (w 0x2114278822d0796 0x25ac2e7855281c3 0x38427580f50fbe 0xbec0c4818d073e))) (q (q (w 0x23c3a080d10f42 0x15d44208845102a 0x2068c5610c2e 0x176c65683710a02) (w 0x1d640a2800f12c6 0x11740288153045e 0xcfc07d400185f6 0x3442d48d990372)) (q (w 0x23c3a080010086 0x185c4228841102a 0xa4009857500e6 0x1f842788bd08003) (w 0x117c390850d195a 0x2c74333400f8ac2 0x11fc23e80930b0e 0x15141cf8e1a81a3))))))))) (q (q (q (q (q (q (q (q (w 0x108c06884870672 0x93c2fd85ff0c02 0x26143b2845f0e42 0x2162068c5610ab2) (w 0x169a007c0d1001e 0x366443389f506e2 0x10c28081f70e86 0xcd409481ff195a)) (q (w 0x185c4308b750376 0x1c843628575098e 0x24ac379845f0ea6 0x40148073001e) (w 0x16cc07f82bc801f 0xc640b0809681a3 0x3fc200845f0d8a 0x58c264882481c3))) (q (q (w 0x121c07040fb82be 0x3c0688abb01f6 0x582007c0290002 0x1f1c15284b90d42) (w 0x35644f48b6d0a02 0x216440c87b1057a 0x117c362800f1102 0x2ea000c0290002)) (q (w 0xeb43a080cf0252 0x21144268841102a 0x24ac379845f0e42 0xb468d886e801f) (w 0x6ec28681290186 0x117c3908861102e 0x57404d402d8152 0x261432b802d047a)))) (q (q (q (w 0x1992016c0a90286 0x39c17d8d6d0012 0x216440c823d0dd6 0x3c5a486c3005a) (w 0x24ac4c286790cae 0x185c2ba800100c6 0x4c03984c70052 0x13c45e888528003)) (q (w 0x14346ac81610fbe 0x2114420808f0e82 0x21b204dc45f0d8a 0x219a05dc44502da) (w 0x2ec2cd89f517a2 0x7fc65687e109e2 0x2dd40dd850d0252 0x185c430881710ca))) (q (q (w 0x117422f87210d8a 0x58415e40cf8136 0x2aec243845f0d8a 0x33c20080ff01a3) (w 0x17cc1e340cf8136 0x27a40ff83c881c3 0x216440c82bd1ab2 0x26c06788851102)) (q (w 0x26e22f87530d8a 0x39c17d8d6d0cc9 0x1b0c40c80091a62 0x3c01d823d1692) (w 0x195c04d8063012a 0x449589850cf2 0x600980730052 0x3e0cf815d030d))))) (q (q (q (q (w 0xee2a48df10e91 0x12e46128aed0f99 0x10d43934095890e 0xa3a067c47f0906) (w 0x93c52d80e7001e 0x309437887c2801f 0x1bdc1e184b9007e 0x24c054809900c6)) (q (w 0x1bdc25586b881ff 0x19e407f41438aea 0x11920a2c92b129a 0xca4040826b0b3a) (w 0x1cec16d85ff0bf6 0x1a3432e89850eca 0x14140da41538126 0x110c1e68a8d0866))) (q (q (w 0x31a42ff83bf05aa 0x1df4127855b0f72 0x1d2c4c287650cae 0x226c40e80e71336) (w 0x1d4c2e8878b01d6 0x19c44f40e788be 0x5f426188fc82c3 0x54c3268487012a)) (q (w 0x17ec342856b04d6 0x93c16f855b03d2 0x26143b2873b0d96 0x2564f08099014a) (w 0xd4204cc49d04e9 0x2a4052809f0dc2 0x944124807682a7 0x195c4a6828f0096)))) (q (q (q (w 0x19243314163930a 0x14e03e800700a6 0x2b020b6c05914cd 0x45c3d1417d8856) (w 0x45c3cd418990ba 0x1dbc0df4117900a 0x65e7138848831b 0x17fa0d1cccd0285)) (q (w 0x15e431041a58aba 0x69e127860313fe 0x93c52d80930651 0x1cec34686b51402) (w 0x2fb20dac9850eca 0x62c02141b98b9e 0x64e10181928317 0x10a0dfc1df0085))) (q (q (w 0x88402141d583aa 0x76e0ed804283bf 0x10a0c8c1910085 0x17402141f1842a) (w 0x7ce11d804280bb 0x10a0fbc2390085 0x2a1402141d383a6 0x87e1018b26842b)) (q (w 0x10a110c9cd0085 0x30ec021422d91ba 0x8ee1018a7e8473 0x27f212fc9450085) (w 0x80c53c42638406 0x9ce640804284cf 0x10a13ac9210085 0x259c021427b93d6)))))) (q (q (q (q (q (w 0xa5e1018d668523 0x10a0e8c1d10085 0x30e402142b59a4e 0xb56700804285a7) (w 0x2b9a16dcd370085 0x80c6da42e78406 0xc9e69780428603 0x10a194cbc30085)) (q (w 0xc4c02143359066 0xcfe67680428627 0x10a1a3c3d90085 0x9bc02142e185c2) (w 0xd266e7804284df 0x10a1a8c68f0085 0x1e5402141ed83da 0xabe157804286e7))) (q (q (w 0x10a1bacd830085 0x19d402141ad835a 0xbfe17f804286ef 0x10a1bfc6770085) (w 0x6cc021410f821e 0xe062a980428367 0x10a1c1c89d0085 0x80c00b43878726)) (q (w 0x80e4588042802f 0x10a1c9c74f0085 0x9b402142f985f2 0xe761f4804284db) (w 0x18a021c0b50085 0x358c03140b5802a 0x28c447181a68743 0x347436286c91322)))) (q (q (q (w 0xa467e880d0ffa 0x16c1ff41a784fe 0x20f4687803d0ef6 0x26bc362876d046a) (w 0x1f242458493142e 0x29ac31f899b08be 0x203440487f70b32 0x2d413f8cfd05f6)) (q (w 0x16e01487fd034e 0x20420d3c4630ec1 0x98202dc05b0052 0x3a42158eaf0016) (w 0x15dc096885d091a 0x2d2405480df007e 0x21843fe885f0d86 0x247422f8721102e))) (q (q (w 0x2e03183d10d1a 0x205c43286a51245 0x15ac2b285fa825b 0x73c03f827084c3) (w 0xa34003815f03d2 0x268449189ff0512 0xeb611787750302 0x29840ff82a50259)) (q (w 0x1b144308dd3045e 0x4b634689a308be 0xc440c1843d0d41 0x1e8c00d822d03fa) (w 0x14dc5ec8241060e 0x1521dbc861102e 0xc4442e840b080e 0x278401f80df0aee))))) (q (q (q (q (w 0x16cc1428185129a 0x1561e88865102e 0x160c4de85971891 0x120c23f83430846) (w 0x1a3435a828f0126 0x21b20c2c9850e76 0x8b40c18aed087a 0x62442e8409080e)) (q (w 0xfc06f85770622 0x614141894d13c2 0xaa43e184b900aa 0x2c22e83b70546) (w 0x218430b87fd0002 0x16c495896f10be 0x98410b400b90ca 0x93c2d989850eca))) (q (q (w 0x4b2005c00b00ab 0x2e2d9800b0dd6 0x2b0403d81c10371 0x3ac4038e6113e2) (w 0x2d4299842b0f3e 0x13c4631412d849e 0x18dc2e7820100f6 0x1b2c0e080df0b8a)) (q (w 0x11dc12782fb13e2 0x692005c00b0abe 0x19140c1c735085e 0x2a0c2c6530c9a) (w 0x1912005c05b0c82 0x2434147824d0156 0x6e60c68806834b 0x1234609407380e6)))) (q (q (q (w 0x3bc001866e8403 0x1b444fd80a30156 0x201c24782428007 0x90c40340ef9022) (w 0x1ff440482bc842f 0x90e00580c90b66 0xbd40ce815d0235 0x2e045ec89ff05ee)) (q (w 0x1d94130868d0d6a 0xfaa08dc24f130a 0x2ac05185a5030e 0x1a343688a450d6a) (w 0x29540d34187849e 0x2d44cd86d1030e 0x93c3fb827f1416 0x15d40c3c8110ffa))) (q (q (w 0x676121800b0192 0xbdc17a82ad08c9 0x1f2435a80ab0146 0x93c34686d1016a) (w 0x1fdc4048dd3045e 0x9fc4088a0b0ffa 0x197439c8954834f 0x90e17d86cf0d6a)) (q (w 0x67400580c9034d 0x2ac0bf828e8193 0x69e0e18184833b 0x68a126c2430d19) (w 0x9fc09d8145007e 0x216209dc0c90016 0x15d43fe885f005a 0xb606486170016))))))) (q (q (q (q (q (q (w 0x31e605839f018d 0xb7c2ff80df1455 0x5164c28765049e 0xa0e42f80010ff9) (w 0x108c316858708f9 0x17ec2ff82a30c02 0x1ad42ac824f14b6 0xab64c287650d1a)) (q (w 0x30a16fc5e10701 0x205c42c81bb045e 0x24c16f8ea7055a 0x543808339019e) (w 0x2c06486170aea 0x11dc01640c3818e 0x7042e08144805b 0x176c44940cf8ab2))) (q (q (w 0x1441a28e750fee 0x51663e88c50802 0x51440f80250485 0x10bc1c486eb0a22) (w 0x6742ff82610b92 0x131c016824f019e 0x1ad422f87530ab2 0x24ac379868d0cba)) (q (w 0xe0400d89850eca 0x30c016c063018e 0x11dc14140c38bc2 0x540678282828b) (w 0x31c2e4801b005a 0xa0a016c0c3073e 0x26143b285ff049e 0x2fbc00a83990846)))) (q (q (q (w 0x2c01683c11442 0xb606180c70ab2 0x30e42f817d10b9 0x217a063c5e106e5) (w 0x5f602a80cf847e 0x14ca11fc0c7005a 0x1d9405a812d1b66 0x514016812d930a)) (q (w 0x1fba063c0c7047e 0x3fc29481270082 0xc9418481670ffa 0xa9415386cf123a) (w 0x102c16082370e5a 0x21743d184f70312 0x9fc40b886110be 0x154020c0c90016))) (q (q (w 0x68401680c7045a 0x512063c0c7045a 0x31c0be80ff825a 0x4ec19740c7805a) (w 0x15d413f885d0ffa 0x49e1e886eb0016 0x26143b282610579 0x4b423b413b849e)) (q (w 0xb640af81a6825b 0x93418d82a5054e 0x19743b2819d04c2 0x2d434689850d6a) (w 0x4b4093417d849e 0x49c37580ce824f 0x36740bc85a6819f 0x21bc36d869b0e8a))))) (q (q (q (q (w 0x36b41c585dd091a 0x13dc58385250a86 0x21640dd80c3045e 0x223c0be885f10ba) (w 0x1d940678015016a 0x261439087531346 0x31c093845f0d1a 0x185c00585750b66)) (q (w 0x1ff2016c02d0192 0x1041168701065e 0x2c2ba827f10ba 0x15400d83d10192) (w 0x10400d81268083 0x1b741b489b08083 0x1bac02a40c38dda 0x1a1a020c0410506))) (q (q (w 0x27c400182a5054e 0x16cc3fb880905f6 0x4fc0a484c7016a 0xb640af818480ab) (w 0xa94153819d04c2 0x1ad432e87650636 0x1543468985049a 0x15612780b50b66)) (q (w 0x8f4596819f1909 0x16cc0e688070d2a 0x229440f824f016a 0x943298182818f) (w 0x31c3ba82a5054e 0x1b1435a865d0eca 0x27c422f868d130a 0x207c452887f05f6)))) (q (q (q (w 0x16cc23b824f00aa 0x2d401681e50aea 0x2e00d800b0082 0x6841c181fd15d5) (w 0x49c020802d03aa 0x3fc02040258016 0xf8a005c0250016 0x2a012c21116d2)) (q (w 0x6d2005c0c90c82 0x85c03184870b32 0x20343fe8cfd01de 0x2c13f80291022) (w 0xe240e38762805b 0x243238857001e 0x2d24361823d007e 0x1a3435a891d0152))) (q (q (w 0x984031899b0e96 0x1064c28765049e 0x17fc1c6844118a5 0x280c749807b0202) (w 0x43440f8b7910fe 0x266c3a5827f0136 0x1d941278261098e 0x2ea02ac00b130a)) (q (w 0x2aec0ff81290b36 0x1fdc4008e531ab2 0x117402a880d100e 0x117c3a987210d8a) (w 0x93c130802d0c2e 0x2c0a289850eca 0x207c1f6887e80ab 0x93c13080010152)))))) (q (q (q (q (q (w 0x34204dc9850eca 0x26c40388010ede 0x98404b805500c6 0x1d9400d8145049e) (w 0xb6016800b130a 0x15656581fd184d 0x219c42f81890622 0x1d2c22f87211cfa)) (q (w 0x26e016800b1336 0x3ec13f80e70129 0x23c40b040958016 0x226204ac0950177) (w 0x25402040c792da 0x25c07d81ff018e 0x1a3432e845f0d8a 0x26c127802d0016))) (q (q (w 0x1041ab88068083 0xb4039802d0136 0x8f40ae83cc805b 0x93c05a868d0d6a) (w 0x1c6c18f80028083 0x182c02087f705f6 0x36c44cd874b077e 0x17fc21782610bf6)) (q (w 0x93c4c287650ab6 0x11dc3b480fd016a 0x2c016852f11be 0x1061198572805b) (w 0xa2039c30719fd 0xa452940958c82 0x31e17d86588137 0x16a064c44110e1)))) (q (q (q (w 0x2162016c02d0c82 0xf741fb803f07de 0x2a5453483430712 0x219c0c086c11596) (w 0x117c3a988651cfa 0x261439d868d1346 0xb4005899b0e96 0x16c375802c80b7)) (q (w 0x3460e489f0819f 0x69405a40e7849e 0x22ec06782430302 0x93c13080e7104a) (w 0x1ad43b2802d00b6 0x2c34689851346 0x1b0c004800e805b 0x2611e80a91692))) (q (q (w 0x1d9c0a1895f0f85 0xb42b087fd0506 0x217c005868d123a 0x9fc0028cfc801f) (w 0x1e5a02dc5750236 0x121c50481fd12d2 0x16a437b87670286 0x1d3400d885c819f)) (q (w 0x2d2c00780630152 0x158442f814507a2 0xa400588170aea 0xa4320802d0ffa) (w 0xdc4416400f8ffa 0xfb4119841481cf 0x440f887f0e36 0x26143b2824f04c2))))) (q (q (q (q (w 0x394c0208e1681df 0x201c3fb880113d2 0x1c84016857501de 0xaac005845f0ea6) (w 0x6ba020c2a7054a 0x31c4f489f103fa 0x10406780630012 0x1c84362856104fe)) (q (w 0x1a3435a891d08be 0xaa40058097049e 0x3c02d85750236 0x3c02d8641005a) (w 0x2543fe4009805a 0x131c1a9404188ee 0x1c6c18f8b2d0006 0x1ad405a8af10c16))) (q (q (w 0x26143b282610d1a 0x57c17d876901fa 0x2c297824f13e2 0x61a001c0090082) (w 0x240168575000a 0xb2a001c0030c82 0xc2412b400582be 0x190412340098ba2)) (q (w 0x93c068813a805b 0x11dc007c003001e 0x25641da838480b7 0x19044348d0d178a) (w 0x8bc54a85d100b6 0x1d4c13f886110ce 0x268c002845f0efa 0x16e001800b0d1a)))) (q (q (q (w 0x2c00780d10a5d 0x25e02d824f0006 0x117c362802d12a9 0x1d1c04b805b0016) (w 0x1ad432e800f00b6 0x1c02001c0030d1a 0x95a005c35d05c6 0x117c15283090ea6)) (q (w 0x29641178dd314c2 0xb6278883c801f 0x201a02dc3590461 0x25e0148811125a) (w 0x27a46ac893101c1 0xb5c68340cf8ba2 0x26143b2892b0e2a 0x346215899b0e96))) (q (q (w 0x2bac1f8822318b1 0x7041c487a303fa 0x17443dc8acb18b6 0x219c432885f1cfa) (w 0x266c3a5845f0ea6 0x1bc6db8d5881c3 0x22aa05dc0bb01df 0x6c05d88a900de)) (q (w 0x1be02e82d501c2 0x3a2400d80ef113d 0x1c5432383891d26 0x3844cd874b1256) (w 0x174037806305aa 0x2804067827680df 0x1fdc4048807101e 0x1cec070806f101a)))))))) (q (q (q (q (q (w 0xb5422f89850ea6 0x228462d87aa80df 0x6c19788488177 0xc04787fb0dee) (w 0x33e037857507a2 0x372070c06f0692 0x234035806d097a 0x158c087856d058a)) (q (w 0x2c0c0e98d250166 0x29bc1c9826d04f6 0x38402e81910ac2 0x1ae04b806f019e) (w 0x1b6035801505b5 0xe2406883a70a65 0x237c0fe855b0c8e 0x14bc05a80150342))) (q (q (w 0x1b6035847700da 0x4ac0d080430ed1 0x1b400180c5002a 0x7f4063404380d6) (w 0x15fc0bb8343043a 0x156c367873b19a6 0x203434689850b32 0xa440887fd101e)) (q (w 0x1ae021864105aa 0x1b62cc8d5f1ca9 0x319c1b2802d0aad 0x105c0fe895106c6) (w 0x202422f875300da 0xa4408880d0fee 0x4ac00a80410c82 0xb602182d500d6)))) (q (q (q (w 0xc02180950ff5 0x31c21586ac8083 0x1ff41ce8559100a 0xa41de801b0136) (w 0x10402181b700c6 0x1ae0218641005a 0x104037c5610779 0x10c320806b005a)) (q (w 0x1041a480c48083 0x1ba035c02d0006 0x10406280430c82 0xb6035802d0006) (w 0xc42080c50dd5 0x1bac3fe4041805a 0x1ae01680438052 0x2012046c3f70fad))) (q (q (w 0xbd406b40958036 0x1a345308dd31346 0x13ec40d4097845e 0xf45f186390f02) (w 0x6c402809b05f6 0x117c362876d0efa 0x2d43fb87fd1022 0x25a035c02900d6)) (q (w 0x207c45580b38392 0xfca063c003114a 0x30ba067c2950826 0x21dc3d18e2707ee) (w 0x21843fe885f10ba 0xb42af856f102e 0x35e375802c81a3 0x1cb40c440d181a2))))) (q (q (q (q (w 0x218401f80590066 0x78a02cc02d045e 0x8c3a6804b023e 0x21843fe885f10ba) (w 0x37601683d1102e 0x37403180590345 0x16cc03587fd10be 0x35c00d80d10aea)) (q (w 0x27e202cc06b0c82 0x18bc1c485c70ab2 0x70c12b8e890b9e 0x276c3a9824b0382) (w 0x27ec0fd8cf30f92 0x207c117899b08be 0x185c016813f03ea 0x14cc17d842b0aea))) (q (q (w 0xb7423b80b50036 0x150a068c05900d6 0x25bc6098409091a 0x1ec49586090766) (w 0x201c65d85231582 0x10ac17d80d11012 0x11dc05a85b307a2 0x190402c801b0a66)) (q (w 0x182436d405980d6 0x1e343c5840702ce 0x99449884f7038a 0x1ee42e88a9514c2) (w 0x219473e8dd310ba 0x1bac002886110ce 0x3a9c3a989a30e76 0x16422f868d130a)))) (w 0x3dc01b005a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8265069188806208651295),(1,1523767),(2,20267261987),(4,7464223872095772292511848276033570),(5,1121523315238363278),(7,3984956117322979098656),(9,8265069188811980013599),(10,1761313),(11,54709796980292424695906351),(12,1121499123901980838),(13,1794255),(14,62871522038249713900306572),(15,7342497225312352008643822783447046),(16,58830852251686),(17,3689560502618242146318),(18,6775072593222726550616138966229006),(20,16644522015),(22,13893058606),(25,130869909538296972857040910),(27,56523960509000859153277068),(28,114363102503057),(29,12987489725866499047456),(30,14021219025409131642933),(32,13893058742),(33,136351924477984),(41,23575307996205114928005135),(42,109415424280251232483418158),(43,9731956782),(44,15772278970),(45,1040448076048335047),(46,13892706350),(47,1053968764426928158),(49,1753174),(50,68462706006793751885177676274103238688),(51,7932536850888888934426),(52,68009715026031669142495374),(53,16644694202),(54,13577857559735992901662),(55,9150639029878819053614),(56,2454424132036369528499849518071830),(57,3689623566208104489000),(58,24696889392),(59,264949393471234821048244518918),(60,409845160357314579),(61,1035951073490583584),(67,58830784421895),(70,932323193627697223),(71,14564114486),(72,1277980),(74,13892272158),(75,252569993336666962727736197152),(76,66526963638304),(77,16644522101),(78,123707273224246),(86,25993897523210070901538822),(89,264949999705086108682261119008),(90,704545),(92,59380809392170),(93,13577857600419466584154),(94,409868250168680467),(95,8121057372),(96,70730425570698803507068954),(97,67797402372311843970821542283622080588),(98,12214255649),(99,579423645094104603249036615712),(100,15052993575242592559183),(101,842268248410013742),(102,127248593081333383692738582),(103,74961924229806287381643406),(105,463918595677175822),(106,10469253151),(108,534855084556336815274632355976),(114,69521536649076471536820255),(115,15053016097089959731289),(118,17530678898132519078739974),(120,27202970916779489044348934),(129,9150639022733335134295),(130,8264934056631018258465),(132,113812742193227),(139,12987489691781638127646),(142,411078048925814595148352666896638757109794),(144,1585320401054195729),(145,1288047087694594070),(146,1288047087694594062),(148,1585320400450592800),(151,103915862761628),(153,91816402411590),(154,70730646931632084994351118),(155,66525755678753),(156,463901001343295505),(158,1040449725315358862),(160,1116992766300389406),(162,123159128260666),(163,10470162465),(165,10201727009),(166,123159195017249),(169,23576710133417695477227543),(170,127005874413600),(173,64383085321286005657092240),(176,569518312461003295929179299866),(177,17780452820771225753503271505069596694),(178,13578425000093626638381),(179,14905419600110310195234),(181,23576673127328011427905551),(182,1058466322848465041),(184,120410617757853),(185,990903529190432916),(186,12081004712),(189,4685749155846524583941656270864415),(197,100616656707630),(198,8265123242996853375006),(200,127005875298350),(201,100066833784879),(202,202317388062737),(203,8043600124601229033504),(204,8486484176286729830430),(208,15033565217),(213,127006882013353),(214,69823841746828046554710062),(216,1117019716349255887),(217,833264898251276334),(219,1058472921126330575),(220,1008926177123106846),(222,123159999791137),(223,15771983918),(229,1342104577880981547),(231,1342130966965354539),(232,842268247806033966),(233,11611234350),(235,67792717120837213158438831358239571999),(237,12550758446),(238,68005435052602008715665439),(239,93469629595694),(246,1058440481707704366),(247,119305132630072),(248,94019452526638),(249,97318121644078),(251,97318390079534),(254,113809185431598),(255,175925551767584),(256,2150183035314669178952618552688715),(257,67707963258539768671485985),(259,111230326043575207766655024),(262,411078048925822023393198867443441444667426),(266,93469830922286),(268,96768433111086),(269,4036739808165791985887622189936601575897423887),(271,8560329705972183662639),(272,1062978718233223214),(274,2454419164255842100553733996929030),(275,10805018672),(276,75263602079690012673384598),(277,1058448728984494237),(284,1035927981263011886),(285,1035930181158748207),(288,3758350353),(298,11289668611578937106450),(299,7464223872398003729398358012690466),(303,102816552271918),(305,1040455772025569327),(307,8523413693780991590447),(308,1441237645819904030),(311,842252847998574622),(312,164379270201350),(313,96768433020974),(314,1058448727910498350),(316,19441987904646748472609581715368853510),(318,123709286916303),(321,1008919578711375904),(325,8634058128869493956638),(328,1044962122311065646),(329,104580385413383373074120735),(330,1117019716349132998),(331,62870489020577737673375791),(334,1040451375120113814),(343,1035941726299537454),(344,299612623036675793368895471647),(346,9150625516330956423214),(349,1117019716349010086),(355,68009751608732953795108895),(356,136901614207129),(358,1013430876934242385),(360,1751939289991757839),(361,113813011087406),(368,963884131992952878),(370,129208053096494),(371,126455716831279),(380,34397790533355212293517456751487737862),(382,391843406298734618),(383,9150517408498549981230),(384,126455045496879),(385,846825948758500339641530048534),(386,202316918300751),(393,69823362217045024662757422),(394,58830784872486),(395,103371644061227081166733334),(396,3689704624953277808671),(398,123707272380444),(400,7708226869975078860560408076746786),(403,1058470169864003630),(404,1058449279075696686),(405,8302021240248908120221),(406,8486488680436583743642),(408,63145794026134199933957385703936958498),(409,1805998431794724936),(410,1058448728715903022),(414,14832836817),(415,1058449279075876910),(416,16617195852106399555694371816975097862),(419,120409074057262),(424,113810863341614),(426,69520835506110756309753871),(429,16617094427677771867898303765843034118),(435,8265069172313534234654),(439,66497856896849516015362202),(442,129207784398894),(443,74961887160647514367918126),(444,58827831894042),(446,5030607102133806601611896508637210),(447,1008909123955466270),(449,1008903634920259617),(450,299614134193882740616442740770),(451,13208927180760709382190),(458,7708226809830834939358811238375458),(459,777516413555760094553382961196),(461,856683826994317094600625569815),(464,1558363124989124634),(465,12148154512),(470,792375328035974368406157058095),(471,436899196801646618),(472,61146942245093446625557282598936764450),(478,9150625516331157872686),(481,1040449725315334286),(487,103370832354941637258575959),(495,1504246261309063238),(496,1504246261309063182),(497,1504246261309030414),(498,7708246691522817406152589749968930),(499,15772467355),(510,299614436351627246215731937314),(513,13651631037323959394354),(518,1013430326775996573),(520,817072465820229513076214587411),(524,940948082461281414502459039778),(528,130872971697813208642543630),(530,1053928081825964123),(534,856757880895007686586643243027),(557,73752592536779443454320793),(559,413),(560,129758144053347),(566,1540279456911474758),(567,1540279456911474710),(569,1540278906820018198),(571,123157785034785),(572,842273747646120104),(599,481935193277063238),(605,6899906535768945041562),(607,50033685356566),(618,123709890822301),(619,1558296054712647754),(620,1558296054712647706),(622,1558295504352788506),(625,128648229552158),(636,104576031436796394391986205),(646,53331615809565),(648,123159127375905),(656,1022436976610304150),(658,1585320400987529296),(659,981897974974750798),(661,8080516178031825715357),(662,102816149545006),(663,128657893703713),(664,3948067150369521066031),(665,123159932780577),(666,119857237147681),(669,960673812940915499691307376719),(670,3579078226799849906202),(673,1585320401323098192),(675,1585320401323032608),(680,8670956116774760177821),(682,9150553435095270105118),(687,1884387),(688,1917155),(694,116562259992721),(699,1058466322848104590),(719,113652235457531251960594505),(726,12987052816778924843040),(751,202317388120111),(752,15906472108),(753,202317119479825),(761,123616613109214510414315552),(776,16645005524),(777,16645005492),(785,12322888955435275247623),(786,767579347320991775760293568543),(787,66527634874397),(788,1121524412870746278),(789,454633859523945114543345161980447652306971),(795,129207784415402),(799,424),(806,14315123789751604543522),(807,222653386473478),(808,224852409729030),(809,15089887040847405711394),(810,55497297290311987246705503494408912910),(811,3449143),(813,1121523313157791913),(815,1693419986183716889),(818,23575750736072334194630662),(828,3514655),(832,10662668463157113323554),(833,3350817),(838,432),(842,3186987),(845,3350827),(847,1117005969499742240),(848,30226724537062931430776866),(851,1558295504687964186),(852,3186995),(855,1117021357562339383),(856,128652524994609),(858,3547447),(859,114861530212022954393804848),(865,10551929453568162258970),(870,247724370401951767),(871,3547457),(872,30790016974870),(873,3858483556694606079812073033871099106724823046),(875,1787984033285242952),(878,1837523629186318408),(881,3318087),(885,3959808032),(889,3514703),(891,127008090284239),(892,15839551643),(899,3514711),(904,58830449360938),(906,3514715),(913,3948040131520535953440),(914,114861309292490270379434082),(923,16949685412547915590730617876287471622),(925,3449191),(926,3481959),(928,927841585306673206),(932,981897974974726225),(933,3416427),(936,27506272499040244306853919),(938,1630361895557619791),(939,113259361976353),(941,247614305093061503704348508178),(944,203417771982898),(946,3449203),(947,1040455773166624921),(948,15033663521),(949,3948067152569081397327),(951,113256207884318),(953,66528238993512),(954,175925887434799),(955,108208011476511041644060702),(956,3221479453),(960,8120926268),(965,1657384043413250121),(966,7785513052),(967,12618554831197564493894),(968,1630431714076123171),(988,7181492266),(996,4026990640),(1000,1747451636638908488),(1009,1012735900393213761052850970642),(1014,4464603015927092903970),(1015,14942272545964605792262),(1023,2140029502325308669958),(1033,1013428126947156118),(1037,7626485627525405692322357379924002),(1040,411077715827796721407849408258558233034758),(1044,1342132619454136363),(1045,17531416866987304116436998),(1048,14942074387581001416719),(1051,111225639894958074438746146),(1053,1013429777355890889),(1054,4464562476382815739938),(1055,175929981050912),(1079,15052993577442018517068),(1080,1837523629186359375),(1083,3689560502618242146321),(1084,30226724577590380878692386),(1093,886440030163260558108099559503),(1095,203424282624101),(1096,11878760480),(1097,30226355597675110175358982),(1114,8523143403577723453454),(1116,118207701319704),(1125,113813011112078),(1128,136354475212833),(1130,1117019166458323040),(1131,4026925088),(1133,1058459725644046478),(1135,126458870415393),(1136,1035907085977788447),(1139,50583642456090),(1140,136353267228750),(1149,1441254139098431518),(1151,53332220182560),(1154,79171347423262),(1155,1711543786435682336),(1156,57494912166266088324436131545224568858),(1157,66528238952536),(1164,66527366348848),(1166,3547423),(1169,11142297321521979711530),(1171,108208011476515446937927710),(1172,175925618925600),(1173,428),(1174,991329),(1176,1612345298024603689),(1177,203417772113970),(1178,79168863993886),(1179,101167352135703),(1181,1540278906014392339),(1184,355810211233259542),(1185,1040440377856114857),(1190,17594266599438),(1194,175925820325936),(1195,3221487645),(1196,1657391190573965353),(1198,66527030894679),(1207,3514721),(1208,3481935),(1210,8120893496),(1211,3416379),(1213,86322065391674),(1218,420),(1220,3481903),(1222,1914056233065988110),(1225,481935193209544730),(1229,416),(1232,463901001410535438),(1233,3547439),(1239,3416445),(1246,7785300018),(1251,12617998514),(1252,53332488618016),(1253,7785373773),(1261,3416411),(1264,17594266632214),(1265,13960339654),(1268,3959816224),(1274,7181500496),(1275,1612355193964904486),(1276,7785431122),(1280,128649773473822),(1281,1053968771675086944),(1285,100063678767134),(1287,16711385121),(1288,16443195571),(1290,66524144861216),(1291,3481969),(1294,123159933321309),(1296,15906513068),(1298,7181303856),(1303,13651072556336153288754),(1305,26391433527334),(1309,522468138336845856),(1310,8486484158686758821927),(1315,102816753819802),(1316,1121530463204606041),(1318,15906611372),(1321,16643956766),(1322,3416435),(1324,66524144853024),(1326,136349642858551),(1328,4026916896),(1330,15772434587),(1334,7785504860),(1342,203423811911730),(1344,3481963),(1348,936862535235256395),(1350,208914390679612),(1354,202317320814639),(1355,14564376787),(1358,13960339611),(1365,119310837670039),(1370,1116992773346951200),(1371,15235342503),(1373,53332220174368),(1376,53332421525578),(1381,199018786078794),(1384,16617195862012035674647215643683971087),(1388,111834788881277648040771600),(1391,1040449725517127830),(1396,1035947775492735126),(1397,96768432914478),(1398,53332421574688),(1403,48384350666774),(1404,8634112167667311427626),(1411,1657384043010449455),(1412,8634058060696819982379),(1413,297137346941367964621597106216),(1414,12766128801387346362446),(1415,1612355193965133894),(1417,100617193595030),(1418,981903480452710598),(1428,1540281106246066198),(1429,13651707627105262387230),(1431,102816485294234),(1436,486432744248049696),(1442,1360178899908419598),(1444,10551929453568162258958),(1446,1842027227269890082),(1448,16617195862012337906097615151594356742),(1452,1612355194233610278),(1464,127005875372078),(1465,851283145185796126),(1468,128657893728352),(1470,127005874331694),(1472,4026990624),(1473,129207784538314),(1474,11031603344631304355874),(1478,129207783759947),(1479,127558851551271),(1482,837770698043064486),(1485,1441278886632980512),(1488,1855536377958367264),(1490,12986944727088460570656),(1494,30225285546890752019488808),(1497,208914994782300),(1504,1378133375638200343),(1506,208915330326620),(1510,120960977551517),(1514,130872972157180921396854798),(1515,102816552403098),(1516,3758489632),(1518,129205234262173),(1521,175929981100073),(1523,463920795304517711),(1528,59485062437019639940397353020015870024),(1530,544988887400505424),(1539,936862535503691847),(1540,17044175241230),(1545,32040223946947669793529928),(1549,9150625516333104226454),(1558,129206576603278),(1559,129206576603281),(1575,1058470169796755610),(1576,206716307046456),(1578,120410886193306),(1583,8486511180284925698087),(1584,113260167282749),(1590,113259361722383),(1594,409871001766641678),(1595,12617969311018801094687),(1597,175925014822941),(1601,6936818044912748806298),(1604,1040455773099507878),(1614,1053968768856514614),(1616,15704367134),(1622,1585320401323024416),(1623,1657391190574424112),(1624,1657391190574424111),(1627,1035941169831927838),(1629,119853277749278),(1637,927841582420713487),(1644,103916131229846),(1645,851282596503937190),(1649,1117021365884239977),(1657,50583642497050),(1660,124806650757288),(1662,136351656124446),(1664,111613048217770),(1667,1558295504688332826),(1669,842273747780321437),(1672,16710893598),(1673,103366643761295),(1676,968374535332282392),(1682,13960339627),(1688,8486430115490425069607),(1690,8265123242997524987979),(1696,936862535234707471),(1702,9150620988537844391975),(1703,100949106358957323512569887),(1704,11437373169657520111647),(1707,175925887361056),(1710,1008919572671488015),(1711,9664077854),(1713,1558296054712688666),(1716,126454038577185),(1734,8043744286519219970071),(1735,481935193746825247),(1736,12027736552154121953286),(1742,747805852612901954708832616486),(1747,128656685768782),(1748,1117005969499996217),(1750,6979977264),(1755,1053962166686457949),(1757,936862535504150543),(1760,13208350699117684908079),(1764,1058459723429658766),(1765,8560329705974331482318),(1769,3758481440),(1773,14020579451587936239676),(1774,56826155070416369027842188),(1776,1058472371437617359),(1777,63777782030386),(1778,10551893420373029634070),(1781,129207784521915),(1783,7181402172),(1786,6936696433977169420381),(1787,1040455771018895529),(1789,166029410254886),(1791,2031713),(1794,1035927976699158551),(1796,102266863534119),(1799,1585320401322639377),(1801,102814739865633),(1806,104580717400684026562592794),(1807,13355924651156800397354),(1811,53332421509152),(1814,104580717454789893985386522),(1821,13208413751161735798863),(1822,463919145969901590),(1826,11141234737),(1827,136349642858526),(1828,58830382293040),(1829,916146359718113035518801985586),(1830,15033630753),(1831,9150553435097082044446),(1832,12322906976431257542670),(1834,1657453312712507422),(1835,12618036867212570648598),(1837,8121049148),(1840,123159932805150),(1847,981863889644036127),(1848,8043744299715104718898),(1850,202317387923503),(1865,13356496678137390432330),(1866,126454307012669),(1868,1693489814768648222),(1869,111834272426527461632000030),(1871,136349643374625),(1872,9150621011624904220705),(1873,1657368647431479341),(1879,47834259308566),(1881,11409670193)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2501412 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x374c004c2650011 0x185c4338b9b045e 0x117c3a986c50aea 0xb434689a3000a) (w 0x2c2404b40d180d6 0xc117807502f6 0x117c3a98575005a 0x15d406880c70036)) (q (w 0xb434689a3000a 0x106020805900f6 0x15b41f9803900b5 0x2024059880e8073) (w 0x15d402087fd0fee 0xb402c800300f6 0x1ee2020c06b0c82 0x11dc02dc52f0392))) (q (q (w 0x1ee020802d00b2 0xb429980eb06f1 0x10402c852f08ee 0x25e03586410036) (w 0x106020807b11bd 0x1042c785971ca9 0x117c519875302ee 0x203c0e4822f0ac2)) (q (w 0x25c3fe802d00b2 0x212a016c06b0c82 0xb400187fb0002 0x194c34d83968003) (w 0x141411a82330186 0x389c4b88977088a 0x266c47f89c913d2 0x201c17d84010c7e)))) (q (q (q (w 0x4c3fb88091002 0x42d9802d0506 0x8445c783e28083 0x104375814480b3) (w 0x17cc0734041805a 0x20243fb8abb13ea 0x1c8c59c82350802 0x203c1418ca105f6)) (q (w 0x4c40388010802 0x6000802d0082 0x1fea009c1bf15d5 0x82020c0290006) (w 0x1664172880f1c12 0x104014880d1022 0x1b4c1298b2a8043 0x249c0cc800d0696))) (q (q (w 0x2014574831700c6 0x276c40487f70042 0x1cf44b8899b14aa 0x204449587070c7e) (w 0xb43fe880d1002 0xae474c400d8052 0x38ec03180219a32 0x200440882e5101e)) (q (w 0xa4406845f0eda 0xb4020863f0e7a 0x8418b406b801a 0x1c1c006809300d6) (w 0x204422f892b0eda 0x360208029005a 0x38ec4748da70ee5 0x8631f873d0b32))))) (q (q (q (q (w 0x10c00086410019 0x343208000801b 0x1fec0aa87fc801b 0x190400680290006) (w 0xcc474c40018002 0x1d4c3b6877d0136 0x204405a845f026e 0x200440487f70002)) (q (w 0x36014880d005a 0xc4c10181f303d9 0x31400a802d0322 0x1060008e4d0006) (w 0xd0c2c6855907f9 0x164027889308da 0x36b41dc85970b4a 0x13c4020822f160e))) (q (q (w 0x1d4c4c489710e0e 0x18fc495813717ea 0x20243fb87fd08be 0x123c016876f1002) (w 0x10600080b5100e 0x4001806f0189 0xacc17a87c88087 0x36b42ea85a5023a)) (q (w 0x10c1178b070392 0x14bc31f8a171312 0xc403876f0082 0x1fdc3fe80011022) (w 0xb401488011012 0x312020c00d0aea 0xc82021c00316fa 0x26c2fc82fb084e)))) (q (q (q (w 0x2d41de85590086 0x4dc00180c50fee 0x1d4c36288011022 0x1d943fe845f0efa) (w 0xa4016800d130a 0x177434040438002 0xae435b850b02a2 0x20f45f1803d0642)) (q (w 0x10c11788fb05f6 0x1b143a9876d0efa 0x4408845f026e 0x200440487f70ffa) (w 0x14e4030802d0052 0x26245a2403d8082 0x10c636863f116a 0x1e6c2028d5f001a))) (q (q (w 0xb40148801007a 0x173c1fb8e74801b 0xd2c02b83868053 0x1cf428880b511be) (w 0xf6000802d0c7e 0x24c5088a491c79 0x15fc14f82990b2e 0x14bc18a855b02ee)) (q (w 0xd2c72682c5007a 0x237c31f873d0a22 0x314006802d016a 0x5c201ec0030002) (w 0x3abc29984230756 0x31411d80931cae 0x14441a587690006 0x237c4958707005a)))))) (q (q (q (q (q (w 0x237c23b805b016a 0x34320803d0002 0x3432081a0807b 0x7b42b040418002) (w 0x2dc4644838303e6 0xf400a802d0322 0xc00080c50082 0x10ac07a85328087)) (q (w 0x9142ff8035020e 0x2e5414c85590112 0x4ac0168c8919b6 0x2d41628769002a) (w 0x15e00180c51c9a 0x44419e8027052d 0x33640448229020e 0x4ac14d825b02de))) (q (q (w 0xc00080c5058a 0x224a001c035001a 0x2c2c7578af7091a 0x14946d685db0352) (w 0x144027876f160e 0x1d44aa82111aba 0x185c0018093045e 0x1d4c39086c50ed2)) (q (w 0x37ec0af8e4d08be 0x26143b2805702ee 0x18fc4c48041007a 0xb40068511016a) (w 0x190400084770086 0xe1678001801a 0x22f2006c1db0001 0x1abc628402d8f72)))) (q (q (q (w 0x1db442988bf19c6 0x2de405c403d88be 0x14343f840419152 0x2021c7b9110a) (w 0x18d40ca405797ae 0x1ac43da88d71c1e 0x16e22f87530e42 0x2020c0411155)) (q (w 0x764000406b861a 0x1ee0f0800080df 0x2044c0f90001 0x3cc000409781ee) (w 0x2ce17480008137 0x205cc2ed0001 0xbac00040c385de 0x3461788000818f))) (q (q (w 0x95206bc003039d 0xc0e540dd8006 0x39e187800081c3 0x2075c00312f5) (w 0x2f7400040ef938e 0x3d6110800081e7 0x207bcc4f0001 0xc3ff40f984be)) (q (w 0x3fe641800081f7 0x2080c0031781 0x32c000410d84ea 0x43e52380008197) (w 0x2088c4790001 0x3404000411b8976 0x49e0018bac823b 0x2096c0031b39))))) (q (q (q (q (w 0x14b4000413b9a16 0x3c600180f08287 0x3b20a2c1d10001 0x2dcc00040ed8006) (w 0x576709800082ab 0x20b7cdeb0001 0xca40004171864e 0x5f619a800082f7)) (q (w 0x20c1c52b0001 0xcfc00041858aa2 0x6261a38000830f 0x200cc0190001) (w 0x344c000419d84de 0x68e1578000833f 0x20d2c0031055 0x18a400041a786ea))) (q (q (w 0x6be39280008353 0x20d6c1ad0001 0x2cbc00041b586ee 0x70e17f80008377) (w 0x20a20e3c36f0001 0x103400041c98006 0x73631280008397 0x20e7c37f0001)) (q (w 0xc00f41d18456 0x601b8000803f 0x2f32001c00300e5 0x16f4656838909e2) (w 0x1c8402185d115f2 0xde31f8a8108be 0x235a021c21502e9 0x17fa039c1e703d2)))) (q (q (q (w 0x27c03f8081193a 0x1ce03980fa83ab 0x10e0dd80cb0085 0x32e3f9850d110d) (w 0xde0658073006d 0xdc3f58eb30ef1 0x494003803f012e 0x27840ea868d123a)) (q (w 0x26143b2805701be 0xdc1b38806806f 0x3400d8057012e 0x156c0d7403785ca) (w 0x14bc3b488df012e 0x18fc3be8a81006e 0x7ba01bc2e508be 0x24c05684830572))) (q (q (w 0x86c092894d00fa 0x5dc008888d0686 0x280c5ac8e3b161e 0x207c43f88ab11aa) (w 0x37fc40388ad1152 0x18fc48e873d1502 0xdc00d827f0d1a 0x62c00c401185ca)) (q (w 0x14343d340738586 0xc9411b81430122 0x60c05c82f303f2 0x1b1403981110036) (w 0x624006808908be 0x6ba008c0370022 0x18fc3be8a810112 0x444558a0308be))))))) (q (q (q (q (q (q (w 0x38ec0de401185ca 0x18fc39e852f11a2 0xb9400888df016a 0x1cc006818280fb) (w 0xdc008876900fa 0x9cc17988908023 0x340448056806f 0x2b617980b280fb)) (q (w 0x2e2065c7b910a1 0xc1444040fb85e6 0x65e3a081968313 0x2784031809315d1) (w 0x1c54346891d1212 0x28543fd41af9256 0x766445887c837b 0x76e2af842b14ca))) (q (q (w 0x19441d7886f0241 0x28405388150cca 0x48c36181251b1a 0x1c84346891d00c6) (w 0x26143b2888f08be 0x48e53280f88243 0x2aec65687910c55 0x1bcc22f87210802)) (q (w 0x62431f8a811256 0x3820f0c45f0ea6 0x1e2c0f387d10d2a 0x1ee42e88e490a02) (w 0x227c4508129195a 0x1d4c390887d1136 0x369c57c40e188be 0x2fc20f1c4010253)))) (q (q (q (w 0x9ac30481270b3a 0x1e342ad812783d2 0x22146d388871bb6 0x69c0c481e1080e) (w 0x117c3be87530abe 0x13dc713863f0e7a 0x7b622e806703cb 0x135c23983d702d5)) (q (w 0x10ac0548b4901d2 0x57c0f680631212 0x13dc205836d03c6 0x1c5401d80e11c4e) (w 0x65c48e87210e0e 0x69c346845f1256 0x440d1855f031a 0xec09f81ce8077))) (q (q (w 0x3a62af81a68077 0xfc54684d10249 0x3a4c0e082390006 0x201c45588a50082) (w 0x117c3be891d1132 0x1b3c0ff863f1502 0x212c00880e90d1a 0xfec568416b8076)) (q (w 0x38f4069875106da 0x21fc69a834b0ed6 0x2a407488ab0346 0x207c44c816b016a) (w 0x212c40388a9114a 0x48a01dc0110076 0x24b40e141238abe 0x4ce1a1813282d7))))) (q (q (q (q (w 0x2fa0b5c00d02d5 0x1aac19984fd0bae 0x167c214843101ba 0x180c41f89f90bf6) (w 0x1db434686cf04fe 0x1d9431f873d08be 0x226445288a9130a 0x2d206eca031156)) (q (w 0x22b450180dd12ba 0x44074816b1132 0x36dc65640dd8076 0x26c0da416b910e) (w 0x387c27c81c10fea 0x22f44518889117e 0x2a0449587151022 0x3a4008892d0c7e))) (q (q (w 0xd3c63a419781ba 0x2d405e801f009a 0x280c69a887f0562 0x207c44c88ab115a) (w 0x65c40388a9114a 0x3a406e863f1502 0x4cc0ef404d8022 0x7f41c481c107ea)) (q (w 0x156c05d8acb0f72 0x235a05dc89f1142 0x1b74350859d169a 0x2b040bb84290b06) (w 0xafc1c483430032 0x10240ba83f107e6 0x7f40a283f7080e 0x36dc02d89c9120e)))) (q (q (q (w 0x1cc41288bb1166 0x1cf43be868d0d9e 0x1d4c31f8a810176 0x16e2af81a708be) (w 0x21c07187db05f1 0xc544a689e10686 0x340bb80930276 0x44415f80190536)) (q (w 0x1840fe814502ea 0x1024093406180e6 0x1ee46f78bb3071e 0x1df427b8acb1c4e) (w 0x18fc540873d08be 0x6543d740dd8ab6 0x117403080dd0ad2 0x49e22f875307a2))) (q (q (w 0x44400682e101a1 0x4ce03981fd028a 0x70417980df0185 0x37bc12288e70187) (w 0x28bc21584f70f72 0xf44093888f01ba 0x2a0405d89850eca 0x69c22f87530c7e)) (q (w 0x2f6206ec05b0abe 0xc2430486a104ae 0x17446f78bb3120e 0x208c45784f71c4e) (w 0x2a0405d805b01ba 0x18fc36787530efa 0x69c30b868d08be 0x1542a340bb8abe)))))) (q (q (q (q (q (w 0x203450081171976 0x16c05d87211502 0x157c0d3845f0c7e 0x5409981a080ab) (w 0xec026805500b7 0xafc00c40558022 0x1cc0e981f102ea 0x235c49880028177)) (q (w 0x18fc39e82370482 0x22a450188a50082 0x226445580610f5a 0x16c02a88071152) (w 0x1342af81a70022 0x10b43f140038076 0x2e941a58e5703ae 0x228444388950802))) (q (q (w 0x1a3448e88251176 0x1c5438386f30e42 0x117c3a981891256 0x19c3c581e48077) (w 0x1d4c22e8da70252 0x2a042ad875508be 0x1c840b580e10c7e 0x7840b0404188be)) (q (w 0x6340708041110a 0x376c0618d628083 0x392c2938129048a 0x1e44168404d90f6) (w 0x32b4728853b017a 0x100455d8391095e 0x2a043b28189009a 0x1d4c3be86f30e2a)))) (q (q (q (w 0x10401d80e10e42 0x117c495863f130a 0x69c0018011031a 0x188c00f403b8abe) (w 0x1d4200fc3910ab6 0x73c1a5842b0722 0x14bc46f85330a22 0x2a0400f4041816a)) (q (w 0x24ac05e863f0de6 0x22644558d3510fe 0x10401d88071152 0x442af81a70006) (w 0x1ac07381748007 0x7e5058e988023 0xee40687b9101d 0x6d401e80fb1cb5))) (q (q (w 0xc92020c0e9001a 0x13604e87df0616 0xc7202ac1bd1021 0x4945a48d8d01c6) (w 0x24ac33c8063129a 0x186065885280b7 0x204205ec0890081 0x48c0d7401f803e)) (q (w 0x2f40d1804101be 0x10622f876d003e 0x278436780a90099 0x73472d40bd8d1a) (w 0xee05a803b005a 0x672061c1c100ad 0x25c04881470262 0x28941ed88848197))))) (q (q (q (q (w 0x5dc01e8e450042 0x3024155803f1aa2 0x76c054837d1d5e 0x3e406f80cb1c5a) (w 0x18fc38a86b50e7a 0x54001892b0d1a 0x68c02080c5016a 0x674036404181d2)) (q (w 0x2002036c80d1022 0x10206ec80d0516 0xa020c0030c82 0xe4421240e18c82) (w 0x10a08bccf31a0e 0x36202ec00d00ba 0xd840c5837b0022 0x2bc2598813053e))) (q (q (w 0x2e0415182b91172 0x340da80b905e6 0xc29c8015065a 0xac02140d98082) (w 0x17406c800d18aa 0x36656c87a88087 0x11e02384050269 0xae445c80af15d1)) (q (w 0x48c07d8b808247 0x442091c1b5002a 0x50c088c1f303ee 0x914725804701b2) (w 0x1d9409180dd01a2 0x14e4021800d130a 0x104074805d0006 0x2782021c0030c82)))) (q (q (q (w 0x24ac33c8125000e 0x3401b80b2800f 0xde02180cb0086 0xfc0fe81251269) (w 0x19e446b822315d6 0x27dc74a40479256 0xbc04d82d30686 0x11a017c1770386)) (q (w 0x3402180df015a 0x17400a82e080bb 0x37202ec0410086 0x24dc4f040dd9c9e) (w 0x1b3c19182a301ba 0x10c06f80ad0d1a 0x3a401b805d001a 0x26c02140378082))) (q (q (w 0xdc03681310122 0xde074845f0ea6 0xbc1708015008d 0x3402180df06a2) (w 0xbe020863f0e7a 0x19e4092803f03bd 0x294c02f40419256 0x45c4c98894808f)) (q (w 0x24457481d9161a 0x278404980890136 0x1cf4495871501be 0x11c01780430c7e) (w 0x1760748037048a 0x32c0ed876106f9 0x11c02e8015016a 0x1d9401b8245005e)))))))) (q (q (q (q (q (q (q (w 0xc31f89850e7a 0x384074804301be 0x1f7c07189928007 0x1fec42988451092) (w 0x1f6427f8a3a805f 0xde67e880514a6 0x10e40284ff19e5 0x4741a88ab707e9)) (q (w 0x3722023c171033e 0x17613981f9004e 0x24c52a8a7d0909 0x2c202fc9e11336) (w 0x10e458a84850966 0x7e437c85e10676 0x190c0208ab704e6 0x26c532803701be))) (q (q (w 0x1f417980f9001a 0x16e01f805a8083 0x16c00982230179 0xdc02080630c86) (w 0x26c03e80df05e6 0x17c031401381f2 0x2adc3218055017a 0x67c1118245021a)) (q (w 0x37c00981870166 0x3e45328559001a 0x214c31388488027 0x26c048804305fa) (w 0xc0e181b100c6 0x158400680f901be 0x24201bc07d0026 0x2bac111809b0ef2)))) (q (q (q (w 0x3e406f8125007e 0x1064958679001a 0x20044c9809b0fb1 0xdc020880f100a) (w 0x3e406f801300fa 0x1a9c04485348027 0x2d406f809b0122 0x4c07c892b0e2a)) (q (w 0xad46fb8b708027 0x29341138556806f 0xac07a86431442 0x33e458981ab1556) (w 0x88c05c82f303f2 0xd4410c81110746 0x158408681bf035a 0xc0098191006e))) (q (q (w 0x6442b0810d004e 0x4e0018013006e 0xae14e87670161 0x1f6201bc6c30525) (w 0x11a01bc0370086 0x3607c800d00ba 0x33cc40281211131 0x1c5401b8063143a)) (q (w 0xac031892b0cf2 0x26c044800d0ac2 0x3e406f800307a2 0x1f6427f8e1c801b) (w 0x1484086402b900a 0x19e40498125007e 0xde06f892b13c2 0xdc4ed83a11b19))))) (q (q (q (q (w 0x37c0dc899b13c2 0xde3208a1d034e 0x3044e480670e91 0x18c06f8641143a) (w 0x19e438a802b0d86 0xdc06f802f1256 0x3e400680890136 0x26c507400d8026)) (q (w 0x36009800d01f2 0x5f40bd811b025d 0x15840d482908057 0x2ec03982190056) (w 0x64400c82bf0366 0x9c00680030026 0x4c00c82bf0366 0xe001800d0322))) (q (q (w 0x204445e81390f6d 0x4e34f8002801b 0x9e09581070ed1 0x37ec107892306a9) (w 0x2624062802b845e 0xc00d863f0026 0x20c44e584108027 0x194c0b386030dda)) (q (w 0x1d41078d4d147a 0x8bc6fd8309060e 0x117c3a98a61000a 0x1a7c1e8863f1312) (w 0x454038402f8282 0x353451e880d1c0a 0x8bc6fd820f1246 0x31405a863f1312)))) (q (q (q (w 0x266c52a8015111e 0x66c009802f0006 0xc2d9806f02ea 0x296403040138382) (w 0x182016c03d005a 0x261432b803d0076 0x7040098003005a 0xc07d8a608027)) (q (w 0x18dc07f402d8026 0x1a4006402f8abe 0x2684657803f1d3e 0xe12006c12b0006) (w 0x2f144ac889f09fa 0x3445e80e50556 0x8bc03a899b135e 0xc2e885df11aa))) (q (q (w 0x3609f845f0ea6 0x8629880211111 0x22f444282ab0761 0x174454a800d0042) (w 0x4c40178091007a 0x8bc0028075003e 0x262401680b5018a 0x117c31f87530eda)) (q (w 0x3fa006c0030026 0x2e1409640138382 0x2e140e4401f83d2 0x1fbc0b3402183d6) (w 0x6c4f08309113e 0x28cc491802b0d9a 0xa9436281ff14c2 0x1d4011804b1ba6)))))) (q (q (q (q (q (w 0x1422f8753045e 0xbcc009863f1312 0xd0426b402b94c2 0x13dc20484070712) (w 0x212c4248b831c4e 0x332c026801b11b6 0x8bc3d0803f0096 0x205442688770046)) (q (w 0x24ac38a855f0056 0x35a015c45f0d8a 0xc1c016c64d0d2a 0x29840ff8dfb0612) (w 0x202440687fb0302 0x1b144c4802b0fee 0xae2d9845f0c7e 0x248a017c0091175))) (q (q (w 0x14179802f0026 0x1d4c1178a611ba6 0x4e31f898908be 0xc5401f808d1995) (w 0x8c54a8acb0416 0x214464e806110a6 0x1d2c0098815109a 0x4e22f87531336)) (q (w 0xe2401bcdbb1001 0xd0c1fb83d30422 0xc5454a822f1596 0x1fec40781811402) (w 0x1d4c4c48013101a 0x266c22f863f0e96 0xa22009c6170056 0xa015c249054a)))) (q (q (q (w 0x342009c00d0026 0x190462f403b8382 0x91401d403d8006 0xf41478dfb0077) (w 0x31405a80a9027e 0x261432b863f1312 0x14fc68840418006 0xa9c0108e750c7a)) (q (w 0xeb40158dfb0636 0x1fdc404880d0302 0x26bc06285b30082 0x117c3a986c51336) (w 0x261432b863f1312 0x190429740218006 0x94402580770083 0x37ec1478211054e))) (q (q (w 0x1d401e8d510056 0xc054822f027e 0x117c3a980c5016a 0x261432b863f1312) (w 0x32dc1fb8d40807b 0x8bc56582110686 0x28040c08315152a 0x8401e880d101e)) (q (w 0x18fc3a587531312 0x2d4001899b08be 0x360068013018a 0x4e10582050065) (w 0x6ea010c1c10375 0x37ea019c00d00f6 0x298449482a7003e 0x54c0b1401f845e))))) (q (q (q (q (w 0x159c0af859d0632 0x18fc39e8dc106d6 0x7a40168181062a 0x141538dfb00ea) (w 0x1b141178a611252 0x18fc4c4845f0ea6 0xf612e802d8302 0x298449482ab005d)) (q (w 0x1b1401e8823045e 0x17fa017c45f0ea6 0x1dc128828f0102 0x8bc6fd89a1010e) (w 0x28040c08dc10b3a 0xbc404880d101e 0x18fc39e898904ba 0xbe4c287650cae))) (q (q (w 0xd0c1fb8a890e21 0x2d6458789190416 0xf601f863f0e7a 0xfdc1c48c070629) (w 0x18454a8acb0026 0x214c011803f1996 0x213442887fb193a 0x2a04019802f102a)) (q (w 0x117c31f868d0ea6 0x28ca009c00d0006 0x263431f402f8302 0x10e13880d68067) (w 0x332a010c021005d 0xbe001803f0aee 0x35a404880350001 0x4ac40688e10262)))) (q (q (q (w 0x312000c00d0026 0xc00680130042 0x6001822f0002 0x8943db400d87ce) (w 0x4e022879d0f5e 0x7fc15282851041 0x864948d57045e 0x117c3628823115e)) (q (w 0xc003863f1312 0xb2023c0df13c2 0x75402381810056 0x195c00080df13c2) (w 0xc00689850eca 0xf741fb80368057 0x2b2c54a89a10712 0x60418a8343045e))) (q (q (w 0xac406880f1402 0x18fc540845f0ea6 0x2082015c003001a 0x8bc105893104ca) (w 0x1b14030892914c2 0x1cec34689a308be 0x213440a8c9d130a 0x1c09281d510a2)) (q (w 0x1d9401587fb13c2 0x37c3468985123a 0x1e0018001001a 0x18c1e188810041) (w 0x27843618093013e 0x1b14028804b007e 0x268c002891d08be 0x5940b3400d8d1a))))))) (q (q (q (q (q (q (w 0x82414640218e8a 0xb613380028057 0x8a01bc6cd0421 0x11e001884d102a) (w 0x1361d5807b0b91 0x10bc49d8d9118ed 0x1d401086e31062 0x1c1c4d18753000a)) (q (w 0x1a3422f82a7054a 0x8bc6e98a611256 0x2a44a640218096 0x2964010405580c6) (w 0x2ad435a802a8043 0xda015ca5d0d1a 0x1a344a689a3045e 0x11842fd40378006))) (q (q (w 0xcc10882810382 0x374c53085cf0c62 0x1a344d1800f045e 0x1fdc02dc9850eca) (w 0x1c2ba8003006e 0x84c0f3804280bb 0x2144de40438422 0x59c00f88310502)) (q (w 0x177415382a50c62 0x374c53086cf1346 0x15d4346800d001e 0x1c02888191102) (w 0x17e02e80030b66 0x190418480651ab9 0x15d430b8d57045e 0x1d4c00188010fee)))) (q (q (q (w 0x117c34686cf0282 0x17402f80070006 0x20646d3800e80bb 0x1c2ba803700a2) (w 0x3a01bc05d0006 0x1c02fc5751942 0xdc02e87f70006 0x17fc1438042806f)) (q (w 0xb456f85590846 0x2a4052800500c6 0x268c3b28093013e 0xc3468985129a) (w 0xb402a40438b66 0xaa016c0430ac2 0xdc001800b027a 0x82005c03f000e))) (q (q (w 0x2c031800307a2 0x15d4001800d023e 0x2e0038037005a 0x23fc402816d1209) (w 0x1bdc403848715da 0x232a006c1b706ba 0x9a402d8185007e 0x1a3436787f70aea)) (q (w 0xe9400580070006 0xa046f14021806e 0x374c1838631003e 0x268c367800f1aae) (w 0x200c01088050d1a 0xdc2ba8003001a 0x2c00388090fee 0x1fdc02f400d8b66))))) (q (q (q (q (w 0xc005800d000e 0xc66580468017 0x1f7a006c00b0ff6 0x8c63d802f012e) (w 0x1b3c42688150ff6 0x135a007c0030d1a 0xdb420384891826 0x389c27b8aed0856)) (q (w 0xf44426800f1092 0x1bdc031892b0e2a 0x2c0478007001a 0x31ec3ef400f8b66) (w 0x3c425801f813a 0x2c001868d0d9e 0x169443c85ac801f 0x29842ef84090012))) (q (q (w 0x25bc1178a951252 0x1d4c34686cf1256 0x212c010c5d108be 0x18c42688150aea) (w 0x7c429808f0dee 0xc34686cf001e 0x1e0058007001a 0x298417980f318c1)) (q (w 0x36161865a8017 0x14434684211281 0x63c0378174801f 0xa6c15080d1021e) (w 0x3e117800e803f 0x2e00380030016 0x1f64015c2f301e5 0x2c117895714c2)))) (q (q (q (w 0x1d4c004400b8006 0x2622f8dd314c2 0x3c40c822f110e 0x2c00180070aea) (w 0x182436e402d8c2e 0x24c443c8b4d14da 0x156c5d0873b0812 0x26146e98a61144a)) (q (w 0x206443f888708be 0x8bc00788851102 0x2c0018007005a 0x29b415b8878805b) (w 0x221c6e98a610132 0x206443f888911d2 0x1c016800f1102 0x1904016c00b0006))) (q (q (w 0x29b404d8df4805f 0x1f1c0ac860318c2 0x29843d382b905e6 0x222444388771ba6) (w 0x1c00788811032 0xbc016800b0006 0x1fdc30b8008801f 0x8bc005880f0013)) (q (w 0xb62ba8003001e 0x28945a680c90ec1 0xbcc0778245178a 0x29843be8765056e) (w 0x204422f89851ba6 0x200440487f7005a 0x3c117800b101e 0x3924688402d8006)))))) (q (q (q (q (q (w 0x2f52017c003045e 0x246440183db015e 0x20447238777161e 0x26146e9873b005e) (w 0xb4406855b0d1a 0x3c400880f045e 0x2e00380030016 0x1d82007c02b0121)) (q (w 0x12c11280850106 0x26143b289e1129a 0x1fc04089bc8057 0x298463d800e805b) (w 0x3e34686cf0006 0xbe2b385690bbd 0x2e201bc0a100f1 0x37ec0e080910136))) (q (q (w 0xa8c179801902ee 0xc6e98a6118f6 0x1c34689a30d9e 0x15641228a7c8087) (w 0x7e60d801f15be 0x11e00d888f0045 0x49400280df003e 0x19e44d187650126)) (q (w 0x24ac3468985129a 0x2c00380430006 0x30b401485c8803f 0x1d4c00183a900f6) (w 0x2c00f803f08be 0x26143b28046803f 0xc34689a3000a 0x8341fb8ea28053)))) (q (q (q (w 0x99411781c11a4a 0xac0168224808f 0xae02588970c06 0x8645080211131) (w 0x3abc08f863319e5 0xe419b82950686 0x26143b280d91bc6 0x156215803f0362)) (q (w 0x8402a80370349 0x9fc6e98a6104ca 0x223c022802b0096 0xa44c287650036) (w 0x1a344d180050aea 0x8600185610362 0x105c0238a9d0171 0x99417981a501b2))) (q (q (w 0x1d4c13f8dd314c2 0xd0c49d804b08be 0x1c1c01f8021019e 0x223c022802b1256) (w 0xa44c287650036 0x1a344d180050aea 0x7c00185610362 0x7e02180070016)) (q (w 0x862af83a902dd 0x280c011822f0079 0xbc45488ab115a 0x72014c45f0ea6) (w 0x105c0ab803500d2 0x180c0168078803b 0x7400987b70f56 0xfc0258c7b0122))))) (q (q (q (q (w 0xbc43b86cf0046 0xa441d845f0ea6 0x6c00180051bfe 0x7634689a30042) (w 0xd403480171bb9 0x5e04d800302ae 0x12c00980370f55 0xbcc63d8091002e)) (q (w 0x8c530803f0056 0x37fc01488770d9e 0x1d9400e888f000a 0x1a344d1801b130a) (w 0x10c00f80030042 0x8bc00440138016 0x168c27d86dc8013 0x39545e28b4d1396))) (q (q (w 0x2440882b714a6 0x1d4c3be801b100a 0x8bc22f8dd314c2 0x4c40788090fee) (w 0x3c00585750006 0x714043835a8013 0x16146fd82110b36 0xa7a00bc22f0b02)) (q (w 0x5c0bb80190aaa 0xa8c40487f708ba 0x91407740179262 0x5c401801b1d36) (w 0x374c530826505e6 0x1a344d18a0107a2 0x20344c287650e76 0x4c007880f0012)))) (q (q (q (w 0x1e003800b0006 0x94421784031275 0x8440bb817f01e2 0x2a42888d5d1bca) (w 0x268c49587070cf2 0x2d44c287650d1a 0x1a344d180050c82 0x8bc098813f098e)) (q (w 0x17b2004c003000e 0x164c34c85970392 0x5dc0bf83430c9e 0x10b401982111d5e) (w 0x14442998d5d0856 0x1c5438386790152 0x1d4c34689a31256 0x1432080b508be))) (q (q (w 0x8bc004868d1346 0xc00380c5027e 0x1c444440098b66 0x7343e4400b90fa) (w 0x3442e08262801f 0x3abc035834304b2 0x144c2118bcd038e 0x24404b86430396)) (q (w 0x2d406280a90256 0x1c09880090006 0x8bc155800e8027 0x1ad405a80031146) (w 0x13c4166400f8d1a 0xd3439b84d707c2 0x10ac2168eaf06d2 0x1446f280df001e))))))))) (q (q (q (q (q (q (q (w 0x1c1c37986790256 0x268c002892b0e2a 0x117c3a9802f0d1a 0x261406684870006) (w 0xe1200bc0b50152 0x122c12481790fda 0x1b446a889cb0c42 0x8bc474887d1112)) (q (w 0xbc32180171b52 0x1d4c3b680cd000a 0x117c4c289a30d6a 0x2a400480130d1a) (w 0x15d400380b5018a 0x30c01940098006 0x19043b48d5d012e 0xc003813f045e))) (q (q (w 0x2f3401880568027 0x24404b86430a26 0x4e00381310026 0x19042888d8f0a65) (w 0x7600380b50082 0x21f46d389cb0709 0x35440bc8017045e 0x190c08182ab0c06)) (q (w 0x140178013003a 0x117c4d186b50ea6 0x31400180090d1a 0x262ba8007016a) (w 0x2d4432a83b509ad 0x242009c34d0eb6 0x19046d44017812e 0x1446ae8d311aa2)))) (q (q (q (w 0x4fc3468c090d6a 0x1c05a80c50152 0x2400080df0006 0x60c00686428013) (w 0x357411780330382 0xa5200ec13f0ed2 0x23a420d85f90ab2 0x1441f0401f8eae)) (q (w 0x121c19583f7003e 0x4ac757846f0686 0x2f341c481cb0846 0x24ac38386f30a26) (w 0x7e05a89850eca 0xf841fb8a970aad 0x861c480150256 0x23a4019803b1379))) (q (q (w 0x7c08c8021045e 0x108c5e6892b0de6 0x24432081cb0a26 0x1c0988017003a) (w 0x6200bc0030012 0x5dc3218019858a 0x39346ae822f0422 0x7609f868d1346)) (q (w 0xc00380090c82 0x8606a8006803f 0x91464485591265 0x5dc075801501a2) (w 0x8bc01982110382 0x1d9434689a31146 0x111426b4023930a 0xda41a680130e6e))))) (q (q (q (q (w 0x1c5437984bf1d5e 0x1952009c42b1256 0x1cdc27d834503ba 0x44c05384dd11ce) (w 0x8c215842d0026 0x1c1c37986790aea 0x268c002892b0e2a 0x26143b2888f0d1a)) (q (w 0x7c0108015016a 0x240018017003a 0xaec14c401d800e 0x17e40bb82450ab2) (w 0x23a4108842b1ce2 0x5400e822f10fa 0x26143b2868d1346 0xc00b801f016a))) (q (q (w 0x2a00ec0070012 0x740288119022a 0x26143b2888f003e 0x2d400a8003002e) (w 0x3152005c575000e 0x25c02880d30712 0x5446f87690a22 0x11440b94017816a)) (q (w 0x72c2898c55086e 0x4ac00b8021012e 0xc0058007002a 0x6418080da802f) (w 0x23440498487058a 0x14cc1588e5717ce 0x4ac46f85111c9a 0x1d94447892b0e0e)))) (q (q (q (w 0x7600a80b5130a 0x228c6a78b8d1961 0x2d400a889f1116 0x44c1be401f8abe) (w 0x2d449587070606 0x29c39b84dc8047 0xac400981370226 0x7c215842d0046)) (q (w 0x1bcc33c80510c82 0x1d4c49587150e0e 0x1d94447873b08be 0x1400e8015130a) (w 0x5c05a868d1346 0xc00380090016 0x23a41f288888027 0x7400988850c82))) (q (q (w 0x1df43b28005111e 0x26144d187530eda 0x5400b868d08be 0x2c0048007016a) (w 0x2e00d80098006 0x1ac31685ab19f1 0x180412280c70592 0x98c2ac85f90bfe)) (q (w 0xd0c4c2876503a2 0x4e05a842b1d5e 0x302426e803f0211 0x98a00bc92b0e2a) (w 0x5c06f80130ac2 0x31dc75784870686 0x1da400480c50152 0x1c1c299842b1c9a)))))) (q (q (q (q (q (w 0x1c05a80031256 0x22c01340138016 0x53401c80350136 0x24009800d0022) (w 0x1c72687690342 0x4e18d83848023 0x3a008c0110c85 0x8bc019400f81d6)) (q (w 0x17fc12280d10382 0x98c4c287650ab2 0xd0c00b80df022a 0xc007842b1d5e) (w 0x2c05a80c50152 0x8400380090c82 0x105c617400f8022 0x56c22d401d9cde))) (q (q (w 0x121c20b827d0296 0x11b416384d50126 0x4ac1a183591d5e 0x10ac49587070012) (w 0x250a00fc007016a 0x156467c85ff048a 0x16540c781748047 0x1ac309801f0046)) (q (w 0x1d9432080f301ce 0x3c00e842b130a 0x2400580110042 0x4a007c007016a) (w 0x2f1472d83b512b2 0x22841178a950ba2 0x117c3be87531146 0x223c34689a3000a)))) (q (q (q (w 0x4e00a89850eca 0x184c22c806b0215 0xd6400f84d50c22 0x1c00486410256) (w 0xa5420989e2803f 0x8c04d801e8047 0xc00785610026 0x4401086410016)) (q (w 0x5a007c0070012 0x412008ceaf0686 0xc04173814d006a 0x2a406f8010802f) (w 0x3c00480c50002 0x2d400585330856 0x5c00c4011800e 0x240018011002f))) (q (q (w 0x39343b481a1001e 0xe544854011800e 0x4420c88d0803f 0x1df43b6875311be) (w 0x26143b2888f08be 0x1a344d18005002a 0x2c00380b5001e 0x7400940058006)) (q (w 0x157c6f040118006 0xd0c4f14013802a 0x2a54103401d858e 0x841fb801c8043) (w 0x19040088013045e 0x117c3a98009000a 0x1c05a8003001e 0x173c02640058016))))) (q (q (q (q (w 0x117c4078753160e 0x1411788071c92 0x94413c40098006 0x17fc23683df06ca) (w 0x15641a1835f0bf2 0x10ac0c9821f0b26 0x1d9449587070de6 0xd414b400b930a)) (q (w 0x33ca007c12b0006 0x17fc12880ed1cc2 0x1fdc00a8dcb0ab2 0x1d9400288050856) (w 0x4600380b5130a 0x540058169001d 0x1da40d088090fee 0x13c008803f100a))) (q (q (w 0x1bcc34689a300b2 0x2d46d685971256 0x20043b78009045e 0x201c0a48003018a) (w 0x138a004c005000e 0x1da4006815501e6 0x190c005c003045e 0x201c3b780070012)) (q (w 0x14f40cc4009800a 0x5406f8097100a 0x1ec07b400d816a 0x640bb8315101e) (w 0x4002880d0abe 0x150c2ed8200801f 0xf3a008c5ef0a4a 0xe2400883f70a82)))) (q (q (q (w 0x20242d98e611582 0x25bc383822f100e 0xc22f87531256 0x6c402842b07a2) (w 0x4600380b5000a 0x28c05580ed0735 0x98c1a184730f1e 0x1fdc06280110ac2)) (q (w 0x1c5438388070292 0x201421580031256 0x1c05a80050036 0x2ca402982108023) (w 0x39842a0817709b2 0x10ac008800b0032 0x39343fb801b100a 0x141178807029e))) (q (q (w 0x268c49587150e0e 0x1c05a80030d1a 0x26004864307a2 0x32dc006800f1d41) (w 0x1da440380b50ede 0xc00280071c9a 0x574000400b8012 0x140048007100e)) (q (w 0x1da400b81a08003 0x2c0008dff1c9a 0x201c00380030012 0x263208001800a) (w 0xc2c31d850b0641 0x8bc3fb87d914a6 0x1df43a9868d0d9e 0x14408800308be))))))) (q (q (q (w 0x1eec723865e8017 0x176c2f7400d9022 0x1a0c33f86d710e2 0x26f4080846e801f) (w 0x3c245842712ea 0x24ac383867d0d52 0x178a007c45f0ea6 0x5440248405004a)) (q (w 0x294c00680b7001e 0x204409b800b01fa 0x14e440488010012 0x24ac379822f0002) (w 0x1db43a9868d1346 0x2d4001800508be 0xed405f4009800e 0x1fb432986dd106e))) (q (q (w 0xc24249848b0b4a 0x1dd44ba8621060e 0x13ec04a400b845e 0xc6c35b87811036) (w 0x204400582b3056e 0x1fdc004864114a6 0x1b3c11780011012 0x1df43b687530d1a)) (q (w 0x2d4001800508be 0x7c4084003800e 0x20343208a531d32 0x1d4c3b6877d0006) (w 0x1fdc00380b508be 0x80051012 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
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
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  intro h31 h32 h55 h56 h57 h59 h61 h62 h69 h73 h79 h95 h96 h97 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u121 := (R u57 Z2912 57)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2501412 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3969 u79 79),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u82 Z1121 82),(R u56 Z2019 56),Z2965⟩,⟨⟨(R u1 Z421 1),Z4106,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1343,(R Z2220 u123 123),Z3473⟩,⟨Z707,(R u62 Z1509 62),(R u62 Z2341 62),Z3716⟩,⟨Z935,(R u98 Z1838 98),(R (R Z2616 u55 55) u59 59),Z3875⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z4002,(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,(R (R Z1181 u95 95) u119 119),(R Z2063 u120 120),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z525,Z4128,Z525,Z525⟩,(R (R Z1393 u95 95) u123 123),Z2242,Z3539⟩,⟨(R Z745 u31 31),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R Z2381 u126 126),Z3758⟩,⟨(R u18 Z974 18),(R u69 Z1887 69),Z2656,Z3901⟩⟩,⟨⟨⟨Z305,Z4034,Z305,Z305⟩,(R (R Z1233 u96 96) u120 120),(R u34 Z2122 34),(R u128 (R u127 Z3296 127) 128)⟩,⟨Z590,Z1428,Z2269,Z3596⟩,⟨Z788,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2453,Z3793⟩,⟨Z1023,(R u98 Z1937 98),Z2745,Z3923⟩⟩,⟨⟨⟨Z353,Z4057,Z353,Z353⟩,(R u18 Z1293 18),Z2172,Z3351⟩,⟨Z621,Z1478,Z2309,Z3644⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1795 u67 67) u97 97),(R (R (R Z2539 u81 81) u97 97) u121 121),Z3833⟩,⟨(R u69 Z1069 69),(R Z1982 u55 55),(R (R Z2805 u120 120) u126 126),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z3973 u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1135,(R u56 Z2028 56),(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z497,Z4112,Z497,Z497⟩,(R (R Z1363 u31 31) u59 59),Z2224,Z3491⟩,⟨Z719,(R u62 (R u32 Z1515 32) 62),(R u62 Z2345 62),Z3724⟩,⟨Z941,Z1852,Z2630,Z3880⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),Z4017,(R u69 (R u65 Z232 65) 69),(R u69 (R u65 Z232 65) 69)⟩,(R u32 Z1187 32),(R u57 Z2070 57),(R u128 Z3115 128)⟩,⟨⟨Z531,Z4135,Z531,Z531⟩,(R u32 Z1400 32),Z2250,Z3553⟩,⟨(R Z750 u31 31),(R u34 (R u1 Z1663 1) 34),(R u63 Z2392 63),Z3762⟩,⟨(R u18 Z985 18),(R u69 Z1894 69),Z2681,Z3907⟩⟩,⟨⟨⟨Z310,Z4040,Z310,Z310⟩,(R u57 Z1239 57),(R u34 Z2134 34),Z3319⟩,⟨Z596,Z1440,Z2277,Z3616⟩,⟨(R u32 Z793 32),Z1754,(R Z2460 u64 64),Z3801⟩,⟨Z1038,(R u98 Z1944 98),(R (R Z2750 u119 119) u125 125),Z3929⟩⟩,⟨⟨⟨Z392,Z4063,Z392,Z392⟩,(R u18 Z1305 18),Z2183,Z3424⟩,⟨Z631,(R (R Z1495 u95 95) u125 125),(R (R Z2325 u111 111) u125 125),Z3661⟩,⟨(R u82 Z906 82),(R u34 Z1801 34),(R u34 (R u18 Z2560 18) 34),Z3841⟩,⟨(R u18 Z1081 18),Z1991,(R u56 Z2878 56),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z3979 u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1154 u31 31) u55 55),Z2041,(R (R Z3012 u121 121) u126 126)⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4117,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,Z1370,Z2230,Z3498⟩,⟨Z723,(R (R Z1548 u96 96) u126 126),Z2357,Z3735⟩,⟨Z961,Z1866,(R Z2644 u123 123),Z3884⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),Z4023,(R u69 (R u65 Z239 65) 69),(R u69 (R u65 Z239 65) 69)⟩,(R u56 Z1192 56),(R u57 Z2083 57),(R u62 Z3195 62)⟩,⟨⟨(R (R (R Z559 u67 67) u73 73) u79 79),Z4142,(R (R (R Z559 u67 67) u73 73) u79 79),(R (R (R Z559 u67 67) u73 73) u79 79)⟩,(R u32 Z1406 32),Z2255,Z3575⟩,⟨(R u32 Z780 32),(R u34 Z1719 34),(R u63 Z2399 63),Z3771⟩,⟨(R u82 Z1000 82),(R u34 Z1910 34),(R Z2699 u120 120),Z3911⟩⟩,⟨⟨⟨Z320,Z4044,Z320,Z320⟩,(R u57 Z1251 57),(R u98 Z2152 98),Z3327⟩,⟨Z607,Z1452,Z2285,Z3620⟩,⟨Z799,Z1768,(R u128 Z2478 128),Z3823⟩,⟨Z1051,Z1958,(R u62 (R u56 Z2755 56) 62),Z3933⟩⟩,⟨⟨⟨Z401,Z4085,Z401,Z401⟩,(R u82 Z1322 82),(R Z2195 u59 59),Z3460⟩,⟨(R Z643 u5 5),(R (R Z1499 u95 95) u125 125),Z2329,Z3684⟩,⟨(R u82 Z912 82),(R u34 Z1813 34),(R u98 (R u82 Z2586 82) 98),Z3860⟩,⟨(R u18 Z1094 18),(R (R Z2008 u111 111) u119 119),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3955⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3993,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R (R Z1177 u95 95) u119 119),Z2052,Z3086⟩,⟨⟨Z518,Z4124,Z518,Z518⟩,(R (R Z1389 u95 95) u123 123),Z2236,Z3524⟩,⟨Z729,(R u32 Z1617 32),Z2368,Z3745⟩,⟨(R (R Z969 u67 67) u81 81),Z1880,(R u56 Z2652 56),Z3896⟩⟩,⟨⟨⟨(R u69 Z277 69),Z4027,(R u69 Z277 69),(R u69 Z277 69)⟩,Z1211,(R (R (R Z2115 u73 73) u97 97) u121 121),(R (R u62 (R Z3199 u61 61) 62) u64 64)⟩,⟨⟨Z572,Z4150,Z572,Z572⟩,(R u32 Z1413 32),Z2259,Z3589⟩,⟨Z784,(R u98 Z1737 98),Z2435,Z3786⟩,⟨(R u82 Z1010 82),(R u34 Z1922 34),(R (R Z2721 u55 55) u61 61),Z3918⟩⟩,⟨⟨⟨(R u69 Z330 69),Z4053,(R u69 Z330 69),(R u69 Z330 69)⟩,(R (R (R Z1285 u73 73) u81 81) u121 121),(R u98 Z2163 98),Z3335⟩,⟨Z615,(R (R Z1469 u31 31) u61 61),(R Z2299 u61 61),Z3637⟩,⟨Z821,Z1778,Z2488,Z3829⟩,⟨Z1058,Z1963,(R u62 Z2762 62),(R Z3940 u79 79)⟩⟩,⟨⟨⟨Z405,Z4099,Z405,Z405⟩,(R u82 Z1331 82),Z2205,Z3465⟩,⟨(R u69 Z664 69),(R u32 Z1503 32),Z2333,Z3694⟩,⟨Z922,(R u98 Z1828 98),Z2598,Z3866⟩,⟨(R u82 Z1113 82),Z2013,(R (R (R u57 Z2933 57) u59 59) u61 61),(R Z3963 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R Z3970 u79 79),(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,Z1129,Z2020,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u1 Z423 1),Z4107,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1344,(R (R Z2221 u111 111) u123 123),Z3475⟩,⟨Z716,(R u62 Z1510 62),Z2342,Z3718⟩,⟨Z936,(R u98 Z1839 98),(R (R Z2619 u55 55) u59 59),Z3876⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z4005,(R u69 (R u65 Z226 65) 69),(R u69 (R u65 Z226 65) 69)⟩,Z1182,Z2064,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z528,Z4131,Z528,Z528⟩,Z1394,Z2245,Z3540⟩,⟨(R Z747 u31 31),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R u63 Z2385 63),Z3759⟩,⟨(R u18 Z981 18),(R u69 Z1888 69),(R u56 Z2664 56),Z3902⟩⟩,⟨⟨⟨Z307,Z4036,Z307,Z307⟩,(R (R Z1234 u96 96) u120 120),(R u34 Z2125 34),(R u128 (R (R (R Z3316 u96 96) u120 120) u126 126) 128)⟩,⟨Z593,Z1429,Z2272,Z3613⟩,⟨(R u32 Z789 32),Z1746,(R Z2456 u64 64),Z3794⟩,⟨Z1025,(R u98 Z1938 98),(R (R Z2747 u119 119) u125 125),Z3924⟩⟩,⟨⟨⟨Z362,Z4058,Z362,Z362⟩,(R u18 Z1297 18),Z2174,Z3384⟩,⟨Z622,Z1479,Z2320,Z3649⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1796 u67 67) u97 97),Z2541,Z3835⟩,⟨(R Z1071 u81 81),(R Z1983 u55 55),(R u56 Z2871 56),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z3974 u79 79),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1141,(R u56 Z2031 56),(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z498,Z4114,Z498,Z498⟩,(R (R Z1364 u31 31) u59 59),Z2226,Z3493⟩,⟨Z720,(R u62 (R u32 Z1516 32) 62),(R u62 Z2348 62),Z3726⟩,⟨Z948,Z1854,Z2636,Z3881⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z4018,(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,(R u56 Z1189 56),(R u57 Z2076 57),Z3117⟩,⟨⟨Z532,Z4136,Z532,Z532⟩,(R u32 Z1401 32),Z2252,Z3559⟩,⟨Z777,(R u34 (R u1 Z1666 1) 34),(R u63 Z2394 63),Z3763⟩,⟨(R u82 Z997 82),(R u69 Z1898 69),Z2682,Z3908⟩⟩,⟨⟨⟨Z317,Z4041,Z317,Z317⟩,(R u57 Z1242 57),(R u98 Z2145 98),Z3321⟩,⟨Z599,(R Z1442 u96 96),Z2278,Z3617⟩,⟨(R u32 Z794 32),Z1763,Z2472,Z3803⟩,⟨(R Z1044 u5 5),(R u98 Z1948 98),(R Z2751 u125 125),Z3930⟩⟩,⟨⟨⟨Z398,Z4079,Z398,Z398⟩,(R u18 Z1306 18),Z2185,Z3437⟩,⟨Z634,(R (R Z1496 u95 95) u125 125),(R (R Z2326 u111 111) u125 125),Z3663⟩,⟨(R u82 Z907 82),(R u34 Z1802 34),(R u34 (R u18 Z2561 18) 34),Z3854⟩,⟨(R u18 Z1083 18),Z1997,(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3952⟩⟩⟩,⟨⟨⟨⟨(R Z162 u2 2),Z3981,(R Z162 u2 2),(R Z162 u2 2)⟩,(R (R Z1155 u31 31) u55 55),Z2042,(R (R Z3013 u121 121) u126 126)⟩,⟨⟨Z512,Z4118,Z512,Z512⟩,Z1375,Z2231,Z3505⟩,⟨Z725,(R (R Z1549 u96 96) u126 126),Z2359,Z3737⟩,⟨(R (R Z964 u67 67) u81 81),(R Z1874 u5 5),(R (R Z2645 u119 119) u123 123),Z3885⟩⟩,⟨⟨⟨(R u69 Z244 69),Z4024,(R u69 Z244 69),(R u69 Z244 69)⟩,(R u56 (R u32 Z1197 32) 56),Z2086,(R u62 Z3196 62)⟩,⟨⟨(R (R (R Z560 u67 67) u73 73) u79 79),Z4143,(R (R (R Z560 u67 67) u73 73) u79 79),(R (R (R Z560 u67 67) u73 73) u79 79)⟩,(R u32 Z1407 32),Z2256,Z3578⟩,⟨Z781,(R u34 (R Z1729 u2 2) 34),(R u63 Z2401 63),Z3773⟩,⟨(R u82 Z1007 82),(R u34 Z1911 34),Z2700,Z3912⟩⟩,⟨⟨⟨(R Z322 u5 5),Z4045,(R Z322 u5 5),(R Z322 u5 5)⟩,(R u57 Z1254 57),(R u98 Z2154 98),Z3328⟩,⟨Z612,Z1453,Z2287,Z3632⟩,⟨Z814,Z1769,(R u128 Z2480 128),Z3826⟩,⟨(R u69 Z1052 69),Z1959,(R u56 Z2756 56),Z3934⟩⟩,⟨⟨⟨Z402,Z4088,Z402,Z402⟩,(R u82 Z1323 82),(R Z2196 u59 59),Z3462⟩,⟨(R u69 Z652 69),Z1500,Z2330,Z3686⟩,⟨(R u82 Z914 82),Z1824,(R u98 (R u82 Z2587 82) 98),Z3861⟩,⟨(R u82 Z1103 82),(R (R Z2009 u111 111) u119 119),(R u57 Z2920 57),Z3956⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3995,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R Z1178 u119 119),Z2055,Z3087⟩,⟨⟨Z519,Z4125,Z519,Z519⟩,(R (R Z1390 u95 95) u123 123),Z2239,Z3525⟩,⟨Z731,(R u32 Z1618 32),Z2370,Z3749⟩,⟨Z970,Z1881,(R u56 Z2653 56),(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R u69 Z282 69),Z4028,(R u69 Z282 69),(R u69 Z282 69)⟩,Z1214,(R (R (R Z2116 u73 73) u97 97) u121 121),(R (R u62 (R Z3200 u61 61) 62) u64 64)⟩,⟨⟨Z584,Z4153,Z584,Z584⟩,Z1418,Z2262,Z3591⟩,⟨(R u32 Z785 32),(R u98 Z1739 98),Z2446,Z3787⟩,⟨(R u82 Z1011 82),(R u34 Z1923 34),(R (R Z2722 u55 55) u61 61),(R Z3919 u79 79)⟩⟩,⟨⟨⟨Z336,Z4054,Z336,Z336⟩,(R (R (R Z1286 u73 73) u81 81) u121 121),Z2166,Z3337⟩,⟨Z616,(R (R Z1470 u31 31) u61 61),(R Z2300 u61 61),Z3639⟩,⟨(R (R Z828 u79 79) u96 96),Z1780,(R u57 Z2499 57),Z3830⟩,⟨(R u69 Z1063 69),Z1965,(R u62 (R u56 Z2767 56) 62),Z3941⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4103,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u82 Z1332 82),Z2211,Z3467⟩,⟨(R (R Z667 u73 73) u79 79),(R u62 (R u32 Z1504 32) 62),(R u62 Z2335 62),Z3697⟩,⟨Z924,(R u98 Z1829 98),Z2604,Z3868⟩,⟨(R u82 Z1114 82),(R u56 Z2014 56),(R (R (R u57 Z2934 57) u59 59) u61 61),(R Z3964 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),(R Z3971 u79 79),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1130,(R u56 Z2021 56),(R u57 Z2968 57)⟩,⟨⟨(R u1 Z424 1),Z4108,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1349,(R (R Z2222 u111 111) u123 123),Z3488⟩,⟨Z717,(R u32 Z1512 32),(R u62 Z2343 62),Z3719⟩,⟨Z937,(R u98 Z1841 98),(R (R Z2620 u55 55) u59 59),Z3877⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z4007,(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,(R u32 Z1184 32),Z2065,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z529,Z4133,Z529,Z529⟩,(R u32 Z1395 32),Z2247,Z3542⟩,⟨(R Z748 u31 31),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R u63 Z2388 63),Z3760⟩,⟨(R u18 Z982 18),Z1892,(R u56 Z2665 56),Z3904⟩⟩,⟨⟨⟨Z308,Z4038,Z308,Z308⟩,Z1235,(R u34 Z2128 34),Z3317⟩,⟨Z594,Z1430,Z2274,Z3614⟩,⟨Z790,Z1751,(R Z2458 u64 64),Z3799⟩,⟨Z1027,(R u98 Z1942 98),(R (R Z2748 u119 119) u125 125),Z3926⟩⟩,⟨⟨⟨Z379,Z4059,Z379,Z379⟩,(R u18 Z1299 18),Z2177,Z3385⟩,⟨Z628,Z1490,(R (R Z2323 u111 111) u125 125),Z3651⟩,⟨(R u18 Z890 18),Z1799,(R u34 (R u18 Z2551 18) 34),Z3837⟩,⟨Z1076,(R Z1984 u55 55),(R u56 Z2872 56),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z3975 u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1151 u31 31) u55 55),Z2033,(R u62 Z2977 62)⟩,⟨⟨Z501,Z4115,Z501,Z501⟩,(R (R Z1366 u31 31) u59 59),Z2228,Z3495⟩,⟨Z721,Z1532,Z2351,Z3732⟩,⟨Z950,Z1855,(R (R Z2641 u119 119) u123 123),Z3882⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),Z4020,(R u69 (R u65 Z237 65) 69),(R u69 (R u65 Z237 65) 69)⟩,(R u32 Z1190 32),Z2077,(R Z3121 u123 123)⟩,⟨⟨Z536,Z4139,Z536,Z536⟩,Z1403,Z2253,Z3572⟩,⟨Z778,(R u34 (R u1 Z1668 1) 34),(R u63 Z2396 63),Z3764⟩,⟨(R u82 Z998 82),Z1905,Z2693,Z3909⟩⟩,⟨⟨⟨Z318,Z4042,Z318,Z318⟩,Z1247,(R u98 Z2148 98),Z3323⟩,⟨Z600,(R Z1446 u96 96),Z2281,Z3618⟩,⟨(R u32 Z796 32),Z1764,(R u128 Z2473 128),Z3806⟩,⟨(R Z1046 u5 5),(R u98 Z1950 98),(R (R Z2752 u119 119) u125 125),Z3931⟩⟩,⟨⟨⟨Z399,Z4081,Z399,Z399⟩,(R u82 Z1316 82),(R Z2191 u59 59),Z3445⟩,⟨(R Z639 u5 5),(R (R Z1497 u95 95) u125 125),(R Z2327 u125 125),Z3670⟩,⟨(R u82 Z909 82),(R u34 Z1810 34),(R u98 (R u82 Z2577 82) 98),Z3858⟩,⟨(R u18 Z1087 18),(R (R Z2005 u111 111) u119 119),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3953⟩⟩⟩,⟨⟨⟨⟨Z184,Z3983,Z184,Z184⟩,Z1167,Z2044,(R (R Z3016 u121 121) u126 126)⟩,⟨⟨Z513,Z4119,Z513,Z513⟩,Z1381,Z2233,Z3517⟩,⟨Z726,(R (R Z1550 u96 96) u126 126),Z2362,Z3739⟩,⟨(R (R Z966 u67 67) u81 81),(R Z1875 u5 5),(R (R Z2646 u119 119) u123 123),Z3886⟩⟩,⟨⟨⟨(R u69 Z275 69),Z4025,(R u69 Z275 69),(R u69 Z275 69)⟩,(R u56 (R u32 Z1200 32) 56),Z2091,(R u62 Z3197 62)⟩,⟨⟨(R (R (R Z564 u67 67) u73 73) u79 79),Z4144,(R (R (R Z564 u67 67) u73 73) u79 79),(R (R (R Z564 u67 67) u73 73) u79 79)⟩,(R u32 Z1411 32),Z2257,Z3579⟩,⟨Z782,(R u98 Z1735 98),(R u63 Z2402 63),Z3774⟩,⟨(R u82 Z1008 82),(R u34 Z1916 34),Z2706,Z3913⟩⟩,⟨⟨⟨(R Z323 u5 5),Z4048,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1256,(R u98 Z2160 98),Z3331⟩,⟨Z613,Z1455,Z2294,Z3633⟩,⟨Z816,Z1770,(R u128 Z2481 128),Z3827⟩,⟨Z1053,Z1960,(R u56 Z2757 56),Z3935⟩⟩,⟨⟨⟨Z403,Z4091,Z403,Z403⟩,(R u82 Z1325 82),Z2198,Z3463⟩,⟨(R u69 Z653 69),(R u32 Z1501 32),Z2331,Z3688⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1826 98),Z2594,Z3862⟩,⟨(R u82 Z1107 82),(R (R Z2010 u111 111) u119 119),(R u57 Z2921 57),Z3959⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3997,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R (R Z1179 u95 95) u119 119),(R Z2058 u120 120),Z3091⟩,⟨⟨Z522,Z4126,Z522,Z522⟩,(R Z1391 u123 123),Z2240,Z3536⟩,⟨Z733,(R u32 Z1620 32),(R Z2376 u126 126),Z3750⟩,⟨(R u18 Z971 18),(R u69 Z1882 69),(R u56 Z2654 56),Z3898⟩⟩,⟨⟨⟨Z288,Z4029,Z288,Z288⟩,(R (R Z1230 u96 96) u120 120),Z2117,(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨⟨Z585,Z4156,Z585,Z585⟩,Z1423,Z2265,Z3594⟩,⟨Z786,(R u98 Z1740 98),Z2448,Z3789⟩,⟨(R u82 Z1012 82),(R u98 Z1932 98),(R (R Z2724 u55 55) u61 61),Z3920⟩⟩,⟨⟨⟨(R u69 Z342 69),Z4055,(R u69 Z342 69),(R u69 Z342 69)⟩,Z1288,Z2170,Z3339⟩,⟨Z617,(R (R Z1471 u31 31) u61 61),(R Z2302 u61 61),Z3641⟩,⟨(R u18 (R u1 Z833 1) 18),Z1789,Z2511,Z3831⟩,⟨Z1064,Z1971,(R u62 (R u56 Z2768 56) 62),Z3943⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4104,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1337,(R (R Z2217 u111 111) u123 123),Z3469⟩,⟨Z671,Z1506,(R u62 Z2337 62),Z3703⟩,⟨Z926,(R u98 Z1836 98),Z2610,Z3873⟩,⟨(R u82 Z1115 82),Z2016,(R (R (R u57 Z2935 57) u59 59) u61 61),(R Z3965 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z99 1),(R Z3972 u79 79),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1132,(R u56 Z2025 56),(R u57 Z2969 57)⟩,⟨⟨(R u1 Z426 1),Z4109,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1355,Z2223,Z3489⟩,⟨Z718,(R u62 (R u32 Z1513 32) 62),Z2344,Z3722⟩,⟨Z940,Z1850,Z2623,Z3879⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z4013,(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,(R u56 Z1186 56),(R u57 Z2067 57),(R u128 Z3114 128)⟩,⟨⟨Z530,Z4134,Z530,Z530⟩,(R u32 Z1399 32),Z2249,Z3543⟩,⟨(R Z749 u31 31),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R u63 Z2390 63),Z3761⟩,⟨(R u18 Z983 18),(R u69 Z1893 69),Z2671,Z3906⟩⟩,⟨⟨⟨Z309,Z4039,Z309,Z309⟩,Z1236,(R u34 Z2131 34),Z3318⟩,⟨Z595,Z1436,Z2276,Z3615⟩,⟨(R u32 Z791 32),Z1752,(R Z2459 u64 64),Z3800⟩,⟨Z1032,(R u98 Z1943 98),(R Z2749 u119 119),Z3928⟩⟩,⟨⟨⟨Z386,Z4060,Z386,Z386⟩,(R u18 Z1303 18),Z2179,Z3397⟩,⟨Z630,(R Z1494 u95 95),(R Z2324 u111 111),Z3654⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1800 34),(R u34 (R u18 Z2557 18) 34),Z3839⟩,⟨(R u18 Z1077 18),Z1985,(R u56 Z2875 56),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z3976 u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1153 u31 31) u55 55),Z2039,(R u62 Z2978 62)⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4116,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,(R (R Z1367 u31 31) u59 59),Z2229,Z3496⟩,⟨Z722,Z1534,Z2356,Z3733⟩,⟨Z952,Z1860,(R (R Z2642 u119 119) u123 123),Z3883⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z4022,(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,(R u56 (R u32 Z1191 32) 56),(R u57 Z2080 57),(R u62 Z3194 62)⟩,⟨⟨Z548,Z4141,Z548,Z548⟩,Z1404,Z2254,Z3574⟩,⟨Z779,(R u34 (R u1 Z1669 1) 34),(R u63 Z2398 63),Z3765⟩,⟨(R u82 Z999 82),(R u34 Z1906 34),(R Z2696 u120 120),Z3910⟩⟩,⟨⟨⟨Z319,Z4043,Z319,Z319⟩,(R u57 Z1248 57),(R u98 Z2151 98),Z3325⟩,⟨Z606,Z1447,Z2283,Z3619⟩,⟨(R u32 Z797 32),Z1765,(R u128 Z2475 128),Z3809⟩,⟨(R Z1048 u5 5),Z1955,Z2753,Z3932⟩⟩,⟨⟨⟨Z400,Z4083,Z400,Z400⟩,(R u82 Z1319 82),(R Z2193 u59 59),Z3446⟩,⟨(R Z640 u5 5),(R Z1498 u125 125),(R (R Z2328 u111 111) u125 125),Z3680⟩,⟨(R u82 Z910 82),(R u34 Z1811 34),(R u98 (R u82 Z2583 82) 98),Z3859⟩,⟨(R u18 Z1089 18),(R Z2006 u111 111),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3954⟩⟩⟩,⟨⟨⟨⟨Z185,Z3985,Z185,Z185⟩,(R Z1176 u95 95),Z2046,Z3071⟩,⟨⟨Z517,Z4122,Z517,Z517⟩,(R Z1388 u95 95),Z2235,Z3521⟩,⟨Z728,(R (R Z1552 u96 96) u126 126),Z2364,Z3741⟩,⟨(R (R Z967 u67 67) u81 81),(R Z1877 u5 5),Z2647,Z3895⟩⟩,⟨⟨⟨(R u69 Z276 69),Z4026,(R u69 Z276 69),(R u69 Z276 69)⟩,(R u56 (R u32 Z1202 32) 56),(R (R (R Z2114 u73 73) u97 97) u121 121),(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨⟨Z565,Z4149,Z565,Z565⟩,(R u32 Z1412 32),Z2258,Z3582⟩,⟨(R u32 Z783 32),(R u98 Z1736 98),Z2404,Z3784⟩,⟨(R u82 Z1009 82),(R u34 Z1917 34),Z2719,Z3916⟩⟩,⟨⟨⟨(R u69 Z329 69),Z4051,(R u69 Z329 69),(R u69 Z329 69)⟩,Z1262,(R u98 Z2161 98),Z3333⟩,⟨Z614,Z1464,(R Z2297 u61 61),Z3635⟩,⟨Z818,Z1777,(R Z2483 u111 111),Z3828⟩,⟨(R u69 Z1057 69),Z1962,(R u62 Z2761 62),Z3938⟩⟩,⟨⟨⟨Z404,Z4093,Z404,Z404⟩,(R u82 Z1328 82),Z2200,Z3464⟩,⟨Z654,(R u32 Z1502 32),(R u62 Z2332 62),Z3691⟩,⟨Z917,(R u98 Z1827 98),Z2597,Z3864⟩,⟨(R u82 Z1109 82),Z2011,(R u57 Z2922 57),(R Z3961 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z3999,(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,(R (R Z1180 u95 95) u119 119),(R Z2060 u120 120),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z524,Z4127,Z524,Z524⟩,(R (R Z1392 u95 95) u123 123),Z2241,Z3538⟩,⟨Z735,(R u32 Z1623 32),(R Z2380 u126 126),Z3756⟩,⟨(R u18 Z972 18),Z1886,Z2655,Z3900⟩⟩,⟨⟨⟨Z300,Z4032,Z300,Z300⟩,(R (R Z1232 u96 96) u120 120),(R u34 Z2119 34),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z588,Z4160,Z588,Z588⟩,Z1424,Z2267,Z3595⟩,⟨(R u32 Z787 32),(R u98 Z1742 98),Z2450,Z3792⟩,⟨Z1021,(R u98 Z1936 98),(R (R Z2726 u55 55) u61 61),Z3922⟩⟩,⟨⟨⟨(R (R Z351 u67 67) u79 79),Z4056,(R (R Z351 u67 67) u79 79),(R (R Z351 u67 67) u79 79)⟩,(R u18 Z1290 18),Z2171,Z3341⟩,⟨Z618,(R (R Z1473 u31 31) u61 61),Z2307,Z3642⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1794 u67 67) u97 97),(R (R (R Z2538 u81 81) u97 97) u121 121),Z3832⟩,⟨(R u69 Z1065 69),(R Z1979 u55 55),(R (R Z2801 u120 120) u126 126),Z3944⟩⟩,⟨⟨⟨(R u1 Z420 1),Z4105,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1341,(R (R Z2219 u111 111) u123 123),Z3471⟩,⟨Z703,(R u62 Z1507 62),(R u62 Z2339 62),Z3706⟩,⟨Z934,(R u98 Z1837 98),(R (R Z2615 u55 55) u59 59),Z3874⟩,⟨(R u82 Z1120 82),(R u56 Z2017 56),(R (R (R u57 Z2938 57) u59 59) u61 61),(R Z3967 u79 79)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
