import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s1872407 : Store4 := (node (node (node (node (node (lf 548871) (lf 58829979639883) (lf 3187075) (lf 548871)) (node (lf 46731190542357) (lf 1558296054712582170) (lf 1523886) (lf 46731190542357)) (node (lf 1876137) (lf 1925351) (lf 128657893703776) (lf 1876137)) (node (lf 16443220149) (lf 3309863) (lf 16443220149) (lf 16443220149))) (node (node (lf 11208351879) (lf 1504246261309030414) (lf 126453501706256) (lf 11208351879)) (node (lf 118209782145159) (lf 1585320401323032608) (lf 14362787926) (lf 118209782145159)) (node (lf 12416524455) (lf 203417436569650) (lf 12416524455) (lf 12416524455)) (node (lf 136901614297241) (lf 3440975) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 13624270987) (lf 14832804051) (lf 10469269532) (lf 13624270987)) (node (lf 990895282651873420) (lf 2007269) (lf 16644522104) (lf 990895282651873420)) (node (lf 11879686315) (lf 1693419987324829752) (lf 11879686315) (lf 11879686315)) (node (lf 466993) (lf 3318163) (lf 466993) (lf 466993))) (node (node (lf 792713258540826760) (lf 66526963769431) (lf 1425571) (lf 792713258540826760)) (node (lf 6509830161) (lf 8855486620552901755048) (lf 123159664394326) (lf 6509830161)) (node (lf 1080961229026328720) (lf 139104597278908) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 127007083520135) (lf 3285391) (lf 127007083520135) (lf 127007083520135)))) (node (node (node (lf 1138823) (lf 5436448843) (lf 3416479) (lf 1138823)) (node (lf 47830433718291) (lf 53332555816989) (lf 1425498) (lf 47830433718291)) (node (lf 1026919682631073954) (lf 1892527) (lf 15705350250) (lf 1026919682631073954)) (node (lf 100617327796375) (lf 3195187) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 13356032135) (lf 53331750412305) (lf 10939990040) (lf 13356032135)) (node (lf 84628054252200188107210760) (lf 15101296856) (lf 15436529766) (lf 84628054252200188107210760)) (node (lf 15637881001) (lf 8389599349) (lf 15637881001) (lf 15637881001)) (node (lf 103366643826858) (lf 3359063) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 918820095555379338) (lf 16443416725) (lf 12483526684) (lf 918820095555379338)) (node (lf 10335993998) (lf 1612345298024710182) (lf 827459) (lf 10335993998)) (node (lf 11879686285) (lf 136905574121688) (lf 11879686285) (lf 11879686285)) (node (lf 680003) (lf 3514795) (lf 680003) (lf 680003))) (node (node (lf 3422773267) (lf 66526963769369) (lf 13825761358) (lf 3422773267)) (node (lf 417827) (lf 1941613) (lf 128657222615126) (lf 417827)) (node (lf 102816619602099) (lf 3195139) (lf 102816619602099) (lf 102816619602099)) (node (lf 963883583378350214) (lf 3482023) (lf 963883583378350214) (lf 963883583378350214)))) (node (node (node (lf 1335435) (lf 100344827939109294114947084) (lf 83572547584016) (lf 1335435)) (node (lf 12282175639) (lf 51133398229021) (lf 15436464230) (lf 12282175639)) (node (lf 100616656707719) (lf 1657386792527921232) (lf 136354877866086) (lf 100616656707719)) (node (lf 101167352037526) (lf 3522881) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 900812294652502150) (lf 132506252353741) (lf 10201096216) (lf 900812294652502150)) (node (lf 10537361555) (lf 126459139874978) (lf 13825949774) (lf 10537361555)) (node (lf 102816082665643) (lf 139104933028021) (lf 102816082665643) (lf 102816082665643)) (node (lf 1548349) (lf 3490135) (lf 1548349) (lf 1548349))) (node (node (lf 9731956871) (lf 1540279456911376406) (lf 123155772080156) (lf 9731956871)) (node (lf 10335993998) (lf 1908841) (lf 16643981379) (lf 10335993998)) (node (lf 11879702695) (lf 2072701) (lf 11879702695) (lf 11879702695)) (node (lf 1679561) (lf 3457383) (lf 1679561) (lf 1679561))) (node (node (lf 10403111059) (lf 136904298930389) (lf 15033720928) (lf 10403111059)) (node (lf 1466531) (lf 139104127639725) (lf 827482) (lf 1466531)) (node (lf 7852171315) (lf 3482023) (lf 7852171315) (lf 7852171315)) (node (lf 14027399367) (lf 3391859) (lf 14027399367) (lf 14027399367)))) (node (node (node (lf 1543626759) (lf 15906611405) (lf 12483428368) (lf 1543626759)) (node (lf 118209782145171) (lf 139103322218701) (lf 16912859260) (lf 118209782145171)) (node (lf 127005875298439) (lf 132507057660081) (lf 136355548954736) (lf 127005875298439)) (node (lf 101717107974297) (lf 3293509) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 9597722763) (lf 1728595) (lf 15369175064) (lf 9597722763)) (node (lf 12550627475) (lf 958565) (lf 1876154) (lf 12550627475)) (node (lf 129205167022219) (lf 2039929) (lf 129205167022219) (lf 129205167022219)) (node (lf 103916399599773) (lf 3440987) (lf 103916399599773) (lf 103916399599773))) (node (node (lf 13892706443) (lf 118761685926038) (lf 128653330300956) (lf 13892706443)) (node (lf 6509830173) (lf 136904835915977) (lf 128656685744206) (lf 6509830173)) (node (lf 792729753094504590) (lf 139104664527069) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 125358554317000) (lf 3359083) (lf 125358554317000) (lf 125358554317000))) (node (node (lf 14161240211) (lf 136904298930329) (lf 16107462768) (lf 14161240211)) (node (lf 1417379) (lf 1974507) (lf 16107044954) (lf 1417379)) (node (lf 16443154611) (lf 3522845) (lf 16443154611) (lf 16443154611)) (node (lf 14564270217) (lf 3539315) (lf 14564270217) (lf 14564270217))))) (node (node (node (node (lf 548875) (lf 50033081278475) (lf 3219847) (lf 548875)) (node (lf 954862087250813074) (lf 1558295504352788506) (lf 1425475) (lf 954862087250813074)) (node (lf 1482925) (lf 1925327) (lf 136354475212896) (lf 1482925)) (node (lf 101717107957927) (lf 3326247) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 13355835527) (lf 1504245711217672206) (lf 128652524994576) (lf 13355835527)) (node (lf 1253401) (lf 1585320401054597152) (lf 1491034) (lf 1253401)) (node (lf 15637749927) (lf 203417436438578) (lf 15637749927) (lf 15637749927)) (node (lf 1116994424494424216) (lf 3457359) (lf 1116994424494424216) (lf 1116994424494424216))) (node (node (lf 11476885643) (lf 14832836821) (lf 10940022812) (lf 11476885643)) (node (lf 8117414155484147122316) (lf 1892455) (lf 16912957564) (lf 8117414155484147122316)) (node (lf 12684992683) (lf 136905641238745) (lf 12684992683) (lf 12684992683)) (node (lf 1441184869865881632) (lf 3375457) (lf 1441184869865881632) (lf 1441184869865881632))) (node (node (lf 936828446616682632) (lf 53332287348761) (lf 1491107) (lf 936828446616682632)) (node (lf 1335331) (lf 1630362445917470794) (lf 14362124374) (lf 1335331)) (node (lf 1080961229026295952) (lf 139104060407996) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 127008023109831) (lf 3375473) (lf 127008023109831) (lf 127008023109831)))) (node (node (node (lf 1204359) (lf 6241755211) (lf 3441021) (lf 1204359)) (node (lf 10268893331) (lf 68725718605909) (lf 15033811040) (lf 10268893331)) (node (lf 1368103) (lf 1695919) (lf 16108003440) (lf 1368103)) (node (lf 828762948696850582) (lf 3277107) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 7305658333200028598407) (lf 62127843434513) (lf 11678187544) (lf 7305658333200028598407)) (node (lf 972861642219094152) (lf 15101296848) (lf 15704965226) (lf 972861642219094152)) (node (lf 15637749897) (lf 8121131061) (lf 15637749897) (lf 15637749897)) (node (lf 103366643826842) (lf 3408215) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 918828892453707914) (lf 48934106587159) (lf 10469531676) (lf 918828892453707914)) (node (lf 1261718) (lf 15638257863) (lf 15435874371) (lf 1261718)) (node (lf 15906250925) (lf 136905574121656) (lf 15906250925) (lf 15906250925)) (node (lf 811075) (lf 3359079) (lf 811075) (lf 811075))) (node (node (lf 10134659219) (lf 123709622509781) (lf 14362632278) (lf 10134659219)) (node (lf 811043) (lf 68727060930667) (lf 131955757547606) (lf 811043)) (node (lf 102816619585683) (lf 3260675) (lf 102816619585683) (lf 102816619585683)) (node (lf 1035941177416278150) (lf 3506545) (lf 1035941177416278150) (lf 1035941177416278150)))) (node (node (node (lf 1335443) (lf 14832738507) (lf 85771570872336) (lf 1335443)) (node (lf 118209782161559) (lf 68725718605853) (lf 15704899690) (lf 118209782161559)) (node (lf 127005875314855) (lf 1657386792527724592) (lf 131957099724906) (lf 127005875314855)) (node (lf 100617260679318) (lf 3547567) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 900812294652559497) (lf 123709085556881) (lf 117657945423896) (lf 900812294652559497)) (node (lf 10537361547) (lf 128658163130530) (lf 14362820694) (lf 10537361547)) (node (lf 102815948431499) (lf 1135043461982748852) (lf 102815948431499) (lf 102815948431499)) (node (lf 4094074909) (lf 3539287) (lf 4094074909) (lf 4094074909))) (node (node (lf 11745239183) (lf 1540278906820018198) (lf 10469810204) (lf 11745239183)) (node (lf 18143888220177) (lf 66528037642343) (lf 117661569302606) (lf 18143888220177)) (node (lf 96218744414351) (lf 1711436585663037532) (lf 96218744414351) (lf 96218744414351)) (node (lf 1745097) (lf 3506535) (lf 1745097) (lf 1745097))) (node (node (lf 12013723795) (lf 123709622493337) (lf 15436374118) (lf 12013723795)) (node (lf 1859747) (lf 139104396091565) (lf 1876058) (lf 1859747)) (node (lf 12416622771) (lf 3547567) (lf 12416622771) (lf 12416622771)) (node (lf 14564270279) (lf 3424627) (lf 14564270279) (lf 14564270279)))) (node (node (node (lf 2617368583) (lf 1695823) (lf 117657408552976) (lf 2617368583)) (node (lf 12282159239) (lf 139103322218653) (lf 1523894) (lf 12282159239)) (node (lf 8486285992611741450374) (lf 132506789224625) (lf 138554572243056) (lf 8486285992611741450374)) (node (lf 136901614297269) (lf 3440973) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 10403029131) (lf 6107619411) (lf 128653061865496) (lf 10403029131)) (node (lf 12550627467) (lf 1876195) (lf 15436562534) (lf 12550627467)) (node (lf 8633859947400709554314) (lf 1693419988130267224) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 139100906021037) (lf 3473755) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 11745222791) (lf 118761685827734) (lf 131951865233436) (lf 11745222791)) (node (lf 2214797329) (lf 136904835915945) (lf 131955220676686) (lf 2214797329)) (node (lf 1450033) (lf 139104664527037) (lf 1450033) (lf 1450033)) (node (lf 1630279) (lf 3391851) (lf 1630279) (lf 1630279))) (node (node (lf 14161436819) (lf 9150562459341049888920) (lf 16644333688) (lf 14161436819)) (node (lf 1482915) (lf 1974503) (lf 16643981402) (lf 1482915)) (node (lf 12685090997) (lf 3178789) (lf 12685090997) (lf 12685090997)) (node (lf 15638012041) (lf 3375481) (lf 15638012041) (lf 15638012041))))) (node (node (node (node (lf 548883) (lf 58829174300683) (lf 3375485) (lf 548883)) (node (lf 954862087519248530) (lf 1810525) (lf 13825851470) (lf 954862087519248530)) (node (lf 1876141) (lf 1925295) (lf 15436914790) (lf 1876141)) (node (lf 101717107957911) (lf 3162411) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 11208417415) (lf 1712209) (lf 136349106503696) (lf 11208417415)) (node (lf 48929945346069) (lf 123709890961617) (lf 15033876576) (lf 48929945346069)) (node (lf 15637815465) (lf 203416228479026) (lf 15637815465) (lf 15637815465)) (node (lf 102816351084699) (lf 3490127) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 24740957888523) (lf 16443449557) (lf 11678220316) (lf 24740957888523)) (node (lf 10403111055) (lf 1612345848116297798) (lf 13825065027) (lf 10403111055)) (node (lf 15906218155) (lf 136905641238713) (lf 15906218155) (lf 15906218155)) (node (lf 581699) (lf 3440993) (lf 581699) (lf 581699))) (node (node (lf 936845489248256136) (lf 48934106505241) (lf 1523875) (lf 936845489248256136)) (node (lf 319523) (lf 1630361895557480490) (lf 15369683030) (lf 319523)) (node (lf 1466419) (lf 1139544861982818492) (lf 1466419) (lf 1466419)) (node (lf 127008023044231) (lf 3408241) (lf 127008023044231) (lf 127008023044231)))) (node (node (node (lf 1335431) (lf 6241787981) (lf 3473789) (lf 1335431)) (node (lf 100615582834835) (lf 51133398294557) (lf 1425509) (lf 100615582834835)) (node (lf 1324080283297005574) (lf 1080992568866095278) (lf 16913309820) (lf 1324080283297005574)) (node (lf 101167352135846) (lf 3350935) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 13745036271623) (lf 62128917192721) (lf 12215058456) (lf 13745036271623)) (node (lf 972878684850667668) (lf 15101264080) (lf 16107618416) (lf 972878684850667668)) (node (lf 1400875) (lf 8389566517) (lf 1400875) (lf 1400875)) (node (lf 103366643761306) (lf 3424599) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 1171471) (lf 1540279456911474758) (lf 117658213859356) (lf 1171471)) (node (lf 1261710) (lf 15503777959) (lf 15704342595) (lf 1261710)) (node (lf 15906349229) (lf 136905573990584) (lf 15906349229) (lf 15906349229)) (node (lf 598083) (lf 3408231) (lf 598083) (lf 598083))) (node (node (lf 10403094675) (lf 123709622509769) (lf 737315) (lf 10403094675)) (node (lf 1368227) (lf 59930564993069) (lf 136353804124246) (lf 1368227)) (node (lf 819754100241744018) (lf 3293443) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1646665) (lf 3539313) (lf 1646665) (lf 1646665)))) (node (node (node (lf 89070240874630) (lf 14832771277) (lf 10939924496) (lf 89070240874630)) (node (lf 12282159251) (lf 139103322218709) (lf 16107552880) (lf 12282159251)) (node (lf 100617059360903) (lf 1657386792259289136) (lf 136355146301546) (lf 100617059360903)) (node (lf 1515577) (lf 3178821) (lf 1515577) (lf 1515577))) (node (node (lf 1812062219) (lf 132506252353737) (lf 10201284632) (lf 1812062219)) (node (lf 12550643867) (lf 827491) (lf 1523802) (lf 12550643867)) (node (lf 129205167038635) (lf 1117027413064843444) (lf 129205167038635) (lf 129205167038635)) (node (lf 8389107741) (lf 3359067) (lf 8389107741) (lf 8389107741))) (node (node (lf 13892722831) (lf 119311441649815) (lf 15369207836) (lf 13892722831)) (node (lf 2214830105) (lf 108807751488355205353373736) (lf 13825163342) (lf 2214830105)) (node (lf 11745452175) (lf 1711436585662906428) (lf 11745452175) (lf 11745452175)) (node (lf 1876169) (lf 3309929) (lf 1876169) (lf 1876169))) (node (node (lf 14161207443) (lf 136904298930377) (lf 15704342563) (lf 14161207443)) (node (lf 10773348927599370633250) (lf 139104127393965) (lf 15435874394) (lf 10773348927599370633250)) (node (lf 12685058227) (lf 3383707) (lf 12685058227) (lf 12685058227)) (node (lf 15638077641) (lf 3473779) (lf 15638077641) (lf 15638077641)))) (node (node (node (lf 9597689991) (lf 1504246261309063238) (lf 9664413712) (lf 9597689991)) (node (lf 14429642887) (lf 1843297) (lf 1491011) (lf 14429642887)) (node (lf 7046766631) (lf 1085497268139327664) (lf 7046766631) (lf 7046766631)) (node (lf 101717107875993) (lf 3359055) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 10403045515) (lf 14228807826) (lf 131951596797976) (lf 10403045515)) (node (lf 85837127663781805736280084) (lf 1908965) (lf 15704997994) (lf 85837127663781805736280084)) (node (lf 1417261) (lf 1693419988130267192) (lf 1417261) (lf 1417261)) (node (lf 139100906021021) (lf 3490139) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 13892706439) (lf 118211594469526) (lf 136349911810076) (lf 13892706439)) (node (lf 53328528744465) (lf 136905372803273) (lf 136353267253326) (lf 53328528744465)) (node (lf 7583703057) (lf 139104597410012) (lf 7583703057) (lf 7583703057)) (node (lf 56630687948871) (lf 3457387) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 15944596496403) (lf 1558296054712647754) (lf 16912769148) (lf 15944596496403)) (node (lf 1417385) (lf 1974479) (lf 16912449626) (lf 1417385)) (node (lf 16443187381) (lf 3195173) (lf 16443187381) (lf 16443187381)) (node (lf 1663051) (lf 3424633) (lf 1663051) (lf 1663051))))) (node (node (node (node (lf 9518817198302440800262) (lf 113263389532298) (lf 3391869) (lf 9518817198302440800262)) (node (lf 1237015) (lf 68725987057755) (lf 14362722390) (lf 1237015)) (node (lf 1876149) (lf 1892559) (lf 15704342629) (lf 1876149)) (node (lf 101717107859607) (lf 3309867) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 13355901063) (lf 62128917192783) (lf 85772107743256) (lf 13355901063)) (node (lf 84628054252200188107210772) (lf 123709823844560) (lf 1876150) (lf 84628054252200188107210772)) (node (lf 12416524425) (lf 2007157) (lf 12416524425) (lf 12416524425)) (node (lf 846779546229620890) (lf 3539279) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 95118293049483) (lf 16443482325) (lf 12215091228) (lf 95118293049483)) (node (lf 10335993998) (lf 1612345848116068390) (lf 14362001475) (lf 10335993998)) (node (lf 12685025453) (lf 136905641107641) (lf 12685025453) (lf 12685025453)) (node (lf 614467) (lf 3490145) (lf 614467) (lf 614467))) (node (node (lf 3422740499) (lf 66526426882073) (lf 1335363) (lf 3422740499)) (node (lf 352291) (lf 1062978719843958954) (lf 126458199326806) (lf 352291)) (node (lf 1378130076700524562) (lf 3162371) (lf 1378130076700524562) (lf 1378130076700524562)) (node (lf 1035945575865450695) (lf 3457393) (lf 1035945575865450695) (lf 1035945575865450695)))) (node (node (node (lf 1204363) (lf 7315529805) (lf 3383707) (lf 1204363)) (node (lf 10268893319) (lf 68725718605901) (lf 1876142) (lf 10268893319)) (node (lf 100617059377319) (lf 62129722695761) (lf 131956831289446) (lf 100617059377319)) (node (lf 101167352135830) (lf 3375425) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 40133852274697) (lf 132506252353743) (lf 12483493912) (lf 40133852274697)) (node (lf 1269787) (lf 7181492323) (lf 1523779) (lf 1269787)) (node (lf 1342096881098178570) (lf 139104933028053) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 102816283967642) (lf 3473751) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 9731956875) (lf 1540279456911474710) (lf 10469720092) (lf 9731956875)) (node (lf 1228942) (lf 1044962122311188646) (lf 16107044931) (lf 1228942)) (node (lf 8707709976289488486540) (lf 136904768684216) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 11953940565911115726914) (lf 3424615) (lf 11953940565911115726914) (lf 11953940565911115726914))) (node (node (lf 12013707411) (lf 136904298930391) (lf 1335386) (lf 12013707411)) (node (lf 1400995) (lf 139104127639757) (lf 15033172058) (lf 1400995)) (node (lf 837768498751226002) (lf 3449251) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 7047028745) (lf 3359091) (lf 7047028745) (lf 7047028745)))) (node (node (node (lf 1105927) (lf 15906513101) (lf 11678122000) (lf 1105927)) (node (lf 14429642899) (lf 123709890928797) (lf 16644423800) (lf 14429642899)) (node (lf 127005875364007) (lf 16175177937) (lf 138554169589866) (lf 127005875364007)) (node (lf 8120639513) (lf 3195205) (lf 8120639513) (lf 8120639513))) (node (node (lf 2885804043) (lf 123709085524113) (lf 123155503644696) (lf 2885804043)) (node (lf 102814874558603) (lf 860261) (lf 15033909344) (lf 102814874558603)) (node (lf 102816082649227) (lf 1135041811574325428) (lf 102816082649227) (lf 102816082649227)) (node (lf 139100906021045) (lf 3391835) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 11745222795) (lf 118761685926086) (lf 126454307012636) (lf 11745222795)) (node (lf 2214830097) (lf 136905372803303) (lf 126457662455886) (lf 2214830097)) (node (lf 11745419407) (lf 1711436585126035516) (lf 11745419407) (lf 11745419407)) (node (lf 1745101) (lf 3342697) (lf 1745101) (lf 1745101))) (node (node (lf 12013756563) (lf 123709622395033) (lf 15704809578) (lf 12013756563)) (node (lf 1384611) (lf 8855504637150434525356) (lf 15704342618) (lf 1384611)) (node (lf 12148170901) (lf 3522841) (lf 12148170901) (lf 12148170901)) (node (lf 15638143177) (lf 3506547) (lf 15638143177) (lf 15638143177)))) (node (node (node (lf 10134610055) (lf 1504246261309063182) (lf 123154966773776) (lf 10134610055)) (node (lf 14429905047) (lf 1585320401323098144) (lf 13825917006) (lf 14429905047)) (node (lf 7046766601) (lf 203417436569682) (lf 7046766601) (lf 7046766601)) (node (lf 136901614297257) (lf 3408207) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 11476787339) (lf 14564368595) (lf 136349643374616) (lf 11476787339)) (node (lf 990878240020267148) (lf 1941733) (lf 16107651184) (lf 990878240020267148)) (node (lf 7315234859) (lf 1693419988130136120) (lf 7315234859) (lf 7315234859)) (node (lf 1135011022027194524) (lf 3539291) (lf 1135011022027194524) (lf 1135011022027194524))) (node (node (lf 13892968591) (lf 1777753) (lf 1425443) (lf 13892968591)) (node (lf 6509830169) (lf 136905372803241) (lf 14362034262) (lf 6509830169)) (node (lf 132503030849709) (lf 139104597409980) (lf 132503030849709) (lf 132503030849709)) (node (lf 127008023060679) (lf 3506539) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 29139004497941) (lf 1558296054712647706) (lf 1491118) (lf 29139004497941)) (node (lf 1482921) (lf 1974447) (lf 15369764960) (lf 1482921)) (node (lf 12685058197) (lf 3211559) (lf 12685058197) (lf 12685058197)) (node (lf 50033081294923) (lf 3449251) (lf 50033081294923) (lf 50033081294923))))))
set_option maxRecDepth 65536 in
private def p1872407 : Prog := (q (q (q (q (q (q (q (q (q (w 0x87228ec15d082d 0x72c162451f844e 0x103c1e54521838a 0xdce1b983908797) (w 0xf121c8c3ff07f9 0x148e15183fd07fe 0xf4219dc2d30675 0x149616483d186e2)) (q (w 0x342293c40f07c5 0x5141af4529813e 0x11ac00a452b8286 0x118c02b80148a5b) (w 0xdd4202452f88fe 0xe8e1f483a28a63 0xed21d2c3c90749 0x14d61e18533881e))) (q (q (w 0x1012237c46f0029 0x11f400a45338a66 0x11c6238801488fb 0x762232c4650029) (w 0xd7229bc299052a 0xeb229cc2bf0582 0x103c1d443ad87fe 0x5229dc3fb0753)) (q (w 0xeb41d0446388c6 0x64a29fc2510a7b 0xea41e14541822e 0x101e20484068a87) (w 0x2ec2a2c0590199 0x139423581088a8f 0x139602b80cc88d7 0x152605c808b0195)))) (q (q (q (w 0x152e02c80570909 0x153607680f10325 0x153e05d80b908dd 0x154605d805701a1) (w 0x154e05d80b908c5 0xe722aac05f01a1 0x103c1ce45318a62 0x8842acc3c30aaf)) (q (w 0xede20483b68ab7 0x157e13f855d8756 0x13d22b0c3ff0741 0x6d424c45638476) (w 0xb4c1634565888a 0x118623080148acf 0x522a6c54d0029 0x3b408d446988d2))) (q (q (w 0xaf4160834a8237 0x15ae0b5818e8ad3 0xdc41f3408d811a 0x121c130849686e3) (w 0xf6620783d887cf 0xfba1f9c3ff07e5 0xca41aa43ef881e 0x15b605c80ca881f)) (q (w 0x102a2b7c3fb0681 0xdbe1fe835506de 0xff60b9817b0355 0xfc21b3c40106cd) (w 0x10241e645718812 0xc9416483cd87e2 0xf9620383e487e3 0xac22b9c08701a1))))) (q (q (q (q (w 0xe72158c0f30576 0x91419a439d8a4e 0xf761f483dc8a4f 0xd8c1ae81810669) (w 0xf6e20483da87d3 0x32a18cc31905ed 0x91c1b14097812e 0x17402f84608813)) (q (w 0x15de28e84948aeb 0xf8a2bcc2eb06ad 0x7cc0f5457b8752 0x15fe12e82590afb) (w 0xf3a2c0c2eb0625 0x4840c743ff87fe 0x9b40ec45838236 0x9d40ec426d84d6))) (q (q (w 0x161e07e81a28b0b 0x162617383010561 0x64c2c5c0770195 0x58c07e81608b1b) (w 0xd3409482e082c3 0x160c0c941638692 0x10a621480148b1f 0xdd61ba840506ad)) (q (w 0x73c00383670729 0x1f4017802d06cf 0x34c05380a90102 0xbe07b8014805b) (w 0x332069c23503b1 0x8fc11e40f7809e 0x8c12e825b047f 0x101604e80cf072b)))) (q (q (q (w 0x85615682150551 0x76412282f706b9 0x764122835c8b23 0x7a218bc231062e) (w 0x8b415141e983e6 0x164e1e483ea83e7 0xd9e0ff820306cd 0xdd613e83750769)) (q (w 0xa8a1dac2eb05c5 0x7622cac2510a86 0x161213bc27704e6 0x8c4069458584e2) (w 0x9a4291834081a7 0x78c12e423185a6 0x9fc29a829e8a47 0xf1e2c983c68b2f))) (q (q (w 0x156615185590439 0x4341b683c10701 0xb241628007023a 0xec61e483b08703) (w 0x164e12b802704b1 0x95a2ccc2250555 0xa9a2c9c59303d6 0xd22153c219042e)) (q (w 0x48c170459b85ae 0xe661cc81ce8b3b 0xb14164811d05a9 0x9be13785928b3f) (w 0xef22adc55b0545 0x27c23f43bd8792 0xf3e2b083ce8793 0x8722b0c2430559)))))) (q (q (q (q (q (w 0x78c12b45a183ba 0x168e01e80ce83c7 0x14ec12645a58196 0x5be078816e8a77) (w 0xcda19ac2c10669 0x3cc15943378582 0x5b6078816c81e7 0xcca09dc0ef0275)) (q (w 0xafc17b42b38582 0xb8615e82e085ef 0x149a199c0590ae9 0xadc16a45278582) (w 0x3a60748166856f 0x4ba086c0e50219 0xafc18c412f81ce 0xb560e3836682cf))) (q (q (w 0x1a18bc2a5062d 0xda4003431986da 0x1e1b5800686cf 0x3d21b4c37b01e9) (w 0xe5c0e740f586fa 0x8461cd8210839f 0xde21b5c39306ed 0x10041c2436d8726)) (q (w 0xde6201838886ef 0x3d21b3c40306cd 0x100c0e740f58806 0x1e1f08006839f) (w 0xe6218cc3c10631 0xe341c1437b8782 0x3b6076801486fb 0x5207dc0fb0029)))) (q (q (q (w 0x3bc00a40e381c6 0x3c6078801481df 0x5207cc0f90029 0x11cc00a438388ce) (w 0xe2623c8014870b 0x521c6c4430029 0x11dc00a439388f6 0x5620a8014872f)) (q (w 0x422006c00d0211 0x4c08440118022 0x3ce15d80f28027 0xc5a084c21702cd) (w 0x14ec19d4167846a 0x8d610085a0842f 0x121215dc3b7073d 0xc5e112822f046a))) (q (q (w 0x3c219dc0210325 0x4ea1ccc011001a 0x14f4111439b8086 0xf862ae82828783) (w 0x10061b0814d05ed 0x304035817f0105 0x1182035c0cb017e 0x20e0088013001a)) (q (w 0xcf205fc1e504b9 0xdc41c883150382 0x15941aa840d0816 0x12641948297050a) (w 0x89424781d9052a 0x306248849505a6 0x5fe18f83f30741 0xbe424982af062e))))) (q (q (q (q (w 0x12442c984870476 0xaec13e41c1845e 0x90412181c0845f 0x30414a84990652) (w 0x123c0ec8489092e 0x123c2b081d88183 0x14cc13e40c18182 0x1214175820106a6)) (q (w 0x70618083070926 0x8041a985310439 0xc04249429785d6 0x95c24281db052e) (w 0x70411d848703c6 0x90c1128499050a 0x125c19484890482 0x123c0ec82950932))) (q (q (w 0x90c15684950182 0x30417d848f03b2 0x6a405c816c8183 0x90c0b141c1835a) (w 0x30424781d9048e 0x9f41de83ea82c7 0x121417582010622 0xa1418083070926)) (q (w 0xdd20f1c23b044a 0x126214bc2eb0402 0xb2c12b41e383c6 0xab416881e3090e) (w 0xa5412181630692 0x76424482470482 0x58e24a80c1091e 0xb1413e83bd07a5)))) (q (q (q (w 0x1214157820103ba 0x8ec17c82fd0926 0x121c17e826e83c7 0xa141a482d103c6) (w 0x166c24884890482 0x764123824302c6 0x70a060c0c1091e 0x254230416386e6)) (q (w 0x25419941e38136 0x3041544241819a 0xd7417483108487 0xca41d7849906e2) (w 0xb4c0ee8217049a 0x2e401080ec842f 0x33c06585a50326 0x93c191808702ca))) (q (q (w 0xcfc1fd83a907de 0x124410b848484df 0x5342c883010606 0xca424c836106ba) (w 0x65c23f848104de 0x125406082ab044a 0x9cc215824504be 0x76413584870476)) (q (w 0x85e1218497091e 0xa4c0da836f067d 0xca40bf426f8652 0x124424c8317055e) (w 0xbe417d81670926 0x121c11d848f0556 0x123c0ec824304d6 0x30610b84970182))))))) (q (q (q (q (q (q (w 0x93417183dd075d 0x8ec10081dd055e 0x5fe02880ce82cf 0x33a060c0c10911) (w 0x9c412142178136 0x30624781d90182 0x90e197840106b9 0xee2135c1810669)) (q (w 0x9ac1b1427187e6 0x123c041426b86ba 0x2bc02680c88107 0x95c03a823c8193) (w 0x804249407584b6 0x834105821c84af 0x28605080be8417 0x2fe0d781bb0275))) (q (q (w 0x6b209dc1e504b5 0x93205bc139016e 0x77c03a41e583ba 0x6ec04141df83a6) (w 0x6440b9816e841b 0xddc09741738326 0x5ac0c9427386d2 0xbae0cf834e8597)) (q (w 0x75c060430785b6 0x14dc15440c183a6 0xc5e05780ca8623 0x792194c02703d1) (w 0x5341b0432f8476 0xa861e382a0867b 0x83219fc2f306bd 0xc9c1a5420d82f6)))) (q (q (q (w 0x90e12181d886a7 0x9ae0ec82ef04d5 0x3a2177c091031d 0xec41fb43558716) (w 0x75e0eb82f686d3 0x8b40f983c70629 0xdbe11d824e83e7 0x32a1bac23b0499)) (q (w 0x15741294377812a 0xf1e11d838b84fa 0x9d613a85370555 0xd32135c53704d5) (w 0x91c0ec43318662 0x9d613a82ac87d7 0xcda1efc3a507bd 0x2540b743ef848a))) (q (q (w 0x33a200c18d0322 0x98c24344038122 0x103609b81ac8817 0xe9a20ac23b0b2d) (w 0x4e40d743a782c6 0x4c00884628887 0xa242cb4463894e 0x118e006846288cf)) (q (w 0x11ce1ba823b0abd 0x15ba23bc0b50199 0x8a42ac44798752 0xa7c29a827c88f7) (w 0x7741e0832e8a63 0x8ec1f0832e8783 0x118e253846287c3 0x129e0d680770351))))) (q (q (q (q (w 0xc7a019c1270065 0x7c0784127879a 0x5d40df43cd80e6 0x3c2299c14702eb) (w 0x8c2be453580e6 0x14b229dc25d04b2 0x6aa2afc09b012a 0x26c29a40bf817e)) (q (w 0x33a29ac191031a 0x162c0c74561809a 0xbd41b1456f812a 0x15f615783208aeb) (w 0xc522c5c1dd0441 0x2d406545918456 0x143c0ee82228b27 0xc641c3459b89b6))) (q (q (w 0x34232412f825e 0x33a18cc4b90022 0x1686047838780b6 0x165a15dc2bb043d) (w 0x80425e45a584c2 0x16a600983188b4f 0x6b22d5c13701dd 0x91c19a45ad8176)) (q (w 0x32a2d7c36306be 0x17c08d45b18122 0xa2415045b38042 0x169611d85a48b6b) (w 0x702292c5250775 0x102419a41c18376 0x16de0a980c68813 0x16e6167830101e5)))) (q (q (q (w 0xf141c8834105a2 0x125c09d83e70546 0xf9c0ee855a8277 0x4ec248825b090e) (w 0x4ee02680210046 0x96c0f581d30479 0x22c29780cc83d7 0x22e0658091011e)) (q (w 0x154a047c2390b2d 0x22c23f849b0b42 0x96e20482b2847b 0x38414482a10629) (w 0x112425a82d3045a 0x130425f84bb0832 0x12d2150c0b90162 0x2cc18a84490b6a))) (q (q (w 0x1194169822d01c2 0x130425f84bb0832 0x100c11e42a18542 0xe4617f84be8567) (w 0xe841ff82c705a6 0x14ec25981dd0446 0x24408581170976 0x8f40d084c1009a)) (q (w 0x8040c9805f0962 0x12c425a8305097a 0x17c05c807700f2 0x22c159823d0122) (w 0xacc02d805701f2 0x83417a835e80bf 0x97c13b826f0932 0x30404283350156)))))) (q (q (q (q (q (w 0x111424b8105032a 0x23c050853a810b 0x169409d848704be 0x21424582890452) (w 0x144242841701ae 0x2bc0ca805d003a 0x125c048819d0332 0x1184244823d0342)) (q (w 0x2d422280b90176 0xacc02f808b0902 0x2e425c8012803b 0x17e02d854c80bb) (w 0x15340418091070d 0x7402e83190176 0x2440ce81990116 0x4540b9401d847a))) (q (q (w 0x21604f80ce80bb 0x14ea045c5230b65 0x214090808b059a 0x1e412e80770326) (w 0x7aa03cc09f0a9a 0x168c03c4085847e 0x8a42ad4079813e 0x23e11682308117)) (q (w 0x1e604f80790195 0x122c24a80dd011d 0x125c21584170922 0x2c02e8480811f) (w 0x17624d809f00f2 0x5203cc0b9012d 0x25e02d805300ae 0x28604e805b01a1)))) (q (q (q (w 0x154a055c05b0a5d 0x2ac06780cd013a 0x17c067409d80f2 0x2ec065405f813e) (w 0x27404f805f01bb 0x3e602e805f80f2 0x88a09dc0790809 0xfc0d64199845e)) (q (w 0x1720cec0bb019a 0x5b40d7413b8276 0x27c066803f07fa 0x4ec23080bb0196) (w 0x17602e807901f2 0x1e606683cd0355 0x1e207cc23b08cd 0x86417b4079833a))) (q (q (w 0x5b605d80cc8277 0x7ae05c8155035d 0x22a10cc0b90199 0x2ac066408b83ba) (w 0x8be05a822d88fe 0x129411ec25f0559 0x87428f8251044a 0xeec1dc83a3075a)) (q (w 0x127c0ee82010502 0xc2418584ad0952 0xc14255808705fe 0x27425084a3019e) (w 0x8d211fc47f015e 0x127c25481dd0a7e 0x97c112830b0612 0xa2425282a90556))))) (q (q (q (q (w 0xc14255823f050a 0x128425180cf010e 0x2ac223847f013a 0x276116822f08fe) (w 0x7ac04e40ab8432 0x32a055c47f0156 0x27405c80ab00e6 0xd7c09d836080e7)) (q (w 0x2ae112823c813b 0x4ee119823703b1 0xd2c1a681f70b39 0x74c2ce834e83d7) (w 0x8660f58337048a 0xa02112c2dd0639 0x49c162422d8402 0x76616c81d8824f))) (q (q (w 0x2b2117c3e70915 0x99c21740ad803a 0x45401542338982 0x14d2015c05b0136) (w 0x99c21b423581da 0x98c281423d84c2 0x10ca11ec23d087e 0x163211fc4e104d2)) (q (w 0x7d41f54245812a 0x85615682150552 0x9be07f810f0801 0x8f611e823f09d9) (w 0x8fe28082630875 0x63c02b807b0a99 0x27c29480a104b2 0xdbc1b4832480f7)))) (q (q (q (w 0x2e42a640a18476 0x96604f85290176 0x34213bc0950ad5 0x7742ca42818176) (w 0x9440ee85628567 0x2e407642c7849e 0xa0614080c7059b 0xa0a166c0bb0599)) (q (w 0xb7610082af0a4a 0x157a084c14b0211 0x4c1cc42f5813e 0x4be073812e8633) (w 0x7aa10ac2bd0429 0x12e42d441eb8ad2 0xc760268572857b 0x105c24582290909))) (q (q (w 0x1202114c2ff05fa 0x8041e0436185fe 0xe66058837686d3 0xf820f5c11703d5) (w 0x7ac0c843c58402 0x22e0458424879b 0x942021c04302b1 0xf9e0ee82d308f2)) (q (w 0x16621f5c2270565 0x14c0674405850a 0x10ce08984008813 0x18a21fc37f0219) (w 0x125a223c0f70076 0xb5c1a5440f881e 0x14d408a80ec88cf 0x11e61d4836e81db)))))))) (q (q (q (q (q (q (q (w 0x26c0b9449f8786 0x128e04a80d08943 0x63a252c20105c9 0x7ec01844a980ba) (w 0x7ee11d831e8063 0x96e179825b067d 0xcfe0ac81830351 0x1602255c1690631)) (q (w 0x12aa1f2c57907ca 0x12b60d781ad0372 0x9408884ab031d 0x1386133836e804b) (w 0x2742d781d70669 0x5f604e817d03af 0x86010801f0321 0x10fa19bc169066d))) (q (q (w 0x2640c7443f81ea 0x64408984aa8a03 0xfbc1a74503831e 0x6dc0d5451f8696) (w 0x25404d84288a47 0x4c00680ee8a4b 0xd4e16883528a5f 0x12ec25a83690965)) (q (w 0xa242374369897a 0xe12238c38d08e2 0x14140088013001a 0x14fe04a80ec8a0b) (w 0x161a2a9c27701d9 0x1e4065455b8206 0x2cc07b4079816a 0xbbe00e82ee8abf)))) (q (q (q (w 0x16422b1c01d0ab5 0x149c154456b82ba 0x15ce1a382a88a4f 0xaa22bcc2af0649) (w 0x50c0df45878b0a 0x94a0a1c1ab035e 0xcda2c6c1c50392 0x442974247848e)) (q (w 0x121419784908a5f 0xb5c1a745918912 0x44255852285af 0x165e19b834c8b2b) (w 0x166606c80e10825 0x4400680130711 0x167610983628027 0xfc60ee82af07e1))) (q (q (w 0x4a037c06f02dd 0x9a426040138a16 0x9a60cd833082df 0x15fa0b7c16f085d) (w 0xa60c8825d0052 0x7a207fc0ff0865 0x13a2013c02704aa 0x2cc2a2423f847e)) (q (w 0x10bc13184b284ab 0xcc6010823484bb 0x10ce11a81190a69 0xcc20bfc09b02fd) (w 0x32c067803d0ade 0xc609580308663 0x1492095c09f0951 0x40c12d44a98122))))) (q (q (q (q (w 0x9ce073827284b7 0x14b210cc5690431 0xa742a78471082a 0x7ca20ac0bb015e) (w 0x27c198447185a6 0x14d615780a08a4b 0xc0c2c4819d040d 0x16241818206833b)) (q (w 0x8ce11984b28adf 0x168e25a82930891 0x10ea2c6c58d098d 0x12222d2c4e904ce) (w 0x5ac07844e189c2 0x106423884b68b53 0x12da238c4bf0976 0xd522d9c4b304c2))) (q (q (w 0x15c12c4007800e 0x5ac0c880ed022a 0x4ae04f812b00ba 0x14021aac5b30981) (w 0x174292450182d6 0x16ce0cb84288a4b 0x10ac14e8197011d 0x16d605c8376811f)) (q (w 0x10520b6c05702d9 0x38404b4415816a 0x16f606f84288b77 0x16d42dd80cd0176) (w 0x170606f842e8b7f 0x2660b580990b1d 0x24406e854908c1 0x2442dd80ce81bb)))) (q (q (q (w 0x15322e1c5490b77 0x57423840938126 0x160c16544718832 0x21c270454d82d6) (w 0x34405c841489c3 0x15412c848709c2 0xfec11383a9090a 0x65c04783410462)) (q (w 0x1244169842b01be 0x1494117405581ba 0x165202ac29d00aa 0x11a2047c1ad0376) (w 0xe1411882270616 0x5b42da84290b66 0xb4c0ae81f281bb 0x15442048385002a))) (q (q (w 0x37400e809104ee 0x9dc2a8852c802b 0x98411e801d0122 0x16fa06ec12b053a) (w 0x15406e80150b86 0x89c18584b0802b 0x12ec21781970462 0x244204847080ab)) (q (w 0x54240829d00aa 0x10640ae82a080ab 0x74048807b0812 0xa7412f816f06aa) (w 0x16ec058844880f7 0x1542e080d90b62 0x5600a848100f6 0x15604a816d0711)))))) (q (q (q (q (q (w 0x1542a8856d0711 0x5600a84bf092a 0x15604781330b29 0x3ba03cc1bd00f1) (w 0x1ee0d681ab02d6 0x23e05c80b50719 0x2e41c440dd8176 0x16c4214416f8176)) (q (w 0x2cc0488426837b 0x7ce06f80d9019e 0x68a049c0930851 0x8d401780fb0146) (w 0x37c0de402f8126 0x28e2dd85bc8127 0x139407dc015092d 0x134029808a8347))) (q (q (w 0x1554068823d09ba 0x9dc04a84ed003a 0x68c1c9829d0256 0x130407d80150a22) (w 0x130405d808b802a 0x2e41c940fb802a 0x1304045801501f6 0x2ec1c9408b802a)) (q (w 0x157c1c940fb8172 0x38422e84250732 0x5600a808b01b2 0x121c14f85430b21) (w 0x22e2a2829d045e 0x22c24482890889 0x80423d408b89ca 0x121c242841703ba)))) (q (q (q (w 0xa74248822f0926 0x30e12480c28347 0x68a0dec2550115 0x22c2af81bd05fe) (w 0x22e00a82f9002a 0x5404582ff0911 0x164042853a8117 0x22c0078529013e)) (q (w 0x118404a854c801f 0x22e11d857880b3 0x5417f800f00b1 0x166042857e801f) (w 0x5417f800f0901 0x561b08014801f 0x2fa03dc40d00f5 0xbc20a408581e2))) (q (q (w 0x3c05c800f0176 0x2ec017852c817f 0x2e405f8261001e 0x1042007c015001e) (w 0x3dc00ac0e101be 0xddc06580930122 0x364047402f801e 0xf40f9408f8176)) (q (w 0x3c0478480807b 0x14c2cc408f805e 0x28c03880b1019e 0x23c007802f007a) (w 0xbe0058394801f 0x104201ec137035d 0x36c209407181ae 0x1c4213408f81aa))))) (q (q (q (q (w 0x1940a4804a80e3 0x23c038404b80c6 0x10bc06a844880c7 0x10d406a844e80cb) (w 0x10dc06d841e80e3 0xb7c1754015802a 0x28e10083b48127 0x10a205fc2370559)) (q (w 0xaec13e40d78abe 0x7c01740e18402 0xbe0278060803f 0xb6c18381e9059d) (w 0x52605d844280c3 0x3b2037c17700dd 0x74048808d0aa2 0x5de19d858e811b))) (q (q (w 0x68e19282710505 0x5620dec29307c9 0x9ec15341e98a66 0xeac1db827c83e7) (w 0x8c61ce821e845f 0x8d62c5853d065d 0x9ca11bc2010331 0x1ca11ec13f02e2)) (q (w 0x8ec14142498a4a 0x81e109820684ab 0x58618582fd02c1 0x4ba109c1bb0359) (w 0xb9409f801b00d2 0x59c16480350142 0x143c2cd82af03ba 0xf741e883a3099e)))) (q (q (q (w 0xeac1db8283075e 0x6e100823b049e 0xd61e080c907c1 0x94a034c13b0555) (w 0x2fc18840c98476 0xc8c138827e817f 0x152097c165015e 0x2c250413f8176)) (q (w 0x9660dd857482cf 0x9860c88329069d 0xb5a139c2270545 0x6a213dc46707de) (w 0x126a144c1ab0736 0x127c151429d80e6 0x5bc03d429f84c6 0x6ec00942a1822a))) (q (q (w 0x6de08782a1036e 0x12ac009817b031d 0x5ba0bdc10f0a16 0x8ec11b42a1822a) (w 0x136c27c81dd0526 0x3442aa84eb009a 0xa8418285130256 0x143c0bd81b908b6)) (q (w 0x45e0db851b022e 0x5bc08b811500f5 0x80401a4117822a 0x80415781a2806b) (w 0x136c28780af0a26 0xc2c18480d1060a 0x5940b5838900b6 0x13ac27c823b0aa2))))))) (q (q (q (q (q (q (w 0x45e08b81930256 0x26c1c4816f0079 0x45c0c28117012a 0x99c00d84f882f7) (w 0x24404f843d09d6 0xc2418284db0a26 0x45c28c80870616 0x5ec29f81168037)) (q (w 0x8640c081ea8347 0x62408781a700aa 0x6c0bd81170a16 0x4dc184800902de) (w 0x28427c41818346 0x4c092834f04be 0x144c15781ad028e 0xc140ac816502d2))) (q (q (w 0xc242878181031a 0x27c0b7805709d6 0x6c0bd8117010e 0x4e0d181370012) (w 0x6e1ba823b045d 0x71c0e582e30999 0x5be11883128143 0x165a0bdc1390b59)) (q (w 0x147c17081d303ee 0x61417f830902d2 0x3260ee80c88303 0x3429b82590485) (w 0x68e2dc82db05b2 0x16a20d3c29904b1 0x15f427b41b78136 0x91c061833683a7)))) (q (q (q (w 0x152c11482b28187 0x122c04784870922 0xbe01780cd0856 0x124c24885350911) (w 0x59412f808f890e 0xbe404f82ff010e 0x7ae0c2816904f6 0x122a0fbc0390199)) (q (w 0x6b210cc42b0816 0x6dc09980bb0a66 0x15a428f82df0632 0xba114c18502d2) (w 0x21c0fb82290432 0x2404880310176 0x147c0db82ff013e 0xbe0c2816904f6))) (q (q (w 0xc60dc80470185 0xcdc01880c1005d 0xb7c18c81eb069a 0x15a417f81690a3e) (w 0xbe0db80bb030a 0x9c2dc82f9011d 0x97c04f808705fa 0xbc09f82df0126)) (q (w 0x6140b2856905fe 0x6da013c1b70312 0x37c14f402f8a8e 0x1254244848b044e) (w 0x21c242842b090e 0x9c0178091013e 0xc60db80bb09ca 0x10841b7857b0ad5))))) (q (q (q (q (w 0x108a023c4f509ae 0xf442b582c5055e 0xb1c0ee83af06e2 0x135429a84d8811f) (w 0x74a023c047011e 0xc32047c3230476 0x2ec13085b909ca 0x49409f81808127)) (q (w 0x6dc0c4813702b2 0x852061c1850ad2 0xbc01880930686 0x6240db8027013e) (w 0x97c0234031830a 0x24c1688031069a 0x2ec07b8189013e 0x614013802f036e))) (q (q (w 0x1252018c165010e 0xc601380310026 0x1264222822b0379 0x147420b84930912) (w 0x6b40d88495090a 0x4fc18c8133095a 0x2401880610612 0x15a405d80f701e6)) (q (w 0x6dc013809f005e 0xc60b481850312 0x87c02680c3090d 0x15ac11583e30aae) (w 0x134c26f841b0402 0xb4401884e909d6 0x61401780f70126 0x2ec04f80270312)))) (q (q (q (w 0xd4c191402f836e 0xeac1b88571062a 0x12440ee8253075e 0x147420b822b0602) (w 0xc0c07b84850476 0x125405d84870912 0x21c0b2802f060a 0x6dc04f8027030a)) (q (w 0xbe099814e804f 0xd3a018c22b0441 0x33a023c1a104f2 0x2ec05c81e30666) (w 0x11fa030c48108fe 0x121403080cb0482 0x11a2049c30b00c3 0x30e02d81570596))) (q (q (w 0xa7403084b1019e 0x12c403085510126 0x5b425840f38126 0x3cc04d809508d2) (w 0x24e0498061053a 0x702079c0270321 0x3cc0c641258206 0x446088819f01e7)) (q (w 0x2620abc20d0901 0x66404940998016 0x2e005854c82db 0x24a0c0c3e70125) (w 0xb74049419987d6 0x30e18580c28343 0x30a007c339001d 0x170425b40c380ae)))))) (q (q (q (q (q (w 0x10bc0cb84c0836f 0x6f619e835c8373 0x70625283df0445 0x74e22481b50985) (w 0x7ae11083cf0acd 0x7920fbc04d0445 0xd920f2c2730a86 0xc6c170420d8ae6)) (q (w 0x52c1b141f583ea 0x4140ec4215828e 0x76610a8299052a 0x3f40ec81f50559) (w 0x2bc0d684bc83b3 0x6cc08e843e83eb 0xf440e1856b0592 0xfe41fa837306e2))) (q (q (w 0x13d404781dd055e 0x13dc184815f022e 0x135410385890912 0x2fc00b8161083a) (w 0x5940c2813f0a9e 0x10d40d680d50352 0x56c23684f1096a 0x50409e810501fa)) (q (w 0x52c10a835f064e 0xd3c0ca8047028e 0xabc25e404783b2 0x120418483050976) (w 0xc8c18f81650352 0x8042c481f4811f 0x45e13f827d03fa 0x45c1dc83f3011d)))) (q (q (q (w 0x504023823b0126 0x8541af8327050a 0x4ba023c1470296 0x113c0d681a90476) (w 0xa140a080470892 0x8541af83270536 0x492023c1470296 0x11e023849b0282)) (q (w 0xabc11682710641 0xc2418284e709d2 0x2bc0b28093090e 0x12cc26f81ad0352) (w 0xc9c1428141008e 0x8540a5814706be 0x14dc0f882ac808f 0xa54082804700ea))) (q (q (w 0x115429b4047842a 0x4142c340758536 0x6f40818527034e 0x45e10d8092811f) (w 0x672097c1050b09 0x6ec0d382f1026a 0x1614023802e827b 0x6ec0d381050076)) (q (w 0x5441a380f2805f 0x1024024814f008e 0x6a40d68027005e 0x16bc1af830d0262) (w 0xa6c0dd81a70206 0xbe08b813d011e 0xe5c237820102dd 0x25c02d815d0456))))) (q (q (q (q (w 0xf3419f804d0186 0x6a4013830d0026 0x158c076403b894e 0x4fc253803b061a) (w 0xba41ac814b028a 0x6ec08280fd005e 0xbe08b813d011e 0x38201dc26d03bd)) (q (w 0x124c20b822b0ac2 0x4fc05f81e3092a 0xc2414280fd0476 0x69c2c2813d0126) (w 0x40c19a8105005e 0xc24243808f052a 0x68c2ad4049805e 0x3c40c1801d03c2))) (q (q (w 0x6a4253813f0866 0x3f408180490a56 0x14dc09e802f0376 0xc24244808f020a) (w 0xec29b4049805e 0x69c082802f0092 0x34c112402f811e 0x4bc02382950a6e)) (q (w 0x23c017825b05e6 0xbe0dd81a7020a 0xee104820f05c5 0x12621380d9086d) (w 0x12406f80d508a1 0x25e1eb82b6811f 0x30e0ba814d05cd 0x2e4069c05b0709)))) (q (q (q (w 0x12442a880cb019e 0x7ec27140d98976 0x3c615c82b509e2 0x5c4033c067000d) (w 0x4be23c838e822f 0x4f604a809b0719 0xbec24982970929 0x24c243823b0602)) (q (w 0xc2422282930aca 0x924240414186a2 0x14c20a0c3090282 0x93a0a2c48b0432) (w 0x13404380e10156 0x2ae05a84770196 0x2ac24580df0289 0x8ec13e83b9075a))) (q (q (w 0x8042158481090e 0xc0424982490126 0xc2424080b50b62 0x3862c984808157) (w 0x2ae14e80ab0281 0x32c035803903c5 0x2d406084770b62 0x119201cc4810916)) (q (w 0x1ae06684e500b6 0x1194065c05b042d 0xc2401c40b38166 0xa740558285050e) (w 0x2c405940ab8282 0x119404d80d08163 0x1192059c0b10946 0x126c059805b0732))))))))) (q (q (q (q (q (q (q (w 0x2c624d80b109ca 0x2c2059c0b509c9 0x7dc23b40cd8b26 0x8ec12983af0746) (w 0xc140ee83970402 0x21c04a809b05ea 0x2c40598093019a 0x50603980b0819b)) (q (w 0x33423b839901a5 0x2ac05881410166 0x5b418e838a8163 0xa5c17f80128167) (w 0x33604981b50526 0xf6c1ff80a30b3d 0xdec1cf83a107aa 0x13413282670446))) (q (q (w 0xa3c15780d1006a 0x77411d80b30516 0xb32051c0930402 0xf1a069c193022a) (w 0x8ec066414183ba 0x25417a8305072e 0x6240f440cd8136 0x4dc05d807b035e)) (q (w 0x4f203dc09b00ae 0x2c41a8807b019a 0xfdc1de827c80f7 0xe5c045823b0402) (w 0x5940b583850a5a 0xff42db818a819b 0xc1406681af0286 0x34a09ec12b0126)))) (q (q (q (w 0x24c09e8305019a 0xd4409580b10156 0x1ec1c3829300f6 0x28c2d88426819b) (w 0xc1422c844b08a6 0x4f622b812b089a 0xc9401b832d00cd 0x88c2528253063e)) (q (w 0xe8c1ee83ad07e6 0xabc14183bb0772 0xc1422c823b0402 0x4f405780dd002e) (w 0x1104225844d03ba 0x1ec2a880cd08ae 0x2c405580930256 0xddc035406780e6))) (q (q (w 0x2f4052825280d7 0xefc1dc836d075a 0x1ce11d847304fe 0x10bc035807b815e) (w 0x74c2d1844900ca 0x149425981dd0162 0x19c25d849b06a2 0xbba032c0930156)) (q (w 0x11cc12f80ad00de 0xc5c04885250966 0x12cc0ee80650122 0x12ec24d85a30a4a) (w 0x2ac04980b100ce 0x2ec010846080cb 0x11fc2a485b10806 0x19e0328481003a))))) (q (q (q (q (w 0x8e411d8029090d 0x124a014c0930436 0x121c0df83f102f6 0x46c230805901fa) (w 0x840b281690216 0xa40c781910016 0x11fc049821b01a2 0xb9a010c4810922)) (q (w 0x101c09c835705d2 0x7f410083ab0926 0x77411d80b304a6 0x21c1e481e3090e) (w 0x1204248847f0126 0x111414983510aca 0xa605582b100ca 0x1be01f80c302f5))) (q (q (w 0x12542bb83a70061 0x1184028841705f2 0x28c0fe849300de 0x121c0ee823b0166) (w 0x1340bb819500ba 0xa400580d10042 0x124423f80930562 0x120c24684810156)) (q (w 0x35414983510aca 0x19422280670856 0x24c0ee80728043 0xa429284868053) (w 0x10ac06a8021015e 0x11142b2829300ce 0x2ac248847f06a2 0x7c294402180ca)))) (q (q (q (w 0x121c04f809900b2 0x120423f80930436 0xa141438038803f 0xa6010806508fe) (w 0x5240d88027081d 0x8042038493016e 0x78c12981410756 0x12440ee847f010e)) (q (w 0x2d400f823b0126 0x2ac03284810042 0x19401080e10052 0x3ac2528474803f) (w 0x99c0c0402181ce 0xbc0924027832e 0xe6406b40298262 0x54024842d02fe))) (q (q (w 0xbdc0e881f2802b 0x75c0bc809c8063 0xa9410640398512 0x14600f84c28093) (w 0x16627b801f0a2d 0x1222032c16307d9 0x12d2033c499003e 0x37c00a405180a2)) (q (w 0x1e0b88006802b 0x1be03c829b036d 0x1ce21c80d508a9 0x12a03cc0530889) (w 0x354215404b888e 0x4ec025805300f2 0x23c03980bf03f2 0xa64039853700c6)))))) (q (q (q (q (q (w 0x12e037808f052a 0xf0c1d483750911 0x14e03080df04e6 0xa1424482010035) (w 0xc04249803107d2 0x76c029848b0182 0x4a424b85b904ce 0x184247819f0226)) (q (w 0x11fc17d8495090e 0x118200dc01d0856 0x78c05c81930232 0x20c255813f07fa) (w 0x6e23f848f0036 0x6c4244812f0385 0x105c2bb803901b6 0x99c0cb80f70602))) (q (q (w 0x2ec08980f3092e 0x2440f1842b027e 0xbec00d8503010e 0x6e23f848f090e) (w 0x9541cb820108d1 0xc605780b90a9e 0x19a00dc3090035 0x79200dc01b0612)) (q (w 0x10e400a850b04c6 0x1414049808d05fe 0x11ac11d84ff0612 0x41c08284b90256) (w 0x2ca00ac4f30202 0xd7c14281b100f6 0x143429c80750096 0x13cc00f823b0402)))) (q (q (q (w 0x77400a808d0872 0xc14282846b0a12 0x20c25c83090256 0xb040ea809308c6) (w 0x4140838101057e 0x32008c011002b 0x54135400d802a 0x12e00a82748073)) (q (w 0x92029c0150955 0x542814025802a 0x18e00a852e80c3 0x1a202ac01500a9) (w 0x5409f4069802a 0x66c01280f2802b 0x15441c1406f8206 0x120c04885490b42))) (q (q (w 0x3a2039c49d095e 0x434195837f06f2 0x148418f8325023a 0xeac1e885710592) (w 0x10c4133824d075e 0x12bc09584c700e6 0x40e581c50996 0x120c24e81c9000a)) (q (w 0xc24241400589a2 0x120c184800480e7 0x148408e810c800b 0x40e581c50592) (w 0xdf418780968003 0xb2400080a1023a 0xe8c1e883dd043a 0x714093831f07ea))))) (q (q (q (q (w 0x7340e481cb038e 0xc9408e823c8003 0xb2429080a105ca 0xeac1e883dd0ae2) (w 0x72c0e381c5075e 0x13340e480030992 0x13406980d08007 0xe94192822302ca)) (q (w 0xb141e883d307ea 0x21c12f834905a2 0xc9c001858d049a 0x132c26383050002) (w 0x71c0e280730256 0xce424181c90396 0x131400284af093a 0x418584828003))) (q (q (w 0xe088800c8003 0x1624a8013097d 0x5cc23280c50085 0xb24085824502ce) (w 0x1ac18284bd055e 0x149425981dd0902 0x662009c0930936 0x11a021c4b7036e)) (q (w 0x4c08481470092 0xf44021804b060a 0x742408251075e 0x126c29284b303ba) (w 0x8040a040138126 0xc1414284bd096a 0x97c12e84b70552 0x12cc24080930026)))) (q (q (q (w 0x4e00e849b0a4a 0x914125810b0341 0x15c2328369096a 0x2bc25e804d00b6) (w 0x12040358305019e 0x149425981dd0586 0x4c04380930936 0x1202009c4810722)) (q (w 0x8ec0d040438612 0x12f420084b50216 0x4c0358305015e 0xaf402184bb03ba) (w 0x149425984810126 0xf1425a40138936 0x10c05784bd0976 0x1204049806b060a))) (q (q (w 0x97c24d85250966 0x4e24d801304d2 0x12fc17c85a707c1 0x21c18484bb0302) (w 0x100c06781b90466 0x12d429284b30126 0x126c03580af0982 0x2b411940438902)) (q (w 0x1b4062852504be 0x10c02d805708ca 0x11e240849b00d6 0x77423984050469) (w 0x12ec00784b7008e 0x31423280770a82 0x10c026805b00ae 0x1204049806b015e))))))) (q (q (q (q (q (q (w 0x12d424d85250966 0x144009800f8982 0x10e03285808027 0x126c009819f04dd) (w 0x60400240478902 0xbfc0dc84b30466 0x6440438091013e 0x120424d8013021e)) (q (w 0x67c00740498982 0x4a007c0130936 0x122009c49b01fe 0x3c00984bb008e) (w 0x4e00a8066801f 0x6c07e816b0866 0x4c0f14015801e 0x6c07e8015031e))) (q (q (w 0x4a00ac309001e 0x1404030843301fa 0x3c00a809f00be 0xd2c0f584968027) (w 0x105c2c4822b06b6 0x24c026804f0082 0x31c007817b0272 0xfc424982f9000a)) (q (w 0x121c0ee84890476 0x2ec04984910a4a 0x4c2c78165001e 0x122200ac0670012) (w 0xb241e983b10192 0x6240a48493055e 0x46c0918015010e 0x121c0ee800f0012)))) (q (q (q (w 0x24c00984910a4a 0x16742c440098216 0x124c09a82f10ade 0x12240dd823b07e2) (w 0x63c012816500ce 0x42c00481e308c2 0x1494243800f0126 0x1222004c0130922)) (q (w 0x15c417c84930116 0x99c00282510756 0x2440b2842b004e 0x6440c68497010e) (w 0x774007800901e6 0x4c2488525090e 0xf7425240098126 0x122200ac3af0912))) (q (q (w 0x2540054025806a 0x26009800f0012 0xf4005c00f0aa6 0xcc40c48009001e) (w 0xf405d80ec807b 0xf6007800904ee 0xe1417f80270009 0x2ec07d82f50952)) (q (w 0x21c00482770026 0x3c07983310136 0x13940054013807a 0xc2004c0090026) (w 0x153c18280c90aba 0x24c10d80870136 0x1a005c00f0176 0xc7c00c80370112))))) (q (q (q (q (w 0x88c25282530116 0xe8c1ee83ad07e6 0x80415783bb0772 0x10a41cb80310476) (w 0x2ec10d854f01c6 0x24c0ee800f0172 0xdc08b40078002 0x12940458223063e)) (q (w 0x24c0ee8201055e 0xa009c0010476 0x1694017851504d2 0x1740078059047e) (w 0x6612f8009003a 0xe8c1ee83f30025 0x95407283bb0772 0x24c0ee82010342))) (q (q (w 0xcc01540138476 0xb540f6840903ce 0x22423983e1051a 0x11d421d84590032) (w 0x2bc02e80130a0e 0x5c00581dd016a 0x3c1618305000e 0x2400e80930436)) (q (w 0xb420484228027 0x80c21d84590032 0xa0c07881ff0402 0xf741db85710042) (w 0xecc1d783ab06d6 0x65411d80130192 0x2c05a80af00ba 0x24c0078305000e)))) (q (q (q (w 0x4e0008009003a 0x82c01d82ed0421 0x73c07a8045040a 0x7bc086837f06ce) (w 0x47c03f808100fa 0x2a405382c9058a 0xdac1d183d107ba 0xb1c1d983af075a)) (q (w 0xabc04981dd0586 0x6d402140198002 0x1427e815b0456 0x69417f802902b2) (w 0x1024069800d083a 0x13ec277811100de 0x654049826704c6 0x10d4227811500b6))) (q (q (w 0x2400e80b500e2 0xbfc002400d801e 0x64a014c15d0043 0x5f2015c00f00a6) (w 0xbc015811105fe 0x70c0d881b509fa 0x654204841d0052 0xa600781150012)) (q (w 0xf0c10283cb0701 0xa427782a30ab2 0xabc23680170126 0x82014c00109ee) (w 0xa4204841d0456 0xdc17240218126 0xdfc1b382050446 0xb24162811d021a)))))) (q (q (q (q (q (w 0xe3c2ab83cb07b2 0x3400c80890042 0x10d403884f7055e 0x4c23684f1089e) (w 0x6541828007002e 0x3c05a8009003a 0x4005809303ba 0xe0378002800f)) (q (w 0x22416a81ed0072 0xdac0348417005a 0x122c1d980c1005e 0xa14148828d0406) (w 0x11cc1f080f9065e 0x24c0ee8195001e 0x35400b845f091a 0x4004801d0856))) (q (q (w 0xbc00184968003 0x174007821904ce 0xe004801d0856 0xc1f0800104ad) (w 0x11840338489088a 0x2ec0578093000e 0x600780b50172 0x35401780f90915)) (q (w 0x1224222801b0006 0x1244215846100ce 0x2bc004801d00ba 0x3c05a80b90176) (w 0xc2406c40078002 0xc241c2400b8136 0x2c00780b90176 0xe1a000c001000e)))) (q (q (q (w 0x4243852d05ea 0x17400780bb0172 0x1e06880018012 0x2540c285ab035d) (w 0x32c000800f000e 0x1e004805d090e 0xbd406582cb0a59 0x174243800700ae)) (q (w 0x6ba005c009001e 0x1c02b85a90002 0x17424380cb001e 0x54c005400d8012) (w 0x1742438007001a 0x8040e040078012 0x7c237400b8126 0x344291809508fa))) (q (q (w 0x36000800f02d2 0xe140cf80270725 0x1404380950952 0x3403182ff01a2) (w 0x4c409b81550036 0x2402e800f0196 0x6a006c0070002 0x3c099800900ba)) (q (w 0x164415780148027 0x124400380930436 0x4b400382670026 0x124c004801d0856) (w 0x4e006800f0272 0x125c0cf819b0021 0x2400781330026 0x78c0634011801a))))) (q (q (q (q (w 0x4600680010022 0x141fd82d30681 0x86c2c882f90752 0x1c00481950126) (w 0x67c24b80058922 0x3c00481350106 0xabc00584888027 0x44026812d0926)) (q (w 0x24c00381dd001a 0x99c0cf84968017 0x2c09a80130106 0x10ac003800f0922) (w 0x2e0068009003a 0x8c29583450b71 0xb2c2b180ef00ce 0x78c004805d0036))) (q (q (w 0x3c0068011007e 0x341fe800a801b 0x2e0008009001e 0x67c24b82670009) (w 0x1c00e842b0106 0x24007800107fa 0x140dd8066800b 0x4007800b035a)) (q (w 0x2140018034800b 0x24c033848900aa 0x124c0038001001e 0x94049400381fa) (w 0x125c1338493000e 0x5a40018083033e 0x3c00382cb0326 0x1244004801d0856)))) (q (q (w 0x6bc0074003800a 0x6c1098066800b 0x17400281850006 0x3c00480010016) (w 0x6142a885a88007 0x3c0058009035e 0xe00180cb0002 0x32c1408153035d)) (q (w 0x2400181870306 0x6aa002c001001e 0x484000800f02ae 0x1400480030306) (w 0x14e800500ce 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1872407 : (runProg 5 (evenMask 217) (s1872407,get4 s1872407 0) p1872407).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h31 h32 h55 h57 h59 h61 h79 h80 h95 h96 h97 h109 h119 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u123 := (R u127 (R u119 Z3257 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have good : Claims4 f s1872407 := ⟨⟨⟨⟨⟨(R u1 Z11 1),Z1866,Z3866,(R u1 Z11 1)⟩,⟨Z472,(R (R Z2300 u47 47) u61 61),(R (R Z4018 u23 23) u29 29),Z472⟩,⟨(R u82 Z909 82),(R u127 (R u119 Z2843 119) 127),Z4136,(R u82 Z909 82)⟩,⟨(R u82 Z1332 82),Z3505,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1983 u47 47) u55 55),Z3912,(R u65 Z126 65)⟩,⟨Z558,(R (R Z2459 u47 47) u64 64),(R Z4039 u27 27),Z558⟩,⟨(R u82 Z998 82),(R (R (R u57 Z2934 57) u59 59) u61 61),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1430,Z3683,Z1430,Z1430⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z2148 98),Z3941,(R u65 Z233 65)⟩,⟨(R Z721 u80 80),(R u98 (R u82 Z2587 82) 98),(R Z4063 u29 29),(R Z721 u80 80)⟩,⟨(R u82 Z1103 82),(R (R Z3096 u59 59) u64 64),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u32 (R u31 Z1611 31) 32),Z3756,(R u32 (R u31 Z1611 31) 32),(R u32 (R u31 Z1611 31) 32)⟩⟩,⟨⟨(R Z400 u80 80),Z2229,(R Z3982 u23 23),(R Z400 u80 80)⟩,⟨(R u32 Z797 32),Z2696,Z4115,(R u32 Z797 32)⟩,⟨(R Z1232 u96 96),(R (R Z3226 u125 125) u128 128),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z1782,Z3823,Z1782,Z1782⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u34 Z1906 34),Z3875,(R u65 Z24 65)⟩,⟨Z516,Z2333,(R (R Z4024 u23 23) u109 109),Z516⟩,⟨(R u82 (R Z916 u66 66) 82),(R u127 (R u119 Z2850 119) 127),Z4144,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1381,Z3555,Z1381,Z1381⟩⟩,⟨⟨(R u65 Z130 65),Z2020,Z3921,(R u65 Z130 65)⟩,⟨Z590,(R (R (R Z2484 u80 80) u111 111) u128 128),(R Z4044 u27 27),Z590⟩,⟨(R u82 Z1011 82),(R u57 Z2966 57),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3716,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R Z295 u66 66),(R u98 Z2163 98),(R Z3945 u29 29),(R Z295 u66 66)⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R (R Z2620 u55 55) u59 59),Z4087,(R (R (R u79 Z772 79) u80 80) u111 111)⟩,⟨(R u82 Z1114 82),(R (R Z3118 u123 123) u128 128),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3763,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨(R u1 Z423 1),Z2242,Z3994,(R u1 Z423 1)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2753,Z4119,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1262,Z3319,Z1262,Z1262⟩,⟨(R Z1794 u97 97),Z3830,(R Z1794 u97 97),(R Z1794 u97 97)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1929,Z3895,(R u65 Z29 65)⟩,⟨(R u79 Z544 79),Z2338,(R Z4028 u23 23),(R u79 Z544 79)⟩,⟨Z951,(R (R Z2880 u55 55) u64 64),Z4156,Z951⟩,⟨(R (R Z1392 u95 95) u123 123),Z3619,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R Z191 u66 66),Z2051,Z3926,(R Z191 u66 66)⟩,⟨(R u79 Z645 79),(R (R Z2538 u97 97) u121 121),(R Z4053 u29 29),(R u79 Z645 79)⟩,⟨Z1051,Z3004,Z1051,Z1051⟩,⟨Z1500,Z3722,Z1500,Z1500⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z2195 u47 47) u59 59),Z3952,(R u79 Z331 79)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z2647,Z4099,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R u119 Z1162 119),Z3177,(R u119 Z1162 119),(R u119 Z1162 119)⟩,⟨(R u98 Z1735 98),Z3789,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R u65 Z443 65),Z2261,Z4000,(R u65 Z443 65)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2788,(R Z4125 u109 109),(R u82 (R u65 Z864 65) 82)⟩,⟨(R u18 Z1297 18),Z3335,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u98 Z1826 98),Z3835,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u98 Z1948 98),(R Z3902 u29 29),(R u1 Z99 1)⟩,⟨Z554,Z2369,(R Z4033 u23 23),Z554⟩,⟨Z963,Z2901,Z4163,Z963⟩,⟨Z1423,Z3639,Z1423,Z1423⟩⟩,⟨⟨(R u65 Z221 65),Z2064,Z3933,(R u65 Z221 65)⟩,⟨(R u79 Z656 79),(R u34 (R u18 Z2561 18) 34),(R Z4058 u29 29),(R u79 Z656 79)⟩,⟨Z1069,Z3071,Z1069,Z1069⟩,⟨Z1534,Z3737,Z1534,Z1534⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z2219 u111 111) u123 123),Z3956,(R u79 Z341 79)⟩,⟨(R u32 Z793 32),Z2681,Z4109,(R u32 Z793 32)⟩,⟨(R Z1176 u95 95),Z3220,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3801,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩⟩,⟨⟨(R u65 Z450 65),Z2268,Z4010,(R u65 Z450 65)⟩,⟨(R u82 Z902 82),(R u127 (R u119 Z2834 119) 127),(R Z4129 u109 109),(R u82 Z902 82)⟩,⟨(R u82 Z1323 82),Z3458,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u98 Z1840 98),Z3841,(R u98 Z1840 98),(R u98 Z1840 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z1867,Z3868,(R u1 Z14 1)⟩,⟨(R Z509 u66 66),(R (R Z2302 u47 47) u61 61),(R Z4020 u23 23),(R Z509 u66 66)⟩,⟨(R u82 Z910 82),(R u127 (R u119 Z2846 119) 127),Z4139,(R u82 Z910 82)⟩,⟨Z1369,Z3506,Z1369,Z1369⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1984 u47 47) u55 55),Z3913,(R u65 Z127 65)⟩,⟨Z565,(R (R Z2460 u47 47) u64 64),(R (R Z4040 u27 27) u109 109),Z565⟩,⟨(R u82 Z1000 82),(R (R (R u57 Z2935 57) u59 59) u61 61),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R Z1446 u96 96),Z3684,(R Z1446 u96 96),(R Z1446 u96 96)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z2154 98),Z3942,(R u65 Z237 65)⟩,⟨Z722,Z2594,(R Z4064 u29 29),Z722⟩,⟨(R u82 Z1107 82),Z3111,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R (R u32 Z1632 32) u64 64),Z3758,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩⟩,⟨⟨(R Z401 u80 80),Z2230,(R Z3984 u27 27),(R Z401 u80 80)⟩,⟨Z830,(R (R Z2721 u55 55) u61 61),Z4116,Z830⟩,⟨(R Z1233 u96 96),(R (R Z3227 u125 125) u128 128),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z1789,Z3826,Z1789,Z1789⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u34 Z1910 34),Z3876,(R u65 Z25 65)⟩,⟨(R u79 Z539 79),Z2335,(R Z4025 u23 23),(R u79 Z539 79)⟩,⟨Z917,(R u127 (R u119 Z2852 119) 127),Z4146,Z917⟩,⟨(R Z1388 u95 95),Z3559,(R Z1388 u95 95),(R Z1388 u95 95)⟩⟩,⟨⟨Z139,Z2021,(R Z3922 u23 23),Z139⟩,⟨(R Z613 u80 80),(R (R (R Z2485 u80 80) u111 111) u128 128),(R Z4045 u27 27),(R Z613 u80 80)⟩,⟨(R u82 Z1012 82),(R u57 Z2969 57),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3718,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R Z298 u66 66),Z2174,Z3947,(R Z298 u66 66)⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u119 Z2626 119),Z4091,(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1115 82),(R (R Z3119 u123 123) u128 128),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3784,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨(R u65 Z434 65),Z2250,Z3996,(R u65 Z434 65)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2755,Z4120,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1273,Z3323,Z1273,Z1273⟩,⟨(R Z1795 u97 97),Z3831,(R Z1795 u97 97),(R Z1795 u97 97)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u98 Z1936 98),Z3896,(R u65 Z31 65)⟩,⟨Z548,Z2339,(R Z4029 u23 23),Z548⟩,⟨Z952,(R (R Z2883 u55 55) u64 64),Z4158,Z952⟩,⟨(R (R Z1393 u95 95) u123 123),Z3620,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R Z193 u66 66),Z2052,Z3929,(R Z193 u66 66)⟩,⟨(R u79 Z646 79),(R (R Z2539 u97 97) u121 121),(R Z4054 u29 29),(R u79 Z646 79)⟩,⟨Z1057,(R Z3013 u121 121),Z1057,Z1057⟩,⟨(R u32 Z1512 32),Z3724,(R u32 Z1512 32),(R u32 Z1512 32)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z2196 u47 47) u59 59),Z3953,(R u79 Z334 79)⟩,⟨Z788,Z2652,Z4103,Z788⟩,⟨Z1167,(R (R Z3198 u61 61) u64 64),Z1167,Z1167⟩,⟨(R u98 Z1736 98),Z3791,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R u65 Z446 65),Z2262,Z4006,(R u65 Z446 65)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2794,(R Z4126 u109 109),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u82 Z1316 82),Z3339,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u98 Z1827 98),Z3837,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1958,Z3907,(R u1 Z100 1)⟩,⟨(R u79 Z555 79),Z2371,(R (R Z4034 u27 27) u29 29),(R u79 Z555 79)⟩,⟨Z966,Z2904,Z4164,Z966⟩,⟨Z1424,Z3674,Z1424,Z1424⟩⟩,⟨⟨(R u65 Z225 65),(R u57 Z2076 57),Z3935,(R u65 Z225 65)⟩,⟨(R u79 Z658 79),(R u98 (R u82 Z2577 82) 98),(R Z4059 u29 29),(R u79 Z658 79)⟩,⟨Z1072,(R (R Z3092 u59 59) u64 64),Z1072,Z1072⟩,⟨Z1535,Z3738,Z1535,Z1535⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z2221 u111 111) u123 123),Z3957,(R u79 Z343 79)⟩,⟨(R u32 Z794 32),Z2682,Z4110,(R u32 Z794 32)⟩,⟨Z1182,Z3221,Z1182,Z1182⟩,⟨Z1746,Z3803,Z1746,Z1746⟩⟩,⟨⟨(R u65 Z452 65),Z2273,Z4014,(R u65 Z452 65)⟩,⟨(R u82 Z903 82),(R u127 (R u119 Z2837 119) 127),(R Z4131 u109 109),(R u82 Z903 82)⟩,⟨(R u82 Z1325 82),Z3488,(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R u98 Z1841 98),Z3858,(R u98 Z1841 98),(R u98 Z1841 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1868,Z3873,(R u1 Z16 1)⟩,⟨(R Z510 u66 66),Z2329,(R Z4022 u23 23),(R Z510 u66 66)⟩,⟨(R u82 Z912 82),(R u127 (R u119 Z2847 119) 127),Z4142,(R u82 Z912 82)⟩,⟨Z1370,Z3517,Z1370,Z1370⟩⟩,⟨⟨(R u65 Z128 65),Z2011,Z3916,(R u65 Z128 65)⟩,⟨Z569,Z2472,(R Z4041 u27 27),Z569⟩,⟨(R u82 Z1009 82),(R (R (R u57 Z2938 57) u59 59) u61 61),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1490,Z3686,Z1490,Z1490⟩⟩,⟨⟨Z255,(R u98 Z2157 98),(R Z3943 u23 23),Z255⟩,⟨(R u79 Z761 79),(R (R Z2615 u55 55) u59 59),Z4079,(R u79 Z761 79)⟩,⟨(R u82 Z1109 82),Z3112,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u34 (R u1 Z1663 1) 34),Z3760,(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨(R Z404 u80 80),Z2232,(R Z3986 u29 29),(R Z404 u80 80)⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2726 u55 55) u61 61),Z4117,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1235,(R Z3229 u128 128),Z1235,Z1235⟩,⟨Z1792,Z3827,Z1792,Z1792⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u34 Z1916 34),Z3877,(R u65 Z26 65)⟩,⟨Z541,Z2336,(R Z4026 u23 23),Z541⟩,⟨(R (R Z938 u23 23) u27 27),(R u119 Z2855 119),Z4152,(R (R Z938 u23 23) u27 27)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3613,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z146,Z2031,(R Z3923 u27 27),Z146⟩,⟨(R Z614 u80 80),(R (R (R Z2486 u80 80) u111 111) u128 128),(R Z4046 u27 27),(R Z614 u80 80)⟩,⟨Z1023,(R u57 Z2972 57),Z1023,Z1023⟩,⟨(R (R Z1497 u95 95) u125 125),Z3719,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z300,(R (R Z2191 u47 47) u59 59),Z3950,Z300⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u119 Z2639 119),Z4093,(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1120 82),(R (R Z3120 u123 123) u128 128),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R u34 Z1714 34),Z3786,(R u34 Z1714 34),(R u34 Z1714 34)⟩⟩,⟨⟨(R u65 Z437 65),Z2254,(R Z3997 u109 109),(R u65 Z437 65)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2763,Z4122,(R u82 (R u65 Z859 65) 82)⟩,⟨(R Z1285 u121 121),Z3325,(R Z1285 u121 121),(R Z1285 u121 121)⟩,⟨Z1799,Z3832,Z1799,Z1799⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u98 Z1942 98),Z3899,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R u79 Z550 79),Z2367,(R Z4030 u23 23),(R u79 Z550 79)⟩,⟨Z960,(R (R Z2884 u55 55) u64 64),Z4160,Z960⟩,⟨Z1394,Z3632,Z1394,Z1394⟩⟩,⟨⟨(R u1 Z205 1),Z2054,(R Z3930 u109 109),(R u1 Z205 1)⟩,⟨(R u79 Z647 79),(R u34 (R u18 Z2551 18) 34),(R (R Z4055 u29 29) u109 109),(R u79 Z647 79)⟩,⟨Z1058,(R Z3015 u121 121),Z1058,Z1058⟩,⟨(R u32 Z1516 32),Z3733,(R u32 Z1516 32),(R u32 Z1516 32)⟩⟩,⟨⟨(R u79 Z335 79),Z2205,Z3954,(R u79 Z335 79)⟩,⟨(R u32 Z789 32),Z2673,(R Z4104 u109 109),(R u32 Z789 32)⟩,⟨(R u119 Z1171 119),(R (R Z3200 u61 61) u64 64),(R u119 Z1171 119),(R u119 Z1171 119)⟩,⟨(R u98 Z1737 98),Z3799,(R u98 Z1737 98),(R u98 Z1737 98)⟩⟩,⟨⟨(R u65 Z447 65),Z2266,Z4007,(R u65 Z447 65)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2799,(R Z4127 u109 109),(R u18 (R Z900 u2 2) 18)⟩,⟨(R u82 Z1319 82),Z3341,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R u98 Z1837 98),Z3839,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1979 u47 47) u55 55),(R Z3908 u109 109),(R u65 Z115 65)⟩,⟨(R u79 Z556 79),Z2435,(R Z4036 u27 27),(R u79 Z556 79)⟩,⟨(R u18 Z974 18),(R Z2911 u128 128),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z1428,Z3680,Z1428,Z1428⟩⟩,⟨⟨(R u65 Z231 65),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3936,(R u65 Z231 65)⟩,⟨Z694,(R u98 (R u82 Z2583 82) 98),(R Z4060 u29 29),Z694⟩,⟨Z1076,(R (R Z3093 u59 59) u64 64),Z1076,Z1076⟩,⟨Z1536,Z3739,Z1536,Z1536⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z2222 u111 111) u123 123),Z3959,(R u79 Z344 79)⟩,⟨Z795,Z2690,Z4112,Z795⟩,⟨(R u32 Z1202 32),(R (R Z3224 u125 125) u128 128),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z1763,Z3806,Z1763,Z1763⟩⟩,⟨⟨Z460,(R (R Z2297 u47 47) u61 61),Z4016,Z460⟩,⟨(R u82 Z906 82),(R u127 (R u119 Z2840 119) 127),(R Z4132 u109 109),(R u82 Z906 82)⟩,⟨(R u82 Z1329 82),Z3489,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z1852,Z3860,Z1852,Z1852⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1900 u97 97) u109 109),Z3874,(R (R u1 Z18 1) u2 2)⟩,⟨Z512,Z2332,(R Z4023 u23 23),Z512⟩,⟨(R u82 Z914 82),(R u127 (R u119 Z2849 119) 127),Z4143,(R u82 Z914 82)⟩,⟨Z1375,Z3524,Z1375,Z1375⟩⟩,⟨⟨(R u65 Z129 65),Z2019,Z3918,(R u65 Z129 65)⟩,⟨Z588,(R (R Z2482 u111 111) u128 128),(R Z4043 u27 27),Z588⟩,⟨(R u82 Z1010 82),Z2965,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R Z1494 u95 95),Z3688,(R Z1494 u95 95),(R Z1494 u95 95)⟩⟩,⟨⟨Z281,(R u98 Z2160 98),(R Z3944 u27 27),Z281⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R (R Z2619 u55 55) u59 59),Z4081,(R (R (R u79 Z771 79) u80 80) u95 95)⟩,⟨(R u82 Z1113 82),Z3113,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3762,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨(R u1 Z420 1),Z2233,Z3991,(R u1 Z420 1)⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z2751 u125 125),Z4118,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1256 u27 27) u29 29),Z3317,(R (R Z1256 u27 27) u29 29),(R (R Z1256 u27 27) u29 29)⟩,⟨(R Z1793 u97 97),Z3829,(R Z1793 u97 97),(R Z1793 u97 97)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u34 Z1917 34),Z3881,(R u65 Z28 65)⟩,⟨(R u79 Z543 79),Z2337,(R Z4027 u23 23),(R u79 Z543 79)⟩,⟨Z948,Z2871,Z4154,Z948⟩,⟨(R (R Z1390 u95 95) u123 123),Z3614,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z159,Z2045,(R Z3924 u29 29),Z159⟩,⟨Z618,(R u57 Z2499 57),(R Z4051 u29 29),Z618⟩,⟨(R (R Z1044 u23 23) u29 29),Z3003,(R (R Z1044 u23 23) u29 29),(R (R Z1044 u23 23) u29 29)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3721,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z2193 u47 47) u59 59),(R Z3951 u109 109),(R u79 Z328 79)⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R Z2644 u123 123),Z4095,(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨Z1126,(R (R Z3122 u123 123) u128 128),Z1126,Z1126⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3787,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨(R u65 Z440 65),Z2255,(R Z3998 u109 109),(R u65 Z440 65)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2787,(R Z4124 u109 109),(R u82 (R u65 Z862 65) 82)⟩,⟨(R Z1286 u121 121),Z3333,(R Z1286 u121 121),(R Z1286 u121 121)⟩,⟨(R u34 Z1815 34),Z3833,(R u34 Z1815 34),(R u34 Z1815 34)⟩⟩⟩,⟨⟨⟨Z88,(R u98 Z1943 98),(R Z3900 u23 23),Z88⟩,⟨(R u79 Z551 79),Z2368,(R Z4032 u23 23),(R u79 Z551 79)⟩,⟨Z961,(R u119 Z2888 119),Z4161,Z961⟩,⟨(R u32 Z1413 32),Z3633,(R u32 Z1413 32),(R u32 Z1413 32)⟩⟩,⟨⟨(R u1 Z206 1),Z2055,Z3931,(R u1 Z206 1)⟩,⟨Z652,(R u34 (R u18 Z2557 18) 34),(R Z4056 u29 29),Z652⟩,⟨Z1063,(R Z3016 u121 121),Z1063,Z1063⟩,⟨Z1533,Z3735,Z1533,Z1533⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z2217 u111 111) u123 123),Z3955,(R u79 Z340 79)⟩,⟨(R u32 Z791 32),Z2678,Z4108,(R u32 Z791 32)⟩,⟨(R u119 Z1174 119),(R (R Z3201 u61 61) u64 64),(R u119 Z1174 119),(R u119 Z1174 119)⟩,⟨(R u98 Z1739 98),Z3800,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨(R u65 Z449 65),Z2267,Z4008,(R u65 Z449 65)⟩,⟨(R u82 Z901 82),Z2802,(R Z4128 u109 109),(R u82 Z901 82)⟩,⟨(R u82 Z1322 82),Z3439,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u98 Z1839 98),Z3840,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1982 u47 47) u55 55),Z3909,(R u65 Z125 65)⟩,⟨(R u79 Z557 79),(R (R Z2458 u47 47) u64 64),(R Z4038 u27 27),(R u79 Z557 79)⟩,⟨(R u18 Z986 18),(R (R (R u57 Z2933 57) u59 59) u61 61),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z1429,Z3682,Z1429,Z1429⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z2145 98),Z3938,(R u65 Z232 65)⟩,⟨(R Z719 u80 80),(R u98 (R u82 Z2586 82) 98),(R Z4061 u29 29),(R Z719 u80 80)⟩,⟨(R u18 Z1083 18),(R (R Z3094 u59 59) u64 64),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R Z1552 u96 96),Z3741,(R Z1552 u96 96),(R Z1552 u96 96)⟩⟩,⟨⟨(R u79 Z346 79),Z2223,(R Z3981 u23 23),(R u79 Z346 79)⟩,⟨(R u32 Z796 32),Z2691,(R Z4114 u109 109),(R u32 Z796 32)⟩,⟨Z1212,(R (R Z3225 u125 125) u128 128),Z1212,Z1212⟩,⟨Z1780,Z3808,Z1780,Z1780⟩⟩,⟨⟨Z471,(R (R Z2299 u47 47) u61 61),(R (R Z4017 u23 23) u27 27),Z471⟩,⟨(R u82 Z907 82),(R u127 (R u119 Z2841 119) 127),Z4134,(R u82 Z907 82)⟩,⟨(R u82 Z1331 82),Z3500,(R u82 Z1331 82),(R u82 Z1331 82)⟩,⟨Z1854,Z3861,Z1854,Z1854⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1872407 ok1872407)
