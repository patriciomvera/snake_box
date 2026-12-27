import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s1149684 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1612345848116068390) (lf 141838208024582) (lf 141838208024582)) (node (lf 160532187676712) (lf 1892567) (lf 160532187676712) (lf 160532187676712)) (node (lf 499757) (lf 3391851) (lf 499757) (lf 499757)) (lf 50033618231379)) (node (node (lf 10403045515) (lf 1117024664621465768) (lf 10403045515) (lf 10403045515)) (node (lf 1400875) (lf 139104060407996) (lf 1400875) (lf 1400875)) (node (lf 118211393151111) (lf 3219847) (lf 118211393151111) (lf 118211393151111)) (lf 1540279456911474758)) (node (node (lf 5435940873) (lf 1135037413930401964) (lf 5435940873) (lf 5435940873)) (node (lf 11812520078) (lf 3375425) (lf 11812520078) (lf 11812520078)) (lf 981897982156300426) (lf 1558296054712647706)) (node (node (lf 1261056277933637652) (lf 1099011914909499570) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 12685058227) (lf 3490135) (lf 12685058227) (lf 12685058227)) (lf 114363102478534) (lf 16980353243))) (node (node (node (lf 9799024774) (lf 15504007335) (lf 9799024774) (lf 9799024774)) (node (lf 1368103) (lf 1693419987324829752) (lf 1368103) (lf 1368103)) (node (lf 138551150149804) (lf 3375473) (lf 138551150149804) (lf 138551150149804)) (lf 120410953375891)) (node (node (lf 13624500363) (lf 1630361895557480490) (lf 13624500363) (lf 13624500363)) (node (lf 11879686315) (lf 3482023) (lf 11879686315) (lf 11879686315)) (node (lf 1035945575462789254) (lf 3441021) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 14564384979)) (node (node (lf 12013723795) (lf 132507057856689) (lf 12013723795) (lf 12013723795)) (node (lf 401449) (lf 3178821) (lf 401449) (lf 401449)) (lf 14027432139) (lf 121510733373595)) (node (node (lf 1269907) (lf 13724936101522781667380) (lf 1269907) (lf 1269907)) (node (lf 16443220149) (lf 3440987) (lf 16443220149) (lf 16443220149)) (lf 1712209) (lf 16980353229))) (node (node (node (lf 13355835527) (lf 66528037642343) (lf 13355835527) (lf 13355835527)) (node (lf 126455112851590) (lf 1711436585662906428) (lf 126455112851590) (lf 126455112851590)) (node (lf 1745097) (lf 3424627) (lf 1745097) (lf 1745097)) (lf 14564368595)) (node (node (lf 1171471) (lf 1941613) (lf 1171471) (lf 1171471)) (node (lf 15906250925) (lf 3522841) (lf 15906250925) (lf 15906250925)) (node (lf 15638012103) (lf 1785946) (lf 15638012103) (lf 15638012103)) (lf 1777753)) (node (node (lf 7748434236364146507923) (lf 132506990739632) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 131953275011240) (lf 3440975) (lf 131953275011240) (lf 131953275011240)) (lf 15906513101) (lf 120960977551514)) (node (node (lf 6241345557) (lf 139104933028021) (lf 6241345557) (lf 6241345557)) (node (lf 12684976283) (lf 3318163) (lf 12684976283) (lf 12684976283)) (lf 14027448525) (lf 14765719760))) (node (node (node (lf 7305658333200028598407) (lf 136905372803303) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15637749927) (lf 139104127525053) (lf 15637749927) (lf 15637749927)) (node (lf 56630687948871) (lf 3424633) (lf 56630687948871) (lf 56630687948871)) (lf 14564368533)) (node (node (lf 1171591) (lf 139104127639725) (lf 1171591) (lf 1171591)) (node (lf 11879637135) (lf 3195173) (lf 11879637135) (lf 11879637135)) (node (lf 1663051) (lf 1982578) (lf 1663051) (lf 1663051)) (lf 16711885013)) (node (node (lf 1237015) (lf 1666395641519685682) (lf 1237015) (lf 1237015)) (node (lf 16308920467) (lf 3359063) (lf 16308920467) (lf 16308920467)) (lf 1504246261309063238) (lf 6241869901)) (node (node (lf 1269911) (lf 2040039) (lf 1269911) (lf 1269911)) (node (lf 12617859226) (lf 3457383) (lf 12617859226) (lf 12617859226)) (lf 16174948559) (lf 16242229475)))) (node (node (node (node (lf 1138823) (lf 1612345298024710182) (lf 1138823) (lf 1138823)) (node (lf 1417385) (lf 136355684073686) (lf 1417385) (lf 1417385)) (node (lf 1024061) (lf 3441003) (lf 1024061) (lf 1024061)) (lf 63228026216531)) (node (node (lf 11476787339) (lf 1117020816129196200) (lf 11476787339) (lf 11476787339)) (node (lf 1417387) (lf 3162371) (lf 1417387) (lf 1417387)) (node (lf 127007486173319) (lf 3375485) (lf 127007486173319) (lf 127007486173319)) (lf 1540279456911474710)) (node (node (lf 1225023080049508360) (lf 1135039063399170220) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 11409866894) (lf 3408193) (lf 11409866894) (lf 11409866894)) (lf 1053955576194228362) (lf 1558296054712582170)) (node (node (lf 1261056277933637640) (lf 2007157) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 16443154611) (lf 3539287) (lf 16443154611) (lf 16443154611)) (lf 114363102478478) (lf 139103053766869))) (node (node (node (lf 1105927) (lf 15503777959) (lf 1105927) (lf 1105927)) (node (lf 11342766215) (lf 16712114409) (lf 11342766215) (lf 11342766215)) (node (lf 175925887434800) (lf 3408241) (lf 175925887434800) (lf 175925887434800)) (lf 133605361344659)) (node (node (lf 106507) (lf 129758144512170) (lf 106507) (lf 106507)) (node (lf 12684992683) (lf 3514795) (lf 12684992683) (lf 12684992683)) (node (lf 1646665) (lf 3383707) (lf 1646665) (lf 1646665)) (lf 14564384967)) (node (node (lf 14161207443) (lf 132507057660081) (lf 14161207443) (lf 14161207443)) (node (lf 925745) (lf 3293509) (lf 925745) (lf 925745)) (lf 14832738507) (lf 120410684874907)) (node (node (lf 14698111123) (lf 139104664576213) (lf 14698111123) (lf 14698111123)) (node (lf 466985) (lf 3473755) (lf 466985) (lf 466985)) (lf 5436465229) (lf 1810649))) (node (node (node (lf 11208417415) (lf 66527500755017) (lf 11208417415) (lf 11208417415)) (node (lf 7046832169) (lf 1711436585126035516) (lf 7046832169) (lf 7046832169)) (node (lf 1745101) (lf 3539315) (lf 1745101) (lf 1745101)) (lf 14832804051)) (node (node (lf 5301723147) (lf 68727060930667) (lf 5301723147) (lf 5301723147)) (node (lf 15906349229) (lf 3375389) (lf 15906349229) (lf 15906349229)) (node (lf 14564335817) (lf 1884262) (lf 14564335817) (lf 14564335817)) (lf 8120901719)) (node (node (lf 172051) (lf 132506990543024) (lf 172051) (lf 172051)) (node (lf 1466419) (lf 3457359) (lf 1466419) (lf 1466419)) (lf 15906611405) (lf 120410617757850)) (node (node (lf 6241345549) (lf 1117027414004367540) (lf 6241345549) (lf 6241345549)) (node (lf 12013887643) (lf 3514795) (lf 12013887643) (lf 12013887643)) (lf 132505178595533) (lf 1859683))) (node (node (node (lf 73735) (lf 132506789404873) (lf 73735) (lf 73735)) (node (lf 12416589993) (lf 139104597410012) (lf 12416589993) (lf 12416589993)) (node (lf 118211393167559) (lf 3449251) (lf 118211393167559) (lf 118211393167559)) (lf 16443482325)) (node (node (lf 13892706439) (lf 139104396091597) (lf 13892706439) (lf 13892706439)) (node (lf 11476983951) (lf 3309861) (lf 11476983951) (lf 11476983951)) (node (lf 58829979639883) (lf 2031736) (lf 58829979639883) (lf 58829979639883)) (lf 1117012018962530504)) (node (node (lf 14429642899) (lf 1666395090623021106) (lf 14429642899) (lf 14429642899)) (node (lf 133052988022930) (lf 3408215) (lf 133052988022930) (lf 133052988022930)) (lf 1504246261309063182) (lf 8389369947)) (node (node (lf 1269903) (lf 2040023) (lf 1269903) (lf 1269903)) (node (lf 11946770586) (lf 3506535) (lf 11946770586) (lf 11946770586)) (lf 16174948557) (lf 16242262243)))) (node (node (node (node (lf 1204359) (lf 15638257863) (lf 1204359) (lf 1204359)) (node (lf 1482925) (lf 1693419988130267192) (lf 1482925) (lf 1482925)) (node (lf 16980091061) (lf 3457387) (lf 16980091061) (lf 16980091061)) (lf 50033618214931)) (node (node (lf 13624270987) (lf 1630362445917470794) (lf 13624270987) (lf 13624270987)) (node (lf 1400971) (lf 3350935) (lf 1400971) (lf 1400971)) (node (lf 963883583378350214) (lf 3391869) (lf 963883583378350214) (lf 963883583378350214)) (lf 1540279456911376406)) (node (node (lf 1204243) (lf 1657386792527921200) (lf 1204243) (lf 1204243)) (node (lf 1450033) (lf 3522881) (lf 1450033) (lf 1450033)) (lf 1053962173263995018) (lf 1558295504352788506)) (node (node (lf 1269787) (lf 68727597867123) (lf 1269787) (lf 1269787)) (node (lf 12685090997) (lf 3359067) (lf 12685090997) (lf 12685090997)) (lf 114363102445710) (lf 139103053766861))) (node (node (node (lf 11208302727) (lf 1044962122311188646) (lf 11208302727) (lf 11208302727)) (node (lf 15503532199) (lf 16712114393) (lf 15503532199) (lf 15503532199)) (node (lf 178126521466952) (lf 3441009) (lf 178126521466952) (lf 178126521466952)) (lf 981902380739747986)) (node (node (lf 368653) (lf 129758144315562) (lf 368653) (lf 368653)) (node (lf 15906218155) (lf 3547567) (lf 15906218155) (lf 15906218155)) (node (lf 14027399367) (lf 1687630) (lf 14027399367) (lf 14027399367)) (lf 14564384919)) (node (node (lf 14161240211) (lf 132506789224625) (lf 14161240211) (lf 14161240211)) (node (lf 16174686381) (lf 3359055) (lf 16174686381) (lf 16174686381)) (lf 15906480331) (lf 120960977617098)) (node (node (lf 1269899) (lf 139104664576181) (lf 1269899) (lf 1269899)) (node (lf 991289) (lf 3490139) (lf 991289) (lf 991289)) (lf 5436465225) (lf 1810641))) (node (node (node (lf 13355901063) (lf 66527500754985) (lf 13355901063) (lf 13355901063)) (node (lf 89464347826477860678582280) (lf 139104664527069) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 14228750536) (lf 3342709) (lf 14228750536) (lf 14228750536)) (lf 14832836821)) (node (node (lf 1171595) (lf 139104396091627) (lf 1171595) (lf 1171595)) (node (lf 11879669927) (lf 3522845) (lf 11879669927) (lf 11879669927)) (node (lf 15638143177) (lf 1917034) (lf 15638143177) (lf 15638143177)) (lf 14564384981)) (node (node (lf 434197) (lf 132506722107568) (lf 434197) (lf 434197)) (node (lf 12148170899) (lf 3490127) (lf 12148170899) (lf 12148170899)) (lf 8707854109071898132620) (lf 1810525)) (node (node (lf 1279072875734843412) (lf 1135043461982617780) (lf 1279072875734843412) (lf 1279072875734843412)) (node (lf 12617924778) (lf 3359079) (lf 12617924778) (lf 12617924778)) (lf 14027448521) (lf 63229100089443))) (node (node (node (lf 335881) (lf 136905372803273) (lf 335881) (lf 335881)) (node (lf 11879653513) (lf 139104597409980) (lf 11879653513) (lf 11879653513)) (node (lf 127007486189767) (lf 3506553) (lf 127007486189767) (lf 127007486189767)) (lf 9003002018649834406036)) (node (node (lf 13892706439) (lf 139104396091565) (lf 13892706439) (lf 13892706439)) (node (lf 11812552870) (lf 3326245) (lf 11812552870) (lf 11812552870)) (node (lf 120410416455883) (lf 2064508) (lf 120410416455883) (lf 120410416455883)) (lf 1794139)) (node (node (lf 14429642887) (lf 16309313715) (lf 14429642887) (lf 14429642887)) (node (lf 1482805) (lf 3424599) (lf 1482805) (lf 1482805)) (lf 1504246261309030414) (lf 14832853205)) (node (node (lf 1237135) (lf 1990887) (lf 1237135) (lf 1237135)) (node (lf 1548349) (lf 3211625) (lf 1548349) (lf 1548349)) (lf 16174948553) (lf 1892455)))) (node (node (node (node (lf 1204363) (lf 15638257831) (lf 1204363) (lf 1204363)) (node (lf 12081004712) (lf 1693419988130136120) (lf 12081004712) (lf 12081004712)) (node (lf 16980091053) (lf 3506539) (lf 16980091053) (lf 16980091053)) (lf 120410819158163)) (node (node (lf 13624369291) (lf 1630362445917274154) (lf 13624369291) (lf 13624369291)) (node (lf 1925291) (lf 3449251) (lf 1925291) (lf 1925291)) (node (lf 1035941177416278150) (lf 3416479) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 1540278906820018198)) (node (node (lf 10403111059) (lf 1657386792527724592) (lf 10403111059) (lf 10403111059)) (node (lf 401453) (lf 3547567) (lf 401453) (lf 401453)) (lf 1053962173398212746) (lf 121510733439179)) (node (node (lf 6107127819) (lf 66528306159669) (lf 6107127819) (lf 6107127819)) (node (lf 12685058197) (lf 3391835) (lf 12685058197) (lf 12685058197)) (lf 113813011087502) (lf 16980353237))) (node (node (node (lf 10134610055) (lf 1908841) (lf 10134610055) (lf 10134610055)) (node (lf 15503515783) (lf 1121530463204868280) (lf 15503515783) (lf 15503515783)) (node (lf 1679561) (lf 3482023) (lf 1679561) (lf 1679561)) (lf 1089988771796639890)) (node (node (lf 11543879818) (lf 129207784521898) (lf 11543879818) (lf 11543879818)) (node (lf 12685025453) (lf 3522833) (lf 12685025453) (lf 12685025453)) (node (lf 14564270279) (lf 1753174) (lf 14564270279) (lf 14564270279)) (lf 972895731106496662)) (node (node (lf 14161436819) (lf 132506990739664) (lf 14161436819) (lf 14161436819)) (node (lf 16174686377) (lf 3408207) (lf 16174686377) (lf 16174686377)) (lf 14832771277) (lf 120960977617050)) (node (node (lf 1794203) (lf 139104933028053) (lf 1794203) (lf 1794203)) (node (lf 12685041835) (lf 3539291) (lf 12685041835) (lf 12685041835)) (lf 7583965263) (lf 1777873))) (node (node (node (lf 13356032135) (lf 13282160193960348811304) (lf 13356032135) (lf 13356032135)) (node (lf 11879653543) (lf 139104664395965) (lf 11879653543) (lf 11879653543)) (node (lf 1630279) (lf 3375481) (lf 1630279) (lf 1630279)) (lf 16443449557)) (node (node (lf 13892706443) (lf 132507057873069) (lf 13892706443) (lf 13892706443)) (node (lf 11879669903) (lf 3178789) (lf 11879669903) (lf 11879669903)) (node (lf 8560262142083443769480) (lf 1966192) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 14564384969)) (node (node (lf 696341) (lf 1990771) (lf 696341) (lf 696341)) (node (lf 16308936883) (lf 3539279) (lf 16308936883) (lf 16308936883)) (lf 1695823) (lf 6241869909)) (node (node (lf 1279072875734843404) (lf 2040051) (lf 1279072875734843404) (lf 1279072875734843404)) (node (lf 12617924762) (lf 3408231) (lf 12617924762) (lf 12617924762)) (lf 132505178595529) (lf 15705358563))) (node (node (node (lf 598025) (lf 136905372803241) (lf 598025) (lf 598025)) (node (lf 15637815465) (lf 139104597278908) (lf 15637815465) (lf 15637815465)) (node (lf 113812943986823) (lf 3187075) (lf 113812943986823) (lf 113812943986823)) (lf 1761367)) (node (node (lf 1695887) (lf 1080994218401956012) (lf 1695887) (lf 1695887)) (node (lf 11812552846) (lf 3522857) (lf 11812552846) (lf 11812552846)) (lf 120410416439435) (lf 1558296054712647754)) (node (node (lf 117657878806662) (lf 16309182643) (lf 117657878806662) (lf 117657878806662)) (node (lf 12416622771) (lf 3473751) (lf 12416622771) (lf 12416622771)) (lf 1504245711217672206) (lf 14832853197)) (node (node (lf 10335993998) (lf 1990871) (lf 10335993998) (lf 10335993998)) (node (lf 499765) (lf 3359083) (lf 499765) (lf 499765)) (lf 1728595) (lf 1612345848116297766)))))
set_option maxRecDepth 65536 in
private def p1149684 : Prog := (q (q (q (q (q (q (q (q (w 0x58a19fc1330229 0xbd21a0c167025a 0xb1217ac2c10656 0xc6c18c42ad855a) (w 0xc6418d830c858b 0xb2c17882ba861b 0xbe215dc10d0102 0x52419f42a98552)) (q (w 0xaac18e42cb82ca 0xbc605380c28557 0x22165c2cb02cd 0xc3412242f981b2) (w 0x91611982110512 0x4b409381730229 0xc3611a824e82e7 0x2218ec03f0659))) (q (q (w 0xc3c1694343806a 0xb5617982d485a7 0x452172c32b05c9 0x4521a2c1e903ce) (w 0xaac143417182e2 0xb7618d82dc8557 0xc5c16cc32b05b1 0xaae15582e0868f)) (q (w 0x45216ec2dd05a1 0xc9c19241e583ca 0xc9601f807e85c3 0xa9604082a50579) (w 0x1fa15ec04b039d 0x29c05e434980de 0x1b401a807e8697 0x8b6053822c869b)))) (q (q (q (w 0xb9a166c32b0599 0xd3e16d82e7864e 0x5cc12a41c18382 0xbfe19582fe82e7) (w 0x512188c31b0621 0xc6e0b281670292 0x73c0e9814b0285 0xa221a8c03f0657)) (q (w 0xa9c1944353862e 0x3da153c3190522 0xa8a072c0df01ca 0x415b82a3863e) (w 0x9fc19c42b78102 0x4b40944319865e 0xc003805e863f 0xc2e170830a8653))) (q (q (w 0x1fa1aac01502c9 0x58a15ec06b057a 0x73a18fc167063e 0x994148435780de) (w 0xd6610882888523 0x7e21adc0a7017d 0x7921aec27904ee 0xc3c18241e383c6)) (q (w 0x2b405880be83cb 0x2ac05780be815b 0x2b605682a10157 0x2421afc097017d) (w 0x2fc06180970026 0xc06193830086c3 0xc9e11882630539 0x8fa1b1c17702c9))))) (q (q (q (q (w 0x8c4112423f8496 0xd960bc81f08497 0xd9e0b181ed03a1 0x1fa1b4c2330525) (w 0x1fa1b5c03b0026 0x72c03f436d804e 0xdbe11982468397 0x58a1b8c1df0229)) (q (w 0x7ac0e74373807e 0xdde035807e86eb 0x93c129809f0445 0x6d40db811486f3) (w 0xdee0978114836b 0x52c0e381b5035d 0x71c03d81ce838f 0xdc60ee8370838f))) (q (q (w 0x5c21bec1b3050d 0x5e40b0417182ea 0x415182c886ff 0x7c00d8001821a) (w 0x18c02b80530037 0x3a413a401f80c2 0x5f408a4057852e 0x5f60cb829a821b)) (q (w 0x73a092c12f0249 0x7e213ac1d30296 0x50a14bc27f0502 0x7360e781cd004e) (w 0x952151c1530481 0x60400042198432 0x5ec0864001830a 0x93c05882a2821b)))) (q (q (q (w 0xc3c175417b84aa 0x4ec11481bf060a 0x38c07480f4830b 0xb261af80c281c7) (w 0x86013802102c5 0x460b1801102c1 0x8ba013c1610252 0xbcc17643058272)) (q (w 0x9ac0f3829a85db 0xbce08c815884d7 0x20202bc19b00ad 0xafc04a40818572) (w 0x66e16382ae812b 0xad2157c2c70561 0xb1c04a42b1858e 0x2061908080812b))) (q (q (w 0xbca11fc151047d 0xb9c16742b58276 0x20c11182548573 0xde4041c2410162) (w 0x54e0a98252857f 0x84e10982150575 0x9a15dc3470345 0xb14144413d827a)) (q (w 0xb7616e815e858f 0x512179c34f0389 0xc3e0b28161004a 0x93c12a80b10481) (w 0xd7e025818c8643 0x8607c802105f1 0x36a1c0c2b9037d 0xe0e07c80f500d2)))))) (q (q (q (q (q (w 0x94001812902c9 0xa1a1c2c027028a 0x9940ed8103054e 0xab407e810a854f) (w 0x20417e8216870f 0x85e0f282de8103 0xa6a17ec06f03a1 0x3a4139438984de)) (q (w 0x5f2074c29b0542 0xde20bec0e9032a 0x4b412742738502 0x38406d429b8262) (w 0x68206dc0fb01f2 0x8ec074438b8232 0xe360a181d081d3 0x7340c78007009a))) (q (q (w 0x7361528314809b 0xa960ca814f067d 0x8e611c81070541 0xc561388105053d) (w 0x45219fc1830715 0x58a1c4c1e30712 0x87419040238046 0x9521c5c11502ee)) (q (w 0x534041438f8136 0x36407d408386f2 0xe460c381ce81b3 0x68a074c11301d1) (w 0x60c0d043938306 0xe5e136829c872b 0xcea1ccc1e106c9 0x29c07d439b81da)))) (q (q (q (w 0x2ac0708086873b 0x30c04b80f901f6 0x81c05e439f817e 0xe8605380f8840f) (w 0x6321d1c179066d 0x244061418d8322 0x60c0e042c98592 0x6440e741c1872a)) (q (w 0xfc0b24395832a 0xe9e00a8128874b 0xc741d28349025e 0x7ac0e843a9865a) (w 0x1fc018815f0272 0xcec076801e8757 0x57c13b816b0066 0x12c09c818f02b2))) (q (q (w 0x6c40f581cf03a2 0x16417182af072a 0x1bc16f82d30756 0x6840bf8374803f) (w 0x1bc0d88119003e 0x4cc1d3401f833e 0xc741d483490596 0xe540cf801f065a)) (q (w 0x1fa00fc1fd00de 0x6b40d581d3038e 0x50a0d4c06f0352 0x744087804f073a) (w 0xd0c0f581bb039e 0x1fc01f80350072 0x50a0e3c06f072a 0x3ec13a81d3014e))))) (q (q (q (q (w 0xe41a180490096 0x746037803f006a 0x7ac0e782bd031d 0x9f413c81c703a2) (w 0x6a4197801f0666 0xd7a00fc06f072a 0x41404341a98322 0xa9c106833d011a)) (q (w 0x23613e833903f6 0x71e0d282630555 0x7dc141811904c2 0xcb404681d18666) (w 0x7bc09a812f074a 0x6c419d81bb01da 0x6a402c832f0662 0x4a20e9c0ab003e))) (q (q (w 0xcb41b982cb0266 0x79411481390276 0x60c0fa81a305be 0x9dc13c83390666) (w 0x7c19881b103a6 0x4ce19a8059065e 0x74e0fb82610505 0x83c0c182bb0511)) (q (w 0x74c13e808d0672 0x3b40f78163024a 0x65c0a281b90676 0x28405381330226) (w 0x12407b80fb0156 0xcc40d88005000e 0x7c0d48059065e 0x83c16c83528267)))) (q (q (q (w 0x7ec0c1820d0346 0x21a0d1c27d0672 0x3dc19b80d7019e 0x42c14480fd0422) (w 0xb8c16c82ad062e 0x85c11441b9818a 0xce419981f5067e 0x4ec0d8827704f2)) (q (w 0x4640dc81a483fb 0x3b40d183330506 0xc6c19681fd0676 0x28405180a7066a) (w 0x4c00a839f0182 0x6c4099805f0006 0x164197801f0662 0x3b40d181d080bf))) (q (q (w 0xc6c19681fd0676 0x28407980a7066a 0x2400980150186 0x6c402f806d008e) (w 0x6a402c832f0662 0xcda023c07d003e 0x17e118820f04a2 0x42c11382890196)) (q (w 0xab418082c501fa 0xb5c16782d101ee 0x2dc0af82f900d2 0x6c401880390686) (w 0x28400f83310276 0x2099c0ed014a 0x57c0d0816b0066 0x4ac16682d9056a))))))) (q (q (q (q (q (q (w 0x65c14381bb062e 0x240e9800b04c6 0x1fc03480f3031a 0x11c0d880ed0266) (w 0xa0c19d80a50276 0xcc419a80a103fa 0xcbc1998119003e 0x89c19382868003)) (q (w 0xa9c0f282c5067a 0x3c40e282eb05d2 0x7c19881b100ca 0xa7c19e40338142) (w 0x14407782a70257 0x6540cc81970322 0x49410681350376 0x1fc01c83430176))) (q (q (w 0x7ec0c180ed0066 0xcec000827d0672 0xcbc0d880a103fa 0xcc4196813b008e) (w 0x81a000c335003e 0x41c043808d013e 0xa0c07682a7067a 0xcfa019c3390676)) (q (w 0xca028c11905ba 0x354028833304f2 0x36407d80f90672 0xe41a1812500d2) (w 0x4ec19781b10062 0xcd400f8331065a 0xbcc19f40338002 0xd3c0d0408d8306)))) (q (q (q (w 0x35c07a40bb838a 0xcf40568087020a 0x9a206bc1d503b6 0x3fc0808215039a) (w 0x42c10082870206 0xba415682a9058a 0x35c0e182ef05d6 0xcec07680bb0302)) (q (w 0x464046833904ee 0x25c004808f0666 0x1b403480c50112 0x1fc05f80c300ca) (w 0xcb409d80010066 0xcbc00f83310362 0x6ea000c335008e 0xce13b8261032e))) (q (q (w 0xa340ea81db0255 0xcc19c82830382 0x7dc06180f301e2 0x45c0978123002e) (w 0x1a418d818d0012 0xfc03f806500da 0x7c19881b10002 0xe92000c047065e)) (q (w 0x24019c01703de 0x1fc061806d00d2 0x232077c0a7007e 0x23c19981f9060a) (w 0xe41cf80c300ca 0x22046c257014e 0x142034c06d00d2 0x6c419981f9060a))))) (q (q (q (q (w 0x5340a0405184ae 0x42a079c22f0456 0xc4c06282ad01da 0x7cc104825b017a) (w 0x14413c833b01e6 0xc401a80d301fa 0x1a403f80fb01f2 0x60c077832d011a)) (q (w 0xcbc00f83310362 0x14600080a7008e 0x70c11881390459 0xcf417682e10526) (w 0x35c08282fb05ee 0x22404b80870406 0xe41ad80c30156 0x3ec07e806500d2))) (q (q (w 0x29c0f9825d01ea 0xdb2046c27d0666 0x35e11780f3006a 0xcc41968119011a) (w 0x23613e8333014e 0xfc16480330185 0x14419c827d011a 0xcbc0238001014e)) (q (w 0x3bc06b4001803e 0x6dc1394033814e 0x844118833703de 0xaa40f281ff044a) (w 0x9ec19d81c305d6 0xccc0cf831903ea 0x3a406840478502 0x76c19e80ad036a)))) (q (q (q (w 0xcb409d804703aa 0x1b404b80890636 0x1fc05f80c300ca 0xcd40d5827b0662) (w 0x9fc14b81ad0066 0x42c17a81fe808f 0xcdc07682110196 0x9ec19d81ef04aa)) (q (w 0xa5c019833503ea 0x6b4199819f0632 0x22403480f901fa 0xe404880990172) (w 0x4140801f008e 0x5f417f824a80a3 0x2bc08581090582 0x14405e80ed018a))) (q (q (w 0x3e406a80fd03d6 0xd0c09d806901f6 0xcc4023831d0072 0xcd40fa827b0676) (w 0x9fc14b81ad0066 0xccc0cf8319003e 0xb1a023c0010502 0x8a419b83030422)) (q (w 0x55409d833d0476 0xbc1968147054e 0x6c40f781eb074a 0xcd40fa81ab0662) (w 0x7c14b81ad0066 0xa04199819f0632 0x11c05180a50142 0x9ec19d80ed036a)))))) (q (q (q (q (q (w 0x52c1bd40018002 0x88a00fc16302ca 0x814098802704f6 0xce1058090805f) (w 0xdda023c0af04a5 0x384084405180b6 0x124004406d815e 0x23605280da8093)) (q (w 0x1fa04bc0b30485 0xd8a057c06b0096 0x4c40b240b3823e 0x51205cc1770642) (w 0xb415b40d78296 0x874127402b8056 0x8ac0a6822e805b 0x8ac04b80f881b7))) (q (q (w 0x94c19b409781b6 0x3a60b4816f01c3 0xcf2076c2b902b5 0x3be0ea81db0542) (w 0x94412a81510481 0x41e086825481ff 0x562086c23101dd 0x4ec0ad41258276)) (q (w 0x17401c807e8257 0x6241a88050825f 0x294037812f0012 0xe040af4051814e) (w 0x3ce05380f2825f 0x832099c27d03a5 0x30209ac27d03f6 0xa82007c00f0026)))) (q (q (q (w 0x41414e4141868a 0x87c1c7414784e2 0x55609d81c282a3 0x9c094814b061d) (w 0x5ae0d9833a82b3 0x302026c1490099 0x2e204cc09f0132 0x5141a040b9821e)) (q (w 0x294024417d821e 0x8fa0c0c0f701f2 0x5c01941898162 0xb60bb802c8067) (w 0x4f200fc195003d 0xa9400f413d821e 0x236003808c803f 0x7e20bbc03f0635))) (q (q (w 0x4a20c6c20904ba 0x2ca094c17702fa 0x60c05d41918076 0x65601e83548177) (w 0x36e11580db0485 0xcba0cbc13b0451 0x154015416b82d6 0xae03b807500a6)) (q (w 0x14e1b4830b06dd 0x8aa02ac1b30725 0xcb203ac0db0162 0x58a03bc3350256) (w 0x87408340b1827e 0x4ae11a825281b7 0x21a01ec03d0185 0x44406d41998152))))) (q (q (q (q (w 0x64c089838c81b7 0x58a0c7c32b031e 0x4b40934193816e 0x8e0148022825b) (w 0x584087814d06f1 0x1ac1c84029861e 0x14e065805282c3 0xe0a0d0c10306d1)) (q (w 0x40c02941a384ee 0xca4012807e80a7 0x29c03a835a804b 0x53e0a7815280eb) (w 0x14a0a9c2e702a9 0x3b40df41a982de 0x1040af40ed8276 0x9c00180d68083))) (q (q (w 0x8f4023402782b2 0x9941a3837c808f 0x7b40b240d780aa 0x8ac11b809682b3) (w 0x6bc09681f0812f 0xcc09b412d8502 0x64a019c091001a 0xe12011c023028a)) (q (w 0x86412a823b043a 0xa3a048c12b04a6 0xc3a095c21f02a2 0xbb40aa41518262) (w 0x26c06f80868327 0x87406d80f7051e 0x26e11e83450532 0x21a06dc1e3053d)))) (q (q (q (w 0x92414e8047028e 0x9ec048821f0516 0x51400182c8808f 0x8ec011831d02c6) (w 0x244023830d049e 0x4aa023c27904f6 0x24604382bd052a 0x21c08a826f0255)) (q (w 0x4fc04880090166 0xc7413d813d02c6 0x582048c04704f2 0xa3a059c11503c6) (w 0x1ac059821d01ca 0x9ec023813d0012 0x2ce048827104f2 0x67201bc0370161))) (q (q (w 0x59407380150396 0xec08a81e301b6 0x9c405981910022 0xdc13d813d0122) (w 0xe22008c279008e 0x8f4008402d805a 0x9ec023813d005a 0x882008c17904f2)) (q (w 0x38c14e402d813e 0x86c0834037820a 0x20201dc34503ce 0x4ec0e240478126) (w 0xcc419683350306 0x41cc40818672 0x24e00083648123 0x24c1b8831d0171)))))))) (q (q (q (q (q (q (w 0x3d2048c1570122 0xa0c0b980230042 0x47408f81310532 0xd14187829b0236) (w 0x5e404981e703d2 0x43c0a840218122 0xc3c10282be8127 0xbc1bf40938126)) (q (w 0x24c0a7814b013e 0xd92017c17902f6 0x244010802f0376 0xa204fc113021e) (w 0xc82014c2810356 0xd94014809f0126 0x5e40488021005e 0x9ec13b818e8043))) (q (q (w 0x63a014c0050006 0xbe002800302ae 0x24619d83590665 0x24e0a581590285) (w 0x50c049811d06e1 0x50c0ab831d0296 0xa040e480250296 0xe740098048804b)) (q (w 0x234004409385e2 0x27e13f805d00b6 0x294046827d06c1 0x4a402b8356811b) (w 0xfc13e82770266 0x440ee838a80af 0x78419e401182ae 0xc8c00883370342)))) (q (q (q (w 0x8a40ea801f05fe 0x7d413a83570272 0xccc1418129063e 0x15c19c80fb0142) (w 0x60402480090096 0x2340498335013e 0x460348325007e 0xcf200fc02506cd)) (q (w 0xcc40be80d7068a 0x7e13c833b003e 0x9615680c50215 0xe4c10582e30182) (w 0x7c1ab833102ee 0x4413c816b0736 0x3f402580570672 0xcbc04980090092))) (q (q (w 0x16404f808d0302 0x4601f8069064a 0x7e126809901a1 0xe8a02bc1750711) (w 0xc2402b833d06de 0xa0c0fa822905fe 0x15e19981690672 0x5c2010c2770041)) (q (w 0xcdc122833d04d6 0xcec0b5839b0042 0x4d4199805704ee 0xcd418d8189003e) (w 0x52406283250126 0x28401f81670272 0x3c0ca803d0152 0xc941b5805d002a))))) (q (q (q (q (w 0xfc17840158006 0x1d412e80f4803f 0x21411c80ab0706 0xd6c0f6817901a2) (w 0x5c1d2808b014e 0xcda00fc03f003e 0xcf40b4817900a6 0x5f40c4814101de)) (q (w 0xcd401f80c10662 0x5dc00b803d01e2 0x5400f800300de 0xcdc13b80828043) (w 0x89c0fa82330672 0xcf417581e50452 0x4e415080ef0386 0x8c0b18027029a))) (q (q (w 0x30405080f10042 0x48c00b8333007a 0xcc40bb817d0242 0x19400f833500de) (w 0x4401f8003002a 0x20403881be8023 0xb6c15782e700c2 0xe6c0c1805505c6)) (q (w 0x9e419c833b02d6 0xcb409d832f04fa 0x74a00ac331066a 0xcec0b5839b038e) (w 0x85c0cb401f865e 0xce40c181f5034e 0x46400f802184ee 0xcd405080150666)))) (q (q (q (w 0x12c04980fb065e 0x1fc02c804900b6 0x44196833100d2 0x24c195401f800e) (w 0x7c03580af00fe 0xd32003c011000e 0x1c0048069011a 0x9f40178014800f)) (q (w 0xe1c1714015865a 0xe6c12f81a501ee 0x63c014832b02d6 0x1619780050006) (w 0xb4c03180410249 0x69417182df055e 0x4ec197816b0736 0x46400283310042))) (q (q (w 0x24c19a80150666 0xcbc02c8003065a 0x30c050800f018a 0x4403f805d0026) (w 0x3e03c8005800e 0x3ac00e80c90129 0xac407f802b041e 0x5540d482ef066e)) (q (w 0xcd419e81db0206 0x55408682268027 0x5609d82e505fe 0x3ac18a81d50055) (w 0xa1200ec10b0736 0xcec1cd82630426 0x75c0ec8315053e 0xce200fc0dd03aa)))))) (q (q (q (q (q (w 0x89c0fa8231072e 0x9b414140218452 0x7540d78315053e 0x7140aa800102fe) (w 0x4c010830705da 0x28c078813b010e 0xd6c05f83350142 0xca009c33300ca)) (q (w 0x624124834503d6 0x38c0828037053e 0x4da011c08701a2 0xb40f6834503d6) (w 0x33405580ad0346 0x8e05a8023010a 0x9e08580eb0055 0x55417782ad0562))) (q (q (w 0x8c19e81db0206 0x42a011c0c5066a 0x46407e820305ea 0x6341cd832f01ea) (w 0x3cc0f9835d052e 0x4c06280b50046 0x22c00680170666 0xc1968089011e)) (q (w 0xe19880650016 0x404183801f0325 0xb0409d801d0042 0x3600a83170566) (w 0x4e0ed8103004d 0xa2408b820f0269 0xe6c0b5832f0176 0x9e414083390676)))) (q (q (q (w 0x3bc0a9401784fa 0x45c0928231059e 0xcdc00c816f048e 0x340cc80cf013a) (w 0x4c19e80170666 0xb041598309062e 0x31419a813b002a 0x30417880a101e2)) (q (w 0x1bc19880030186 0x2c0028065001e 0xe008832d000e 0x4440b9400580f6) (w 0x32c0938131066e 0x13c08581af018a 0xa0407c80fb01fa 0x7540bf8184800f))) (q (q (w 0x5a408b81f1035e 0xc1c16a807702be 0x7d4196813b032e 0xc641408333066a) (w 0x14419880a7033e 0x403e80310142 0xcda005c0030022 0xcf40b782990536)) (q (w 0x45c093829102ba 0x6bc16682e103aa 0x13c16082c3025a 0x3e407d800701fa) (w 0x2401880010016 0x1403e8039006a 0xcec0cf83190006 0xcb4140827b0736))))) (q (q (q (q (w 0x6a407040078022 0x7840ef833d0482 0x2e19a81d503da 0x2c17e804d03e1) (w 0x13c07d80a3016e 0x24196832b030e 0xc0028039006a 0x10a005c0070022)) (q (w 0x71403380730036 0x75c0ec819b05ce 0x56c07682d7059e 0x26c141400d8276) (w 0x3a415182950076 0x5a40f880a3016e 0x11a007c16f066e 0x99c144810b018e))) (q (q (w 0x9e419d816b0736 0x34c08c82590666 0xab4162831101fa 0xba407c80fb025e) (w 0x7540df800f05de 0x5a40b6816f03e2 0xcc40c1813b001a 0xc419683350016)) (q (w 0x14003832f008a 0xc01a80390012 0xc4a005c2570022 0x96c1cd834b004a) (w 0x3cc0f9835d031a 0x3606981bd0306 0x1b404b818d0179 0xcc40e781e10212)))) (q (q (w 0x3f406a804f001a 0x2c05383a1073a 0x240028007065e 0x4400180350072) (w 0x360c5832a8017 0x89c144809100bd 0xb3c1688301058a 0x34198813b02be)) (q (w 0x29c05b8119066a 0xcec0b5839b0142 0x9f413b80d90666 0x361978031065a) (w 0x3419c80010015 0xe40048005000e 0x88003006a 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1149684 : (runProg 5 (evenMask 217) (s1149684,get4 s1149684 0) p1149684).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H3 := by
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  intro h23 h31 h32 h59 h61 h79 h80 h91 h95 h97 h111 h112 h119 h123 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u78 := (R u112 (R u80 (R u79 Z807 79) 80) 112)
  have u76 := (R u112 (R u80 (R u79 Z810 79) 80) 112)
  have u72 := (R u112 (R u80 (R u79 Z812 79) 80) 112)
  have u96 := (R u112 (R u80 (R u79 Z813 79) 80) 112)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u55 := (R u63 (R u31 Z3245 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u8 := (R (R (R Z3901 u27 27) u72 72) u91 91)
  have u12 := (R (R (R Z3923 u27 27) u76 76) u91 91)
  have u14 := (R (R (R Z3944 u27 27) u78 78) u91 91)
  have u17 := (R (R Z3983 u27 27) u91 91)
  have u81 := (R (R Z3984 u27 27) u91 91)
  have u87 := (R (R (R Z4017 u23 23) u27 27) u91 91)
  have u93 := (R (R (R Z4034 u27 27) u29 29) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u50 := (R (R Z4042 u27 27) u91 91)
  have u114 := (R (R Z4043 u27 27) u91 91)
  have good : Claims4 f s1149684 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z2619 u55 55) u59 59),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u127 (R u123 Z3061 123) 127),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u32 (R u14 Z1514 14) 32),Z3803,(R u32 (R u14 Z1514 14) 32),(R u32 (R u14 Z1514 14) 32)⟩,Z2065⟩,⟨⟨(R u65 Z231 65),(R Z2695 u114 114),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1023,(R (R Z3227 u125 125) u128 128),Z1023,Z1023⟩,⟨Z1790,Z3868,Z1790,Z1790⟩,(R (R Z2191 u47 47) u59 59)⟩,⟨⟨(R u8 Z360 8),(R Z2804 u114 114),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R (R (R u87 Z1180 87) u95 95) u119 119),Z3614,(R (R (R u87 Z1180 87) u95 95) u119 119),(R (R (R u87 Z1180 87) u95 95) u119 119)⟩,(R Z1900 u97 97),(R (R Z2299 u47 47) u61 61)⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z2963 u125 125),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u82 Z1319 82),Z3722,(R u82 Z1319 82),(R u82 Z1319 82)⟩,(R (R Z2005 u111 111) u119 119),(R u112 Z2358 112)⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u123 Z2635 123),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z917,(R (R Z3096 u59 59) u64 64),Z917,Z917⟩,⟨(R (R Z1552 u78 78) u96 96),Z3826,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,Z2103⟩,⟨⟨(R u65 Z239 65),(R (R Z2726 u55 55) u61 61),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u82 Z1103 82),Z3335,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R Z1796 u97 97),Z3876,(R Z1796 u97 97),(R Z1796 u97 97)⟩,(R u123 Z2199 123)⟩,⟨⟨(R u65 Z446 65),Z2898,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u32 (R u8 Z1199 8) 32),Z3632,(R u32 (R u8 Z1199 8) 32),(R u32 (R u8 Z1199 8) 32)⟩,(R u98 Z1932 98),Z2311⟩,⟨⟨(R u93 (R u79 Z656 79) 93),(R Z2990 u50 50),(R u93 (R u79 Z656 79) 93),(R u93 (R u79 Z656 79) 93)⟩,⟨(R u82 Z1332 82),Z3737,(R u82 Z1332 82),(R u82 Z1332 82)⟩,Z2011,(R u112 Z2369 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2652,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z967 u81 81) u91 91),(R (R Z3200 u61 61) u64 64),(R (R Z967 u81 81) u91 91),(R (R Z967 u81 81) u91 91)⟩,⟨(R u98 Z1736 98),Z3837,(R u98 Z1736 98),(R u98 Z1736 98)⟩,(R u98 Z2145 98)⟩,⟨⟨Z300,Z2753,Z300,Z300⟩,⟨(R u82 Z1115 82),Z3439,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u98 Z1828 98),(R (R Z4040 u27 27) u91 91),(R u98 Z1828 98),(R u98 Z1828 98)⟩,Z2223⟩,⟨⟨Z455,(R (R Z2907 u119 119) u128 128),Z455,Z455⟩,⟨(R (R Z1234 u72 72) u96 96),Z3683,(R (R Z1234 u72 72) u96 96),(R (R Z1234 u72 72) u96 96)⟩,(R u98 Z1943 98),(R (R Z2326 u111 111) u125 125)⟩,⟨⟨(R u14 Z678 14),Z3004,(R u14 Z678 14),(R u14 Z678 14)⟩,⟨(R u93 Z1481 93),Z3756,(R u93 Z1481 93),(R u93 Z1481 93)⟩,(R u112 Z2039 112),(R (R u112 (R Z2482 u111 111) 112) u128 128)⟩⟩,⟨⟨⟨Z139,Z2678,Z139,Z139⟩,⟨(R u82 Z1000 82),Z3223,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1763,Z3860,Z1763,Z1763⟩,(R u98 Z2158 98)⟩,⟨⟨(R u87 (R u79 Z343 79) 87),Z2788,(R u87 (R u79 Z343 79) 87),(R u87 (R u79 Z343 79) 87)⟩,⟨(R u87 Z1161 87),Z3489,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z1852,(R (R Z4047 u27 27) u91 91),Z1852,Z1852⟩,(R u112 Z2261 112)⟩,⟨⟨Z512,(R (R Z2935 u59 59) u61 61),Z512,Z512⟩,⟨(R u93 Z1280 93),Z3716,(R u93 Z1280 93),(R u93 Z1280 93)⟩,(R (R Z1979 u47 47) u55 55),(R u14 Z2338 14)⟩,⟨⟨(R u80 (R u79 Z751 79) 80),(R u127 (R u123 Z3049 123) 127),(R u80 (R u79 Z751 79) 80),(R u80 (R u79 Z751 79) 80)⟩,⟨(R (R (R u93 Z1497 93) u95 95) u125 125),Z3789,(R (R (R u93 Z1497 93) u95 95) u125 125),(R (R (R u93 Z1497 93) u95 95) u125 125)⟩,(R u112 Z2045 112),(R (R (R Z2538 u81 81) u97 97) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z2620 u55 55) u59 59),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u82 Z906 82),(R u123 (R Z3068 u91 91) 123),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u32 (R u14 Z1516 14) 32),Z3805,(R u32 (R u14 Z1516 14) 32),(R u32 (R u14 Z1516 14) 32)⟩,Z2076⟩,⟨⟨(R u65 Z232 65),(R Z2697 u114 114),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 (R u87 Z1051 87) 93),Z3317,(R u93 (R u87 Z1051 87) 93),(R u93 (R u87 Z1051 87) 93)⟩,⟨Z1791,Z3873,Z1791,Z1791⟩,(R (R Z2193 u47 47) u59 59)⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z2805 u114 114),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),Z3615,(R (R (R u87 Z1181 87) u95 95) u119 119),(R (R (R u87 Z1181 87) u95 95) u119 119)⟩,(R Z1901 u97 97),(R (R Z2300 u47 47) u61 61)⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z2965,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u82 Z1323 82),Z3724,(R u82 Z1323 82),(R u82 Z1323 82)⟩,(R (R Z2008 u111 111) u119 119),Z2361⟩⟩,⟨⟨⟨Z88,(R u123 Z2640 123),Z88,Z88⟩,⟨(R u87 Z949 87),(R u123 Z3099 123),(R u87 Z949 87),(R u87 Z949 87)⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),Z3827,(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,Z2109⟩,⟨⟨(R u14 (R u8 Z249 8) 14),(R (R Z2748 u119 119) u125 125),(R u14 (R u8 Z249 8) 14),(R u14 (R u8 Z249 8) 14)⟩,⟨(R u82 Z1107 82),Z3337,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1799,Z3881,Z1799,Z1799⟩,(R u123 Z2204 123)⟩,⟨⟨(R u65 Z447 65),Z2901,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 (R u8 Z1202 8) 32),Z3639,(R u32 (R u8 Z1202 8) 32),(R u32 (R u8 Z1202 8) 32)⟩,(R u98 Z1936 98),Z2320⟩,⟨⟨(R u79 Z657 79),Z2997,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u32 (R u12 Z1411 12) 32),Z3738,(R u32 (R u12 Z1411 12) 32),(R u32 (R u12 Z1411 12) 32)⟩,(R u8 Z2015 8),(R u112 (R u80 Z2474 80) 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2655,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u18 Z983 18),(R (R Z3201 u61 61) u64 64),(R u18 Z983 18),(R u18 Z983 18)⟩,⟨(R u98 Z1739 98),Z3841,(R u98 Z1739 98),(R u98 Z1739 98)⟩,(R u98 Z2148 98)⟩,⟨⟨(R u8 Z304 8),Z2755,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨(R u82 Z1120 82),Z3451,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R u98 Z1836 98),(R (R Z4044 u27 27) u91 91),(R u98 Z1836 98),(R u98 Z1836 98)⟩,(R u12 Z2233 12)⟩,⟨⟨(R u14 (R u12 Z460 12) 14),(R (R Z2909 u119 119) u128 128),(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨Z1235,Z3684,Z1235,Z1235⟩,(R u98 Z1948 98),(R (R Z2328 u111 111) u125 125)⟩,⟨⟨(R u14 Z680 14),(R Z3015 u114 114),(R u14 Z680 14),(R u14 Z680 14)⟩,⟨(R u93 Z1490 93),Z3763,(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2040,Z2488⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z2679,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨(R u82 Z1007 82),(R (R Z3224 u125 125) u128 128),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨Z1777,Z3861,Z1777,Z1777⟩,(R u98 Z2160 98)⟩,⟨⟨(R u79 Z344 79),Z2793,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u87 Z1167 87),Z3495,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z1866,(R (R Z4048 u27 27) u91 91),Z1866,Z1866⟩,(R Z2273 u76 76)⟩,⟨⟨(R u79 Z551 79),(R (R Z2938 u59 59) u61 61),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1285 u81 81) u91 91),Z3718,(R (R Z1285 u81 81) u91 91),(R (R Z1285 u81 81) u91 91)⟩,(R (R Z1982 u47 47) u55 55),(R u14 Z2339 14)⟩,⟨⟨(R u80 (R u79 Z752 79) 80),(R u127 (R u123 Z3050 123) 127),(R u80 (R u79 Z752 79) 80),(R u80 (R u79 Z752 79) 80)⟩,⟨(R (R (R u93 Z1499 93) u95 95) u125 125),Z3791,(R (R (R u93 Z1499 93) u95 95) u125 125),(R (R (R u93 Z1499 93) u95 95) u125 125)⟩,(R u112 Z2051 112),(R (R (R Z2539 u81 81) u97 97) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u123 Z2628 123),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 Z910 82),(R (R Z3093 u59 59) u64 64),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u93 Z1533 93),Z3806,(R u93 Z1533 93),(R u93 Z1533 93)⟩,Z2077⟩,⟨⟨(R u65 Z233 65),(R (R Z2721 u55 55) u61 61),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 (R u87 Z1063 87) 93),Z3328,(R u93 (R u87 Z1063 87) 93),(R u93 (R u87 Z1063 87) 93)⟩,⟨(R Z1794 u97 97),Z3874,(R Z1794 u97 97),(R Z1794 u97 97)⟩,(R (R Z2195 u47 47) u59 59)⟩,⟨⟨Z406,(R (R Z2881 u55 55) u64 64),Z406,Z406⟩,⟨Z1182,Z3619,Z1182,Z1182⟩,(R Z1903 u97 97),(R (R Z2302 u47 47) u61 61)⟩,⟨⟨Z618,Z2966,Z618,Z618⟩,⟨(R u82 Z1325 82),Z3733,(R u82 Z1325 82),(R u82 Z1325 82)⟩,(R (R Z2009 u111 111) u119 119),Z2363⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z2643 u119 119),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z950 87),(R u123 Z3100 123),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3828,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩,(R Z2112 u97 97)⟩,⟨⟨(R u14 (R u8 Z261 8) 14),(R (R Z2750 u119 119) u125 125),(R u14 (R u8 Z261 8) 14),(R u14 (R u8 Z261 8) 14)⟩,⟨(R u82 Z1109 82),Z3339,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u98 Z1826 98),(R (R Z4038 u27 27) u91 91),(R u98 Z1826 98),(R u98 Z1826 98)⟩,(R u123 Z2206 123)⟩,⟨⟨(R u65 Z450 65),Z2904,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u87 Z1212 87),Z3680,(R u87 Z1212 87),(R u87 Z1212 87)⟩,(R u98 Z1937 98),(R (R Z2323 u111 111) u125 125)⟩,⟨⟨(R u93 (R u79 Z658 79) 93),Z2998,(R u93 (R u79 Z658 79) 93),(R u93 (R u79 Z658 79) 93)⟩,⟨(R u32 (R u12 Z1413 12) 32),Z3739,(R u32 (R u12 Z1413 12) 32),(R u32 (R u12 Z1413 12) 32)⟩,(R u8 Z2018 8),(R u112 (R u80 Z2476 80) 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2656,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z995,Z3220,Z995,Z995⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3849,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩,(R u98 Z2154 98)⟩,⟨⟨(R u87 (R u79 Z340 79) 87),Z2781,(R u87 (R u79 Z340 79) 87),(R u87 (R u79 Z340 79) 87)⟩,⟨(R u87 Z1156 87),Z3458,(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨(R u98 Z1839 98),(R (R Z4045 u27 27) u91 91),(R u98 Z1839 98),(R u98 Z1839 98)⟩,(R u112 Z2250 112)⟩,⟨⟨(R u14 (R u12 Z471 12) 14),(R (R Z2910 u119 119) u128 128),(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u93 Z1267 93),Z3686,(R u93 Z1267 93),(R u93 Z1267 93)⟩,Z1955,Z2329⟩,⟨⟨(R (R u14 Z694 14) u16 16),(R Z3017 u114 114),(R (R u14 Z694 14) u16 16),(R (R u14 Z694 14) u16 16)⟩,⟨(R (R (R u93 Z1495 93) u95 95) u125 125),Z3784,(R (R (R u93 Z1495 93) u95 95) u125 125),(R (R (R u93 Z1495 93) u95 95) u125 125)⟩,(R u112 Z2042 112),Z2499⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z2690,(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨(R u82 Z1008 82),(R (R Z3225 u125 125) u128 128),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨Z1778,Z3863,Z1778,Z1778⟩,Z2166⟩,⟨⟨(R u87 Z345 87),Z2794,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R (R (R u87 Z1177 87) u95 95) u119 119),Z3496,(R (R (R u87 Z1177 87) u95 95) u119 119),(R (R (R u87 Z1177 87) u95 95) u119 119)⟩,⟨Z1880,(R (R Z4049 u27 27) u91 91),Z1880,Z1880⟩,Z2276⟩,⟨⟨(R u79 Z556 79),(R u123 Z2953 123),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1288,Z3719,Z1288,Z1288⟩,(R (R Z1983 u47 47) u55 55),(R u112 Z2356 112)⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R u127 (R u123 Z3055 123) 127),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨Z1500,Z3794,Z1500,Z1500⟩,(R u112 Z2054 112),Z2594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u123 Z2629 123),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z3094 u59 59) u64 64),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u93 Z1535 93),Z3808,(R u93 Z1535 93),(R u93 Z1535 93)⟩,Z2097⟩,⟨⟨(R u65 Z238 65),(R (R Z2724 u55 55) u61 61),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u93 (R u87 Z1064 87) 93),Z3333,(R u93 (R u87 Z1064 87) 93),(R u93 (R u87 Z1064 87) 93)⟩,⟨(R Z1795 u97 97),Z3875,(R Z1795 u97 97),(R Z1795 u97 97)⟩,(R (R Z2196 u47 47) u59 59)⟩,⟨⟨(R u65 Z443 65),(R (R Z2883 u55 55) u64 64),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 (R u8 Z1196 8) 32),Z3620,(R u32 (R u8 Z1196 8) 32),(R u32 (R u8 Z1196 8) 32)⟩,(R Z1904 u97 97),Z2307⟩,⟨⟨(R u14 Z627 14),Z2969,(R u14 Z627 14),(R u14 Z627 14)⟩,⟨(R u82 Z1331 82),Z3735,(R u82 Z1331 82),(R u82 Z1331 82)⟩,(R (R Z2010 u111 111) u119 119),(R u112 Z2367 112)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2647,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u87 Z962 87),(R Z3123 u128 128),(R u87 Z962 87),(R u87 Z962 87)⟩,⟨(R u98 Z1735 98),Z3830,(R u98 Z1735 98),(R u98 Z1735 98)⟩,(R Z2114 u97 97)⟩,⟨⟨(R (R (R Z294 u66 66) u72 72) u78 78),(R (R Z2752 u119 119) u125 125),(R (R (R Z294 u66 66) u72 72) u78 78),(R (R (R Z294 u66 66) u72 72) u78 78)⟩,⟨(R u82 Z1113 82),Z3399,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R u98 Z1827 98),(R (R Z4039 u27 27) u91 91),(R u98 Z1827 98),(R u98 Z1827 98)⟩,(R Z2218 u111 111)⟩,⟨⟨(R u65 Z452 65),(R (R Z2906 u119 119) u128 128),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u87 Z1215 87),Z3682,(R u87 Z1215 87),(R u87 Z1215 87)⟩,(R u98 Z1942 98),(R (R Z2325 u111 111) u125 125)⟩,⟨⟨(R u93 (R u79 Z660 79) 93),Z3003,(R u93 (R u79 Z660 79) 93),(R u93 (R u79 Z660 79) 93)⟩,⟨(R u93 Z1478 93),Z3741,(R u93 Z1478 93),(R u93 Z1478 93)⟩,(R u8 Z2021 8),(R u112 (R u80 Z2479 80) 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z2670 u50 50),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u82 Z997 82),Z3222,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1746,Z3858,Z1746,Z1746⟩,(R u98 Z2157 98)⟩,⟨⟨(R u79 Z341 79),Z2783,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u87 Z1158 87),Z3488,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z1850,(R (R Z4046 u27 27) u91 91),Z1850,Z1850⟩,(R u112 Z2254 112)⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z2912,(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,⟨(R u93 Z1268 93),Z3688,(R u93 Z1268 93),(R u93 Z1268 93)⟩,Z1958,(R u14 Z2336 14)⟩,⟨⟨(R (R u14 Z695 14) u16 16),(R u127 (R u123 Z3045 123) 127),(R (R u14 Z695 14) u16 16),(R (R u14 Z695 14) u16 16)⟩,⟨(R (R (R u93 Z1496 93) u95 95) u125 125),Z3786,(R (R (R u93 Z1496 93) u95 95) u125 125),(R (R (R u93 Z1496 93) u95 95) u125 125)⟩,Z2043,(R (R (R Z2537 u81 81) u97 97) u114 114)⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z2691,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨(R u82 Z1009 82),(R (R Z3226 u125 125) u128 128),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1779,Z3866,Z1779,Z1779⟩,Z2170⟩,⟨⟨(R u87 (R u79 Z346 79) 87),(R Z2802 u114 114),(R u87 (R u79 Z346 79) 87),(R u87 (R u79 Z346 79) 87)⟩,⟨(R (R (R u87 Z1179 87) u95 95) u119 119),Z3515,(R (R (R u87 Z1179 87) u95 95) u119 119),(R (R (R u87 Z1179 87) u95 95) u119 119)⟩,Z1893,(R (R Z2297 u47 47) u61 61)⟩,⟨⟨(R (R Z562 u76 76) u91 91),(R u123 Z2954 123),(R (R Z562 u76 76) u91 91),(R (R Z562 u76 76) u91 91)⟩,⟨(R u82 Z1316 82),Z3721,(R u82 Z1316 82),(R u82 Z1316 82)⟩,(R (R Z1984 u47 47) u55 55),(R u112 Z2357 112)⟩,⟨⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u127 (R u123 Z3056 123) 127),(R (R (R u79 Z776 79) u95 95) u111 111),(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R u32 (R u14 Z1512 14) 32),Z3801,(R u32 (R u14 Z1512 14) 32),(R u32 (R u14 Z1512 14) 32)⟩,Z2064,(R (R Z2616 u55 55) u59 59)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1149684 ok1149684)
