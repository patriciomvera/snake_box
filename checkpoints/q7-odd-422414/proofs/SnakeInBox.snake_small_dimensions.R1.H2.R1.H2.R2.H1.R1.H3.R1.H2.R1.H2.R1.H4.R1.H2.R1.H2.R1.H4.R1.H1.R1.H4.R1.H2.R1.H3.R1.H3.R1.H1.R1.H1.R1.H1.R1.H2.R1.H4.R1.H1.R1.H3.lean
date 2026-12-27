import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2076487 : Store4 := (node (node (node (node (node (lf 548871) (lf 7583703087) (lf 103972048106303450790821912) (lf 3309929)) (node (lf 11745239183) (lf 94300641405253634983526424) (lf 127558852821158) (lf 12482723875)) (node (lf 6789122479188201341064) (lf 15436677319) (lf 132506990543024) (lf 786510)) (node (lf 56628540137479) (lf 62128917192781) (lf 139104597409980) (lf 56628540137479))) (node (node (lf 2582715319200744800263) (lf 63225878437907) (lf 50033282596890) (lf 102264245534736)) (node (lf 3422740499) (lf 102816351084699) (lf 136904835915977) (lf 11677646894)) (node (lf 12550627467) (lf 14027399305) (lf 134156727894194) (lf 16912449622)) (node (lf 7046897705) (lf 63227757748243) (lf 3162391) (lf 7046897705))) (node (node (lf 109961364447366) (lf 3825639445) (lf 139103053652125) (lf 100065759117336)) (node (lf 117108525703317) (lf 16980091067) (lf 1941613) (lf 12214640694)) (node (lf 1269911) (lf 1679437) (lf 136905641320661) (lf 15435874405)) (node (lf 129204361715851) (lf 14832804051) (lf 3309867) (lf 129204361715851))) (node (node (lf 86321394720907) (lf 101167352135830) (lf 133606435250403) (lf 100066027552796)) (node (lf 12282159251) (lf 811075) (lf 16980517101) (lf 133053390143546)) (node (lf 10805813393) (lf 44535523139655) (lf 136905641238745) (lf 136355548954736)) (node (lf 26941189316623) (lf 47834259308566) (lf 3162443) (lf 26941189316623)))) (node (node (node (lf 1204359) (lf 11879702673) (lf 136354006204616) (lf 3342701)) (node (lf 44532435656719) (lf 16644513944) (lf 66528037642343) (lf 737315)) (node (lf 7969822190145161576584) (lf 5973286983) (lf 64329148555347) (lf 16107044942)) (node (lf 100617059360903) (lf 62128917192721) (lf 3162371) (lf 100617059360903))) (node (node (lf 10134610055) (lf 102816619585683) (lf 68725987057755) (lf 9664413712)) (node (lf 10134659219) (lf 102816283967642) (lf 136355549880520) (lf 126455514972206)) (node (lf 121506840682651) (lf 1663051) (lf 68727597867123) (lf 15704342618)) (node (lf 58827026554891) (lf 102158438020455122562727954) (lf 3244315) (lf 58827026554891))) (node (node (lf 5033287691) (lf 31339772796967) (lf 53332555800609) (lf 10201251864)) (node (lf 47830433718291) (lf 4094107697) (lf 68727060930637) (lf 133053121708086)) (node (lf 1318945) (lf 6241787981) (lf 136355885498580) (lf 16643981413)) (node (lf 1400973) (lf 16443449557) (lf 3309881) (lf 1400973))) (node (node (lf 10537279629) (lf 3825655861) (lf 827491) (lf 10469687324)) (node (lf 31338296188951) (lf 1679561) (lf 1974385) (lf 704579)) (node (lf 319523) (lf 43985767317574) (lf 136905573990584) (lf 138555109113976)) (node (lf 26391433494542) (lf 48934106603545) (lf 3293523) (lf 26391433494542)))) (node (node (node (lf 2617319431) (lf 131953275027600) (lf 51133398278219) (lf 3342709)) (node (lf 6493974569610265067656) (lf 33539064422427) (lf 66527500754985) (lf 16107044899)) (node (lf 50031738707987) (lf 7047159881) (lf 63779392733266) (lf 737366)) (node (lf 100067236438150) (lf 131955422757064) (lf 3260675) (lf 100067236438150))) (node (node (lf 13355901063) (lf 102266796662930) (lf 68725987057749) (lf 128652524994576)) (node (lf 10403111059) (lf 8389107771) (lf 59380809351210) (lf 136351119769646)) (node (lf 8117288054694580748428) (lf 58829979639883) (lf 68727329415221) (lf 16912449626)) (node (lf 12550791339) (lf 6241820755) (lf 3195173) (lf 12550791339))) (node (node (lf 10403045515) (lf 30790016974886) (lf 53332488683552) (lf 126454038577176)) (node (lf 47832446984199) (lf 4026990640) (lf 13429788193594314358860) (lf 12482887738)) (node (lf 53328528777233) (lf 3984911095072614334476) (lf 66528306077785) (lf 133056342933606)) (node (lf 1941681) (lf 16443416725) (lf 3195205) (lf 1941681))) (node (node (lf 43433863553039) (lf 8120639543) (lf 1892455) (lf 126454307012636)) (node (lf 48932092846089) (lf 1630279) (lf 62129655578672) (lf 15435874371)) (node (lf 1315106070263562274) (lf 1712209) (lf 68727329366077) (lf 1315106070263562274)) (node (lf 96768768688294) (lf 66526426882121) (lf 3244381) (lf 96768768688294)))) (node (node (node (lf 4764852231) (lf 63225878454323) (lf 50583642456138) (lf 83572547584016)) (node (lf 7674638256168252850312) (lf 32989308600346) (lf 108807751456828358694338600) (lf 100067235512366)) (node (lf 10537361547) (lf 15638012103) (lf 134706483716307) (lf 15704342614)) (node (lf 3825541159) (lf 63227757764691) (lf 3293449) (lf 3825541159))) (node (node (lf 9740205152083657170950) (lf 3825639475) (lf 68725987057693) (lf 138548129792016)) (node (lf 14161240211) (lf 8389107765) (lf 129758144512202) (lf 12214452278)) (node (lf 8117414157133615890572) (lf 99740291233316286277107722) (lf 112434528969722038816768052) (lf 16107044960)) (node (lf 15772115115) (lf 5973385237) (lf 3326245) (lf 15772115115))) (node (node (lf 13624369291) (lf 101717107957927) (lf 63229100089443) (lf 136349643374616)) (node (lf 100615582834835) (lf 32989107322912) (lf 139104127639757) (lf 12483076154)) (node (lf 6509830169) (lf 14832771277) (lf 66528238960728) (lf 133056611369066)) (node (lf 1062952877965000844) (lf 47834326425623) (lf 3342661) (lf 1062952877965000844))) (node (node (lf 9731956875) (lf 8120639541) (lf 57181517430822) (lf 136349911810076)) (node (lf 119307817394325) (lf 56630687948871) (lf 132507057660081) (lf 16643981379)) (node (lf 56628540153895) (lf 62127843434569) (lf 68726725247036) (lf 56628540153895)) (node (lf 1450033) (lf 53332287332377) (lf 3260771) (lf 1450033))))) (node (node (node (node (lf 548875) (lf 3288670225) (lf 103972048137830297449857048) (lf 3342697)) (node (lf 11745222795) (lf 136901614297241) (lf 127558852591782) (lf 548899)) (node (lf 7969714099905612644488) (lf 13423403142) (lf 132506722107568) (lf 827470)) (node (lf 88858040197222780681601030) (lf 53331750395921) (lf 139104597278908) (lf 88858040197222780681601030))) (node (node (lf 9597689991) (lf 92484965266054652776169490) (lf 1810525) (lf 9664225296)) (node (lf 5570224147) (lf 103366643826858) (lf 136905372803273) (lf 11677679662)) (node (lf 1286173) (lf 15638143177) (lf 134156727763122) (lf 786522)) (node (lf 1400875) (lf 63228026183699) (lf 3211543) (lf 1400875))) (node (node (lf 1812045835) (lf 7852204085) (lf 138553297895628) (lf 102264782405656)) (node (lf 116558434312338) (lf 139100906021021) (lf 68727060930667) (lf 126456051843126)) (node (lf 1269903) (lf 5436448843) (lf 139104664576213) (lf 15704342629)) (node (lf 129205167022219) (lf 16443416787) (lf 3162419) (lf 129205167022219))) (node (node (lf 9731940491) (lf 101167352037526) (lf 15705358563) (lf 102265050841116)) (node (lf 12282159239) (lf 598083) (lf 16175177933) (lf 136351925076026)) (node (lf 10805780625) (lf 44535523139599) (lf 136905641238713) (lf 138554572243056)) (node (lf 25841409253391) (lf 1777753) (lf 3342667) (lf 25841409253391)))) (node (node (node (lf 1204363) (lf 16174686383) (lf 119311240331416) (lf 3285391)) (node (lf 44533509398543) (lf 1531963) (lf 62129454243913) (lf 786467)) (node (lf 7969822190145161560200) (lf 7047028807) (lf 64329148555315) (lf 16241279054)) (node (lf 127005875364007) (lf 101553901350691461164236816) (lf 3187075) (lf 127005875364007))) (node (node (lf 11208351879) (lf 133603213631667) (lf 53332555816989) (lf 9664462864)) (node (lf 10403094675) (lf 1548349) (lf 1925227) (lf 128654538260526)) (node (lf 121506572230805) (lf 50033081294923) (lf 66528306159701) (lf 16107044954)) (node (lf 58827831861259) (lf 14228807826) (lf 3326235) (lf 58827831861259))) (node (node (lf 2885902347) (lf 31339772796951) (lf 53332555735073) (lf 10201284632)) (node (lf 47830433718279) (lf 4094107681) (lf 13429788193594314408036) (lf 136351656640566)) (node (lf 2214830105) (lf 7315529805) (lf 138554908754132) (lf 16912449637)) (node (lf 1941675) (lf 14564368533) (lf 3277117) (lf 1941675))) (node (node (lf 112710479126669) (lf 66524279136309) (lf 860261) (lf 10469720092)) (node (lf 48930482233367) (lf 1745097) (lf 62129722499121) (lf 737347)) (node (lf 352291) (lf 43985767317518) (lf 136904768684216) (lf 352291)) (node (lf 25841342136334) (lf 53332287348809) (lf 3178841) (lf 25841342136334)))) (node (node (node (lf 4764803079) (lf 1466419) (lf 51133398278171) (lf 3252619)) (node (lf 7674566190327676371080) (lf 32439015923739) (lf 66528037642313) (lf 16241279011)) (node (lf 50031738707979) (lf 5973286921) (lf 63779392733234) (lf 786518)) (node (lf 126455515504774) (lf 114912656949392) (lf 3293443) (lf 126455515504774))) (node (node (lf 13356032135) (lf 133053390700723) (lf 53332555767837) (lf 131951059927056)) (node (lf 12013723795) (lf 68723570860085) (lf 59380809154602) (lf 138550143057966)) (node (lf 8117414157133615939732) (lf 50033081278475) (lf 68727597867093) (lf 827488)) (node (lf 11745452171) (lf 7852433491) (lf 3227941) (lf 11745452171))) (node (node (lf 11476787339) (lf 30790016974870) (lf 53332488618016) (lf 128653061865496)) (node (lf 10256632912558071889926) (lf 4026990624) (lf 139104396091627) (lf 12482953274)) (node (lf 6509830173) (lf 14027432139) (lf 66528306077753) (lf 136354877866086)) (node (lf 1548429) (lf 48934106587207) (lf 3227973) (lf 1548429))) (node (node (lf 43433863536651) (lf 66524279136297) (lf 57731273482311) (lf 128653330300956)) (node (lf 84122774184073) (lf 47834058006599) (lf 62129655382064) (lf 15704342595)) (node (lf 1368103) (lf 53331750412365) (lf 68727262249052) (lf 1368103)) (node (lf 96768768688270) (lf 48934106505241) (lf 3318163) (lf 96768768688270)))) (node (node (node (lf 2617434119) (lf 32439284424723) (lf 414381199000682522) (lf 85771570872336)) (node (lf 7674638256168252833928) (lf 32438948806682) (lf 108807751488355205353373736) (lf 102266258800686)) (node (lf 12550643867) (lf 13490512009) (lf 134706483716275) (lf 16107044950)) (node (lf 7046766631) (lf 63228026200147) (lf 3326217) (lf 7046766631))) (node (node (lf 84122371432583) (lf 4094074931) (lf 68725718556701) (lf 85772107743256)) (node (lf 14161436819) (lf 8389107741) (lf 129758144512170) (lf 12214517814)) (node (lf 1319067) (lf 129206375243915) (lf 112434676543674628493180980) (lf 16241279072)) (node (lf 15771984011) (lf 7852499029) (lf 3162407) (lf 15771984011))) (node (node (lf 13624500363) (lf 101717107957911) (lf 106993846205060452603936802) (lf 138548666662936)) (node (lf 10268893319) (lf 581699) (lf 16980484331) (lf 126456320278586)) (node (lf 6509830161) (lf 15906513101) (lf 66528238960696) (lf 136355146301546)) (node (lf 1433647) (lf 48384350765126) (lf 3162439) (lf 1433647))) (node (node (lf 96216999387275) (lf 3825541145) (lf 56631426072614) (lf 138548935098396)) (node (lf 101715094446217) (lf 47834057990151) (lf 132506789224625) (lf 16912449603)) (node (lf 30239724199943) (lf 62128917192783) (lf 139104664527069) (lf 30239724199943)) (node (lf 3288719401) (lf 66526963769417) (lf 3309923) (lf 3288719401))))) (node (node (node (node (lf 9518817198302440800262) (lf 7583703081) (lf 136903762026649) (lf 3244397)) (node (lf 11745222791) (lf 12416630936) (lf 127008761233574) (lf 639011)) (node (lf 7969822190145161576596) (lf 1646665) (lf 1085497268139327664) (lf 15435874382)) (node (lf 88859811084653856798556166) (lf 62128917192777) (lf 139104060407996) (lf 88859811084653856798556166))) (node (node (lf 11208302727) (lf 92487031301390908245950482) (lf 53332555817045) (lf 9664315408)) (node (lf 3422773267) (lf 103366643826842) (lf 131957033582792) (lf 11677728814)) (node (lf 3394471143134332141588) (lf 14564270217) (lf 133605831098546) (lf 827482)) (node (lf 32438747488267) (lf 102157552558725185994768402) (lf 3277079) (lf 32438747488267))) (node (node (lf 1812062219) (lf 7852236853) (lf 121510263619740) (lf 10201096216)) (node (lf 116558702747794) (lf 16980091037) (lf 62129722712141) (lf 128655075131446)) (node (lf 1237135) (lf 6241755211) (lf 139104933028053) (lf 16107044965)) (node (lf 1450155) (lf 14295916693) (lf 3277107) (lf 1450155))) (node (node (lf 112709673787531) (lf 100617260679318) (lf 16242229475) (lf 10469531676)) (node (lf 819738705199775878) (lf 630851) (lf 16980484301) (lf 138550948364346)) (node (lf 88521223381137) (lf 44535523106831) (lf 136905574121688) (lf 136355683172466)) (node (lf 26391433527334) (lf 53332287348821) (lf 3244369) (lf 26391433527334)))) (node (node (node (lf 9799024774) (lf 132503030849681) (lf 136354006204568) (lf 3277173)) (node (lf 2951695242168969052168) (lf 33539064487979) (lf 62129454243881) (lf 15435874339)) (node (lf 1269787) (lf 5973352521) (lf 64329148424243) (lf 16643981390)) (node (lf 127005338427527) (lf 132505178579089) (lf 3195139) (lf 127005338427527))) (node (node (lf 13355835527) (lf 133602945163411) (lf 68725718605901) (lf 9664503824)) (node (lf 12013707411) (lf 4094124085) (lf 59930565173291) (lf 131953073193006)) (node (lf 121506572230797) (lf 58829174317131) (lf 66528306159669) (lf 16241279066)) (node (lf 10994520702000933650442) (lf 1744981) (lf 3293473) (lf 10994520702000933650442))) (node (node (lf 5033385995) (lf 31339772698647) (lf 53332287299617) (lf 10201333784)) (node (lf 47832447000599) (lf 4094042145) (lf 13429734148749317144652) (lf 138550679928886)) (node (lf 53328528777241) (lf 5436448781) (lf 138555110105300) (lf 128658296356966)) (node (lf 1548465) (lf 16443482325) (lf 3350935) (lf 1548465))) (node (node (lf 13758603405) (lf 3825655849) (lf 893029) (lf 10469769244)) (node (lf 48932092846103) (lf 1745101) (lf 62129454063665) (lf 786499)) (node (lf 417827) (lf 43985767284750) (lf 2072701) (lf 417827)) (node (lf 97318524477583) (lf 66526963769431) (lf 3211609) (lf 97318524477583)))) (node (node (node (lf 1543626759) (lf 32439284441139) (lf 51133398212635) (lf 3187075)) (node (lf 7674638247921714299016) (lf 32989308665898) (lf 66528037642281) (lf 16643981347)) (node (lf 10404224881745549475850) (lf 14027399367) (lf 63779392602162) (lf 827478)) (node (lf 126456052375686) (lf 1728595) (lf 3326211) (lf 126456052375686))) (node (node (lf 7305658333200028598407) (lf 133053122240658) (lf 68725987057741) (lf 133050571571216)) (node (lf 14161207443) (lf 68723570860061) (lf 58830449360938) (lf 102266795671606)) (node (lf 8117414157133615939724) (lf 58829174300683) (lf 68727597867061) (lf 15435874400)) (node (lf 15772016811) (lf 6241853525) (lf 3260709) (lf 15772016811))) (node (node (lf 13624270987) (lf 30790016876566) (lf 53332220182560) (lf 131951596797976)) (node (lf 10256777027746147745798) (lf 4026925088) (lf 132507057873101) (lf 12482986042)) (node (lf 2214797329) (lf 14832738507) (lf 66528305946681) (lf 138553901154406)) (node (lf 1941693) (lf 48934106587159) (lf 3260741) (lf 1941693))) (node (node (lf 43433863536647) (lf 66524279136281) (lf 57181517660230) (lf 131951865233436)) (node (lf 119307817394327) (lf 56630151028807) (lf 62129386946608) (lf 16107044931)) (node (lf 30239724216359) (lf 62127843434573) (lf 68727262249020) (lf 30239724216359)) (node (lf 96768768655502) (lf 66526426882073) (lf 3162467) (lf 96768768655502)))) (node (node (node (lf 4764917767) (lf 63225878470707) (lf 50583642456090) (lf 95667175669776)) (node (lf 1204243) (lf 103916399648939) (lf 136905372803303) (lf 11677491246)) (node (lf 102814874558603) (lf 14564335817) (lf 134706483585203) (lf 16241279062)) (node (lf 3825606697) (lf 63228026216531) (lf 3244301) (lf 3825606697))) (node (node (lf 110511187435657) (lf 7852171315) (lf 105181121517887267174711324) (lf 10200834072)) (node (lf 7748434236364146507923) (lf 11658900734477227950108) (lf 129758144315562) (lf 12214550582)) (node (lf 1319063) (lf 15705145547) (lf 112434676557187076642734132) (lf 16643981408)) (node (lf 102816082649227) (lf 7852433429) (lf 3326247) (lf 102816082649227))) (node (node (lf 7453250302387237781643) (lf 100617327796375) (lf 106994141352965631956762658) (lf 10469269532)) (node (lf 12282175639) (lf 614467) (lf 15906726093) (lf 128655343566906)) (node (lf 10625756950164750401552) (lf 15906611405) (lf 66528238829624) (lf 138554169589866)) (node (lf 26941189349415) (lf 48384350765078) (lf 3211591) (lf 26941189349415))) (node (node (lf 9731956871) (lf 8120639529) (lf 128108608643239) (lf 11677319203)) (node (lf 119307280490633) (lf 98531217785703672605851654) (lf 132506990739664) (lf 704590)) (node (lf 56628540203047) (lf 53331750412305) (lf 139104664527037) (lf 56628540203047)) (node (lf 62125695688745) (lf 53332287234073) (lf 3342691) (lf 62125695688745))))) (node (node (node (node (lf 1138823) (lf 7583703057) (lf 136903761928345) (lf 3309933)) (node (lf 783705509597364358) (lf 16644513974) (lf 1908841) (lf 704547)) (node (lf 7969822186296669536392) (lf 5436416071) (lf 1990771) (lf 15704342606)) (node (lf 88859811120682653817520134) (lf 53331750363153) (lf 1139544861982818492) (lf 88859811120682653817520134))) (node (node (lf 13355786375) (lf 92487031319405306755432466) (lf 53332555817037) (lf 9664380944)) (node (lf 5570256915) (lf 103366643761306) (lf 136355080093896) (lf 11677769774)) (node (lf 3394471143134332141580) (lf 15638012041) (lf 2007157) (lf 15435874394)) (node (lf 58827831894059) (lf 102158438002440724053245970) (lf 3293463) (lf 58827831894059))) (node (node (lf 2885804043) (lf 1499191) (lf 53332555800657) (lf 10201186328)) (node (lf 1237015) (lf 138551150198940) (lf 68726792478797) (lf 131953610063926)) (node (lf 87971266216078) (lf 7315497035) (lf 138555110105330) (lf 16241279077)) (node (lf 1548459) (lf 14832836821) (lf 3309875) (lf 1548459))) (node (node (lf 10537246859) (lf 1515577) (lf 16242262243) (lf 10469621788)) (node (lf 1253401) (lf 11953940565911115726914) (lf 1135039063399416012) (lf 639043)) (node (lf 88521156264080) (lf 43435743043599) (lf 136905574121656) (lf 138554706460786)) (node (lf 26391433527310) (lf 66526426882133) (lf 3162451) (lf 26391433527310)))) (node (node (node (lf 1105927) (lf 16174686353) (lf 136354006106264) (lf 3309941)) (node (lf 114908697059465) (lf 33539064487963) (lf 66527500755017) (lf 15704342563)) (node (lf 50031738724379) (lf 7047094345) (lf 63228563054643) (lf 16912449614)) (node (lf 127005875298439) (lf 132505178546321) (lf 3227907) (lf 127005875298439))) (node (node (lf 11208417415) (lf 133603213598867) (lf 68725718605853) (lf 126453501706256)) (node (lf 14161191059) (lf 4094124061) (lf 59380809351242) (lf 133052584837166)) (node (lf 6936696433977169445004) (lf 58829979623499) (lf 68727329415253) (lf 16643981402)) (node (lf 10994736874783047434250) (lf 5973385299) (lf 3178789) (lf 10994736874783047434250))) (node (node (lf 11476770955) (lf 30239992635415) (lf 53332488683600) (lf 10201374744)) (node (lf 47832446984211) (lf 3825606689) (lf 13429788191944845590604) (lf 12482797626)) (node (lf 2214830097) (lf 7315628109) (lf 2039929) (lf 131956831289446)) (node (lf 1450125) (lf 14832803989) (lf 3178821) (lf 1450125))) (node (node (lf 1171471) (lf 3825655833) (lf 958565) (lf 10469810204)) (node (lf 48932092911641) (lf 14228750536) (lf 62129655578704) (lf 827459)) (node (lf 811043) (lf 43435675926542) (lf 68727329366109) (lf 811043)) (node (lf 96218744414351) (lf 53332287348761) (lf 3293529) (lf 96218744414351)))) (node (node (node (lf 2617368583) (lf 63225610018867) (lf 50033349713947) (lf 3219847)) (node (lf 7674638256168252850316) (lf 32989308665882) (lf 108807456308923179341512744) (lf 16912449571)) (node (lf 10537361555) (lf 14564270279) (lf 63228495937586) (lf 15435874390)) (node (lf 3288670247) (lf 50033618231379) (lf 3350935) (lf 3288670247))) (node (node (lf 1122313) (lf 133053390676114) (lf 53332555702301) (lf 136349106503696)) (node (lf 12013756563) (lf 4094074909) (lf 130307900334251) (lf 12214362166)) (node (lf 8117414155484147122316) (lf 99740291179273090748661770) (lf 112434676557187077582389332) (lf 15704342624)) (node (lf 12550758539) (lf 7852466261) (lf 3309861) (lf 12550758539))) (node (node (lf 11476885643) (lf 30239925518358) (lf 1859683) (lf 133051108442136)) (node (lf 10268893331) (lf 3758489632) (lf 16175177963) (lf 12483035194)) (node (lf 53328528744465) (lf 15906480331) (lf 66527500640313) (lf 131957099724906)) (node (lf 1941645) (lf 48934106488855) (lf 3293509) (lf 1941645))) (node (node (lf 9961448974183116652550) (lf 3825639449) (lf 57181517660198) (lf 133051376877596)) (node (lf 119307280507017) (lf 56630687899719) (lf 132507057856721) (lf 16241279043)) (node (lf 56628003282983) (lf 53331750412361) (lf 68727262117948) (lf 56628003282983)) (node (lf 96218677297294) (lf 66526963769429) (lf 3228003) (lf 96218677297294)))) (node (node (node (lf 4765048839) (lf 63225610002451) (lf 50583642390554) (lf 100065222246416)) (node (lf 1812127763) (lf 103916399648923) (lf 132506789404873) (lf 11677581358)) (node (lf 12550627475) (lf 15638077641) (lf 134156727894226) (lf 16643981398)) (node (lf 7046832169) (lf 50033618214931) (lf 3162383) (lf 7046832169))) (node (node (lf 109960827576454) (lf 4094107701) (lf 139103053717661) (lf 95667712540696)) (node (lf 86321931657363) (lf 12685107357) (lf 129207784521898) (lf 12214599734)) (node (lf 1319055) (lf 13691871370) (lf 139104933028083) (lf 16912449632)) (node (lf 129205167055019) (lf 14564368595) (lf 3162411) (lf 129205167055019))) (node (node (lf 1206980094371930122) (lf 101167352135846) (lf 106994141370980030466244642) (lf 95667980976156)) (node (lf 100615582834823) (lf 680003) (lf 139104396091597) (lf 131953878499386)) (node (lf 10805813401) (lf 15906480269) (lf 66527433523256) (lf 133057014022256)) (node (lf 26941189349391) (lf 48384350666774) (lf 3342663) (lf 26941189349391))) (node (node (lf 96216999387271) (lf 8120639513) (lf 127558852821190) (lf 12214255651)) (node (lf 119309428007061) (lf 98531217821732469624815622) (lf 132506990739632) (lf 737358)) (node (lf 56628003266567) (lf 62127843434513) (lf 139104597410012) (lf 56628003266567)) (node (lf 3288719377) (lf 66526963769369) (lf 3211625) (lf 3288719377))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dae10382010c39 0x1c343b6c37b06d1 0xbba3b7c7610e7a 0x122439e4771863a) (w 0x2c415247738e6a 0x1dde230847e8eeb 0x15723bcc4890ab1 0xe24317477b84fe)) (q (w 0x17cc2db477d8e9e 0xb9c3bfc1710bae 0x1e0e138855c8f03 0x13d23c2c3530ee1) (w 0x184c30247878912 0x5c426785b30f13 0x133c3c485d28f17 0x6fc0fb44cf85ce))) (q (q (w 0x1e360be81e48f13 0x1e3e06f818904c5 0xb5a3c8c22b0545 0x10ac33a47938402) (w 0xabc33a47958e56 0x1e6606382608f2f 0x1e6e23d817304c9 0x11523cec1a703cd)) (q (w 0x155c27a479f87da 0x323d0c2d708aa 0x18542e147a3845e 0x5c411285af0b87) (w 0x1e961388250844b 0x13c23d3c2b105a1 0x1020fec1fd092a 0x82c27f47a9804a)))) (q (q (q (w 0x1eae26084c30e56 0x1eb60f980550979 0x1ebe0e381cb0b01 0x148a3d8c4d309f9) (w 0x62c0f847b38a7e 0x1aec138871e8f6b 0x1ee60c582648f6f 0x1afc35d83ed0d95)) (q (w 0x1afc138873c8f77 0x1efe14182608f7b 0x16e23e0c5cf05cd 0x1dfa2cbc1710b2e) (w 0x7da120c2e70482 0x96400685b980a2 0x6c415382a3016e 0x1f0e29f85688eff))) (q (q (w 0x1f1615280570545 0x1f1e235855b0e91 0x4843e4c11f0019 0x1f360df84bc8f97) (w 0x12ea3e7c53f0a41 0x12743b147d188c2 0xe7420e47d38eaa 0x1f5e29f85648fab)) (q (w 0x1f6638d849d0e2d 0x120a3edc4df0a01 0x62c0fb47dd8316 0x1f861ce87268fbf) (w 0xabc33d47e38ea2 0xaec16a47e58562 0x19dc15786e08fcf 0x1fae24484788fd3))))) (q (q (q (q (w 0x16e60de85b9054d 0x2ac1e7812b0189 0x1fbe22c87368fdb 0x129a3f8c1bd03e5) (w 0x1fce28084ff063e 0x3643fac22904c1 0xc7419185028fef 0x16425e84668ff3)) (q (w 0x1a841f686b08ff7 0x1cfc21787228ffb 0x75425e47ff8cda 0x69c14c4801838e) (w 0x7fc16b4803856a 0x13c0298090900b 0x201e26084fe809f 0x20260d182130545))) (q (q (w 0x16bc405c6150b11 0x6a4406c171000a 0x2046243855a901f 0x1572409c52b0ab9) (w 0xf2c062481587fe 0xc96192803e902f 0x16262c585890009 0x19622c5c5270ae9)) (q (w 0x1ac240cc26f04e2 0x1a6240dc6e3034e 0x14a42bb481d84e2 0x205613a8814903f) (w 0x12ea410c17d08f5 0xc7c1c948238982 0x12fa412c4ff0a02 0xb5a413c05300aa)))) (q (q (q (w 0x12242af482984e2 0x20b626984ba9057 0x160a417c2070e71 0x15fa418c5270556) (w 0x9c4397483389a6 0x20de03781e6906b 0x108c41cc5270b05 0x71c0e681f29077)) (q (w 0x20fe10e8296907b 0x1612420c1a70965 0x127c27e48438982 0x211e26084fc908b) (w 0x179a424c3cd0b09 0x212e2e785e78c2a 0x11d2426c5270ab9 0x18542f0484f890e))) (q (q (w 0x2146243855e8bc3 0x7fc31948538a06 0x76c10088558d5a 0x21563b5885490af) (w 0x15e242cc17304a9 0x130c279485b8986 0x217e1e382ee90bb 0x992253c4a709f9)) (q (w 0x152c2b248618426 0x14a41fa855c90c7 0x219e10982a890cb 0x1592434c4870ad5) (w 0x7040fb486b894a 0x21be0c9826490db 0xb9c002880b0b9d 0x85410d880c8b9f)))))) (q (q (q (q (q (w 0x21c622b85209017 0x159a439c22b04c9 0x8ac1544875890e 0x21e6155858490ef) (w 0x19a243dc3c90afd 0xc0a43ec711021e 0xe2422a487f862e 0x220e1e6851e9103)) (q (w 0x1492442c5830d65 0x14a42ae48878456 0x222e21484189113 0x223619583330b9d) (w 0x223e18f83150905 0xb4a448c1d50afd 0xa4c28b48938576 0x1af41ce86ba912b))) (q (q (w 0x226626184ae912f 0x173a44dc49d0a05 0x140a44ec39f072e 0xb5c2af81f9090e) (w 0xcc425a489f84fe 0x6340d9800c9143 0x13fc27182ee9147 0x10a420f48a58ff2)) (q (w 0x22a61668578914f 0x15ac455c4db0a99 0x147c292819104b2 0xbac18c83ab0902) (w 0x118425d830310fe 0x22be26b84a8915b 0x15a445748b18a82 0x147c29083bf04b2)))) (q (q (q (w 0x147a457c2ef1162 0xbac25083ab1156 0x11fc2428191115e 0x12ec19d88ad08c2) (w 0xcee0058461097e 0x51a455c21304a5 0x22be03c88ad82c6 0xe42459c15b0c39)) (q (w 0x13e6048809309f2 0x17cc2fd845f08e9 0x22de26b886a916b 0x114245cc37b09dd) (w 0x464351865f0856 0x22f60a9865e9177 0x46432f48bf8232 0x22fc45d48c1829a))) (q (q (w 0xcea45dc6a50ffa 0xddc22a41bb8376 0x11541bd86ac8677 0x114421486b309a6) (w 0x1e403084f8917f 0x55c0a6861d0cbe 0x10435188bf0292 0xf8c20286a50c7e)) (q (w 0x1a7c1768541116e 0x22fc34f414d8376 0x230e211845089f3 0x1a943fe84f90d45) (w 0xdb41be861c89f3 0x31c0a3806f00f2 0x1a8434f82f907be 0x1a943fe81490d52))))) (q (q (q (q (w 0x5360dd814d09f2 0x230427cc8bf0d45 0xf8c20286a50c7e 0x22ec0dd8541116e) (w 0xf7a0a6c14d0d3e 0x33434f81bb85f2 0x1aa41f184050c7e 0x147c3508461116e)) (q (w 0xddc44648bb8a82 0x51c037836d06de 0x1a8c1ef80c701a2 0x1a743fe84f90292) (w 0x1a841d686a70cfa 0x1a7c17c86a50d3e 0x1a84354800d013a 0x2306214857289f3))) (q (q (w 0x1a8a462c43908a1 0x150c35986a51182 0x2dc463c5230a4e 0x53400684c109f2) (w 0x72c25f44f99176 0x1a6411688c69177 0x130445d846109f2 0xbb419f814d001a)) (q (w 0xb0c32f414d829a 0x13e6214842b0d66 0x1a92442c429110a 0x564351869f117e) (w 0xf8c202863f0d4a 0x41245dc541116e 0x1aca45fc63f018e 0x230629385431182)))) (q (q (q (w 0x2212463c42908a1 0x176417348858846 0x1734464c3730bb3 0x60c44685bd06d2) (w 0x11ec1cf8491091e 0x147c22b83db08ea 0x1a9c33e869d1182 0x130435182f9075a)) (q (w 0x232e34f86a1001e 0x113c1bd84d70d59 0x8c426088c1110a 0x130435188c10a46) (w 0x232c123869f0012 0x22ec35286b10ffa 0x120245dc6a9029a 0x147c458847f0066))) (q (q (w 0x5360a688bb08c2 0x1a6a458c4f70ac9 0x22ee15582a30562 0xda2465c1c30f45) (w 0x56422848cd86e2 0x234615a8296919f 0x113a469c37b09e5 0xbc0c948d587c6)) (q (w 0xbba46bc25f04c2 0xf6a0a6c14d09ba 0x236e34f88d985f2 0x1ac424488b90d3d) (w 0xbbc1df83c310d6 0x1aa40a684c109ba 0x122423a48dd8d5a 0x237646e86a491bf))))))) (q (q (q (q (q (q (w 0xbbc1e183bf116d 0x22de0a688dd09aa 0xe5445b87fd11b5 0x1a94354814d0d42) (w 0x22464488582916f 0x136429f82ef0782 0x174e2e982e691b7 0x12fc46ec3290831)) (q (w 0x22dc23083950396 0x53446d86b30852 0xc0a46dc6a30d4a 0x11fc470c4810066) (w 0x11fa472c48711c7 0x1ff41ed48e78952 0xbc40a683950d42 0x22dc23088db11ce))) (q (q (w 0x12742b2414d8d4a 0x53626b814c916f 0x12f246dc53f0afd 0x33c1f048e78652) (w 0x11ec0c0889d111a 0x175c2f985fb08be 0xfac1f2833305ce 0xdec17c844f0eda)) (q (w 0x23ae1bd844e91d3 0x1a62476c5270aed 0x1a9c33e869d11d2 0x23be252856a91d3) (w 0xfbc31f88e90506 0x1a9421488eb07c6 0x1a7c35086ad0d52 0xd04255850711d3)))) (q (q (q (w 0x1a7a478c6a305de 0x108c1f186a511d6 0x1acc29f88db10d6 0x23c6356814d11e2) (w 0x147a479c5d705cd 0x11d429388f588ae 0x147a47bc4890ef2 0x23dc35448f98a9a)) (q (w 0x1a7c47bc2f90d5a 0x1a8435886a90ffa 0x1402478c8f10d4a 0x66c24d48fb871a) (w 0x20020cdc47508f6 0x14fc46d858106aa 0x121c45a85d691fb 0xddc1cb84fd05ce))) (q (q (w 0xbe422783db06e2 0x141c353867d0d3a 0x1a9421483410956 0x53417788fd0d66) (w 0x117c0cd48b58d42 0x175c2f985fb0c02 0x22d41f583e505ce 0x1a9434f86a105f2)) (q (w 0x141c353867d0d3a 0x13a41a086a90956 0x22d617788f10a9e 0xf7c13387991039) (w 0x146c155815b05a6 0x10a4359857f0b0a 0x1a843fe82f9089e 0x1a7c25c86a50c3a))))) (q (q (q (q (w 0xdc41a98359071a 0x53445a86b1094e 0x1e6647882ef0d52 0x1a8a425c84b05cd) (w 0xcac3b647998f32 0x1ab434f88e905f2 0x22d635086a90a0e 0x13f42b2837111a9)) (q (w 0x1a7c17c8475090e 0x115c0a684ab116a 0x1a843cc85410a3e 0x22d635284290d52) (w 0xca446ac10f083d 0xb04400869b11d3 0x1604211843f0cbe 0x53445a86b311b6))) (q (q (w 0x22d635187990a82 0x23aa478c7790d59 0x23c435448fd8852 0x23fe02d833e91e3) (w 0x1332480c4bb0972 0xb9c2eb85f30c0e 0x113c1bb83730baf 0x1a9c34e869f11fa)) (q (w 0x1aa2303c4290956 0x15fc35948f791ee 0x240e211842911fb 0xdc43518905889e) (w 0x1a943fe88f7094e 0x22d435086b10d3e 0xca425c48f7829a 0x181c460490788ae)))) (q (q (q (w 0x1a8c2a186b3075a 0x1e6447b86a50ffa 0x108c2294607916a 0x22d624384fe8f33) (w 0x1db2460c2f906d1 0x121c2ac48f785f2 0x242635888e30ffa 0x12e43e882ed11fd)) (q (w 0x23fe303814d08c2 0x1a6c485c2b10529 0x1acc10981a30372 0x1f4429281c70b0a) (w 0x12e447f82ef06aa 0x181e303814d08c2 0xb5a47fc49d09f9 0xbc12f490d84de))) (q (q (w 0xa6434d490f84c2 0x244e05680c49223 0x125a0d7c16b035d 0x11bc29d449788d6) (w 0xbfe16d82fe8a77 0xcda19cc2dd0671 0x11ac24c433785ba 0x126e235849a8933)) (q (w 0x14e229ec46f0a79 0x11bc29b453988de 0x89e0b682268a6f 0x60a111c16d0445) (w 0x11b4265418382d2 0x134623684d08997 0xea2266c46d0999 0xb7c1d243a985be)))))) (q (q (q (q (q (w 0xe9e16f83a6874b 0x61a0d6c16b0359 0x5a40c2418782d2 0xbf616d82fc830b) (w 0x116a22ec16f08b9 0x5bc22f445b82de 0x21b6041886c88bf 0x203a112c16d0449)) (q (w 0xb74446480f82d6 0x227616f889c911b 0x122c9c5930009 0x163400245958b2a) (w 0x163e2c780048b1b 0x5c2002c5910009 0x16c40b845918b5e 0x16c62d981708b5f))) (q (q (w 0x5c22d9c5b502e1 0x174417341718b6e 0xb9e2ea82e68b6b 0x176a2dbc6150be9) (w 0x18542cf45d18c2a 0x168630a85a08b3f 0x16fa2ddc6150b75 0x185c2c645bf8c2a)) (q (w 0x16be30b85ae8b1b 0x17da2dac6170b69 0x184c2c745d58c26 0x16c630985b08b1f) (w 0x17e22e9c6130ba5 0x182c00245db8c16 0x16ce30585b2800b 0x1662173c60b05cd)))) (q (q (q (w 0x17cc2d345998be6 0x16b62f985ac8b4f 0x17ba2f4c5f30bd1 0x17cc2c945ef8be6) (w 0x17ce2f988f28b27 0x16aa2cdc5cd0b35 0x17342de45ab8b9a 0x16562e685948b7b)) (q (w 0x116a22ec2e108b9 0xb8422f445b85c2 0x1176234845c88bf 0x117a22dc46908b5) (w 0x15c3fd445f88d2 0x17d619888c08b9b 0xb4a2fbc10f11a1 0xd7428045f9855e))) (q (q (w 0xeac05d85208c17 0x185618687808c27 0x185e24784910f01 0x1fee00480b510dd) (w 0x21be15481c70549 0x171a40ec2611039 0x46c09945c78b26 0x2346022889c9183)) (q (w 0x1492441c3c11105 0x13ca479c5210786 0x4440d64915840e 0x13f40e88502922f) (w 0x170448b85889233 0xbcc1a785f30f82 0x1064210804705f6 0xdac1b484af096a))))) (q (q (q (q (w 0xcc433e869d0d4e 0x246e0ea8582922f 0x22da48ec11b0549 0xbcc2e7491f8a82) (w 0x384006492185f6 0x1e02492c0e31247 0xe5447a49278926 0x24ae22b84ae9253)) (q (w 0x165a472c45711c9 0xe54291492d833e 0x24c60868420925f 0x24ce11680e104c1) (w 0x140c49ac1f905a9 0xe8c4464937893a 0x17dc286841c9273 0x84c28a493b8aee))) (q (q (w 0x24fe0608132927b 0xf724a0c2ab05a9 0xac0064943819a 0xdac0228420928b) (w 0x25260158192928f 0xbec4a5c2f31119 0x253e2f98600929b 0x125a4a8c4d31201)) (q (w 0x25562d789538bfe 0x13ba4abc4c90f01 0x151444849598986 0x257624e88e292b7) (w 0x15a24afc4d709fd 0x15dc13389618a4e 0x259615882d492c7 0x24ee217810f1275)))) (q (q (q (w 0x23f24b3c2f908e9 0x1fea47ec5270a52 0x84c15247fb8176 0x25ae125851492d3) (w 0x15fa4b6c3310831 0x246c481496f8a92 0xbbc2a189718846 0xdec357844f12e7)) (q (w 0x11c44e49758d5a 0x12d43b6836b05f6 0x19f43538331122e 0x1184484491786f6) (w 0x17ec22e89170d56 0x113c24984250be6 0x1a7435386a10ab2 0x1a7c1bd86af0d62))) (q (q (w 0x1ab435888f108e2 0x1a7c35189750682 0x25c037836a91e3 0x1aac0fc88550662) (w 0xd7c26c835b09e6 0xdec22789030982 0xd5425c435f8d5a 0x23c4293835e92ef)) (q (w 0xd7e351869f12ea 0x7e41c688b305a9 0x161415584ff09fa 0x13f2459c4df0846) (w 0x22cc22788f186e2 0xbdc1ed48b389be 0x16dc1ca85f308ba 0x9e42c8851f02e2)))))))) (q (q (q (q (q (q (q (w 0x240c26084af08ae 0x19f434e86a7084e 0x11c424b49758d5e 0x16d428f85ff08c6) (w 0x10641878373072a 0xeb42a18975089e 0x121c0d088b305de 0x1aac198855d0ab2)) (q (w 0x1a8c34f869d0d4e 0x197a459c4e90d5e 0x108c2158585058a 0x129c1b8890492eb) (w 0x181c0a684610a32 0x12e44ba88dc920b 0x5343038395120a 0x1abc35186b11166))) (q (q (w 0x44449048b38d42 0x84c1ca829707b6 0x6ac22b88f30a3e 0xaac25984af05de) (w 0x160c26084df0d36 0x109c1dd8903110a 0x19f434e86a70846 0x12ba442c3310a4e)) (q (w 0x115c302892189a2 0xddc1b9851f0ba6 0x10642278395072e 0x1a743538331110a) (w 0x221629384e90d66 0x241441989771201 0x149c44286ab029a 0x1a8c34f86a11166)))) (q (q (q (w 0x24aa459c6af0d66 0xb142c249058982 0x25e60a984509257 0xd7a425c84b074d) (w 0x16121afc6b31166 0x207227cc42309f2 0x157428a82670426 0x1a841ee80c711fa)) (q (w 0x25ee04f8594903b 0xcc425984210096 0x22344a3859492fb 0x25f422d85170142) (w 0x17642fd881d0982 0x108c21384250be6 0x113c17c82f305f6 0x1ab41bd83db07ba))) (q (q (w 0x1a7c33e869d0d4e 0x176240ec6a1073a 0xbcc17d842712fa 0xcc41ed83dd0832) (w 0x134c17786ab075a 0x1a7435384c109be 0x22fc1ee49478cfa 0xf442ae826704fe)) (q (w 0x108c481896f11fa 0x1ac41ce89470a0e 0x113a45fc6a50d3e 0x23f61ed841906c2) (w 0x1a841ce881d117e 0x22fe358869f0d4a 0x1db4481c01905fd 0x125a4bfc37b06d6))))) (q (q (q (q (w 0x14242ae85590342 0x17fc302892108b2 0x25b41cd85b50ba6 0x22fc35945098662) (w 0x26061ce88fc917f 0x1a8c35288bf06bd 0x642ca85de86bf 0xdac4bf83a3008a)) (q (w 0xdec20c841f0eda 0x10fc22082ee8747 0x12e245fc5850bbf 0x11841ca88dd91ba) (w 0x1ff41af49838c0e 0xf8c475435f8d4a 0x18224c2c6ad0d4a 0xf8c40e49878b2e))) (q (q (w 0x102240ec6b10d4a 0x1abc4b9898985da 0x1a7c3528985103a 0xe74350481d8d66) (w 0x134c355897392da 0x83c28049858d66 0xdc41be861d1317 0x21ea4c7c44f131b)) (q (w 0x26144c7487b878e 0x12ba4c2c3e30d4a 0xefc47ac33111ea 0x137c35582ef0a86) (w 0x10224c8c4c1029a 0x1abc4c8899390f6 0x2074359869f130a 0x251a4c2c6a306be)))) (q (q (q (w 0x25ba4a3c6a1073a 0xf8c283894710f6 0x251c1f188b2928f 0xd7c40e89850846) (w 0x1acc351869f0d4a 0xda42ee890286bf 0xfec22385b506d6 0xddc1b98508903b)) (q (w 0x5641694509889e 0x13d40ce855a9167 0x122422d4947892a 0x8ec11f85130ab6) (w 0x17cc2fd894702e2 0xfdc2b985770992 0xdec29488eb07f6 0x26162618572928f))) (q (q (w 0x251e2148529128e 0x15741ce84111039 0x116c29682790a22 0x124c2f985fb02e2) (w 0xdec2778489092a 0xd7a40ec425084e 0x1a7433e86b1128e 0x1dac3d049918d4e)) (q (w 0xffc32f863f02ca 0x52422984550856 0x26563fe88ea8ed7 0x141c4b784c11039) (w 0xdec3b5899105d6 0x251c35989950846 0x1a9c34e867d0d62 0x14b40cb8170903b)))))) (q (q (q (q (q (w 0x11643bc847709ea 0x251e1bd897f0912 0xf74210804512f5 0xdac00c8947073a) (w 0x1ff440e83310eda 0x16d42f985d90bba 0xc144ca8427084a 0x1a9c1bd876b1322)) (q (w 0x66358867d0d3a 0x263a266c6050999 0x211a3b5c6b309a6 0x15642b9881d890e) (w 0x113c1b8876b0a52 0x8fc0d081708ed7 0x22242f985590aee 0x25b4284839b0a52))) (q (q (w 0xddc1b9876b0d56 0x1a7435387fd089e 0x6435686b10cfa 0x1dae22b85128a13) (w 0x18740b2889f0c7d 0x52422a837106fa 0xbac4b7435f86be 0x134c4be86aa928f)) (q (w 0x25be33e869d0982 0x17644b7894706bd 0xf741ed82fb05e6 0x1a7435386a1073a) (w 0x109c21186b10a0e 0x1acc215865f084a 0x6435685090852 0xba448040198ffa)))) (q (q (q (w 0x229c05383a686bf 0xc5427e43a79116 0xc7c27f45098632 0x7e416b49478a02) (w 0xdac481836892df 0xd861b084749207 0xd7e230835f1305 0xdba47cc46111f1)) (q (w 0x22342c4841f008a 0x117c1ef847b0036 0xdcc2f987c10bf6 0x23f41cb839f089e) (w 0x25f6354897b85f2 0x534175830511f2 0x1a7435384ab09a6 0x1ab400c86af0cfa))) (q (q (w 0x1a8447e8395132a 0x541b748f98ffa 0x22744bfc2fb07be 0x113c025837706e6) (w 0x1aac198841f0966 0x19f435384c111f2 0x23e63fe86a111fa 0x24044bd84610d51)) (q (w 0x12ac30382e9060a 0x1abc33e869d0d4e 0x11724bdc8fd072a 0x260e1b784b505f2) (w 0x25fc2c480450096 0xdcc2f987c10bf6 0xcc420f844f06ee 0xe5c47c897b0d56))))) (q (q (q (q (w 0x1a9c35088fd073e 0x1ff400c867d0d3a 0x25ee3bb86aa91f3 0x14ea4c7c4610971) (w 0x26462ac855f0486 0x26561ed84110ed9 0x1aa422e891712f5 0x1a9c2f985fb0d5e)) (q (w 0x264424382f90d3a 0xbc417982e70c1a 0x109c34e86a7132a 0x242248bc4250852) (w 0x17ec2f98305110a 0xcc4257845708ba 0x1a9c26084d30d56 0x1acc21284270d3a))) (q (q (w 0x1ab435486af0852 0x23e43fe86a1122e 0x108c49586b10032 0x10a4359842b0cbe) (w 0x11844a8488591f2 0x134c25986aa9213 0xaac488497b8982 0x11c4bd858509f2)) (q (w 0xda41b78377113a 0xf6c208841312fe 0x245c356888505f2 0x1ac433e86a70d42) (w 0x10a435984270846 0x663fe801911f2 0x1ac61a4834506d1 0xda402480150b29)))) (q (q (q (w 0x28c1d447fd86da 0x17ca1d4c3db07be 0x17c421e488586ee 0xe5428f443d8ba6) (w 0xda402483388be3 0xd3c267433986da 0x23e624484ef099f 0x180a00cc0190d45)) (q (w 0xb2c2bb49118b2e 0x149c29049178aba 0x121418c848092f7 0x263c1aa89008633) (w 0x146c2c0499788c2 0x266e11a82a89333 0x267618e83230f61 0x267e0e1811d054d))) (q (q (w 0x2c605880b704c1 0x15da4d0c39507b5 0xf4c1b445558aaa 0x26960dc82a69347) (w 0x1a924d3c4570a21 0xbec44640198032 0x26ae115825e9353 0x3124bdc45712f5)) (q (w 0x2a6084810b0152 0x26b62ae883105a5 0x12624d7c5970c21 0x99c16949b1833e) (w 0x26d61b884529367 0xdec2294937926e 0x26e64a78498936f 0x120423f80330321))))))) (q (q (q (q (q (q (w 0x26ee11b82648067 0x15a24dec0e3031e 0x270613389bf87c6 0xb5a4e1c2d308a2) (w 0x128c17749c584ce 0x10c41f2844e938f 0x11fc18b88e29393 0x101c20282ee9397)) (q (w 0x273e1e68862939b 0x1dc61e383590ee1 0x274617584a310c5 0x16124e9c1cd09fd) (w 0xb4a4eac4db1002 0x67c4dc49d78562 0x276e1d885d893b3 0x136c4eec2c10b09))) (q (q (w 0xa9c05b823493bf 0x9924f1c2a313c3 0x1ff41f049e58452 0x223435682fb06f6) (w 0x145c29380a5116e 0x19f4238845b0a22 0x17cc2fd85d9073a 0x279e34e86a70656)) (q (w 0x6c2b2848708f1 0x27c2b9888d0a4e 0xbe425c83e10982 0x10744f386a908ca) (w 0xfac1f2888b0652 0x19f4353839d1302 0x10a425586af0032 0x1a8435286a30d66)))) (q (q (q (w 0x27ae26d892a93d3 0x27b6211842b0cbe 0x10641f583e513cd 0xe744f68981083a) (w 0x12ac35786a30032 0x279e35089e90d4a 0x1a8c4f489ed0d49 0x1ab424387b093df)) (q (w 0x6c1b8837b08f2 0xcac2ec888d0ffa 0xf841f583e5013e 0xbe44c0841d0832) (w 0x19f434e86a7073a 0x27bc35086af0d46 0x1a944f489e70d52 0x27a622b84ba93cf))) (q (q (w 0x1aba4f7c4571201 0x10a44b9c6ab12e6 0x279c35286b30d46 0xe7418483a293e3) (w 0x13044ba896d11d6 0x1ab41bd876d09de 0x19f434e8471093a 0x27c435283310032)) (q (w 0x1a8c4f386ab090e 0xbe435043a38d5e 0xe8c354845908ea 0x121c4f386ab0d5e) (w 0x13bc18589d88747 0x1ab41bd876d09e6 0x1a7435384c109c2 0x109c4ba84710a9e))))) (q (q (q (q (w 0x22cc31f4975884a 0xa3410e86990506 0x15ac29382670a26 0x130427c869b0aca) (w 0x1aa422c84af096a 0x1aac19886af12ea 0x27c435286a313ce 0x25ca1d1c3a30032)) (q (w 0xe8e1d186a313ce 0x1a8227cc39b1271 0xe8c1f186af1302 0x161a34cc6a30852) (w 0x130432f869b858a 0x23ac27784230856 0x158424e86ad06f6 0xe8c1f186a3090e))) (q (q (w 0x197e00c86990d66 0x260249cc3710a05 0x1abc35186a113da 0x1a6435983a307c6) (w 0x1a6423389ca8d33 0x51a32fc65f0746 0x25ce0638699821a 0x1a924bac0cf1119)) (q (w 0xe7446c465f8cbe 0x197c35486a11303 0xe8c35786a307c6 0x197e23089ca8747) (w 0xa8a4ecc3710a01 0x27b611589e78372 0x12840a6899711b5 0x27c61078504829b)))) (q (q (q (w 0x13042c049f389c6 0x22f616288bc93eb 0xa924fbc2830ad1 0xdcc46849f98456) (w 0x25fc453836f06ee 0x1aac17c8331089e 0xc8c24e86070d52 0xe8c00c867d0d4e)) (q (w 0x23f41ca88eb0d5a 0xf8c35284290d42 0x197c182897c91a3 0x1a7435384ab0c0e) (w 0xe541d185070cfa 0x25f61f186a511fa 0x12c02285fb1305 0xddc1b9889d0be6))) (q (q (w 0xcc4227897f114e 0xe5c468897d0d56 0x1a9c21486a111fa 0xe8c283867d0d3a) (w 0x2562468c3e30d4a 0x268428f48fd86f6 0x260e354846305f2 0x234635988d10d45)) (q (w 0x181c354839511b1 0x1a841f18323029a 0x1a944ca897c829b 0x197c35482f907c6) (w 0xe8c00c88d1029a 0x20cc356465f8d42 0x5344be865f0846 0xe8c46880190a7e)))))) (q (q (q (q (q (w 0x23aa0a6c6a30d42 0x1a9424e86ad12e2 0x234400c853f07c6 0x211c47a465f8746) (w 0x23ac1ca83710d5a 0xf8c352896d089e 0xe8c46880190a7e 0x25c432f814d0d56)) (q (w 0x234400c853f0d4a 0xf8c35089830746 0xe8c46880190a7e 0x211a0a6c6a3029a) (w 0x10a4227857306e2 0x1aac260835e8cbf 0x1ab41bd88fd09de 0xe8c00c8487093a))) (q (q (w 0x25b2423c6a50852 0x17c635584630be2 0x13d4468c2cd08a5 0x146446e48f586f6) (w 0x22ea28cc607072a 0x251c48081c50a36 0xe8c214851905d2 0xf9419585f28c0f)) (q (w 0xe541ed841907d6 0x12ac22f851f0bf6 0x173a45dc4570a0e 0xddc1b98045002e) (w 0x229c1b78397073e 0x10a4198896d0bea 0x128c28c48dd85f2 0x146447a86ac8a33)))) (q (q (q (w 0x149c2b985770982 0x11e446e86ab1176 0x211c35482f908ea 0x19f434e86a7090e) (w 0x1a9421480190746 0x5342b280188a33 0xae42468956908f 0x17cc2fd845f08ea)) (q (w 0x23ac26489c907d6 0x1a9c30386ad06f6 0x15dc283867d0d3a 0xd7c35482f90956) (w 0x149c2b984c10746 0x1a942148519108e 0x13f41e988cc86bf 0x10a42b984c10cbe))) (q (q (w 0xcc44b684c30d5a 0x149c2b9835f0d56 0x14643528429108e 0xd7e35186b30d42) (w 0x27d228cc0690121 0x181e22984ef117a 0x236c2c082c30889 0xdec303465f8a7e)) (q (w 0x14fc2b284870d4a 0x641af83a3029a 0x19f627085808c0f 0x12742f846a7917a) (w 0x14fc2b286070d5a 0x641af83a3029a 0x17c6269898c829b 0x114c2f8814d0d45))))) (q (q (q (q (w 0x1a9430386ad0d4e 0x641d1835f0a7e 0x108c48d88da829b 0xe8c1af853f029a) (w 0x184c28f40198032 0x164a1afc457029b 0x33c12943a3813e 0x181e4f784748be3)) (q (w 0x184e22f85b70b21 0x21aa353c2b51275 0xb5a354c2eb0a8a 0xf0c17744ed89da) (w 0x1aae24e81928787 0x144428b823d0a79 0x1ab626d8580847b 0x262a423c45b0479))) (q (q (w 0xfbc4a148bb89ae 0x15ac1418032917b 0x23764ad82ee919b 0xf741ed801d05f9) (w 0x134c4ce899285fb 0x17762da85dc91eb 0x165a48dc2eb0889 0x5e423b493b840a)) (q (w 0x8e411244918922 0x17cc3078538844b 0x217e1aa885e9287 0x14e24adc26704a1) (w 0xedc4a14971935e 0x150428f497d848a 0x15e44be85729307 0x2636052858892fb)))) (q (q (q (w 0x134c4ce887b05dd 0x2626174898890f7 0x88a4c9c22f0551 0x127446642238b8a) (w 0x233610985168b8b 0x21324cac5f30c1d 0x1144c6499d84ce 0x26860d584b4931b)) (q (w 0x12d24f7c37108a9 0x9e42cb49f588ba 0x1154276855e93f7 0x27f61ce83dc89db) (w 0x157a4ffc39d07b5 0x6434f4a01859e 0x15ee2bd85648033 0x15fa2e1c5c3044d))) (q (q (w 0x158626f84fd0ac2 0x152a501c1d10b01 0x281e2b38a058792 0x11da504c48d0b2d) (w 0x43c20e4a0b88ae 0x283e24384f4941b 0x2d601780b50019 0x10ac36682c30cc1)) (q (w 0xee41204a118852 0x49c092819d069a 0x285608b800c9427 0xb5250bc1a303cd) (w 0x9fc3654a19855e 0x28760df82a89437 0x7ca50fc461097d 0x46450a4a218346))))))))) (q (q (q (q (q (q (q (q (w 0x288e1ff8450942b 0xb4a512c27f05a5 0x15da513c2790572 0x28a615c82d30486) (w 0x1342515c1fb0b21 0x10ac4bc4a2d8696 0xab413b82d2945f 0x1f6e1c687da9463)) (q (w 0x165a519c1fb02e1 0xeac2914a3584fa 0x28e60ac8640946f 0x28ee1e483bf0a3d) (w 0xa9a51ec07f03e9 0x14a42ac4a3f837e 0x11f427d81f49483 0x290e10581f289f7))) (q (q (w 0x7da522c3bf0755 0x14ea523c1f5038a 0xd5c19f49af935e 0x103a524c4bf0976) (w 0x2642206c40d05d6 0x8bc152440f932a 0x4d405581389323 0xa9c05b82a2932b)) (q (w 0x29360e685009497 0x1592401c10f1005 0x87428949cf939e 0x294626084b0949f) (w 0x1fca529c4c109e5 0x5cc0fb4a558416 0x29661a9839294af 0x149252dc0b30019)))) (q (q (q (w 0x6f44cd4a5d8462 0x29860c5826294bf 0x1212531c1cb09fd 0x5643254a658322) (w 0x29a60d381e494cf 0x29ae157814f05a9 0x12d2536c0bf0209 0x72c25c4a6f88ae)) (q (w 0xc8c2414a71897e 0x29d610081e494e7 0x29de0bf81771019 0x145253cc35d0889) (w 0x130425e4a7b843a 0x68c4334a7d8652 0x29fe10e825090cf 0x2032540c2011219))) (q (q (w 0xa52541c2e108d2 0x2a1e1288a8583ba 0xb6015802d0909 0x2a26003800b01c9) (w 0x20da3bdc3f50ef5 0x38c52d4a8b8346 0x1cd2546c26304be 0x148c39d4a8f82fa)) (q (w 0x85415982949523 0x2a4e06d800c8567 0x5cc4304a9581ae 0x2a664278564952f) (w 0x144a54dc4590e51 0x14fc0a64a9d88b2 0x136c1608580953f 0x147c05d82311543))))) (q (q (q (q (w 0x12fa551c53f0a42 0xdb21abc4bb06ae 0xdfc27a4aa585f2 0x2a3e54786be954f) (w 0x19b2554c35705dd 0x135c25d4aab8576 0xa9c02c833e955b 0xd5c25d81d5097e)) (q (w 0x2ec1188aaf8372 0x2992558c51f0a42 0x299619f80070606 0x13c2559c37b06d5) (w 0x164c2e04ab58402 0x1444a241ad835a 0xa9a2e0c1f303e2 0x292c2e049458242))) (q (q (w 0x2ae60d88ab7854e 0x160455dc3cd0a91 0x99255fc585157b 0x1532560c18901be) (w 0x32561c52111e6 0x7d40d98ac5810a 0xc0a563c20b03e2 0x7541514ac98632)) (q (w 0x11842424acb8976 0x2b3e05c8522959b 0xb0426d8abd13bd 0x2b461788484957b) (w 0x1522569c2c113c5 0x138452a48499092 0x2b5e26d84ba95ab 0x20f41534ad9836a)))) (q (q (q (w 0x21242a34adb8362 0xdf41c487088a8f 0x10a4215867a9093 0x2b7e3e586d695bb) (w 0x2b8639783ff0c95 0x2b8e36b842b0cc5 0x13fa572c42b0cc1 0x2140ca4ae789a6)) (q (w 0x1172574c1f303e2 0xda2575c5970bfa 0x20c0064aed8662 0x8d41524aef810a) (w 0x19ac21c873095e3 0x14fc2c04af395ba 0x42440b810095eb 0xccc195889c902f))) (q (q (w 0x2be64c4810495ef 0x2bee08f80d7028d 0x24ba57ec1bf1491 0x2bcc3ff492f8a4e) (w 0x2b3e56789908fff 0xd6c18f84f70721 0xa401781f489ef 0x97c580ca5b15ff)) (q (w 0xd642224b0384c6 0x2ab2582c3cd0bbe 0xc8c2524b07836a 0x2c2e2b385691613) (w 0x152c1e482eb11dd 0x4401c48ef9616 0x16640b840118626 0xe4a008c08d0022)))))) (q (q (q (q (q (w 0x7440f84b0d85da 0x12242784b0f8396 0x1192589c2011623 0xf40814b158a36) (w 0xc4c0098038962f 0xdf4046845506da 0x160458285848027 0xc4e24e84fe8073)) (q (w 0x7ca582c33106d5 0xcc420f4b1980de 0x2c761c782ee9637 0x161258fc1a70961) (w 0x12841774b218846 0x1a6e2ef869a9647 0x11ea486c1591219 0xfd43264b2588b2))) (q (q (w 0xfbc39e4b2787da 0x1922594cb270cb2 0x8da595c71307fe 0x1c7a28ec51d0176) (w 0x1d72596cb291656 0xfbc37e4b2f8662 0xc9c04a4b318c8e 0x1cdc1f78652812b)) (q (w 0x195c1f7873a9667 0x2cde02981f0966b 0x98c12f80b3046d 0x1eb60e087ac9673) (w 0x1fd259bcb3703e9 0x20c3f847f581c2 0xf8c2b58b2c8fe3 0xb6c17989b89677)))) (q (q (q (w 0x245c46349b988d6 0x210c27949178852 0xdec4758b3d8846 0x2d0626c8584967f) (w 0xb525a1c42b083d 0x2d1e1578b4582a6 0x2caa5a4c2ed0815 0xe344f94b27964e)) (q (w 0x2cae0da8a4293e7 0x212a541c16f1505 0x244de484b85be 0x250e2378942937b) (w 0x23120d6c16b0359 0xbe44dc4b4b82a6 0x255e23689569373 0x185a53bc16914ed))) (q (q (w 0x8bc567461788d6 0x297e0058a5e959f 0x26ea512c1591449 0xe5c4464b4d8312) (w 0x2d4626986c6969f 0x1dde3bb846111c1 0x60a470c45908ed 0xdf431c401f803e)) (q (w 0xdf43334b538e1e 0x72c0f84b558c36 0x2d6617c847896af 0xcfa5adc48712bd) (w 0x2d241c94b5d86a6 0x8dc00481929693 0x1c3c17c875496bf 0x71c3da8a5496c3))))) (q (q (q (q (w 0x10442274b6383aa 0x62c5854b6587b6 0x2da605c852496cf 0x2dae070822d04c9) (w 0x17025b3cb6704c5 0xc642544b6d80ae 0x15c0a34b6f8902 0x5325b8c08303e6)) (q (w 0x7143e84b739106 0x2446488849896eb 0x2a345bbc1890019 0x18ac1bf870096f3) (w 0x2b26564848496f7 0x2df639189fd0e25 0x14a43904b7f8e76 0x6fc55b4b818e3a))) (q (q (w 0x2e160da81f09707 0x16125c3c3270081 0xe742884b8989c2 0x13842a3867c9717) (w 0x2e3e0e582a2971b 0x2e4633c842f0e5d 0x156a2e5c5b30b95 0xafc1534b938912)) (q (w 0x2e5e10681f2972b 0x8ac4d5802f04c1 0x2e6649d85d89357 0x2e6e2a283c70ad1) (w 0xa6015802904c5 0xc7618f831d0ad5 0x20f25cec22b0a95 0x14615182a900a2)))) (q (q (q (w 0x12ea5cfc1cd166d 0x24bc2bb4ba183a2 0x15aa5d1c41d125f 0x8741294ba5940a) (w 0x2ea60d88a4a974f 0x2eae382817d0d71 0x159a5d6c49d0065 0x26043694baf8a7e)) (q (w 0x126a5d8c6db0daa 0xcc4391494f929e 0x5f453f4bb38e02 0x340ca8b36976b) (w 0x5cc0d181f0976f 0x2eee2b184fe9773 0x288e39d8a230cad 0x2b5a5dec08503ed))) (q (q (w 0x80416a4bbf8372 0x2f0e10d82569783 0x90c0b84bc5813e 0x110a5e3c46f0332) (w 0x2f26099812f00d6 0x57c5e5ca6b0cd9 0x29ee1ce8a7a979b 0xfa5e7c527137d)) (q (w 0x1d32047c321011e 0xdb41b582f90662 0x2f4e3d3875c97a3 0x7c25eac00b0461) (w 0x1fd45bc4bd784b2 0x2cdc54647f18fe2 0x2f6e0408b9697b3 0x25a5eec18b161d))))))) (q (q (q (q (q (q (w 0x4d25efc1d703a2 0x36c0a34be18846 0x14a429a861297c7 0x289c0b846138aee) (w 0x184c21a84490be6 0x17ca309c3fb07ee 0xae42cb4be58862 0x2fa608c800c97cf)) (q (w 0x2fae1fb83fb0be5 0x18425f6c1d5156d 0xfdc122853b1276 0x2fbe169855f0ab6) (w 0x13bc22a84c517d5 0x2fc6225885a97d7 0x2fce42e82b112ca 0x2fd621a84310bb1))) (q (q (w 0x2f925fbc3fb0675 0x37c1314be5886a 0x141c59c4bf9831e 0x14a429a8aea97f7) (w 0x2ff63db82d295d7 0x2dba5ffc30f0ab1 0x5c0c34c018316 0x28d20c3c1e503ce)) (q (w 0x80416a8793055a 0x9cc1358596946b 0x1460de805084d7 0x212a0dec11b054d) (w 0x16ec0c3484b814e 0xeec3bc4c038b22 0xfdc2dd8451030e 0x69c51a85d90b22)))) (q (q (q (w 0x61e3c9827d04f2 0x293e38e8b81149d 0x2982602c10d114d 0x7c23b4c0781ba) (w 0x61200fc48911be 0xab400d85910b76 0x87412982d314fe 0x302e0e081f29813)) (q (w 0x2b22606c42908a5 0x15542284c0f805a 0x2fdc2cb8bf50aab 0xb4a513ca2705a6) (w 0x12742b345558aaa 0x13362d884cc9823 0x2a9a403c487100d 0x1eb405a4c13840e))) (q (q (w 0x20423181f5028e 0x130431385210a46 0x5240ad810d0a4e 0xb4c5d185770af2) (w 0x1c4438981f90852 0x2d636982b10f4e 0x121c4458361089d 0x159c22b839507c6)) (q (w 0x149c29085230ad2 0x1bf438984290aee 0x2d413387b70e22 0x2d636982b10e2e) (w 0xd8606b8117028d 0x305629288f30755 0x24be214892f1115 0x305423087190662))))) (q (q (q (q (w 0x189c334808106c2 0x56c0a98649182f 0xac4169814902b2 0x306638887130dfa) (w 0x24de49b89b70e35 0x305a60dc4290562 0x306c0a4815b02a6 0x30643db826f0c92)) (q (w 0x2d438886fd0e26 0x2d636982b10d76 0x7ca60bc37d08a5 0x242c4b281a303f2) (w 0x114c1be86269833 0x1c4c0408429183b 0x87460c86fd0e22 0x307e36986bb0e3a))) (q (q (w 0x51c0fb80db0329 0x56c32486270102 0x1c4c08681a302b2 0x87415882971216) (w 0x307c0a486d30d76 0x5cc12b4c1f8e3a 0x30860a381f7018e 0x5240ad86270102)) (q (w 0x10a440f871f1836 0x1c44389810d0346 0x307c14b890b0dfa 0x1aec05a871d043a) (w 0x15da05ac6d30562 0xef44a14c1b979e 0x4942bb834b061a 0x10e4228857908a6)))) (q (q (q (w 0x1c4c5968454877b 0x307e1c48c0c9287 0xe3c4e6891f05dd 0xef2611c89b071a) (w 0xedc20043bd9452 0x231c1b58577061a 0x1c4403783310852 0x17bc0d78c190dfa)) (q (w 0x9a42c881710b7e 0x12c169827104da 0x1a1c38a82971216 0x39c158821303b6) (w 0x9bc45945ef8d76 0xac435d85ef0c92 0x17be36980b50e26 0x242c08681a31841))) (q (q (w 0x189c04082b1052e 0x84c35d86d302b6 0x1c4c2f78149016a 0x16144a385de816b) (w 0x149c40845ef89c2 0xc9c19085029833 0x30962158a0c9843 0x16421d9c3b30a79)) (q (w 0xf8c4404c278b76 0x109c2294c298c4e 0x2b40eb81369857 0x146c28e8a5d016e) (w 0x8ce11985830b0a 0x147629f82c50b05 0x2d439082d30f6e 0x1b4c35d821d0e3a)))))) (q (q (q (q (q (w 0x95c00e836e985b 0x1bf403781730662 0x16240d781f303e2 0x9a40d185910b7e) (w 0x444169829504da 0x1c4449a82970226 0x1b4c34387150dd2 0x6be61681db0d76)) (q (w 0xa5a2dfc15b0e25 0x8243134c2d821a 0x51a618c5bf185f 0x25cc12a4c33818e) (w 0x68c28e87b70532 0x5240fa817303e6 0x30c42df86270102 0x1aec05a8721035e))) (q (q (w 0x68c14a4c358da6 0x1c7410e81f3186f 0x189c0408c31186a 0x1aec36981af0b7e) (w 0x30d60e88584835f 0x1764615c3731855 0xfdc2ad819f0b2e 0x1edc414855d07f6)) (q (w 0x1c54374851d0e3e 0x1b4c15686bb0d0e 0x160c29387130e22 0x1c8437e81af0556) (w 0xb24604451d816a 0xda4279819f08e6 0x26dc1bd88b90822 0x138428985150e36)))) (q (q (q (w 0x130428e871d043a 0x160c2c287130a4e 0x1a1c38a87110dfa 0x2d439081db0d76) (w 0x11ce36981af0556 0x4e228ec1130535 0x29fc38e4c098796 0x16140e581f29873)) (q (w 0x20461880b50e42 0xaac23985bf0c4e 0x286433441af835e 0x28660a9871288e7) (w 0x2ee653f8bb90529 0x2ff2618c53f0b05 0x236a61dc153055e 0x20fc38e4c3d83aa))) (q (q (w 0x1aec61d8c3d187f 0x19a415780b50e42 0x1c4c36981af10fa 0x31046188c3e9883) (w 0xabc43e87131876 0x1aec36981af0cd2 0xb5a0d7c0b50e42 0x30be0fc8c2f0b7e)) (q (w 0x1e9420f82930965 0x2d5c38c81730662 0x1b4c4a384c109a6 0x4b46198254987f) (w 0xf40fa809102e6 0x57c2df86270102 0x23ac1bd8b2d08a6 0x177c6178c3f0e36))))) (q (q (q (q (w 0x30be38f87130846 0x1edc6178c3b0cd1 0x6bc05a87210d76 0x1b4c38887130dfa) (w 0x189c2df8452985f 0x82c38d837b0412 0x15ec4a34c3b8846 0x146261fc4a30ff2)) (q (w 0x189c3248081007a 0x114c0a485bf02b2 0x177c61f871b06f6 0xd3430a4c418846) (w 0x114413682690772 0xb4c092812708a6 0x19a443e82af02a6 0x1c4c6178c3b1882))) (q (q (w 0x1ba40d784230dfa 0x1aec36986870e2a 0x1bf205ac0b50e42 0x10ac22941278662) (w 0x15ac1e488a4835f 0x1c5c38d87d91822 0xee61008964869b 0x1f4455884c10b15)) (q (w 0x11ec0d3845e8b17 0x35400a801d03d6 0x86c51585b70b42 0x94412a8a7f042a) (w 0xe34480461582fa 0x10a42bc84c10a02 0x2222617c4610e22 0x30bc38e8a4f0c26)))) (q (q (q (w 0x1a1c38a86e90956 0x1e9c0fc87130562 0x1c42309c7170e42 0x16dc22e86fd1142) (w 0x242c159821d1456 0x7ec3098719034e 0x22cc30a81ff0c4e 0x1c5434382b10e26)) (q (w 0x1c843d382010e36 0x2d4350871f0f6e 0x126a309c6d30d76 0x1c4423b88c70622) (w 0x293e2a7850708be 0x11e41b683770935 0x2f140ef80d5003a 0x87441f890b04ae))) (q (q (w 0x16843018a4f0e3a 0x9bc51585970b6e 0x259416981fb04d2 0x153c15886870e2a) (w 0x44414b45a182fa 0x16442c487110436 0x9b413481a500ea 0x1ba43d381e503d2)) (q (w 0x5f415886870e2a 0x293c1678614949f 0x293e343871502b2 0x293c4b282010b41) (w 0x168638b84ab0dfa 0x1142c480750df9 0xa640f5821b1456 0x69c0f2890b0566)))))))) (q (q (q (q (q (q (q (w 0x1c5437485a10e32 0x1c5c0be82b10d0e 0x11ec185849a8b43 0x2f1414b4a4f88ee) (w 0x99c1a64bc58436 0x259416981f90402 0x23fa1a6c7210562 0x15ac4e684d5071a)) (q (w 0x30be238871b0fb2 0xc2c22784290671 0x165c48883e30bc6 0x13cc24384c90ad6) (w 0x9a4617837b09ea 0x1c543d3826704da 0x12ac238854f0d0e 0x30ee26b83128617))) (q (q (w 0xc2c0fc82010e36 0x189c0ac86490dfa 0x1684238834d02b6 0x9240f2430b8e42) (w 0x2c7a1a6c90b0f4e 0x16dc189845d0982 0x7e41008a2b0e36 0x242c159821d069a)) (q (w 0x1c541858719034e 0x1c842d084710d0e 0x1aec36987130c26 0xbba185c0b50d42) (w 0x168628087f906ba 0x9422c5c4610b15 0x15d2309c27302ea 0x113a4bdcb1f12f6)))) (q (q (q (w 0x1bc0a34c4187f6 0x31160d382949887 0x7a412b806f1865 0x311e26083129867) (w 0x1edc512861505a1 0x1c4c34387150e3e 0x22cc30a4c498d76 0x84c6224c4b85a2)) (q (w 0x313655187cf0e32 0x159c243847708ae 0x313e35d817d0a7e 0x8042438ae70e35) (w 0x740f4847903f2 0x6940b88593002a 0x311414a82570e32 0x9a4627871d043a))) (q (q (w 0x2f14625826704da 0x1c4c34387150dd2 0x1b4c62486bb02fa 0x312618580b50d42) (w 0x69c38c84d30fa1 0x35400a81eb0346 0x85438d81710b4e 0x1e9412a820103f6)) (q (w 0x1c545e28a2505a2 0x1a8435d86d30d0e 0x30e4389830b016a 0x1c425e2c6bb0da6) (w 0xa644058c398226 0x1ba416881dd052a 0x5ec36986870e2a 0x2d435086bb02ea))))) (q (q (q (q (w 0x313e0ee82d09897 0x1edc38b8c4b1789 0x1c6a5e2cc490e3e 0x13040fc82010626) (w 0x1c640d384b103ca 0x3136626845708c2 0x1c5a628c4df05dd 0x13643e84c4d989a)) (q (w 0x31140d189cd0e32 0x92414a87c30c92 0x1aec625826704de 0x1a841858717189a) (w 0x145a625c6d3016a 0x116c1d9c5130766 0x16442cb85b70c22 0x942626c26d04d2))) (q (q (w 0x311414a8c4d189e 0x1c54625871d043a 0x1a8435d86d30d0e 0x153c185856d016a) (w 0x313e2308aa29897 0x2f166248c4b1789 0x205446783bb0a75 0x165c308861507fe)) (q (w 0x29fc14681e503f6 0x1856156817d0f4a 0x7ec40580730df9 0xa340f581e5002a) (w 0x1c5437487a504aa 0x306424048158d0e 0x1e7260cc4610a42 0xd1c02484d10402)))) (q (q (q (w 0x306438c84b50962 0x1ba4109828d1016 0x1a1c38a85970c12 0x177c1194c49855a) (w 0xaac2308c190632 0x1b4c5e282af0cd2 0x8ce18587b70e3e 0x12d414d804d0745)) (q (w 0x94c1198719034e 0x16442db845d1892 0x5cc0bd817502e2 0x1c5c1568507102a) (w 0x2f1438f87b70c2a 0x1a84185856d0e26 0x1a1c36986bb016a 0x1472119c6e90e2a))) (q (q (w 0x28c1d28593034a 0x17a428985170a56 0x2a0451684b28747 0x39c0ac804d1286) (w 0xa6c04f80d50b26 0x18241d1845b034e 0x16442cb85a70b6e 0x29fc309817b02e2)) (q (w 0x8cc38e821d04a6 0x1a1c38a86e90c2a 0x15b405a86a10d76 0x2f1415687130616) (w 0x3563db871f0da6 0x8044e6890d0c91 0x134c243871b0aca 0x53422b846308ee)))))) (q (q (q (q (q (w 0x2bd4618843f0882 0x5f423887130a7e 0x1c441dd841c8467 0x164c05185150a7a) (w 0x18440d28291002a 0x5c42cb81e503d2 0x29fc12b826d0592 0x5f4119871d043a)) (q (w 0x15b434387150dd2 0xabc33482ad0556 0x2c7c38c40158a9e 0x10fc0a6845708c2) (w 0x14fc57a8c310982 0x29a462640a38e2e 0x8ce10e82510592 0x30e42c981110e21))) (q (q (w 0xecc22d81a70536 0x16442cb85b70c22 0x8cc0bd817502e2 0x54051871d043a) (w 0x15b434387150dd2 0xabc33482ad0556 0x1b4c5e280d50a9e 0xc2c05a86a10d76)) (q (w 0x2d64478844802b 0xbac176888311b9 0x8ce05d823081ab 0x1262185c5430b05) (w 0x134c28043a3861e 0x12661e385a0874b 0xd843d68b7703e9 0x189c33484c10102)))) (q (q (q (w 0x5242df81530af2 0x19243d3855503f2 0x1c4c36982b1144a 0x2bbc510451d802a) (w 0x7e4109822d1216 0x1c6419887a7125e 0x5436982b10a3a 0x1c4438984290dfa)) (q (w 0x11c4481451d8e3e 0xfec2f983470fe6 0x14042e88371089e 0x14d42608a2b1466) (w 0x15dc2bc871b0a66 0x1ba43d381f90402 0xac438f86870e2a 0x1f400645a18e26))) (q (q (w 0x18560a388af0b4f 0x1bf438884290b41 0x1c84389851d0d42 0x10a440f451d8da6) (w 0x1c422d0c71d0e22 0x14742d048158852 0x1b4c39082b10e26 0x1184564451d8e3e)) (q (w 0x189c6168614911f 0x10a42aa814902b6 0x37413082130e22 0xac438980151266) (w 0x192413386d30e42 0x168438f851d04fe 0x1c8415887130e3e 0x17b4200451d8da6))))) (q (q (q (q (w 0x74425e44018b6a 0x138c4e345a1838a 0x2c722dac5010a06 0x250e2da85ed871a) (w 0x26d428084c10af1 0x1c44214896503f2 0x1b4c39082b10e26 0xa540528224938f)) (q (w 0xf2c4a142258532 0xec0848101041e 0x24cc30a8119001a 0x1924313828301ba) (w 0x54c0ac815b0cd2 0x147438989c70292 0x6cc0f949c7802a 0x7e44998b7915de))) (q (q (w 0xac4169896504ce 0x289639080150da6 0x1b4c51283b90d41 0x271e4e3871b0e42) (w 0x30b2512c11916f1 0x24cc13086150426 0x1924313828301ba 0x271c0a4815902b6)) (q (w 0x1b4c39082b10e26 0x270a4e3c0150a3a 0x296425e48ed91da 0x135c5ed8501128e) (w 0x1a404b4a2d836a 0x2cdc5804a698412 0x2c060c58a6104be 0x1c4421482b111d9)))) (q (q (q (w 0x1b4c28e87210e26 0xd845128146963b 0x15e2512c0dd0102 0x119448581a31046) (w 0x205436982b1185e 0x37413082130e26 0x1c62411c0150506 0x1b4c1588823188a)) (q (w 0xa0c06e82610426 0x1bc34c4823802a 0xdec60d844e8d33 0x289435088230562) (w 0x189c14188150dfa 0x5640ad86690c92 0x271c58e814902a6 0x5436987210a3a))) (q (q (w 0x27bc44f451d8e26 0x1c7c3248b2d1047 0x116428b49c78e26 0x2c764a38038944b) (w 0x13845b18bc58a02 0x1c6c28e820b002a 0x1a6c2fc866896c7 0x138427f89470ac6)) (q (w 0x306636982670416 0xeaa60dc20b0e35 0x1f0c28f8a3b045a 0x22d2616c53f0a42) (w 0x11640b9847709c2 0x118c616871d1672 0x1c6400a8b010e2e 0x82c5164c1b9836))))))) (q (q (q (q (q (q (w 0x2d8c60c8c1b145b 0x25ba5b1c51d0e36 0x2fbc16b4c1984ce 0x10941fd88f897df) (w 0x1ba438b845308aa 0x1e8247cc71f0e2a 0x7d40408627040e 0x1c441bd88f90316)) (q (w 0x542b687130dfa 0x306e38f8c190956 0x99456080d90019 0xa240e385810a36) (w 0x7c45ab8b6f08ce 0x36600a818b166e 0x8141568c27003d 0x2fbc16b82d308b2))) (q (q (w 0x1a1c38a87170912 0x1b4c38f8015048e 0x7c60c80d8803f 0x1c4c1338c1b0e32) (w 0x2d8c274851d0ada 0x9f43c540d98d42 0xab416b8b110702 0x23e23c5c2d50f42)) (q (w 0x12ac37e871106f6 0x2cde1bd86fc91f3 0x2c040fc87130f42 0x54350871311f2) (w 0x2faa47cc56d0e3e 0x1c543748171166e 0x9e413e84890d0e 0x1c4c38b801f0e26)))) (q (q (q (w 0x280a00fc71f0ada 0x146c0fc82d50556 0x2c0412f8c0108ce 0x7c00a818b09d2) (w 0x147406c88f90e32 0xcfa00fc6a116c6 0x236c0e683550f5a 0x136c0da84bd15ea)) (q (w 0x62c4b781f081b3 0x6d425d80d908ca 0x23e600a826709b6 0xaac59b8b3d08a5) (w 0x2eba59bc1f905aa 0x177a584c7c31612 0x1f0c5d78c310646 0x2fbe0da81f297d7))) (q (q (w 0x209c58181ef15ad 0x2c242324ad797de 0x542748b3715ae 0x177c2224ad791f2) (w 0x62c06c8b389607 0x5438988f915ae 0x1f3c3d78bd681b3 0x1e642c248f98a7e)) (q (w 0x12c426084eb15af 0xaac30883b3051a 0xb5c1698a311276 0x1c5447c871d08b2) (w 0x19242a7856d0d0e 0x99c00a896f0506 0x1c6438b84630da6 0x2bd42338c0e91f3))))) (q (q (q (q (w 0x7d40f88b57038e 0x99c47c818b12de 0xe044ed48f9802a 0xf8c2cb845508a2) (w 0x144c288856b0432 0x149c243848b091a 0x2ce40b98b0b08ee 0x13a434387150dd2)) (q (w 0x1b4c38b871d002a 0x1c5c584871d08b2 0x30a24edc4e90e26 0x2c0459c87c30412) (w 0x1c6447c89db0316 0x1a845b1801f01b2 0x7e28e8713002a 0x3662698c190fe5))) (q (q (w 0x134c5ba81cd1719 0x276e211883291f3 0xe4584c2ab05a5 0x36447c83a5128e) (w 0x1c5a06cc26709a6 0x1e2e34387150f16 0x99c06c87930e35 0x19f428d88d681b3)) (q (w 0x76c0e281cd105a 0x1fcc00a801f0a3a 0x7c28e84d301b2 0x20b40e38b8c966f) (w 0x2cde28e8b3708ca 0x2112239c5df08e5 0x71c01c4b63871e 0x2dd43e883a5128e)))) (q (q (q (w 0x11f459c4b7589a6 0x251c01c81c7105a 0x2dd447c83a515ce 0x36400a84d3166e) (w 0x13d206cc51d003e 0x1e2c36948f986f6 0x12ac38f856d0e26 0x36438d82010a3a)) (q (w 0x68c0f2478b803e 0x136c5b787d102e6 0x2cde38d820108c2 0xfdc28883b108a1) (w 0x17f42ec845b0a56 0x1e8451a8381070a 0x1e2c2388b370e3a 0x12ac06c871b0402))) (q (q (w 0x1b4c34387150dd2 0x1c7c00f851d0e26 0x189c03886fc81b3 0x7e4107879d0763) (w 0x1e2e36984e10fe6 0x61a4c3c98709a1 0x8043d08381070a 0x1ba43c581878e36)) (q (w 0x5412386870e2a 0x1c64369871f0e26 0x12d41a384d08f17 0x9f460147a1963e) (w 0x1c5416a82ad05ae 0x1c7c00a82470d0e 0x28d623886d3034e 0x127e24f838f0a05)))))) (q (q (q (w 0x1c4443e84231635 0x1bf417785430afe 0x140401c838d058a 0x2cde24f86d309c2) (w 0xa6443ec87d0da5 0x2dd636982ab058a 0x1a42ef81650269 0x69c14c810d10fa)) (q (w 0x152243ec49f0da6 0x1a434d813907a2 0x19a42ef816509c2 0x271c5ba887d055e) (w 0x7fc313849f166e 0x1c640d38a3503f2 0x1c640c3878b0da6 0x1c54374871f01b2))) (w 0x5412386d30d0e 0x36600f851d0e26 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(8,1115158413742489773172661959484610057188024334),(9,5354796319609718360676985978626062),(10,12483739734),(12,1425454),(15,102260353122336),(20,101167351849095),(22,127008760782983),(25,1044962122311057582),(28,1139540462124204220),(39,6494024117452704669832),(40,102816284008587),(71,114908562792582),(74,70427603743407104456769676),(81,5132066197312616961117213856063535),(84,65289816507427531120648328),(88,101167351947411),(90,1085497268072161446),(106,1139547611231699157),(108,136351924797472),(147,58829979697227),(166,134156727894228),(184,1819509228529057826),(193,10846928735012546469894),(194,10847144907794660253702),(205,891353100192596835057327996998),(214,19949416053143155257720838),(215,436899197002973213),(221,463919145969901590),(222,103366643761309),(254,544997684566941737),(273,14757656497436332810258),(274,282280554316432100969234645032),(275,11289920815357093109778),(281,116010960470195),(286,112434676557185976996888658),(288,2028448957264014187374390848798741),(309,15089981642828732096546),(345,562982392705753130),(371,14794739153262386675778),(382,98531217830747915955060808),(383,12027736550504451858438),(389,1139544311153205436),(393,1121528814205984944),(396,127008761258150),(398,136903225057464),(402,119306676412550),(411,12175328513094859710474),(412,99740291233318485568880710),(413,436897547668758560),(422,4611951761045194137642),(427,129207784546474),(431,134156727779427),(432,720662262310920334),(465,13282196222757367849000),(466,1139543212648169648),(467,836885249695074570996701364298),(468,102158438020457321854566470),(472,79170608947215),(473,112434676557185976996626482),(476,563012079788089376),(478,20771621605571397517263396546982158362),(481,134704336044232),(512,2434136767347830231678982132613144),(518,16644776088),(519,20605488388510002600252167781001789506),(542,2515266406971510306941989988876316),(557,194620672491619),(558,194621209362531),(559,194621209395299),(569,76472712452273083355889696),(584,544992186337779753),(587,13282160193960348811304),(588,1085489020795486384),(589,13282196226605859799080),(591,1085494517279621265),(595,9150670557827942711496),(613,1639378441600868458),(614,277331515939669825596508405794),(615,307042076882518961542083969090),(616,1639378441600868428),(630,4464621025927824343072),(635,15906709713),(636,2332724719933924086383570313297926),(637,72846377854976078946623630),(644,132506990485703),(652,6493974576207536177288),(654,16912957526),(667,13724936103172250681428),(668,13724918087124272185396),(669,13724936101522781667380),(670,13724936103172250435636),(675,1117027414004564156),(682,4612231007314788188192),(688,76473745654662473696542925),(701,9335174027911947329752),(708,14351864145614343323654),(709,73450914551734946742902844),(710,14499438098204019736582),(711,14647012050793696149510),(712,1747451634491129890),(713,14942159955973048975366),(714,15089733908562725388294),(715,1842027226665910306),(716,3318025),(717,3350793),(719,3186959),(720,15772238001),(723,80274080784522),(725,3350811),(726,3318049),(727,1769969632627982370),(728,1787984031137464354),(729,1805998429646946338),(730,1121528812595183792),(731,3187043),(732,846779546028261515),(733,3186983),(734,3350823),(735,5771632657),(736,792729753094414482),(737,14352080331592878678034),(738,75264524642109967362801817),(739,11326598117525976858630),(741,1427696060947824674),(742,1090000867430719627),(743,2028448957264014187361744988487686),(744,3187015),(745,14647165200672710262850),(746,3252579),(747,277331515939669829996165791810),(748,15052993570294320398402),(749,3285347),(750,12064621030353373036610),(751,139103053611165),(752,3187019),(755,3187027),(756,3318099),(758,132505379938449),(759,1139543209493790877),(760,391843957598208019),(761,14942313105852063088706),(762,3948067152569081397327),(763,562999985160208413),(764,32439351377949),(771,8707921660860506628166),(773,1085489020191482032),(777,544965794837422121),(778,5903651742052378624145),(779,299613227610234533880162320418),(815,76473745663678468708729019),(830,139104597450940),(844,87970996772879),(845,1139544861982654621),(851,563013181447299101),(852,9335174029561080512725),(853,9187564044322335940742),(854,139104597401788),(856,51132592922694),(949,124802355322930),(950,508960089509019718),(951,1117024657036886086),(952,14832836817),(953,1117019159009239136),(954,846779546229465235),(955,1094503917638443208),(956,544999334170386520),(957,66528238821401),(958,8855473062466563088465),(959,6936818046562217615494),(960,247613398103517356856889901090),(961,66528238829623),(962,119311240405195),(963,544997684231667760),(964,1058448728514674830),(966,463901001410535466),(967,828762948495417479),(968,1094478076094898346),(969,62126165450784),(970,1080949679992873053),(971,1080949679992578107),(972,121502545084448),(973,6752310054181652938822),(974,481917598943272974),(975,544988887064903712),(976,901257829432717505182076100650),(977,1094477525801844870),(978,66524144877606),(979,68723436617776),(980,109962371203209),(981,8560077448862814265434),(982,1062978716488294539),(983,16980541611),(984,1139543212648366288),(985,1139547611231568050),(986,1040432131049119914),(987,136351656362041),(988,1040432131183337622),(989,136351656386614),(990,136351656443961),(991,1121496924475826326),(992,14315123807345938333762),(993,1139547611231617208),(994,103366643826827),(995,136347227299896),(996,102814740201606),(997,12550627462),(998,1062978718233223343),(999,1139547611231699122),(1000,1094504467595583658),(1001,9298280537558256320614),(1002,517964540790104090),(1003,1139547611231748312),(1004,1121524407836917846),(1005,1139543210634641553),(1006,1044962120432017583),(1007,1040432130981970062),(1008,1035891143059628115),(1009,1089997560506671187),(1010,138548934582331),(1011,68722698223645),(1012,1089973374874959933),(1013,544997684231585830),(1014,14832328853),(1015,1053905541636317280),(1016,842274297670402223),(1017,1117025214578606256),(1018,102816686727315),(1019,842274297670213779),(1020,132505715417264),(1021,1035943925054292115),(1022,1012659133566734209357168435218),(1023,16912711773),(1024,15772238013),(1025,4612167953619255418909),(1026,30789479956497),(1027,132502963200105),(1028,103366642786347),(1029,2028404386284037923460473700827142),(1030,247607957051741242705001398278),(1031,2170465435547780508135207559380998),(1032,128101225758776),(1033,544998782736703544),(1034,68725987057750),(1035,55616491363022193669849224),(1036,136349642858551),(1037,9150422825756194070571),(1038,132505110683753),(1039,563016481593065532),(1040,463924642386993199),(1041,8891875632415135498265),(1042,1085497266260017296),(1043,129207784038539),(1044,66524144861216),(1045,544997684231733304),(1046,1139543212648317098),(1047,131947838185489),(1048,139102985822269),(1049,1139544862318485724),(1050,136345482108983),(1051,78618302996522),(1052,139102986403957),(1053,139100838338653),(1054,12685009038),(1055,517946946456313882),(1056,486447588594638895),(1057,139102986403949),(1058,1085497268072218825),(1059,7545932871587363591546438876299346),(1060,131947905556497),(1061,282280555275775397087943393307),(1062,134698295296056),(1063,128100017651782),(1064,128101225529400),(1065,8892267489015641079864),(1066,131953073455153),(1067,131951059410991),(1068,91812979466262),(1069,563012083009683516),(1070,563012083009585200),(1071,121510599155912),(1072,100616455241779),(1073,9298280542513307254996),(1074,4612231017210057261081),(1075,102814672379947),(1076,136903694680169),(1077,9187577558973267247304),(1078,129204361674891),(1079,12550815898),(1080,134156727500899),(1081,1094477526070509718),(1082,136905573728361),(1083,1094477526070542490),(1084,139104060407869),(1085,1139543212648243404),(1087,14564253830),(1088,508960090112655377),(1089,133605831188693),(1090,1002761658545695085601533558850),(1091,1094498968359362743),(1092,563016481593032760),(1093,563003285842837578),(1094,2028466290842674116885172300431366),(1095,1094503917570801798),(1096,16980541660),(1097,68723235094557),(1098,4243192534800615694363),(1099,100063276326966),(1100,563012083009732682),(1101,1121528813870252208),(1102,2028466291749516060052333485178886),(1103,8892267458776856264729),(1104,481939042305957930),(1105,1040427732666998930),(1106,1085495068109471920),(1107,563003285842771994),(1108,563009333223628833),(1109,98410049232918),(1110,693638465322098830),(1111,693638465322098827),(1112,9187577559523492823249),(1113,53330340937753),(1114,132506990280809),(1115,1121530463808970968),(1116,508966138500882511),(1117,132506923434129),(1118,436896998114123801),(1119,1139540461520126109),(1120,8117414171977224265876),(1121,121502545149984),(1122,563003285641101341),(1123,563003285842886688),(1124,1010189298781407367250928271426),(1125,8966176068551625236614),(1126,98414009008210),(1127,53332488683545),(1128,436899746759024689),(1129,508966138030972976),(1130,414381198463688733),(1131,1035929081647349934),(1132,463919145969926223),(1133,1139547611231781084),(1134,1139547609688015048),(1135,544997684231815238),(1136,517972787999858726),(1137,127558852821192),(1138,127007015641187),(1139,129758144053323),(1140,914281307998478365),(1141,508960090381549647),(1142,9187041551993266470944),(1143,9298280542513844240568),(1144,132506990739537),(1145,133605831123122),(1146,1139547061341741273),(1147,4169428084752130891850),(1148,508963939007717424),(1149,1085497266327126161),(1150,4612194984016132972623),(1151,1121528814205984976),(1152,129758144512204),(1153,98531217821736868208263240),(1154,130307362480202),(1155,129758143471691),(1156,9335147008513407770828),(1157,68723436568618),(1158,53330005327897),(1159,101167352135815),(1160,297137347494842340577020018722),(1161,116560246309013),(1162,62129655382033),(1163,4612231017760484450392),(1164,16175136976),(1165,121509726724252),(1166,103366643826845),(1167,9187573055923462799573),(1168,110016824881923523581935690),(1169,100615448510598),(1170,12282159242),(1171,20106865608529699711243525526577807394),(1172,134156726853715),(1173,139104060407965),(1174,15089909585234358575138),(1175,73448811145482248806547516),(1176,85218258731082),(1177,133603012305043),(1178,11878760480),(1179,616563958609284850484276330528),(1180,132506721845329),(1181,15089945614031377539106),(1182,98414076256338),(1183,66498779238544706291056793),(1184,12683968544),(1185,1121528812594921617),(1186,103366643761291),(1187,132506990485680),(1188,126455515504783),(1189,16617195862012337906097615151594356742),(1190,2028466291749552967052931537059858),(1191,2434166482744992868098160277864488),(1192,1139543212648317132),(1193,14462751814677760114728),(1194,277330306866276256178634031138),(1195,2535581007851665260734022372622370),(1196,563012083009781840),(1197,101708516966438),(1198,1121528813870399688),(1199,132506923630768),(1200,136903694680181),(1201,9187451394952519974969),(1202,68723436552224),(1203,468430992672743503),(1204,103366643630131),(1205,4280162584141565976599),(1206,481935743771099215),(1207,11878727712),(1208,297140974715023048830643142690),(1209,87970459901975),(1210,136128068501605072126751667837006543773702),(1211,1062978719844114637),(1212,53332488683549),(1213,601692660903840130614291816495),(1214,20771621605574722358532351492748804162),(1215,396364601266618375),(1216,4243215057748501389391),(1217,1121529913046376658),(1218,563013732679901276),(1219,307042983687564127608225726498),(1220,16644776141),(1221,132506990542993),(1222,117570471157442691406618630),(1223,1094504467595583690),(1224,1094478076094660755),(1225,1094477525197996179),(1226,8117414157133615882380),(1227,1094504467595583709),(1228,9335147005764091478195),(1229,8929066404872709161106),(1230,134702590533720),(1231,1058449279075721355),(1232,481939041164943371),(1233,3283912303922983329866),(1234,129205234262170),(1235,124802355322962),(1236,16617195862012337906097615703833329682),(1237,1094477526137757831),(1238,9335043359741414146080),(1239,307044495029306091029836136482),(1240,13282196222757367775281),(1241,12415631392),(1242,114905475416096),(1243,508960090381475872),(1244,297137346941367964621597106216),(1245,8929061901822569136274),(1246,1089998115900416135),(1247,136905573728345),(1248,136905572950073),(1249,9187577480348923559968),(1250,12415533088),(1252,563003285574426704),(1253,127558852821209),(1254,136903761952921),(1255,9298280542513307295960),(1256,9298280542513911234761),(1257,132506990739645),(1258,139103993299146),(1259,68723436617760),(1260,132506990280785),(1261,1139544862318485597),(1262,139104060407995),(1263,139103993299131),(1264,8929070911221921112234),(1265,1089974476467519658),(1266,842273746773524627),(1267,129205234262194),(1268,129758144053347),(1269,139103993299101),(1270,1094503914685292727),(1271,114905475383328),(1272,1085497268139327633),(1273,132506722082961),(1274,13060808273374600577066),(1275,1121530462130856089),(1276,1094478076094898330),(1277,15089981642828731973666),(1278,517963990832963606),(1279,517963990832963654),(1280,544992735422455841),(1281,139104597016753),(1282,138554908754137),(1283,9298280542513307263160),(1284,123616834492691083906416674),(1285,124801549918246),(1286,414381199000559645),(1287,128100688592944),(1288,57128644878783260614418486),(1289,9135411188751258165245873797788206449078548275226),(1290,10537361542),(1291,94011465785358),(1292,5771632669),(1293,1116992766971658265),(1294,1058448728716075162),(1295,1094503917571096746),(1296,96768768458795),(1297,8928908745346887942176),(1298,517972787932577842),(1299,20771641853318679589327826881146535968),(1300,68725651185696),(1301,14315123789751940145186),(1302,16175161519),(1303,53332421574685),(1304,32439150051353),(1305,14905419600110645796898),(1307,1099011913969713298),(1308,819738701575143457),(1309,133605831155925),(1310,792729752825897095),(1311,1058449279075868826),(1312,563016481593163864),(1313,132502896590990),(1314,14564352146),(1315,11745411214),(1316,129207784259722),(1317,103366643761299),(1318,132506990543037),(1319,108807751488354105707266086),(1320,130299309342762),(1321,130299711848496),(1322,1117025214578606255),(1323,96218677100583),(1324,114912589840528),(1325,98416425255046),(1326,8966135548799832473746),(1327,8929066404873044705419),(1328,1040432681274695830),(1329,132506721845419),(1330,69823804929912089393676462),(1331,83569394008097),(1332,7674633752569430810766),(1333,32438814482449),(1334,65288783381671362860073107),(1335,124801751007274),(1336,15772434634),(1337,1040450824424702118),(1338,62125561430054),(1339,255045873673483133110011969546),(1340,130306960687260),(1341,4280162589091381600311),(1342,129204025663563),(1343,517946396499173414),(1344,508936997617008665),(1345,3652689535766555082758),(1346,2213875028714240466983),(1347,18136064262251954406039599),(1348,100065759912075),(1349,94017841135663),(1350,101167352037514),(1351,1035927976296177703),(1352,1098993769745629280),(1353,84122774159498),(1354,10268893322),(1355,100615380688935),(1356,9187577545770603921478),(1357,1053905541636317274),(1358,522480785875066930),(1359,1139547611231699156),(1360,139104597401787),(1361,9335174031210683580598),(1362,463918595744325646),(1363,508963937799503889),(1364,1058470171474722986),(1365,85770296361021),(1366,132506923581610),(1367,15772434619),(1368,1099011915513610422),(1369,508960089509019662),(1370,62129655578671),(1371,846779546095444138),(1372,103366643810479),(1373,136355885498589),(1374,1139547061408850107),(1375,1139547061408858300),(1376,824256600088977543),(1377,1135043461848514738),(1378,96217066496138),(1379,132502896558226),(1380,127008760971398),(1381,1058470169796821162),(1382,1094503917571063974),(1383,1099011912359174291),(1384,127008760971335),(1385,1139543759182545066),(1386,1139547061341700271),(1387,9335115454169695780896),(1388,139103993348271),(1389,102816082509966),(1390,1134992874514653275),(1391,85221144526906),(1392,1116976276981891161),(1393,837755298839748666),(1394,6715317457704702402614),(1395,1139543212648366256),(1396,1035927981665935530),(1397,309521584144385946649568280610),(1398,481935193277063238),(1399,11745247375),(1400,8929070911221920907410),(1401,138548934877277),(1402,1139547611231781052),(1403,2028466291749516073564784185065478),(1404,74960964809927532383223956),(1405,842261101517365390),(1406,1058470169796796554),(1407,96768768532615),(1408,1040432681274704047),(1409,1139532215988355272),(1410,481935193277063182),(1411,132506923581615),(1412,12684034080),(1413,1121530463741853880),(1414,117112015749264),(1415,15906234534),(1416,544997684567400496),(1417,544997684567400495),(1418,134705611301043),(1419,65289410570967669760229521),(1420,96768768688143),(1421,481935743771074586),(1422,9335137998563628777648),(1423,486447590205251631),(1424,139104060145757),(1425,1121524415823773900),(1426,517972787932479526),(1427,10201538649),(1428,136349643120727),(1429,132506923163790),(1430,16644243545),(1431,9298212923638247186507),(1432,83569393999950),(1433,1053925882802675799),(1434,1089954680358510679),(1436,1089973376754573478),(1437,127555698098265),(1438,9334899240155627520048),(1439,76471494575357100204613680),(1440,1139539913106628796),(1441,436899196600295450),(1442,53330340872221),(1443,53330273763357),(1444,977396031527518352),(1445,68725987016733),(1446,73146875099735434166681735),(1447,16617195862012035674642712044056494086),(1448,9335119983613550919734),(1449,1134986279256858705),(1450,702640713217220636),(1451,130303940485286),(1452,468430991934480422),(1453,132506923171945),(1454,14027415690),(1455,8929260061856313491623),(1456,1135033558256771143),(1457,1085497268072161425),(1458,29319808829440773958754374),(1459,75264635363083714307678358),(1460,1094498966211616915),(1461,133602945056915),(1462,792729752087707787),(1463,1117024664487215270),(1464,792729752423284875),(1465,134156727894237),(1467,824254950284607626),(1468,828762948495360138),(1469,79172421288017),(1470,63228361768982),(1471,133047350132758),(1472,1135040155125456982),(1473,1058449279075877039),(1474,129204428857510),(1475,128103306305670),(1476,139104395952316),(1477,522480785270988887),(1478,1139547061408899260),(1479,130304745889970),(1480,1116978477884440669),(1481,544999334170386488),(1482,102815746990234),(1483,1085463728873414798),(1484,2292159898610742275262896285294626),(1485,1139547609755197624),(1486,9298262511619103187123),(1487,103915594236043),(1488,129207784317098),(1489,73448811145479500027363354),(1490,9298280544163245916344),(1491,517946396499173398),(1492,103366643802259),(1493,1035927975088218151),(1494,9187564043226314096814),(1495,1139547611231748280),(1496,8486340006664909479994),(1497,7181434955),(1498,4243215040154167599151),(1499,8486322025807343665286),(1500,435807788576083382161075789874),(1501,9187582063123052830896),(1502,96218677297287),(1503,139103993348283),(1504,62126433886240),(1505,265742617134940179),(1506,1139543212715114672),(1507,1819518574713430050),(1508,623985859804967667872587481233),(1509,702614322387746833),(1510,5940540695257981255697),(1511,136901546647641),(1512,70730646359605113329934350),(1513,9298212913740494864432),(1514,102266796662923),(1516,828762948562706598),(1517,132502896590993),(1518,130307631538351),(1519,1067467471634702478),(1520,6936696433977169379421),(1521,720660613043437703),(1522,122408351372412926619615298),(1523,15089999657227509891106),(1524,86322065850502),(1525,9335174031207529119901),(1526,1067455927836598442),(1528,37783101309056311947132961),(1529,4612194984015662899248),(1530,123315045737123898500644930),(1531,544988886527975456),(1532,1040432681274515591),(1533,837770698042949747),(1534,1116992768917864480),(1535,544999332492484681),(1536,9150666051479267631279),(1538,698126668229468234),(1539,1040432681274695833),(1540,66498926925102680015872140),(1541,1058442681200525451),(1542,563003285842821152),(1543,127008760971407),(1544,1121530463808970936),(1545,62129386938385),(1546,133605830836370),(1547,436899746691678225),(1550,5313099192975512690720),(1551,4612194978517701885969),(1552,132504641470601),(1553,75264598474125004569256081),(1554,436899197137412125),(1557,436899196936232992),(1558,9335174031210079256759),(1560,1139547611231649980),(1561,48362714629485340047826982),(1562,139102986404017),(1563,94012271190066),(1565,1121528814138876080),(1566,1139547611231649981),(1567,9335174030110232223920),(1568,544988887400448073),(1569,87971266215951),(1570,481918149437308975),(1571,1121528813869989997),(1575,9335174031210683621558),(1576,1139543212782420168)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076487,get4 s2076487 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076487 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x61e269894115e9 0xabc33481c50bdd 0x119441682d50556 0x19a20c3c6d3030e) (w 0xb142a4c711035e 0xe944a383710072 0x61e269818703f2 0x261a3c5c53f0cf9)) (q (w 0x12d40f2834702ee 0x1e2c38e8459163e 0x1c5416a82ab055a 0x69c274856d0d0e) (w 0x26cc616487d8da6 0x182426849c7802a 0x2c7c25a8597068e 0x1c7422c8c450432))) (q (q (w 0x15b43438715138e 0x7ec36981a709d2 0x11643d044d190fa 0x165c3c586090e3a) (w 0x7ec26882ab055a 0x1c6423181a710fa 0x1a1c38a8717030e 0x61e274856d0da6)) (q (w 0x2b9c1b881cd15ad 0x61c24e84d30f62 0x7e4270831289a3 0x1424471460985aa) (w 0x28c233847f09c2 0x182415582af0cd2 0x61c238849d09a2 0x25020c3c7130da6)))) (q (q (q (w 0x61c38d84d18402 0x182628e801f01b2 0x99c03780950ad5 0xf8c16b81e70c4e) (w 0x7140e483710712 0x12ec22984510346 0x1614232842308e6 0x1c4c36984db15ea)) (q (w 0x2560c3871b0402 0x11423c5c2011389 0x1e2c3d0c56b07c6 0x161421184730942) (w 0x1b4c304809509b6 0x61c38d82010e26 0x25600f851d01b2 0x165c11086110765))) (q (q (w 0x7940cc804914ee 0x116416b84b50f3a 0x1a1c38a86e90e3a 0x3540a64473834e) (w 0xab423980d58a7e 0x15b438b846305aa 0x1c6438d82010a9e 0x12040b981e488e7)) (q (w 0x18260c3871b0402 0x182630484a1117d 0x5cc240848709e1 0x119c30484c103ca) (w 0x2f0415786690146 0x69c268847308e2 0x1c6c10080950e32 0x1b4c00f80d9030e))))) (q (q (q (q (w 0x8240fa401f8a3a 0x51c08c800d0312 0x25606e808106c2 0x16142ef820f128d) (w 0x1e1c38b40a389a6 0x265c55d40d98e3e 0x294c0c3c5810b0a 0x1bf4051871b06f6)) (q (w 0x1c6c100837b01b2 0x25435082c50146 0xa6a06cc6fd002a 0x5cc0a3810d10c2) (w 0x69c3ce81e500de 0x2fc3fd80bc88e7 0xa64109810d0c2a 0x52423982cd188a))) (q (q (w 0x56c31381530cd2 0x540ac864901ba 0x1a8436981a70e26 0x13465b188be817b) (w 0x137c2ef893f05dd 0xa64268849f021a 0x7e410082cd0e36 0x1c640d380bd08e6)) (q (w 0xb1406e86d301b2 0x56c31380950d42 0x54c33481590c92 0x2f638980150292) (w 0x2cfc11b83e314d9 0x1c6c00a828317d6 0x1284203856a81b3 0x80406c46098506)))) (q (q (q (w 0x28e37e80a30e36 0x2ad206cc4590969 0x161424387d90982 0x1c5c30485df11c6) (w 0x119c0d3833101b2 0x98438e80a30e32 0x1c4405e828317d6 0x1bf416280950d42)) (q (w 0x19a4324862701ba 0x5240a9815902b6 0x1c4c00a86d3003e 0x180c527401f8a3a) (w 0x21a427a40958b2e 0x2cfc05ec3e30147 0xcc4420451d86f6 0x1e2e0b98b388f0f))) (q (q (w 0x1fee33b85290cf5 0xb4a420c7a50d99 0x9c4330486184e2 0x24fe60b870c90fb) (w 0x1ffc4a0c45107da 0x231c35e49c78292 0x89e2e38226946b 0x171e3b484290e5d)) (q (w 0xb4c134826d02e1 0x29b60ff882894a7 0x271a53bc2f10905 0x1ffc22849c782be) (w 0xfb40a4815f1577 0x2cde2308c1495af 0x271e4e38ad70c6d 0x28ca56bc3ed118d)))))) (q (q (q (q (q (w 0x72c1534b638b26 0x271a5ebc1d516eb 0x1ef444949c782c6 0x8ac40f873a97df) (w 0x4ec3ff8bef10de 0x5240af866d0576 0x271e4e3873f0e7a 0xf825f7c3d50a29)) (q (w 0x62601c2db05be 0x1bc0b981e103ea 0x2941134c1983f2 0xd2c2b9422782da) (w 0xf945fa85d908a6 0x80c16b4c1b87d6 0x2f9c529420384da 0xe0c10185d90be6))) (q (q (w 0x231c22983eb07ca 0x172c15e4a538852 0x172e15f82a4857b 0xd5a613c4290aed) (w 0x137425e4c2988c2 0x30b615d866689bb 0x15aa617c2f91041 0x11444db83e30fa6)) (q (w 0xef615d83bc9873 0x19aa624c9cd0ad1 0xc4a56ecadd0872 0x114a625c1d5039a) (w 0x5240b18c4d96a6 0x10e44764c538ffe 0x2d5456e845298ab 0x315e15d81630292)))) (q (q (q (w 0x315c0a48add11d9 0x316602581ea98af 0x271c0af8c5718a5 0x314e0dc84dc938f) (w 0x99c1ee8bcf0a29 0x7fc16a4c5784a6 0x316c56d801898b7 0x57c09d866d0576)) (q (w 0x18ac39f8149027e 0x12024e3c163138e 0x1d9262ecc110a36 0xfb431b4c5f873a) (w 0x1e7a4a0c94108a2 0x1e7a630c67916aa 0x318421c876916a6 0x12743634c639282))) (q (q (w 0xc9c01f4c658d86 0x18941bd863298cf 0x127462e4c699092 0x281e503856a98bb) (w 0x1bfa635c3cd1739 0x11542148c6d86fa 0xc8c2054c6f88a2 0x31c62b48567078e)) (q (w 0x6c4639c20903e5 0x206450d864098eb 0x286e0dc8aac9033 0x30442b583c91739) (w 0x29e457a4c77893a 0x137c2c24a799862 0x128c26fc5df05de 0x31e62b4856b0a8a))))) (q (q (q (q (w 0xa9a63dc17d03d1 0x134c3ad4c7d942e 0x20e428a4c7f8ec2 0xb045c74c818846) (w 0x27860e589e0971f 0x320e0be82f91649 0x1152642c2c11349 0xb045ba4c8786f6)) (q (w 0x322e63484549913 0x1404646cc6908a5 0xf340e2844506b2 0x16142c082a70846) (w 0x316c3144c8f8582 0x323e6448c8e9923 0x10ac649c39d12d9 0x316c30d86350c62))) (q (q (w 0x21541b883a4992b 0x325e16a845303f2 0x57c4e38149191d 0x1cea647c1630276) (w 0x2bd439b84231926 0xb046428c890b0a 0x323c39187011933 0x16d2647c9c70276)) (q (w 0x19f40e28545163a 0x326e1608c89054e 0x318264ec2c11711 0x18a24a0c9410856) (w 0x250439786bd14da 0x187a64fc01918c3 0xb4c0ff863704e2 0x29b43154ca185aa)))) (q (q (q (w 0x58c64f873d0d7e 0x323c00c814902be 0x157441d8450991f 0x24e62438938993f) (w 0x234a43cc42310f1 0x326c64648d38402 0xb0464485850846 0x326e03881e8991b)) (q (w 0x1c043158ca383fe 0x98c0b98019191a 0xa0c09d813d02c6 0x323664789c70292) (w 0x32961158c89157d 0xa92648cc951921 0x4ec64ac2c1194a 0x271e6468c8f138e))) (q (q (w 0x323605583d10189 0x323e31c84290c51 0x1d8a652c3d11225 0xb5a653c6750576) (w 0x32a600c885790ae 0x1522655c5f31465 0x1bf4313837d02be 0x271c38989c70292)) (q (w 0x14041c684448a93 0x10dc21985d8938f 0x32741e689c6995b 0x271e107867d09c2) (w 0xb7c375896d0de5 0x32c615b8596995f 0x1522659c3730f01 0xdcc2f9454982c6))))))) (q (q (q (q (q (q (w 0x8ac2308ac2996b 0x10640538588996f 0x1d40398363083e 0x32ee133856a9973) (w 0x18843728a530da9 0x1b5c34086cf0db2 0x23b46264a538d6a 0x5240af87ff0fca)) (q (w 0x18ac1588c5a989b 0x5245298c4d0e7e 0x6bc36a4a53803e 0xdf4626c15f0cc6) (w 0x52436b86d10c42 0x1c42cc8012997b 0x19bc32e866702e2 0xb5415782ad0406))) (q (q (w 0x14fc648459983fe 0xabc21589c3192e 0x166430d86290c4a 0x7fc5a345998032) (w 0x57c2cc861f0cc2 0x166600c814901ce 0xab4101801103d1 0x460ff82d508aa)) (q (w 0x7c52985991979 0x2f322ccc5490032 0x32f42cc862b03fe 0x199a2ccc5490032) (w 0x294e3f2870f18aa 0x30ba464c3e51191 0xdc45524bcd88ae 0x16660b1859898ab)))) (q (q (q (w 0x31843158a6d0e79 0x1af2630c14902be 0x1eec0af8661145e 0x7c00c8c610d7e) (w 0x16660b185990a92 0x1b441be81491899 0x2d62626c5490c42 0x127459c86db02e6)) (q (w 0xa0c2b587c3090e 0x31360b18c4c98c3 0x2b9a648c213052d 0x134c3394c978d56) (w 0xaac15787e915ea 0x186c64d86668fd3 0x43c3334c9b855e 0x326c16a4cbd8dfe))) (q (q (w 0xabc08782969937 0x326c0ff861b0c52 0x98c13081730426 0xa0c0a4815f027a) (w 0x58c00c8599189a 0x18ac0b98ca2989b 0x4f40b1870104c6 0x166400c8283189a)) (q (w 0x313621287808b33 0x327a64dc3ed145d 0x11ac2ac4ca38592 0x28bc37f4cbf88de) (w 0x1c341f6815f0cce 0x58c4a086d49983 0x18a2661c14902be 0x326e31b861b1936))))) (q (q (q (q (w 0xdf43cf8b470cf1 0x33040a4815f1936 0x152400f85991986 0x25043144c9b82c6) (w 0xb4a4a0c14902be 0x11441bb8cad13f6 0x58c4a049fb88aa 0x7c00c8c9b03fe)) (q (w 0x316a2ccc5990a92 0x58c336862b055e 0x5242cc86d702be 0x262a2a4c5490032) (w 0x99c131459989c2 0x25060f482d702e6 0x262e21384250be5 0x3262dc49d0ad5))) (q (q (w 0x7aa64dc74d133e 0x134c5904cc18346 0x1eec36386c508a2 0x330e1338c9e9643) (w 0x278a662c20f0749 0x33266278cc78372 0x28e1f184470145 0x714006803b0121)) (q (w 0x1a41538991036e 0x101453c4991857e 0xd0c20f4a798f86 0x19da665c42708a6) (w 0x6dc1534ccd8856 0x33460348134999f 0x329e1698793194d 0x334e5eb81b90975)))) (q (q (q (w 0x42408083cb1225 0x333e15f8cce9227 0x2fd266ac0bf0019 0x944894cd797ce) (w 0x243e06f890f04c6 0x257a489c8c70d99 0x3041774cd9841e 0x177c4e68b1699b7)) (q (w 0xb1405f89950882 0xb146684cdd80d2 0xbbc251856a99bf 0x9740844ce1939a) (w 0xbbc304832711ae 0x27342b585690a8a 0x13942c246098506 0x2ce2671c2c50882))) (q (q (w 0xb146718beb0c12 0x150459c46098506 0x10142b585690d56 0x1b8a672c2831286) (w 0x2b5e37286d515ae 0x5c240dc81b0eb5 0x2d8a673c27904fa 0x2d8e10087450dea)) (q (w 0x197a674c5411285 0x21ac35482e909b6 0x1d7c3ab853f189e 0x121c478465f8ec6) (w 0x23c62f789c690d7 0x271e24f8c5109a1 0x1d3a2aac4290aa9 0xb1457a4c51989e)))))) (q (q (q (q (q (w 0x8044144ceb89b6 0xaac1668c7c99db 0x33c6121857499df 0xe7428a883b0839) (w 0x1ce4611862a9077 0x33ce0fc820103fe 0x33961418bf919c9 0x76267ac49d19b1)) (q (w 0xb044784cf789ae 0x33ee5ce856899f3 0x12f267ecce305dd 0x1ef43d34cff867e) (w 0x138458e85989a03 0x9a4067880e8b33 0x94412b880f84da 0x5f460a81e50426))) (q (q (w 0x1c94388872708c6 0x217258ec7290dd6 0x54c1de4d0386f6 0x43408d8af30cd6) (w 0x1caa1dec7310dd6 0x1ca458e8d0318ba 0x95c465826702e6 0x31c06d821304a6)) (q (w 0xef40a382a5054e 0x2bec398854f00ea 0x51a58ec50700de 0x317608d899f152a) (w 0x171624e89cb0b89 0x340c3958c830e4e 0x1cb4388872908ce 0x34160a987e69a07)))) (q (q (q (w 0x340c62e8d078cd6 0x1b5435e8731163a 0x22aa58ec6ff00de 0x46c0a382a5018e) (w 0x2d2c681c66b1157 0x1cc4397827107da 0x2d2e38886d50d7a 0x94c29a80cf1019)) (q (w 0x2d2a684c2710aba 0x341a58ec06f163a 0x79c0d182a70236 0x6458e86d50e62) (w 0x3444074b1d8a92 0xa8c109825704a2 0x2442407c1e50346 0x216c1c284f10572))) (q (q (w 0x51a5a5c85d0986 0x46c3334d079526 0x114c06d8153028e 0x23fc28483710606) (w 0x120c22b84b10982 0x2d2c384849d0902 0x78c0be81750e0a 0x153c037880f02e6)) (q (w 0xc0e38186850dce 0xc0c3338c5d0e0d 0x19ca181cd0500de 0x11a4153880f0236) (w 0xbe40f2847b0346 0x16a408a450982fa 0x264411a458f8b1e 0x18c4339811b054a))))) (q (q (q (q (w 0x17544fa499195f6 0x45415385a90346 0x229c1ce839f021a 0x14244c8833112da) (w 0x14266828429195e 0xd5c2d4c121067d 0x115c15384bf897e 0xbe40f2847b0346)) (q (w 0x2f8c64d45d582fa 0x264657d86710236 0xd8c5a783eb089d 0x10a420e88a7073e) (w 0x51c0e18a9293eb 0x27d40868b4b854e 0x142462e865d0cde 0xc0c039807500e2))) (q (q (w 0x10a40378afb1a0a 0x229c053858e8607 0xcc42148d0512da 0x1a1c3748719014f) (w 0x2a4c30a45098dfa 0x19a230ac11b133e 0x189c28486151a0a 0x1bf4039807500e2)) (q (w 0xc0e0378afb0606 0x1204178876d0fa5 0x12d43aa8457090a 0x203c0b981e302fa) (w 0x142637d874b0662 0x54c16b82671871 0x175462e8af30cf6 0x1c8438785090eba)))) (q (q (q (w 0x29a181c06f0606 0x1b3435c86b70cfe 0x317468286608a13 0x1cc03a85090d8a) (w 0x1bc18186b90d9a 0x110c1ac80928607 0x4bc09a80c101e6 0x51c06d800d00c2)) (q (w 0x198c4fa8361021a 0x1d40388d050c42 0x1a0436c86d10dca 0x152400c8303003e) (w 0x22aa181c06f163a 0x1426386866704e2 0x5a413880a70eb5 0x84c0638c3304a6))) (q (q (w 0x10a465782a5028e 0x19ca4cfcd050a12 0x46c4538a938662 0x3414284899f021a) (w 0x1fec06d88ca933f 0x245c15282a7028e 0x19e44fa83ed021a 0x267c62e865d0cde)) (q (w 0x3414284807300ea 0x29c36247fb80de 0x1984039807518ba 0x1bc33f86b70d72) (w 0x185431348cb9a0a 0x1d40388669133e 0x232c28487fb00e6 0x14260378afb1a0a)))))))) (q (q (q (q (q (q (q (w 0x20a40a988ab0cf5 0x14243b486cd04e2 0x184c684450980de 0x222429a89f5044e) (w 0x1d41f68271122e 0x1ad437286e300e6 0x1a0436786d90da2 0x641818509003e)) (q (w 0x106a113cb1d0a92 0xfac1b98363113a 0x22ea181c45108a6 0xf8c32f841b86e2) (w 0x142622889b708a6 0x199a30acafb1695 0x43408d88a71526 0x34140f381a3054e))) (q (q (w 0xca450f86768cbf 0x43420e88a7073a 0x31740d18669054e 0x10a4682899103ce) (w 0x1fee32f84ab18f6 0x1fec455c14318f9 0x232e62e86608ff7 0x1fec4558d050cbe)) (q (w 0x89c58e85490032 0xdbc3e98a768ff7 0x31ec0b987551566 0x1bec3a58331101e) (w 0x107427c85089323 0x114c1f58b53083e 0x1c3c3a5869708a2 0x54c006800f0eba)))) (q (q (q (w 0x2bcc33d810d0242 0x1d7457d8c5d0c2a 0x1c84366870f1322 0x46c67744f99156) (w 0x20a40a982d10cf6 0x1b3427c876904e2 0x2c742a480190ff6 0x6a405344f9844e)) (q (w 0xe7450f86e08a13 0x10a4453841d0652 0x1b8c62b86e08c2b 0xf7419483ed143e) (w 0xe7c06780a51116 0x1b7430a804b0b1e 0x7a40d1817b0a12 0x31ec36d8d0503ce))) (q (q (w 0x1b3c35a86e50da2 0x89c27c801f0d02 0x1caa113c019163a 0x13e626084e111a6) (w 0x23e4395461595ea 0x119c2408487093a 0x5cc0be87270c2a 0x1bac3928711101e)) (q (w 0x13dc2b246158e52 0x2bd42728bdf139a 0x332439344f78a7e 0x175638886150baa) (w 0x108c1ef8365089d 0xb5c0a98d028ff7 0x642ea872f04e2 0x175603786ff0a92))))) (q (q (q (q (w 0x279a455c4db15e9 0x32124c8cafb046a 0x185445589910286 0x19ac08d8c7c8c2b) (w 0x1cbc13882d702a6 0x1bfc35e85d50c2a 0x186a2eac5490032 0x32a430ac15302b6)) (q (w 0x46c53c826709ee 0x14fc2a4867d17ae 0x50c5eb44f795ea 0x20ea27bcaf509ee) (w 0xf840a3824f021a 0x121456482f10062 0xe740b9817d0e0a 0x1c0c383870b101e))) (q (q (w 0x16124c8c4670dce 0x1084211810d1912 0x1d343f1833112da 0x54c2158302933f) (w 0xc0e3a1868f0ce6 0x108420f839d1999 0x43408d83030662 0x1cc03a89e795e2)) (q (w 0x26460378afb1322 0xcc4178876d0fb1 0x1c5c38c84850902 0x5f40f389910dfa) (w 0x264623381e502e6 0x101c4e685df1681 0x68c0dc899094ef 0x642ea84f713c6)))) (q (q (q (w 0x54c41449918a92 0x2c7638686671527 0x149c3c1c3ed0f05 0x108c21585830cf2) (w 0xc0e1818331083e 0xc0c38f8a930cd1 0xc0e58e807300ea 0x2a4e3ad8a930ce5)) (q (w 0x112c21588290cf1 0xc0c198836b083e 0x43408d8a93163a 0xcc45378ac88607) (w 0x9c4386875b0ea6 0x794129817302fa 0x1bc0a380c701b6 0x84c0d181e70346))) (q (q (w 0xc0e18182a5054e 0x29be524851b0d59 0x6e415182a70242 0x17544c883031527) (w 0x1f52181c5490032 0x1c7c33c87650856 0x20ec12789fc963b 0x54c334867707da)) (q (w 0x46c58e81e51052 0x68c57d8af1021a 0x278c0d1883713c6 0x152400c89910606) (w 0x279c35c424f8baa 0x1cc03a8afb0372 0x278c0d181e700de 0x1ae435d85d509ee)))))) (q (q (q (q (q (w 0xc0e2a48019049e 0x43408d8ae5083d 0x161406387fa906f 0x12cc03784c1028e) (w 0x20dc15381a303ce 0x232a3fdc6b90662 0x2c840f3815300de 0x2a4c4f181a3167e)) (q (w 0xc0c3dd87fb0d8a 0x175412786bb0d72 0x25b2127c5490032 0x130421184af1252) (w 0xcc429f8af51862 0x16140eb81348607 0x10842118ae3021a 0xc0c370839d12da))) (q (q (w 0x175636a86dd0662 0x130426988d30dbd 0x144448384188ff7 0x16042c285270846) (w 0x22ac370839d0ff6 0x163a465c6d50baa 0x107c259839f0352 0x160421184c112da)) (q (w 0xcc4293897f0b06 0x1b3c34086dd0aba 0x1602483c6d10daa 0x24a62ae85270ff6) (w 0x11ea4c8c2f911bd 0x24a448349e788ae 0x9c41f682d702a6 0x1ad436888cb0dc6)))) (q (q (q (w 0x64113824f003e 0x243c3e542278a92 0x241e153824f8236 0x98c0b981e50346) (w 0x32549c28301ba 0x27d432f4ae5831e 0x19ec333865d0cde 0x99c16b81530cd6)) (q (w 0x46c086800f121e 0x197e08f8121001a 0x2a2e1538a8b028d 0x2bc63348d050e41) (w 0x374545811b0cbe 0x19ac3ea86768cbf 0x11441f68768963b 0x2bcc58e81531a0a))) (q (q (w 0x2a2a58ec10d0236 0x2c745784b2181ba 0x197c4f68b210236 0x2e3c2c2465f9526) (w 0x1074109842315e3 0x6258ec39d1076 0x118a549c5491526 0x47c60a8ae595ca)) (q (w 0x8ac43982a50f8a 0x54c661890e8f8b 0x1cbc335800d07da 0x2d061988b429643) (w 0x2c7438587590cee 0x2d043344b219642 0x2c8438886fd0e32 0x43408d811f0242))))) (q (q (q (q (w 0x2a4c06e87c51516 0x2a2e2a480190cbe 0x2a2c54989ed1579 0x197e2a480190cbe) (w 0x794284807503d1 0xa0c13181731517 0x37436786810032 0x1b9436e86d50da2)) (q (w 0x79a549c2270cbe 0x14240538b21808a 0x1b8c1f6897f083e 0x7c37284291526) (w 0xcc400c86cf0d02 0x197c36886d50dba 0x108c5c44a93844e 0x1b74198810d083e))) (q (q (w 0x25b25a0c6d10daa 0xdcc22581a9113a 0xdbc1b581e705e6 0x2d040a3806f1282) (w 0xfb459f897f0dbe 0xcc454985d50dc6 0x1b64340801f0dba 0x197c36886d501ba)) (q (w 0x2a4e2a48019044e 0x1d40a3810d13e9 0x5cc4fac1e900de 0x1b64340828304c6) (w 0x1b5437286d101ba 0x188420d86de9683 0xfb40ad88eb089e 0x10a45a086e315ae)))) (q (q (q (w 0x106e36886d50dca 0x161425e840710bd 0x1b7c0d187fb18c2 0x5cc141851d03ca) (w 0x310a56bc28304c6 0x161408281e90fda 0x98c3fd88f502e6 0x24a459f82670dbe)) (q (w 0xfb437186d101ba 0x1b4406e8ad70dc6 0x197c00f8a930836 0x89e2a48019044e) (w 0x14240538b21114d 0x29e1988a8b02f6 0x108c224884d0b05 0x11dc0d189e88837))) (q (q (w 0x792284c17d03ca 0x310232fc7a51012 0x24e422747fb86ee 0x202664f841b0abe) (w 0x23d6138884d87da 0x114247dc4d511f5 0x309c1668be71836 0x12d422b851f0a4e)) (q (w 0x229c08682a70346 0x25b41ca839d0ebe 0x1d1437a84290662 0x1c6c384872b0d22) (w 0x7ec10087630eae 0x15a4109895a9253 0x250c202854111e6 0x308c231870502fa))))))) (q (q (q (q (q (q (w 0x4344b4851692b7 0xe74382841d08b2 0x256c233870b175a 0x1c3c38386250852) (w 0x18ba4adc6ff0d72 0x140418983710bea 0x229c08682a70396 0x25a631486310662)) (q (w 0xbe40e588b508f1 0xef439382a702fa 0x13044548452877b 0x7e428184ff06e2) (w 0x27a60be8b589153 0x25b41ca8ce90a3d 0x22a424389e90e9a 0x153c23183bd0852))) (q (q (w 0x7e40ff89690a0e 0x7fc4ad89691846 0x24e42fa496983f2 0x308c3aa4a8b93d2) (w 0x1cc431c875d1516 0x7e40ff895b12d2 0x72c4f082a292d3 0x10a43aa49e189fe)) (q (w 0x1d3439387e312da 0x2eb44f0848713d2 0x7fc4ad896908ce 0x72c4ec496983f2) (w 0x20dc63282a70bea 0x1b3421483311152 0x256c4b486bd0d8a 0x20de0fc81ff0402)))) (q (q (q (w 0x7ac167836508a5 0x11e410981a304a2 0x4340be82a5054e 0x22a420f84870fb2) (w 0x1c6439084290662 0x20dc38886fd0d76 0x12ca41bc9290402 0x256e4b684231086)) (q (w 0x1cac3af8331073a 0x25a63ab871b0e12 0x1c9a549c8f10c49 0x1ca43968c83175a) (w 0x23c43184ad788ce 0x12cc623899e9643 0x267e56b83311516 0xcc45d680d90e2d))) (q (q (w 0x256a06cc7110e3a 0x1af43648331112e 0x2a4c59080d9133e 0x278c23381a312d2) (w 0x8040fc883709ee 0x1b6a06cc01903fe 0x22a454584f7893a 0x1b7446586e50852)) (q (w 0x1ad436f86d10daa 0x8040fc80d9003e 0x3662a48019044e 0x9c41f688511151) (w 0x1c3c38688378852 0x232e37e86ff0d72 0x1ca43ae88370eb5 0x2f9417983a892b7))))) (q (q (q (q (w 0x28cc45485e912d3 0x157c29a8533090e 0x1cbc13883ed0aba 0x1cc439286890dd6) (w 0x149c5f38c26933f 0x117428f8a938bfa 0x12d422b816f08d2 0xe5408682a70346)) (q (w 0x2b5e283888b114e 0x121c27f890511c5 0xfb424f855f120b 0x18e43b4875504e2) (w 0x267c1988a8b15ae 0x7ec0ff81f90a0e 0x9c41f6855e9683 0xcc41ce888a9687))) (q (q (w 0x2d0c39787690eca 0x256c5a089e1090e 0x278649488cb03f2 0x2d0645482cf10a1) (w 0x1eec3658429118e 0x2b5a5a5c6bd0d9a 0x84c5c087a502fa 0x43424382a50ab6)) (q (w 0xcc421488a71152 0x1c64390871f0f6e 0x232c5a589e10e22 0x2f5a453c92903f6) (w 0x149c33a85810236 0xfb464f855d02a6 0x1b1c3b0871b04e2 0x23d447886369253)))) (q (q (q (w 0x2fdc4c58a3293c3 0x2024167827908a2 0x1ae43dd86cb1317 0x1b0433f86b70d7a) (w 0x23c43134ad783f2 0x24a456b89e1169f 0x229c0ff820103f2 0x20dc37248a78032)) (q (w 0x1b7c36a86e311ea 0x364453801f0d6a 0x64113820103f2 0xae41a084cc81b3) (w 0x1504613857305de 0x11842508ab10a4e 0x7ec24389e90e9e 0x10a43a286910956))) (q (q (w 0x2ac241bc2010d8e 0x12ac22b845f1526 0xbe423d48a78a0e 0x1d3c23080329253) (w 0x7ec41b88a7185e 0x1b1c3a286910e12 0x2d8a41bc2010e36 0x315c29880d1019e)) (q (w 0x43415282130a2a 0xe74445841d0666 0x1a4421488370ebe 0x1d8c38d87090e56) (w 0xef2298c2010d8e 0xef62a785071846 0x273c56e83d11181 0x1c9a453c8a90aca)))))) (q (q (q (q (q (w 0x121c24e88c193d2 0xef44e882ef114e 0x1cc431488fb139a 0xef60fc81ff0dfe) (w 0x115c453c4d71201 0x1274382817d08ee 0x10a447d88a9090e 0x7e40ff870f0c4a)) (q (w 0xa9c2d484bc939f 0x16a647d81b909ae 0x22a24e8c49d0c5e 0x2d6c4f449e18852) (w 0x2742549c9cf03f2 0x2a4c4af81ff03f2 0xef629881f9077a 0x7e41de85a90c3d))) (q (q (w 0x189a1dec53103fe 0x7e429883bd0b52 0x32d451943bd83fe 0x14d429987fb089e) (w 0x10a413883ed0aba 0x1cac34887450dea 0x1d8c3b0871b0e12 0x267a298c2010d8e)) (q (w 0x1cbc13883ed1112 0x1bfc39886bd0e22 0x257e23088a68b53 0x267e4f48b430ea5) (w 0x2d841b483ed16c9 0x140c4f083710ed2 0x27460fc899f090e 0x18dc549c8fb12bd)))) (q (q (q (w 0x18e256ec4871686 0x2b744f088e3093e 0x28aa56ec1f908c2 0x4344d24b638b6e) (w 0x1d94214839d083a 0x26962438b430ed2 0x14b421382f31955 0x204c2ae844f13fe)) (q (w 0x1da43b3827107da 0xdc434b874b0df6 0x2b744d2850313c2 0x26960ff81f913a2) (w 0x17a42f9832b074d 0x14d429485331466 0x27843fd84870ab6 0x1c8438f87b70852))) (q (q (w 0x269437487150d0e 0x14c42d488cb1696 0x152400c8227077a 0x22ac66343a781b2) (w 0x5f4240874e877b 0x84c25b87a502e6 0x121c08d82a5054e 0x54c5a185810cea)) (q (w 0x9c42ae8c9f0a4e 0x1f40a345e987da 0x17a438d49a581b6 0x8041de86c70ec2) (w 0x134c18f8038877b 0xef418fcae7074a 0x89c0fc8019074e 0x13dc37143a781b2))))) (q (q (q (q (w 0x27842438b4313d2 0x1b921dec2010dbe 0x1b4436a83bd063e 0xe9c00f86b50dbe) (w 0x89c10081f901b2 0xb2451340d98032 0x324c3af43a7859e 0x1c2438d87570f8a)) (q (w 0x8a42d344f78e56 0x43415288af028e 0x17a61ce841d0b4f 0x10a427b89ed0ebe) (w 0x21543b1871b0e56 0x289e06e82010dbe 0x243c014811b028d 0x9841318c770326))) (q (q (w 0x222256ec0dd0506 0x1cb439783ed074e 0x1cc439286890dd6 0xfb45204b658dfe) (w 0x157a520c70b0e1a 0x1d945c4c3ed074e 0x1d6a5f1c6930e8e 0x25b43a1868f1712)) (q (w 0x29046578be3073a 0x29064f08429090e 0x108c3ff810d19a1 0xcc41ce896d0842) (w 0x18e4387875d0ece 0x1762520cb651482 0x2f9c1fd83f7098e 0x205440f89170ae6)))) (q (q (q (w 0x1c8438f871d1702 0x1c5434387110e32 0x1f1456e8a410dd2 0x9428c481581ba) (w 0x98c0c9890f0052 0x2142487c28319ca 0x1b8c4f083ed074e 0x1b54372890f10a3)) (q (w 0x1b3c36c86210da2 0x7e440a801f0d02 0x289c06e81fb03fe 0x152400c822701b2) (w 0x243e03781ea902b 0xa9c0a381730346 0x374141824f04c6 0x18dc2f487649483))) (q (q (w 0xb3c46345e981ba 0x121c2f483ed0abe 0x241a2f4c42913c2 0x121c2af82670372) (w 0x18e43b483ed19b2 0x17a64f68b650bd2 0x2e041d3881113c1 0x1c4437e87210e3e)) (q (w 0x17a437487150d0e 0x29044f681fb03fe 0x15a41e881048bd3 0x204614189cd19c2) (w 0x1b5437288fb10a2 0x1b3c36c86210da2 0x20542f4801f0d02 0x7fc0fc80dd144e))))))))) (q (q (q (q (q (q (q (q (w 0x152400c822703f6 0x24f45c745e981b2 0xe742c185850a4e 0x1f1427b875f0846) (w 0x13de395871b01ba 0x27b43af85a71639 0x215438d872b09ee 0x13de06e82010dbe)) (q (w 0x25b22d3c8f10c51 0x18d4312839d1902 0x21463ed8810902b 0x98410985a7102a) (w 0x262a2d3c2831642 0x169c5c6481587da 0x2d3c06e81ff03f2 0x3740ff81f90f8a))) (q (q (w 0x175440a86e28b4f 0x1b3c36c86d10daa 0x7e42d3801f0d02 0x89c06c85e909ee) (w 0x13dc18f85490032 0x152400c80d90bd2 0x2f0206cc22703f2 0xce2113c85d17e2)) (q (w 0x13244dc85970bc6 0x234c27a826d04d2 0xdec11389c905a2 0xce613882d0844f) (w 0x13de38384c30e11 0x1c9434482270e55 0xafc33342278dfe 0x175615f86748b4f)))) (q (q (q (w 0x15a41f185a711d6 0x89c2148c270a4e 0x99c16a81530a9e 0x23aa113c2ab05a2) (w 0x1ae45088c27179e 0x99c11386bd0d8e 0x30ca113c2ab05a2 0xf7a2d3c1e510ce)) (q (w 0x10944dc85a7049a 0x15ac1f1844f084e 0xdec08d84f5090e 0x1d8c387867b04da) (w 0x99c11386cd0e62 0xaac16a815305a2 0x56c16a42278a9e 0x89e11380188bc7))) (q (q (w 0x149c1f18a0f0ac9 0x10a4613837b11d6 0x1c4437e871b0e42 0x1752113c2ab044e) (w 0x1cac21488ed02a6 0x6411382010ec6 0xafc33542278556 0x17a64f486708bab)) (q (w 0xf8c22783711499 0x15e429384c10ad2 0x99c2ea8429184e 0x17561558d0505a2) (w 0xb540a982bf0cf5 0x199a2eac2ab0baa 0x54c33086690bd2 0x13fc18988ed090e))))) (q (q (q (q (w 0xaac15f81d515e6 0x54c4da481583f2 0x2bcc33d88678a02 0x2054478c2bf03aa) (w 0x89c00c85d503f2 0x175643e8678844f 0x1c3240ac8350d79 0x175241ac6b904e2)) (q (w 0xb540a982d1057e 0xb4243ec5310556 0xafc483cd050baa 0xce43b4493d8556) (w 0xaac49e83398d9a 0x19e41f68668927b 0xdc42298153089e 0x262e15f81d50a02))) (q (q (w 0x26e60fc85a90852 0x24f44dc81f911e1 0x152400c822710fa 0x304436d422781b2) (w 0x121c47585090dbe 0x1b8c2b4856707c6 0x15e413382710982 0x29c29386dd05a2)) (q (w 0x1b941de8c270852 0x1b3c35a86d10daa 0x64113801f0d02 0x27f2053c0d90556) (w 0x149c1f1839d12d6 0x2ebc2b3856b0cee 0x99c1bd84f5090e 0x54c16886750cce)))) (q (q (q (w 0xfb4228422785aa 0x142621589b6877b 0x2d0a43ecc2f0e9d 0x23c61f6844f1272) (w 0x2f61bd80bd11d5 0xaac1628b450cc5 0x198c57189789273 0x198c5718866927b)) (q (w 0x80436f82c503aa 0xb0436a893903f2 0x29e05380d90032 0x219e42a88af0019) (w 0x1bc01481e915ba 0x98c14f8173028e 0xa0c3fb80dd04c2 0x29c06c85490032))) (q (q (w 0x51c03781e89373 0x984131829f02e6 0xa7c13382d0853f 0x2312507c0dd0556) (w 0x1c6c3b0815307da 0x262c10086750ec6 0x262e0fc82bf15e6 0x283a508c8271491)) (q (w 0x152400c89b91316 0x36416080a701b2 0x1b7c0fc89429317 0x5cc31088eb13ea) (w 0x98c0ad83e3080a 0x1a0414188ed0ad2 0x149c21480dd0db2 0x1b4415586d5184e)))))) (q (q (q (q (q (w 0x27d45e382d09373 0xdcc28085f303f2 0x23ac22786df06e2 0x1b8c1f685330ff6) (w 0x309c2bc84c11372 0x1b3c34082ab0852 0x1b4436a80dd0db2 0x26e449c86e49373)) (q (w 0x262c2a48019003e 0x188249cc0d9014e 0x8040ff86df10a2 0x1b9406e893903f2) (w 0x364053801f1372 0x24e64c585490032 0xfb436a82c51279 0x26e437289390dc6))) (q (q (w 0x152400c898b003e 0x22ba053c0a701b2 0x30408240d98232 0xf445f4939880a) (w 0x22fe034809317be 0x17442ec839705f9 0x122424a85910b2e 0xe141c082ad127b)) (q (w 0x106c22782d11686 0x9c41f682d70dfe 0x11544e280a29317 0xee4387837b08a6) (w 0xe741cb85388147 0x132419b85399116 0x15e42f0860d034a 0x16cc5f9834d184e)))) (q (q (q (w 0x1c0c38784290b22 0x162219bc6ff0d0a 0x92c00785911806 0x340b581a50436) (w 0x43408c8299052e 0x323c0348135132a 0x234c05e846d0846 0xb2c1368269066e)) (q (w 0x28c0ad854f04ce 0x13260d388a08437 0xd4c26e85e197a6 0x2440498457038a) (w 0x3f40a18231182a 0x273409c8135132a 0x159c2b58423140a 0x121c034828b017a))) (q (q (w 0x25b24dcc37b09ea 0x16824facaed07a6 0x50c20f80910652 0x4e409a80fb021a) (w 0x28242ec4a0f80d2 0x110c4cb83410eaa 0x15044fa8bd3141e 0x15942938a7b0ece)) (q (w 0x23ac1f183eb07ca 0x1cc437d874b0d2e 0x2826243870f06f6 0x30bc3aa87d10bc1) (w 0x24452e81c508ae 0x3fc0a183ab10c6 0x4d44ca80c101f6 0x26e450484230272))))) (q (q (q (q (w 0x1a427a84c1090e 0x18e4156837b11a6 0x1e9c16887310e1e 0x56c145801f0436) (w 0x152400c80a70146 0x10a413380bc8147 0x1af435c86cd0f4e 0x250a051c0a70146)) (q (w 0x18942b4820f080a 0x2594613815b0a4e 0x1bfc38787090562 0x13341a089cc81f7) (w 0x149c2bc80ff8ad2 0x1cac61384290437 0x83c67b45e18e8a 0x18a4394899580d2))) (q (q (w 0x10a4237821a9373 0x69c2f089b9184e 0xd340ad816b0346 0x9a413682b112ca) (w 0x1c4008421b84ce 0x1d2c34b863916a6 0x24e40a0812e8023 0x1a410789430182)) (q (w 0x18e40ad80109373 0x28263b189b90023 0x99c07380fb0436 0x69c29380fe81f7) (w 0xd342bb857901ff 0x1c0c38784290562 0x9a413686ff0d0a 0x3ec053421b84ce)))) (q (q (q (w 0x3ee05185490032 0x45c081803b0019 0x30409781410232 0x83c507c943080a) (w 0x1d8c0088a2780d2 0x39c07d87a70e1e 0x28c2a48019014e 0x99c4dc861e81f7)) (q (w 0x1b1c15887a70bc6 0x152405180fb0d9a 0x10a447640a3814e 0xcea07dc6ff0e1e) (w 0x1bac6554a4187d6 0x10c421a87250d12 0x290450488ed0852 0xb2413482cf01f6))) (q (q (w 0x282610080e704ce 0x2ed410985210e15 0x118c2938705188a 0x273c2bb849d0e0e) (w 0x1c2421489e10562 0x273e10086ff0e1e 0x25c07e81431791 0x113c03583710136)) (q (w 0x15a41f18405139a 0x1cac2148c270a4e 0x27a4317406b8c66 0x18a44f08487093a) (w 0x2fc51b409b83fe 0x874097875f0182 0xa64485810d0426 0xac403481d90346))))))) (q (q (q (q (q (q (w 0x309c2bc85270982 0xac4319872b0852 0x10160348a0e81fb 0x8040fc80fd0136) (w 0x28c50489cf03fe 0x64053828b003e 0x1014008409b8a92 0x28244e7809b0ec6)) (q (w 0x29c145801f01ce 0x64051820103f2 0x101430f409b8a92 0x8040ff809b0d8e) (w 0x152400c80a303f2 0x28e0a986668137 0x9b413480bd01fd 0x199c1a685770af2))) (q (q (w 0x19ec330866f0cba 0xb54168815304ce 0x54c52940fd8fca 0x121c2f440ff8cce) (w 0x198433a88a90626 0x15e447684c102a6 0x902202c20103f2 0x4941cb82d31482)) (q (w 0x43c50681531996 0x1d2c37d87310cf6 0x7ec07f84050d2e 0x26c3f28af301fa) (w 0x29c145801f0032 0x1e9c46585308137 0x14e207ec70f106a 0x1d6c30684bd0652)))) (q (q (q (w 0x5ac0d181a70b66 0x11bc136834d04e2 0x3fe1588c270486 0x1fec13e85331965) (w 0x1adc3dd86cb089e 0x90c26080ff0cfe 0x10a4613857908de 0x3fe15887a7102a)) (q (w 0x125424984271899 0x5f44a9412591d6 0x1b3430988410b5e 0x79a120c74b0d2e) (w 0xa3c146841f06c6 0x4943fd844f0482 0x90634b874b0df6 0x27cc09c849f19b5))) (q (q (w 0x145a09cc069041e 0x101610e8363873a 0x4e43aa449388ae 0x108c21384250c2e) (w 0xab409287630482 0xfb45a182d1090e 0x1cc4008876904e2 0x1b3434b874b0df6)) (q (w 0x26c07e80e701fe 0x64053828b003e 0x317c44542418a92 0x175c480832b08c2) (w 0x113c1f589f512b6 0x14041b8838d1392 0x11bc26086f90c6e 0x10a4613857911e2))))) (q (q (q (q (w 0x4e224ac1f90562 0x2d0c47884870846 0x274424a80110ed2 0x7fc2988b4b0b52) (w 0x39c12081f90402 0xa2c00f809b01fa 0x462a48019014e 0x241c16a81530cf5)) (q (w 0x23c424a87688273 0x14c45a585a913a2 0x4e40fc820103fe 0x3f400887e515e6) (w 0xa2c00f80190136 0x14f453d4011814e 0x1144385860d07ca 0x9b41658beb0b66))) (q (q (w 0x1a142a7856d04ce 0x1c2a04dc2ad0e06 0x2bd409cc52714f6 0x13cc24384c10aca) (w 0x9061f1844d09ea 0x5d40d2809d1019 0x7a40f3800d02f6 0x1b9c037807900fa)) (q (w 0xdc445f87030d0a 0x56c3128241089e 0xab437f809b0f26 0x149c53d42418e12) (w 0x30c409c85828a73 0x56c10786248a7b 0x26c12082d7187e 0x1bfc29e85df0846)))) (q (q (q (w 0x2fac09c85688137 0x273404d82d104ce 0x199c37f853d0882 0x2e9a04dcb470d72) (w 0x149c396821d17de 0x99c260858115ea 0x4e605e88d3167e 0x11442298a411191)) (q (w 0x90613682cb0b2e 0xb5c0ad8a270c51 0xab409c872b0482 0x4e637586890e4a) (w 0x4e421184f90b09 0x1d1437a82408273 0x13e613380bd0d22 0x17a60f2828d04a1))) (q (q (w 0x13d423683eb1221 0x184e1bd88d3167e 0xd4420f804300bd 0x27d42ec84cb0656) (w 0x10e22683eb07ca 0x79c1cb82910839 0xddc02fccb90bb2 0x1814021844f06e6)) (q (w 0x16442d885970b3a 0x5d430987450dea 0x56c2f4816902fa 0x153c2b684f905ae) (w 0x33821a8c2ad168e 0xf8c2b4854519c6 0x132e13382cb08a2 0x10c16d82dd06d1)))))) (q (q (q (q (q (w 0xb7c1ed4043889a 0xddc02f84f985b6 0x1814021844f06e6 0x16442d885970b3a) (w 0x134426d874280bf 0x11b43168741163e 0x5f40ba805f08d2 0xb5c2f4815b02d2)) (q (w 0x15b41a884e90996 0x184e09c82ad168e 0x1d7c316c4d30eb1 0x130453d878711a6) (w 0x30c42c185850a4e 0x4e609c86130846 0x184e31489b90e55 0x44c08880d11505))) (q (q (w 0xe7441d8c570a2e 0x26e431a4841843a 0x2fac30988410ebe 0x2f42248b3e8c27) (w 0x99c13682690c26 0x4e416a82d102b6 0x56c0ba805e8273 0x90427482d70bd2)) (q (w 0xab45a3856d06a2 0x160c29c867686a3 0x210433b46139862 0x99c136826914f2) (w 0x184c211835105a2 0x19ac337865d0cca 0x1b1a09ccb470272 0xd4613384cb017a)))) (q (q (q (w 0x1b244808897134d 0x2bd43628ce30a4e 0x2cfc26089f50b02 0x1b1a265c37b11a6) (w 0x56c30f84cb144e 0x1b121a8c35105ae 0x13043c388d316a2 0xb441338ce08c27)) (q (w 0x110426583510d8e 0x16042c285450846 0x4e435e86610c26 0x640538b470136) (w 0xabc4e1409b8a92 0x1114333854502a6 0x30fc3ed84230bbe 0x1ae438486250a7a))) (q (q (w 0x1bac3c041398dfe 0x1e021a8c7250d12 0x132e34887450dea 0x132c29ec4e10a01) (w 0x29041f2837106e6 0xab4166845108a6 0x19960fd820103f2 0x1cac33e85451285)) (q (w 0xc0c3ab48bf8c52 0x9a453f48c99156 0x874420829503ba 0x23243af484183f6) (w 0x232e45f85ef1193 0x1bdc3a383e51965 0x11442298a410d26 0x241e13382cf14f2))))) (q (q (q (q (w 0x19dc45583030ce5 0xb4c13489069157 0x210446588ab02a6 0x4e445f81fb0cca) (w 0x19960fc820103fe 0x29ec3c3862d1191 0x160c2c285270982 0x22fc33284231862)) (q (w 0x7e410081ff0272 0x184c5e286c68c5b 0x7fc09c88bf0c5a 0x6404d81f90402) (w 0x29c145801f014e 0x5d44aa409b8022 0x17a44c582ad02fa 0x106c227830f05a2))) (q (q (w 0x4e65a183ed193e 0x7e410088f50e11 0x1ae438688350272 0x4e637386850e06) (w 0x265c22b8c2f0ea5 0x29ec3ad87651202 0x149c21189f50882 0x16042c2872f0cf2)) (q (w 0x234c59f84c107da 0x2552316cb4706f6 0xab40be81750ff6 0x20a416885e90836) (w 0x1a2439788151686 0x1a54120441b8e4a 0x90613886f90e92 0x5d402f846f0f8d)))) (q (q (q (w 0xb5c2f4815b02d2 0x17e1568b470482 0x13043c3878318fd 0x9062c185850a4e) (w 0x32e4268879d18fd 0x10c24d844f133e 0x165c2ce86050bfe 0x2d1c2c885b10b5e)) (q (w 0x1be4134826d05aa 0x18dc3b086950e92 0x9c42ef83050bc6 0x904211805f05a2) (w 0x17c16885d50ada 0x18b420d82410846 0x10e5a381390ada 0x108c2ac886b089d))) (q (q (w 0x16042c286c70a4e 0x1eec3658613167e 0x10e09c80430d7a 0x17e39788f50e55) (w 0x1be43a486951955 0xfb420dc3e506e6 0xb3422884531482 0x290420d44d1855a)) (q (w 0x9c4134845108a6 0x126c4cf441b859e 0x177c2ff89c7060a 0x18dc33c85af087e) (w 0x126e3a486950ec2 0x17cc24b839711b1 0x28cc2d783730bfe 0x32fc22786910dea)))))))) (q (q (q (q (q (w 0xfb45a188f50ff6 0x7fc10081f90936 0x2a1a24bc42303f6 0xb4c0a98497042a) (w 0x90421184d10836 0x17e10081f900be 0x80402f8ad70d8d 0x4404d81390086)) (q (w 0x29c145801f0032 0x10e03780968023 0x2fe44dc8b151615 0x1c4524800d0c72) (w 0x1f94387875d0232 0x43405882970562 0x7a40d1806f028e 0x98c0b9847303ca))) (q (q (w 0xa0c06e82610426 0x1d8c4dc863880bf 0x19d204dc2b10fca 0x1d8c39585f700d6) (w 0xbb4452856a80d7 0xac03588110d56 0x84c14b810d028e 0xa0c06e826304c2)) (q (w 0x7e410081ff0136 0x152400c828300be 0x133202fc011014e 0x1ae227857906e6) (w 0x26e1bd812509e9 0x18e2058c06903b1 0x7a40d18071132a 0x374131817303ca)))) (q (q (q (w 0x336431c41258e1e 0xb5c2af815b090e 0x26c3b1812504ce 0x1c3c3ae876907da) (w 0x1a5c3a586fb0e62 0x11cc15682b10fca 0x1a6414b409b81ba 0x9840b9821303d2)) (q (w 0x496168826704c6 0x176204dc0dd0136 0x13445208427084a 0x1bec398870f0b2e) (w 0xb3415886970e96 0x2d0209cc1fb055a 0x1c24214855507da 0x90637f870d0e1e))) (q (q (w 0x5c445485e712d1 0x14d429984870b22 0xfb4283855d0abe 0x1cbc5b2872b074e) (w 0xe9e39286890dd6 0x1a41958c05025d 0x27d433c85d70182 0x113c177815307d6)) (q (w 0xdc41c689c908a6 0x18dc3b08501128e 0x30626084290df2 0xdc41b985010995) (w 0x1fec29a8533089e 0x11bc26080c107da 0xe9c2148c270af2 0xdc442940c183f2))))) (q (q (q (q (w 0x114422782cf0837 0x29042f9449783f2 0x1d7224dc2cf19ce 0x13fc260878719b2) (w 0x109424d855f090e 0x1d8c1f68497084e 0x1bec39887690c72 0x90406086970e96)) (q (w 0x8040ff81fb0272 0x6402f809b03f2 0x29c145801f0a92 0x24f42af405f8022) (w 0x113c16583850702 0x249a04dc3ed08a2 0x149c260855903fa 0x109c21285830b0a))) (q (q (w 0x26e1f6809b0846 0xa2c5a386090ccd 0x1c2442886248183 0x3040fc820103fe) (w 0x2fac3af40c181ba 0x4e639586751076 0x19ac3948a7718f1 0x2fac11b45338506)) (q (w 0x4e4299883b0fd2 0x51c08680b7052e 0x11cc0f4851d00de 0x98c0b9828b168e) (w 0x37414182610426 0xa4448781468a3b 0x4e61578139021a 0x19d40158cdd0019)))) (q (w 0x4340878147115e 0x1cac42a8139052e 0x984109826302e6 0x4e610080dd0506) (w 0x299c8510c51 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14794586003383372562438),(8,846776797181976673),(9,5354796319609718360676985978626062),(10,12483739734),(12,1425454),(15,1523798),(20,101167351849095),(22,127008760782983),(25,1044962122311057582),(28,1139540462124204220),(33,7674638256168252833807),(39,6494024117452704669832),(40,102816284008587),(47,1135010471868571745),(53,1393949039022843952076290629080174433856192546),(71,114908562792582),(74,2434166482140530021328044186452002),(77,189334250086883387279989942410304042211302831198429218),(81,85768417165345),(83,95667780067386),(84,65289816507427531120648328),(88,8707709976289287053457),(90,1085497268072161446),(94,75262421181789881621930032),(96,42041886139827922301768085790708424751),(106,139104933011682),(108,707149264204210315),(125,9298280462788378198048),(126,76171477040490661674442799),(127,5030488229662425066723045213077551),(146,55314259881045805213548591),(147,58829979697227),(156,2821383228732230501805489139002552808236261423),(166,134156727894228),(184,1819509228529057826),(193,10846928735012546469894),(194,10847144907794660253702),(195,9335169523762765553852),(205,891353100192596835057327996998),(214,19949416053143155257720838),(215,436899197002973213),(221,463919145969901590),(222,103366643761309),(254,544997684566941737),(257,30239321489425),(269,343046001181160773924460318805454397767727),(273,14757656497436332810258),(274,282280554316432100969234645032),(275,42041886280947644289544189334855802928),(281,116010960470195),(286,112434676557185976996888658),(288,623996737333155335066775683121),(295,6899911046514861105305),(309,15089981642828732096546),(335,467997858921166793653707210799),(345,562982392705753130),(350,307039355139028688265290203164),(371,14794739153262386675778),(382,98531217830747915955060808),(383,12027736550504451858438),(385,76473745663652073382305871),(389,1139544311153205436),(393,1121528814205984944),(396,127008761258150),(398,136903225057464),(399,1139543212648005808),(402,119306676412550),(411,23019988986497381301572378148670201634036929388584),(412,9298276005921082015792),(413,436897547668758560),(422,4611951761045194137642),(424,3320792277422692532264),(427,129207784546474),(431,134156727779427),(432,720662262310920334),(433,517967839324987442),(465,13282196222757367849000),(466,1139543212648169648),(467,41875712214325418934103061758996783144),(468,102158438020457321854566470),(472,79170608947215),(473,112434676557185976996626482),(476,563012079788089376),(478,544988887400505376),(481,134704336044232),(512,2434136767347830231678982132613144),(514,4243192539750297198647),(518,16644776088),(519,20605488388510002600252167781001789506),(525,8892123343588780810296),(542,2515266406971510306941989988876316),(557,194620672491619),(558,194621209362531),(559,194621209395299),(569,55314259881071643736801327),(584,544992186337779753),(585,8375339773454902059063),(586,188591443217915285214978728869380407765045411165118480),(587,8891875632415404392497),(588,1085489020795486384),(589,164713282907290686276089434656663308476450),(591,1085494517279621265),(595,9150670557827942711496),(607,1058470169796755611),(612,3948044634570407501871),(613,72539681625894416395173928),(614,277331515939669825596508405794),(615,307042076882518961542083969090),(616,5030277769881739569335454855995439),(622,129206375235754),(623,9335137985368885264541),(630,4464621025927824343072),(635,1080992561818869838),(636,5906292803),(637,72846377854976078946623630),(644,4169401059855294529565),(652,6493974576207536177288),(654,2821383220092147060203926714508222470774194223),(664,76171477301746170581098543),(665,42041886283431687532293696941904838672),(667,13724936103172250681428),(668,9039422560108445917239),(669,13724936101522781667380),(670,139104395854000),(675,1117027414004564156),(676,11678261401),(688,76473745654662473696542925),(701,9335174027911947329752),(708,14351864145614343323654),(709,73450914551734946742902844),(710,14499438098204019736582),(711,163425615864559321056148537350),(712,1747451634491129890),(713,14942159955973048975366),(714,15089733908562725388294),(715,1842027226665910306),(716,1139543209493790865),(717,3350793),(719,3186959),(720,15772238001),(723,56523185718672083380461606),(724,623996742092798117550529847343),(725,3350811),(726,3318049),(729,1805998429646946338),(730,1121528812595183792),(731,3187043),(732,846779546028261515),(733,3186983),(734,3350823),(735,5771632657),(736,792729753094414482),(737,14352080331592878678034),(738,9187564043226314031257),(739,1135043453593067613),(741,102816283861146),(742,1090000867430719627),(743,2028448957264014187361744988487686),(744,3187015),(745,14647165200672710262850),(746,1116992773615460380),(747,277331515939669829996165791810),(748,15052993570294320398402),(749,3285347),(750,12064621030353373036610),(751,139103053611165),(752,2776769478864654103287409202371185941663776802),(755,3187027),(756,18438295717155611565482022),(758,132505379938449),(759,1139543209493790877),(760,391843957598208019),(761,14942313105852063088706),(762,3948067152569081397327),(763,562999985160208413),(764,32439351377949),(771,8707921660860506628166),(772,626472922373686479585094639769),(773,1085489020191482032),(778,85771571437601),(779,299613227610234533880162320418),(815,56826413149136933286699046),(830,139104597450940),(845,1139544861982654621),(851,563013181447299101),(852,9335174029561080512725),(853,9187564044322335940742),(854,139104597401788),(856,51132592922694),(949,124802355322930),(950,508960089509019718),(951,1117024657036886086),(952,14832836817),(953,1117019159009239136),(954,846779546229465235),(955,1094503917638443208),(956,544999334170386520),(957,66528238821401),(958,8855473062466563088465),(959,6936818046562217615494),(960,247613398103517356856889901090),(962,119311240405195),(963,3984978655114472939567),(964,1058448728514674830),(965,1089973376754573351),(966,463901001410535466),(967,828762948495417479),(968,1094478076094898346),(969,62126165450784),(970,1080949679992873053),(971,1080949679992578107),(972,121502545084448),(973,6752310054181652938822),(974,481917598943272974),(975,544988887064903712),(976,9187523484982486728736),(977,1094477525801844870),(978,66524144877606),(979,68723436617776),(980,109962371203209),(981,8560077448862814265434),(982,1062978716488294539),(983,16980541611),(984,1139543212648366288),(985,1139547611231568050),(986,1040432131049119914),(987,136351656362041),(988,1040432131183337622),(989,136351656386614),(990,136351656443961),(991,1121496924475826326),(992,14315123807345938333762),(993,1139547611231617208),(994,8966171565502290649238),(996,102814740201606),(997,12550627462),(998,1062978718233223343),(999,1139547611231699122),(1000,1094504467595583658),(1001,9298280537558256320614),(1002,517964540790104090),(1003,1139547611231748312),(1004,1121524407836917846),(1005,1139543210634641553),(1006,1044962120432017583),(1007,1040432130981970062),(1008,1035891143059628115),(1009,1089997560506671187),(1010,138548934582331),(1011,68722698223645),(1013,544997684231585830),(1014,14832328853),(1015,1053905541636317280),(1016,842274297670402223),(1017,1117025214578606256),(1018,102816686727315),(1019,842274297670213779),(1020,132505715417264),(1021,544988887400439881),(1022,1012659133566734209357168435218),(1023,16912711773),(1024,15772238013),(1025,4612167953619255418909),(1026,30789479956497),(1027,132502963200105),(1028,626470504595802672282905280568),(1029,2028404386284037923460473700827142),(1030,247607957051741242705001398278),(1031,31240650976490800638201225251018629158),(1032,75264524520489134165532822),(1033,544998782736703544),(1034,136351656394809),(1035,55616491363022193669849224),(1036,136351656902713),(1037,9150639005139001606187),(1038,132505110683753),(1039,563016481593065532),(1040,463924642386993199),(1041,8891875632415135498265),(1042,1085497266260017296),(1043,129207784038539),(1044,66524144861216),(1045,544997684231733304),(1046,1139543212648317098),(1047,131947838185489),(1048,139102985822269),(1049,1139544862318485724),(1051,338961617621986868136570415024604266766383),(1052,139102986403957),(1053,76471494584361000857124890),(1054,12685009038),(1055,517946946456313882),(1057,139102986403949),(1058,1085497268072218825),(1059,7545932871587363591546438876299346),(1060,131947905556497),(1061,282280555275775397087943393307),(1062,626470504595802672282905272376),(1063,128100017651782),(1064,5132066196707969669469445427478673),(1066,131953073455153),(1067,1080943079164600352),(1068,91812979466262),(1069,563012083009683516),(1070,563012083009585200),(1071,121510599155912),(1072,66524480462880),(1073,9298280542513307254996),(1074,4612231017210057261081),(1075,594263812812422076239380004913),(1076,136903694680169),(1078,129204361674891),(1079,12550815898),(1080,134156727500899),(1081,1094477526070509718),(1082,136905573728361),(1083,1094477526070542490),(1084,139104059367485),(1085,1139543212648243404),(1086,594280736224122446237604962351),(1087,14564253830),(1088,508960090112655377),(1089,133605831188693),(1090,1002761658545695085601533558850),(1091,1094498968359362743),(1092,563016481593032760),(1093,563003285842837578),(1094,2028466290842674116885172300431366),(1095,1094503917570801798),(1096,16980541660),(1097,68723235094557),(1098,4243192534800615694363),(1099,100063276326966),(1100,563012083009732682),(1101,1121528813870252208),(1102,2028466291749516060052333485178886),(1103,8892267458776856264729),(1104,481939042305957930),(1105,1040427732666998930),(1107,132506923581644),(1110,693638465322098830),(1111,693638465322098827),(1112,9187577559523492823249),(1113,53330340937753),(1114,132506990280809),(1115,1121530463808970968),(1116,508966138500882511),(1117,132506923434129),(1118,436896998114123801),(1120,69517071955980309653545007),(1121,121502545149984),(1122,563003285641101341),(1123,563003285842886688),(1126,98414009008210),(1127,53332488683545),(1128,436899746759024689),(1129,508966138030972975),(1130,414381198463688733),(1131,1035929081647349934),(1132,463919145969926223),(1133,1139547611231781084),(1134,1139547609688015048),(1135,544997684231815238),(1136,517972787999858726),(1137,127558852821192),(1138,127007015641187),(1139,129758144053323),(1140,914281307998478365),(1141,508960090381549647),(1142,9187041551993266470944),(1143,9298280542513844240568),(1144,72844274430684240938721335),(1145,133605831123122),(1147,4169428084752130891850),(1148,508963939007717424),(1149,1085496716571312273),(1150,4612194984016132972623),(1151,1121528814205984976),(1152,129758144512204),(1153,98531217821736868208263240),(1154,72846303928360151267745866),(1156,9335147008513407770828),(1157,68723436568618),(1158,53330005327897),(1159,78618235846694),(1160,297137347494842340577020018722),(1161,76169041687463665823301664),(1162,62129655382033),(1163,4612231017760484450392),(1164,16175136976),(1165,121509726724252),(1166,103366643826845),(1167,9187573055923462799573),(1168,110016824881923523581935690),(1169,100615448510598),(1170,12282159242),(1172,463924643528040486),(1173,139104060407965),(1174,15089909585234358575138),(1175,73448811145482248806547516),(1176,85218258731082),(1177,133603012305043),(1178,11878760480),(1179,616563958609284850484276330528),(1180,75263491412736369298186390),(1181,15089945614031377539106),(1183,9150125545847710285841),(1184,6752183897313234911246),(1185,1121528812594921617),(1186,103366643761291),(1187,132506990485680),(1188,126455515504783),(1189,16617195862012337906097615151594356742),(1190,2028466291749552967052931537059858),(1191,2434166482744992868098160277864488),(1192,1139543212648317132),(1194,277330306866276256178634031138),(1195,2535581007851665260734022372622370),(1196,563012083009781840),(1198,1121528813870399688),(1199,1094507216374653132),(1200,136903694680181),(1201,9187451394952519974969),(1202,68723436552224),(1203,468430992672743503),(1205,4280162584141565976599),(1206,481935743771099215),(1207,11878727712),(1208,297140974715023048830643142690),(1209,87970459901975),(1210,136128068501605072126751667837006543773702),(1211,1062978719844114637),(1212,53332488683549),(1213,601692660903840130614291816495),(1214,20771621605574722358532351492748804162),(1215,396364601266618375),(1216,4243215057748501389391),(1217,1121529913046376658),(1218,563013732679901276),(1219,307042983687564127608225726498),(1220,16644776141),(1222,117570471157442691406618630),(1223,1094504467595583690),(1224,4464621029227030569039),(1225,1094477525197996179),(1227,1094504467595583709),(1228,9335147005764091478195),(1229,8929066404872709161106),(1230,134702590533720),(1231,614087776557536121857010753583),(1232,481939041164943371),(1233,3283912303922983329866),(1234,720660613043462279),(1236,16617195862012337906097615703833329682),(1237,1094477526137757831),(1238,9335043359741414146080),(1239,307044495029306091029836136482),(1240,13282196222757367775281),(1241,12415631392),(1242,114905475416096),(1243,508960090381475872),(1245,8929061901822569136274),(1246,1089998115900416135),(1247,136905573728345),(1248,136905572950073),(1250,12415533088),(1252,563003285574426704),(1253,127558852821209),(1254,136903761952921),(1255,5111783743579114149685031296442415),(1256,343045836812805499781074294340606811840559),(1257,132506990739645),(1258,139103993299146),(1259,68723436617760),(1260,132506990280785),(1261,1139544862318485597),(1262,139104060407995),(1263,139103993299131),(1264,8892375547367540875313),(1265,1089974476467519658),(1266,842273746773524627),(1267,124801482539046),(1268,3837386685927263756335),(1269,139103993299101),(1270,1094503914685292727),(1271,114905475383328),(1272,1085497268139327633),(1275,1121530462130856089),(1276,1094478076094898330),(1277,164713282907293160644531043481120957267997),(1278,517963990832963606),(1279,517963990832963654),(1280,544992735422455841),(1281,139104597016753),(1282,138554908754137),(1283,1135044011537268920),(1285,124801549918246),(1286,414381199000559645),(1288,129207784259727),(1289,9135411188751258165245873797788206449078548275226),(1290,10537361542),(1291,94011465785358),(1292,5771632669),(1293,132506923581627),(1294,1058448728716075162),(1295,1094503917571096746),(1296,96768768458795),(1297,8928908745346887942176),(1298,517972787932577842),(1300,68725651185696),(1301,14315123789751940145186),(1302,16175161519),(1303,53332421574685),(1304,32439150051353),(1305,14905419600110645796898),(1306,6715177846115918069792),(1308,819738701575143457),(1309,133605831155925),(1310,792729752825897095),(1311,1058449279075868826),(1313,132502896590990),(1314,14564352146),(1315,11745411214),(1316,129207784259722),(1317,103366643761299),(1318,132506990543037),(1319,108807751488354105707266086),(1320,130299309342762),(1322,1117025214578606255),(1323,96218677100583),(1324,114912589840528),(1325,98416425255046),(1326,8966135548799832473746),(1327,8929066404873044705419),(1328,1040432681274695830),(1329,132506721845419),(1330,69823804929912089393676462),(1331,83569394008097),(1332,7674633752569430810766),(1333,32438814482449),(1334,544965794635972625),(1335,76473524266694396681207946),(1336,15772434634),(1337,1040450824424702118),(1338,62125561430054),(1341,4280162589091381600311),(1342,129204025663563),(1343,517946396499173414),(1344,508936997617008665),(1345,3652689535766555082758),(1346,2213875028714240466983),(1348,100065759912075),(1349,4888496501716447139873966791254063),(1350,101167352037514),(1351,1035927976296177703),(1352,1098993769745629280),(1353,8966203116541158228113),(1354,10268893322),(1355,100615380688935),(1356,9187577545770603921478),(1357,1053905541636317274),(1358,522480785875066930),(1359,1139547611231699156),(1360,139104597401787),(1361,9335174031210683580598),(1362,463918595744325646),(1363,508963937799503889),(1364,1058470171474722986),(1365,85770296361021),(1366,132506923581610),(1367,15772434619),(1368,1099011915513610422),(1369,508960089509019662),(1370,62129655578671),(1371,846779546095444138),(1372,103366643810479),(1373,1134992874514612256),(1374,1139547061408850107),(1375,1139547061408858300),(1376,824256600088977543),(1377,1135043461848514738),(1378,96217066496138),(1379,132502896558226),(1380,127008760971398),(1381,1058470169796821162),(1382,1094503917571063974),(1383,1099011912359174291),(1384,127008760971335),(1385,1139543759182545066),(1386,1139547061341700271),(1388,139103993348271),(1389,102816082509966),(1391,85221144526906),(1392,1116976276981891161),(1393,837755298839748666),(1394,8634098644228005576842),(1395,1139543212648366256),(1396,1035927981665935530),(1397,309521584144385946649568280610),(1398,481935193277063238),(1399,11745247375),(1400,1139531664621789362),(1402,1139547611231781052),(1403,2028466291749516073564784185065478),(1404,74960964809927532383223956),(1405,842261101517365390),(1406,1058470169796796554),(1407,96768768532615),(1408,1040432681274704047),(1409,1139532215988355272),(1410,481935193277063182),(1411,132506923581615),(1412,12684034080),(1414,117112015749264),(1415,15906234534),(1416,544997684567400496),(1417,544997684567400495),(1418,134705611301043),(1419,65289410570967669760229521),(1420,96768768688143),(1421,481935743771074586),(1422,76471494908633368436072474),(1423,486447590205251631),(1425,1121524415823773900),(1426,517972787932479526),(1427,10201538649),(1428,136349643120727),(1429,132506923163790),(1430,16644243545),(1431,9298212923638247186507),(1432,83569393999950),(1433,1053925882802675799),(1434,1089954680358510679),(1435,1094503917570900114),(1436,1089973376754573478),(1437,127555698098265),(1438,9334899240155627520048),(1439,76471494575357100204613680),(1441,544992736026746935),(1443,53330273763357),(1444,977396031527518352),(1445,76171477306249770208510001),(1446,73146875099735434166681735),(1449,1134986279256858705),(1450,702640713217220636),(1451,130303940485286),(1452,468430991934480422),(1453,132506923171945),(1454,14027415690),(1455,8929260061856313491623),(1456,1135033558256771143),(1457,13097638680887109738530),(1459,75264635363083714307678358),(1460,1094498966211616915),(1461,133602945056915),(1462,792729752087707787),(1463,1117024664487215270),(1464,792729752423284875),(1465,134156727894237),(1466,130304745889946),(1467,824254950284607626),(1468,828762948495360138),(1469,79172421288017),(1470,63228361768982),(1471,133047350132758),(1472,1135040155125456982),(1473,1058449279075877039),(1474,129204428857510),(1475,128103306305670),(1477,522480785270988887),(1478,1139547061408899260),(1479,139104127246514),(1480,1116978477884440669),(1481,544999334170386488),(1482,102815746990234),(1483,1085463728873414798),(1484,2292159898610742275262896285294626),(1485,1139547609755197624),(1486,9298262511619103187123),(1487,103915594236043),(1488,129207784317098),(1489,73448811145479500027363354),(1490,9298280544163245916344),(1491,517946396499173398),(1492,103366643802259),(1493,1035927975088218151),(1494,9187564043226314096814),(1495,1139547611231748280),(1496,8486340006664909479994),(1497,7181434955),(1499,8486322025807343665286),(1500,435807788576083382161075789874),(1501,9187582063123052830896),(1502,96218677297287),(1503,139103993348283),(1504,62126433886240),(1505,265742617134940179),(1506,1139543212715114672),(1509,702614322387746833),(1510,8375285728059813453871),(1512,70730646359605113329934350),(1514,102266796662923),(1515,15906332826),(1516,828762948562706598),(1517,132502896590993),(1518,130307631538351),(1519,1067467471634702478),(1520,6936696433977169379421),(1522,122408351372412926619615298),(1523,15089999657227509891106),(1524,86322065850502),(1526,1067455927836598442),(1530,123315045737123898500644930),(1531,544988886527975456),(1532,1040432681274515591),(1533,837770698042949747),(1534,1116992768917864480),(1535,544999332492484681),(1536,9150666051479267631279),(1537,5839020054),(1539,1040432681274695833),(1540,66498926925102680015872140),(1541,1058442681200525451),(1542,563003285842821152),(1543,127008760971407),(1544,1121530463808970936),(1545,62129386938385),(1546,133605830836370),(1547,436899746691678225),(1548,3288653839),(1550,5313099192975512690720),(1551,4612194978517701885969),(1552,132504641470601),(1553,75264598474125004569256081),(1554,436899197137412125),(1555,563013731606028348),(1556,1094503917571121322),(1557,436899196936232992),(1558,85770296213565),(1559,3800470679781707800623),(1560,1139547611231649980),(1562,139102986404017),(1563,94012271190066),(1565,1121528814138876080),(1566,1139547611231649981),(1569,87971266215951),(1570,481918149437308975),(1572,1121530461325557913),(1573,136905372786877),(1575,9335174031210683621558),(1576,626472924476872042703324315750),(1577,129206375235771),(1578,941308952808382478),(1579,75259875414005870571700246),(1580,211690075019395083),(1581,1121528813870317752),(1582,71031328720392280591245454),(1585,76171476923422911161360416),(1586,9187527987483609186358),(1587,128102769434758),(1588,131951059804241),(1589,9298262516566905512115),(1590,53332354408465),(1591,563003285641101329),(1592,1121530462466408600),(1593,96218677125262),(1594,102816082436238),(1597,463901001410535438),(1601,34760565381070958293868591),(1602,139103993028762),(1603,508960090113040416),(1605,1080943081916399648),(1606,134700644655253),(1607,1134986277444886544),(1608,98410317701146),(1609,4243233072696968011855),(1610,1139547057717436570),(1611,626472924403062515974219817094),(1612,626472922410449320457735430223),(1614,139104395952315),(1616,9150404794860983148576),(1617,626454483856473270054340141088),(1618,134702188167317),(1619,9298239962825848381472),(1622,123314123386407213708361757),(1624,15089887045794939551773),(1627,76171477315286115515064503),(1628,7890085144293779429479474461425679),(1629,136904768684089),(1630,85767141941275),(1631,8121000024),(1632,94011398602766),(1634,1139543212648169617),(1635,1090000315057922230),(1636,76473745627646921299943606),(1637,436899196801646618),(1639,102814874550411),(1641,129207784399002),(1642,707149264137044102),(1643,2535548817784198423396314847182882),(1644,132506923630737),(1647,9335043381186522202257),(1648,9187564032779477254297),(1649,16980222109),(1651,1819520776622514210),(1653,1139547611231772829),(1654,544997681010171936),(1655,6899775871448246394894),(1656,563009331076210741),(1657,75264598429046121972506671),(1658,1121528814138876049),(1660,1139543209426682001),(1661,623997043402050974995499638963),(1662,139102449631389),(1663,1062978718367301770),(1664,9150404784418038702128),(1667,5903651742052110155914)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076487 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e622aac8510c61 0x134c1d2858506e2 0x44403a8a828ab3 0xa6c0f584b50226) (w 0x15642aa81a70662 0x98c0b982ad059a 0x7e414182610426 0x1aaa2cec1fb03fe)) (q (w 0x43457381470056 0x167462282970aaa 0x7e40ff81390a66 0x84c13180c10a3a) (w 0x30606e828304c2 0x114204dc2ad0135 0x108c09cc55d0596 0x160428ec5850a4e))) (q (q (w 0xfb404d870909a6 0x1a14381870d0e0e 0x2cfa04dc6ff0dce 0x14ce397872b07da) (w 0x265c0a3894904c9 0x40c2a387ed0a36 0x56c4808637007a 0x16144db84410bbe)) (q (w 0x19e43ad84cf0b02 0xf94260846d0df2 0x234c1f183ed07d6 0x133e06e856d167e) (w 0x20ec08c8a6f0ebd 0x1bc0d18291028e 0x5cc10981e903ca 0x11cc3ab826304c2)))) (q (q (q (w 0x149c356454781ba 0xfb42a382670aba 0x14cc3b086750eae 0x1472299c0dd08e6) (w 0x1d6c1f6867d09c2 0x146c28987648a3b 0x151e22b85270426 0xb5c0ad820f0c6d)) (q (w 0x251c2a3826104ce 0x19e422085df1202 0x4e22a3c4d301ba 0x149c211854707da) (w 0x147426985810b0a 0x49404d84cf0a66 0x26e06e8b4708e6 0x11542f9852717fd))) (q (q (w 0x10941678ce70b06 0x125c4048423084e 0x1c0c386870907da 0x7e437f86e70d0a) (w 0xb3465141398402 0x16044ce8260899f 0x1e1c62284c10426 0x157416784508a3b)) (q (w 0x16042c285270846 0x133c28e875709b6 0x3743b0872b07da 0x1e1c3ad44cf8402) (w 0x1614260884d0e5e 0xb2426885590846 0x126a268c1f9059a 0x125c4268427084a))))) (q (q (q (q (w 0x1bcc3a1868f07da 0x14760fc875b0e52 0x9940a38173121d 0x311414c8213021a) (w 0xc7c28e4533834e 0x4e426784d10a66 0x30406e809b03f2 0x152400c801100be)) (q (w 0x46053828b003e 0xcda02fc1d509fd 0x1c2435c826d04d2 0x10a4394409b85a2) (w 0x92411240c18eba 0x3040d38c4503ca 0x159c2b58a050a0e 0x13d423684870342))) (q (q (w 0x99c1bd80bd11a6 0xd3209cc2ab05a2 0x1b1c3b18757034e 0x10c55941398272) (w 0x734400832906a6 0x121c2b589cd00da 0xdec05e84f5191e 0x9a42f04043858e)) (q (w 0x1b1c3b1869104da 0x26c09c84ab0086 0xb540ad854f0516 0x10e15582d104ce) (w 0x1aa036c21b0d71 0x9a46138527137e 0x1d0c34780c104da 0x99c362875d0e52)))) (q (q (q (w 0x164c2e4409b85a2 0x9240cc82810d6e 0x1d40b68239014a 0x311414c81e500e6) (w 0x230205ec1a70f3a 0xe3427e88ff090e 0x11bc26641398c52 0x10a4613816b0af2)) (q (w 0xb44134826d069a 0x121c4f487d28437 0x86c31c838d09fa 0x13a416a815b0272) (w 0x73447d421b8682 0x56c26a821b0c3e 0xaac274809b05aa 0x86e0e981308137))) (q (q (w 0x24e41e883cd0282 0x26c4e68ce10ad2 0x10c274806d017a 0xaac07382d104ce) (w 0x10e2a7828b058e 0x84c10e892f0ebd 0x242a036cc450662 0x1d7c10e8a7f03ba)) (q (w 0xb3c0368757106e 0x1cac384842911da 0x1b610086c70ec6 0x3ec35c82cf139d) (w 0x3ee4f4874c8137 0x1ca44f08487093a 0x3382140c6c50eba 0x23cc27f81390ac6)))))) (q (q (q (q (q (w 0x25ec23184c10a42 0x1cc4314872d1846 0x11b45b1845c8273 0xcc43c38a8b096a) (w 0x7e410e82150272 0x84c0b681a703fe 0x24bc44b86c88273 0x1af436683311116)) (q (w 0xa0462282130272 0x2f3439341398136 0x23ec0ea8c4b1202 0x268c44542818c52) (w 0xdc4194844f059f 0x15e426085011002 0xcde0fc82ab0852 0x312c4808bcd0ea9))) (q (q (w 0xcdc31c88fb03aa 0xa060fc81ff0502 0x319426082f90c0d 0x278447d8579090e) (w 0x1af4366861f0852 0x1b404d81390502 0x10c0fc820103fe 0x64145801f0556)) (q (w 0xcfc1aa81308087 0x219c4578801017e 0x64c18988550eae 0x7540e981470056) (w 0x8041098297021a 0x14cc131826103f2 0x10c06e8283024a 0x6414582c70556)))) (q (q (q (w 0x1b607f83388087 0x1da45a1848700bd 0x2d2c2d489d1092a 0x7e410081ff0a62) (w 0x1b615580fd00da 0x245c214853500d5 0x1cac348874507da 0x125a035c7610ec6)) (q (w 0x26e3ad80c107da 0xb3a07ec3a70e61 0xfac37c85d70656 0xdc422789c907da) (w 0x15e423784c10a02 0x336207fc429184e 0x126c2af8139890e 0xfb424b8425084e))) (q (q (w 0x1d2c37d87690c72 0x26c07e80ff0d2e 0x7fc0fd824100d6 0x49429981f90402) (w 0x64021806d01ba 0x29c145801f0a92 0x27ea021c0110556 0x1364624406b82a6)) (q (w 0xb14333406d8afa 0x3f616286728137 0x2ab42328b9b11b5 0x7340e38c4b1286) (w 0x19ac330861b044e 0x2f407e806d058a 0x56c16882670136 0x640738b4705aa))))) (q (q (q (q (w 0x49204dc54f0556 0x6404d80bd81ba 0xb1465e409b8556 0xaac38381a70532) (w 0x1d7c22b87ce81ff 0xcc4109821d096a 0x1cac36381a7188a 0x230435e42278eae)) (q (w 0x3ee07d86c48483 0x17d4236880b0d85 0x31c60180fb0f0e 0xa54086816d028e) (w 0x77c03980750532 0xdc41208bd100de 0x13fc2808313090e 0xaac07f81d5044e))) (q (q (w 0x23a433840fb83f2 0x236c16288010846 0x18bc47d890108ca 0x134c0fc831303fe) (w 0x2a9460c847881ff 0xdc412080ff05f2 0x2b9c1d28313090e 0x1d7a113c1f909a6)) (q (w 0x1b1c2028c2f18a2 0xa060e384ba8483 0xa5413381dd14fd 0x1d7c140821d00da) (w 0x1b1c12084571546 0x80415582270e56 0x24042438a0a80db 0x23ec2698ae702fa)))) (q (q (q (w 0x1ae4312870901fe 0x7e407d806d0dfe 0x1b60fd81ff0402 0x19d207dc5550ead) (w 0x325c395810f0c12 0x4340a3802b01f6 0x7e41458533052e 0x84c13181ff0402)) (q (w 0x1b414180dd04c2 0xaac145801f0136 0x2d0c362409b8032 0x86422e40fb8eb6) (w 0x44c2ca8a830bfa 0x29425a82db05f6 0x17d4576829902da 0x3ec0d38c450662))) (q (q (w 0x13fc280848706e2 0x29fa07dc1fb03f2 0x148207fc21d150a 0x3ea113c51f0466) (w 0x26ba07dc2ab03aa 0x3fc62283bb042a 0x1ca41f688f10aba 0x1c94344872f102a)) (q (w 0x8ce0fd81f90d7a 0x109c20a89870965 0x31144788299042a 0x1ae4383870d034e) (w 0x8cc07d86850e06 0x8040fc856d0556 0x21c43af40fb83f6 0x3fc10984b50a4e))))))) (q (q (q (q (q (q (w 0x69c62283310aba 0x1cac36383ed04e2 0x3ec3b087090eae 0x1d9207dc2010556) (w 0x2d0c4cf840508c2 0x280422a423388ae 0xb3e3dd86cb0483 0x2d0c39782330e19)) (q (w 0xa042438371059e 0x7e42698ae7074a 0x115c230887c8467 0x3fc293875f044e) (w 0x1b1c1f682710aba 0x3ec11987610e12 0x3ee10082ab0516 0x1a3c1f6806b01f9))) (q (q (w 0x1d6c38386f30e86 0xe7446640fd8556 0x118423e876504ca 0x902119c4570fe6) (w 0x8cc397424187da 0xa0424383710482 0x3f42698ae7074a 0xb1433a40fd83f2)) (q (w 0x1d1437a83ed00d6 0x3f43b087090d22 0xaac07d80dd0a66 0xa2c00f81fb0402) (w 0x44021809b0032 0x1752035c549014e 0x2d1c16880bd058a 0x10c04d806b0556)))) (q (q (q (w 0x29c2a480190022 0x251c1e68b028023 0x242021c5810b0a 0x19607b89cd00ca) (w 0x1662035c0bf025d 0x80439c871300da 0x7e435281ff0c56 0x26e089859280db)) (q (w 0x20ec519817b019e 0x14b453f8ba70556 0x29ec20280ff0a16 0x1cdc2438ae6814f) (w 0x15fa07bca8b13d2 0x12d426084571106 0x1c045d981a70f0e 0x1cda07dc5430e46))) (q (q (w 0x127c17780fb1212 0x29c39d80f70e6a 0x1afc036873d0f7a 0x1bb434587330a92) (w 0x1f6c39187010e26 0x7fc31582010e72 0x1b60fc80110d4a 0x130426987870e6d)) (q (w 0x11841b1873a814f 0x115c23e82650426 0x14cc39b87f30502 0x29c27f80430556) (w 0x1f6c03680dd1022 0x8040ff87390c56 0x1c04389854903f2 0x1b600887230d4a))))) (q (q (q (q (w 0xaac1408c450e6d 0x159207bc6a50b02 0x13c426c8487139a 0x29c3c387390e6e) (w 0x149c22b80f70982 0x1a9453d8405043a 0x30bc22b822681ef 0xd7c25a40fd8a7e)) (q (w 0x1cdc5d981a701f6 0x14fc07e8735189e 0x1c0438980f70e76 0x1afc391828b0d4a) (w 0xa342f8859281ef 0x57403881e7034a 0x5ec0ba81710b5a 0xb4415782ad0bd2))) (q (q (w 0x3dc39e87bd1052 0x1a2c39980e70d7e 0x1a9438087130dda 0x144207bc06d0022) (w 0x16dc2f9845b0a56 0x5c42c8837906ea 0x1ce40fe8b1309e6 0xe7455f84c1014e)) (q (w 0x1bb434587330e76 0x1e6a053c73d0d4a 0x240417c8457162a 0x16144cb84410e6a) (w 0x29c26d87010b02 0xab439b866d0c12 0x49423982ab055e 0xa2c35287010e26)))) (q (q (q (w 0x1cd2053c0dd0e46 0x29c07b40fb8b8a 0x1b6008854900da 0x68c39b8a11028d) (w 0x311422b810d018e 0x101441f8c571216 0xac4389839d043a 0x4e439b40a78e46)) (q (w 0x18ac39a8a8b13d2 0x8040ff8cf30e72 0x3de35f86a503f2 0x16dc39a845f185d) (w 0x9b439b85910b16 0x1e9c0d181a704d2 0x29c39d80f7069a 0xac4389868b0e66))) (q (q (w 0x1afc35287010e46 0x117c10a8b62814f 0x5f46178a8b0f4a 0x16b451940fd83f2) (w 0x69c40182b302ba 0x2994538412583fe 0x49439b846111f6 0x1cec07e8735093e)) (q (w 0x7fc07f87390c56 0x340416981f90402 0x1afc053873d0f7a 0x1a2c399854901ce) (w 0x1c8c39f82b10e26 0x44352870100da 0x145410c84cc814f 0x207c1ce8575085a)))))) (q (q (q (q (q (w 0x10541b740fd8a52 0x242c14b857903be 0x2b0c48082130982 0x315428140ff8562) (w 0x11d423d848703c2 0x7e417c80ff08ae 0x3fc4af873481ff 0x204439e80fd0e76)) (q (w 0x1cdc39c862b11f6 0x7e410081ff03f6 0x29c06e80bd0a66 0x1c4c34587330a92) (w 0xac439186a50e02 0x1b6008806d0e7e 0x7fc39c8cf90c55 0x12fa053c1f90402))) (q (q (w 0x169c39b80bd8346 0x11940be8c8303ca 0x1cec38987010e6a 0x10840868c9881fb) (w 0x1cec1ce87371766 0x3fe38987010e46 0x2f60f280bd0b4d 0x496124824d18ad)) (q (w 0x3f407f82c11991 0xb0418140ff8d7e 0x2ac45e687348273 0x14fc09c8737189e) (w 0x1c8c38980a701fe 0x3ea053c6bf0e02 0x1a9439b84671906 0x3ee39d87010e26)))) (q (q (q (w 0x23ec67a8465114d 0x3dc39c862b01f6 0x1c8c0fc820103fe 0x1c4c35f86a50e02) (w 0x13c4243803281ef 0x3ec07fc7390986 0x3ee35f873708ce 0xaac15d8c5d0cd9)) (q (w 0x5cc0928c0f05a2 0x1c4c391839d017a 0x336452c88fe824b 0x101c4e684e318a6) (w 0x255a09cc49d116e 0x15c41bc82d104da 0x331a0f3c4f109ea 0x159c13382d10556))) (q (q (w 0x4e439c81e7090e 0x144410b85270a5e 0x3ec09284570a2e 0x1a2c39d80fd073a) (w 0x29c39f80f70dda 0x1afc35287010e46 0x1ffc2bc40fb8e26 0x169c15584ad0236)) (q (w 0x5f4617880f03ca 0x3fe2e280fe81fb 0x78c44e89310b4d 0x2bb41b582fb05e6) (w 0x1ce424e84fd06e2 0x226426084c70352 0x3fc22b84af096a 0x1ccc5d980fd0e6a))))) (q (q (q (q (w 0x1cfc07b86ed0d16 0x1a943808723014e 0x2f2053c7130d7e 0x3f60be8c2f08ae) (w 0x5cc18c81b91551 0x118455880bd0a82 0x29c39b80fd0e6a 0x1a9438080f701f6)) (q (w 0x1b5c2a487130d7e 0x20e2053c01100da 0x121c211855b0582 0x119c1ce88e312da) (w 0x1cdc38087130e76 0x3de4418c9c817b 0x77c26089d906d5 0x3dc22b84b5095e))) (q (q (w 0x1cdc3ed82ef017a 0x3ee0fc849f0e02 0x28cc25784c70be5 0xf9c1f8853515d6) (w 0x24140fd855f0ab6 0x1cd424f80fb0e7e 0x1ccc39b8bb31516 0x1c0439186ed0d16)) (q (w 0x80439c81f90e26 0x10a07dc1ff0c56 0x10e47d84d30582 0xda417783ad1119) (w 0x3442818371071e 0x954243848f0142 0xbe40be89e90f4a 0x156c472851081ff)))) (q (q (q (w 0x2a4c39d8529073a 0x1cfc07f8735093e 0x18ac07d88fb0086 0x7e410081ff0e72) (w 0x1c04391868b0e66 0x422021c73d0e26 0x36c0138409050e 0x2b2424280bd01ee)) (q (w 0x1ef439e87230632 0x13044cc82a2804f 0x119c25a84af0346 0x9c25440bd88ae) (w 0x2ecc05e83190902 0x1c40ae40278e6e 0x5c408d85ad19de 0x1cfc15d82b90cda))) (q (q (w 0x5f40ba8735004e 0xb44155865f02e6 0x1a2c39980e71052 0x1ef4021873d0e02) (w 0x3f439a40278d7e 0x2f602187130e02 0x120423084b713c5 0x134c39c84f1090e)) (q (w 0x197c0b981870982 0x10c39e82d10556 0x1b5c35286bf017a 0x31740378cee817b) (w 0xaac15d866d0236 0x2f439f882905a2 0x1cf43de8043004e 0x1a942a486bf014e)))))))) (q (q (q (q (q (q (q (w 0x9e008806d0dae 0x8040db829f054d 0x2fe439c8adf001a 0x119c51287350b8a) (w 0x84c3fb86a50e6e 0x984115873b073a 0x1c8c36b80dd0506 0x2f5c25e40438e26)) (q (w 0xa400681c300aa 0x1fdc021824f028e 0x10e06e86d70506 0xe541ce88870e75) (w 0x1bc0a3810d0842 0x1cd423182f906de 0x43458e873a814f 0x1c4c1608c950f8a))) (q (q (w 0x172a05ec72301ba 0x14543ff810d0426 0xe74294896d0842 0x63c56f886e81ef) (w 0x3dc39d822b10e6 0x2ecc05380bd0e7e 0x1c0439187130e6e 0x10c39e80dd0dae)) (q (w 0x442a4806d004e 0x2af416089ec814f 0x3de2328aae817b 0x21cc561817313cd) (w 0xbe406e80f70456 0x2f438087130e6a 0x3ee0ea84ba81ef 0x144410984571595)))) (q (q (q (w 0x1cec1ce85290a2a 0x6e405e873f196e 0x10c39e80a701ee 0x1c8c03686d7004e) (w 0x462a480110e26 0x1602013c1110135 0x2b42021c5270556 0x5f4470406d82e6)) (q (w 0x29e63885828137 0x2f632383ff0e19 0xdf431b83ff0c31 0x3de2288453017a) (w 0x3f650f81cb131d 0x3fe32d83ff0ed1 0x1154228842916a5 0x3dc21480fe824b))) (q (q (w 0x196c1f7872081ff 0x3fe07f81248273 0x15e2092c3ef0ca1 0x61e387815d89ee) (w 0x4bc09a83cf0185 0x1cc45708c6e8353 0x3de07b80ff191e 0x3fe37281a70eb9)) (q (w 0xe041c283f90bb1 0x79e57186d483c7 0x2ce20fec37b0c8d 0x217210ac8d716be) (w 0xfbc38d42338712 0x2ccc38c42418caa 0x190c1f786d2849f 0x18ec1f786688503))))) (q (q (q (q (w 0x340c78a8c853f 0x139c1ad8bde8567 0x25c1908040859f 0x8c04740418122) (w 0x47608e8cce811f 0x1dd2181c15f06c1 0x11ac48843218166 0xce62368986866f)) (q (w 0x250a1a6ccbf081d 0xb142f7435f841e 0x19607a806486c3 0x1ba207ac2eb1619) (w 0xd8e16d86f713fe 0x19ea1c6c4c30e6d 0x1ffc40f43a5821e 0xe9e39e873b0e7e))) (q (q (w 0x27f41d6c2f90e4d 0xdfc55243cf87be 0x19c40878726880f 0x11b6114800c881f) (w 0x11ce36983ed0dad 0xfa002c0050445 0xfb439042239842 0xfb439c44958e7e)) (q (w 0x1b8a24bc7610e36 0x10ac397447388e6 0x9640d881f08937 0x1ee03d8c0a8953) (w 0x12de0f981c90081 0x148a25fc1590c85 0x2f9c2ec44cd879a 0x13461bd8aec899f)))) (q (q (q (w 0x6dc26ac2c1054d 0x138e50b82a889b3 0x139e161846d0549 0xc9608283250201) (w 0x2e6227bc2ab1365 0xa5c1c283af0472 0x309416984511996 0x10ac5a3810f035e)) (q (w 0x33c416943af855e 0x142e1e8813689fb 0x145a28ec2f90e15 0x2942298c16d02de) (w 0xe7451245338346 0xf7c28e87508a6b 0x31b4314451d93fa 0x152605b8b688a8f))) (q (q (w 0x15560ad81590c31 0x216a2acc4591141 0x55430d45718576 0x604406457d8296) (w 0x187c60986c68b17 0x12744e545998d72 0x1c6c2b887208b3b 0x161a2b8c6690e32)) (q (w 0x2c6c39845879162 0x1cc22d3c75d0e1e 0xd5419e43a5874a 0x1c040ad86248b53) (w 0x16be0ad86288b5b 0x216a2d8c15b0c61 0x130c2598b1b0522 0x17260ac86528b8b)))))) (q (q (q (q (q (w 0x172e0878c911745 0x110e17482eb0885 0x18aa2d8c5b10e6d 0x15562aa864d02aa) (w 0x182a0f5c17d03d5 0xd542d085d786b2 0x171619885c48bc3 0x95215ac2b50b95)) (q (w 0x1ce22e5c27302f2 0xdec395438d871a 0xcc444c45e38dfe 0x17262e487368bd3) (w 0x1cdc3368bb311a9 0x17c610681f48bdf 0x246a2fec20d093d 0x54c33545ff85d2))) (q (q (w 0x182610082d08c0f 0x19d2305cb5709fd 0x114405188eb02a6 0x186e616870e8c27) (w 0x1332316c26f0c95 0x6c415343c18782 0x197e0c68a3c899b 0x1d5a332c7a310dd)) (q (w 0xdbc1b6833106f6 0xe361c6873e8d33 0xb4c0fc82ab156d 0xd741aa87cc8d57) (w 0x1b4e0d188a08d5b 0x1c02355c6ab05ad 0x54c39c40a38146 0x15c3c847758cea)))) (q (q (q (w 0x13845d2478393f2 0x1e1e1898c11093a 0xaa22dccb9f0b71 0x7cc0a187f10952) (w 0x1e6603886388953 0x1e6e1988bd10e31 0x13d23cec173149d 0xff42ec47c5866e)) (q (w 0x1e404847c787f2 0x7e458080188fb7 0xb545e082d304ce 0x2b240da84668fd3) (w 0x1fb6104865f03e2 0xe04229834f09e5 0x1fc643484f0869f 0x15ac2b484a30785))) (q (q (w 0x165c5f384fc8787 0x138452644fd97ea 0x200e2a288b68fef 0x202647f81d11135) (w 0xcda405c429182d 0x1fe408143378342 0x203e1f6844e901b 0x290a096c12d0125)) (q (w 0x2c5b648118106 0x18408c8130902b 0x20de0d3829a906b 0x20e60ac80110cad) (w 0x2f9a1d7c153075d 0x65e16b82d3032e 0x1f3435685cd067d 0x136c4ef8bbf190a))))) (q (q (q (q (w 0x1ab641c873a8b9b 0x98c130818908d9 0x95c03683e08f9b 0xe541ce8a9080db) (w 0xbe424187349073 0xe74210483b85e2 0x213665281049083 0x290a428c355067d)) (q (w 0xcfa429c20b14c6 0x1142c448678016 0x15ee2bd850490d3 0x1a7a435c4e11255) (w 0x18942d6820b100a 0x200c270835f0626 0x1362401cc5b04ce 0xe741f044d98242))) (q (q (w 0x1b5c2fc866c90e3 0x2266269803890fb 0x2012452c3ef08a9 0xd4c480415582aa) (w 0x2cc446748a78972 0x161400884230c8e 0x140438087f70416 0x52c584867c9153)) (q (w 0xa0c34d86470cce 0x15942b484a304ce 0x55431248ab89c2 0x22be583835f0d3e) (w 0xce40fd817703c9 0x69c58f84b5068e 0x199c2be85f882ef 0x1a7c105835f06c2)))) (q (q (q (w 0x1164289821902ee 0x13a42b688af0e0e 0x82c55c43398d0a 0x84c2b188d6868f) (w 0x83c2f685130af6 0x1c1c22c81550c4a 0x1a7c2708585115e 0xce436882c1068e)) (q (w 0x151429f84650e16 0x55638288ab0a4e 0x178419cc1c70b09 0x22a22bdc4e1105a) (w 0x15ac25184e10072 0x15f6401815504ce 0x5dc34f879d17b1 0x15f40e682c10da2))) (q (q (w 0xbbc2bd870708b2 0x15ac2cb84a30c06 0x554133827b04ee 0x1c0c274856d0a9e) (w 0x1c2c2a287050d0a 0x200c455853f08ca 0x11643c5847682ab 0x84c28941778e16)) (q (w 0x5dc160834711ae 0xbbc2bd870708b2 0xa0c2b584870946 0x149c38281550c8e) (w 0x14fc38584650a8a 0x1bf20aac8031156 0x99c23a825307b2 0x149c2b28569090e))))))) (q (q (q (q (q (q (w 0x1c1410e85130a2e 0x5de40181550d72 0x1bf22bdc2c10b05 0x149c28886ff073a) (w 0x14cc2c0457d8e16 0x1a7c16982ab0d56 0x11dc2ef8bab0146 0x15a424384a304ce)) (q (w 0x1b442be857b0aca 0x554382870b02ee 0xb0411841779006 0x147c29080bb0cfa) (w 0x5da05dc1550a7e 0x118c05d870b08b2 0x2ee40187050956 0x12e402d88510671))) (q (q (w 0x1c1c02dc4d3105a 0x1a6c05141778176 0x99c25182ab05a6 0x1f0c3eb853f15ea) (w 0x1c1c269817708ca 0x11fa05dc8030176 0xad20bbc8e3062a 0x6d463942b5885e)) (q (w 0xce63cd836a862b 0x3ea217c39d0a29 0x20456d40fb836a 0x15f600885338236) (w 0x19a438981590c92 0x189a2f0c01f1432 0x341a2dfc5e10b7e 0x7e441445e18606)))) (q (q (q (w 0x15f62be80148d37 0x130c39082c115e9 0x27142b4478b8982 0x15f4324479b8b7e) (w 0x200e008840a8f3b 0xd1a454c2850ad5 0x273414248ab9896 0x9a421d8970915f)) (q (w 0x81444985710aea 0xb04334872105aa 0x1a1c38a82bf0f16 0x153c27485070b7e) (w 0x3ea21dc7190556 0x5435d843b08c2 0x10ee2df8bc081f7 0x3ee15580fb0d42))) (q (q (w 0xcc61485411645 0x22c623081b91562 0x165c27886030745 0x2f0416b82b904da) (w 0x31c215cc20110ba 0xe8e29f87c3139a 0xd741d188af0f35 0x1c8429f8c3115ea)) (q (w 0x22c438c878b0572 0x1c5400a86a10402 0x11c435d85bf0d0e 0x1c4a15cc0fb0a9e) (w 0x1c64390885d0712 0x189c3e8878b95ea 0x17040fc820903a2 0xae42668ba90362))))) (q (q (q (q (w 0x2ff207dc01501f6 0x6215cc5bf0556 0x17062df8ced0362 0x1aaa3cdcced0d41) (w 0x1e6c38f85bf0b82 0x5435d85bf0f6e 0x2e0a07dc0fb0e3e 0x1aaa2e0c1d503a2)) (q (w 0x540d885bf0f6e 0x189c25d878a8f37 0x7e40e6820903a2 0x540d8879b15d2) (w 0x307c389478b81f6 0x2c543888aa10e42 0x73410482a30c4e 0x5423181bf0b7e))) (q (q (w 0x6fc57480fb0f16 0x3ec00a878b08c6 0x1924100890c8f17 0x1a8435d87130022) (w 0x78e0f1845290bb 0x26da457c0110c91 0x16fc37e87110852 0x19a4137879c9163)) (q (w 0x1aec2df87e705ae 0x1f9e1c484528f3b 0x1c4a45fc1bf0d55 0x23062df83e3190e) (w 0x232642e878b0e39 0x2ba425d847d0ad5 0x278c0e681d503e2 0x99c00a885d037e)))) (q (q (q (w 0xb243f848cb8f6e 0x130c2b485270aea 0x1edc13388cb0e32 0xb2646485070e42) (w 0xb243f8c8c10df9 0x22e426089dc8593 0xdec22a84010622 0x108c21984370dfa)) (q (w 0x16fc3748715002a 0x1aec13782c904e2 0x10cc4db86fc8867 0x10ce33485bf0e26) (w 0x189c10382bd05a9 0x15b421981230afa 0x9b413486490592 0x16fc343871504de))) (q (q (w 0x10ce00a828b0d76 0xaf421bc23b04a1 0x48c16982d7040a 0xa2c2df86870e2a) (w 0xe6c2f948c18ada 0x332c229841d070a 0x43438887130856 0x5c41288213054a)) (q (w 0xb5c15582b7040a 0x1ba4343871505a6 0x10cc46086690b7e 0xe6e00a86bb1192) (w 0xe6c39088b10e25 0x1c4428487128737 0x15c2219c5bf0dfa 0x142633487210872)))))) (q (q (q (q (q (w 0x189c2be87130582 0xb5413782070c92 0x16fc00a82ab05a6 0x15c625584e90d76) (w 0x5442e81b113c5 0x1aa456783aa9163 0x3ec29f84630a3e 0x12ac27487f11162)) (q (w 0xe0422940fb802a 0x5c42cb85f3195a 0x8141fb83fb056e 0x1edc41484ed05a6) (w 0x1ba434387150e3e 0x233a15bc6bb0b7e 0xff422a41e383c6 0x3ec15b4385870a))) (q (q (w 0x2040a340fb8ae2 0x31c08d8161056f 0x81415e823b04a6 0x1924137890d05a6) (w 0x1c5407d86690afa 0xa2c35d85bf0d0e 0x3ee2b6801510ba 0x81c1c48b3d0fcd)) (q (w 0x16fc07d86270713 0x81c11940fb8ae2 0x78c1c284fc8467 0x9bc4868197040a) (w 0x8cc313857d0c92 0x3ec39085090986 0x16fc37486870e2a 0x12ac1cd84e90d76)))) (q (q (q (w 0xb2416b40fb8e26 0x6fc0f881f90b7e 0x1c641cd8173002a 0x1c642e6885d01f6) (w 0x1e2c00a885d01f6 0x67c4aa40fb90ba 0x78e0d886aa832f 0x2ba2102c54f0f35)) (q (w 0x82c00a82338362 0x1c7c45580fb0e36 0x3ec38d8015040a 0xb265028c5a840b) (w 0x13fa1c2c7b70ab5 0x153c1c2439b97da 0x16fc3db8892870b 0x92452743f78a9e))) (q (q (w 0x13f64b7850087f7 0x1c7a164c2c91821 0x16fc15588611896 0x278c00a450988ca) (w 0x1aec28484670372 0x142607d871b002a 0x9bc3e38be71165 0x10e4334857d0c92)) (q (w 0x1ba43438715086a 0x13dc2b445718d76 0x32b227bc5450b06 0xb4c2be86691962) (w 0x1c7c3db8b2d17ee 0x7ec2b8872109ee 0x16fc37486870e2a 0x1c6c38985ed0d42))))) (q (q (q (q (w 0x15c61f1842301f6 0x20a439084f70e3d 0x17b435d85710f3a 0x11541f184530846) (w 0x16fc07d871b0e26 0x4a27bc20506e2 0x166c0ff8203121a 0xed41a283090bb2)) (q (w 0xdb4389845308aa 0x13dc313807106d6 0x16fc37487150dfa 0xdc410286a10d76) (w 0xc265c083848027 0x1c6a1a2c1b90029 0x14241a280fb155a 0x1c5c3ec8480868b))) (q (q (w 0x1c40f48c7b02e6 0x20a438f820f0c4e 0x14f438d85bf03f2 0x142407d871b0d76) (w 0x81435086fd0026 0x26c3ec871e89ef 0x3ec35d84870612 0x246410286a10e3a)) (q (w 0x1c6c1a2871909ee 0x12ca009c01301f6 0x29b4313409b8662 0x16fc27e85ed040b) (w 0x150c350871f0f6e 0x138433e834715ea 0x3ec38d86bb0582 0x224a184c0150026)))) (q (q (q (w 0x19a41a2c7210b7e 0x231438944b3857e 0x99c3db856907c6 0x16fc15f86690966) (w 0x12ce00a83090e42 0x2fd438f826b0ab5 0x14042f687130a82 0x79403881f90c4e)) (q (w 0x11e425682f503d6 0x1a1c38a817d08ee 0x9ae26085270dd2 0x9ac3ec83850e3d) (w 0x4c35d85750aee 0x3ec38d83090e42 0x12cc29382ab090e 0xafc1fb866884d7))) (q (q (w 0x3ec00a87d90e3e 0x16d217ac3090e42 0xbbc0e6880106a6 0x1c6415c84a30a82) (w 0x12cc00980fb0e36 0x4c13586fc8027 0x9ae10582328027 0x3ec38d80130032)) (q (w 0x4e17a8471002a 0x81215cc3090689 0x16fc15c86690afa 0x2cb42af42058d76) (w 0x8143db871f090e 0x62102c7b70e3e 0x1c6c10282b9868e 0x816009801501f6))))))))) (q (q (q (q (q (q (q (q (w 0x1aec0ed826f115d 0x84c48e866885eb 0x5f417a82511126 0xc2439086bb0b7e) (w 0x8143ec8013002a 0x3ec38d82b901f6 0x2f92009c013002a 0xf8c2288455070e)) (q (w 0x9a42b5871302e2 0x189c38f826704da 0x1c543ce882905ae 0x1aec2df86e90d0e) (w 0xc2439081f90026 0x31ec3ce83b0840b 0xae635d83090e42 0xf8c2be88c50cd1))) (q (q (w 0x9bc2b587130c92 0x1e94128871f04ce 0x4c18487210b7e 0x7fc31386bb02fa) (w 0x247215cc2130572 0x192413782d30556 0x1aec00a85bf0afa 0x7fc1d881e885eb)) (q (w 0x1aec0be82f50c4e 0x99c3d087b683d3 0x7a433484391126 0x4c18487210b7e) (w 0x1c420f4c2b90e26 0x1c6422b84af024e 0x13040ed84d70066 0x1c6c0f4871709fe)))) (q (q (q (w 0xce102801301f6 0x1c6c00981b10735 0xcc350820501f6 0x52416a4013802a) (w 0xf941f585d8802b 0xde41ba85d88067 0x49e21c845281f7 0x7a608782af0531)) (q (w 0x15e2102c19503ed 0x22741ed42b98562 0x117c0bf847a85eb 0xc262308a4882ff) (w 0x1faa1a2c2710dc5 0x13843f9435387ae 0xde610e829a86eb 0xe1636b88a50c85))) (q (q (w 0xb7417084af0de5 0x5960b28b168737 0x6f21d8c20109e9 0x299c39141bd8586) (w 0x2472259c01107ef 0x70c4a244f78586 0x4a6094812c8387 0x33ea096c7710931)) (q (w 0x281c25282eb0646 0x82c0f844998456 0x1c1429a86fc89fb 0x142637f870b0e0e) (w 0x1c8a29ec7ef0e69 0xfbc30c454393fa 0x15e62ca80328ae3 0x11b22bec2f910e1))))) (q (q (q (q (w 0x2a74394459b81c6 0x2a7433945cd8e5a 0x31ac2858b9c8d77 0x1f6c07a85008a17) (w 0x25140ea81cd027a 0x6dc00380dd170e 0x8ac12d8a070b36 0x6ec3f183dc8f17)) (q (w 0x1e2c0e982a68f37 0x128c09080dd0816 0x96c503859b036e 0x75c280478b8456) (w 0xcf402e479d839e 0x48407a879d028a 0x11942cd81b7155a 0x2e74176822b0592))) (q (q (w 0xcf612d878b0ad2 0x1e4031813d0081 0xcf400380dd041e 0xcf62cd84d90b36) (w 0x1e2e39c838d1569 0x15b44ac8985088e 0x1e8609c878a8f3b 0x1c6a3d2c2410e71)) (q (w 0x1e6c2df87b7990e 0x1e823cdcb7f0a12 0x121c293879d09b2 0x1e9459d85690032) (w 0x2b243cd83e3049e 0x1c063814515b6 0x1e6e233812101ba 0x93c3d088fd0f15)))) (q (q (q (w 0x84c3cd478b8f4a 0xcf412e825b0456 0xe742e6479b8b36 0x5640fe45cd8a2a) (w 0x19340778b7e83fb 0x13d42438b3a8f3b 0x1e7453381fd13fa 0x10ec5e082d10d5a)) (q (w 0x70c15580190402 0x1c6c3d289fc8877 0x21b421d875f0e56 0x96c063822b0f36) (w 0x166c06e833d04ba 0x3e41e580c284b7 0x142c09b81350ad2 0x2dec39c40f98452))) (q (q (w 0xb240c9443b98d2 0x52465342c984c6 0x119402a8c4b028e 0x2f5c08e8cd3097a) (w 0x142e09081b7054e 0x61c3c584510e71 0x99c50382c9090e 0x61e1558bc105a6)) (q (w 0x5242aa80790081 0x11f450342c9800e 0x142c232826704c6 0x64164818719a6) (w 0x74c0e684a90022 0x6dc08e82a70ffe 0x8ac090800704b6 0xa0c5bc8010823b)))))) (q (q (q (q (q (w 0x1cdc2fa8734830f 0x142422987230e26 0x64c01481470292 0x2ab428083710f9a) (w 0x2f5c10984650932 0x2e5415381cd0ffe 0x96c131822b023a 0xa6114811d0566)) (q (w 0xb4c16882010ee9 0x1ab20c9c2ab1896 0x6de2df85c91926 0x12ec16985090966) (w 0x7c400c819308ca 0x61c014826704b2 0x2e5415581cd0ffe 0x8a41098bd7054e))) (q (q (w 0xfda014c22b023a 0x11420c3c5c91636 0x1c8c388864b07de 0x1cdc12784508327) (w 0x14240c381931636 0x23ba0c3c1db0022 0x8ac0fb8a4304b2 0x119452481870032)) (q (w 0x43408e822b0426 0xa408d87ff0286 0x1ab43ea83f6830f 0x1c4a24cc0110b7e) (w 0x1cec254c7230faa 0x195c59a88ce8a17 0xaec49b459b8faa 0x1ab639086690dfa)))) (q (q (q (w 0x142c356859b0325 0x61c3ef80110932 0x43408d81430ffe 0x2cc2014c22b0052) (w 0x114459a8b331926 0x1c642ac8716830f 0x61c38e86fd0d5a 0x142e64987368933)) (q (w 0x1264380873b0e26 0x126600887ff0326 0x126425981b70145 0x1cea0dbc0110ffe) (w 0x61e0c387010a16 0x61c3898c1d0df9 0x140442b41878326 0x4dc13380c301ea))) (q (q (w 0x8ac0c3842301f2 0x8a40d481610292 0x1a94405861c81f3 0x3e4351869f0d66) (w 0x6dc0d4814902c2 0x7240e281b90022 0xa7415081b10396 0x8ac11480290346)) (q (w 0x3e60df84ba8053 0x4de3d2837b1661 0xb6564802d148d 0x1fe420541878316) (w 0x64e6088c5b0792 0x21da0dbc25b04c5 0xc84006429d838e 0xa7614e89f88643))))) (q (q (q (q (w 0x147a0dbc1b704bd 0x6cc40843c98a7e 0x12ce0b088348933 0x3e2190c7830641) (w 0x11ac0cb40f98b82 0x142e0908ada832f 0xfda2cdc5ef0e45 0x20c28545c181ce)) (q (w 0x12de10484b68a17 0x19b223bc46b08ed 0x72c3f9461d821e 0x1a8e1098c148d3f) (w 0x1c42352c88d06d5 0xce619c836d075a 0x108420c810d17c1 0x19b46438674875b))) (q (q (w 0x1ace0dc8a488d5b 0x1b5c39182b50cd9 0x229430c47758e7e 0x155416a81ff0c56) (w 0x150400885ed003e 0x73428083710556 0x312c10a801903aa 0x1e2e51d88028f07)) (q (w 0x1c023cdc4550e69 0x1e6e3cd845512ce 0x524098805916b9 0x1e141e5801f0f36) (w 0x1e2c22b8463097a 0x1b5a02cc3e306e2 0x1dc402c478588aa 0x140424381d3038e)))) (q (q (q (w 0x85416381d5039a 0x128c3c185691896 0xa662588d70052 0xa601481d513a5) (w 0x8543e1812d11b5 0x312c0e680290582 0x24cc006402983aa 0x71c0f884990312)) (q (w 0x248a02cc1cd0052 0xcf402881f10312 0x14601481cd038e 0x144130811d0f99) (w 0xa5a028c0290582 0x55455286db081e 0x175c2058131058e 0x4fc07a83930202))) (q (q (w 0x312c1558bdb003e 0x23c037894703a6 0x14041b881c71486 0x84c0ea81cd0052) (w 0x14411b80ad016e 0x2492028c05904c2 0xa452180510106 0x17343f14029838e)) (q (w 0x10a432540518a2a 0x115422983ef0272 0x4b625f86d680b3 0x2b641848bd51585) (w 0x2c1c60081b501f2 0x2e840f9415588c2 0x86c09941d3904e 0xb1e1608af08437))))))) (q (q (q (q (q (q (w 0x1ee413080110511 0xe4e0da8ae8867b 0x1cc20e9c1d31491 0xe3404d440b965e) (w 0x173639187010e6e 0x1ad23c1cc3d1861 0x321c3b04345868a 0x2dea3c5c70d0e7a)) (q (w 0x1ea3cdc36b1566 0x2f4463479d8412 0x1caa05ec6ff0e1e 0x10a438747a1990e) (w 0x9401181f48fb7 0x198c15d86e48047 0x227c3b147e38fca 0x1f6c37f47e58cb6))) (q (q (w 0x185e30b81968fb7 0x24ec3f3c27b05ad 0x10042f985d902e2 0x55e0ab84548803) (w 0xf7436180cd0ca1 0x53c31547eb91b2 0x2bd20a7c6150cda 0x41a30ac4db1002)) (q (w 0x21401a4327864e 0xc34509403581b6 0x1fc01d85188fdf 0x27fc07683e080ff) (w 0x116446f40ed873a 0x15442847f185f2 0x200e42884bc8fe7 0x4c2405c1ff14d5)))) (q (q (q (w 0x4c611b80b7015a 0x192c32b89810ca1 0x1bfc217870a9023 0x1dec32548278dfa) (w 0x19c23bdc7110e5e 0x20d633a86790ef2 0x18da1bfc37f1229 0x20442bc73d02b6)) (q (w 0x151a42ec149028e 0x114422a8b550856 0x9a413685908a8f 0x69403981ea90db) (w 0x21c60678bc283d7 0xd0e1a1834b095d 0xd6e189835b1135 0x4b2185c43f0615))) (q (q (w 0x193221fc2d70f4e 0x19b2449c63b02a6 0x52e44981590296 0x227e36e84590db5) (w 0x1e32457cae90021 0x25dc4a8478d834e 0x22643d848b189a6 0x203e214880e8f63)) (q (w 0x55a061c00b0185 0xefc081415786fa 0x1d1c5c58714877f 0x226623784690e4a) (w 0x2dfa460c3ed07b5 0x259439f48c988aa 0x1ce41dc873e9197 0x245a643b98dae))))) (q (q (q (q (w 0xefe1e283be91a7 0x221c60a80b90539 0x6c427e40b98456 0xf8c64343c58312) (w 0x221e26b84bc89fb 0x235615582a70fc5 0x20aa46bc18d16dd 0x37c469482b87da)) (q (w 0x5e41a9855e81bf 0x9ce24482730b96 0x291a092c1250e69 0x11e21a9c00d010a) (w 0xdc440e45cb90ea 0x1b5c60b8620903b 0x1a3a43ac14902c6 0x234e0b5816f1142))) (q (q (w 0x236e39b8b1b0e01 0x217234fc69f15d1 0x7ca472c0c7021a 0xbe400f48e98102) (w 0x99c4998765164a 0x20c3a9800d05a6 0x7cc0b9818b0312 0x1b8c148875b03e2)) (q (w 0x206c0d181f90e1a 0x164c068801e91db 0x1be434a826902e2 0x67404f86cb0e92) (w 0x7c40b9825104ae 0x23a2477c6cb03f2 0x95c36548e98346 0xdec2fa87530316)))) (q (q (q (w 0x1cf4397801f02e6 0x51c38680c703ee 0x1d8447481f9002a 0x1d6c31b8bdb0102) (w 0xa44149810d0346 0x1cf200ac81b0dc6 0x7e4474c2d502b6 0x34070885c91e3)) (q (w 0x23bc015808311da 0x23c447481f103e6 0x206c0d581a3002a 0xa44149810d0eb6) (w 0x6345de40158dc6 0xc3c1b986168057 0x157c22a82450776 0xb4c51182d70aba))) (q (q (w 0x9fc0ac86f70d26 0x26a0d5c65707fe 0x8ec128870b03ba 0x243416981fb057a) (w 0x161426084d30eb2 0x1d1c349828b0586 0x1d9c21586770846 0x9bc3c9875f0852)) (q (w 0xcea0eec1590d5e 0x28cc2cb85f30f8e 0x243416981fb055a 0x1b84385826f02b2) (w 0x1a4c212842703ba 0x77635787470dee 0x1d442cb817d086d 0x7e40fd889b0bb2)))))) (q (q (q (q (q (w 0xfe41fe837106e6 0x114c48682d30eca 0x1bdc34981ab08a2 0x9bc3c9875f0e8e) (w 0x1c2c32b81590d5e 0x77632b872d03ba 0x1e4c13b834f0801 0x1d1c37b86930402)) (q (w 0xff41fc81590d5e 0x2f9c3e3429187fe 0x19f219dc159118e 0xd3e27085050ac6) (w 0x151421183e30b0d 0xdc42f6845308aa 0xaac19d8767069e 0xb5c45981f903f6))) (q (q (w 0x1d1c37b869304ce 0x212a19dc1590d5e 0x2c6c1fc8b3507fa 0x108c3ac845112da) (w 0x119410a85851436 0xcec3a3878709c2 0x30ac27481ab0eca 0x774364870b02b2)) (q (w 0x1d9c15586570e5a 0x109444241ab83f2 0x165c3e3845108aa 0x6ac16982771466) (w 0x1d1c37b869303f6 0x195c0ac86af1856 0x17620d5c70b0e5a 0x114422a842506ee)))) (q (q (q (w 0x6aa0eecc2b0f8e 0x9dc16b88b317ce 0x1d1c0ee86930b2e 0x564385872d0dee) (w 0x7ec3f341ab8cae 0x321c59a8290842b 0x1c2c10a81ab0ebe 0x6ae32b81590d5e)) (q (w 0x564148c27f1009 0x2014078808c8677 0xdf40ff815902ae 0x18d4357808d80e2) (w 0x1cec32b81ab0e16 0x49c3f782d281e3 0x1b220d5c439118a 0x253a1a7c7651686))) (q (q (w 0x6860d083110aae 0x49a078c01101e1 0x10441b4412786f6 0x10061eb836c87ff) (w 0x26b221bc9c50ad5 0xdec20044398846 0xb141c44401990e 0x10a421587670cee)) (q (w 0x1c2c1be872d08a6 0x12740bb43898e76 0x17d43a845579012 0x28b423387590aae) (w 0x1c74396870b01e2 0x17b60ad873a8b0f 0x1e7c3b243898712 0x17b41c4875f0b0e))))) (q (q (q (q (w 0x1cec385837d0e3a 0x62c189834e8713 0xdc424385f50ea2 0x26c260850109fe) (w 0x1c74396870b0eb2 0x2042f8820d0e76 0x18d40788bdb0346 0x3c45ed81b50712)) (q (w 0x6ba1a7c3890c6a 0x20418a41af82a6 0xe2431a80f10b0f 0xf9421288ea8bdb) (w 0x228422e85fb0be6 0x13140fc81f30346 0x11fc24388b909ea 0x2bb43a882f105e6))) (q (q (w 0x17b423387590bea 0x2041a7875f06f6 0x1c7439d83890c6a 0x1d1c37b870b0e5a) (w 0x105455940f181e2 0xe261b8889a869f 0xfd613f83f51359 0x275a20ac3ef190d)) (q (w 0x210a262c2b112c6 0x1ea428c45ed8586 0x83404085f1071e 0x185e2aa81491126) (w 0x140c04c8025170d 0x52410685f10c2e 0xf8204cc5550102 0xbe447b848b15ee)))) (q (q (q (w 0x13d424384830ca2 0x2ca230bc64f0c7a 0x3c231ac3e31152 0x52425b4657959a) (w 0x1a4e2aa80810cef 0x291a357ca15028d 0xcc17a46c98102 0x124195848b0b2a)) (q (w 0x21c455288f708f2 0x634320865105f2 0x4b436481730312 0x191431e81470236) (w 0x299c0a488930c9e 0x155404086470c92 0x193404c865503fa 0x185a024c693001e))) (q (q (w 0x2bfc017803103f2 0x1a4c0078049018e 0x299c04c865503fa 0x12632686470c92) (w 0xfac2268af706d1 0x26617c81bb07c2 0x127432a81fd0761 0x120c2438b430cb2)) (q (w 0x190404c865103fb 0x31c071802f0062 0x1924533864f0c7a 0x12431f864d0c8e) (w 0x1a8c4084031801e 0x121c436863504a2 0x11e4438858908ae 0xbe40be81eb185e)))))))) (q (q (q (q (q (q (w 0x18f412381fd0ca2 0x191c324864f0c8a 0x3c00480490c7e 0x5240a3811b025a) (w 0xc4326807d1126 0x33ac32d41eb8aaa 0x20dc14b86530562 0x9944dd82130512)) (q (w 0x18fc0f5864104c6 0x4b408680090092 0x52401881470236 0x7ae449855500fa) (w 0xa6c32981a30611 0x132432943b1906e 0x305422b84610b2b 0xec632383b10426))) (q (q (w 0x27fc30bc4490fa9 0x299c32883b101e2 0x5240a3810d0c92 0x3c430b88108d27) (w 0x11241ea841c8c2f 0xda4225841e8d47 0xc1435188d915ee 0x1a4c23880990602)) (q (w 0x193c31e81eb05e2 0x18fc323864914ce 0x3c00480070092 0x51c08d812d021a) (w 0x155403e81490062 0x117a0f5c64d1126 0x34c41b85a50bb6 0x297460a82470426)))) (q (q (q (w 0x236422b8395073e 0x185c28386a308f6 0x18f423882f90132 0x20fa180c6490c9e) (w 0xec40788a7f0596 0xc04328818f0c82 0x46c09681eb02e6 0x1f40188147021a)) (q (w 0x224c0038009001e 0x191c53381490aaa 0x3e024863f0c9a 0xca44208b3701e1) (w 0x68c0d3805d0ca6 0x97402081f903ca 0x1e4030814701ca 0x5cc324800d0232))) (q (q (w 0x69c18486528063 0xb340f240e58346 0x34c4fe41eb8532 0x1f5422b8449080a) (w 0x16340788a490b46 0x69c0d280e50ca6 0x2c04e81eb0346 0x524322863d0062)) (q (w 0xc60b9864914ce 0x196c1b38cc10379 0x1f54224842913fe 0x1e40a340e59082) (w 0xaa443b87a31512 0x1ea4027866483d7 0x79432a81f9093e 0x3c40f581a314ea))))) (q (q (q (q (w 0xc425f811b01ca 0x1924533814902e6 0x194a018c63f0c8e 0x191c44781eb0da6) (w 0x84c27b865a809f 0xe743ea85170852 0x192408d804f01e2 0x8844a589fe81cb)) (q (w 0x1f5428b8449084a 0x16520f2c39d1082 0x4b40f280f1111e 0xc4564845701ca) (w 0x1924533864f0c7a 0x124007863f0c8e 0x19340a485551126 0x6c6608a1e8063))) (q (q (w 0x194c3ea83df01e2 0xca4198844b089a 0x1d417d836f06da 0x191c3248a670062) (w 0xc6024863f0c9a 0x6445648457009d 0x3162027c10d053a 0x27c0a3858f00de)) (q (w 0x27fc4fe82fb018e 0x29428b40e5821a 0x16ac2db811508b6 0xcac19980330f82) (w 0xf94224896d0832 0x4561ce815307d6 0x1e432089e50019 0x31c0b9814703fa)))) (q (q (q (w 0x27fc4fe80e505e2 0xa2c02780f1022a 0x54c32786450c7a 0x192453381490aaa) (w 0x3c024863f0c8e 0x1944018810d0c9a 0xbec0f086a4809f 0xb441f5844d07ca)) (q (w 0x31c13389fd07c2 0xa3c320826504be 0x115c28b84050426 0x193c31e81731592) (w 0x3c41ce81110c8e 0xbec1b640e58c92 0x112420c888d00ea 0x7861f5844d07ca))) (q (q (w 0x168c069886d14fd 0x27f417d85890b1a 0xe7407281e113fe 0x193c322863d01e2) (w 0x44c08886470c92 0x109421387c081a7 0x10641948a7081cb 0x191c264865308c2)) (q (w 0xdcc22741e58c7e 0x3940f2889d03d7 0x9c2c485fb08ba 0x191431e82f305f6) (w 0x194432386490c9e 0x79628381130222 0xdcc44e807506dd 0x105c209844f06ee)))))) (q (q (q (w 0x1924533864f0c7a 0x3f432941fd8c8e 0x88632383290662 0x19240f281fd07b5) (w 0x194431f80d30226 0xf4c20c41e594ce 0x794226844906d2 0x13c09680d30442)) (q (w 0x192453386510062 0x3c024863f0c8e 0x27c351400f8c9a 0xbe446c81e107c2) (w 0x2a9403a80988063 0x13e018844d07aa 0x2bda069c3ff089d 0x32e41b7833102fe))) (q (q (w 0xdcc22587c10b6e 0xe5c02780d306ee 0x3c17c8031073a 0x192432380490c7e) (w 0x193c322863d14ce 0x30c259400f8c9a 0x12cc1e580c28063 0x13e21381ea8093)) (w 0x30e32a80cd0d8d 0x5fe32680cd16fd 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1338782651207984607975840436797446),(7,10200817688),(8,1425561),(9,1491030),(10,9150639005135377096731),(12,1425454),(15,1523798),(17,96768768417927),(19,122407096840672632358789126),(20,1121528811051483319),(21,127005338452103),(22,127008761045158),(24,8117522241875069771915),(25,123314123386405015691821122),(26,7305698874393506152583),(28,1139540462124204220),(32,53198639705774138227523718),(33,139104059564093),(36,8117544759873206624395),(39,436899197540229197),(40,73148646198803254827737138),(44,9297843613625127403552),(45,139104396075234),(47,132506721951920),(50,616559730283776518244101374091),(53,56825417187140972429074572),(54,69823804402924402805981206),(61,1058442681200550027),(63,53199193144131744341041287),(70,436892597718556689),(71,14026924169),(74,2434166482140530021328044186452002),(76,17115838926879030924528188660329398278),(77,486447589735653418),(81,10469621793),(83,9335174031757284933784),(84,65289816507427531120648328),(88,8707709976289287053457),(90,1085497268072161446),(92,133605830910135),(93,1139547611097399374),(94,9298275989426595807264),(96,1135035756072149085),(97,8855256894083166822423),(105,29319808829438574935531590),(106,139104933011682),(108,707149264204210315),(111,8929061901823173140615),(114,117269494288334069109948482),(118,4243161012352741482521),(120,1982578),(122,14295900304),(123,9298275989429750079520),(124,129207784399023),(125,123314603015258981840576578),(126,133606435250378),(127,9298212957725321977899),(138,1282431700738532139906388440360749099481571355),(142,9298280512273448853643),(146,1035911484024758359),(147,4612194978516896579613),(148,66800826086393288456257672),(150,102264782405665),(152,73148129491845444992737420),(155,1080947479962918993),(156,1134990677303369817),(165,10470228001),(166,134156727894228),(167,10470162465),(170,1117026314023133359),(171,436897547668365329),(174,8855491066419040862268),(178,65289410557456870878118033),(184,1819509228529057826),(187,127558852821201),(191,8928908731601247723575),(193,10846928735012546469894),(194,10847144907794660253702),(195,127008761110703),(201,9187564043223495475352),(203,33853797224871843798065186),(205,891353100192596835057327996998),(208,277330306792439746886575341625),(212,56825417187140972361957516),(213,20771215915279992792381778674554478618),(214,19949416053143155257720838),(215,53332421509149),(219,1121499123901980838),(221,463919145969901590),(222,139100771664029),(225,129205234262155),(233,129207784300714),(238,1010189298781438891347935494169),(241,102816081707040),(243,102265051127866),(244,50031738830877),(257,30239321489425),(258,8486322025257252274310),(266,25841274978329),(269,990879889489084564),(273,1085464276884332678),(274,282280554316432100969234645032),(275,1099011914909302966),(281,1035930730847666351),(286,112434676557185976996888658),(288,1080947480969617497),(295,128653061865561),(301,1121499123834839191),(309,1085493966584332463),(313,4464621029226292109353),(320,837753100084912186),(328,544961395582771217),(334,133603213631642),(335,702645111263797276),(345,1040432681274458250),(346,1094443435035156509),(347,788217906056052881),(348,68726725247035),(350,307039355139028688265290203164),(355,139102986395826),(356,792717106697297953),(359,76171182140358783877128334),(371,14794739153262386675778),(378,16617195864489124568339110882378334214),(382,98531217830747915955060808),(383,12027736550504451858438),(385,86321931640974),(389,1139544310683238557),(393,1121528814205984944),(394,129204361502862),(396,127008761258150),(398,136903225057464),(399,1139543212648005808),(400,8965964399369407094918),(402,55616491349509745386061958),(403,70427898891316682393043092),(411,36271648864101102483046434),(412,1053968762011246606),(413,544988884380098577),(414,1117019713463271574),(417,58830449418317),(418,1116994974383554617),(419,132503769145519),(422,2515318406800537372743199611224130),(423,34155733491348372264804366),(424,3320792277422692532264),(425,96218408697994),(427,129207784546474),(429,1121528813870227632),(431,136905372631185),(432,139104395591837),(433,133047014588483),(442,1139547061341700272),(444,517946396431958042),(447,62129655373841),(450,6862873390397438509088),(452,1121528813869989969),(454,1135039063197065312),(457,1058472368484516015),(461,15704358979),(465,9335174031209743876280),(466,1134992876326314011),(467,9298276038908578627644),(468,102158438020457321854566470),(470,56825417187133271686398026),(471,279804675603064522010156875805),(473,112434676557185976996626482),(476,9298239979321207152672),(478,544988887400505376),(479,7859263322892843270280),(480,133605495578802),(481,9187564034978970435768),(482,1085470326815842439),(484,1139547611231699154),(487,8486020236247892090902),(506,9335043359741346840601),(507,10201284641),(509,7301964596777753263759890567290920),(512,34155733464320174276665358),(514,4243192539750297198647),(515,4169428079254035374094),(517,1135035757279961163),(518,16644776088),(519,1035913683047768091),(522,4169401057656271274009),(525,8892123343588780810296),(535,522480784801194034),(537,7584006173),(539,1121523865059983392),(540,9334597487985141678112),(541,16107307089),(542,2515266406971510306941989988876316),(543,837753101963690032),(545,16913244361),(558,194621209362531),(559,194621209395299),(566,842273747645841542),(569,136351924822074),(571,56631627628582),(584,544992186337779753),(585,8375339773454902059063),(586,138546787590233),(587,136355548889177),(588,16174669963),(589,1116958684795871261),(591,1085494517279621265),(595,9150670557827942711496),(596,63228361801754),(603,6457081085311338004614),(610,9187451394952519966752),(612,3948044634570407501871),(613,72539681625894416395173928),(614,103366643802266),(615,2535548813854562320350263904632866),(616,4169446099150908809286),(618,139100771664026),(620,16980074635),(622,129206375235754),(623,9335137985368885264541),(625,6899884008966661201934),(627,76471457997153916479946886),(630,4464621025927824343072),(635,139100771729565),(636,5906292803),(637,72846377854976078946623630),(638,977343248056573984),(644,1089999768119787570),(645,12550791307),(652,6493974576207536177288),(654,8929260009623403552790),(664,7718191139),(665,102816082534545),(666,4243233078744281964594),(667,13724936103172250681428),(668,9039422560108445917239),(669,13724936101522781667380),(670,1053968764360220768),(673,517966739612033046),(675,702640713217277984),(676,133605830647955),(682,10201727009),(683,136905372786914),(684,4243233078744281899050),(688,76473745654662473696542925),(696,5608458770086332391440),(700,16617317561422626556905373725637033990),(701,139104597278907),(702,4243215057748434214934),(707,15772016785),(708,14351864145614343323654),(709,17115838850115866865010357157721423882),(712,1747451634491129890),(713,14942159955973048975366),(715,1842027226665910306),(716,1080963975791575094),(717,1053928081154867259),(718,1121528813870399705),(719,3186959),(720,15772238001),(723,1135035757280067610),(724,15705284811),(726,9664315425),(727,79171347496993),(728,128652524994593),(729,1805998429646946338),(730,1121528812595183792),(731,3187043),(732,102816082608267),(733,3186983),(734,3350823),(735,704545),(736,6040068121),(737,14352080331592878678034),(738,37783101309053563839307835),(739,1135043453593067613),(740,128653061865505),(741,9187577528178417647654),(742,1135039063196958762),(743,2028448957264014187361744988487686),(744,3187015),(745,14647165200672710262850),(746,1116992773615460380),(747,132505983885488),(748,15052993570294320398402),(750,12064621030353373036610),(751,139103053611165),(752,5903665253401217843338),(753,131947905630289),(755,3187027),(756,4612194984015730270287),(758,1139531664554434669),(759,8633778840820672847931),(760,1085463728604979342),(761,14942313105852063088706),(762,3948067152569081397327),(763,562999985160208413),(764,32439351377949),(766,1085494517279613073),(767,14832705692),(771,85768417263649),(772,62126433959983),(773,1085495065357705382),(777,1080949678986199128),(778,1139547611231772874),(781,138548934721597),(782,702614324535320603),(790,83568923975735),(794,1044935179309359191),(811,1058472919313989746),(815,1040428282691068039),(827,6457045052665826951201),(830,139104597450940),(844,72544182690003443488702478),(845,97314899681312),(847,9150670554526186340527),(849,29319808833944370431606807),(851,563013181447299101),(852,9335174029561080512725),(853,842269348994678816),(854,8855139765306268057628),(855,720662262109552774),(856,51132592922694),(857,129207784398986),(861,70727916354087589706612764),(868,11745411217),(873,770174366729855055),(949,124802355322930),(950,508960089509019718),(951,1117024657036886086),(952,14832836817),(953,1117019159009239136),(954,1135040709243666528),(955,1094503917638443208),(956,544999334170386520),(957,136349643341914),(958,8855473062466563088465),(959,6936818046562217615494),(960,247613398103517356856889901090),(961,139104933011676),(962,837717914571718688),(964,1058448728514674830),(965,1117024657037000736),(966,3948067134974747607087),(967,828762948495417479),(968,1094478076094898346),(969,62126165450784),(970,1080949679992873053),(971,1080949679992578107),(972,9297807599670978273295),(973,648580474050527246),(974,129204361502859),(975,544988887064903712),(976,8854874054028369190944),(977,1094477525801844870),(978,131951596798041),(979,68723436617776),(981,8560077448862814265434),(982,1062978716488294539),(983,16980541611),(984,9335137998015416565948),(985,1139547611231568050),(986,1040432131049119914),(987,8854874052928723345440),(988,1040432131183337622),(989,136351656386614),(990,136351656443961),(991,1121496924475826326),(992,14315123807345938333762),(993,1139547611231617208),(994,2434168957717639150328398534213666),(996,102814740201606),(997,12550627462),(998,6899911046515867697290),(999,1139547611231699122),(1000,1094504467595583658),(1001,9298280537558256320614),(1002,517964540790104090),(1003,1139547611231748312),(1004,1121524407836917846),(1005,138544975421518),(1006,1044962120432017583),(1007,1040432130981970062),(1008,1035891143059628115),(1009,138550948626493),(1010,623984649550820330555711356960),(1012,1040432126820319264),(1013,69519949927279535533473871),(1014,1089998115162079377),(1016,36574249303445074409611343),(1017,14832722063),(1018,102816686727315),(1019,139104395854013),(1020,132505715417264),(1021,544988887400439881),(1022,1012659133566734209357168435218),(1023,16912711773),(1024,15772238013),(1025,1062978719508152458),(1026,30789479956497),(1027,132502963200105),(1028,136905372786896),(1029,32438747373585),(1030,596747853951963501626255376520),(1031,4612231007314721300560),(1033,544998782736703544),(1034,96768768565387),(1035,55616491363022193669849224),(1036,136351656902713),(1038,132498466873425),(1039,563016481593065532),(1040,463924642386993199),(1041,8891875632415135498265),(1042,1085497266260017296),(1043,133048692228146),(1044,66524144861216),(1045,4464621029226963460152),(1046,1139543212648317098),(1047,131947838185489),(1048,139102985822269),(1049,1139544862318485724),(1050,74962256289176073404088348),(1052,9002812801486598889555),(1053,8560036900521772703815),(1054,12685009038),(1055,517946946456313882),(1056,517963990765748250),(1058,1085497268072218825),(1059,7545932871587363591546438876299346),(1060,131947905556497),(1062,606655908033303576105819775126),(1063,128100017651782),(1064,14832722058),(1065,132506721837198),(1066,131953073455153),(1067,136349106503713),(1068,91812979466262),(1069,563012083009683516),(1071,121510599155912),(1072,66524480462880),(1073,9298280542513307254996),(1074,4612231017210057261081),(1075,13691871379),(1076,117570471080877648846643206),(1077,139104395952285),(1079,12550815898),(1081,1094477526070509718),(1082,6862913959078774038586),(1083,1094477526070542490),(1084,139104059367485),(1085,1139543212648243404),(1086,837755299040788512),(1087,14564253830),(1088,508960090112655377),(1089,133605831188693),(1091,132506923385002),(1092,563016481593032760),(1093,563003285842837578),(1094,2028466290842674116885172300431366),(1095,1094503917570801798),(1096,16980541660),(1098,4243192534800615694363),(1099,100063276326966),(1100,1982565),(1101,1121528813870252208),(1102,2028466291749516060052333485178886),(1103,8634112156672665083962),(1104,481939042305957930),(1105,1040427732666998930),(1106,436896997979717657),(1107,129758144512209),(1108,1121523865061081240),(1109,1121528813870080175),(1110,693638465322098830),(1111,1035927981665894553),(1112,1139543212648317149),(1113,53330340937753),(1114,132506990280809),(1115,1121530463808970968),(1117,132506923434129),(1118,436896998114123801),(1119,1058448728513773600),(1120,544988887064920134),(1121,121502545149984),(1123,563003285842886688),(1124,1089919493704253462),(1125,1134959886615314464),(1126,98414009008210),(1127,53332488683545),(1128,436899746759024689),(1129,128648968003619),(1130,1135000575055970365),(1131,9150666051479267565703),(1132,463919145969926223),(1133,1053895095537590298),(1134,1139547609688015048),(1135,544997684231815238),(1136,517972787999858726),(1137,127558852821192),(1138,9150373256467639918615),(1139,129758144053323),(1141,508960090381549647),(1147,4169428084752130891850),(1148,508963939007717424),(1151,1121528814205984976),(1153,98531217821736868208263240),(1157,68723436568618),(1158,53330005327897),(1161,76169041687463665823301664),(1166,103366643826845),(1167,9187573055923462799573),(1168,110016824881923523581935690),(1172,463924643528040486),(1174,15089909585234358575138),(1177,133603012305043),(1178,11878760480),(1181,15089945614031377539106),(1183,9150125545847710285841),(1184,6752183897313234911246),(1187,132506990485680),(1189,16617195862012337906097615151594356742),(1190,2028466291749552967052931537059858),(1192,1139543212648317132),(1198,1121528813870399688),(1200,136903694680181),(1202,68723436552224),(1203,468430992672743503),(1205,4280162584141565976599),(1206,481935743771099215),(1207,11878727712),(1209,87970459901975),(1210,136128068501605072126751667837006543773702),(1212,53332488683549),(1214,20771621605574722358532351492748804162),(1215,396364601266618375),(1216,4243215057748501389391),(1217,1121529913046376658),(1218,563013732679901276),(1220,16644776141),(1222,117570471157442691406618630),(1224,4464621029227030569039),(1225,1094477525197996179),(1229,8929066404872709161106),(1232,481939041164943371),(1234,720660613043462279),(1236,16617195862012337906097615703833329682),(1237,1094477526137757831),(1238,9335043359741414146080),(1240,13282196222757367775281),(1241,12415631392),(1242,114905475416096),(1243,508960090381475872),(1245,8929061901822569136274),(1246,1089998115900416135),(1248,136905572950073),(1254,136903761952921),(1258,139103993299146),(1259,68723436617760),(1261,1139544862318485597),(1263,139103993299131),(1265,1089974476467519658),(1266,842273746773524627),(1268,3837386685927263756335),(1269,139103993299101),(1270,1094503914685292727),(1271,114905475383328),(1272,1085497268139327633),(1275,1121530462130856089),(1278,517963990832963606),(1279,517963990832963654),(1281,139104597016753),(1282,138554908754137),(1286,414381199000559645),(1290,10537361542),(1294,1058448728716075162),(1296,96768768458795),(1300,68725651185696),(1301,14315123789751940145186),(1302,16175161519),(1303,53332421574685),(1304,32439150051353),(1305,14905419600110645796898),(1306,6715177846115918069792),(1308,819738701575143457),(1309,133605831155925),(1311,1058449279075868826),(1313,132502896590990),(1314,14564352146),(1315,11745411214),(1316,129207784259722),(1317,103366643761299),(1322,1117025214578606255),(1323,96218677100583),(1325,98416425255046),(1326,8966135548799832473746),(1327,8929066404873044705419),(1328,1040432681274695830),(1331,83569394008097),(1332,7674633752569430810766),(1336,15772434634),(1337,1040450824424702118),(1338,62125561430054),(1341,4280162589091381600311),(1342,129204025663563),(1343,517946396499173414),(1344,508936997617008665),(1350,101167352037514),(1351,1035927976296177703),(1354,10268893322),(1355,100615380688935),(1356,9187577545770603921478),(1357,1053905541636317274),(1359,1139547611231699156),(1362,463918595744325646),(1363,508963937799503889),(1365,85770296361021),(1372,103366643810479),(1373,1134992874514612256),(1375,1139547061408858300),(1376,824256600088977543),(1377,1135043461848514738),(1378,96217066496138),(1379,132502896558226),(1380,127008760971398),(1385,1139543759182545066),(1386,1139547061341700271),(1388,139103993348271),(1389,102816082509966),(1391,85221144526906),(1394,8634098644228005576842),(1396,1035927981665935530),(1398,481935193277063238),(1399,11745247375),(1402,1139547611231781052),(1403,2028466291749516073564784185065478),(1404,74960964809927532383223956),(1405,842261101517365390),(1406,1058470169796796554),(1410,481935193277063182),(1412,12684034080),(1415,15906234534),(1416,544997684567400496),(1420,96768768688143),(1421,481935743771074586),(1423,486447590205251631),(1426,517972787932479526),(1427,10201538649),(1429,132506923163790),(1430,16644243545),(1432,83569393999950),(1433,1053925882802675799),(1437,127555698098265),(1439,76471494575357100204613680),(1443,53330273763357),(1444,977396031527518352),(1449,1134986279256858705),(1450,702640713217220636),(1452,468430991934480422),(1453,132506923171945),(1454,14027415690),(1456,1135033558256771143),(1459,75264635363083714307678358),(1461,133602945056915),(1463,1117024664487215270),(1464,792729752423284875),(1465,134156727894237),(1466,130304745889946),(1467,824254950284607626),(1469,79172421288017),(1470,63228361768982),(1474,129204428857510),(1478,1139547061408899260),(1479,139104127246514),(1480,1116978477884440669),(1481,544999334170386488),(1482,102815746990234),(1483,1085463728873414798),(1489,73448811145479500027363354),(1491,517946396499173398),(1492,103366643802259),(1494,9187564043226314096814),(1495,1139547611231748280),(1496,8486340006664909479994),(1497,7181434955),(1499,8486322025807343665286),(1500,435807788576083382161075789874),(1501,9187582063123052830896),(1504,62126433886240),(1506,1139543212715114672),(1509,702614322387746833),(1517,132502896590993),(1518,130307631538351),(1523,15089999657227509891106),(1524,86322065850502),(1533,837770698042949747),(1539,1040432681274695833),(1540,66498926925102680015872140),(1542,563003285842821152),(1543,127008760971407),(1544,1121530463808970936),(1545,62129386938385),(1546,133605830836370),(1547,436899746691678225),(1548,3288653839),(1554,436899197137412125),(1555,563013731606028348),(1557,436899196936232992),(1560,1139547611231649980),(1562,139102986404017),(1563,94012271190066),(1565,1121528814138876080),(1569,87971266215951),(1573,136905372786877),(1581,1121528813870317752),(1585,76171476923422911161360416),(1587,128102769434758),(1592,1121530462466408600),(1593,96218677125262),(1594,102816082436238),(1597,463901001410535438),(1603,508960090113040416),(1605,1080943081916399648),(1606,134700644655253),(1607,1134986277444886544),(1610,1139547057717436570),(1614,139104395952315),(1616,9150404794860983148576),(1618,134702188167317),(1624,15089887045794939551773),(1629,136904768684089),(1631,8121000024),(1634,1139543212648169617),(1635,1090000315057922230),(1641,129207784399002),(1642,707149264137044102),(1643,2535548817784198423396314847182882),(1644,132506923630737),(1647,9335043381186522202257),(1649,16980222109),(1653,1139547611231772829),(1662,139102449631389),(1663,1062978718367301770)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2076487 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x143c0f0c52501e1 0xf720f2c39508ae 0x1ecc07841eb872a 0x1d6c582872e83fb) (w 0x1e8c042883c8443 0x97e15482a70a16 0x3c43a985350e3d 0x1d6c397821304be)) (q (w 0x142c12f846515fa 0x25b42b7851084bf 0xaa2180c331095e 0x2e442bb425f84be) (w 0x1da415382ab057e 0xc1c2f9430589aa 0x14bc1b7836b0682 0x1eb40788329067e))) (q (q (w 0x7540e687d11002 0xc1c00e82fe8613 0xcc44b6836f07b2 0x1744184875b0442) (w 0x90c136859102e2 0x1be412b8251060a 0x11c438686950e92 0x1bc15482130e5e)) (q (w 0x5cc15f8b9115b6 0x7340f8818b0d96 0x1da40df825f054e 0x1f2a00ec1bf09aa) (w 0x1cf200ec01d010a 0x1c34037822106fa 0x760408637003a 0x74a121c99301e1)))) (q (q (q (w 0x44142425f836a 0x7442728ab90746 0xbfe160857b0b02 0x3a182c0cd001d) (w 0xec6008830982b2 0x46c0f98209029d 0x52406d81470542 0xf64285800c87b3)) (q (w 0xec4117830915de 0xf6608f886e845f 0x118c006818d148d 0x142c1ec8c1515de) (w 0x32117c3b1045e 0x2040a38209102a 0xa0c3c780dd1266 0xf6618483b10292))) (q (q (w 0x24cc5778be9028d 0x1e3c1ec814f01ba 0xc241d881490506 0xffe105831287b3) (w 0x149c260851f08c6 0x309c15c83950c66 0x323c4b685c50562 0x16b42d786210c72)) (q (w 0x8bc1d8815b0b62 0x11f4032856a8827 0xbc60a800d08c6 0xa64086814701ae) (w 0x95c13382cb0426 0xbe0b9814904aa 0x228410981e512d9 0x1b4436a82570852))))) (q (q (q (q (w 0x68c01786e50dba 0xc240fa81f302e6 0xec42098081045e 0xec41048412805f) (w 0x228422b8c1480cb 0x242c33082130606 0x1b3435a86bd0d72 0x68c01781530d8a)) (q (w 0x104c032808103e6 0xf6411783b10612 0x1ffc351844e805f 0x8c1b88a150c0e) (w 0x4340e48091012e 0x7cc01780c7028e 0xec4209808100ca 0x119a017c5bf0292))) (q (q (w 0x1964ae831309ae 0x4a117c801198d 0xdaa1d8c01f0172 0x1d04446436b929a) (w 0x82c5c243d98d1a 0x1bf406686468827 0x141c11b444d8022 0x116e29080f0846f)) (q (w 0x3c2259c51f01e1 0x118407844bf8a46 0x1356283854a88c3 0x3c2233c50708cd) (w 0x141c11a44e58a36 0x143e29f80f0846b 0x3c2115c22b01e1 0x8b4078451b8a82)))) (q (q (q (w 0x11962838464845b 0x3c228fc50710c5 0x247c078452190e6 0x149649980f08a47) (w 0x26f229fc88301e1 0x53407845418a0e 0x152e51d80f0829b 0x297a2b7c5071375)) (q (w 0x1f3c078457b8a0e 0x163e56180f08b1b 0x2e322cac77701e1 0x26ac07845a38a0e) (w 0x16ae3c880f08b4b 0x2afa2e2caf501e1 0x2ebc07845db8a0e 0x18fe52e80f08c2f))) (q (q (w 0x3c2329cba301e1 0x141c502466593da 0x1a8e61880f08d27 0x3c2352c7c301e1) (w 0x141c4f146e1982a 0x89e11380f08def 0xe9a07ec0fd01e1 0x141c1b143a78a0e)) (q (w 0x1476283851c86c7 0x3c22a4c54901e1 0xad4078470b99d6 0x1c7643b80f0856b) (w 0x3c2396ca9f01e1 0x1f5c07843c98792 0x1d1e28387ec8e77 0x14223a8cb7301e1)))))) (q (q (q (q (q (w 0xa7407845098a0e 0xc8619080f0853b 0x3c23acc5071335 0x141c569475f8eea) (w 0x1d9e4c180f08ecb 0x3c23bac78301e1 0x55407846158c2a 0x1dde283882682ab)) (q (w 0x3c2098c5070261 0xe8c078430b8616 0x14628380508747 0x37a3c1c5071131) (w 0x2e407840df8a0e 0x1e1e28388c88173 0x3c23c8cb6b01e1 0xf0407847a3911e))) (q (q (w 0x5fe283817e8783 0x3c206ac0d501e1 0xbc07842ff85fe 0x1962838064805f) (w 0x3c2117c507045d 0x15456240f18762 0x6d40fb8b0f097a 0x53c16c40558316)) (q (w 0x2b409f812f0fc6 0x73c02a8ba9016e 0x7c40fc8209039a 0x99c0c581b503ee) (w 0x1e5c36f405594c2 0x41c0b1803e825f 0x2cc0568009020a 0x2b4193410784b2)))) (q (q (q (w 0xa0c2b58237020e 0x136c0da8cfe820f 0xb5a11bc14f19c6 0x1dcc6094259840e) (w 0x11e45ad873685b3 0x101c17c8739164a 0x1cd40b981ed003e 0x29843fa852504c6)) (q (w 0x384380806f0c56 0x3860428083001a 0xc9e3808b590e25 0x291c0b9818b0e6a) (w 0x18ac2aa82588763 0xc5659583150e72 0x17d45bd867705ad 0x2439187010e26))) (q (q (w 0x58443e44078e6a 0x18ac25b8c750292 0x101e0048407040e 0x1cdc20388530e71) (w 0x62c1338283062a 0xc561d88487148e 0x15ac39183e31301 0xc5429287010e26)) (q (w 0x62c39a83b1090e 0x8a44374315948e 0xec600486d715be 0x21f439c83610e7d) (w 0xb4c0fc82070562 0xa2c133862b05ae 0x38414185550762 0x1d7a070c3150102))))) (q (q (q (q (w 0x1c8c36b81230d4e 0x126c39e43158e7e 0xec6137825286c3 0xc02203c8590909) (w 0xc0625587230a7a 0x812242c8c70cb5 0x126e00380830382 0x2b22283c8a303e5)) (q (w 0x1ae20e0c1c108ce 0x116425846778136 0x1c8c1f6872e8963 0x2cb407b8b7c8d4f) (w 0x19de33b86c48f2f 0x1b8c39e8c250cf1 0x1b5c0f4866c8f53 0x1ece0a5887c8f5b))) (q (q (w 0x1f0e36b81e708a1 0x1b7c36b8c870da1 0x1b1c26886b88f8f 0x43c3ea44d18d8a) (w 0x1f460d887648f9f 0x1af23ebcc870d8d 0x19823f3c6610856 0x1afc3f383e312f2)) (q (w 0x176449682d68fcf 0x154e295852d0aa6 0x1fb632081590d7d 0x1afa3f7c1530d7d) (w 0x18454a47f582b6 0x24e0948093028e 0x2a5403082090121 0x592030c081028e)))) (q (q (q (w 0x1dc4030812b0282 0xf400880810126 0x19843fa861f0bbe 0x1860a487ed0fde) (w 0x24e01d8a1519bd 0x4404082090a31 0x18603081490126 0x184049c7ef0cc1)) (q (w 0x1fd430f40618fda 0x7e4168406180c2 0x7cc4518bb68253 0x82403f81f50257) (w 0x204181814902cb 0x4435f815b0c3e 0x84c25f40938126 0x24e0498a38897f))) (q (q (w 0x275c36645198d7e 0x16623f6c6b50a32 0x32c22ccc487093a 0x18dc01982d50406) (w 0x1be43a486950cf2 0x1fbe0a7845107da 0x25ba3fac4530e79 0x128c27085051976)) (q (w 0x640388c7a8947 0x27c2282c1f90416 0xb142d1438f871e 0x205616085da9023) (w 0x53c5ed80110295 0x2f1240dc2c5038e 0x1552413c4e1041e 0x338c412820b0022))))))) (q (q (q (q (q (q (w 0x138440d8827029e 0x20962708bc49037 0x209e33181530dad 0x20de189820b1759) (w 0x21ac40d84a30bbd 0x1cd42fa80128947 0x22c422987230e6e 0xb1427085c508ca)) (q (w 0x2d72421c0bb0846 0x2d42d08191000e 0x20dc2ef820b08ce 0x128c1b888430626) (w 0x13842e2881b048e 0x5fa003c86b058a 0xf8c4e6801308a2 0x21ac2118441000e))) (q (q (w 0x206c27082470b8a 0x2d64088007858a 0x206c138896f1049 0x27a40094191858a) (w 0x91c1c7870d090e 0x9a43c682bc871f 0x18dc40281ff0406 0x1d4c26f838f1942)) (q (w 0x6443a486950eb6 0x91c2b68ad50032 0xc2c00381231036 0x64616284e1016a) (w 0x137c42283710fe9 0x13842c284230616 0x1a6c4a342bd858a 0x206c0c882bd09be)))) (q (q (q (w 0xb1405a830b000e 0x24fc31b40b589c2 0x7e410788290e7a 0x1c40d80b5063e) (w 0x138416285850846 0x1e7c1b08678800f 0x17e436840b588a6 0xabc41f41918cce)) (q (w 0x180c1fd83b2857b 0x9b42d985970c1a 0xaac5e2438f84d2 0x1a041c7896f05a6) (w 0x13842b684e90db2 0x7ec04a43b39036 0x640be847702fa 0x13a416b896f0466))) (q (q (w 0x92423b4095848e 0x5b410b8095071e 0xb042c085270a26 0x13842b684e90766) (w 0x141431840959036 0x1c1c2708bc506be 0x227c16085810a8a 0x153c270809508b2)) (q (w 0x2c2204ac46500b6 0x13842d18815068a 0x25b43f0801282fb 0x161421187050e4e) (w 0x25436d874d0582 0x1384123817d00b6 0x19c204ac4651036 0xe3a0bec40f057a))))) (q (q (q (q (w 0x68c392882d1536 0xa54138810f02d6 0x13a415785f9107e 0x874232881b0ada) (w 0x5ae003809502fa 0x1aea0fdc4590ce5 0x13842c0852700b6 0x9c40fd838e842f)) (q (w 0xaac0e382d3105a 0x5ac32e866f042e 0x119404a821d02fa 0x1c40d856d09d2) (w 0x17540fc8312812b 0x20da0b5c2d305aa 0x16042d185270ed6 0x1ef443e417d89c2))) (q (q (w 0x15fc211845303f7 0xdc422b85130a4e 0x20b44308014842f 0x1fdc41f8295042e) (w 0x5f41558c4b038e 0x1384123828b043a 0x5604a80071036 0x119c3d885ff0b09)) (q (w 0x138441b849d1896 0x71e1a282d282fb 0x71a10bc61d0e45 0x168c40a82ab002a) (w 0x1384123809502fa 0x156a00ac0071036 0x26d4280409584e2 0x5f627087750846)))) (q (q (q (w 0x114c04a836102d5 0x121c003881b048e 0xdd4280837109fe 0x25439e416b89c2) (w 0x138427f848702d6 0x13843fb85c482d7 0x18544338230838f 0x89c22284630782)) (q (w 0x1dd428781c706b2 0x1384123816b0626 0x24d41458015000e 0x22d404a416b9036) (w 0x32742c286e3039a 0x25bc45a423389c2 0x91c3718345012a 0x111449a85d6812b))) (q (q (w 0x2541608581079a 0x8cc003881b09c2 0x1fbc009409582d6 0x7340be86d68467) (w 0x5ac04a85c50582 0x25600a881b09c2 0x4c1b8881b0169 0x19f40e680070a02)) (q (w 0x91c04a852709c2 0x5ac430873c82d7 0x99c352416b9036 0x15fc0e3877110fa) (w 0x5f433e82c109c2 0x149c33e81cd02d6 0x54003881b012a 0xd042118232812b)))))) (q (q (q (q (q (w 0x83c12387bd03f2 0xf3422283590a02 0x171400385850b02 0x5427080950556) (w 0xd6428081f905ae 0x16142c083cd088a 0x206c00380950556 0x128439d400789c2)) (q (w 0x5ae18b8a72812b 0x94c4fe821d0da9 0x18b407789fc82fb 0x5645be41c7974e) (w 0x16fc18281c68467 0x4444d48700838f 0x1a2c1f0841d0832 0xfa4391839d0e66))) (q (q (w 0x16fc00783ef07e6 0x92600782330846 0x8641478a3305a1 0x12a422b80270a2e) (w 0x51c040801914e2 0x108c0068851022e 0x1bb439987230d16 0xd0608c81468433)) (q (w 0x17242a0821900f2 0x1c044c0896d0e6a 0x564391839d0aaa 0x31c07480cb01d6) (w 0x4b40e385190492 0x108c2df800f0292 0x18418283b0838f 0x46c03e807909ce)))) (q (q (q (w 0x1862aa84f70426 0x296c0e1896d0e6d 0x1e4071823480f3 0x1c0403081470166) (w 0x46c27b81490612 0x71c2e0839d0586 0x52c2df8423001e 0x198c0a8862080c3)) (q (w 0x1cd40a9867080f3 0x38e64681048167 0x329406280af03c1 0x149c25f40af87a2) (w 0x146c22b8a98818b 0x146451a41c78ece 0x10f210cc6bf07c6 0x1b0c3f589810732))) (q (q (w 0x119c2ce86b70d82 0xdec1bb86c710f6 0x1afc3f3812307c6 0x1b3400989cd0692) (w 0x115422882190d72 0x48e35f83e30a32 0x1e0210cc39d05f9 0x9e400989ff060e)) (q (w 0x1adc33f86c104fa 0x1b2c213842508aa 0xf8c35f84510246 0x154a124c6bd0a32) (w 0x9242af855d061e 0x115435b867f0d82 0x114409186cb084e 0x1af428c83e30d7e))))) (q (q (q (q (w 0xdc42b086cc8247 0x115446386c70846 0x1af435c8c8708a2 0x146435f81231312) (w 0x13dc368412387c6 0x1882124c213043a 0x9e62d78a7b02b6 0xb2c0d18a5704a1)) (q (w 0x9f610e883f06f2 0xa9409980ad0469 0x8d60ad8c8e8267 0x8740a28c3703ed) (w 0xe7408a841c854b 0x1b3c36a8449022b 0xc0c0b242c38dae 0x4120b2c0110102))) (q (q (w 0xe406b84d5015e 0x11f41c882ed1146 0x15a42b5801118b6 0x37442687be8073) (w 0x58c07188ac815f 0xf4407980a881c7 0x65401c80968153 0x7cc0fa81c90396)) (q (w 0x36c0578209107a 0x38c054810b007a 0x58c2b480110102 0xf618a866c8073) (w 0x1afa04bcc711121 0x4c2a380a982fe 0x1afc6128660815f 0x1142071c6bd112e)))) (q (q (q (w 0x305a079c453026e 0x1c8c335862902a2 0x1e4093410b8dfe 0x1b9433186d10dbe) (w 0x1ae43eb86be80f3 0x9d444441278a32 0x3344fe87310e5e 0x14a44b5888882a3)) (q (w 0x196c32c839d13fa 0x1afa0bfc6410c96 0x54428c86bd1226 0x5460098b2d02fe) (w 0x190c0bfc42b0f9d 0x72631d864d0c96 0x1b6416b82c3167d 0xc0c09542c38dae))) (q (q (w 0x1884040865f0e8e 0xb1416181f9040e 0x1b7c1bd81af0cc6 0x1b5400f8471002a) (w 0x1ad400886d70da2 0x8dc64386de8257 0x1d1c233800b0826 0x62c0c384730ade)) (q (w 0x99c095828301ba 0x2e00886d70da2 0xdec47581151819 0x28b436f41158852) (w 0x10a44b686dd022a 0xe74008800b0dca 0x1b5436886d70c86 0x7c23886d90d9e)))))))) (q (q (q (q (q (q (q (w 0x1f5444488e48017 0x32095c9fd08a2 0x197c03d82378606 0x1e9c42b81f90102) (w 0x17dc33c875b13ae 0x4ac1f687bb043a 0x1ee1ce896d0022 0x4ae39e82b1103d)) (q (w 0x1ee4564805508cd 0x442a080dd0316 0x1ee03d812a80ab 0x2c3c25e83291115) (w 0x1fb2095c1b5073a 0x7c095817314fe 0x3441f5888c8257 0x94c47581110a5e))) (q (q (w 0x1d5c3ea888b184e 0x1d0c2ab821d0562 0x4ac23386c50d1e 0x4ae00f839d12da) (w 0x1afc0da849303a5 0x15403d812b0e6e 0xe744b6801104ce 0x252c20c407b803e)) (q (w 0x444068852b13fe 0xe743ea82530a2a 0x10a403d412b843a 0x1ee02a86bf0d9a) (w 0x10140b984570059 0x99c03d821d04a2 0x16ba03dc011003e 0x31c0868149056e)))) (q (q (q (w 0xac4129829705a6 0x1af43918731043a 0x154008826700f6 0x1d1c104850680f7) (w 0xade00880810606 0x199c15b85ad13ad 0x1ae4387821d0bee 0x99c02a807b0dfe)) (q (w 0x3c4eb865a80ab 0x156005826700aa 0xc7c44d846702ed 0x24ec019407b893a) (w 0x30ac03d8655190e 0xb5c15582ad03f2 0x191431e864f05a6 0x99c007864d0c96))) (q (q (w 0xa3433b4033803e 0x130426d851514f6 0xaac2c185850a4e 0xdec4684177873a) (w 0x1cdc22b8a70855b 0xa3c1948517055a 0x108c4b687d50832 0x1002147c39d02ee)) (q (w 0x29fc5d382cd1832 0xa3e14786bd0e46 0x177c0b984570631 0x4bc0bb8a7f080a) (w 0x7c147872b0d8e 0xadc0ad863282ef 0x4be39c812f05ae 0x24e4db82790125))))) (q (q (q (q (w 0x24c3918a7b0d7d 0x15942c285270846 0x13d427984870982 0x7c15b89cd0876) (w 0x6d4233409399c6 0x9e60fa81f1181e 0x9e40b98a7f01c5 0x440bb812f0126)) (q (w 0x14644db40938556 0x4be0978a7f0d7e 0x12043f985a108cd 0x108c097817303ee) (w 0x7442c085850ac6 0x24c0e281f90022 0x24e15582670506 0xb4a097c21d1771))) (q (q (w 0x24c094812f0a32 0x24e141801104ce 0x82c03dcc4b00f5 0x2c01980110126) (w 0x7342ed400b80aa 0xce008828717ba 0xa1c049c18b04f1 0xce019812f8022)) (q (w 0x19640bbc8c31359 0xcc007864d165a 0x2e02a82670016 0xef42d682b70145) (w 0x4c2019c7010846 0x73c06e87b902be 0x4bc51782870cce 0x7c38683ed0066)))) (q (q (q (w 0xce00887010dfe 0xadc2d682590c49 0x642097c0150e12 0xa0c35c812f0146) (w 0x15400586470066 0x28c0f1400b84ce 0x50c3ef4033857e 0x6c401986f7054e)) (q (w 0x2c13386470022 0x1ee415087de8067 0x7cc0e686f680ab 0x50c02a812f8362) (w 0x1cda02ac0110282 0x42c1ce896d08a6 0x9443f3410b8876 0x11f419f82ed0a3e))) (q (q (w 0x5cc0858afd045e 0x20413c88ab029e 0xb043ff812f039a 0xaa410982a704ce) (w 0x154008857b050e 0x15415382bf0026 0x4be0e687b48217 0x15400882a70216)) (q (w 0x221a02ac0110362 0x119c0e181b916ba 0x42e40485571896 0x196c2298bdd10f1) (w 0x1e4c08a801905a6 0x193c322828b08e2 0xa24085865506f6 0x19343258649050a)))))) (q (q (q (q (q (w 0x2c0198055001e 0x338c46e400b84ce 0x2cec211863b0942 0x114c0d7865b165a) (w 0xa2c2388115190e 0xdec324864f0c8a 0x2aea019c64d0caa 0x121202ac2c1057e)) (q (w 0x42c59680550b46 0x1934007800b0066 0x1d8a019c64b0c8e 0x42c3b28c87118e) (w 0x1560088c070362 0x45608587390e56 0x2b7c0c6803b0069 0xd60088081115a))) (q (q (w 0x80c16b82690f89 0xd421d862b040e 0x31c4ff82f105e6 0x15434586bf13fa) (w 0x301c009828b08e2 0x454008810b0a9e 0xd46438722806b 0x59401c4035822a)) (q (w 0x81c27a403982c6 0x456395862900ab 0x4c63e88c0d0fa5 0x323c2118213058d) (w 0x4c402a84530a2a 0x10ec08a839d0a4e 0x1ce2098c013090e 0x10ec098862b00aa)))) (q (q (q (w 0x15a42b584870072 0x301c238803507c6 0x1c3a01ac0110216 0x1bfc4248c0d0fa2) (w 0x18940408c7480ab 0x42c01a870100aa 0x15ea01ac011180e 0x63456340558242)) (q (w 0x2b408041318012 0x4fc0a2886f0eb2 0x2f6c52182230286 0x301c09881b10416) (w 0x1e2423341658022 0x64604288d7031a 0x2b6c19f813f15f1 0x292c15480ad1002))) (q (q (w 0x6fc006811f01ae 0xb041d341c38022 0x292c15f879f0556 0x2040f7801d0876) (w 0x47c56d80130022 0x70c2338b6f001a 0x15401a81650322 0x3200ec011180e)) (q (w 0x524008805515f6 0x53c15f8a4a806b 0xd404081ef15de 0x119c0168011031a) (w 0xb600e8011180e 0x50c0a782bf147d 0xb400e87890102 0xb04349401d8022))))) (q (q (q (q (w 0x70c52585670ad6 0x7423e818d001a 0x15401681bf15fa 0x2c0198011180e) (w 0x316c2438114803b 0x115439783e30ad6 0x18a41be85af0f3e 0x95c4b98378805b)) (q (w 0x17c45ed81730346 0x1cba01ac081043a 0x321c3cf83e30072 0xa920b2c7230dfe) (w 0x95c5d381730596 0x9f408688ad018e 0xd439585e302ca 0x1c8c00f81630102))) (q (q (w 0x1af400e86d5043a 0x39c0058011180e 0x2c37f8723005a 0xb6073801d003e) (w 0x59636881e90ccd 0x6462158c2510e9 0x198433c896114f5 0xf8c1f681910cc6)) (q (w 0x68c3d6854702ca 0xe740058011180e 0x39c00e801f005a 0x1e520b2c15f0292) (w 0x9a413687c518b6 0x114c05a83e307d6 0x11c42a3882905ae 0x19743308b550323)))) (q (q (q (w 0x1b420dfc1f9003e 0x6fc21587cf10ea 0x7400f800b180e 0x57c0a4802d01ce) (w 0x4409f816503e6 0x1b5c5e5862a8387 0x5940f981f90386 0x4400e813f02be)) (q (w 0x121c553416581ce 0x149c60885670e72 0x18ac38081f90a2a 0x70c3de82d08387) (w 0x7e435f821d073a 0x280c29385148387 0x1cfc155821d073a 0x301c35f81c30562))) (q (q (w 0x7c01686d70016 0x70e00880e7003a 0x78e0a380c704ad 0x301c00f817f037d) (w 0x39c00e800b0022 0x5fe0a781c3005a 0x414080816b007d 0x5140f68aef017e)) (q (w 0x11520b5c011010a 0x28540f141bf86fa 0x5ac0fb8173031a 0x2c008821d02fe) (w 0x27f20bfc16501ce 0x16642b541e38f76 0x28540a380c703c6 0x7c0b581f7031a))))))) (q (q (q (q (q (q (w 0x48c0b2802d003a 0x39c0058011180e 0x5ac5a3866082d7 0x2c0088c0702fe) (w 0x5ae0e181f901ce 0x1ad434081f90321 0x18840ad86d106fa 0x56c60b86d082ff)) (q (w 0xb1461a41918c42 0x64421184290dca 0x7c0e1816b02fe 0x740058011180e) (w 0x320b5c02d01ce 0x7140b5417f8382 0x36c451817e82d7 0x319a0bfc01101ae))) (q (q (w 0x5940b581090046 0x4460380390ad6 0x1ea20c8c0e70016 0x3405f87ad07da) (w 0x5940b5810516e2 0xb41ce800b0022 0x68c073801d003e 0x4220e0c17f0322)) (q (w 0x7d40b581630076 0x2c0088085031a 0x151c3d641c381ce 0x3405f81e3829e) (w 0x5ac0e0810516e2 0x74005801102ca 0x70c0d1802d01ce 0x2ac00641c182fe)))) (q (q (q (w 0x204456810500ae 0x440e181c102c6 0x2ae0bf80e70016 0x45c1bc81e70839) (w 0xe740868057001a 0x319c24140578346 0x2fc04081ef0202 0x406008815f0606)) (q (w 0x22b2082c8270f85 0x68c0f141178102 0xf8c0918057022e 0x301c00f802d0156) (w 0x5fc073801d0016 0x40400641c18022 0x5940b581c116e2 0x7c43f8057022e))) (q (q (w 0x48c0bf802d003a 0x2c0088c070156 0x8240b5405781ce 0x2140c681f50157) (w 0x19b202bc01100ae 0x40636b86bf057a 0x2ac0f94165842e 0x3352055c01100ae)) (q (w 0x4fc0a283250106 0x4020bfc0110102 0x199a080c10f184a 0xbba080c1010d5a) (w 0x1fe4087c40906b6 0xf8c1e581050202 0x4020e0c01f073a 0x275401e807907da))))) (q (q (q (q (w 0x1ea419f847f08ce 0xfc17485ff0636 0x6440848c670446 0xc940bf814f0382) (w 0x20409f814502d6 0x15c01580ab0106 0x301c00f802d073a 0x39c008800b003a)) (q (w 0xa7c21580f2805b 0x4c1ce810102ca 0x1b5c14087c6807f 0x3341f7817c80af) (w 0xfc35e864b0c5a 0xfe009805702ca 0x18b433582af1165 0x229203cc6bd0c96))) (q (q (w 0xe74612863b16aa 0x4c2aa80a900f2 0x2cb424e863480f3 0xdf41c240a98026) (w 0x1e436886d70c42 0x4c2aa803f0152 0x2ae2aa80ae80f3 0x1afc315826f04b1)) (q (w 0x2ac05483ef0f4a 0x155400980790066 0x8fc19b4079805a 0x2ae27a82d705aa) (w 0x226c07a807b0a3d 0x2cc4380407b893a 0x121c1338b3a815f 0x3ce1038c1305ae)))) (q (q (q (w 0x3cc080c5710c55 0x1ec3d280af0213 0x1e5a0b2c555165a 0x2a3413184d9018e) (w 0x21ba0b5c02d0aaa 0x5fe19e817d8282 0x14c2a388d5074d 0x1f2c64a8147010e)) (q (w 0x5ac0c7817f04ba 0x24c01681670aaa 0x1b5a029c02d0512 0x151c315866d1016) (w 0x1554049801900a6 0x14e016807902ca 0x2ac16b82f301d9 0x19343158739040e))) (q (q (w 0x10ec34587230e02 0x14c2a7807b0a8e 0xb42aa847102ca 0x1bf42158c1680a7) (w 0x19a438887130c4e 0x14e016855500a6 0x138c38f825b1281 0x1a8403881ff0676)) (q (w 0x189c37e811b0126 0x15543898649003e 0x1cf203cc053005a 0x3da043c62b0522) (w 0x114421d842310d6 0x1932055c55508aa 0x21e2aa80ab010e 0x18ac06380711281)))))) (q (q (q (q (q (w 0x215422a87870e02 0x21a055c1db0876 0x5942aa80ab00f6 0x1ec049801880f7) (w 0x14e029802d00f2 0x2bc08080f30481 0x1e600985550152 0x27f203dc1bf0c31)) (q (w 0x18a430f8087819a 0x1ee009807b02ae 0x1bfc32380870d71 0xb42aa807900f6) (w 0x150a03cc0530026 0x193400986bf019a 0x2a407987a480f7 0x1e4380862b00f6))) (q (q (w 0x14e029802d0aaa 0x1e61b8889b0875 0xf8c2aa845500f5 0xb4029840d00f2) (w 0x226c07a810e80f3 0x2ac00c40878ff2 0x155403c80870126 0xb4029840d07c6)) (q (w 0x27f4063894080a7 0x1c04315807b00e2 0x862038c5550e46 0x10941b187830bba) (w 0x11441be83870706 0xd944a0407988aa 0x1e4063862513fe 0x21e238845513fa)))) (q (q (q (w 0x1bfc325808d0c51 0x21e0388555010e 0x24e35e890d0c95 0x1e430c88bd0c3d) (w 0x1c40438093073a 0x1bf2038c55508e2 0x1c4c3248627011a 0x99c4024079805a)) (q (w 0xf8c596810118b6 0x76c108807900e2 0x14c0fc802d0aaa 0x1e62aa810880e3) (w 0x6dc0e6802b0efd 0x4c00f818b038a 0x2bc10587a500f2 0x64029802d165a))) (q (q (w 0x1edc37e407980e2 0x1e401685550e26 0x62c41d80ec810f 0x193403d848705ae) (w 0x155464384f50e46 0x23622a873880f7 0x23403d84550e01 0xb42aa843b010e)) (q (w 0x1c400c805303f2 0x1c400c820b00f2 0x52c01f405380a6 0x1c61048052807f) (w 0xfa02bc12d00ad 0x1aba01fc08118ea 0x41203cc08102c2 0x1ee596881914fe))))) (q (q (q (q (w 0x412043c5fd00c9 0x5cc596807b01c6 0x197c03c808103ea 0x31d4016805300e2) (w 0x197c03c803f010e 0x14c040802d00e2 0x82432f84b6807f 0xfc09e80530102)) (q (w 0xfbc093403f805a 0xee2038c6bf0c82 0xc1422680c309fa 0x149c03680a70ad2) (w 0xe742028a7b08ae 0x87400c82670c5a 0xfc02b801300e2 0x1e4c0614079805a))) (q (q (w 0x30a03dc253060a 0x115c03683051782 0x1e41ce84050556 0x15c10e807b0c5a) (w 0x4c01f80710032 0x108c0994057805a 0x5240a582ab021a 0x2a0430488410832)) (q (w 0xfcc1f487a5111a 0x5b41ce89fd015e 0x9540bd8253043e 0x1b60098071019a) (w 0x1c8c53384150e55 0xcc137806d0dfe 0xb43c1807100ae 0xfe01f80190026)))) (q (q (q (w 0xfbc0fc83890f0d 0x4c3918a670126 0x4c31a89fc80af 0x127400980cd00ae) (w 0x190c29c8c1080af 0x15c005801d0c96 0x15e01f8013005a 0x127402b81231151)) (q (w 0xfd201fc02d007e 0x1afc36580579186 0x143445e406d8a32 0x27f412987230ef6) (w 0x1b603680cd165a 0x190c32c84390255 0x192c31e864f0c82 0x4c00e800f0c8e))) (q (q (w 0xfc0a88819165a 0x20640a8806d005a 0xb4009803f165a 0x1c340ac8056807f) (w 0xaac2d140578e02 0x119c23f406d85a6 0x157c29384871066 0x1b40ac873d0aba)) (q (w 0x1cf4409894a80e3 0x18422884190d16 0x32417880710846 0xe744fe89ff0196) (w 0x1c8c533806c80e3 0xfd43c5406d80e2 0x1824418855c80e3 0x1c40ac87390e7a))))))))) (q (q (q (q (q (q (q (q (w 0x11443c9873880e3 0x1b4038842300c2 0x28cc4a0406d80ae 0x31c17983650be6) (w 0x233c22a804f084a 0x1be44fe89ff02b2 0x9dc397873d0d2a 0x1e0c02b806d04fe)) (q (w 0x171c39e406d965a 0x1e4c4f787e480e3 0x9fc432873f02b2 0x1cf403888ce80f3) (w 0x1b6596806d00f2 0x1c7c64388230e35 0x1b438985bf0dfa 0x83c281406d965a))) (q (q (w 0x1f6403cc37100e3 0x16fc64384550e36 0xdc4404813680f7 0x10441988846810f) (w 0x21c2298c0d1206 0x1f0430685b70ba2 0x1ec1fe83f905ce 0x1ba42a784711856)) (q (w 0x1bf42df87130e2a 0x136c40189de80f7 0x23600f84d90372 0xfc036807b0e21) (w 0x1d8a03dc02d00a6 0x14546438527012e 0x9842e8821305fa 0x109418380c70f82)))) (q (q (q (w 0x27fc4fe8363084e 0x5642288455118e 0x24e1ce847107de 0xa9c00682c10239) (w 0x29d443781a30452 0x2a6145873915be 0x56404985e308a9 0x63c3c180a907de)) (q (w 0x1b408581b702e6 0x2a603d802d007e 0x11541b888090bc5 0x2ae39183ef02b2) (w 0x2252061c20f0325 0xca425d884108ae 0x68c1ce85a103a2 0xee403382c881c7))) (q (q (w 0x31c44488a49007a 0x145428b852708ae 0x31c077823281e7 0xa3413087e90c12) (w 0x1cdc07180f30426 0x1b5c53a81a3034e 0x30c3c180930e72 0xe740548bfb02e6)) (q (w 0xb4029806d0156 0x1612049c07b007e 0xaac39f84db00c2 0x8043c98609087e) (w 0x29d2054cc3b0e72 0x2b240d3873902e6 0x2a423387370aae 0xfc01685410dae))))) (q (q (q (q (w 0x21bc11481a88153 0x52c155811b00d2 0x1ce43c986090292 0x14c01680a90216) (w 0x22341d640a9807e 0x324155816100d2 0x10943ca83770196 0x114422a89fd05a6)) (q (w 0xe7438486910e8a 0x38e0ac879307de 0x2a4071849f00c9 0x14c036807b0156) (w 0x24c133803f005a 0x2ecc25e873680cb 0x5240a583ad0652 0x7440e780e305ae))) (q (q (w 0x7e410781cd038a 0xe74049826700ca 0x14c01f806d0156 0x1d1a032c07b005a) (w 0xfe01f80530316 0x108c32d886b0ca9 0x14e22888c7190e 0x164250854519f9)) (q (w 0x2cb40438b3b0ad2 0x19240e4805307c6 0x3c32686470c96 0x64032800b003a) (w 0x13b2005c03f005a 0x1da200ec27107da 0xa4c2e1402d892a 0x95c05280e50472)))) (q (q (q (w 0x12d4210841904aa 0x2045d9879a807f 0x14e380873700de 0x84c1ee839503f9) (w 0x6202cc0cd04a6 0x16435f87dd163e 0xbbc3268457062e 0xf1c4e687130e5a)) (q (w 0x185c2b2826707c6 0xd7426087370a1e 0x17ba02cc6a30b8a 0x1c8c02c84a10bbe) (w 0x16635184230dae 0xdba032c36b06d9 0xb6c25a81a31632 0x1be2036c2e105ba))) (q (q (w 0x224260882911fe 0xdbc1b4839b06e2 0x188c25582dd05b6 0x1b603681f9041a) (w 0x44376890d0c89 0xb6c25a836f03be 0x1b400c82e105ba 0x222c376406d8dce)) (q (w 0x21e158886080f7 0x1bac02d888b0df5 0xb7c16e84610dda 0x1b6005806d0de6) (w 0xb74595806f06dd 0x1a72049c6e705b6 0xb8416d80931042 0x12ba049c06d0de2)))))) (q (q (q (q (q (w 0xb6c23a8369103a 0x1b437882e105ba 0x1b637380930de6 0x24e16f82db1181) (w 0xb6c373876d0dd9 0x1b603686f505ba 0xf8c1f789f70c89 0x1ea054c06d0d6e)) (q (w 0x2a203dc2df05ba 0xbd404986f90a1e 0x1ba403d86fb0dda 0x1a0c37782e505b6) (w 0x1bac17180030002 0xe27c86e88003 0x191406e88cd0f7d 0xc1f683ef0df2))) (q (q (w 0x1b435b82df05c2 0x637680010dd2 0x94c4fe85271381 0x14b40cb40038a2a) (w 0x233a036c55f0aba 0x2cb4228800f165a 0x1154465407b8846 0x20bc31540938f0a)) (q (w 0x24e21d809308aa 0x1c02054c54b0e59 0x62055c7350376 0x9bc4eb40e38f26) (w 0x3de643870e81e7 0x10ac2f141058ec6 0x1b7a084c45108aa 0x1d8c3638761010e)))) (q (q (q (w 0x42e0848834810f 0x403a80730b11 0x2c4c0874e80e7 0x165a03ac7090e56) (w 0x43e00081dd042a 0x48e11d8245085d 0x4ae0da84db11cd 0x118c191885f09b9)) (q (w 0x185c35287af0746 0x4ce28787750ea2 0x2c14001898d01c9 0x1d0434687530842) (w 0x17d417d83d70d86 0x25b4198844715da 0x41ce83eb07da 0x4f60da8a488007))) (q (q (w 0x11943a681518936 0x111c1b441658016 0x14c444641678832 0x33c068878302ce) (w 0xfac0b282f907c2 0x2c001839d07ca 0x54436241658026 0x2c232800302ca)) (q (w 0x25d40c141658026 0x66c24681690036 0x180422f847508f6 0x17642f985bd0bf6) (w 0x4195833105f2 0x11ac234847482d7 0xfb41f0816702d6 0x76c17c83e507d6))))) (q (q (q (q (w 0x1920b5c1650026 0x8240fb843b00de 0x5a41c981c50416 0x11d423d846b02e6) (w 0x4c17c847108ae 0x196238849b027a 0x1a6409ec3710b69 0x654523806f154a)) (q (w 0x6c40e2863f0012 0x11c4231876705f2 0x2bb4606875c82db 0x2ba410582090876) (w 0x118c1e4802f02da 0x4c17c847100ca 0x1dbc105869e80cb 0xbe4238875b0662))) (q (q (w 0x6642c5416d8026 0x94c12b823f0226 0x84c0d182950536 0x3e40f08a4908e6) (w 0x306416b417b8002 0xdbc61581a102ff 0x60444680990eda 0x5ec22b847508f6)) (q (w 0x1d2434a816d0936 0xe7c1ea80650d96 0x11c417c816b072a 0x4c1f283eb07da) (w 0x612032c00102ca 0x117403b803f0406 0x16dc2cf85bb008a 0x39417d83d70442)))) (q (q (q (w 0x59c2108449088e 0xcc43a483eb12da 0xfe00083ed0eb6 0x17ec5ed845d0da5) (w 0xdcc1be85f30c6e 0xfc1e98aed0ede 0x1d240aa875b0662 0xfb40ed86cb0ea6)) (q (w 0x59400983e507d6 0x95201fc00100ca 0xe444e8267002e 0x107c21d8241008a) (w 0xdc41b984471012 0xf8c3b6836906de 0x4c1e983d507d6 0xdec4048756802f))) (q (q (w 0x12842ef403986e2 0x19cc03bc73b0eea 0xe422981af005e 0x134204cc3310822) (w 0xdc44048745002e 0x234c04c876d06d2 0x5e00983d307c6 0x2b6c2c481110dc9)) (q (w 0x1d2c037804501ca 0xbec0868775160a 0x59c2108423088e 0xfac198896d1116) (w 0x1dd406040998002 0x1dc017416b8846 0x6bc339816b08a6 0x5c46980990072))))))) (q (q (q (q (q (q (w 0x59401f801307c6 0x1d3c10585b4802f 0x1d9c576876d06e2 0xcc404c839507a6) (w 0x5c346874d08c6 0x59401f80650026 0xe6230825e802f 0x1df40ad8c0d0ea9)) (q (w 0x74410485c50c5e 0xe41c98a2d039a 0x594032803f002e 0x2dec1948368802f) (w 0xbe41c982090b42 0xfe00980390e6a 0x1ce2032c457109d 0x140203bc03f145a))) (q (q (w 0x2661058a430396 0x89c0d1850f0b99 0x10ec1048c7515d2 0x1bc1b884630132) (w 0x1cd417c85f506de 0x59600987370662 0x304c0fb80810c55 0x22dc243847d0e72)) (q (w 0xffc1c6416b8aca 0x13040d1816b0a1e 0xcc422b84af1142 0x204639416b8e6e) (w 0xe340d1837f0c56 0x3542ab85cd0e72 0x1de03b816502d6 0x108421d810d022d)))) (q (q (q (w 0x31c1eb83d515da 0x2cb45b7817304aa 0x149c22d41658662 0x121c128855b0426) (w 0x17f42f888e302e6 0x22c16b416b8102 0xcc4576836f0112 0xbc41eb84068113)) (q (w 0x5940b5862b0112 0x6b20b2c7370e7a 0x1084052804b0526 0xbec1eb83d304a6) (w 0x31cc31540a58002 0x2941b7808900de 0xcc40ed88a10346 0x2c4424b40a58e6e))) (q (q (w 0x12b40f98bdb03f2 0x914168416b8346 0x9cc2758b930b2e 0x17642e985e50716) (w 0x18ac0b5809b0696 0x17d41b7808900de 0x115c0b2873505f2 0x1a2c39b8331014a)) (q (w 0x1cf41f383f10e66 0x237c39e40898002 0x8c437040a58e6a 0x2cb40f4866d0606) (w 0x161c044416588e6 0x12520b5c0130d7e 0x125c0fc89510f4e 0x68c1bf835703e6))))) (q (q (q (q (w 0x5ac315873d02ca 0x1afc04480f908e6 0x820b6c4c10026 0x40c0c080d1006e) (w 0x19b41b780bf111a 0x1e8c39a81e905f2 0x340d181ef013a 0x20c0a2813f1492)) (q (w 0x1ccc345806f010a 0x12ec0d181648043 0x3e4239802102da 0xf9c1f88b2d07c6) (w 0x4c35f80890e7a 0x29425384968043 0xde5ae833f05d2 0xbe401b81b50979))) (q (q (w 0x1ac426740378e6a 0x12442a885730aea 0x2c42042c00108ea 0xb42698497040e) (w 0xbe401b84c1010a 0x115c230849b0e6a 0x2240b5862b0042 0x1cf43de83f107ce)) (q (w 0x1ccc34583e300ee 0x8600980170d7e 0x108402286b10b9d 0xf9c446836f0832) (w 0xde000839d07e2 0xdbc21088690bd5 0x116000888d0806 0xb442c481230b21)))) (q (q (q (w 0x9340bc8c190666 0xc3423c836906da 0x33c399868b0622 0x1cd417c83e101a2) (w 0x1b5a042c001073a 0x43439b8213143a 0x1f544b6842f14f6 0x21402283b5076e)) (q (w 0x33406780d1006e 0x2c39a82f907c2 0x1a2c3998021073a 0x5e00980170d7e) (w 0x3341378a8f04a9 0x8600986bf0c9a 0xaac5f385c50e7d 0x5d407d84c105a2))) (q (q (w 0x80412a84f509e2 0x22a4243849d0e72 0x3341f480210016 0x1a2c399864d04de) (w 0x4c00c83e30d7e 0x400b8011165a 0xde10088f88043 0x90424e89e90249)) (q (w 0x19045968487006e 0x84454801307de 0x5c00c8011165a 0x15457e401787c6) (w 0x116436887070043 0x1c143bb8511043a 0x1ae41ce800b08ca 0x46c26640378026)))))) (q (q (q (q (q (w 0x186c15886d100ab 0x15dc042c70f0556 0xdc39d870f0fb6 0x4438085650a4e) (w 0x1c3c0428c268113 0x118a052c701013b 0x199c38585df0942 0x1c2417f86d1075e)) (q (w 0x2943ba80070ea2 0x1c0434287030ac6 0x272052c0010d72 0x4438080a50d4a) (w 0x4a41c9409d8112 0x29401782d2814b 0xe424e815c814b 0x1c3c3ed8085014a))) (q (q (w 0xb1405840858e02 0x199c2d681f90982 0xebc22984f509de 0xbfc17386d10702) (w 0x14dc21187090c1a 0x15b43ba80070f5e 0x149c2b48267010a 0x1c043428703013a)) (q (w 0x22424380110d72 0x280a042c0010e1a 0x2c3d78ae9039a 0x87c0c08578813b) (w 0x1c1c28488e1065e 0x1f54194804d14e2 0x27438787db1116 0x1ae434287030ac6)))) (q (q (q (w 0xfb438680af0022 0x4c1ce84870e02 0x4005870508ca 0x15a42938036809b) (w 0x1c340448085009a 0x441f683eb07ca 0xf8c00b80af0e02 0x5cc52340178026)) (q (w 0x1ca401bc06f164a 0x5456c85e30672 0x5637f872708ca 0x149c2b98cd70ae9) (w 0x5e424385650f56 0x1a2422c8b2508ea 0x1ca2026c0010e4a 0x54398804d02a2))) (q (q (w 0x2c232872705f2 0x1c8c35e86ff0026 0x129421b40158022 0x16842d7833f05d2) (w 0x28b41c981f90412 0x13639180390936 0x7e436a82ab1571 0x21616b89d705a6)) (q (w 0x149c26384350ae5 0x9b4134856906a2 0x1cc4017808504ce 0x11f436440858e52) (w 0x1d442f18463022a 0x1dd42878007090e 0x1af402680850e76 0x192c00880150e46))))) (q (q (q (q (w 0xfac1f783e50e5e 0x4c00b872307da 0x1aa4396401587c6 0x5bc494868c802f) (w 0x16a409a404d82d2 0x57c08c883d00ba 0x440d980670106 0x2614237897c80bb)) (q (w 0x20243d284c30702 0x2c9c5968371061a 0xc242288453049e 0xa02033c0010852) (w 0xf8c23180b9098a 0x4343294085965a 0x8ac332886f0556 0x10a426282810113))) (q (q (w 0x1c5a04ecb2d07c6 0x27404240a5824a 0x7e445740858852 0xa5c0d1824b05a2) (w 0x17b404d40af8532 0x1624089804b1762 0x10ac07287550ce2 0x108c3a0868d1116)) (q (w 0x25fc420839d12da 0x1c9c4ff82f30662 0x12e00087170e9a 0x27c02583d702cd) (w 0x1cd41988841073a 0x12e3a687270e2e 0x3740af8c431609 0xf3c00180a5088e)))) (q (q (q (w 0x1cd421586710096 0xe744b68841021a 0x1c1439383310e2e 0x57c2f040038e9a) (w 0x10ac00886710936 0x210420c8651021a 0xe743618003117a 0xf62025c7270e2e)) (q (w 0x34406783eb07ca 0x12c1b383e107b6 0x1c5c1ce806f0d86 0xae436d404b8e4e) (w 0x4425c80210982 0x22f444586510652 0x1c9c2148717073a 0x1b0c232805b0eaa))) (q (q (w 0x674112405b8e6a 0x1e4204dc2d505a6 0x28c4087409f8316 0x1c6c3d280748163) (w 0x3461988920819f 0x174a072c0010b25 0x42f940f98002 0x40e00087c081f7)) (q (w 0x162208ac0010bb1 0x43fe41198002 0x4a6000834c824b 0xeba013c001004d) (w 0x400241358002 0x600081aa800b 0x118c01780a9002d 0x15740628252802f)))))))) (q (q (q (q (q (w 0xe600580388153 0x316243817311c1 0x2b1a08cc1190205 0xdba0a2c0090312) (w 0x1d9c5b0835f0f32 0x546390870f0aae 0x312c0d185ab01fd 0x54422b8463096a)) (q (w 0x643ae870f0816 0x3ac0bf40ff828a 0x23641b783e108f2 0x2d84133865b090e) (w 0xf0c4fb85650eaa 0x2914176851b0a46 0x3fc20583950756 0x3fe390870f0012))) (q (q (w 0x9820a2cb090cc9 0x54611585a50642 0x576115817d04c1 0x47c0a08ae50a41) (w 0x99c43781450242 0x51611580b902ba 0x46c33d81530e7d 0x11520a2c145053a)) (q (w 0x56c39f415d802a 0x18c16781d882cb 0x6cc24c82090f3a 0x3de00a80f680c7) (w 0x26820b3c189148d 0x2043124169866a 0x2fc40682ee82d7 0x416a416d81ae)))) (q (q (q (w 0xbe41b740018576 0x7140e682a682df 0x1ebc097858082eb 0xdb2097c18b161e) (w 0x18e20bcc6990bc6 0x56c39a416582ca 0x142c008417b8c5e 0x2bec040801082fb)) (q (w 0x46c4d2817d001a 0x5fe08b801082fb 0x35c0c0c05d0019 0xeaa0c1ca1502fe) (w 0x1d344c0863f077e 0x291c394818d08c6 0x1c1c0088167002a 0x2406d807d0076))) (q (q (w 0x54c339817d0306 0x16fc0a485c90b62 0xee20d84548013 0x1f627481370c99) (w 0x18406dc4530c99 0x2cb4287807d0846 0x13cc4d884ee80c3 0x1614260851108b2)) (q (w 0x27ac16286011666 0x10ac213863b01f6 0x2c9c325839d01b6 0x19341f583e50c9e) (w 0x2cb4287807d0c92 0x4e4030800f0a4e 0x108c06d40618c9a 0xd7c080837d001e))))) (q (q (q (q (w 0x2cb405d86490a8a 0xa203ec64d07c6 0x1f42c281cd1776 0x1e9400384e10c82) (w 0x193409c8b2d00c2 0x11e400d857c800f 0x191c052888d05f2 0x18f432781110016)) (q (w 0x1f5432683eb07ca 0x2dd42c040298c92 0x106401482810582 0x193409c87d5021a) (w 0x2cb40038565090e 0x1924325839d07c6 0x4e400388910846 0x38c3d240298c9a))) (q (q (w 0x4e413388b7025e 0x2cb400385690c9a 0x292030c00f07c6 0x1924323806112ce) (w 0x1d4422b8565090e 0x4e400388910052 0x5459683e30c9a 0xa60e585aa800f)) (q (w 0x186160858105fe 0x11944b68cd3049d 0x131414080330c8e 0xe7459683e3001e) (w 0x193421487d5021a 0xce32480070c96 0x21203ec11d08d9 0x1934325809d00ce)))) (q (q (q (w 0x3c00a8033000e 0x6000829e800f 0x3440de8433053d 0x11642ac86050346) (w 0x30ac052824f01f2 0x4e437e800b011a 0x1c5400f83f907fa 0xce00383ef0e22)) (q (w 0x21bc0868a150001 0x1c54343801f00fa 0x62000c56d0026 0x1bf409b810f078a) (w 0x10a46068a290002 0x1c54343801f0066 0xfbc3888b2d0026 0x1ac408c4001800e))) (q (w 0x223442084190226 0xbe42be80c90196 0x1a2c380800b014a 0x1c1f483f30e66) (w 0x43898723073a 0x67 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,684610371789201440),(1,128658296430694),(2,143617366974359995321851920390),(3,10201276440),(4,128649974784033),(5,1892467),(7,10200817688),(8,1425561),(9,1491030),(10,1491033),(11,75264487762134811003330593),(12,1425454),(14,4464621025927757226016),(15,1523798),(16,8670987630975827435635),(17,96768768417927),(19,14942272559708702466054),(20,1067456478330675314),(21,127005338452103),(22,138555109113945),(23,9298280538107340922913),(24,8117522241875069771915),(25,684610371252084768),(26,72844237712862868809408567),(27,6456878398586275545103),(28,15772475567),(29,72844274430684240670031904),(30,138550948626528),(31,71031107305394908827484239),(32,53198639705774138227523718),(33,139104059564093),(34,89803796053403640538067680106649261697396266718347270),(36,8117544759873206624395),(37,69519949760654046573223951),(38,126449676312611),(39,436899197540229197),(40,8634112118189758013490),(41,1053938529669619808),(42,103366643802269),(43,9335169442388971733017),(44,626472924144790091141651251296),(45,8892389115896487895142),(46,128653397794955),(47,132506721951920),(48,1139547611298488434),(49,76169263399711258249904267),(50,128108339191878),(51,70730683527833731021414491),(53,56825417187140972429074572),(54,2454456322104574240117851230183458),(56,132506722107537),(57,14351922699557398528015),(58,1080927140004429911),(59,616559428273781602318870601807),(60,132506721591377),(61,136354274148449),(63,53199193144131744341041287),(67,76171477301748375309123616),(68,71031291808870490322993243),(71,14026924169),(73,9298239979324428714016),(74,9335174024612338540658),(75,1139547611298463896),(76,132505111224462),(77,34458075478080090248921120),(79,1040432130981781618),(81,10469621793),(82,126454038577241),(83,9335174031757284933784),(84,63473070155292609173970966),(85,1035880696759640086),(87,569507429841041327053095518231),(88,2028481148238765653702734212497433),(89,126454307012641),(90,9150287675433960472608),(92,124257364795506),(94,9298275989426595807264),(96,1135035756072149085),(97,9187564043223495278737),(98,1049430530116640871),(103,131951596822640),(105,29319808829438574935531590),(106,139104932872306),(108,707149264204210315),(111,6863013050369298194547),(112,1121496924274450528),(114,1823976541990764550),(118,4243161012352741482521),(120,15167537238),(121,562982392705581081),(122,14295900304),(123,9297978736459100463136),(125,1824012830304206920),(126,129208120066162),(127,623997044324487255670467297394),(129,1747451636638908488),(130,9298239945236414136352),(131,5050854837628040146489009100734579),(132,1080917242788708381),(133,614090803520930393326896218144),(138,1837523629186318408),(139,788214607454060689),(145,517963990765641781),(146,123615616890470482393096210),(147,131953609867318),(148,307045703955143722258691358792),(149,139103992930379),(150,102264782405665),(151,1139544861646971055),(152,132506654728327),(153,1139547610358939762),(154,34155844189827211689476125),(156,1134990677303369817),(158,1121528812594921553),(162,1135009922716500082),(165,10470228001),(166,134155586928754),(167,10470162465),(168,846779546632380530),(170,1117021915707727986),(171,436897547668365329),(174,100062068342816),(178,138548129792033),(180,481939041500487691),(181,96216864636944),(182,4888585662718420348330140771704968),(183,463918595677175822),(184,1819509228529057826),(186,12550807706),(187,9334597490184164933664),(188,8855491051025005592590),(189,126453501706273),(191,84672664223889),(192,1053928634736328838),(195,127008761110703),(205,891353100192596835057327996998),(215,53332421509149),(219,1121499123901980838),(221,463919145969901590),(227,75263602223832685653844038),(233,129207784300714),(242,97863179329587),(244,50031738830877),(245,116004383023126),(253,9150422830156656410656),(258,8486322025257252274310),(267,85768349900827),(269,990879889489084564),(275,1099002566376079474),(277,102816619585650),(278,100617327632498),(282,1134986277444886561),(283,707149263667282054),(286,112434676557185976996888658),(289,842266599142613106),(292,9334759629665683824691),(295,128653061865561),(303,15772434607),(309,1085493966584332463),(318,52895744001403356337938458),(334,102816619380850),(345,1040432681274458250),(346,563012631691485213),(348,68726725247035),(364,9150620950603082883089),(384,69517846831832392396324943),(385,86321931640974),(386,684594975807381527),(389,1139527816330846322),(393,1121528814205984944),(398,136903225057464),(402,55616491349509745386061958),(403,57181517643814),(416,720662262109552779),(417,58830449418317),(419,132503769145519),(423,34155733491348372264804366),(425,96218408697994),(429,1121528813870227632),(431,136905372631185),(444,517946396431958042),(447,62129655373841),(454,1135039063197065312),(466,1134992876326314011),(468,102158438020457321854566470),(476,9298239979321207152672),(482,1085470326815842439),(487,8486020236247892090902),(506,9335043359741346840601),(507,10201284641),(517,1135035757279961163),(540,9334597487985141678112),(541,16107307089),(543,837753101963690032),(545,16913244361),(560,129208120270962),(562,15436898419),(569,136351924822074),(587,136355548889177),(588,16174669963),(589,1058472368484507787),(600,517973337956999210),(601,134155586912370),(603,6457081085311338004614),(610,9187451394952519966752),(612,3948044634570407501871),(613,72539681625894416395173928),(620,16980074635),(626,134705409581170),(630,4464621025927824343072),(637,72846377854976078946623630),(644,1053968764360048690),(645,12550791307),(647,139104933027954),(652,12214255649),(653,136905641074802),(654,8486020237897226706966),(656,842273746773524594),(657,9187564043225643262066),(658,101167351881842),(665,102816082534545),(666,4243233078744281964594),(669,13724936101522781667380),(670,1053968764360220768),(671,124259646742642),(675,702640713217277984),(676,124255217016946),(682,10201727009),(683,136905372786914),(684,4243233078744281899050),(702,4243215057748434214934),(710,1139547610090455154),(711,1135043460707270770),(714,1058473471284674674),(715,1842027226665910306),(717,1053928081154867259),(722,842274297670066290),(723,1135035757280067610),(726,9664315425),(727,79171347496993),(732,102816082608267),(735,704545),(738,1139547610761625714),(739,1135043453593067613),(740,128653061865505),(741,9187577528178417647654),(746,1116992773615460380),(751,139103053611165),(753,131947905630289),(755,3187027),(756,4612194984015730270287),(759,8633778840820672847931),(760,1085463728604979342),(771,85768417263649),(772,62126433959983),(773,1085495065357705382),(777,1080949678986199128),(811,1058472919313989746),(815,1040428282691068039),(818,1058449279075934322),(850,1139547609419415666),(851,136345482371159),(853,842269348994678816),(856,51132592922694),(857,129207784398986),(868,11745411217),(901,1139547610694262898),(910,842273747041992818),(936,134155587002482),(943,1135009371148664928),(947,1121520566325100658),(953,1117019159009239136),(954,139104932823154),(956,544999334170386520),(957,136349643341914),(961,942181),(965,1117024657037000736),(967,828762948495417479),(970,1080949679992873053),(976,8854874054028369190944),(978,131951596798041),(983,16980541611),(985,837755302799212600),(990,136351656443961),(991,1121496924475826326),(996,102814740201606),(997,12550627462),(998,6899911046515867697290),(1005,138544975421518),(1006,1044962120432017583),(1009,138550948626493),(1012,1040432126820319264),(1016,36574249303445074409611343),(1017,14832722063),(1021,544988887400439881),(1023,16912711773),(1027,132502963200105),(1028,136905372786896),(1031,4612231007314721300560),(1035,55616491363022193669849224),(1043,102265050841121),(1045,4464621029226963460152),(1050,74962256289176073404088348),(1052,9002812801486598889555),(1054,12685009038),(1064,14832722058),(1065,132506721837198),(1067,136349106503713),(1069,563012083009683516),(1077,139104395952285),(1079,12550815898),(1086,837755299040788512),(1088,508960090112655377),(1094,2028466290842674116885172300431366),(1096,16980541660),(1102,2028466291749516060052333485178886),(1105,1040427732666998930),(1106,436896997979717657),(1107,129758144512209),(1111,1035927981665894553),(1117,132506923434129),(1119,1058448728513773600),(1121,121502545149984),(1123,563003285842886688),(1129,128648968003619),(1132,463919145969926223),(1133,1053895095537590298),(1136,517972787999858726),(1141,508960090381549647),(1147,4169428084752130891850),(1166,103366643826845),(1178,11878760480),(1202,68723436552224),(1206,481935743771099215),(1215,396364601266618375),(1216,4243215057748501389391),(1224,4464621029227030569039),(1241,12415631392),(1254,136903761952921),(1259,68723436617760),(1261,1139544862318485597),(1266,842273746773524627),(1269,139103993299101),(1278,517963990832963606),(1279,517963990832963654),(1286,414381199000559645),(1296,96768768458795),(1301,14315123789751940145186),(1302,16175161519),(1304,32439150051353),(1305,14905419600110645796898),(1313,132502896590990),(1315,11745411214),(1316,129207784259722),(1322,1117025214578606255),(1332,7674633752569430810766),(1342,129204025663563),(1354,10268893322),(1355,100615380688935),(1365,85770296361021),(1376,824256600088977543),(1379,132502896558226),(1386,1139547061341700271),(1391,85221144526906),(1394,8634098644228005576842),(1396,1035927981665935530),(1398,481935193277063238),(1399,11745247375),(1403,2028466291749516073564784185065478),(1410,481935193277063182),(1415,15906234534),(1421,481935743771074586),(1426,517972787932479526),(1430,16644243545),(1433,1053925882802675799),(1444,977396031527518352),(1449,1134986279256858705),(1456,1135033558256771143),(1459,75264635363083714307678358),(1467,824254950284607626),(1479,139104127246514),(1482,102815746990234),(1483,1085463728873414798),(1497,7181434955),(1499,8486322025807343665286),(1517,132502896590993),(1533,837770698042949747),(1539,1040432681274695833),(1540,66498926925102680015872140),(1573,136905372786877),(1581,1121528813870317752),(1585,76171476923422911161360416),(1594,102816082436238),(1603,508960090113040416),(1605,1080943081916399648),(1614,139104395952315),(1631,8121000024),(1634,1139543212648169617),(1644,132506923630737),(1649,16980222109)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2076487 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x5bc023823b0009 0xcc42ac853505a6 0x2ccc07680c90196 0x119435982f90afa) (w 0x1c0400584d9014a 0x1c8c123868b000e 0x401986d70e26 0x5bc0398a2a800b)) (q (w 0xb4c44680190246 0x32406588bf05ae 0xbe42be824f01da 0x1c0400580a50602) (w 0xfa41f987330d16 0x1c4c391839d000e 0x1cfc00080330dae 0x292002c001000a))) (q (q (w 0x1c4c38082f90016 0xce391839d07c2 0x1c00286bf019a 0xca000c0010e26) (w 0x16fc00383ef01d6 0x143c03040018002 0x2b92019c01f000b 0x50409085210112)) (q (w 0x1c4405c8429023e 0x7c009822b10de 0x1c1f780330272 0x118a019c001165a) (w 0x21f4385804780b2 0x99c3a882d30556 0xf8c3ba86a50a1e 0x1ce0198b2d0002)))) (q (q (q (w 0x13142cb842d0229 0xac4169827b04ee 0x1a2c1f180730e7e 0x1c4c1f483f30e66) (w 0x1b5c5968723000e 0x2e3c2e240738066 0x2aac4d9407d8582 0x1cfc56f811b0b4a)) (q (w 0xcc115886f00fa 0x1cc1458b2d0002 0x18c1a94073802a 0x384577818b107a) (w 0x1e94291835e80c7 0xb14023875080fb 0x11e3ba850f0e16 0x18c00c860900f9))) (q (q (w 0x5240008b2d07c6 0x1cc2aa800701de 0xcc36b873f0562 0x12dc011809080fb) (w 0xd7a011c0e115de 0x6430487a5038e 0xbe41f083950046 0x10fc0fc807d014a)) (q (w 0x1c04023873f0562 0xf8c2aa814b00d2 0x3bc07581490e26 0x2cb4000800700e6) (w 0x1e00a80330dae 0x8ac0a5811b10dd 0x1cc0008007002a 0x1e10981e48003))))) (q (q (q (q (w 0x9fc276806d05ad 0x260417987350ea6 0x15c05e403393fe 0x1c044c08734808f) (w 0x41fb800b02b2 0x9fc21c872080af 0x1c4c38888c708a2 0x134019406d8e3e)) (q (w 0xcc02387008067 0xce000806d0016 0x14a403d83f50e61 0xcc3bd87230e5e) (w 0x1b0a019c00100da 0x11e35c86bd1302 0xcc02bc0570b7d 0x10ac43586788067))) (q (q (w 0x231c22887690846 0x9fc036c72f0f16 0x1ce000806d02ee 0xddc0cf803b0995) (w 0x7e412283490776 0x114422a855f0aba 0x9fc16b82d309da 0x40368073017a)) (q (w 0x107406580268077 0x14ec1cb83bb07ba 0x542013c2450562 0x184401386d70512) (w 0xaac122859702e2 0x157416b82d3033e 0xcc00087230abe 0x9fc38987330d16)))) (q (q (q (w 0x532013c03b0e7a 0x1b6230859505d6 0x32c57b807906d1 0x6ec24788d90e72) (w 0x1a2c39a877305f2 0x1ce243873d0e66 0x11fc00c84570991 0xd0c44e40798fba)) (q (w 0xc3c259845702d2 0xbc41ed8aed072a 0x1cdc5d9897f00f2 0x121c293807300da) (w 0x1ccc345855f0aba 0x436b87010e7a 0x9fc1fb85550b7e 0xcc01381590e7a))) (q (q (w 0x1ce08d829c80db 0xcc013814b00da 0x1b60f580a8804f 0x1cf435f8275019a) (w 0x4c01980010076 0x4036403b804e 0x1e60ac803a80db 0x4c066803300d9)) (q (w 0x146403c873d04ea 0x1942013c0270076 0x192400089810016 0x9c019c64b0c8e) (w 0x4a424380708077 0xdf41bb84250c32 0x114432a837106e6 0x43258c8708aa)))))) (q (q (q (q (q (w 0x19342b6803b0cb2 0x9c3238027001e 0x4463864a8077 0x1934013803b0cb6) (w 0x9e013800f004e 0x30c62d831d1691 0x33a01dc0271012 0x321c3908423193a)) (q (w 0x1c4438988c708a2 0x1b6000801f0dfa 0xdc403a8cc516c1 0x115464388c70c5e) (w 0x260439a800302ae 0x1164060407193fe 0x180427088bb0336 0xe6410780fb0a02))) (q (q (w 0x1ac41b885e306ee 0x321c17c88d90c52 0x1c9c0ab845108aa 0x153c00080710e46) (w 0x1c60368783004e 0x8f422c89eb0e0d 0x10ac07d86670c1e 0x108c3ed8425084e)) (q (w 0x27fc22888c705ee 0x1bfc3808705073a 0x43c1806d00e2 0x1b600580270a9e) (w 0x118403380050e41 0x7c38880f10e26 0x230c3ba4067804e 0x166a038c0270002)))) (q (q (q (w 0x118436b8059058a 0x1dd406a842300c2 0x1fa202cc0270a1e 0x1b5c39c80798562) (w 0x1cfc23080b90aae 0xa8c0e2831280f7 0x275c36b822b0052 0x9c01d8c4b04ce)) (q (w 0x1e603c86d68053 0x25a03ec0710e01 0x1d8a042c0270a1e 0x115464383711012) (w 0x4463802700e2 0x23403e870e811b 0x2e203ec001118e 0x1ce403c85e908ae))) (q (q (w 0x1cfc03d87370052 0x9c03e870100b2 0x231c07b87628053 0x2aac109891c80f3) (w 0xb4c12986d70556 0x1cfc066826f01e6 0xec04280790d7e 0x19c0008029050a)) (q (w 0xdc4452402980da 0x1c8c03380271012 0x1c8c37f80010f42 0x1b92014c06d0052) (w 0x51434b874b0162 0x28b400c88c70e1e 0x1bc02040678002 0x5bc0348161041e))))) (q (q (q (q (w 0x3fc20587ff16a6 0x114422a87550e1e 0x19c23180f1118e 0x412020c0270002) (w 0x1060008041118e 0xddc1d485e70205 0x114422a86b10862 0x1c9c398806785f2)) (q (w 0x10438886ff0e4a 0x1b401480710002 0x118c38587b28083 0x4cc3a8806104ce) (w 0x186013850f0eea 0x26c51981a501c9 0x1e615889651462 0x22433282bf0ffd))) (q (q (w 0x6403c86d700f7 0x1ccc3458247145a 0x18aa03cc7230e7e 0xd7c0b789650116) (w 0x1d9c5d98aed0dae 0x1e423187370172 0x1c8c39f870105f2 0x8a03cc7130e6a)) (q (w 0x1a40b0801903f2 0x1d7c04983b912ca 0x18439f80010dae 0x1ec231407d804e) (w 0xe5403c807d0172 0x6ec06480cb11b2 0x1c0439a80610e7e 0x402087130e46)))) (q (q (q (w 0x106014806d004e 0x1c3c03cc0cd0375 0x1f600987550d9a 0x1bfc39280670e4d) (w 0x4038807d118e 0x1b401480410026 0x1cd403c86be80cf 0xa400080670e02)) (q (w 0x3022014c0410026 0xd7c6258523078e 0xd54177404180d2 0xc2033c4430a7e) (w 0x14942b482b30a36 0x1241594031804e 0x1822018c5250062 0x19c018c03104ce))) (q (q (w 0x61c09680190562 0x1cfc23080fd0172 0x52c020873900b2 0x12601381490aaa) (w 0x1cfc09682b110b5 0x64211803080cf 0x4b403180670562 0x1ce4024873700e6)) (q (w 0x56402c873f0082 0x52c2aa80270292 0xb1405340318052 0x1722020c0270a1e) (w 0xbc400386570bd2 0x9541ef83dd02e6 0x1c0439c826f04a6 0xec02081590e7e))))))) (q (q (q (q (q (q (w 0xc428c8305050a 0x41fb800b0296 0xa2003c0290b7e 0x194453403180ae) (w 0x1ce445d84d719b2 0x7e401180190402 0x1cfc013807b087e 0xac41c685748033)) (q (w 0x1d9c096852706be 0x6423180b90966 0x6ec07488d9072a 0x1cd4380873f05f2) (w 0x40ac806900c2 0x1c1fb85bf0292 0xa4018814b0aaa 0x5640554019804e))) (q (q (w 0x400c8519060a 0x1e00380290b7e 0x1c432d40198066 0x1934000864b118e) (w 0x600c8007001e 0x44005846504bd 0x1ac63140078002 0x290c5ed813f0286)) (q (w 0x72c0eb81d5001a 0x4424c8ad514aa 0x149c2e5400f8002 0x5cc284805105f2) (w 0xa0c3df8bfb0426 0x7c00180dd001e 0x1c000801101be 0x82c30540198016)))) (q (q (q (w 0x11d4592848702e6 0x1cdc39a853d05f2 0x1c00580190e02 0x660008011003e) (w 0x6c40f880c500bd 0x1c5c38c820b068e 0x1f32011c0010022 0x37404180278506)) (q (w 0x82c0f983c5001e 0x400880230362 0x8e06e8000801f 0x27941e285b90019) (w 0x8e00080110046 0x5cc59282f90e01 0x1c4c39b87350046 0x1c0058019001e))) (q (q (w 0x142412487da801f 0x14041b8815c8033 0x4410588af0396 0x8e007800b0002) (w 0xa600a89810e45 0x1cd400780130e02 0x23da007c00b0046 0x1c34011c75b0662)) (q (w 0xc61f684970d4e 0xa0c3df810717f5 0xc00083e30062 0x58c5344033803e) (w 0xdc421d866702d6 0x42422a8c871102 0x4400f803300ea 0x1aaa019c00101ba))))) (q (q (q (q (w 0xee0d887cd04ce 0x400880270061 0xcc285803a804f 0x3c000801101ba) (w 0x2fea019c0070016 0x2c9439e81730506 0x1c4c00082f90fe2 0xa0c0db403b8e02)) (q (w 0x1fc4592873d02e6 0x1ce401d870105f2 0xcc38987370e6a 0x1c005800f0002) (w 0x321c00c86668067 0x11c03a810908a2 0x1c005800f002a 0x4a007c0330026))) (q (q (w 0x3c00587350052 0x3e00787010066 0x16ba009c20d0c15 0x99400982130a6a) (w 0x2c9423a8173090e 0x406e85bf0022 0x24005800308b2 0x36411b4013801e)) (q (w 0x56c05185ad02d6 0x3c2df801305f2 0x37c005800301ba 0x5e2009c0010022) (w 0x8da00cc2f9006e 0x28c2d680d90102 0x4406f80130032 0x37400780090b7e)))) (q (q (q (w 0x1c00580030002 0x1f2c5ca814e8027 0x660d883c517b6 0x26040378c750b5d) (w 0x16b2014c2f902f2 0x9c01480a30a66 0xc009850b0032 0x2c000801101ba)) (q (w 0x4e003800f0b7e 0xed42a883110089 0x11d4288801b0142 0x26044b68535164a) (w 0x1c8c17c839d0afa 0x16fc00080e70e02 0x1cd4399868b001e 0x1e003853d0e6e))) (q (q (w 0x16ba009c0130016 0x1b5200cc5ad1302 0x6401a86d11302 0x14642df814900b6) (w 0x11940108015001e 0x4c00080110016 0x23ac1a783788037 0x1c1436d87270096)) (q (w 0x9f4086817e804f 0x147436880c70053 0x3c28c85bf1302 0x20400980150016) (w 0x1b52019c0010022 0x2040198a950052 0x6c03a80270032 0x126c0108a490346)))))) (q (q (q (q (q (w 0x11940008011002a 0x4c28c85bf0016 0x201c470401b801e 0x17c40d181730962) (w 0x860408bdb041a 0xcb4092848b0229 0xdec23a83a10732 0xbe446c83cf11ee)) (q (w 0x45a013c459009a 0xcc4fe811b018e 0x1d401380a30dfe 0xc3c180190042) (w 0x2c0008011002a 0x6c00480130b7e 0xe0058007001e 0x338c2ef89cd0129))) (q (q (w 0x1e00180010eea 0x143c3858463044d 0x27c563400b8006 0x262007c0030316) (w 0x2d42a383710102 0x5400f80010022 0x7ec0008011001e 0x4e0008011001e)) (q (w 0x13ec06b8549022d 0x17c404c88531146 0x4c0a78081172e 0x4e00180010022) (w 0xdf444e81130c41 0x203c65f87fb12fe 0xcc44b68b1b009e 0x59442b823511a6)))) (q (q (q (w 0x6600485ad0b5e 0xc0c05f80810649 0x4c424c800d01ae 0x3c009815f050e) (w 0x19d2009c0010022 0x49c084878b003a 0x1e2c00e80868037 0x6600c801d824e)) (q (w 0x62c04f8aef148d 0xc0aa40218006 0x19e42ea855c804f 0x181c44881af0a4e) (w 0x6c211844b0ffe 0x4c01080150c26 0xa600f80010022 0x7a402982091441))) (q (q (w 0x1b5c3368739029e 0x9c01481fb0e46 0x400880130042 0x7413881768053) (w 0x5400f81270f16 0x400880130042 0xc0c32f8180803b 0x400880810412)) (q (w 0x120c0c681808067 0x10941818129090e 0x13c17882f300de 0x2bb4582844f0ada) (w 0x642d785ad10ae 0x7c00a801d0012 0x9c01480330876 0xc00080110042))))) (q (q (q (q (w 0x10c16840098026 0x81c2ae84c1071a 0x1c0439e873906fe 0xcc004862b0f7a) (w 0x8400a80270052 0x2600080110026 0x4e0008a2d0021 0x163c587822d16ed)) (q (w 0xc24c8ad514aa 0x456a80108033 0x169a010c009003b 0x11442bb8827074a) (w 0x149c01087ff0fc6 0x118c00c8015044e 0x400880030026 0x2b5439f40138012))) (q (q (w 0x1c8c36b866d056a 0x400880030026 0xf3410d40138012 0x153411880b7015a) (w 0x118c00c82270b1e 0x4c0af801d145a 0x2400080110006 0x175441586788027)) (q (w 0x6c3ca80b302a6 0x264439c40198c26 0x6438087350e7a 0x1a5409a86788033) (w 0x1a9c1f684970e92 0x42a00dc01f08e6 0x2244293883502a6 0x4c00d86130846)))) (q (q (q (w 0x2a5c193401d8012 0x85c24482af052e 0x1b5c39e87390cda 0x406e801d0e6a) (w 0x1ce2010c0090026 0x7439a873d0ef2 0x6422b82270a4e 0x7c0018021002a)) (q (w 0x184a00cc0130012 0x643ff803d0036 0x4ac01840198026 0x125c386875311ee) (w 0x7c000801107da 0x214200dc0130012 0x27ac25e87f30682 0x40af81b509b6))) (q (q (w 0x1d840118752803b 0x32010c70d0e5e 0x99c011c78f0a4a 0x53429380210aba) (w 0x6c00e846300ba 0xc06e82c50616 0x6400f80010022 0x34a00dc0090026)) (q (w 0x16b42d788d905f2 0x7621d845502f6 0x824181807f176d 0x9e00a801d0102) (w 0x2400f80110036 0x400c815f0026 0x23dc0da8a7c8037 0x171c3a980210572)))))))) (q (q (q (q (q (w 0xfb424b802d0e1a 0x7c000801108e6 0x6e00480130036 0x82406c807f046d) (w 0x37400d801d0102 0x4c004801f0022 0x9c000801902be 0x4c004801f0022)) (q (w 0x66000801902be 0x5cc16c86c90c55 0x1cf439c8489064e 0x4c00c87010e6a) (w 0x2600080110012 0x114438080770e45 0x3d40b6814f0ffe 0x4fc04084e1139a))) (q (q (w 0x54006808f06b6 0x2024105885309fe 0x127400784990262 0xc00480010022) (w 0x4e00a8612801f 0x1dd42118007025e 0x2400080110a1e 0x301a00cc00f0006)) (q (w 0x1ffc309401b8506 0x4400d8021802a 0x6400780090002 0xa40198c8a8053) (w 0x540018019005e 0x4008801b0072 0x17ba00cc00f0012 0xc3ba80070846)))) (q (q (q (w 0x2436b87230072 0x18aa003c0010022 0xf41c6803306fe 0x643808739000e) (w 0x4008800f0072 0x82c104801c800f 0x4cc1418ae9002a 0x4008850f0f5e)) (q (w 0x1c0018009003e 0x41418022801f 0x146c09e40198006 0x6400a822708aa) (w 0x28b41058463005e 0x1c00080110932 0x6e0018009001e 0x74c0f980171269))) (q (q (w 0x2d9c04181b309ca 0xa0c06e80190f7e 0xc00480010022 0x3c3f180070036) (w 0x6c00787ff0026 0x97c02e8018801f 0x3743df8b6709ca 0x2400080110506)) (q (w 0x9c007801b0006 0x4400d800f02be 0x3e003801f0002 0x20e423189db1419) (w 0x1cfc109850f0b1a 0x85c15782b5052e 0x1b5c39180030cda 0x24003800f003e))))) (q (q (q (q (w 0x414181328027 0x6600580178006 0x3843c784990019 0x2400080110506) (w 0x51c037816e8037 0x31c057810d082e 0x5435f81bb11b2 0x6439f82b10036)) (q (w 0x1c04000801302be 0x7c39a86d70e46 0x4e0048007001e 0xf4272825f00b9) (w 0x1e3c3df8b67001a 0xa0c06e80e1002e 0xc00480010022 0x5e0098007001e))) (q (q (w 0x19b410b82af015d 0x6ec35f86d70002 0x1cd43808017002a 0x6600f8007001e) (w 0x105c08b843b06d1 0x1cfc15880af021a 0x236406380190016 0x5c00a86bf0376)) (q (w 0x1cd436b82f90026 0x1c00787010e46 0x2400f80010022 0x3408f8242800f) (w 0x142c00181b10056 0x2600380010022 0x152002c0030009 0x1f2438e400b857e)))) (q (q (q (w 0xc000822b1582 0x7dc0128816801b 0x50c0a0813b040a 0xa1c5748175023e) (w 0x142c00081b1001a 0x440038009001f 0x9ac01040138002 0x6c4285800d000a)) (q (w 0x1c00080110026 0x4008800b0012 0xfc46d4013800e 0x5d43ff8739021a) (w 0x34574800504d6 0x1c8c001800f0362 0x2428580130e02 0x2c0008011000e))) (w 0x380010022 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h31 h32 h55 h59 h61 h64 h79 h86 h95 h96 h97 h111 h123 h125
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u128 := (R u127 (R u111 Z3251 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u79 Z2418 79) 111) 127)
  have u109 := (R u127 (R u111 (R u79 Z2424 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u131 := (R Z3343 u209 209)
  have u136 := (R Z3392 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u166 := (R Z3671 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2076487 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R u32 Z1191 32),Z2247,Z3799⟩,⟨(R u79 Z334 79),Z1418,(R (R Z2642 u119 119) u123 123),Z3985⟩,⟨Z612,(R (R (R Z1793 u97 97) u103 103) u107 107),(R (R Z2909 u119 119) u128 128),(R (R Z4105 u103 103) u112 112)⟩,⟨Z937,Z2025,(R (R Z3225 u125 125) u128 128),Z937⟩⟩,⟨⟨(R Z113 u131 131),Z1254,(R (R (R Z2302 u47 47) u61 61) u173 173),Z3902⟩,⟨(R u1 Z420 1),Z1490,Z2681,(R Z4023 u107 107)⟩,⟨(R u79 Z658 79),(R u98 Z1838 98),(R (R Z2960 u123 123) u125 125),(R Z4123 u107 107)⟩,⟨(R u18 Z985 18),Z2080,Z3422,(R u18 Z985 18)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R u18 Z1302 18),Z2375,Z3923⟩,⟨Z498,(R u86 Z1535 86),Z2753,Z4042⟩,⟨(R u111 (R u79 Z763 79) 111),Z1905,Z2994,Z4141⟩,⟨Z1065,(R u98 Z2148 98),Z3524,Z1065⟩⟩,⟨⟨Z275,(R (R Z1390 u95 95) u123 123),Z2525,Z3944⟩,⟨(R u79 Z550 79),(R u34 (R u1 Z1669 1) 34),(R u86 Z2794 86),Z4062⟩,⟨(R u79 Z805 79),Z1959,Z3111,Z4163⟩,⟨Z1135,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3661,Z1135⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u86 Z1211 86),(R (R Z2270 u107 107) u112 112),Z3817⟩,⟨Z362,(R (R (R Z1446 u84 84) u90 90) u96 96),Z2652,(R Z3997 u109 109)⟩,⟨Z616,(R u34 Z1801 34),Z2920,(R Z4110 u103 103)⟩,⟨Z960,Z2031,Z3317,Z960⟩⟩,⟨⟨(R u65 Z125 65),Z1273,Z2332,(R Z3908 u109 109)⟩,⟨(R u65 Z434 65),(R (R Z1499 u95 95) u125 125),(R (R Z2699 u84 84) u114 114),Z4028⟩,⟨Z701,Z1852,Z2966,(R Z4128 u109 109)⟩,⟨Z1039,Z2089,Z3445,Z1039⟩⟩,⟨⟨(R u1 Z207 1),Z1343,Z2448,(R Z3929 u107 107)⟩,⟨Z516,(R u32 Z1617 32),Z2767,Z4047⟩,⟨Z777,(R u34 Z1916 34),(R (R Z3015 u90 90) u114 114),Z4149⟩,⟨(R u86 (R u82 Z1108 82) 86),(R u98 Z2157 98),Z3586,(R u86 (R u82 Z1108 82) 86)⟩⟩,⟨⟨(R u86 Z287 86),(R u32 Z1395 32),(R u34 (R u18 Z2551 18) 34),(R Z3950 u107 107)⟩,⟨Z571,(R u98 Z1735 98),Z2859,(R Z4081 u107 107)⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R (R Z1979 u47 47) u55 55) u167 167),(R (R Z3120 u123 123) u128 128),Z4167⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),Z2227,Z3704,(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z1233 u84 84) u96 96),Z2281,Z3849⟩,⟨Z400,Z1455,Z2656,Z4009⟩,⟨Z637,(R u34 Z1813 34),(R (R (R Z2933 u59 59) u61 61) u185 185),(R (R Z4114 u107 107) u109 109)⟩,⟨(R (R Z964 u81 81) u84 84),(R (R Z2058 u103 103) u112 112),Z3323,(R (R Z964 u81 81) u84 84)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1282 u81 81) u90 90),Z2341,Z3913⟩,⟨(R u65 Z443 65),(R u32 Z1504 32),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4032⟩,⟨Z719,Z1866,Z2972,(R Z4132 u109 109)⟩,⟨(R u86 Z1051 86),(R u34 Z2122 34),Z3489,(R u86 Z1051 86)⟩⟩,⟨⟨(R u65 Z231 65),(R (R (R Z1363 u31 31) u59 59) u155 155),(R (R (R Z2458 u47 47) u64 64) u176 176),Z3934⟩,⟨Z532,(R (R (R u32 (R Z1628 u31 31) 32) u64 64) u160 160),(R Z2779 u22 22),(R Z4053 u103 103)⟩,⟨Z792,(R Z1929 u166 166),Z3085,Z4155⟩,⟨(R u86 (R u82 Z1115 82) 86),(R u98 Z2163 98),Z3633,(R u86 (R u82 Z1115 82) 86)⟩⟩,⟨⟨Z310,(R u32 Z1401 32),Z2594,Z3955⟩,⟨Z585,Z1746,(R (R (R Z2881 u55 55) u64 64) u184 184),Z4091⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),Z2011,Z3195,(R (R u18 (R Z900 u2 2) 18) u22 22)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2231,Z3745,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1242,(R (R (R Z2297 u47 47) u61 61) u173 173),Z3895⟩,⟨Z404,(R (R (R Z1471 u31 31) u61 61) u157 157),Z2671,Z4017⟩,⟨(R u79 Z646 79),(R u98 Z1828 98),Z2946,(R Z4119 u107 107)⟩,⟨(R u18 Z972 18),Z2067,Z3357,(R u18 Z972 18)⟩⟩,⟨⟨(R Z165 u2 2),(R u18 Z1290 18),Z2345,Z3917⟩,⟨(R u65 Z450 65),(R u32 Z1513 32),(R (R Z2747 u119 119) u125 125),(R Z4038 u103 103)⟩,⟨Z723,Z1877,Z2989,(R Z4137 u112 112)⟩,⟨(R u86 Z1058 86),(R u34 Z2132 34),Z3496,(R u86 Z1058 86)⟩⟩,⟨⟨(R u65 Z238 65),Z1369,Z2499,Z3938⟩,⟨Z541,(R (R (R u32 Z1632 32) u64 64) u160 160),Z2787,Z4057⟩,⟨(R u32 Z796 32),(R u98 Z1942 98),(R (R (R Z3092 u59 59) u64 64) u188 188),Z4159⟩,⟨(R u86 Z1126 86),Z2185,Z3641,(R u86 Z1126 86)⟩⟩,⟨⟨(R u79 Z328 79),(R u32 Z1407 32),(R (R (R Z2619 u55 55) u59 59) u179 179),Z3959⟩,⟨Z604,Z1763,Z2901,Z4099⟩,⟨Z926,Z2017,(R (R (R Z3201 u61 61) u64 64) u190 190),Z926⟩,⟨Z1182,Z2236,Z3771,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u32 Z1199 32),Z2249,Z3800⟩,⟨(R u79 Z340 79),Z1430,(R (R Z2645 u119 119) u123 123),Z3989⟩,⟨Z613,(R (R (R Z1794 u97 97) u103 103) u107 107),(R (R Z2910 u119 119) u128 128),(R Z4106 u103 103)⟩,⟨Z938,Z2026,(R (R Z3226 u125 125) u128 128),Z938⟩⟩,⟨⟨(R u65 Z115 65),Z1256,Z2329,Z3904⟩,⟨(R u1 Z421 1),(R (R Z1495 u95 95) u125 125),Z2690,(R Z4024 u109 109)⟩,⟨Z671,(R u98 Z1839 98),(R (R Z2961 u123 123) u125 125),(R (R Z4124 u109 109) u112 112)⟩,⟨Z1023,Z2083,Z3424,Z1023⟩⟩,⟨⟨(R u1 Z199 1),(R u18 Z1303 18),(R (R Z2376 u109 109) u112 112),Z3924⟩,⟨(R (R Z509 u66 66) u90 90),Z1536,Z2755,Z4044⟩,⟨(R u111 (R u79 Z765 79) 111),(R u34 Z1906 34),Z2997,Z4143⟩,⟨Z1069,(R u98 Z2151 98),Z3553,Z1069⟩⟩,⟨⟨(R u86 Z276 86),(R (R Z1392 u95 95) u123 123),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3945⟩,⟨(R u79 Z555 79),(R u34 Z1714 34),(R u86 Z2795 86),Z4063⟩,⟨(R u79 Z808 79),Z1962,Z3112,Z4164⟩,⟨Z1141,Z2223,Z3670,Z1141⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u86 Z1212 86),(R (R Z2271 u107 107) u112 112),Z3823⟩,⟨Z363,Z1447,Z2653,(R Z3999 u112 112)⟩,⟨Z617,(R u34 Z1802 34),Z2921,(R Z4111 u103 103)⟩,⟨Z961,Z2037,Z3318,Z961⟩⟩,⟨⟨(R u65 Z126 65),Z1274,Z2333,(R Z3909 u112 112)⟩,⟨(R u65 Z437 65),Z1500,Z2700,Z4029⟩,⟨Z704,Z1854,Z2968,(R Z4129 u109 109)⟩,⟨Z1043,(R (R (R Z2112 u97 97) u107 107) u109 109),Z3449,Z1043⟩⟩,⟨⟨(R u1 Z211 1),Z1344,Z2450,(R Z3930 u109 109)⟩,⟨Z521,(R u32 Z1618 32),(R Z2775 u22 22),Z4048⟩,⟨(R u32 Z789 32),(R u34 Z1917 34),(R (R Z3016 u90 90) u114 114),Z4151⟩,⟨(R u86 (R u82 Z1109 82) 86),(R u98 Z2158 98),Z3602,(R u86 (R u82 Z1109 82) 86)⟩⟩,⟨⟨Z288,Z1398,(R u34 (R u18 Z2557 18) 34),(R Z3951 u109 109)⟩,⟨Z572,(R u98 Z1736 98),Z2875,(R Z4083 u109 109)⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R (R Z1982 u47 47) u55 55) u167 167),(R (R Z3122 u123 123) u128 128),(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),Z2228,Z3725,(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1235,Z2283,Z3854⟩,⟨Z401,Z1464,Z2664,Z4011⟩,⟨Z638,(R u34 Z1814 34),(R (R (R Z2934 u59 59) u61 61) u185 185),(R (R Z4115 u107 107) u112 112)⟩,⟨(R (R Z966 u81 81) u84 84),(R (R Z2059 u103 103) u112 112),Z3325,(R (R Z966 u81 81) u84 84)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1283 u81 81) u90 90),Z2342,Z3914⟩,⟨(R u65 Z446 65),Z1507,(R (R (R Z2724 u55 55) u61 61) u181 181),Z4033⟩,⟨Z720,Z1867,Z2977,(R Z4133 u112 112)⟩,⟨(R u86 Z1052 86),(R u34 Z2125 34),Z3491,(R u86 Z1052 86)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R (R Z2459 u47 47) u64 64) u176 176),Z3935⟩,⟨(R Z533 u15 15),(R (R (R u32 (R Z1629 u31 31) 32) u64 64) u160 160),Z2781,(R Z4054 u107 107)⟩,⟨(R u32 Z793 32),(R u98 Z1932 98),Z3086,Z4156⟩,⟨(R u86 (R u82 Z1119 82) 86),Z2172,Z3635,(R u86 (R u82 Z1119 82) 86)⟩⟩,⟨⟨Z316,Z1403,Z2597,Z3956⟩,⟨Z593,Z1751,(R (R (R Z2883 u55 55) u64 64) u184 184),Z4093⟩,⟨Z917,Z2013,(R (R (R Z3198 u61 61) u64 64) u190 190),Z917⟩,⟨(R (R Z1179 u95 95) u119 119),Z2232,Z3756,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1247,(R (R Z2298 u47 47) u173 173),Z3896⟩,⟨Z405,(R (R (R Z1473 u31 31) u61 61) u157 157),Z2673,Z4018⟩,⟨(R u79 Z647 79),(R u98 Z1829 98),Z2947,(R Z4120 u107 107)⟩,⟨(R u18 Z974 18),Z2070,Z3359,(R u18 Z974 18)⟩⟩,⟨⟨Z172,(R u18 Z1293 18),Z2348,Z3918⟩,⟨(R u65 Z452 65),(R u32 Z1516 32),(R (R Z2748 u119 119) u125 125),(R Z4039 u107 107)⟩,⟨(R u111 (R u79 Z754 79) 111),Z1888,Z2990,(R Z4138 u112 112)⟩,⟨(R u86 Z1059 86),(R u34 Z2134 34),Z3498,(R u86 Z1059 86)⟩⟩,⟨⟨(R u65 Z239 65),Z1370,Z2511,Z3939⟩,⟨(R u79 Z543 79),(R u34 (R u1 Z1663 1) 34),(R u86 Z2788 86),Z4059⟩,⟨(R u32 Z797 32),(R u98 Z1943 98),(R (R (R Z3093 u59 59) u64 64) u188 188),Z4160⟩,⟨Z1129,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3642,Z1129⟩⟩,⟨⟨Z329,(R u32 Z1411 32),(R (R (R Z2620 u55 55) u59 59) u179 179),Z3960⟩,⟨Z605,Z1764,Z2904,Z4101⟩,⟨Z934,Z2019,Z3220,Z934⟩,⟨(R u32 Z1187 32),Z2240,Z3773,(R u32 Z1187 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u32 Z1200 32),Z2265,Z3813⟩,⟨(R u79 Z343 79),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R Z2646 u119 119) u123 123),(R Z3993 u103 103)⟩,⟨Z614,Z1799,(R Z2911 u128 128),(R Z4108 u103 103)⟩,⟨Z940,Z2028,(R (R Z3227 u125 125) u128 128),Z940⟩⟩,⟨⟨(R u65 Z117 65),Z1259,Z2330,(R Z3906 u103 103)⟩,⟨(R u1 Z423 1),(R (R Z1496 u95 95) u125 125),(R (R Z2696 u84 84) u114 114),(R Z4025 u112 112)⟩,⟨(R Z694 u142 142),(R u98 Z1840 98),(R (R Z2964 u123 123) u125 125),(R Z4125 u109 109)⟩,⟨Z1037,Z2086,Z3427,Z1037⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1306 18),(R (R Z2377 u109 109) u112 112),Z3926⟩,⟨(R (R Z510 u66 66) u90 90),(R u86 Z1546 86),Z2756,Z4045⟩,⟨(R u111 (R u79 Z768 79) 111),(R u34 Z1910 34),Z3003,Z4145⟩,⟨(R u86 (R u82 Z1103 82) 86),(R u98 Z2152 98),Z3559,(R u86 (R u82 Z1103 82) 86)⟩⟩,⟨⟨Z277,(R (R Z1393 u95 95) u123 123),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3947⟩,⟨(R Z562 u107 107),(R u34 Z1715 34),(R u86 Z2799 86),Z4064⟩,⟨Z814,Z1965,(R (R Z3118 u123 123) u128 128),Z4165⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),Z2224,Z3691,(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1218,(R (R Z2272 u107 107) u112 112),Z3847⟩,⟨(R Z378 u136 136),Z1452,Z2654,Z4005⟩,⟨Z618,(R u34 Z1810 34),Z2922,(R Z4112 u103 103)⟩,⟨Z962,Z2053,Z3319,Z962⟩⟩,⟨⟨(R u65 Z127 65),Z1277,Z2337,Z3910⟩,⟨(R u65 Z440 65),(R u32 Z1501 32),Z2707,Z4030⟩,⟨Z706,Z1855,Z2969,(R Z4130 u109 109)⟩,⟨(R Z1044 u22 22),Z2117,Z3473,(R Z1044 u22 22)⟩⟩,⟨⟨(R u1 Z212 1),Z1349,Z2453,(R Z3931 u112 112)⟩,⟨Z522,(R u32 Z1620 32),(R Z2776 u22 22),Z4049⟩,⟨Z790,(R u34 Z1918 34),(R (R Z3017 u90 90) u114 114),Z4153⟩,⟨(R u86 (R u82 Z1113 82) 86),(R u98 Z2160 98),Z3613,(R u86 (R u82 Z1113 82) 86)⟩⟩,⟨⟨(R u86 Z293 86),(R u32 Z1399 32),(R u34 (R u18 Z2560 18) 34),(R Z3952 u112 112)⟩,⟨Z575,(R u98 Z1739 98),Z2878,(R Z4085 u112 112)⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R (R Z1983 u47 47) u55 55) u167 167),Z3177,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1161,Z2229,Z3726,Z1161⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1236,Z2285,Z3866⟩,⟨Z402,(R (R (R Z1469 u31 31) u61 61) u157 157),Z2665,Z4013⟩,⟨(R Z639 u15 15),(R u98 Z1826 98),(R (R (R Z2935 u59 59) u61 61) u185 185),(R Z4116 u107 107)⟩,⟨(R (R Z967 u81 81) u84 84),Z2064,Z3327,(R (R Z967 u81 81) u84 84)⟩⟩,⟨⟨Z139,(R (R Z1285 u81 81) u90 90),Z2343,Z3915⟩,⟨(R u65 Z447 65),Z1510,(R (R (R Z2726 u55 55) u61 61) u181 181),Z4034⟩,⟨Z721,Z1868,Z2978,(R Z4135 u112 112)⟩,⟨(R u86 Z1053 86),(R u34 Z2128 34),Z3493,(R u86 Z1053 86)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z1366 u31 31) u59 59) u155 155),(R (R (R Z2460 u47 47) u64 64) u176 176),Z3936⟩,⟨(R Z534 u15 15),(R (R (R u32 (R Z1630 u31 31) 32) u64 64) u160 160),Z2782,(R Z4055 u109 109)⟩,⟨(R u32 Z794 32),(R u98 Z1936 98),Z3087,Z4157⟩,⟨(R u86 (R u82 Z1120 82) 86),Z2174,Z3637,(R u86 (R u82 Z1120 82) 86)⟩⟩,⟨⟨Z319,Z1404,(R (R (R Z2615 u55 55) u59 59) u179 179),Z3957⟩,⟨Z598,Z1752,(R (R (R Z2884 u55 55) u64 64) u184 184),Z4095⟩,⟨Z922,Z2014,(R (R (R Z3199 u61 61) u64 64) u190 190),Z922⟩,⟨(R (R Z1180 u95 95) u119 119),Z2233,Z3765,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1248,(R (R (R Z2299 u47 47) u61 61) u173 173),Z3900⟩,⟨Z406,Z1478,Z2678,Z4020⟩,⟨Z652,(R u98 Z1836 98),Z2948,(R Z4121 u107 107)⟩,⟨(R u18 Z981 18),Z2076,Z3375,(R u18 Z981 18)⟩⟩,⟨⟨Z185,(R u18 Z1297 18),Z2354,Z3920⟩,⟨Z455,(R Z1525 u22 22),(R (R Z2750 u119 119) u125 125),(R Z4040 u109 109)⟩,⟨(R u111 (R u79 Z757 79) 111),(R (R (R Z1899 u97 97) u103 103) u109 109),Z2991,(R Z4139 u112 112)⟩,⟨Z1063,(R u34 Z2137 34),Z3506,Z1063⟩⟩,⟨⟨Z244,Z1381,Z2512,Z3941⟩,⟨(R u79 Z544 79),(R u34 (R u1 Z1666 1) 34),(R u86 Z2789 86),Z4060⟩,⟨(R Z799 u15 15),(R u98 Z1948 98),(R (R (R Z3094 u59 59) u64 64) u188 188),Z4161⟩,⟨Z1130,(R (R (R Z2193 u47 47) u59 59) u171 171),Z3644,Z1130⟩⟩,⟨⟨(R u79 Z331 79),(R u32 Z1412 32),Z2624,Z3981⟩,⟨Z606,Z1769,(R (R Z2906 u119 119) u128 128),(R (R Z4103 u103 103) u107 107)⟩,⟨Z935,Z2020,Z3221,Z935⟩,⟨Z1189,Z2241,Z3774,Z1189⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u32 Z1202 32),Z2269,Z3816⟩,⟨(R Z349 u103 103),(R (R (R Z1442 u84 84) u90 90) u96 96),Z2647,(R Z3995 u107 107)⟩,⟨Z615,(R u34 Z1800 34),Z2912,(R Z4109 u103 103)⟩,⟨Z941,Z2029,(R Z3229 u128 128),Z941⟩⟩,⟨⟨(R u65 Z118 65),Z1260,Z2331,(R Z3907 u107 107)⟩,⟨(R u1 Z424 1),(R (R Z1497 u95 95) u125 125),(R (R Z2697 u84 84) u114 114),Z4026⟩,⟨(R Z695 u142 142),(R u98 Z1841 98),Z2965,(R Z4127 u109 109)⟩,⟨Z1038,Z2088,Z3428,Z1038⟩⟩,⟨⟨(R u1 Z206 1),Z1341,Z2446,(R Z3928 u103 103)⟩,⟨Z512,(R (R Z1549 u90 90) u96 96),Z2761,Z4046⟩,⟨(R (R u79 Z771 79) u95 95),(R u34 Z1911 34),(R (R Z3013 u90 90) u114 114),Z4147⟩,⟨(R u86 (R u82 Z1107 82) 86),(R u98 Z2154 98),Z3560,(R u86 (R u82 Z1107 82) 86)⟩⟩,⟨⟨(R u86 Z281 86),Z1394,(R (R (R Z2539 u81 81) u97 97) u114 114),(R Z3949 u103 103)⟩,⟨Z565,(R u34 (R Z1729 u2 2) 34),(R Z2800 u114 114),(R Z4079 u103 103)⟩,⟨(R (R Z829 u96 96) u112 112),Z1971,(R (R Z3119 u123 123) u128 128),Z4166⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),Z2226,Z3697,(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨Z88,(R u86 Z1224 86),(R (R Z2274 u107 107) u112 112),Z3848⟩,⟨Z386,Z1453,Z2655,Z4007⟩,⟨Z628,(R u34 Z1811 34),Z2932,(R Z4113 u103 103)⟩,⟨Z963,Z2056,Z3321,Z963⟩⟩,⟨⟨(R u65 Z128 65),Z1280,Z2339,Z3912⟩,⟨(R u65 Z441 65),(R u32 Z1503 32),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4031⟩,⟨Z718,Z1860,Z2971,(R Z4131 u109 109)⟩,⟨(R Z1046 u22 22),(R u34 Z2119 34),Z3488,(R Z1046 u22 22)⟩⟩,⟨⟨(R u65 Z226 65),Z1355,(R (R (R Z2456 u47 47) u64 64) u176 176),Z3932⟩,⟨Z528,(R u32 Z1623 32),(R Z2778 u22 22),Z4051⟩,⟨(R u32 Z791 32),(R u34 Z1922 34),Z3071,Z4154⟩,⟨(R u86 (R u82 Z1114 82) 86),(R u98 Z2161 98),Z3632,(R u86 (R u82 Z1114 82) 86)⟩⟩,⟨⟨Z300,(R u32 Z1400 32),(R u34 (R u18 Z2561 18) 34),Z3953⟩,⟨Z584,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R (R Z2880 u55 55) u64 64) u184 184),Z4087⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R (R Z1984 u47 47) u55 55) u167 167),Z3194,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1167,Z2230,Z3730,Z1167⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1239,Z2294,Z3868⟩,⟨Z403,(R (R (R Z1470 u31 31) u61 61) u157 157),Z2670,Z4015⟩,⟨(R u79 Z645 79),(R u98 Z1827 98),(R (R (R Z2938 u59 59) u61 61) u185 185),(R Z4118 u107 107)⟩,⟨(R u18 Z971 18),Z2065,Z3328,(R u18 Z971 18)⟩⟩,⟨⟨Z141,(R (R Z1286 u81 81) u90 90),Z2344,Z3916⟩,⟨(R u65 Z449 65),(R u32 Z1512 32),Z2733,Z4036⟩,⟨Z722,Z1875,Z2986,(R Z4136 u112 112)⟩,⟨(R u86 Z1057 86),(R u34 Z2131 34),Z3495,(R u86 Z1057 86)⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z1367 u31 31) u59 59) u155 155),Z2488,Z3937⟩,⟨(R u79 Z539 79),(R (R (R u32 (R Z1631 u31 31) 32) u64 64) u160 160),(R u86 Z2783 86),(R Z4056 u112 112)⟩,⟨Z795,(R u98 Z1937 98),Z3091,Z4158⟩,⟨(R u86 (R u82 Z1121 82) 86),Z2179,Z3639,(R u86 (R u82 Z1121 82) 86)⟩⟩,⟨⟨(R Z321 u15 15),(R u32 Z1406 32),(R (R (R Z2616 u55 55) u59 59) u179 179),Z3958⟩,⟨Z600,Z1754,Z2897,Z4097⟩,⟨Z924,Z2016,(R (R (R Z3200 u61 61) u64 64) u190 190),Z924⟩,⟨(R (R Z1181 u95 95) u119 119),Z2235,Z3769,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1251,(R (R (R Z2300 u47 47) u61 61) u173 173),Z3901⟩,⟨(R u1 Z417 1),Z1479,Z2679,(R Z4022 u103 103)⟩,⟨(R u79 Z656 79),(R u98 Z1837 98),(R (R Z2959 u123 123) u125 125),(R Z4122 u107 107)⟩,⟨(R u18 Z983 18),Z2077,Z3382,(R u18 Z983 18)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R u18 Z1299 18),Z2374,Z3922⟩,⟨Z486,(R u86 Z1534 86),(R (R Z2752 u119 119) u125 125),(R Z4041 u112 112)⟩,⟨(R u111 (R u79 Z759 79) 111),(R (R (R Z1900 u97 97) u103 103) u109 109),Z2992,(R Z4140 u112 112)⟩,⟨Z1064,(R u98 Z2145 98),Z3517,Z1064⟩⟩,⟨⟨(R (R Z268 u2 2) u22 22),(R (R Z1389 u95 95) u123 123),Z2513,Z3943⟩,⟨Z546,(R u34 (R u1 Z1668 1) 34),Z2793,Z4061⟩,⟨(R u79 Z804 79),(R u98 Z1950 98),(R (R (R Z3096 u59 59) u64 64) u188 188),Z4162⟩,⟨Z1132,(R (R (R Z2195 u47 47) u59 59) u171 171),Z3651,Z1132⟩⟩,⟨⟨Z332,(R u32 Z1413 32),(R (R Z2641 u119 119) u123 123),Z3983⟩,⟨Z607,Z1770,(R (R Z2907 u119 119) u128 128),(R (R Z4104 u103 103) u109 109)⟩,⟨Z936,Z2021,(R (R Z3224 u125 125) u128 128),Z936⟩,⟨(R u32 Z1190 32),Z2242,Z3794,(R u32 Z1190 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
