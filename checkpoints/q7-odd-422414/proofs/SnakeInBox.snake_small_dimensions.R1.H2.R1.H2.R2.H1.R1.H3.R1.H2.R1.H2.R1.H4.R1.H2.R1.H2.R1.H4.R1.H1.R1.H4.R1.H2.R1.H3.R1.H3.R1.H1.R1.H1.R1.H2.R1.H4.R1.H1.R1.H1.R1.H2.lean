import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (lf 90119) (lf 166029477404710) (lf 106994141352965631956762658) (lf 3375473)) (node (lf 10403111059) (lf 1396146124410372118) (lf 62129722712109) (lf 131951596797976)) (node (lf 120407060603019) (lf 15302492360) (lf 1117025763931635894) (lf 102266258800686)) (node (lf 56628540137479) (lf 50033618231379) (lf 3440943) (lf 138552827412566))) (node (node (lf 1368199) (lf 7583703057) (lf 57731273252903) (lf 3473785)) (node (lf 47830836371475) (lf 32439015923739) (lf 1974385) (lf 126454307012636)) (node (lf 1302559) (lf 1646665) (lf 16980484285) (lf 117659958689846)) (node (lf 11342766217) (lf 52232641470487) (lf 3522875) (lf 16242221170))) (node (node (lf 13624369291) (lf 63225878470707) (lf 66528037642281) (lf 83572547584016)) (node (lf 118208171532423) (lf 4094124085) (lf 1666395641519685682) (lf 15369224222)) (node (lf 18143888220177) (lf 120410416455883) (lf 3293443) (lf 126456320278586)) (node (lf 90067113590792198824411146) (lf 2039961) (lf 3244363) (lf 138554572243056))) (node (node (lf 11745353863) (lf 4094074931) (lf 59930564976683) (lf 136349106503696)) (node (lf 32437539397643) (lf 139100906021021) (lf 139104933028083) (lf 14362632278)) (node (lf 1417379) (lf 1679563) (lf 3490079) (lf 13825253454)) (node (lf 4094009387) (lf 14698520733) (lf 3514795) (lf 4094009387)))) (node (node (node (lf 1204359) (lf 11745452199) (lf 1089997568963535010) (lf 3539313)) (node (lf 14161240211) (lf 12282388631) (lf 110016824881924623227781164) (lf 86871887822876)) (node (lf 102815008776331) (lf 56630687948871) (lf 206716776947828) (lf 119858445107246)) (node (lf 127005338443943) (lf 63227757748243) (lf 3162419) (lf 128657491050586))) (node (node (lf 92919001391241) (lf 132503030849705) (lf 1612345298024710182) (lf 3375485)) (node (lf 47832447049751) (lf 1414162721943142426) (lf 13577380161131920359472) (lf 136349911810076)) (node (lf 10551960966121102983190) (lf 7047028745) (lf 8658067577) (lf 126456051843126)) (node (lf 15637815465) (lf 1540278906820018198) (lf 3408193) (lf 16913309820))) (node (node (lf 10671497355) (lf 92487031319405306755432466) (lf 132506789404873) (lf 95667175669776)) (node (lf 1253401) (lf 68723570860085) (lf 16309313715) (lf 133051511095326)) (node (lf 10625473221738958618640) (lf 120410416439435) (lf 3482023) (lf 136351925076026)) (node (lf 96218878664843) (lf 1558297154224275530) (lf 3293523) (lf 96218878664843))) (node (node (lf 783713206245867654) (lf 12685058227) (lf 1630362445917274154) (lf 10200834072)) (node (lf 50031738740763) (lf 175930450870320) (lf 1135041812513980596) (lf 15435874339)) (node (lf 1876137) (lf 1695823) (lf 3195173) (lf 131955220676686)) (node (lf 7315365933) (lf 2072733) (lf 3359079) (lf 7315365933)))) (node (node (node (lf 1335443) (lf 3288719401) (lf 893029) (lf 3539315)) (node (lf 99516339658901) (lf 136901614297241) (lf 139104127639757) (lf 100066027552796)) (node (lf 120409073868939) (lf 98531217785703672605851654) (lf 2072701) (lf 128654538260526)) (node (lf 127005338427527) (lf 133605361344659) (lf 3408183) (lf 138553095848026))) (node (node (lf 1138699) (lf 797232803100295312) (lf 15504007335) (lf 3539325)) (node (lf 100615582834835) (lf 102816351084699) (lf 16175169712) (lf 95668115193886)) (node (lf 10671579287) (lf 1646729) (lf 1056889) (lf 136351656640566)) (node (lf 32438747504683) (lf 1761479) (lf 3522881) (lf 136354877866086))) (node (node (lf 11745239175) (lf 102816619585683) (lf 136905372803241) (lf 113259361976336)) (node (lf 828746454143238280) (lf 4094009373) (lf 68727597867123) (lf 11678277678)) (node (lf 811043) (lf 981897982156300426) (lf 3293463) (lf 14630469699)) (node (lf 129205167055019) (lf 14698569931) (lf 3473751) (lf 129205167055019))) (node (node (lf 1204243) (lf 12685058197) (lf 129207851638955) (lf 102264782405656)) (node (lf 85232590957988797898440714) (lf 581699) (lf 2040023) (lf 16107044899)) (node (lf 1026919682631073954) (lf 1504253957890457670) (lf 3162407) (lf 119861129461846)) (node (lf 12685025453) (lf 6376087631) (lf 3342697) (lf 12685025453)))) (node (node (node (lf 4764917767) (lf 62125695688721) (lf 1941733) (lf 3375481)) (node (lf 47830836387863) (lf 1531963) (lf 9298240007368016167116) (lf 117658213859356)) (node (lf 1286173) (lf 113812943986823) (lf 1711438235534524476) (lf 138550143057966)) (node (lf 3288670247) (lf 133055538421906) (lf 3522871) (lf 15705350250))) (node (node (lf 1269899) (lf 32439284441139) (lf 62129454243913) (lf 3441023)) (node (lf 100615582834823) (lf 103366643761306) (lf 64329148424243) (lf 113260301500446)) (node (lf 2214846493) (lf 58829979639883) (lf 3195139) (lf 117660227125306)) (node (lf 32438747488267) (lf 1761433) (lf 3293509) (lf 136355146301546))) (node (node (lf 13892968593) (lf 8929061901273753084066) (lf 9150634525732254580904) (lf 126453501706256)) (node (lf 32437673631771) (lf 103916399665309) (lf 68727329415221) (lf 12483584058)) (node (lf 1859747) (lf 1679437) (lf 3359007) (lf 16643981379)) (node (lf 8633859947400709554314) (lf 1794253) (lf 3391835) (lf 8633859947400709554314))) (node (node (lf 3422773267) (lf 30239992635415) (lf 129207784521898) (lf 10201374744)) (node (lf 120407194837147) (lf 11953940565911115726914) (lf 1990839) (lf 16644333688)) (node (lf 56628540153895) (lf 62127843434569) (lf 3244331) (lf 128657222615126)) (node (lf 1433647) (lf 6375989279) (lf 3457387) (lf 1433647))))) (node (node (node (node (lf 155659) (lf 166029410254886) (lf 106994141370980030466244642) (lf 3441009)) (node (lf 12013723795) (lf 12416639155) (lf 68726792478765) (lf 133051108442136)) (node (lf 120409073885339) (lf 1630279) (lf 2039929) (lf 11677491246)) (node (lf 88859811084653856798556166) (lf 63228026200147) (lf 3457327) (lf 14630559834))) (node (node (lf 1630343) (lf 97318524526737) (lf 1612345848116297798) (lf 3539321)) (node (lf 47832446984211) (lf 1414163272303001642) (lf 62129722695729) (lf 128653330300956)) (node (lf 18144022454295) (lf 5436416071) (lf 139104597409980) (lf 119858981978166)) (node (lf 15637749927) (lf 47834326425623) (lf 3277117) (lf 16643981413))) (node (node (lf 13624500363) (lf 63225610002451) (lf 108807456308923179341512744) (lf 85771570872336)) (node (lf 118209782210711) (lf 4094124077) (lf 1666395090623021106) (lf 126454441230366)) (node (lf 2214830105) (lf 129206509478091) (lf 3326211) (lf 128655343566906)) (node (lf 90068884478223274941366282) (lf 136353804779672) (lf 3359055) (lf 136355683172466))) (node (node (lf 13892837511) (lf 7852171315) (lf 58830516477995) (lf 138548129792016)) (node (lf 50031738724379) (lf 1135011022027194524) (lf 139104664576181) (lf 14630469667)) (node (lf 1482915) (lf 15906480331) (lf 3522847) (lf 15369617486)) (node (lf 7315234859) (lf 16980336797) (lf 3162467) (lf 7315234859)))) (node (node (node (lf 1335431) (lf 96768768688294) (lf 1089999767986790562) (lf 3359091)) (node (lf 14161436819) (lf 828762948696850582) (lf 139104396091627) (lf 10469269532)) (node (lf 120407194820747) (lf 47834057990151) (lf 206716776947816) (lf 11677769774)) (node (lf 100616656707719) (lf 63228026183699) (lf 3277107) (lf 131956025983066))) (node (node (lf 110511187435657) (lf 132503030849681) (lf 128108608643239) (lf 3391869)) (node (lf 47832446984199) (lf 103916399648939) (lf 132507057856689) (lf 138548935098396)) (node (lf 1288081172622204954) (lf 1646791) (lf 8658067569) (lf 128655075131446)) (node (lf 15637881001) (lf 1540282755446259734) (lf 3440961) (lf 128658296356966))) (node (node (lf 11745239179) (lf 102816619602099) (lf 132506789404841) (lf 100065222246416)) (node (lf 1261025489527685128) (lf 68723570860061) (lf 16309182643) (lf 136350046027806)) (node (lf 319523) (lf 129206509461643) (lf 3514795) (lf 138550948364346)) (node (lf 129204361732267) (lf 1558297154224275482) (lf 3359063) (lf 129204361732267))) (node (node (lf 927828394321723526) (lf 16443154611) (lf 1630361895557480490) (lf 10939990040)) (node (lf 50031738707987) (lf 175930450870304) (lf 1135043461982748852) (lf 15436374118)) (node (lf 1482925) (lf 12322848423588720623686) (lf 3260709) (lf 133054732320846)) (node (lf 11879686315) (lf 16980222109) (lf 3424615) (lf 11879686315)))) (node (node (node (lf 89070240874630) (lf 62125695688745) (lf 958565) (lf 3277173)) (node (lf 1237015) (lf 1116994424628740248) (lf 139104127639725) (lf 102265050841116)) (node (lf 6862900449933387776138) (lf 98531217821732469624815622) (lf 68727329366077) (lf 131953073193006)) (node (lf 8486285992611741450374) (lf 133055538446547) (lf 3424567) (lf 15435874405))) (node (node (lf 2885902347) (lf 1080961229026328744) (lf 1044962122311188646) (lf 3359103)) (node (lf 87421443301511) (lf 846779546229620890) (lf 16175136944) (lf 100066161770526)) (node (lf 10671571094) (lf 15638012041) (lf 1056881) (lf 138550679928886)) (node (lf 25841543503883) (lf 14430134423) (lf 3547567) (lf 138553901154406))) (node (node (lf 13892722823) (lf 133603213631667) (lf 132506789159081) (lf 117657408552976)) (node (lf 1269787) (lf 8389107757) (lf 66528306159701) (lf 12214255651)) (node (lf 1368227) (lf 1053955576194228362) (lf 3424537) (lf 15435874371)) (node (lf 129204361715851) (lf 14698569883) (lf 3490135) (lf 129204361715851))) (node (node (lf 1812127763) (lf 16443220149) (lf 129758144512202) (lf 113259898847256)) (node (lf 87421711769747) (lf 614467) (lf 2039991) (lf 16107462768)) (node (lf 1368103) (lf 13893189830) (lf 3211559) (lf 14362124374)) (node (lf 15906250925) (lf 6376087583) (lf 3359083) (lf 15906250925)))) (node (node (node (lf 4765048839) (lf 3288702993) (lf 2007269) (lf 3408249)) (node (lf 47830433718279) (lf 33539064487979) (lf 8855504637150434525356) (lf 119857237147676)) (node (lf 18143888236565) (lf 127007083520135) (lf 1711438235534458940) (lf 102266795671606)) (node (lf 7046832169) (lf 7852433491) (lf 3359035) (lf 16107044965))) (node (node (lf 1400971) (lf 63225610018867) (lf 62129454243881) (lf 3473791)) (node (lf 100615985488019) (lf 846779546229620890) (lf 63228563054643) (lf 117658348077086)) (node (lf 18144022437905) (lf 50033081278475) (lf 3227907) (lf 119859250413626)) (node (lf 58827831894059) (lf 16711868569) (lf 3342661) (lf 138554169589866))) (node (node (lf 11745353867) (lf 8929043885775664726162) (lf 9150666052578913616040) (lf 128652524994576)) (node (lf 50029859676187) (lf 139100906021045) (lf 68727597867093) (lf 13825064995)) (node (lf 368681) (lf 5436448843) (lf 3408159) (lf 16912449603)) (node (lf 8633913990596238000266) (lf 2072795) (lf 3490139) (lf 8633913990596238000266))) (node (node (lf 5570453523) (lf 170427993702438) (lf 1941613) (lf 15369175064)) (node (lf 102814874558611) (lf 1679561) (lf 1892567) (lf 16912449571)) (node (lf 30239724199943) (lf 44535523123217) (lf 3309867) (lf 131955757547606)) (node (lf 26941189349415) (lf 1859683) (lf 3178861) (lf 26941189349415))))) (node (node (node (node (lf 9518817198302440800262) (lf 11879702699) (lf 133606435250403) (lf 3457393)) (node (lf 14161207443) (lf 100617327796375) (lf 68727060930637) (lf 136349643374616)) (node (lf 102815008776339) (lf 47834058006599) (lf 1693423836756607080) (lf 113261375242286)) (node (lf 100617059377319) (lf 63228026216531) (lf 3506479) (lf 15369715802))) (node (node (lf 84122371432583) (lf 132503030849709) (lf 1612345848116297766) (lf 3187075)) (node (lf 30238650327047) (lf 1414163272303001626) (lf 13577380161132188991536) (lf 131951865233436)) (node (lf 52228882915351) (lf 7047028807) (lf 1056863) (lf 12214640694)) (node (lf 12416589993) (lf 1540282755446358086) (lf 3350935) (lf 16644874360))) (node (node (lf 112710479126669) (lf 63225878437907) (lf 108807751488355205353373736) (lf 86871082516496)) (node (lf 7896026202252887867526) (lf 4094124061) (lf 16443662515) (lf 128653464518686)) (node (lf 2214830097) (lf 129207314784459) (lf 3350935) (lf 131953878499386)) (node (lf 90068884532266470469812234) (lf 1794139) (lf 3457359) (lf 138554706460786))) (node (node (lf 13892968583) (lf 11363716799950764785684) (lf 1630362445917470794) (lf 85772107743256)) (node (lf 50029859659795) (lf 4094042145) (lf 139104933028021) (lf 14631067738)) (node (lf 1417385) (lf 1941709) (lf 3293473) (lf 126457662455886)) (node (lf 4094042157) (lf 2072781) (lf 3309923) (lf 4094042157)))) (node (node (node (lf 1204363) (lf 1450033) (lf 827491) (lf 3391859)) (node (lf 7748434236364146507923) (lf 101717107974297) (lf 132507057873101) (lf 10940022812)) (node (lf 120409073901723) (lf 56630151012359) (lf 2040041) (lf 15369355310)) (node (lf 100617059360903) (lf 102157552558725185994768402) (lf 3424565) (lf 133055537627226))) (node (node (lf 900812294115631238) (lf 132503030833297) (lf 15638257863) (lf 3416479)) (node (lf 84023517438318590189256710) (lf 103916399648923) (lf 16175169768) (lf 10603487262)) (node (lf 1288081172622204950) (lf 15638012103) (lf 1056893) (lf 131953610063926)) (node (lf 15637749897) (lf 12617996332616565440534) (lf 3473729) (lf 131956831289446))) (node (node (lf 13892722827) (lf 102816485367955) (lf 128108608430249) (lf 102264245534736)) (node (lf 10268893321) (lf 4094074909) (lf 1099011914909499570) (lf 138549069316126)) (node (lf 352291) (lf 129207314768011) (lf 3547567) (lf 13825065027)) (node (lf 129205167038635) (lf 1558297154224209946) (lf 3408215) (lf 129205167038635))) (node (node (lf 927837190414745734) (lf 12685090997) (lf 130307900334283) (lf 95667712540696)) (node (lf 50031738707979) (lf 1441222253529661472) (lf 2040051) (lf 15704342563)) (node (lf 1876141) (lf 1504253957957607498) (lf 3309861) (lf 136353267253326)) (node (lf 12684992683) (lf 138553096503452) (lf 3457383) (lf 12684992683)))) (node (node (node (lf 1105927) (lf 3288719377) (lf 1876195) (lf 3342709)) (node (lf 30238247673875) (lf 1116994424628641944) (lf 139104396091597) (lf 10469531676)) (node (lf 8043492070650799079562) (lf 118211393167559) (lf 1711438235534524524) (lf 133052584837166)) (node (lf 8486322021408760414342) (lf 119861130453138) (lf 3473719) (lf 15436914790))) (node (node (lf 5033385995) (lf 1080961228892078224) (lf 1908841) (lf 3383707)) (node (lf 100615985504407) (lf 103366643826858) (lf 132506990739632) (lf 102265185058846)) (node (lf 18144022470681) (lf 1663051) (lf 3162371) (lf 12482797626)) (node (lf 58827026571307) (lf 1761481) (lf 3178821) (lf 131957099724906))) (node (node (lf 11745353873) (lf 133603213598867) (lf 9150666052579048063176) (lf 119856431841296)) (node (lf 17044376608787) (lf 8389107741) (lf 66528306159669) (lf 12215148598)) (node (lf 1400995) (lf 1053962173263995018) (lf 3244315) (lf 15704342595)) (node (lf 129205167022219) (lf 14698504347) (lf 3539287) (lf 129205167022219))) (node (node (lf 3422740499) (lf 9002857885867424759956) (lf 129758144512170) (lf 117657945423896)) (node (lf 87421711769739) (lf 680003) (lf 1990887) (lf 16241680498)) (node (lf 30239724216359) (lf 62127843434573) (lf 3309863) (lf 15369683030)) (node (lf 15906349229) (lf 6376054863) (lf 3391851) (lf 15906349229)))) (node (node (node (lf 1122439) (lf 7583703085) (lf 1892455) (lf 3424633)) (node (lf 47832447000599) (lf 33539064487963) (lf 9298226494919463764140) (lf 10469810204)) (node (lf 103914386186389) (lf 127008023109831) (lf 16980549869) (lf 12214362166)) (node (lf 11879653543) (lf 1761367) (lf 3391803) (lf 16108003440))) (node (node (lf 1663115) (lf 63225878454323) (lf 66527500754985) (lf 3506559)) (node (lf 118208171532435) (lf 102816283967642) (lf 1666395641519816786) (lf 119857371365406)) (node (lf 2214846489) (lf 58829174300683) (lf 3260675) (lf 12483076154)) (node (lf 58827026554891) (lf 2040009) (lf 3211591) (lf 133057014022256))) (node (node (lf 13892837515) (lf 8929061900174174208146) (lf 1925227) (lf 131951059927056)) (node (lf 32437539397651) (lf 103916399599773) (lf 68727597867061) (lf 13825761358)) (node (lf 10773348927599370633250) (lf 7315497035) (lf 3440927) (lf 117661569302606)) (node (lf 1417261) (lf 1794205) (lf 3539291) (lf 1417261))) (node (node (lf 10403094675) (lf 170427993702422) (lf 68727060930667) (lf 126454038577176)) (node (lf 120407060603027) (lf 1876169) (lf 1892535) (lf 16912769148)) (node (lf 56628540203047) (lf 62127843434513) (lf 3359023) (lf 133055269191766)) (node (lf 1360113478899417126) (lf 63229100089443) (lf 3342701) (lf 1360113478899417126))))) (node (node (node (node (lf 1138823) (lf 11879702695) (lf 1053968771944571042) (lf 3482023)) (node (lf 12013756563) (lf 12282388647) (lf 68727060930605) (lf 138548666662936)) (node (lf 120407194820755) (lf 56630687899719) (lf 1693423836756607080) (lf 117659421818926)) (node (lf 96218610196615) (lf 50033618214931) (lf 3522863) (lf 126458467762266))) (node (node (lf 92919001325703) (lf 97318524493969) (lf 1612345848116068390) (lf 3219847)) (node (lf 47830836371463) (lf 1414163272302936090) (lf 13577380161132188794928) (lf 133051376877596)) (node (lf 1288047087694594070) (lf 7047094345) (lf 25636634718) (lf 15369420854)) (node (lf 11879653513) (lf 1540282755446358038) (lf 3375425) (lf 16912449637))) (node (node (lf 918828892453707914) (lf 92484965266054652776169490) (lf 136905372803303) (lf 10939924496)) (node (lf 7896026205551422750854) (lf 8389107771) (lf 16309313747) (lf 131951999451166)) (node (lf 2214797329) (lf 129207314800843) (lf 3449251) (lf 133053390143546)) (node (lf 102816082665643) (lf 50033349713947) (lf 3490127) (lf 138555109113976))) (node (node (lf 13892968607) (lf 12416622771) (lf 1630362445917470762) (lf 86871619387416)) (node (lf 50029859659787) (lf 175925887369248) (lf 1117027414004498612) (lf 1876131)) (node (lf 1482921) (lf 1679501) (lf 3178789) (lf 128656685744206)) (node (lf 7315267629) (lf 1679517) (lf 3342691) (lf 7315267629)))) (node (node (node (lf 1335435) (lf 3288719405) (lf 860261) (lf 3424627)) (node (lf 86321931657363) (lf 101717107875993) (lf 132507057873069) (lf 95667980976156)) (node (lf 120409073868947) (lf 56630687883271) (lf 2039993) (lf 126455514972206)) (node (lf 127005875364007) (lf 120410953375891) (lf 3359031) (lf 136354072559706))) (node (node (lf 900812294652502150) (lf 132503030800529) (lf 15638257831) (lf 3441021)) (node (lf 87421443301523) (lf 103916399583387) (lf 132506990739632) (lf 10940039198)) (node (lf 1288081172555055126) (lf 1908937) (lf 8658034801) (lf 133053121708086)) (node (lf 1400875) (lf 1761491) (lf 3506497) (lf 133056342933606))) (node (node (lf 10671497351) (lf 133603213615283) (lf 136905372803273) (lf 9664225296)) (node (lf 12416393353) (lf 8389107765) (lf 2007157) (lf 11677319203)) (node (lf 417827) (lf 1053962173398221003) (lf 3383707) (lf 14362001475)) (node (lf 102816082649227) (lf 12765570287405265141786) (lf 3424599) (lf 102816082649227))) (node (node (lf 96766755176584) (lf 16443187381) (lf 130307900137643) (lf 100065759117336)) (node (lf 85232590831888008332066826) (lf 175930450772000) (lf 2040039) (lf 15704809578)) (node (lf 1876149) (lf 1504253957957607494) (lf 3326245) (lf 138552290541646)) (node (lf 15906218155) (lf 6376087639) (lf 3539303) (lf 15906218155)))) (node (node (node (lf 2617434119) (lf 7583703087) (lf 1908965) (lf 3252619)) (node (lf 30238650343447) (lf 1116994424494424216) (lf 139104396091565) (lf 113260167282716)) (node (lf 8043618171440365453450) (lf 127007486189767) (lf 14020102025498824900668) (lf 136351119769646)) (node (lf 1384489) (lf 133055269986450) (lf 3506487) (lf 15704342629))) (node (node (lf 5033517067) (lf 1466419) (lf 66528037642343) (lf 3408255)) (node (lf 118208171548823) (lf 103366643826842) (lf 1990771) (lf 10603749406)) (node (lf 18144022470673) (lf 50033081294923) (lf 3187075) (lf 113262180548666)) (node (lf 58827831877675) (lf 2040023) (lf 3227973) (lf 133056611369066))) (node (node (lf 13892837521) (lf 6863008549520194945170) (lf 9150666052579048063144) (lf 15369109520)) (node (lf 17044376608779) (lf 95509714816837451367415836) (lf 68727329415253) (lf 12482723875)) (node (lf 1466531) (lf 1053962173398212746) (lf 3277083) (lf 16107044931)) (node (lf 6862972516324592599178) (lf 120410617757850) (lf 3359067) (lf 6862972516324592599178))) (node (node (lf 5570224147) (lf 1499191) (lf 129758144315562) (lf 119856968712216)) (node (lf 102815008792731) (lf 811075) (lf 1990871) (lf 16643981347)) (node (lf 56628003282983) (lf 44535523155985) (lf 3162411) (lf 126458199326806)) (node (lf 15906218125) (lf 6376054815) (lf 3441003) (lf 15906218125)))) (node (node (node (lf 1237127) (lf 7583703081) (lf 57731273482279) (lf 3449251)) (node (lf 30238650327059) (lf 33539064422427) (lf 9298240007367613317292) (lf 15369207836)) (node (lf 846763051944411276) (lf 1035945575462789254) (lf 16980549821) (lf 113261912113206)) (node (lf 12416524455) (lf 52232641470535) (lf 3506491) (lf 16241279077))) (node (node (lf 11476885643) (lf 32439284424723) (lf 66528037642313) (lf 3539327)) (node (lf 100615985488007) (lf 1548349) (lf 1666395641519816754) (lf 10604027934)) (node (lf 2214846481) (lf 99740291233316286277107722) (lf 3285391) (lf 15369453626)) (node (lf 58827831861259) (lf 1646745) (lf 3342663) (lf 136355548954736))) (node (node (lf 13892968587) (lf 1482805) (lf 59930565173291) (lf 133050571571216)) (node (lf 50029725442067) (lf 139100906021037) (lf 112434676557187076642734132) (lf 14362001443)) (node (lf 1384611) (lf 7315529805) (lf 3473695) (lf 119860592590926)) (node (lf 3288703019) (lf 16980336845) (lf 3318163) (lf 3288703019))) (node (node (lf 12013707411) (lf 170427993604118) (lf 62129722712141) (lf 128653061865496)) (node (lf 102814874558603) (lf 1876173) (lf 1761463) (lf 100067235512366)) (node (lf 56628003266567) (lf 1728595) (lf 3408175) (lf 136353804124246)) (node (lf 166029477404714) (lf 106993846205060452603936802) (lf 3285391) (lf 166029477404714))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f2611082170c91 0x15622f4c6350bd1 0x1f2e2d385598c6a 0x169a3e6c61f0b01) (w 0x3a409447cf8c6a 0x16c62a685b08fa3 0x1584177854b0b5d 0x1f4e06982b68b5f)) (q (w 0x16ac3eac61f0c39 0x1f6617785070faf 0x180e30e861f0c05 0x15f23edc22105dd) (w 0x88425447dd8c6a 0x1f8621b85048fbf 0x152c3f1c63d0a4d 0x4b43f3c5610fcb))) (q (q (w 0x153c31985268fd3 0x18623f6c6190fd7 0x187428447ef8c6a 0x17a430c461d8a8e) (w 0x10dc3f084230fe3 0x166e31a859a8fe7 0x5742dc85df0ad9 0x1fb428445b985f2)) (q (w 0x1fde2a485ec8feb 0x1fb43f047f98852 0x1ff630c85068ff7 0x163a2bec7cf0af9) (w 0x15342b147ef8fde 0x1ffe0be81fc8ac7 0x18fa400c21705dd 0x1a92401c5270a9a)))) (q (q (q (w 0xb1434d4805858a 0x74435a480785d6 0x1fb428248098d62 0x202e074812a8fdb) (w 0x4a406c1bb03fd 0x1622407c15704aa 0xb1c17445898c4a 0x204e13784ea9023)) (q (w 0x85c0fe857d1021 0x84c22084a4902b 0x1f4e15f87d28427 0x205e0f681ef0a45) (w 0x12b240cc59b0b4d 0x1f2c096481b8916 0xb8415b481d85da 0x208605b8132903f))) (q (q (w 0x4cc05a80b70e41 0x208e033875c816f 0x4a412c6e10025 0x209e37e871900b6) (w 0x1712414c28f01a1 0x17842e3482b8c0e 0x164a2c2c5850b8f 0x18b42d445478a8e)) (q (w 0x20be176882d8c56 0x4a418c3ef0d79 0x175a080c0fd0202 0x152c2cf45d78c6a) (w 0x20ce316859c8b3f 0x167c2ed48358ab6 0x1b64080873a8b3f 0x1b9637280128203))))) (q (q (q (q (w 0x40408180fb01fe 0x20de2eb86288203 0x20e63c883ef0f01 0x4a41dc6fd0025) (w 0xc741b946d98db2 0x18e631c8526907b 0xefc41fc3e50601 0x200e40185989083)) (q (w 0x1d7a421c7851081 0x1dc2422c70900ce 0x2102423c3f107ea 0x1743af48498eea) (w 0x15242c1484b8dca 0x213e2d68201109b 0x1e02428c7dd0c51 0x1d72429c6cd07ee))) (q (q (w 0x1aea42ac6b907ee 0x215642a83f907ea 0x215e39083ef0e45 0x21663ba83ef0f09) (w 0x163a373c6e70025 0x1f5c284458f8c6a 0x21762c785a690b7 0x152c2cb485f84fe)) (q (w 0x218e2b0827f10c3 0x15742e7c61f0b9d 0x172e31a85ca90cb 0x151c2ae48678c32) (w 0x1b5636a801290d3 0x160c435c6070c75 0x21b610085838a4e 0x8042c3c54d0b0d)))) (q (q (q (w 0xf7e1ef830090df 0x1582438c62d0c55 0x2104399454b8a96 0xf6c42145618e4e) (w 0x92429f858a9087 0x1b840b842498ad6 0x16d417c453f8eea 0x1ea437e81708dc3)) (q (w 0x5742a2856e8dfb 0x15be05781328a8b 0x4143724873820a 0x82a43ac10d0212) (w 0x74423b487783a2 0x21ee419859090f3 0x170a43ec1070265 0x18b42ec45c38c6a))) (q (q (w 0x1b3243fc5cd0bb3 0x14c43bf48818a52 0x157e415855e9107 0x22163bd84470eed) (w 0x164a2e8c7f70ba1 0x112441f45938f9a 0x1ac41fb87068f9b 0xdcc01e8068910f)) (q (w 0x1b041fb87749113 0x22361b083009117 0x20c435d488f86e6 0xfdc1f987709063) (w 0xb1435548319062 0x1f3c3194891858e 0x1a823e7c52705da 0x1d1a449c741058a)))))) (q (q (q (q (q (w 0x1c6244ac6a7058a 0x1eea44bc68f05aa 0x1e3a44cc6a305aa 0x109a44dc6cb07e6) (w 0xfdc3bf489d886e 0x16bc096489f8d96 0x1b4636880128b5f 0x1b1236ec6dd0025)) (q (w 0x228e36488a187fa 0x1a820c9c1530325 0x22963a086c301b2 0x12ca31ec5e10c79) (w 0x152430248a7865e 0x10423b840a9153 0x17ce31a85f29157 0x6ec15348ad8c32))) (q (q (w 0x59c14948af8596 0x8541774293852a 0x117e22f8516852b 0x149410a884f05dd) (w 0x183e30f860e9163 0x12ca459c6350c15 0xd841a948b58356 0x94415b435387ae)) (q (w 0x22e60d28230916f 0x22ee28c882d05d5 0x1ef245ec6190a15 0x106424e48bf8962) (w 0x13ec27b87ae9183 0x1ddc27a877c9187 0x9b415b48c39186 0x21c430d48c584ce)))) (q (q (q (w 0x231e28385150c37 0xbac464c8190549 0x23362c982029197 0xadc15e81ed03b1) (w 0x23463128534919f 0x234e0ae80050ace 0x193246ac1b5037a 0x235e39b86b500ae)) (q (w 0x43443a804f0ca9 0x236e26886ca91b3 0xd4a306c62d0c19 0x186428448dd871e) (w 0x237e292860b0a9e 0xe8413e87ef0a11 0xe8629288df0982 0x1dfa3f7c20d0961))) (q (q (w 0x1e043bb84d109de 0x169c14a48df9186 0x238e198802c91c3 0x23963d884fb0efd) (w 0x239427784f10eed 0x236e46d86cc91cb 0x239e27684f10ef9 0x239c3e184f70efd)) (q (w 0x23ae27c877c91d3 0x13dc39748ed8e42 0xbb2476c8ed09fe 0x12477c1ff0afa) (w 0x230a29ac5370a6a 0x187431745378482 0x23c626884c08c3b 0x1674479c62d0afd))))) (q (q (q (q (w 0xbac40c82a691eb 0x80a47bc525058e 0x15342d048f982fa 0x168626885188a9b) (w 0x102247dc17d0851 0x165247ec159082a 0x10423c45958a92 0xf423c48ff807e)) (q (w 0x13441d049018076 0x22f2481c2410743 0x10dc2854905886e 0x24262458474920f) (w 0x232a2a4c5490b59 0x1812485c525058a 0x181617785498a92 0xbba486c2411215))) (q (q (w 0x13c4390490f8b4e 0x904261491189e6 0x13bc27684089227 0x13e427e8408922b) (w 0x43c1c783d6922f 0x24660428132871f 0x246e175885d04f9 0x17e243dc87b0545)) (q (w 0x243434d45f98c0e 0x16562ca85ec921b 0x17d248ec2410549 0x1534151491f8c5a) (w 0x248e22484ac9243 0xaf22fac8f30be9 0x11ec25648f3821a 0x249e268876e924b)))) (q (q (q (w 0x1b4603180670da1 0x233a494c34707ad 0x1ba467c2bd02aa 0x14943ed492b8662) (w 0x1c4c10a865c925b 0x24c60fc8217125f 0x241a3e4c7c9125d 0x11f428d492f8a4a)) (q (w 0x24d623e84a69267 0xc022f5c61f0bd5 0xc541b9493787b2 0x24ee0b582349273) (w 0x12b425881a908b1 0x24fe1da8300927b 0xc024a0c3bd0601 0xd8449f49438656))) (q (q (w 0x153c30584bc928b 0x1fc4212454f87fa 0x1fc643786228c17 0x9fa4a3c4d10a11) (w 0x11a22cac4270b2a 0x214428d49498bf2 0x14940dd847d03fe 0x252e42681fe90a3)) (q (w 0x1fc60be87f1125d 0x253637283ef1049 0x1e12335c66b0025 0x9fa4a7c76307e2) (w 0x23442da45938b26 0x234a2dac2f9000a 0x13aa468c239047e 0x1e3a28fc51f04e6))))))) (q (q (q (q (q (q (w 0x4a4a8c76d07e2 0xfc433b415f82be 0xbec1e149538ce6 0x1d7c1f7875c92ab) (w 0xfd43b14957908e 0xfd441249598eea 0x94c15e495b8dba 0x194c1fa865092bb)) (q (w 0x1c141fa870692bf 0x1dec1fa876892c3 0x1ce41f7873a92c7 0x1ddc1f7878692cb) (w 0x1c1c1f7870892cf 0x19d41f7867692d3 0x25b60be867c92d7 0x1e2a4b7c5251265))) (q (q (w 0x101a4b8c77b07de 0x23241764407882a 0x25ce1a383729193 0x25d613e885d05dd) (w 0x9240ae49778dfe 0x25e62d382ea8493 0x4a24bdc36107ad 0x1fd24bec3f70132)) (q (w 0x176431b497f89a2 0x260e29383c91303 0x102627b84fb0811 0x261619b833b0b69) (w 0x14c409c82d512f1 0x9f4434812c92f3 0x262616a82ea930f 0x216c175498b8a5a)))) (q (q (q (w 0xd9424e485b8a62 0x263608682b6893b 0x1192238c4710579 0xe042da498f88fa) (w 0xefc1804991870e 0x83421a84b29327 0x265e177850b132b 0x266619c80db0799)) (q (w 0x12cc25681f30939 0x9ac13982b49337 0x267606c812884e7 0xbe037801d005d) (w 0x176a4cfc6370a4d 0x124423947e58fca 0x200c13e44918686 0x218643085d29007))) (q (q (w 0x181c4d0c63b0a4d 0x1f9c09449a38b8a 0x21a6434827c934b 0x18f6293863d0ba5) (w 0x1f9c3e849a78756 0x26ae316899e9353 0x26be28a89ad8c56 0x18ae315862d0c6d)) (q (w 0x17b22ddc5bb05f1 0x10dc211852710d6 0x20b428d45ed8e26 0x174e2f085d28c5b) (w 0x146a31bc0a9134d 0x18fa315c5270c56 0xaa629382a90a9a 0x200a2ccc5b30b31))))) (q (q (q (q (w 0x8c1b945b3813a 0x21ae16582a4905b 0x22f24d3c0930265 0x20b418f46358c6a) (w 0x18d431948bd86e6 0xd9418046338a4e 0x4a24d8c70d0c6b 0x10dc21149b38152)) (q (w 0xbe62db82f8936b 0xa9c2cec9ab0b39 0x26ae24683008b6f 0xc044dbc3431179) (w 0x181c2e2836e9373 0xbaa2e2c3090c76 0x17842ed46078286 0x178608883d68bb7))) (q (q (w 0x1c4a31dc0a904f9 0x17b438749bb8ff6 0x26ee4dd870e8bdb 0xd422cec59d0549) (w 0x26f623a84730086 0x260629389810795 0x1b824dfc435095d 0x178c2e2862506f2)) (q (w 0x26ec2f684db0806 0x1c2c36787030a4e 0x1174389870f0612 0x1c6449e870506b2) (w 0x26c425b89b9107e 0x13b438b84f70e0e 0x25822e2c70d0602 0x13dc2e2870d1372)))) (q (q (q (w 0x14bc49e87128b8b 0x1c3427687170b8a 0x7b40eb45c59362 0x111c25645ed8556) (w 0x171627a85c48d9f 0x972203c159080d 0x106c273425d82ae 0x13a620d84e889cf)) (q (w 0x96a205c1590815 0x5540eb425b82ae 0x76e0aa81da83af 0x6520ecc15503b1) (w 0x55c12c419582a6 0x95e0ab825684b3 0x13aa385c41b1025 0x106424d44eb8836))) (q (q (w 0x115e20b84568937 0x116a22ac41708a9 0x106424f445b882e 0x126620c8498893f) (w 0x1b4222cc41708b1 0x56448a46d180ba 0x24560ac89169027 0x17b2204c1590811)) (q (w 0x5340e145ed82ae 0x245e29787e08387 0xc4a221c40f0885 0xbcc19f431385e2) (w 0x7160a681c4867f 0x137a222c40f0889 0x53c12344df8826 0x12262088488848f)))))) (q (q (q (q (q (w 0x7021c6c2f50719 0x52c0c141c1829a 0xc4617883108307 0xffa200c1510801) (w 0x54420143ff82a2 0x1f461f987d08807 0x1fca109c52f0425 0x14cc40a47f38a5e)) (q (w 0x22ae0ac88aa902b 0x261246ac14d11a9 0xbd44c8498585e6 0x26c617d888e9323) (w 0x122a0c5410009 0x14e400245438a86 0x14ee29d80048a73 0x572002c53d0009))) (q (q (w 0x15a40ae453d8ace 0x15a62b5815c8acf 0x9920aec56d02b9 0x18fc29342658b1a) (w 0x154e30f85528a4f 0x178a132c61f04c9 0x18942b8456b8c4a 0x15c631285768adb)) (q (w 0x159a29cc6270a71 0x185c29d45678c4e 0xbe630b82f88a77 0x15a2002c5ff0009) (w 0x177c2a845698bfe 0x15962ef85648aa3 0x15022bbc5df0b91 0x16942a145418bbe)))) (q (q (q (w 0x54e0a980128a87 0x4a0b1c1630025 0x554009415982b2 0x55e0ab801282ab) (w 0x4a0b0c1610025 0x1bac009458d8d5e 0x172637a80128b4b 0x4a2efc6f30025)) (q (w 0x1be400945e38d1a 0x185e37780128bff 0x5c2009c6470025 0x3c0b8400b8016) (w 0x460088170801f 0xffa0b8c2f70801 0xbdc20143ff85ee 0x5c620681708803))) (q (q (w 0x10021ffc40d07fd 0x10542054401881a 0x102e20d851e8807 0x26ca28fc52d1021) (w 0xfc455461f87ee 0x189e1fb86368c4b 0x108a31bc2ff1361 0x1c3418045d18ba2)) (q (w 0x191e29687188c7f 0x11ca346c30306e5 0x14c438b46af86c2 0x59422c84b28dd7) (w 0x24f4377c8c103e6 0x1bd6071886a8de7 0x1be6007800b02ad 0x245a408c2c505d5))))) (q (q (q (q (w 0x7c062486b8c36 0x26c601f81d89157 0x233a4d9c1ed05c5 0x169a4e0c00d0112) (w 0x1f4c1e549c38fd6 0x267c31485d90a32 0x219c1d347d38fd6 0xd0445e48678a12)) (q (w 0x26844158370938b 0x22f438283390612 0x18fc383870f06c2 0x1c4438484f712d2) (w 0x36c30f45c58b8a 0x272624a893c938f 0x14a429787190e26 0x18fc27687170e1a))) (q (q (w 0x272c1ec85c49397 0x157c09545c58c7e 0xf41aa455f86e2 0x23024e6c3731397) (w 0x273e25684b303e6 0x16d24e8c2d30a89 0xbba4e9c30b060a 0x18b417649d59386)) (q (w 0x27662a185e693af 0x7624d1c9a306d9 0x1f5c28549db8076 0x83421a87d785de) (w 0x26424eec4b1095a 0x2408b4305860a 0x27863f283cc93bf 0x1712223c4471335)))) (q (q (q (w 0xe2c4c245c589ea 0x27964d6851893c7 0x20dc1e549e7912e 0x219e04e886693d3) (w 0x12c24f5c9c305d5 0x27a428c49ed88f6 0xf2a4f4c2cb01c6 0x1bd628c86f50972)) (q (w 0x1f4c30682370981 0x20bc28c47d3933e 0x5144f7c4d105aa 0x27ce0f7849e93e3) (w 0x54a4fac47308f2 0x122c4de49f78042 0x27664ec83fe93f3 0xff448b88ad131d))) (q (q (w 0x1f9c09548ad89a2 0x121c24285b88fcf 0x27f604c87e893f7 0x12ba4fac34713e9) (w 0xb1c3e749ff891e 0x1bd607186f49403 0x12a617785490951 0x152616a882f12dd)) (q (w 0xada4b7c0db0795 0x260a501c0d3046e 0x25fc38a4a058672 0x1c62503c7170b8a) (w 0x281e31f8a0707ca 0x14521f5c3eb0601 0x10d44924a0988fa 0x282e1858370924b)))))))) (q (q (q (q (q (q (q (w 0x1c3a506c40508e5 0x17941ff4a0f89ea 0x12341a284729423 0x28562a285f09427) (w 0x96a504c4d11411 0x286615c8a1784d2 0xcbc40d4a1b857a 0x166411b827c943b)) (q (w 0x288607f82b8943f 0xb2c4f24a2383aa 0x1c5c26883dd0d1e 0x14624f2c7190e2a) (w 0x21c426083cb053a 0x18e44cf860f0bb2 0x1c1c4f28709070a 0x1c5c38c871509a2))) (q (q (w 0x289619789ce93cb 0x147a380c9e50e01 0x13e437f49e5843e 0xefc1d5866d013a) (w 0x1c3c18486390b9e 0x289e2e2870709ea 0x11ec25a47018e02 0x13441ee89e69453)) (q (w 0x1c6438b871513cf 0x1c241c287d29457 0x1c5426887071456 0x1c0638c87010e2e) (w 0x1c023e9c3090749 0x279c38c4701944e 0x270604589c093cf 0x289e34788970c0d)))) (q (q (q (w 0x283a515c3090755 0x283e38b850b086e 0x28b638986390faa 0x136c4fd821f05d1) (w 0x28be28d851909ba 0x1c04503c3b5140d 0xbec22489ce8e03 0x4cc04983a69463)) (q (w 0xf2c06980db0d62 0x18e44cf85cf0bb2 0xed43834a33870a 0xf6c34787091466) (w 0x1c04386883f07d2 0xdf43ef4a338e2a 0x1c3c0498a2a8fbf 0x34c35884f50266))) (q (q (w 0x173c2ec83cd1332 0x1c4419c8639133e 0x1a3c5038a1d0e0e 0x17141ed870907d2) (w 0x28ca347c7011466 0x1c4c31c87d5141e 0x13bc387468f8d1e 0x1c461f083008e03)) (q (w 0x11cc23c836513e5 0x281e246847293e7 0xbb2507c2c705d5 0x21c12d4a2b858e) (w 0x702519c2b50572 0x12f251ac53d0ae2 0x250251bc6390c1e 0x1c243868a3987b2))))) (q (q (q (q (w 0xe0c4f14a3b8d1e 0x1f4e1c287d293c7 0x1c1c3808a3d8c7a 0x1a3c38a8a3b076e) (w 0x28ee04b81288e03 0x1c0251fc4970a45 0x1a32347c68f09da 0xb2c37a468d866a)) (q (w 0xe9434683c88deb 0x22f22ebc5cb0bae 0xc02380c3730656 0x7bc0eb4a418686) (w 0x29161a389f29487 0x291e26c823b097d 0xd2c524c03b08f1 0x281e1a18a069497))) (q (q (w 0x293621e81790849 0x4b2527c4b904f9 0x43c1eb4a518152 0xd8c2564a538722) (w 0x295e1a1837294ab 0x2966180844f139d 0xc024dbc2fb136d 0x272c41e4a5b943a)) (q (w 0x297e05487d094bb 0x1bba530c3151399 0x29544e746ef86c6 0x1bbe377893c94c7) (w 0x91a532c2550579 0xc9c2114a678b16 0x6fe0df846a94d3 0xe92535c385074d)))) (q (q (q (w 0x27f43584a6d870a 0x13444dd49fd8e0e 0x1ac409e89fc9377 0x264c49f866d00ae) (w 0x1c34347870507ce 0x29be268885a8d63 0x219a538c0bb0265 0x2412539c4d1070a)) (q (w 0x1c5c38989058fd6 0x13341bf85d694eb 0x8dc17784eb0b4e 0x834118897702ce) (w 0x12b4259848f08da 0x1c5427a870f14ea 0x29c437f809d14e6 0x1ac44fe86d101e6))) (q (q (w 0x1c5c19787190e12 0x24fc38389930cda 0xdcc1ee89cd1282 0x1c141f3863f0656) (w 0x19b40a3870d0d1e 0x1ac4324870d1326 0x21fc1d6446d87ce 0x18f453644eb8792)) (q (w 0x1c5c49e89ba8baf 0x1a3c38283b7063a 0x175c383431d8e1a 0x18dc1b28303063a) (w 0x1a3c38283ed05f6 0xc7623687190e12 0x1c5a2cfc59f054d 0x1c341ec894113ce)))))) (q (q (q (q (q (w 0x270c513431d863a 0x171423683bf0cda 0x260a18ec31d0e2a 0x1c1c1b98385066a) (w 0x1c1441f83b50656 0x1c5418e870d0d1e 0x175e19589cc88db 0x20fa236c46d0e11)) (q (w 0x28744e6463d877a 0x28b2324c2fb0656 0x1ac623685c5077a 0x1ac417d8a5b0bad) (w 0x1a3c382846d0b8a 0xc741ed831d0e1a 0x261a236c647063b 0x1c3431e45c5812e))) (q (q (w 0xc76236831d0dd6 0x12b2236c59904fd 0x7cc291464786ca 0x137426d89fa8d1f) (w 0x1b4607183ca8d63 0x1b52375c1cf0571 0x6bc0ff470581e6 0x1c3e0e882bc8e13)) (q (w 0x1cca4bbc9c30a3d 0xb2c28d498385aa 0x1c1607a8704930f 0xbaa4ddc1d50579) (w 0x84429e49c3859e 0x39c2a049e7841e 0xf9c18049fb81ca 0x83c108815c93fb)))) (q (q (q (w 0x28b608683d6944f 0x29ce15c82690579 0x1c9c008800f0da9 0x10bc1054a758016) (w 0x29e60e882b894ef 0x140253dc2c714dd 0x1b5253ec407099a 0xd4253fc109020a)) (q (w 0x2a0623c847506c6 0xada53ac72714e9 0xf9c4c94a8384aa 0x22f42788458950b) (w 0x1f5a543c42d065a 0xba3ebc217086e 0x6b603781ad0666 0x82a0d1c1a30329))) (q (q (w 0x21c15a43338312 0x7c42584a898572 0x36c1f9812a9517 0x2a3e12084be951b) (w 0x55a548c26b04b5 0x2a560418a93803e 0x119a54bc2250961 0x17e4252842503f6)) (q (w 0x2a6629288a90fee 0xb8a48dc5251235 0xb1448d4a9b84d2 0x2a7642f82ee9237) (w 0xbaa54fc08302ad 0x2f443e485f90be 0x2a860e78a1a90fb 0x217a4bac52512e9))))) (q (q (q (q (w 0x23d4153485f8a4a 0xb140a282ec91eb 0x24b60a3892c9547 0x11ca552c365093d) (w 0x11a2521c4791486 0x2f40994aa78bea 0x2aae10a89749553 0x234a556c34708f1)) (q (w 0x1302557c17f02ee 0x11ec23b4ab18482 0x130630684c09567 0x9ea55ac58703f9) (w 0x15f40fe4ab78482 0x169c2c7827a8afb 0x2aee30d85069573 0x23ba55ec1f5093d))) (q (q (w 0x28aa55fc1af057e 0x1c2415e4a2b842a 0x169c11b87dd1583 0x85c292880112ea) (w 0xadc55f82bc92eb 0x2b0e1cb85e0957f 0x2b16003800d0189 0x2b1e0d881b911a5)) (q (w 0xa8a564c61b0a2d 0x2a7211cc2390592 0xb260a38525013a 0x2a7605780b30dc9) (w 0x51416a884f05d9 0x21043c88a850d36 0x216429282c90cee 0x15c32a42c987de)))) (q (q (q (w 0x255c41882c91597 0x85456542c987de 0x255c41882c91597 0x1f409942c987de) (w 0x20c10a8abe959b 0x15c42581330caa 0x2afe29280f700c6 0x14e416881b311dd)) (q (w 0xea418885bd0ace 0x142c06584b90652 0x172c3ea85530a12 0x90c11d85a70b56) (w 0x149410a8aab05de 0x2afc34d40cb813a 0x25ac12080cb12ca 0x211c0498a9d04fa))) (q (q (w 0x5ec3a886e30f06 0x163c27a878d02ea 0x195410a82ef0b4e 0x1494418895700ae) (w 0x5f44b384ef0f1e 0x2592065c3ef0592 0x34c43a80f3121a 0x32c09980631096)) (q (w 0x1e344ab88471062 0xb240be896709ea 0x2a1433b40cb87de 0x32c0a281470d36) (w 0x21644ab80570caa 0x32e42b83ef1062 0x264c1df831f0c6d 0x216441880630367))))))) (q (q (q (q (q (q (w 0x169c55142c992ae 0x25940b982010fba 0x2ec04388750516 0x1494031884b14e2) (w 0xc464ab88471062 0x20c405f80bb1299 0x1a6c10a83108653 0x4cc031884b01e6)) (q (w 0x15c32a80cb0652 0xfbc4ab88471062 0x20c456589568197 0x5fc0bb8ac68623) (w 0xb14458823d11de 0x1e3418881451216 0x1b8c3c1852509f2 0x15c32a80d30ea2))) (q (q (w 0x1a6c43a896500e2 0x18c423884b01e6 0x20c4194813312ae 0x1e42188c96707de) (w 0x20fa194c78d09a2 0x13f418843a9862e 0x25542eb883e8623 0x255c42c88410c7a)) (q (w 0x16f630e8a088aa7 0x259c27a878d09a2 0x172e29282190fe2 0xc044478361150d) (w 0x25c44cd832f0356 0x1954287878f0b96 0x20c442c895700ae 0x146a2e5c7890f22)))) (q (q (q (w 0x154c2e5461d85aa 0x161c560455390ae 0x14244b2862310ea 0xe842688903046e) (w 0x259c27a878d0743 0x20c429282190fe2 0x14941d045cb87de 0x164a1d0c3ef1062)) (q (w 0x5f44b58201013a 0x1e3427a89670592 0x26aa164c3ef0742 0x8341d0c4b1114e) (w 0x18c2e589710592 0x15c32a850f0f1e 0x1e44418885912ae 0xa4a164c85707de))) (q (q (w 0x154c16488410c7a 0x32c1f788590622 0xa4e120891a8197 0x20c2164c32d063d) (w 0x32e4ab80cb00ba 0x2112188c32b063d 0x32c418884707de 0x143e1fe84be8197)) (q (w 0x11e22a9c44f0959 0xdba2c9c47506c6 0x160c10145cb8612 0x1fc605483a68b07) (w 0x1a92422c0f70265 0x211e3a286c701b2 0x1f02425c48f08e9 0x2af415c48578a66))))) (q (q (q (q (w 0x149a447c59308ea 0x2436163890b9242 0x246e0e085410af5 0x1e84007800b0b91) (w 0x2596083856e9243 0x259e1be84b10e59 0x2c0aa81530415 0xe44fb49ab801e)) (q (w 0x42415c49f78416 0x2aae54489f6950f 0xae24d5c0111355 0x3c2c64aab9556) (w 0x1b0400886c10016 0x5144178932957b 0x139c291482f85aa 0x2b0614182b4957f))) (q (q (w 0x58a563cac90a0d 0x552564c05b00c2 0x89410581c900c2 0x2b2e04583d68393) (w 0x2a02567c4f9072d 0x9b415a4ad1922a 0x6940cf820a95a7 0xb7c2498abe833f)) (q (w 0x2b5616f8a32834b 0x11d254bc497152d 0x2b4a249c1cb0926 0x123c2584ad384ce) (w 0x2b6624584ae95af 0xdb256dc33906d5 0x3cc5544add8672 0x2aa60828aa895bf)))) (q (q (q (w 0x18402a805b0025 0x2b8e08682b895c3 0x197a572c9270ed5 0xae2573c66309a2) (w 0xada574c1090076 0x13842914a95952a 0x2bb61fe872895d7 0x264254acae91529)) (q (w 0x126a574c33b066e 0x7445404aef86ca 0x2bce0e8847895e3 0xd4a57ac4f514f9) (w 0xfb257bc00d1232 0x13d42034af985f6 0x2a2426681d115f7 0x1b1257eca830112))) (q (q (w 0x2bbc2914aff88fa 0xe52580c26f15df 0x133427b83d387a6 0x73c02881549607) (w 0x1440258152960b 0xba2582cb050416 0x89455e4ab99572 0x72c4254b078452)) (q (w 0x2c2e21b84a49613 0x113c25a4b0d842e 0xfc419c89a2961f 0x139416d85229347) (w 0x2c4e360863c9623 0x1aca58ac48b0a45 0xce435e4b1789e6 0x2c6e45186c29633)))))) (q (q (q (q (q (w 0x116a58ec3390799 0x1f740ff445b865e 0x16141004b1f8376 0xff43fc89a08b0b) (w 0x278607189e08ff3 0x1eea590c1f50961 0xec1054b238672 0x2c9e17d8992964b)) (q (w 0x12ca594c4f50d91 0x4d451d4b2b88a2 0x2cb610482bc9477 0xed449b4b2f84a2) (w 0x2bc05986d49663 0x204e20a88129667 0x102248ac4151229 0xe740654409882a))) (q (q (w 0x127620c849c8197 0x24d2599c0b51665 0x4437c49358a56 0x168629485a08df3) (w 0x1fc2499c52b1265 0xfbc53547f187ee 0x189620a862494d7 0x25ba4ccc3f11331)) (q (w 0xfe4095496f87e6 0x202e1f9880a966b 0x270a3e9c3f10fa5 0xfdc52849c38a52) (w 0x6960b581a494a3 0x28f2586c52f1619 0x53448d4a3d87e2 0xa4e0a182929237)))) (q (q (q (w 0x1fea57bc10715ed 0x14a44bf47fb8a5e 0x282e1fa8a0a92ff 0x27ba4e2c2fb1389) (w 0x14ac2a449ef8a52 0x27c629489f08a93 0x13aa45dc52d1175 0x104435844eb87de)) (q (w 0x2abe0a58aae8d63 0x1fb2417c533105d 0x14c44ee47ed8a52 0x265e298899693bb) (w 0x2bf2536c3ef14d9 0x14bc5044afd84aa 0x28ae2968a2a9413 0x2002550c00d1541))) (q (q (w 0xfc450248018a66 0x28062968a00940b 0x20ba486c52d1219 0x14cc3eb482f8442) (w 0x2cde0f7849a8faf 0x2ce621884c911f9 0x2cee02083d506a9 0x44e00380090225)) (q (w 0x109259ec2d51175 0x1c4ef4b3f87fa 0x2d0617d88c093bf 0x109a5a1c4f308b1) (w 0x179c2004b458612 0x105c20c84ae968f 0x1dbc18487b29693 0x59c27e81929697))))) (q (q (q (q (w 0x2d065a08458969b 0x27da5a7c0f314e1 0x10dc3e34b51807e 0x2d40994b538f66) (w 0x11cc02181d696ab 0x17c2c6404388ea 0x164c24f41d780ca 0x10dc3e14b5788ea)) (q (w 0x10dc3dc4b598f5e 0x442ff4b5b8f56 0x2d763d2800b001e 0x2d7e3be84d10f01) (w 0x2aaa5b0c33908d5 0x20408a4b6383a2 0x25bc41b851896cb 0x2da601c806a96cf))) (q (q (w 0x12f25b5c081056d 0x139c51f4b6d870a 0x2dc61f3893e96df 0x1e943d084d10f51) (w 0x20ec268892096e7 0x2c00780110bfe 0x440ac4b7596e6 0x2dde20a800b001e)) (q (w 0x1daa5bcc24b0df1 0x1ef25bdc65f06fa 0x28d25bec7c109a2 0x15a42d141e183c2) (w 0x2dfe26887308b47 0x13325c0c8db0d91 0x2645354afb95f6 0x43c56582b69707)))) (q (q (q (w 0x11f443c872a9597 0x3542a14b8588f6 0xb5449940d581ae 0x13e42798b80970f) (w 0x17861a685e09703 0xaca5c4c2530569 0x13f447e4b8b81f6 0x2e3e028858c971b)) (q (w 0x16325c8c0390b19 0x5ac5804b93803e 0x2e562738aee9603 0x2afa5c8c01f1721) (w 0x11d25cbcb9503e6 0x19125cccb5703e6 0x2d042594b9b8432 0x14a44d685a09683))) (q (q (w 0x2e7608789f6935b 0x22f25cfc3090d71 0x90413e4ba1868e 0x2b4c0cf8b769747) (w 0x2e9e16d82b6974b 0x11dc0d788f503fd 0xb2c07188510cfe 0x190455482190ce2)) (q (w 0x17402b86810cd6 0x20f433d882d127a 0xfcc33380670cda 0x22341b283e70cca) (w 0x254c4b583b5127e 0x21ba428c67b0cee 0x1294337860902fa 0x10dc23e8a710432))))))))) (q (q (q (q (q (q (q (q (w 0x19b4340866b0c82 0xf541a4806300ae 0x19f438080671336 0x199c29485110cf6) (w 0x19cc4b9867f07ee 0x1872304c67507ea 0x1902437c47d0a52 0xb54176814500ae)) (q (w 0x18c42d882170a52 0x13ec33a486f90de 0x19c33648f587ee 0x19b647a866710de) (w 0xf741f38a5d12d5 0x19b633f866d0cca 0x1a0433684ef0d09 0x1a1c18b89731462))) (q (q (w 0x25ac1ec83db0602 0x1a12336c67b09f6 0x2504195832f0c12 0xf6433d83010cda) (w 0xdca304c3db0d0e 0xc043048315128a 0x25aa304c3d90cf6 0x1824428860909e2)) (q (w 0x21461da883e8cdb 0x18244b5866d0d0e 0xf41eb46098cf6 0xf6449f86748cdb) (w 0x1824339895307ea 0x213c17446098cf6 0x3c008866a909f 0x21be33d800b0cf6)))) (q (q (q (w 0x44007800b0c2d 0x71c54448f58f32 0x440058154928b 0x3c00586dc92a7) (w 0x1a6a5d4c7630022 0x4ac4058bab81b2 0x6ec553880c975b 0x11942fa8200954f)) (q (w 0x1c6c3a083fd02fa 0x1e1a2facaa70e8e 0x3a45d54aa787fa 0x2a404b86749757) (w 0x16560be8594975f 0x2ec607180e90d11 0x2ece1f883f30d71 0x1ce25dac0db0d25))) (q (q (w 0x2ede33886b50132 0x2ebc33780990e41 0x5f404b867c9773 0x1cac56e871e9777) (w 0x2ef6007801295bb 0x3c008800b0b49 0x444904bbf8f2a 0x2ad655a85269243)) (q (w 0x2f06398817d0f61 0x26822afc3f90abd 0x2a413f4bc38a56 0x85c3028b0c978b) (w 0x2f1e2be82e88c0b 0xbaa2afc3090abd 0x8fc1404bc9827a 0xa9401981c29797))))) (q (q (q (q (w 0xe1455841c38546 0xc2419c87aa9563 0x1eea5e6c36f06da 0x14b43164bcf8a3e) (w 0x14b44bb462d8a3e 0x14cc29887be92ef 0x2f4e542869897a3 0x2f5e1dc8bd58eea)) (q (w 0x2f6633e813d0d85 0x2d9e16a852d16cd 0x146a2cfc59f0799 0x250c1b94bdb8a5a) (w 0x166413d49438eea 0x274616789d097bb 0x3dc54aca950265 0x11e25f0c6bb17bf))) (q (q (w 0x93415b4be3869a 0x70c0ad818297cb 0x2e8c1208ab7002e 0x60a5f3c59b0b1e) (w 0x144c2524be9802e 0x3cc2b74beb8a0e 0x1df45af8a8e97db 0x2fc62fc846697df)) (q (w 0x24125f9c3471059 0x16843bf4bf58a5a 0x1c443b84bf78efa 0x4e40748b270d32) (w 0x2f2417582a70cea 0x1fac29385a70a9a 0x6bc163852d0eea 0x3641ee869897f3)))) (q (q (q (w 0x164329813f11ee 0x1aec5fc88551062 0x2fc45e148f7835e 0x89429f4bc388fa) (w 0x23dc39c4bf98452 0x2fee032882491ef 0x2ff6246834308ed 0x82c25980650345)) (q (w 0xd1c4188977041a 0x12ca4a1cbfd1286 0x83410580210346 0x250e4a1885512ee) (w 0x11ec32982210c59 0x20c41a3847700b2 0x250c3bd8bf510aa 0xb1c27a88c311d2))) (q (q (w 0x2f9a316c4b70ef2 0xcc2a085750af6 0xa9400b809f1287 0x166c13d8ba30546) (w 0x11da4bbc2410b1e 0xa921a2c48d068a 0x166c3f58ba3024a 0x904163852d0b1e)) (q (w 0xd1c41841258efa 0xb1c5fb4be790aa 0x18a45e486750782 0x1b7c3a789770b4e) (w 0x1df435d82c70a5a 0x2f9c31549778e42 0x23f423a847908f6 0x18ae3bc82c70a5a)))))) (q (q (q (q (q (w 0x18b4315841d12ed 0x2894379462b83f2 0x18b62888775138a 0xe44380834917f5) (w 0x10dc56384cf15f6 0x1dfc316877b08fa 0x1ddc22e82c70a5a 0x18b642a883109da)) (q (w 0x19d44bbc13917a5 0x2b1e2d38bc905d6 0x14b43ba862d0fd6 0x18ac27a86bb058e) (w 0x1dd40928ac68c57 0x1c8435d82c70a5a 0x49639c88f70c56 0x4f433a877512ed))) (q (q (w 0x1cc00b89428c57 0x2e8c55b82a50546 0xbac2d3858f0b36 0x169c28f462d8482) (w 0x250e033812491ef 0x23a428d847b13b9 0xbac2d48871096e 0x25de39c82c70a5a)) (q (w 0x10dc3ef80550ca5 0x16b445489770ef6 0x1ce4163852d05d6 0x23a44a1875d0eee) (w 0x1a622d6c4b7024a 0x51c0a2867517da 0x18402d8653104a 0x4942d6894380aa)))) (q (q (q (w 0x1dd451c45ad89ea 0x1fac03389570a02 0xb1c29682eb0b4e 0x2fba4bbc9430e72) (w 0x22cc43882a308be 0xbac2d385a90b36 0x14b436f874f0c5a 0x237c3be8241058e)) (q (w 0x7e44a188e50a22 0x1c842d68977083a 0x255a092c1250e72 0x16b63f5845f80ce) (w 0x232a316c1730415 0x1dc246fc2c70a5a 0x237e46f80e907ba 0x232a4a1c0a50a69))) (q (q (w 0x1aea465c69901b2 0x49411b88cb11be 0x1ce435d82c70a5a 0x2a7a465c6bb0c56) (w 0x237e030813300b6 0x237c0438ac904ad 0x1e02092c8cb024a 0x232e092825787d2)) (q (w 0x237e09288490f01 0x1dda4bbc53113a9 0x840d14ac789ea 0x169c2ac81268347) (w 0x1a6416280d905ce 0x95e35d820d04ae 0x9fc173c1af0c59 0x15744198547054e))))) (q (q (q (q (w 0xb1406c81270ab6 0x2ee412b88cb0d32 0x494390873911be 0xe6c26f41278d76) (w 0x137e2b6853c84af 0x20c22adc17304f5 0x113c259462d87b6 0xb141f4869891bf)) (q (w 0x1aec315812695f7 0x2f262d882ea824f 0xa8a5e9c0d30265 0x1672173cab705ce) (w 0x1540934bf58482 0xbac2d685a697ef 0xf6c5fb8653028a 0xb1409381250f02))) (q (q (w 0x49e39c88cb0d32 0x16b62d3859b1239 0x49c298863d0efd 0x49609287810eea) (w 0x1112093c17d11c9 0x232e2128429064a 0x213a5fbc2170a3d 0x213e0be82c70a5a)) (q (w 0x83410b83a10ef5 0x6e42a143a18eea 0xa8c0bd80730bce 0x2adc5d1891d07fe) (w 0x1d3c3be8bef0482 0x166c4598ac70dbe 0x213c28f85a70b1e 0xb1c3bf845d0742)))) (q (q (q (w 0x1c8409287070f02 0x15f428f4ac78e72 0x12c445386348afb 0x1dec2be820d114f) (w 0x1e043ba817d102a 0x169a2bec7790376 0x12c240ac51f163e 0x85c3bd8a310c6a)) (q (w 0x15f43bb8815041a 0x1c843ba8ac70ef2 0x1ce409287810e0e 0xa8c12088e68afb) (w 0x18d60fe857f1066 0x23941d0884f0f01 0x18d21d0c5030e42 0x6b425a4635858e))) (q (q (w 0x25041e0836506ce 0x85c10a877b0ca6 0x18d20d6c775041a 0x1de40dd81ad024e) (w 0x1c842be85030742 0x1ce43c081250e0e 0x6b643d827a824f 0x1de21d0c17504f5)) (q (w 0x27c4a1457d8376 0x20560dd890a8c6b 0x2932427c4010851 0x8fc4688543168e) (w 0x21ee1f38940847f 0x130a473cad90ef5 0xffc12bc4bf04ae 0x14f42a2856b0c2a))))))) (q (q (q (q (q (q (w 0x10d421b88e69217 0x641008427041a 0xffc26a84be884f 0x12c2473c5e502ba) (w 0x85c3bd89438916 0x109c13f4ac7841a 0x1f742c785e9047e 0x2f1c2d381b90362)) (q (w 0x1d3c3bc8ac705d2 0x5f429886df0ee6 0x24c09986ba847f 0x9fc17580d30246) (w 0x20cc2a385a7054e 0x23e42bf85810fba 0x5f4298823f0376 0x6b4563857c847f))) (q (q (w 0x90411f41ad9572 0x2bec0be8531035a 0x49c3bf8537047f 0x1ce439081250e0e) (w 0x150447388c2884f 0xa8c03981b90362 0x166c459827d054a 0x2b1c17485a70b1e)) (q (w 0x1b7c3b9874f0ef2 0x6b40ba817b047e 0x1f3425941ad8a62 0x83410b877b0a6f) (w 0xa8c2cd85a705d2 0x1dd421381ad0376 0x1dfc11f87770a62 0x1c840928707024e)))) (q (q (q (w 0x2ee435d41258e72 0x1ce457d8124835b 0x2245814125824e 0x1dd431e423f899a) (w 0x14fa092c125024e 0x8b429f412788a2 0xff4261422d845e 0x2c940ed820a884f)) (q (w 0x12222bec18503b7 0x1124259457f86ba 0x1f3649183ea8b03 0x11aa3eec5871019) (w 0x23e61fe899f123e 0x1514465c5f11195 0x16a443885a09573 0x14b427c877d05d6))) (q (q (w 0x1dfc39c8781058e 0x7ac56b4ac7824a 0x1dda56bc04308ea 0x13cc5634ad989fa) (w 0x2bec1754ac7824a 0x14c43f585a70a62 0x2c0e56387390efe 0x49258fc4530601)) (q (w 0x20c2581cb0309e6 0xf6c22fcb0308be 0x14944774bc7958e 0x245456b4bef8376) (w 0x12c41068bef0ef2 0x2bec0928bc70e0e 0x2b5e39c8ac71606 0x11d40b584e7102d))))) (q (q (q (q (w 0x2fbc3bc89150086 0x2bec56b877b042e 0x2b1c092873909f2 0x139e5e387071606) (w 0x2fba40bc0570ca5 0xcb416284b3041a 0x27341f4883f0d32 0x1dd424584950ef2)) (q (w 0x181456c4ad792ae 0x117c3838ad70ef6 0x149456381250e72 0x139c23d877f1606) (w 0xbba22fcac707b6 0x13cc22f44e78b62 0x26b4475445f824a 0x18160928739058e))) (q (q (w 0x23ae0a183bf0ce9 0xf741ec86990602 0x18143bf4ac78eea 0x18163c0812509e6) (w 0xfa441f88eb0d31 0x181622f87750c0a 0x194c5a781450d31 0x18c01c8057104a)) (q (w 0x18ac35d8277016e 0x205a05bcac712ae 0x255c05b8675028e 0x181431586bb158e) (w 0x1aaa05bc45f024a 0x23c222fc6a709a2 0x73c5104605870a 0x23ae501827c902f)))) (q (q (q (w 0x26ce15b89b30579 0x3c2510c9ed0f7d 0x1cb2078c53b0aaa 0xeb2563ca7508a2) (w 0x187a56bc2f105ea 0xb5a434c0a910d2 0xb5434b42d78b46 0x2b6618488fa8b47)) (q (w 0x238257dc38512dd 0x8bc25948e18fd6 0x274333445188a2 0x4b2581c39d1772) (w 0x85c3e74bc78132 0x254e007895297df 0x2fee008800f0229 0x21b2520ca4108e5))) (q (q (w 0x1e84490486d82fa 0x1a9416a87c09243 0x2ffe01c811497fb 0x300635280db0f15) (w 0x300e37c89530579 0x16160be85850b95 0x30163af80e30d2d 0x301e209840f0a09)) (q (w 0x30263b880a90e45 0x452605c54b1519 0x2ef2606c0070012 0x3425dec00b0022) (w 0x85c4ea4c0f8122 0x114c25949d58a62 0xa02609c22f1823 0x14cc5f748cd919a)))))) (q (q (q (q (q (w 0x2d160be8b4497df 0x2af260ac3090851 0x1da260bc2dd05b2 0x14fa60cc76708fa) (w 0x442f14c1b85b2 0x177a60ec00f0016 0x307e007800b0022 0x308612083850985)) (q (w 0x3ae07580ed0a81 0xe1453581230795 0x308e0f5895281db 0x1d22612c17d167d) (w 0x309e3a087450fc2 0x1ed25cdcb9b0d8d 0x1b32614c7450376 0x1b92615c74b1016))) (q (q (w 0x3e008800f0016 0x1eb260fc79d183d 0x1e140074c2d8612 0x2ef632b8bbc801f) (w 0x290a60ccc190edd 0x122c0214c2f868e 0x30ae61587908087 0x30c63a580e90f21)) (q (w 0x1efc3e0897f0f79 0x1a3e3478aee9867 0x1cea61ac44b0965 0x143a61bc69301b6) (w 0x30e63de87b516fa 0x29c260ec69f1839 0x24142ef4c3b820e 0x2cea61ec5a50bfe)))) (q (q (q (w 0x19c0eb4b3b86c2 0x4c60988b9083af 0x172a581c2771605 0x9b458045cb87ea) (w 0x2b6e1f88ada9603 0x2daa3efc5330fbd 0x14bc5854b6b8106 0x2dbe0b58b6e9617)) (q (w 0x78251ac14d1469 0x41459741e1829a 0x2e461fa8bc6965f 0x23425e3c3ef1799) (w 0xfe43f448d1829e 0x1f9e1fc87e6979b 0x28ba076c3ef01d9 0x20409843ef8a66))) (q (q (w 0x28be17e8b268263 0x229a58ec3f11639 0xf456148a79692 0x2fc05d8154964f) (w 0x1efc61c87ac987f 0x31061cb83529873 0x310e3df8b7d0a11 0x30fc622c1570579)) (q (w 0x4cc538801f164e 0x7bc4a94c47821a 0xf7e0b783de9893 0x1b0a593c00d164d) (w 0x2644ce4b9f973e 0x313607186aa9897 0x9a61348b4d0515 0x2d36319897f16a5))))) (q (q (q (q (w 0x1a9209bc1371519 0x264a546c6c7026a 0xc243c34c4f87b2 0x314e1d58a6b18a3) (w 0x172a2ebc5d70785 0x25542eb4c5586fa 0x2b5e56b874e8baf 0x2d5a017c92b005d)) (q (w 0x38c3c3492b83ea 0x180c48b4c578d42 0x61443b46039616 0x316612881569617) (w 0x2d62533c00514cd 0x12c25a6c633169a 0x2d346194b419682 0x2c865908b40969b))) (q (q (w 0x2efa546ca8d0d01 0x307c5ba8507086e 0x316e01b8a3496b3 0x317616580d90549) (w 0x16e637487530b71 0x317e5d88bab0d79 0x2d5a630c1851649 0x85c0fe4c6382aa)) (q (w 0x2ec597828a98cb 0x16c2ef4b2f84a2 0x13fc05b4b2f965e 0x31a61708bde98cf) (w 0xae415b825102a9 0x41407b85e298d7 0xfae01583ea98db 0xaf25f1c1d317c5)))) (q (q (q (w 0xaf2637c1d104a2 0x342638c15702aa 0x4242ff48e391c6 0x1242ff4c73820a) (w 0x53c0a884c298eb 0x9a6462826898ef 0x3112213c385084d 0xc02622cc6f03a2)) (q (w 0x8a463049c99392 0xbfc1b1893c98c3 0x31be4e6837305f6 0x31e611481850415) (w 0x1ae2375c6eb18d5 0x2d8263dc6c5163a 0x14944644c7d87fa 0x1b141fb87789193))) (q (q (w 0x1af41fc875e98ff 0x10f42854bb39766 0x6e40d8854102ba 0x9142cd87d5054e) (w 0x23242d385ab047a 0xb1429282151546 0x1844b0423d828a 0x1dac3b28697047a)) (q (w 0x1d843a687370db6 0x5405b83f50eda 0x3e4027895f09e6 0x4cc27e84f901a6) (w 0x8f627c8c47017e 0x8f2122c26d0515 0x11f4301423d80c6 0x85c3168b8110a6)))))))) (q (q (q (q (q (q (q (w 0x227c1fb86c70d86 0x221c27e8c7f09e6 0x8f43164603847a 0x2a6431085069193) (w 0x23244298b5f08fa 0x1ddc3bd83fd086e 0x9dc292860311da 0x13e463f84f3113e)) (q (w 0x180e11e888709fa 0x1bcc310c32f14c5 0x222c301882d0c5a 0x215427e89c509e6) (w 0x8f442a8065047a 0x8f611e885517e6 0xfe636083f90ec5 0x29ba301c13d0ce5))) (q (q (w 0x225c537488785aa 0x8f244bc7150e32 0x18c4ab423d89fe 0x1b0a11ec23d1062) (w 0x1b32464c78707e6 0x1e124afc79107e6 0x20fa4b0c6c107e6 0xfc41944a6f85f6)) (q (w 0x13fc11e432995ca 0x1b9e02e86e6847b 0x2a663c583f30d8d 0x180430c8beb05d1) (w 0x17be2f785e90b62 0x2a8e3bb83f70d85 0x311e3bd83f70d8d 0x1fcc30c839f0a9d)))) (q (q (q (w 0x1b244518b81122e 0x17a44da439f87ee 0x28241b986290606 0x1f54283454f87fa) (w 0x153c19a898f0bee 0xe7c3be8b5f07fa 0x227c21b862d10a6 0x21542928c7f09e6)) (q (w 0xe7e6238aa309f2 0x23f41cf862d1489 0xe7e42a883109f2 0xf5a2a7c00d1585) (w 0xfcc36245e9872e 0xf6c24f45f78f12 0x1e341f986c89587 0xe7e27f839e87e7))) (q (q (w 0xff4456868d0fe5 0x1a363d0879916e6 0x1fce3bf83f50ed9 0x134423e886b0a29) (w 0x17fc30b85a50b92 0x21ae292883b0bbe 0x17a2456cc3b073d 0x22b4435810b0692)) (q (w 0xf6c522839f047a 0x21ae27f84f911fa 0x256c085803d0bd1 0x13e411e88ad12b7) (w 0x13cc27f886b073e 0x22b602e839e90d7 0x20945388105016d 0xe7c45680cb047a))))) (q (q (q (q (w 0x255a1cfc4ff10d6 0xe7e435839f09fe 0x1c0449b8be71449 0x21ae41889c51116) (w 0x2722316c39f0c5a 0x105c53148ad876a 0x105c37946ef8dde 0xedc45646f3939e)) (q (w 0x24f41b286f2944b 0x18b2379cc6f062a 0x1884377462d89fe 0x13cc310c701068e) (w 0x2722377c3db073e 0x7441184a458c92 0xe7c2798a4497cf 0x273a522c6ef10b2))) (q (q (w 0x31bc164831f05f6 0x25345a783ec863f 0x13cc18f89b71496 0x23f4316839f047a) (w 0xc7e3778a4509f2 0xe7e20b84190959 0x13fc18f462d944a 0x8f461d895a863f)) (q (w 0xc7c42a895709f2 0xc7e16a885a847b 0x1dba377c2890579 0x8f24adc79107e2) (w 0xfc434d423d89fe 0xfdc35a43f18d2e 0x13f411e47398e72 0xd061a0893e847b)))) (q (q (q (w 0x8f41fb89030d65 0x1ea434687a49207 0x13ec1a087950f3a 0x1acc1fb87208d1b) (w 0xfdc3644a25847a 0xfdc48186c8948b 0x1ce611e81250e72 0x214c5af84d11489)) (q (w 0x153e1a4854e9207 0xdca1a1c343127d 0x6b2522c3430762 0xfe449f41ad9606) (w 0xe7c59843f987b2 0xed43d283009903 0x1a341b94c83876e 0x13ec47e89f50762))) (q (q (w 0xf641ed83b71902 0x186c50443f987f2 0x1e843d2879916b2 0x5a40b6879d0f52) (w 0x13dc1fc461b82de 0x1a641fb868887f3 0x14221fbc3f907ba 0x8dc2ad468d8a4a)) (q (w 0x1ce421a82bd0866 0x1f5423481af0a0e 0x18a431785990be6 0x311c23e85150c62) (w 0x31fc518833507aa 0xc5c4b983730806 0x149444f85011206 0xf6c4298a25047a)))))) (q (q (q (q (q (w 0xf64445830110aa 0x222c1ec894107f2 0x28c4310450787f2 0x21aa28ac32b12e6) (w 0x13d41fc885507b6 0xb54303455b8a0e 0x24bc30486230b62 0x156c62385251326)) (q (w 0x222c1ed885307b2 0x13d4551889f07ee 0x141c27683f90a0e 0x20f41b08a5c87ef) (w 0x2ecc41883f98de6 0x20fa283c3f712c2 0x2ecc2838c6f062a 0xfdc41884fb12c2))) (q (q (w 0x134455d8a08862b 0x2982283c4370a4a 0x141c4af883f07ca 0x17dc4b08bb31062) (w 0x226c18a8a9907ee 0x20c427d88c907e6 0x281c49f431587ee 0x20c420489611766)) (q (w 0x22344f943f387ee 0xed41fb8961107e 0x20c418a83f30812 0x1494463431587ee) (w 0x20c427b831487e7 0xfdc41884f107ee 0x1a8444387b2862b 0xca418f43f78f5e)))) (q (q (q (w 0x5f413d431f92b6 0x1d2c0868a948653 0xc5415f889105aa 0x156e0a286408a0f) (w 0x216a18fc143063d 0x2dcc34f82d50286 0xf741ed89370f52 0x18241ec8c8309ee)) (q (w 0x13dc18f45f38772 0x20fc49f83e707e2 0x18242f9894f12a2 0x8ec13d431f8772) (w 0x256449b895687e3 0x256449b431f863e 0x181e1fa876e8bef 0x18860a181470c85))) (q (q (w 0xca639683290f59 0x2b9c5be882f0f6d 0xfca22fc45f09a2 0x1a8c350847d086e) (w 0x117c45d82d517fa 0xec61d88c6e87e7 0xfca22fc0570629 0xfce304845f0c42)) (q (w 0x1ecc38c81430fad 0x18241f986ab0f82 0xfe44fe831500ce 0x13dc18f83b909f6) (w 0x152610c854887e7 0x117c38b86610282 0x27f43df80670d52 0x1ee41dc83f90c12))))) (q (q (q (q (w 0xc7c18a83f30f8e 0x29741cf861a87e7 0xc7c29283f305fe 0x19c18a43f389ee) (w 0x186e41f83f287f3 0x1c340be860b0a15 0x1e741fe843707f2 0x1e8452e862d0f2a)) (q (w 0xbfc3d287270f32 0x149427b83f30c36 0x19921f9c31f047a 0x51c34043f98ab6) (w 0x2cf4321455b8cba 0xc7a305cae70cc6 0x24b432b461b948a 0x24bc31185b108be))) (q (q (w 0x19ec60f84fb0f2a 0x5a40b687a5073e 0xfcc1dc861b02de 0x58463143f3863e) (w 0xfce2f983f28c37 0xc54416805d1049 0xc541e18873111a 0x8f40928859063e)) (q (w 0x24dc2f9c3f30196 0x18b654f81328c47 0xf541a484cd00c6 0x105427a870107a2) (w 0x16f2318c3150836 0x1e6431887a116e6 0x14941cf89f50f3a 0x1ea43d282ff082a)))) (q (q (q (w 0xfcc1e1831f1086 0xc7e31185f3078a 0xfce18f83b512ad 0x23ba2dec3b5063d) (w 0xaf40d78215028e 0x4cc54a8083057e 0x15c4b481050ca6 0x18c02e8067129a)) (q (w 0xefc2de812512d6 0xc7c18a823d0a4a 0x14621f9c3f30196 0x17ce3e08bfd16fa) (w 0x1e0230dc1590c35 0xfd434b46078c0e 0x11042dc46238d32 0x258c4978485090e))) (q (q (w 0x146c285847b13ba 0x16a42d588710faa 0x262c20984db09ba 0x13d4304814310b6) (w 0xc7c1908525077e 0xfcc1ee86230fe6 0xf7431185070b7a 0x12161f985bd0c0e)) (q (w 0xfd63be83f50ed5 0x168431787d50d19 0xfcc1ee862305aa 0xfd42de87f309a2) (w 0xf6c2de8607090a 0xca438943f587e6 0xfde49783f68653 0xfcc18f83db0a29))))))) (q (q (q (q (q (q (w 0x29f2242c5bd07ea 0x1f5454f8509099e 0x188417785ab0266 0xf5403180570f92) (w 0x25cc033834907a2 0x8f4292832b0e02 0x16f41fa831f062a 0xfcc1ee84f5090a)) (q (w 0xf4618f83bf0c12 0x217c5e080670e2d 0xf7435481430a0e 0x13d41f983f5062a) (w 0x8f43988685013a 0xefc1e885bd0efe 0xf461f9831f07b6 0x1f5421983f70be5))) (q (q (w 0x16a42d5817310e2 0x182c44b82ef1162 0x15c20186210f92 0xcbc195897300ce) (w 0xfcc18f83150a4a 0xf741e8848507ea 0x25d438b43f787e6 0x50c3a4810d00ce)) (q (w 0x1efc354809d0526 0xfdc3bf87310f86 0x16f41fa8315047a 0xfcc1ee83d1090a) (w 0xf6c1f942938c12 0xf441df829287a3 0x22bc38d4293863e 0x11a218fc72b0d22)))) (q (q (q (w 0x7ac5f343d188fa 0x12c423a84ad0352 0xfd61cf8a5887e7 0x1de43bd8b870f01) (w 0x13bc4dc43f78d32 0x15244b8446990b2 0x20e43bc88bd088e 0xc5403389690c7a)) (q (w 0x223422f86530282 0x1a641e08609077a 0x32c42c895710f6 0x17da065c293076e) (w 0x50614983bd076e 0x4cc2fa82e316d5 0x195c31f821908fa 0x5b43cc87a90dce))) (q (q (w 0x1e7419a83d502de 0x24dc031805700ce 0x13b427783f5117a 0xf6c1ec83dd0282) (w 0xedc18a823d0196 0x255a065c293077a 0xa4c1de83b708d2 0x13bc5d0423d8196)) (q (w 0xef4065823d0282 0x177a065c293076e 0x28ca0a0c1050212 0x1e74180423d89da) (w 0xc5617b89d88527 0x1a4a1fac62107f1 0x1faa1fcc6710286 0x14a43e044478196))))) (q (q (q (q (w 0x31343c8445f8a5e 0xd3e1b0834e88d3 0x1efa242c0cb13d5 0x190a243c5290a56) (w 0xf2a283c13f0272 0x199a28ac0cb01d2 0x32c5004525828e 0x16ae0698b1c8a93)) (q (w 0x1a6a2dcc0cb0fc9 0x1a6a2dec6770286 0x19922f9c6bd0272 0x5f42c145f5827a) (w 0xd9449e45838196 0x181e0bc827e8bef 0x182649988371639 0x1f1a305caff0d8d))) (q (q (w 0x4e42fa462388be 0x18be19c898e8beb 0x1f7a318c0cb1219 0x4fc328463f886e) (w 0x14c43b6468d8d72 0x1bce298878e8dcf 0x19522c0c22b0b01 0x85c174470d828a)) (q (w 0x1c5e4da86c28e27 0x1f3a38ccbb10549 0x14c43e347398196 0x12432047cf8a5a) (w 0x1f7e0a181450cd6 0x19942f180490c41 0x50c34447df8fbe 0x13c1fa47e58cce)))) (q (q (q (w 0x1f923efcaa90fbe 0x168c3b747e58bea 0x1fae09c86aa8b47 0x1e42243c4870c45) (w 0x25bc35c46238a5a 0x25bc36247f38d2e 0xf243f983390d46 0x5f432547f38196)) (q (w 0x71c37c482f8cb2 0x20c615c82b7049e 0x3fc07d815513ed 0x20e640788ce906f) (w 0x20f607f80fb02b1 0x210e07f80fb0db9 0x552429c52d10ad 0xafc5554855839e))) (q (q (w 0x21e242bc2eb041a 0x1b0a42cc36506c2 0x1cb242dc17d1776 0x18e242fc7ad02fa) (w 0x218c09646398196 0x32c4bb48638196 0x1a240a2864490d7 0x215e42b82ee9117)) (q (w 0x1b1244bc0cb1301 0x141c445489b9632 0x222e572876c8a0f 0x4b2094c0cb0251) (w 0x32c1d2412d8196 0x4ae065812a874b 0xf32097c0cb025d 0x32c1e543cd8196)))))) (q (q (q (q (q (w 0xf2606583c88797 0xeb21d5c0cb0755 0x32c1d343ad8196 0xf3e06583ce874f) (w 0xdba1b6c0cb06d9 0x32c1b5436f8196 0xdc6065837086d7 0x1fa240ec0cb1039)) (q (w 0x32c2d747e98196 0x227e065897e8b5f 0x200a457c0cb1339 0x32c2d948038196) (w 0x22c606589e88b67 0x1fb23fac0cb0fe9 0x32c29347ed8196 0x231e065899e8a4f))) (q (q (w 0x26823f1c0cb0fc5 0x32c43348c98196 0xaa606582a890cf 0x1bd2477c0cb1349) (w 0x32c18e46f58196 0x240e06589e0863b 0x1fe2368c0cb0da1 0x32c51b47f98196)) (q (w 0x1fee06587fa921b 0x2b72496c0cb1475 0x32c4d7492f8196 0x253e0658bac929b) (w 0x16724a8c0cb1359 0x32c2cf459d8196 0x255e0658bc28b3f 0x23e240ac0cb1029)))) (q (q (q (w 0x32c55a48f98196 0x21b6065886c92b3 0x16da2c2c0cb0b09 0x32c4ea45b78196) (w 0x171606585c492b7 0x2fd24afc0cb17dd 0x32c5a649618196 0x2416065890492c7)) (q (w 0x314a4b4c0cb1865 0x32c61e496b8196 0x25c60658c4a92df 0x2b5a319c0cb0c65) (w 0x32c47049758196 0x32e06589a891c3 0x1f8a4bbc2511525 0x16e44cc497f9816))) (q (q (w 0xd8c4e549818a5a 0x1f124cec4b1117a 0x143452a499f8a5a 0x1e8431e49a19282) (w 0x174c1d5499f933e 0x2ee40d686b2934b 0x26a62968780835b 0x2d2c3d985d10749)) (q (w 0x1ea629687a88ba3 0x167a4d6c4ed133d 0x21941d6459f81c6 0x26e60108194935f) (w 0x1de20d1c1a30415 0x2ed24e5c339178e 0x300a3e8c1290fa2 0xb5435349d597f6))))) (q (q (q (q (w 0x36409549d98f8a 0x27a624b8a8a93c3 0x27ae09980f30b91 0xba24f9c049009e) (w 0x6e42a0815d0582 0x7fc0ba817b0362 0x28062d885870402 0x13c512c0490b91)) (q (w 0x2bc0598a24946f 0x2cc05785c8944b 0x28ee069812e815f 0x4bc522c5630a4d) (w 0x29660d7847694ab 0x4244dd4a5d866a 0x29863d088409377 0x111c2d8862907dd))) (q (q (w 0x29f629682c70a4e 0x514545ca850d4d 0x27ca549c65f0f42 0x16c417449f3944a) (w 0x1c5410b8a258a4e 0x1a9c16a852d00aa 0x29843e28a9313e6 0x1b2409c8a8a93e7)) (q (w 0x169a4f9c7a113e6 0x8345124a8b888e 0xb541b284b11527 0x1ef454286a71326) (w 0x29843e2852d13e6 0x21c446349f38f42 0x2a660068b5094c3 0x1b22551c2bf1449)))) (q (q (q (w 0x51c32f813d00aa 0x1ef255ac9f30d06 0x2ad438a8217114e 0x6bc1594ab5841a) (w 0x211451b808303fe 0x147c15f874701ee 0x23242d3884d05d2 0x197c0a186a7088e)) (q (w 0x1a0c09e86c9028e 0x1f12159c52d13e6 0x50c35382b307d2 0xc72159c9f30d06) (w 0x2ad41598a3780aa 0x4f436481470cbe 0xaa2159c9f30d06 0xafc39c4ab58376))) (q (q (w 0x2b5e2a38bc49577 0xcac4b94add8aba 0x94404082bc92e7 0x2676608899c95cb) (w 0x2bfe087808506a5 0x2c6623a848f111d 0xf3a59ec385112d 0x2c4c3654b4b870a)) (q (w 0x2d461fe87b8969b 0x1f3c42987a91341 0x268427788bc9343 0x26863e783bd076e) (w 0x17441fe84730f75 0xe143d988fd086a 0xd9431186cf095a 0xef44d684b7126e)))))))))) (q (q (q (q (q (q (w 0x1f3c4a083b71352 0x22344d088530f52 0x14b43d487cf077a 0x188e1b083508ba3) (w 0x13343d4c5310f85 0xa4a3e7c37f070a 0xea44e642938a66 0xc0436789b68753)) (q (w 0x26e410545538aa6 0x2686409847490a7 0x2d2a4d4c2410e89 0xef45e849b9866a) (w 0x2dce1ed85d096b3 0x2d725d0c5310f71 0x2dcc3244bad8a62 0x17425b9c5d116b2))) (q (q (w 0x2dce1cf8b73107e 0xf6c1cf8649107d 0xa4c17e863c8c93 0x17441f28b7317a2) (w 0x2ece1c583ce96e7 0x2e82244c5fb0911 0x267c3d445fb9282 0x14c44a087b08f53)) (q (w 0x133448a8af4933f 0x1a1404e873095eb 0x78c1534bb58a62 0x17641e441e383d2) (w 0xce43e983850b9a 0x267c44183db0de6 0x2dcc37385d1127e 0x5b45d641e99742)))) (q (q (q (w 0x1cc2153c16f02d2 0x166413f85cd8a62 0x5cc5da8a6b0baa 0xf6c21986f309fa) (w 0x100c197832b1106 0x7a4180893f1326 0x174415383e514b6 0x267e4a081e98f52)) (q (w 0x1e541e4887f0fa5 0x1e143678339070a 0x10643b187750f32 0x2dcc2e883db133e) (w 0xf940f483b70f52 0x105c41f46cf8ba2 0xef42e886cf1036 0x14c43d841e983d2))) (q (q (w 0x1b3e27a81e88a63 0x13ac2ea8a1f0f9d 0x13e42e68bb50756 0x12b2275c8830de6) (w 0x14c418484eb0a3a 0x220c19c86cf080e 0x287419786f30bf6 0xf6c1f28851077e)) (q (w 0x26b437382a7107e 0x2dcc2e881e9096e 0x2d641f2829283d3 0x23920f4c5d103d2) (w 0x111c4874293870a 0xf2e1c283ca854f 0xeb2275c1e90fd1 0x7a42234531870a))))) (q (q (q (q (w 0x17460f484848b9b 0x74442b45fb857e 0xc1e18384228d9f 0xe9a373c0410c45) (w 0x174c3f146f38132 0x129e11084a68f2b 0x17643d4c1e9118d 0x1f4e30687a88f9f)) (q (w 0x200a441c1e90fc5 0x267e120890f83d2 0x4b250fc13d12f9 0xeb25acc099027a) (w 0x166429343ad8ba6 0x2e86530851696e7 0xff45d6c1e91219 0x2eee2e98882976b))) (q (q (w 0xa9a5e1c1390d2d 0x272c1b64bc7842e 0x130626088c69397 0x1ce25e8c3851409) (w 0x20ac4644be783d2 0x2fd60f484e697df 0x14fa5fec12b0d75 0x82c199842b13fe)) (q (w 0x2f82215c1d117f2 0x18ac35d49ff8c56 0x13c02488248c57 0x2dc09c86bb10e6) (w 0x8b416c89fe97c3 0x19d2116c0b7114e 0x1a644ffc14317c2 0x2a8c5b5422d845a)))) (q (q (q (w 0x1c1c0278217104a 0x1dec02a8049108a 0x1a6405b81e9045a 0x2524464422d93fe) (w 0x8b6116862a9293 0x51c0a28bd70ce9 0x20a2116c22d0ca6 0x220a013c0270172)) (q (w 0x306a05cc1290a96 0x1dd4542462b85ba 0x27fe106886a9053 0x8ce0b3816b0465) (w 0x2e82551c5f91191 0x12125d0c47d0a56 0x7cc5b14bd7857e 0x40564be183ea))) (q (q (w 0x85c43640018006 0x1c1c390800383d2 0x21b60f4886c815b 0x1c1c116895b11c9) (w 0x8b415340ad815a 0x302e045825a9807 0x922608c533178d 0x9841244c1b80ea)) (q (w 0x210402a81ac9867 0x194c31c854704fe 0x8b42d382ef0442 0x1c8405681e90eea) (w 0x6b261ec1e9088e 0x9fc4148093108a 0x149c4c585990d32 0x30f43c084470b4e)))))) (q (q (q (q (w 0x494390822d03d2 0x8b415f82ea987b 0x2bba623c1e90b4e 0x4b2625c16b09ca) (w 0x8b402a86bb035a 0x7a43f1854b015a 0x128441483f6989b 0xfde314845d189a)) (q (w 0x8b41fb87db0ca5 0x1f6a1fbc5a703d2 0x1f6e0f485a7045a 0x24b2414c0550159) (w 0x20a435d81ad11d6 0x212433a81250e42 0x20a60d688028ceb 0x19d416b805504c2))) (q (q (w 0xbac10f821d1092 0x14443ed8653054e 0x152c2cc8c4707ee 0x1b7c3b987e30a4e) (w 0x49414c8721045a 0x111c2d381e9015a 0xafc5f343f783d2 0x12844098b988ceb)) (q (w 0x1de40b981d10416 0x4940568c3d07ee 0x20940328af08fb7 0x148453c8a8907aa) (w 0x74423a84791202 0x49405687db1026 0x82a3edc3f70ef2 0x30f40b981d113fe)))) (q (q (q (w 0xfdc3bc87db0efe 0x2b6092822d015a 0x148a1fbc22d10d5 0x24223edc2db04e6) (w 0x1dd429b484983a2 0xfdc10680ad0ef6 0x24b64f6846691d7 0x169c2fc8857035e)) (q (w 0x1ddc1fe84471192 0x7a41fb820d11d6 0x21243bc877d045a 0xfde09280ad0ef6) (w 0x11ec5888127095d 0x215c0d781c708ce 0x111c2d38125045a 0x1dec0f488c90bf2))) (q (q (w 0x8341774127815a 0xff422385a7024e 0x7a43bc822d0eee 0x21241fb877f09de) (w 0x2b43bd81250efa 0xfde20e88e4824f 0x1ff2257c22d13fd 0x12cc21a87fd888e)) (q (w 0x23ae5af84af1093 0x2b43bd83f70a52 0x1dea1fbc1270f02 0x1e0429480ad1092) (w 0x424c127095e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,10256777031044749778955),(1,62129319632943),(2,14794586003383372562438),(5,1026919682631073927),(7,981883686357368922),(8,1026919682631073939),(9,657604719695413264),(19,824251650810216583),(23,792725903595675788),(33,76473450479738993033724076),(86,117659958911062),(87,8928940288138948984946),(91,14362820694),(92,17594266632214),(101,4722776342873476685846),(106,123615100178952994481725446),(117,122407096840672632358789126),(118,104584701487575831710801951),(120,1825580289944514897476308764278790),(128,707150362641645626),(137,837756402579759239),(146,117660227911766),(147,76473487332688146468298838),(148,1288047087694594070),(149,157232310509594),(150,157232310509590),(151,157232243359766),(152,10403110942),(155,1288079523287638033),(160,8855279415932480438384),(169,91819019944070),(170,94018043199622),(171,98416089710726),(172,124804368777350),(174,14905419600110310195234),(175,92918531571846),(176,95117554827398),(177,99515601338502),(184,194621209362531),(193,10847144907794660253702),(201,1035923583082487942),(202,1035927981128999046),(207,101716571013289),(209,8597218666330316988586),(210,9335169527061300076717),(214,963870386419859479),(217,8486529212283071176838),(223,13355924648406880313355),(224,10994520702001000833034),(225,777516413555760094553181634604),(226,10994736881380184383498),(228,8892118868581690892434),(235,113811198722078),(236,1053937981860438154),(237,8633913992795529773222),(240,247606446115881703097323814922),(241,1414190210337841178),(244,129),(265,13577348635934796931113),(278,14362001441),(281,131953543487662),(284,11585118260682304167978),(286,9187325328253854843050),(287,1099011914909237403),(290,6973693518111768363158),(291,11289668611578937106450),(292,2312442300355490579888528234397714),(299,921139219441970303187357696050),(300,1089973376620331187),(301,1089971177462849682),(302,1089973376486105234),(306,15532680960609123450900),(308,467997858884264306003884032134),(313,134702725243050),(329,540495184048906323),(330,1441222252657115153),(339,8590327840),(340,576493191252230170),(345,16241279009),(356,1049465171377447046),(363,2515266397298923014271456770277404),(371,6369444191570174390306302847279154),(380,14647165200672710262850),(386,16617195862012035674647215093927985158),(387,13208337187768711700553),(392,126458200121478),(393,12027736550504451858438),(394,32040297801453765893636102),(398,1425454),(399,6369256027706776000641441565368346),(404,93700606493217123155705906),(409,1040428282691272873),(415,12175328519691929477130),(416,1026941125993816267),(417,1058471271187734731),(418,1085496717511073962),(423,128657491869899),(425,8634062630277010899082),(437,1504246261309063238),(438,183623811194954),(439,183623811194950),(440,183623744045126),(454,12470404365078758055954),(455,986406529451647123),(463,1974501),(464,1396146124410445865),(466,188022327492678),(467,188022327492630),(468,76473192207308664249901260),(469,188022327394326),(470,1932092074401251350),(472,74962293200719308109045967),(484,190221619183690),(485,1558308699096408090),(486,190221619118106),(487,1558295504352788506),(488,13356005721448724906026),(489,117661905412242),(495,139102919393461),(501,9335079408334005215369),(503,63144820480378256494269469948987801634),(504,1396179110094872614),(505,8892393622247847714960),(506,85772108693537),(507,73148535500378294627721302),(508,837755302798901281),(511,194620672491619),(512,194621209395299),(513,16242262243),(515,15705358563),(516,1859799),(517,16645005501),(531,111829881547431942942285874),(533,4888642616122358569327925799542870),(545,13282160193960348811304),(546,13282196226605859799080),(547,3383424),(552,136905372278929),(554,1117024664621465800),(555,1117024664621465768),(556,1117020816129196200),(557,136355549880488),(559,138554572284025),(564,9298140883638609731611),(566,238047958712342),(568,8670992143371883397274),(578,8590426144),(579,138555110064257),(580,14315231909132372639788),(584,1139539913509298381),(585,1139539913509036205),(588,1135039063399416012),(589,1080994218401956012),(590,138554371817644),(591,1135039063399170220),(595,13577380161132188794897),(596,4722875446807511826464),(599,117659623432278),(608,576524531696025650),(623,10884029392041627942946),(627,238052857741344),(628,138554908754100),(629,2147737622),(643,86871888756769),(647,13651113095330943262770),(650,1558295504352665631),(655,175930249535536),(658,711652306223087633),(659,3539072),(664,12618090910408099020822),(666,14351864145614343323654),(667,1139543212379898032),(668,14499438098204019736582),(669,14647012050793696149510),(670,14315123789751604543522),(671,963869287847886934),(672,14942159955973048975366),(673,15089733908562725388294),(674,15089887040847405711394),(675,3449143),(676,68723436552224),(677,3514655),(678,3547451),(679,8929210537655454359691),(680,3318039),(681,75264524664632914107613391),(684,3383583),(685,1080947483117223969),(687,31133049944370581350899738),(688,100065826799670),(689,3547423),(690,3318049),(691,14499591230488700059682),(692,14794739135668052885538),(693,3187043),(694,3186983),(695,87421510426771),(696,3186987),(699,3318099),(702,70729023460506727251017897),(703,13429788193594314154028),(704,1085494517279613073),(705,576517380843626538),(706,31133049948876931300982831),(707,3547439),(708,3186995),(710,711649014735487006),(711,3383607),(713,129207784546474),(714,3837386676579804241942),(716,3547447),(717,3383611),(718,576493741612089370),(719,3357640720776872411165),(720,1711436585998639164),(721,1135020366264647741),(722,1035908187906162790),(725,1558330690402738255),(726,11843327642267988451354),(727,576487142730227734),(728,3547457),(729,576508584750628889),(730,2028448957264014187361744988487686),(731,576493741612023834),(732,2842752),(733,15052993570294320398402),(734,981870490875019297),(737,3383631),(738,247725469443809305),(739,3514703),(740,1089951383434608754),(741,1504258906229702735),(742,413),(743,3449175),(744,491552),(745,3514711),(747,9150639022733872717976),(748,3416411),(749,3514715),(751,1080944184179867760),(752,1058466323049701515),(753,702641815480746012),(756,8929210537655118545042),(757,3449191),(758,851278747542053002),(759,108505815239912319534039088),(761,981871590655082529),(762,85772107784223),(763,9150670554529273585864),(764,3481963),(765,1548320),(767,1116972981198831736),(769,927825091356794911),(770,111830250545370408986271794),(771,1396172513025007638),(772,37783101309053013278031898),(773,8855491084563197567006),(774,3416435),(775,3449203),(779,1053922586415644778),(781,9298240006262598221958),(782,1711438235534458909),(783,10551929453568162258970),(784,85771570913305),(785,119860593516682),(786,1090000867430719627),(787,576508585757302815),(789,7896057746692873887830),(790,806231754809622662),(791,109412398870107956041179215),(792,68723436568618),(793,8590925928),(794,117570471175457090184601610),(795,13893214406),(796,3440768),(797,1396163716932059167),(798,16980582628),(799,13577348635934461648913),(803,16175136973),(804,16980517071),(821,684627416971264024),(822,120410617364619),(826,12683968544),(838,927828394321231905),(839,9335151511563211866289),(855,129758144512205),(856,2535600817311215543840439949131810),(871,11806974655902627397664),(872,1558295504352665629),(874,819735405792378934),(876,837749804301860922),(878,927821796849270862),(880,14315123807345938333762),(882,981864992377716826),(883,119860593516699),(885,6936818045462168944774),(887,842273747041992855),(889,1540278906819698713),(890,7708172398800220013494626989596701),(892,1026919683100868776),(894,1135006073687965820),(896,126458200187082),(898,6715331001493094449206),(900,166037731803183),(901,138555110105273),(902,981863889644036125),(903,1058448728716075162),(904,125359024046237),(905,1441222257086529583),(907,886434587192676242981432901662),(908,94906506713487256108621874),(924,70372771102752),(970,2809984),(980,416),(996,131953073455153),(997,2629919),(998,9335137998565105500317),(999,347),(1000,86445058993852977741291542),(1001,371),(1002,3449209),(1003,544997684231397408),(1004,4722911482203211169824),(1005,1139540460647653546),(1006,1950117466483327023),(1007,7932942212247070113825),(1008,13872528070710125273191),(1009,3506304),(1010,86871888822305),(1011,576504185160458266),(1012,70370891915286),(1013,1134992876326101023),(1014,68727597858920),(1015,16175169585),(1016,1540278906819895327),(1017,104580717400720314808885330),(1018,8590925940),(1019,3481959),(1020,4722884455657577693222),(1021,66528239034471),(1022,70376865300584),(1023,11142297321521979711530),(1024,175929444130848),(1025,70372435574806),(1026,1080949679992578107),(1027,96722109052218387995254816),(1028,8670739917045080899614),(1029,1288079525166710815),(1030,1360145915297792047),(1031,1094477525801844870),(1032,1441222253462421533),(1033,2040035),(1034,4722848401019082522671),(1035,846779546028187787),(1036,2629947),(1037,139104396075240),(1038,4722636725237714247702),(1039,1139513522008596634),(1040,118208171557017),(1041,963866538195730510),(1042,963850593868234838),(1043,9297875165763708354606),(1044,64684246675877803722203186),(1045,3481935),(1046,13893189767),(1047,8486322008206566809616),(1048,73450656103665879947215002),(1049,3416379),(1050,2580767),(1051,6899875013319594303622),(1052,73450877460084016599351430),(1053,1134987379708313724),(1054,1022419930287661190),(1055,16980410568),(1056,16980410521),(1057,7600900817820719300686),(1058,102815008792726),(1059,8855274911783164182555),(1060,599231291218958494494805098582),(1061,1085496717980573866),(1062,3481903),(1063,108211921663782136048042022),(1064,16980410583),(1065,8486322025807343861928),(1066,842269349062525062),(1067,11806758476523108302880),(1068,129206375112879),(1069,69519064483545852848431127),(1070,2629943),(1071,8855473083357954695207),(1072,2810167),(1073,247718872374042646),(1074,2810143),(1075,38690090862199362336251929),(1076,3209981194294905790490),(1077,8120565792),(1078,56628540211247),(1079,810742502202212376),(1080,3416445),(1081,102815008759955),(1082,842260551895662682),(1083,1058448728581857446),(1084,1062978718233223343),(1085,16711975069),(1086,120410952949907),(1087,2842967),(1088,1134993976173994014),(1089,428),(1090,9187528005075795230806),(1091,563016481592573981),(1092,7637843854910089724038),(1093,9298276038911934242894),(1094,15302484168),(1095,76171182131347188388020378),(1096,138548934582331),(1097,1035930179346415677),(1098,1089973374874959933),(1099,70374851756058),(1100,1135035759427665981),(1101,8634058098081557733406),(1102,13208413754460270542886),(1103,8389599347),(1104,8633787858466026315806),(1105,8929278060856559296542),(1106,8486340030308973068315),(1107,1974448),(1108,3481969),(1109,963870386017198226),(1110,9335169526511209054423),(1111,10551803340134145040406),(1112,38690238436154151035953181),(1113,3383667),(1114,132503567728809),(1115,846779546565034131),(1116,833263249520951440),(1117,68727261855776),(1118,1035945575932575944),(1119,1090000864007831664),(1120,1135037413930401964),(1121,7651246166),(1122,102816753819802),(1123,3408000),(1124,3473536),(1125,1010267275345448851108805279782),(1126,2029367053930761338902),(1127,8633918497494601515146),(1128,2028404386284037923462673126735878),(1129,2028404384168011861222355525255174),(1130,2170465435547780508135207559380998),(1131,837712415536955408),(1132,842260551895302160),(1133,9298275992726473170974),(1134,70730241089747271422206090),(1135,136905372541104),(1136,70371898556433),(1137,55616786497414924738887814),(1138,8053899350),(1139,549957784193497929607120731413282958934050),(1140,8053997654),(1141,76171255945338479960858710),(1142,7651115062),(1143,576478346570055702),(1144,13651153631026661179442),(1145,986391134678106271),(1146,1053941280395296874),(1147,226507784413232),(1148,4722884455657577725994),(1149,13208332681418425950255),(1150,16242229475),(1151,129207784136843),(1152,15772434571),(1153,576510785049026589),(1154,70376865276007),(1155,1693423836756582503),(1156,1139543212648317098),(1157,4125806661722910743014263376384913609589063714),(1158,576524531696156754),(1159,3691397142),(1160,16710811702),(1161,13651108582383788974135),(1162,1859767),(1163,1693419988130340967),(1164,116009148301459),(1165,163425616307353245215308726278),(1166,11585073225236054728730),(1167,3416427),(1168,1089970077414260850),(1169,132506990731465),(1170,16174129257),(1171,9298086821201158496334),(1172,1058466323049865370),(1173,76171182140359338062487722),(1174,13356528173640116355114),(1175,100953939941889617062133814),(1176,131951059410991),(1177,1711436585461702716),(1178,13577366650333239574576),(1179,15302615240),(1180,118211393175753),(1181,1080963428250878096),(1182,9150670557827942875336),(1183,15302582476),(1184,16711975116),(1185,139104396075184),(1186,846779546028318867),(1187,1693423837025083507),(1188,576520133112578090),(1189,233649442512938),(1190,70377133736044),(1191,10552519480646496944159),(1192,68727597850684),(1193,1026919682631098536),(1194,136353804820632),(1195,563012083009732650),(1196,576487143736950822),(1197,66528037167136),(1198,1094477526070542490),(1199,62126433886240),(1200,4722884429816101527578),(1201,76171477310785264599171193),(1202,120407194804371),(1203,71333338764784021524627473),(1204,1135043461781520496),(1205,103371644061172647355605014),(1206,8486186851289478258712),(1207,74962256289170577322721408),(1208,86441406101644783734988825),(1209,129207314800841),(1210,188030850195478),(1211,842273747645948042),(1212,1855551774073806877),(1213,120410617782426),(1214,10551929440923711389721),(1215,576510782230224925),(1216,4612167953620597465117),(1217,1135007165749575709),(1218,2028466290842674116885172300431366),(1219,14020102025498287628317),(1220,1441222257891606557),(1221,175930249314333),(1222,986391685037965471),(1223,13356005721448725102666),(1224,2028466291749516060052333485178886),(1225,15302492313),(1226,16174096433),(1227,1693529397925978144),(1228,12765628834200219279389),(1229,1135039612953886948),(1230,596757829582484924594895847593),(1231,63225878470678),(1232,136905037275306),(1233,576519582283071567),(1234,235851083202582),(1235,10671570967),(1236,8855274888140710928435),(1237,8412526042313250930856),(1238,16711164018),(1239,1292580927314640918),(1240,1053937981860438171),(1241,9298001285247925452954),(1242,13208413754460270772294),(1243,1058472370632253645),(1244,12766061192959392145434),(1245,1058448728715944075),(1246,8707921672962785788108),(1247,132506990280809),(1248,1053958323832209555),(1249,1441220608355901472),(1250,1035948325181448397),(1251,86441553801710807428620317),(1252,9335169526511209054408),(1253,100953940049993600305070159),(1254,1053962173465329862),(1255,1135039612953886924),(1256,15089999657227509891106),(1257,16617114724944771795730637837180223498),(1258,564566551271195428713596698780),(1259,4722929492200721350688),(1260,1135040157474242621),(1261,128654538801323),(1262,132506989830176),(1263,981886983818403975),(1264,1288061931168718877),(1265,2332724719933924086383570313297926),(1266,1441220607819079721),(1267,14315123789751940145186),(1268,139104395698349),(1269,73145878858448118838509682),(1271,4612231017207439818781),(1272,4612231017207439794193),(1273,133051175551009),(1274,76171182131347190535807180),(1275,792729753094414482),(1276,76473450479738995181469900),(1277,122407096840658888262115334),(1278,15302459549),(1280,71947061667895796344796043815711686674),(1281,103366642786331),(1282,576519582283087951),(1283,1085496717980852429),(1284,14020088512500852465771),(1285,1504250109599760391),(1286,1094504467595583690),(1287,1441222257891827744),(1288,222108463186019),(1289,1085496717980950733),(1290,13318999609771288756258),(1291,1089975025887764626),(1292,73146911988722182323912850),(1293,8929066404872709161106),(1294,139104396075209),(1295,1288077324264357913),(1296,1116989472665108589),(1297,1058449279075721355),(1298,8590426160),(1299,14905419600110645796898),(1300,132506721845357),(1301,11806479189566281744401),(1302,986403780672577695),(1303,1646745),(1304,1135039612953878729),(1305,8929070911221921120426),(1306,247605539200129040543652315146),(1307,10671497262),(1308,16711975131),(1309,157240564899862),(1310,4722884453457749270607),(1311,1139544862318100653),(1312,8707921674062834294984),(1313,8670987639222433071242),(1314,2351232),(1315,13651153627726985224245),(1316,129207784521867),(1317,129207784562827),(1318,13208413748962376736809),(1319,11437508310083813433366),(1320,1288077325875019807),(1321,1094495119531794579),(1322,70370824765462),(1323,129206509478086),(1324,129758144315435),(1325,1139543212648333516),(1326,129758143275051),(1327,86441553801713007995387935),(1328,3121280),(1329,1135039612953886923),(1330,1094477525197996179),(1331,1338782651207984607975840436797446),(1332,13208332681419164295238),(1333,1540294300586926102),(1334,1540294300586926150),(1335,16980410573),(1336,100615985512595),(1337,102816485294234),(1338,819754099772031030),(1339,1049465718582927530),(1340,1058449279075868826),(1341,563016481592795168),(1342,309521583996802971465259900962),(1343,6899902026121131114550),(1344,8670987648019868237962),(1345,1094478076094660755),(1346,15302107289),(1347,846779545692659851),(1348,103366643761299),(1349,2629760),(1350,8855148809893817745441),(1351,13651113095330338922551),(1352,1103514961828012178),(1353,11879317564),(1354,103366643671194),(1355,139104395583661),(1356,96768768565387),(1357,1135011021960085660),(1358,8043496572600890507354),(1359,98416425255046),(1360,8929066404873044705419),(1361,2973824),(1362,138554573168812),(1363,8486484121854260568154),(1364,118210050646163),(1365,846779546095444138),(1366,1058470171944542378),(1367,2089335797133173826439968242941962),(1368,111829918476942290041921591),(1369,129206173646957),(1370,4722848400468722704410),(1371,1396179110363324454),(1372,487304290122605574901487157182466651111458),(1373,103912439152672),(1374,810742502202261534),(1375,9335169527061367193780),(1376,846779546699489450),(1377,1080994217395323052),(1378,963870386017198219),(1379,75264229273503114548084790),(1380,99517547667602),(1381,986399381686542483),(1382,87421241958547),(1383,117661905641618),(1384,71032804599555056316268682),(1385,102816753819818),(1386,76473487157030168680571050),(1387,1896063275570085919),(1388,108202661326189092844003375),(1389,12322906976431257542726),(1390,1292580925502439455),(1391,118208171581587),(1392,96217938935824),(1393,986391685037899935),(1394,842273747041968275),(1395,9298248963432396005392),(1396,2028466291749516073564784185065478),(1397,1139547611231781052),(1398,8486321992267675230262),(1399,9335151511563211866284),(1400,71032730812578761746538634),(1401,1058470170803527855),(1402,74962403921718345767469234),(1403,1053962723153666195),(1404,138553096478876),(1405,12765664862997775114269),(1406,9003105586046356021395),(1407,70730241049204429214081162),(1408,1139542662825058485),(1409,711652309847171095),(1410,842269899086774417),(1411,8892141388779454971934),(1412,1085496717980590253),(1413,8670811988390934077609),(1414,13577348635934797389871),(1415,1121528814205739184),(1417,139104932315166),(1418,1139544862318485692),(1419,136899801301022),(1420,76170997623352613229904026),(1421,8929278100442668883998),(1422,1558304301049831450),(1423,1085495618603417769),(1424,623996742093032377855321178280),(1425,9298212923638247186507),(1426,96768768655499),(1427,1089991520709730443),(1428,127004197142558),(1429,136905372336297),(1430,842270998598574234),(1431,594267742928275589940359774320),(1432,15302615255),(1433,716156463526002742),(1434,1288072926284996634),(1435,1080994218401956011),(1436,15235178663),(1437,15705137307),(1438,576523980329639962),(1439,13208386729564038815782),(1440,623996742093032377854448730280),(1441,1049465170437791912),(1442,108202698242195238399959087),(1443,224308023345251),(1444,16175112368),(1445,12765664862997775466522),(1446,139098825097246),(1447,100615985537171),(1448,9150638968851158327395),(1449,9298276032309361516649),(1450,100615985512601),(1451,9298240006267967209642),(1452,157236001497113),(1453,9150639029324163661929),(1454,1116991675178483832),(1455,9298249001915302977622),(1456,13355924648408021327914),(1457,1058449279075877039),(1458,8043492070650799120522),(1459,4612208486017445126173),(1460,927828395059970182),(1461,103366643605651),(1462,13651113095330339184727),(1463,9335169527061702738093),(1464,15302582429),(1465,2547840),(1466,76171477310752275358351477),(1467,124806650757288),(1468,8412557571359201657000),(1469,8929151952371149840465),(1470,9298249016208954138736),(1471,9150404784419448447030),(1472,1135007722015465502),(1473,12618090910408098701337),(1474,500184299868763656465291255862),(1475,1711436585461702685),(1476,1094478076094898346),(1477,6936818042713054355603),(1478,16242204855),(1479,6457072074813548347422),(1480,10551929466762301792281),(1481,711651764051460126),(1482,626472622208523650349258932396),(1483,626472622208523650349258932401),(1485,8855148803289835233310),(1486,8080516174183870578843),(1487,8486430102296889712670),(1488,563013732679901244),(1489,1396179110363324438),(1490,8375664084311025746090),(1491,1139513522210095258),(1492,927840490828922958),(1493,981870484633411611),(1494,63779392733266),(1495,963853886832238615),(1496,711654509138894875),(1497,12765664862996902658067),(1498,522480785875066962),(1499,7896044219949998620695),(1500,963870386016215063),(1501,343),(1502,810742502202146832),(1503,1035926881885814886),(1504,9150620988537844391975),(1505,927827290380050463),(1506,1396163716931960863),(1507,70376327864352),(1508,238052857839648),(1509,11437247068317056942099),(1510,576504185160458262),(1511,11807051242930184871984),(1512,4722884455656772526159),(1513,10671538203),(1514,117658012532764),(1515,12684623904),(1516,1035914785915191329),(1517,208915598770236),(1518,238047958810662),(1519,103366643671197),(1520,1067482316853862573),(1521,1058470171944280203),(1522,846779546430816403),(1523,4026925088),(1524,10847144907794660253719),(1525,7627097173532180577970737516093488),(1526,87421711753363),(1527,2744448),(1528,1914089222441812010),(1529,129207314800775),(1530,29058531360),(1531,1441220607819079727),(1532,8892294512816187367510),(1533,564566551012904980684949651611),(1534,10552501467349311029274),(1535,981871590655615122),(1536,8855419025868774957083),(1537,117656334811184),(1538,8043708243427744768027),(1539,206716776947813),(1540,8043744286519219970071),(1541,1089987120515678387),(1542,981871590655615111),(1543,6789217056979600720008),(1544,7583686688),(1545,132504641413265),(1546,13208332681419566997542),(1547,6973711525362110013470),(1548,9298240005716868702286),(1549,2312442300355490579888528234397719),(1550,810742502202245148),(1551,1080962878159519856),(1552,111829881506892948957519927),(1553,1026919682966642856),(1554,108203104088588605979025455),(1555,931005871798895159291025457210),(1556,8855491099955487432747),(1557,86447494243346119557873696),(1558,8855473044873370263623),(1559,71032730817082911062605962),(1560,9298140900131283918875),(1561,2312442301262406305528384630046738),(1562,132506654736553),(1563,8043618171433854951451),(1564,7505115550093248009750285254524978),(1565,120408805466259),(1567,824252750724522122),(1568,599233709255209296722970951818),(1569,113648325319814056638414960),(1570,71031291808897980798419078),(1572,1067478468093370536),(1573,9335174029561348718773),(1575,15302615193),(1576,8486484108109022879815),(1578,12322934004626561294353),(1579,8486484144393913065499),(1580,842273747645841542),(1581,247610677356250354299502420008),(1582,11585118260681968443421),(1583,981871590654828571),(1584,1085468127255666827),(1586,1360149213027319846),(1587,12483747926),(1588,139100771573917),(1589,6936818045460759527558),(1590,6899798441129537486876),(1591,74962293200719308108980422),(1592,842257802512646278),(1593,9150427321111833264248),(1594,9150301213174770221176),(1595,203417369329699),(1596,1085468127255675049),(1597,104580717400720310446309402),(1598,109412029908202684592807978)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x214a4f6c20d1805 0x27fe056877b1656 0x150435d833d1045 0x9e4121815d025a) (w 0x12fc00d81790906 0x108c12f842508ce 0x158c3fb85f90c1e 0x232431c84350a7e)) (q (w 0x2cac1fe88f90a4e 0x7440e387790966 0x7a44f689ff035e 0x8b43a786df0ee6) (w 0x1dec092877d0e42 0x1ddc0938781015a 0x1b7e424877f07ee 0xff446485f91259))) (q (q (w 0x27fc0d781d10ef2 0x1ddc056877b024a 0x1e04268877f03d2 0x212610682a69047) (w 0xfdc36f81e91046 0x49e3be822d024e 0x22ea1fbc4af0efd 0x2d7c1fb8aab057e)) (q (w 0x13bc3bf822d0f02 0x49c20181d111fa 0x122c3ed43f7824a 0x23f421581d107ee) (w 0x1dec09281270806 0x112c40d4127815a 0x1f6c56a853f07ef 0x100c245812511fa)))) (q (q (q (w 0x1f62215c0ad0ef6 0x12c4256820d086a 0x14fc272877f0897 0x148c26781e9045a) (w 0x12be056877b0916 0xfde47e83f70805 0x49429f82db095d 0x2b43bd83f7095f)) (q (w 0x100c092842b039a 0x10ae4f684b287ef 0x2b43bd88eb0efd 0x23f427781e907ee) (w 0x7340d484ae87ef 0x49448489431036 0x1b7e1fb80ad0ef6 0x22123eccb5f0ff9))) (q (q (w 0x10d43ec877f0b06 0x49c38380ad0e42 0x2b43bd81af0856 0x113c18047db8dbe) (w 0x1dd421a87d90efe 0x12ca227c0ad0ef6 0x8b422787fd9092 0x164c056877b0dbe)) (q (w 0xc02227c3f70fb6 0x125461287770892 0x27b425984b1086a 0x2b43bd87750e42) (w 0x23243fb87790efa 0x1b7e0938707089e 0x1f6461288850efd 0x1df40568721086a))))) (q (q (q (q (w 0x49c46487f70e0e 0x113c3bc86df0ffa 0x7a4056877b045a 0x20c41e98af4824f) (w 0xf4e57e8167049e 0x1dc2227c3391291 0x1943ae844f07b6 0x2aac0d781cf104a)) (q (w 0x122c3bc83d317f2 0x1dd42918afd08f6 0x147425843d383d2 0x49c1e984e317f2) (w 0x13b4056877b024a 0x29406a43d3824e 0x17ea06ac12b025a 0xf4e1e984e3845a))) (q (q (w 0x12ca225c22d0895 0x114c3fe451d841a 0x1dfc22584950602 0x1dd411684cf09c2) (w 0x7a409380ad0ef6 0xc04229842a892b 0x2f5c29183650eea 0x8b4056877b03d2)) (q (w 0xad2215c53f092a 0x12bc5d384539362 0x10ac0b3824f05b6 0xf4e1e98125024e) (w 0x9ea215c453056d 0x1dfa229c23716e6 0x28fc57584cf0896 0x1dec1e982df092e)))) (q (q (q (w 0x7a40928127015a 0x8b4545898a815b 0x49e056878103d2 0x2ee43f443d397aa) (w 0x1a62225c1e9045a 0x49415b80f7024e 0x211434c412789c6 0x24c22385a71316)) (q (w 0x1aec09382371006 0x7a4390822d0896 0xf4c09280ad0f02 0x496522812a815b) (w 0x149a093c0f70571 0x41403543d383d2 0x1b2a225ca9913ee 0xb644d544959102))) (q (q (w 0xce41e744af85ba 0x1c7c39584e1870a 0x138436444e38e46 0x1a6635c86bd0d8a) (w 0x17742cc80a91745 0x1b7e530851a8bbb 0x201a1d8c4fb0761 0x18644cb470783d2)) (q (w 0x100c21947218b4e 0xb142db477789ea 0x88439c477d81c6 0xb145f3478183d2) (w 0x8343edc1450fb3 0x1c6c02a864b0d22 0x18402d86d5020a 0x244451e872e8ffb)))))) (q (q (q (q (q (w 0x2144280480789da 0x229c39648238e4e 0x12dc4768c551103 0x1ca43f185c71046) (w 0x297439548238e3e 0x2c741e685b708f6 0x208c39982cb0a36 0x111c2ed8629100e)) (q (w 0x34c38f87290fc6 0xe1436848078e46 0x16e4368c7230e5e 0x201c27a84fb015a) (w 0x41c38d87fd03d2 0x1b543488067020a 0x154325806100b6 0x1b4443f8a6a8b73))) (q (q (w 0x1f8a368c3c50e5e 0x1b423fec309134a 0x1c7c3fe872909ea 0x254439746d183d2) (w 0xb2c3fe872909ea 0x1b4439183db0e66 0x1cc409980930e3e 0x171c49746d183d2)) (q (w 0x113c23d87e312ce 0x8143958af70e46 0x1c6c15e870f035e 0x19c38f81e90da2) (w 0x2a7c02a864b0d22 0x16e409980bd015a 0x1b46030805b0daa 0xc24403cbbb0755)))) (q (q (q (w 0x13bc43fc7291047 0x24c05e80ad0da2 0x1b54033871f0266 0x16e62dc806100b6) (w 0xd4a368cb390415 0x254439848858722 0x152245dc7271282 0xb1c45d48eb8442)) (q (w 0x16e41f4873307ce 0x21fe27a887e9177 0x2f405688bb0e5e 0x4cc03086d50126) (w 0x1c6c033871f00b6 0x21fe43f80ac9177 0x29aa476c1e90c71 0x18438249119776))) (q (q (w 0x29aa382c5b91176 0x21fc31c872f0b9e 0x24c05e8723015a 0xf7403081e90daa) (w 0x1c1407b805b0266 0x16e6033871f0b72 0x2532382c2c70dbd 0x122c43c487f89a2)) (q (w 0x24b609c88109177 0x12fc267868f1555 0x1ed431c83fd0c1e 0x23f4020847903d2) (w 0x2e242ef82370f7a 0x63c3d68a89056a 0x2432020c18d0dd6 0x1ef43c5838507fa))))) (q (q (q (q (w 0x133c0f4810f0ef6 0x2bbc2ef84ff09f2 0x7440e381cf0f6a 0x1bac0c787ad0082) (w 0xb7c60f4041831a 0x1060c2804105b6 0xff4046837f1219 0x1c3c0e787b50bbe)) (q (w 0x2432497c7ad057a 0xff43fc88ef0746 0x34c1578b570f6a 0x2cbc3638139125e) (w 0x1dec3df87bd16fa 0x7a427984f9122a 0xb6413884ff0d4a 0x1e745bc8c1f04da))) (q (q (w 0x1040c6818502e6 0x1e2a138c18f0f5a 0x7b40f88b9d12fe 0xb74352813903d2) (w 0x9c40c681410d8e 0x1b1c02a865c925f 0x25263528139028a 0x7b449782870579)) (q (w 0x63437541ed84e2 0xa1c15a427183da 0xad2497c1ed038e 0x2cf43de403f807e) (w 0x13cc27c877b090e 0x177c087878b09fe 0x1e744978b79007e 0x34c0f68041030a)))) (q (q (q (w 0x2aea01fc18d04e2 0x197437581e9027e 0x12c01c820d0d8e 0x1c01f820b00b6) (w 0x7c460f4041839e 0x7b6136820b033e 0x30e2136cac10515 0x18e45ca82718c1e)) (q (w 0x8dc43b820b0556 0x2e5c1388638890f 0x1da409f855e84e3 0x19406983350d8e) (w 0x74453c847900c2 0x157e47e87ad04e2 0x1b1c497c13f0e71 0x19742af82bf00c2))) (q (q (w 0x594243820d044e 0x11d41384487846e 0x71c10581f103e6 0x13fc3bd8487183e) (w 0x13e427e88fd09e6 0x177c1258237007e 0x1060f4804104a2 0x10414581ed04d9)) (q (w 0xb844a441ed807e 0x169c30c82eb1886 0x13e415f81e9088e 0x2c045ca426d89e6) (w 0x71c136896904e3 0xa2c27981ed03a2 0xfe01f84f90082 0x1dea020c13d0fd1))))))) (q (q (q (q (q (q (w 0xe42ef41ed89fe 0x2b9415e803f003e 0x4fc40e426d807e 0x16c32e81e90d8e) (w 0x82c4bb804b041a 0x24c15f826d050a 0xa2415a426d807e 0x102136c03f04da)) (q (w 0x2c4340804183d2 0x1b1c049801f0bbe 0x9b401f81cf187e 0x2c63e984be807f) (w 0x1a8a136caa308d5 0x302435e42858272 0x1b2a144ca6d0756 0xb5439c446b90d6))) (q (q (w 0x121e0f485610d22 0x121c0f4862708d5 0x157e0f482a6890f 0x2232243c3c1090d) (w 0x17cc3834561877e 0xa2415947078e76 0x7a43f184870ba6 0x4e44f742898772)) (q (w 0x13f414483f6890f 0x283452b83031482 0x313c2b0820d136e 0xd941dc83bf150a) (w 0x1eda144c0571326 0x1b143dc86a3090e 0x118443f43f78f76 0x3b41e486cb0d9a)))) (q (q (q (w 0x17cc4f9822d070a 0x17642e981ff0abe 0x149c46387e30b0e 0x1aca1fbc1e907ee) (w 0xb54512448789f2 0x26422b0c1e90d12 0x189c3f8817b064a 0x4e427c86910c66)) (q (w 0x301c0a587e30ba6 0x4e435486390faa 0x161c10081ff037a 0x1aa2313c1e90a4e) (w 0x189c142481d8272 0x15862b086cc8c4f 0x157c2f986270459 0xc741e083b90ac2))) (q (q (w 0x834420828907ee 0xf041dc8a85189e 0x15c18e899306b2 0xacc528428980b2) (w 0x1d121fbc72f0d92 0x28622b0c78b01d2 0xada313c9bb03aa 0x131627684c50816)) (q (w 0x12760fa85210939 0x205243fc1e904d9 0x904154481583d2 0xc6e18d84328553) (w 0x1f8a219c83518b9 0x8a419949498a56 0x21864308ba2929b 0x21765d1885d141d))))) (q (q (q (q (w 0x154a4b3c1e912b1 0x2914405448d891a 0xd2c0e984788aa7 0xd2e1a38a4883a7) (w 0x3408789c106a5 0x25a604b80ca9017 0x206e4a181a91035 0x2ffa093c2e1024d)) (q (w 0x4f42e24977810e 0x34419883008b8b 0x265e0ea8a869323 0x29422cac4370b29) (w 0x1be24d7c0a9135e 0x31e410589b1844a 0x109c3ae49c18496 0x1d7c3b587670eca))) (q (q (w 0x27be0f48bcc93db 0x14c249ac2171269 0x73c4e045318612 0x25ae4b5875e93e7) (w 0x2c24ffca611265 0x2c636486c31146 0x11d2451c2d50c85 0x1f5431c4a1983a2)) (q (w 0x29061be836e947f 0x291639b8a2d0ebd 0x26aa524c09d0755 0x10cc457457d8afa) (w 0x64e01081928867 0x1ae2457c1e91449 0x2f1c3de46038c06 0x295e0b58ad4944b)))) (q (q (q (w 0x126a52ecb1f0965 0x248224dcb3714ae 0x10646244a6185be 0x22260268888950f) (w 0x212a545c10918d9 0x4d44b8484b839a 0x25c62968a0e826b 0x251a507c2ff14dd)) (q (w 0x3457f49478a52 0x2216006888494df 0x8f254ccbe11431 0xe7c4cd423d89e6) (w 0x2a8e1cf893c9337 0x2ff22fbc2fb0bed 0x14b442e4ac1845a 0xec627883b090bb))) (q (q (w 0x222224cc49b0931 0x14cc254449b800e 0x22261148c348953 0x2faa313c00d0c4d) (w 0x117c4b14ad58a5e 0xbb60f482ec88bf 0x17da482c52f1209 0x14b438245f785fe)) (q (w 0x1c160e88b188a5b 0x230222fc50308bd 0x131426648c183ea 0xb7c16d8b76898b) (w 0xdbc628877092c7 0x2e7c44e436f9396 0x1aec36586c70d86 0x1af430286ca95cb)))))) (q (q (q (q (q (w 0x1e2c62a878695ff 0x3152588c7710caa 0x127c4de4b1997de 0x19dc04b8722893f) (w 0x2c7e0e58852937b 0x253e4a78c370255 0x2cbe004800d00d5 0x1e4259bc0db0d21)) (q (w 0x1f843654b239646 0x2ec42db4b398d86 0x1b1c110864496bf 0x1a4c16a874a96e7) (w 0x8a44d848919122 0x2e2618483a49363 0x2a1e2398a8708f1 0x2e32154c1e90551))) (q (q (w 0x30b43b44b8d896e 0x1ca405486c2972f 0x1ca404e867c9733 0xe9a5c4cb89074e) (w 0xb1438c4bc786fe 0x89c55e4bcd8d12 0xb843f24bd58446 0x2f861f487e497af)) (q (w 0x2fae5f086c11081 0x1b244a883c10d95 0x1c2a5fec6cd17f3 0x2dac03e80d10782) (w 0xb545fe8a8315fa 0x1b343608a850d12 0xa65ea8b050052 0x1b040148a8505c5)))) (q (q (q (w 0x20a2014cbeb02ca 0x8dc35983e7127e 0x3436082b718d6 0x243f280fb03d2) (w 0x5cc229870e8e17 0x14410586b3106e 0xa640fc88091616 0x2f5441b8b2c88a7)) (q (w 0x8dc16c8c17030e 0x1acc31c854704f6 0x7a460b8173030a 0x18644a38b28830f) (w 0x1b3427786cb088e 0x251e44f86c89053 0x1ff635d81ad0ff9 0x251e4a384f709f2))) (q (q (w 0xf74305844f0d79 0x1b0c4a386cb1656 0x6bc02c86b91052 0x114c36281870416) (w 0x1f9416c8c1717aa 0x61e5eb86cd03d2 0x61c40b870b171d 0x1b0c48286ca830f)) (q (w 0x1c2e48286c288a7 0x29e451180fb171d 0x61e0c387e49053 0x264c30488590d89) (w 0x1b04069810f0d7a 0x1b1c35c8b050d9a 0x29945fc460980b2 0x2c1436681c70c12))))) (q (q (q (q (w 0x7d415f84b1157a 0x18260c38abd05be 0x11ec25888790c15 0x188c46388710a36) (w 0x12c36083bf126e 0x7a402c86cd057e 0x18260c3860905b6 0x1b1c258847b0dbd)) (q (w 0x2d8c36282d513fe 0x1b7c42086cc8dbf 0x1a2430481e90d82 0x59c0144609830e) (w 0x27fc3624029830e 0x1b3416a86c703d2 0x12fc27788da8dbf 0x1b2447e88c70c1a))) (q (q (w 0xad41fd8237049e 0x7e436f880916ae 0x8ac42081e90532 0x1b7e3608bd50446) (w 0x1b7c4a3c2bf115d 0x61c3448609041a 0x2a245c746098052 0x344049827c8dbf)) (q (w 0x163431c80250a8e 0x92c12682670d66 0x27fe04881e9046e 0x7a422780590d71) (w 0x20a4366860b0d8a 0x1af43048029182e 0xad415b81af0206 0xa460b881713fe)))) (q (q (q (w 0x20da414c1870c12 0x264241bc22b00a2 0x2314022824d1726 0x20a441b811f056e) (w 0x205c0c386c10122 0x1160148609182e 0x47e55e8945171d 0xa460b8817008a)) (q (w 0x133c3fa40458c12 0x9d636581e904ea 0x200a414cc4b1602 0x99c35980d10126) (w 0x7a441482370496 0x1b7a414cc170122 0x20a414c81f91012 0x205c360822b07d6))) (q (q (w 0x9bc13a46df982e 0x2d8c625809104d6 0x229c5b1816b15de 0x205c08f8c170dbe) (w 0xa43048c17008a 0x2dcc39c4029830e 0x2464d68494808b 0x2e1a08fc2d512a1)) (q (w 0x1a2436284470c52 0x1b34363852b13fa 0x1b2a0c3c6c1107e 0x20fc36686c9023e) (w 0x1b044fe868909ea 0xe14433426b89de 0x1a2408f86cc84df 0x1b0441f86cb13fa)))))))) (q (q (q (q (q (q (q (w 0x1c0435c42758d92 0xedc44686bb147a 0x1b0c36089370d7a 0x7a413a86c904d6) (w 0x187224ac4ed04eb 0x18a4344893d08f6 0x12dc0488495088e 0x20fc366826b04ea)) (q (w 0x2a8a048c6c113fa 0x13dc13a449586ca 0x202453281d68c13 0x1b2a0ebc6b5063a) (w 0x9fa30ec89d09da 0x75c0be861d0746 0x34c5d884f90d66 0x22f419a83c9079a))) (q (q (w 0x176c4fe89370d7a 0x166413586c31292 0x14ac46487f70a4e 0x1b0441f86cd0d8e) (w 0x182435d82750122 0x121c0be861c83af 0x23243fb826b0d86 0x20fc36686c70a56)) (q (w 0x121e13a80910d82 0x1b7e36088590601 0x78c1e6803711a1 0x2ec45af8719130e) (w 0x60436f86b50596 0x13e4359861d02f2 0x75c5cf8487063a 0x1afc35b86090d76)))) (q (q (q (w 0x27f434489370d7a 0x9ac36189490bb6 0x149c2a684470c52 0x1b1c29588c90fee) (w 0x244360883f0d9a 0x246048818704ea 0x5e636081390d3d 0x16120c3c3e90a0d)) (q (w 0x7a450241d78432 0x8663e783c883c7 0x2322135c1e91679 0x7a4481427583d2) (w 0x16163fb8274890f 0x1a9c159820d0fb1 0x7c40f98aeb07d2 0x1d1c0b5823c8c13))) (q (q (w 0x7cc57581eb0c12 0xb14549460983e2 0x904260461d83d2 0x187434d8691070a) (w 0x148c26783db07d2 0x13cc0f481f103e6 0x7ac52b461d8c12 0x1b7e0f881f315d6)) (q (w 0x26843a08bb50e85 0x133c1c286df09de 0x7ac0f984f30a46 0x295c39d46df83e2) (w 0x182430e84f30dbe 0x7c40f98aeb03d6 0x8f405b460987b6 0x7c40f5816b0c12))))) (q (q (q (q (w 0xce41b6423d89e2 0xc241fe89b48c13 0xae44bb82b48c3b 0x188e01e86228dbf) (w 0x5a40b6839f0469 0x36c5d886928e33 0xfa434f883e9013 0x20a60488139102f)) (q (w 0x20265d588090e75 0x1a5a41bc8650de5 0x6ec3b34859858a 0x152c59a871e90cb) (w 0x231647787e30152 0x16da481c2150fb5 0xffc48649778376 0x27fe5f7836e935b))) (q (q (w 0x139a511c13f0ca9 0x7a4498865d027e 0x1160f480449527 0x2bae0f485090f1d) (w 0x1a82175c1e905d5 0x2bf635286a90ff6 0x1b2c36389170d85 0x18e43ea8afd0272)) (q (w 0x1b2c5cf871695fb 0x4e435247178d8e 0xdf42534b018d8e 0x1ed421387ac894f) (w 0x2c163bd87bd0f16 0xae459d84ff0e01 0x2c2e27e81ef05be 0x2c2c594c4f3157d)))) (q (q (q (w 0x692585c2df02d6 0x2c2e58581a589e6 0x2ca616f816b1651 0x29143ae8b3d0ed5) (w 0x1eac0bf89e28ebb 0x8043db87970dda 0x85c44b8b1d079a 0x161c1be837911b2)) (q (w 0x149c18e89ff0bb6 0x13fc06981e90fc6 0x1ef459e878a91b3 0x82c3ae88d90ef6) (w 0x7a408a84ff050e 0xad4544834f0532 0xae208ac2b901a6 0x2a241cc81150072))) (q (q (w 0x2c2c59481f303de 0xb7c1f483db034a 0x1dc430e8786822b 0x13020d2c78f0f12) (w 0x7be1c28b3d1406 0x20fa08ac4fd0229 0x2dbc24b823d161e 0x13e416f816d022a)) (q (w 0x50c4208684822b 0x28c5e5423d8f4a 0xd6c1af8464850f 0x4f44c98640869f) (w 0xc021afc6450cae 0x111c47b439991be 0x1d0c1fe87408983 0x1dc6576872a8ebb)))))) (q (q (q (q (q (w 0xc7246cc1bb0ffd 0x25cc18048f78416 0x278e2f8844492e7 0x2b62501c1e917dd) (w 0x160c31c84630bd6 0x29161848bef06e2 0x1c3a576c57b0389 0x34c0924b0b901e)) (q (w 0x122c35789f8961f 0xcc18685b48d5f 0xc8c1c5838316c2 0xff458e8371069e) (w 0x20ac19c8609140a 0x1f8c2ed88c90bf2 0x197409f86c68b6b 0x190432b8a8493f3))) (q (q (w 0x141c594c13d027e 0xe142ee8514965b 0x17762688ab08a2b 0x1eca558c0990195) (w 0xacc1534b3b88fa 0x2d7e1ee8506967b 0x10925b7c0630abe 0x11940fd847b137e)) (q (w 0xff4416833511f2 0x24c410a865f0cb2 0x17e43fb8b6f041a 0x19418e84fd1192) (w 0x139a47cc4f903d2 0x1b1409f89bf842a 0x7a429388f90cb6 0x2fcc032831d00c6)))) (q (q (q (w 0xb5435048f980a6 0x11bc5694b6f8f66 0xd5442583f30016 0x1c17d831906e6) (w 0x13e447e88f91686 0x2b4e27e81ab082e 0x6ac56984f308ad 0x2a4c36341ab89fa)) (q (w 0x6bc23a847b094a 0x18c2c3860103fe 0x1f244e68527088e 0x19417d8319063a) (w 0x23f40f484f308aa 0x1dca18cc43509f2 0x10343c1879f16da 0x8c63744558826))) (q (q (w 0x23e427e831909e6 0x1984302866288af 0x2bfc36646058caa 0xa2c52e8b788ee7) (w 0xfcc00f80210956 0xc644258a07082e 0x13f447e88f90356 0x1af20d5c45709f2)) (q (w 0x236c59c43199446 0x198c21b8ad487e7 0xfcc09f86610cb2 0x1b045ac867a87e7) (w 0xfca148c29110f6 0x27e42838291030e 0x8b415982e900c6 0x152c2d886010c32))))) (q (q (q (q (w 0x1f8c2938447054e 0x13f427c81e91262 0xa46032831c830f 0x8b44704187830e) (w 0x7a4032831d0ca6 0x1964213865a87e7 0x105c09f8b1a882f 0x115e18c83850986)) (q (w 0x1b0c35e84270d89 0x7a422b84e68f07 0x149c3e483f300c6 0x7a403288c70c1a) (w 0xfce27c88f909fa 0x1f241f982b309cd 0x13e40f480650a4e 0x7c010828a87e7))) (q (q (w 0xfce0c383f3046e 0x62e145818b0325 0x18c20c884117ad 0xab439c8475111e) (w 0x1c0f482bf0bda 0x34c5a541938f92 0x1c2423c82b9066a 0xc7411682b30632)) (q (w 0x161c3f185db0f92 0xfcc0c981e90a4e 0x13e427e88fd00ca 0x149c3e484e711f2) (w 0x64e031806503d2 0x1940c9801f0315 0x1b220c3c4fd030e 0x34c560812b0ee6)))) (q (q (q (w 0x152c30682bf0572 0x7a43f188c70e72 0x14941af418b89f2 0x62c2838a851652) (w 0x11bc145823700c6 0xd54279819d1036 0x7cc1b188b90462 0x12cc38c84ad041a)) (q (w 0x23e4003801f105a 0x61e03281870356 0xa9a0c5c4170ca9 0x2e0c36541938f92) (w 0x1dfc3e1878f0d0a 0x1a1409e86ca833b 0x61e02981868357 0x1b1c2b08a1f0d01))) (q (q (w 0x8c62e983a683e7 0x1a1c3668c3112f9 0x1b3455886868633 0xa3460743558f22) (w 0xa2c27c825c86bf 0x71c112820a84bb 0x13f40d943f3831a 0x13fc0bc87e50012)) (q (w 0x115e09c85e28367 0x141c0d98053009a 0xd9e1b389928367 0x2c341bc81770d61) (w 0x1a9418485cb113a 0x283449e86a115fa 0x1fdc45486950d16 0x282c18241779192))))))) (q (q (q (q (q (q (w 0x2c7419c80e706e2 0xacc0bb86a30fe6 0x171c2e985db01da 0x1a740bc81e91106) (w 0x20741df86970d16 0x22720bbc7e50782 0x1e5453543058612 0xacc34f8c4f0d36)) (q (w 0x241427a86a089cf 0x1a242fa83c1103a 0x6cc34880a909ce 0x1a5c34485f50a66) (w 0x1c3c54d8a7889cf 0x17b60b3893a8a4b 0x27442dd84db0fe9 0x10fc22385a705d2))) (q (q (w 0x12962238601094a 0x128e17484a30a2d 0x136e05d80bf0bc5 0x28fc268852f0a11) (w 0x11d22fac6a90a5e 0x2a645ab46b19256 0x3d407985fe8e13 0x1dce110865a8e33)) (q (w 0x26142f284d71359 0x135e19d83390a82 0x1bb23cac4f10159 0x1e7e0a6815116c2) (w 0x14b23e4c4fb016d 0x14b63a487b908fa 0x28123f9c09317a5 0x6c0c1481b8702)))) (q (q (q (w 0x1c260e887088037 0x184364813f0fcd 0x194028876b0cbe 0x275a3f3c7c50a56) (w 0xb54364847b0272 0x56435381090c4a 0x1f1429587e7107a 0x74415c8a8901a6)) (q (w 0x189608285c88a57 0x1726030805b0b91 0xa9a353c34b185d 0x7a447047e78422) (w 0x2276159855e905b 0x227445cc20d114d 0x7a438a8a25113b 0xa2445347158566))) (q (q (w 0x23bc03b83ce918f 0x23863f185db01ca 0x1c52057c0af13d5 0x14cc15348f980aa) (w 0x197c3de892b8442 0x1cba47cc8f90566 0xfa444a493b89fa 0x169c15987150d9e)) (q (w 0x13bc3e1852f088e 0xf8c3c6493d8f7a 0x29e43a3889514be 0x23a4397861f01a6) (w 0x158c48387c309e6 0x7a422385270c32 0x1ef415f82b30e2a 0x24f43d788f90d92))))) (q (q (q (q (w 0x18402d80ae87c7 0x8a425940af8e2a 0x18245bd88be91f3 0x1f8c22785c708f6) (w 0x12123b5c76b0f6e 0xacc5e448bf8566 0x26b616385d0920f 0x2c224ebc7470f8a)) (q (w 0x20d44f049eb8862 0xb6c530483598ba 0x282e0f485b6940f 0x28360e3811514ad) (w 0x1ebc27987e10f85 0x133c31c87d509fa 0x4b23f0c4a115de 0x28343f0872f012e))) (q (q (w 0x1a0c44a80550d92 0x152c32f884107d2 0xf8c15387e30442 0x14cc25087150f42) (w 0x28409742a7857e 0x1b3c4b88746825f 0x230a1f1c2b30e2a 0xccc2574533883a)) (q (w 0x1f8615989d68cbf 0x149c3e1852f120d 0x13bc3de87c30a5e 0x1f863f0852f927a) (w 0x22fe15f81e9117d 0x22fc5b1820d0a55 0x1ef43f0852f0e12 0x1724364452b8e2a)))) (q (q (q (w 0x2a24069823710d2 0x7441598a79056a 0x184312452f8e2a 0x34c30f86c900b6) (w 0x82a312c2b30e2a 0x29cc49089b113d6 0x169c2ac86250e1e 0x281c3e281e907c6)) (q (w 0x13f44a6872f0a5e 0x14cc38a87a103a2 0xf9452d43e38a56 0x1896453852a8a5f) (w 0x83429785490f89 0x14ac15987a10c4a 0x200a1f1c3e30e8e 0x7a44778485053a))) (q (q (w 0x4841fb85328a57 0x13f40f485270ac6 0x21cc057889487ef 0x9fc242809d0d06) (w 0x5cc2e485270b32 0x7a429987150566 0x1e32057c3f70d92 0x19c0d7876b15ee)) (q (w 0x2bc10585c900aa 0x1b240f483e30e2a 0x2cf2057c93b07ee 0x2be0f480af041a) (w 0x1e8441f89fd13b1 0xfde25581a287c7 0x1f0a255c2b30e41 0x1ebc3d08941120a)))))) (q (q (q (q (q (w 0x22545e4452f815e 0x14ce0f485270566 0x7a415982a70909 0x111c25587c2854f) (w 0x18f415387bd03d2 0x28643db42a78f42 0x18a41f189330a66 0x111c17d83e706ca)) (q (w 0x1c5444e87bd0a5e 0x1f140f480af11fa 0x7a431940af854e 0xace498880c854f) (w 0xf8e29385870405 0x2e82255c2cb12a1 0x20fc343452789a2 0x19ec1da87fb09a2))) (q (q (w 0x2bc1db86850d02 0x14be27d867d09ee 0x14bc1db84fb1159 0x14a43fa452f8cf6) (w 0xedc29786850d0e 0x14ce27b80ae8a53 0x14bc343852909a2 0x2b6a294c3b70d0a)) (q (w 0x884320452f97de 0x18961fe862e8b93 0x2c72317ca1d0785 0x199407186838f9e) (w 0xf6c33f867707d2 0x1a0433985290c5e 0xb9a364c67b0c7a 0xb9e12085990a9a)))) (q (q (q (w 0x55238ac4f5015d 0x19aa397c0f501e6 0xb944ac474781e6 0x13b405745b78b6e) (w 0x2adc0fd82a28ed7 0x274396478d8482 0xf6c1d447a18d02 0x90c11d88d48753)) (q (w 0x1ede04b85288f5f 0x116622c832d18dd 0x2eba3dec0a90159 0xd8c1b947b78f6e) (w 0x75e1be81d686c7 0x31cc365881d12fd 0x43c3c780fb0d52 0x1f0e0f4805f0bfe))) (q (q (w 0x7a40828b0f0d95 0x3ec08286cb103a 0x17c03285fe8f8b 0x19c09686ca8fc3) (w 0x19c3f486ca8ff7 0x16641e9480383d2 0x83455d8a88912b 0x1942ff820b027e)) (q (w 0x198403386cb00be 0x1a1244ec1e900b2 0x2a404b877f0772 0x4ec0688684915b) (w 0xa042cb854b0ff6 0x8dc54f807f115a 0x19c365819f057a 0x6840b980590cc2))))) (q (q (q (q (w 0x17c03285ff0f8a 0x4ee44e81850e62 0x13ec40180a90efd 0xb743658853103a) (w 0x2d74398806703e2 0x2a2415e8a7304a2 0x4ee3f0813b0f8a 0x12123e2c92f0cc1)) (q (w 0xae415f81e9027e 0x12c330805b0d96 0x1ee44d1878e890b 0x83410547e183d2) (w 0x13ac05488e88ff7 0x257439886cb096e 0x4fc02886609007 0x203c03086cb1006))) (q (q (w 0x1f12242c2bd090a 0x1fec03086cb00a2 0x121415f8a17031a 0x1f1615c81e90012) (w 0x1fee3e28a890bfd 0x1bdc3d187590b69 0x1ec43b6880383d2 0x227609d8485015e)) (q (w 0x1ee444e83530f1d 0x4ec3e285ff0116 0x148428d87c68f8b 0x18a43e28a1908f6) (w 0xafc24288fd088e 0x1ee228dc1e90ff6 0x4ec3b688031202 0x1ec405788fd0f1e)))) (q (q (q (w 0x234a3e2c51b090a 0x1ce400c80770336 0x1fa43fc8b3f03ba 0x5cc4d586cb027e) (w 0x26c4630805b0cc2 0x24cc3df804b13e6 0x12fc1ed87c709b2 0x17ac30786290986)) (q (w 0x1ee41fe8639088e 0x2a8415f87c517c6 0x146c0188a730572 0x1bdc3d18759046e) (w 0x23f405787b10f4a 0x14ba018c1e9090a 0x15e418682f914d2 0xce413681c11236))) (q (q (w 0x7060f486390bd6 0x2d72018c0310579 0xb7e53982b905be 0xc420e82930f1d) (w 0x183c14984c285f3 0xc420e878f0c72 0x2bc0e882bd046e 0xf7454d429383d2)) (q (w 0x74415c82bd02ca 0x2d740f886d0890b 0x74453982bd0572 0xc42028293090a) (w 0x2d7438283fb03a2 0xa4e0e88a7305be 0xb7e59784fd142d 0xaf416f80610c59))))))))) (q (q (q (q (q (q (q (q (w 0xccc11384f50572 0x74409d82930062 0xa4c27e8aa08527 0xa4e0e8803109ea) (w 0x34c0f4813f0249 0xb7e33086cb0526 0x4aa242c06118e5 0x3ec3f1854b103a)) (q (w 0x34c16f80510bfe 0xa4c24286cb0072 0xdf4510429383d2 0x1ee43c787e1089e) (w 0x29bc09942df83d2 0x12140d7820505be 0x17fc14980670eda 0x154330805b00c2))) (q (q (w 0xd4c04588f285bf 0x1e3c17c8a0489eb 0xb7c53280af09ea 0x19c3b684850f72) (w 0x16c03085ff0526 0x2a140d542df83d2 0xafc2d382eb103a 0xd4c04582b7088e)) (q (w 0x1b2c3d2800d021e 0xbe60f4829305be 0x1216028804b0bfd 0x13d6330813f0d95) (w 0xcf43e3898901e1 0x55413683db002a 0xc41fe81af039e 0x34c03984fb0f62)))) (q (q (q (w 0x1fa42d3854b166a 0x13dc05784470fc6 0x1ee437b87590532 0xf14149876d0d96) (w 0xb7c17c848509ea 0x2c9c62040f183d2 0x152c59a80d30a37 0xa4c3b686cb0fc6)) (q (w 0xb7c17c848509ea 0x2c3a297c1e901e2 0x13e4398457983d2 0x1dfc29787e90152) (w 0xbe424284f501e2 0x3c60f482df0d96 0xbe63d28a850f6d 0x13e405783831409))) (q (q (w 0x14d437082f90e62 0x2cd400c86a901ce 0x20ac2a58371026e 0x1fa4470837b06ee) (w 0x1d643f088c90fc6 0x1e3c19c86f70f46 0x1b2c09f81e90f72 0x3c4149876d05be)) (q (w 0xbe653280ae826f 0x2aaa1bbc22b114d 0x113c0d780310cbe 0x3ec42087c708fa) (w 0x1b2c3d2881d0356 0xb645c5403183d2 0x89c5ae881d049a 0xb7c36582050446))))) (q (q (q (q (w 0xc43df4383890a 0x1db416f87b906ee 0x121414980f10f1e 0xc609b86610706) (w 0x1dfc18985b50a65 0x1e8c3ac8a050746 0x20ac1b880190dee 0x7a43b683391192)) (q (w 0x6407385430b7e 0x152c1b8812b0646 0x23243f187e91056 0xce437b87590fc2) (w 0x1c43b687b90f1e 0x1984242803103d2 0x1b2c14980f1026e 0x4fc3f4403185be))) (q (q (w 0x1cc405481e901e3 0x13dc3bf86cb09f2 0xc402c866105be 0xa3c1468952826f) (w 0x1cc434282510516 0x24c3d280a90132 0x1aa440e80d48627 0x23421c808f0b76)) (q (w 0x12d41bf839b0f7e 0x9e421a84c3097e 0x1d6418184290846 0x1942ff86f70f46) (w 0x25c342809300be 0x1cc43e1820506e6 0x18e430785eb09fe 0x11ec19a87e30a96)))) (q (q (q (w 0x23242fc846706ba 0x1ec405783fd04da 0x17fc189877f09f6 0x1b2c0e3805f00ca) (w 0x1ee409b820905be 0xc409d81af0526 0x4fc09540d583d2 0x130c1eb878f078e)) (q (w 0xcd406a82370116 0x1f8c136860f0a96 0x13ec3d883fd0c72 0x1ee4189877f0f86) (w 0x71c0d782df0d96 0x164330813b0412 0xc402f80650bfe 0x7a41498137015e))) (q (q (w 0xc402c866101e2 0x3560f482df0d96 0x8843b985270cc5 0x4de5b9855e81e3) (w 0x313a09dc3e50751 0x242136c7e502f2 0xb7e3f28293877e 0xc4e0f4843f0c65)) (q (w 0x1fd422085130949 0x18e43ea82e515aa 0xc8e0f484470c02 0xfba174c1e905d1) (w 0x169c31483130646 0x1a2c34a869d088e 0xd640f481391602 0x207442089930fd6)))))) (q (q (q (q (q (w 0x13b43f2817905be 0x8ac0bb831c8647 0xd641b284b10512 0x8b4517888d1326) (w 0x313c27b86ab0be6 0x5e416f81391082 0x5de28383230fca 0x1ad2092c1e90249)) (q (w 0x1c4a0bcc6cd0a3e 0x4f4320428983d2 0x4fc33342df8c8a 0x233216fc2df028e) (w 0xc8e0a6814f0296 0x24321accb5b0f69 0xdde0f4838509a2 0xe0e07482c70549))) (q (q (w 0xea6073833b079d 0x2ba072c0e5025d 0x93c057412f89f2 0xf1e26680ae849f) (w 0x13a2202c405015d 0x203c0574439896e 0x100e25b8402887f 0x2ba223c4c7015d)) (q (w 0x7a417744858992 0x96e25b825a85df 0x142a25ac1e90a11 0x7a428244c783d2) (w 0xe4e25b83928993 0x2ba1cbc4b7072d 0x132c05743918722 0x13360f485168997)))) (q (q (q (w 0x1402274c1e90a31 0x94c05744ed896e 0x96625b825884a7 0x16ba12ac255015d) (w 0x12dc47e44f583d2 0x13e60f485b289ef 0x1fd2280c1e91161 0x7a4433450583d2)) (q (w 0x142e0f486f48a13 0x28f2289ca53015d 0x12dc550451783d2 0x8fe11f80ae8a33) (w 0x2ba297c1e90ff1 0x12dc57345af9506 0x16d625b8b7c8b67 0x2afa2ddc4b716e9))) (q (q (w 0x12dc5ca45bf896e 0x16760f4859c8c67 0xa5231cc1e9180d 0x7a4613429583d2) (w 0x1a2e0f489608cbf 0x25ba22fc4b708bd 0x7a44c3469d83d2 0x32e0f480ca8da3)) (q (w 0x160a2a7c4b70a9d 0x7a442b458383d2 0x1c4e41880ae8deb 0x2ba39cc1e9112d) (w 0x12dc445477f9072 0x1f164ae80ae8f87 0x28ca3f0c4b71881 0x7a450047e3896e))))) (q (q (q (q (w 0x1fd657a80ae8fd3 0x24b23fcc4b71521 0x7a44b447fb83d2 0x203e0f488109007) (w 0x2f42408c885015d 0x7a4227481d83d2 0x1b3e0f486ce889f 0x189a34cc4b70d31)) (q (w 0x12dc24c4627896e 0x20c60f48a548933 0x286a41cc4b713d9 0x12dc0584857896e) (w 0x131626280ae8163 0x295a433c1e91631 0x12dc2f44885896e 0x222e25b8b048bd3))) (q (q (w 0x231244bc1e913fd 0x7a43be489d83d2 0x1ff60f487fc8efb 0x2ad2253c1e9094d) (w 0x7a42a948ad83d2 0x9be0f4826e8aa7 0x21220f7c1e903dd 0x7a41aa484983d2)) (q (w 0x1f9e0f487e686ab 0x64a458c1e912ed 0x7a4522419383d2 0x13060f484c0917f) (w 0x67222ac4b708a9 0x7a4251419d896e 0x230e58580ae8947 0x1292462c1e9137d)))) (q (q (q (w 0x7a426b44a583d2 0x232625b8c0a89af 0x17ba40dc1e91035 0x7a41f145ef83d2) (w 0x7a60f485b687c7 0x146a138c4b704e1 0x5dc05744b7896e 0x5de4028744815f)) (q (w 0xae228dc2c50ba1 0x17422dbc5af10aa 0x51443548058286 0x31cc1068ae1119b) (w 0x2a2c42a84f113ee 0x1846388061020a 0x238626884c891a7 0x234e02d8aa911a5))) (q (q (w 0x23a62d3858f1745 0x2fc2477c44f0e3d 0x1d9c47ec27507fa 0x2a9c23349078eca) (w 0x243613a85f9089e 0x1caa48dcbdd07a5 0x14bc3a048ef91de 0x10dc59f49218e86)) (q (w 0x1d04612871a925b 0x267c396492f8e86 0x22b612088ac9277 0x1fd449ec4cf0a09) (w 0x25f41c28836929b 0x1cc444f8732906f 0x2576071826a92b3 0x21424b0c6cf0639))))))) (q (q (q (q (q (q (w 0x47c39948518e4e 0x1a441db873110a2 0x25a60d7887e90a3 0x1c9c0a188410cdd) (w 0x25de393884092df 0xbbc10682211101 0x25bc440c5cd0b4e 0x13c53f496f8d22)) (q (w 0x192c4ae871b0266 0x24c4bb81ad12de 0x2b444185d314d6 0xf6c34888510e46) (w 0x1a440a1898a90a3 0x9aa4b7c5cd0b4e 0x25bc337497d97a6 0x25be42887330782))) (q (q (w 0x1ccc4b7889f0e61 0x1024239485190a2 0xfa443d89588813 0x1a42428c8510e4e) (w 0x25dc33783e90286 0xc7c52c8a0a92b3 0xba218fc7330e36 0x1bc2d3896f841a)) (q (w 0x1c9c06783670b9a 0x50c337873305aa 0x1a440a2864b12b2 0x34c53f831e819f) (w 0x154099854d0dfe 0xd841b280cd07a6 0x313c16a802507da 0x19bc39381450c96)))) (q (q (q (w 0x1a4409c86b30286 0x342012c9590e66 0x13c59986d5159a 0x192c0a1866f0092) (w 0x1a4409c86b3028a 0x2a14012c025019e 0xafc5ef40cd8e4e 0x1ccc28f82e90e36)) (q (w 0x4f4359802512b2 0x1cb2066c0cd0cde 0xb941f78bdb1452 0x1b4c39280cd041a) (w 0x1cc44ac87330e3a 0xef42e685a70c52 0x1c9c4fe8321065e 0x26141b84025804a))) (q (q (w 0x208c1c083870136 0x1b4c3928b890612 0x220c2e985c70cde 0x6b4275409b8e52) (w 0x1c7c02b86b3019b 0x2b401287150136 0xf0c19083dd0e46 0x2a145b8887b10a2)) (q (w 0xafc175409b8e4e 0x192c0128880819f 0x16e4359409b8136 0x8f4354431f8dfe) (w 0x133c1f48505047b 0x18f44f484970a46 0x2adc35a436182da 0x2a405c4367978a))))) (q (q (q (q (w 0x1a5c28d8736877b 0x203c16285ac8dab 0x1e24351874301c6 0x1bfe162868a8b5b) (w 0xd8424b88490961 0x125e1088ab886c3 0x22060b281c710a5 0x1bfe62b86ff0d41)) (q (w 0x256635480e30f1d 0x25de09c80db0249 0x8ec121830d11a9 0x2d84526827b0a5e) (w 0x228436586b702fa 0xf4c2cc86bf0d86 0x9d42fc88ed0bd6 0x83425986a492ff))) (q (q (w 0x5f4436892d086a 0x25dc35086a9184a 0x25fe47685eb12fe 0x25fc35189770d89) (w 0xafc402800092ff 0x15442b882b5038a 0x83c51389e7035e 0x8ec3a1886d0b06)) (q (w 0x9ec13f8ab7046e 0x16643cb87ab02fa 0x1ebc13d400187a6 0x103c0be83fd149a) (w 0x8441744551984a 0x90c15a88d5057e 0x1ebe0d782370476 0xc342a8874904f6)))) (q (q (q (w 0x10a420781bb05e2 0xff4612817d16c2 0x17ac1e985990b62 0xc3613a85f911da) (w 0x85c23d84b10651 0x23540ff890d041a 0xe841e2858704ee 0xf4c2cc827b02f6)) (q (w 0x37e06f8bb28aa3 0x9942e8811b1639 0x23b42a884d5059a 0x1ea42ec833901be) (w 0x42408285a481bf 0x6bc3d782bd002a 0x46e11b87930ea6 0x46c5b084bb0791))) (q (q (w 0x1ec437f80df0e82 0xce418687530f26 0xf144bb897f0002 0x17641e985b10232) (w 0x9d42fc879f0f52 0x9f45f4827a8003 0x46e172878c81bf 0xf2433489850ce5)) (q (w 0x2ac04e840f09a6 0xa9c28285db0146 0x15c1c288831222 0x99628183c30642) (w 0xf1633d81430d3d 0x1f944a082650479 0x99611683c507ea 0x25f225dc0d304d5)))))) (q (q (q (q (q (w 0x29c2269c04909b6 0x134c0a1866b0976 0x994012804f0092 0x24fc1fa87e5045a) (w 0xf6c1f283c50b7a 0x51460e426587d2 0x5a442043c5977a 0x210225dc265078a)) (q (w 0x12ee13284bb02de 0x99425d816d1081 0x9941df88288977 0x19840a286a889a7) (w 0xc1e193830689b7 0x1422193c4fb0159 0x2745d1450989a2 0x1bfe08485188aa3))) (q (q (w 0x2400581910391 0x1440ac8af08393 0xaf411b891a8f5f 0x1bfc0a981050412) (w 0x13f42dc819102e6 0x8d44b18908900b 0x246e2908a189053 0x1d7c3c58a410ca9)) (q (w 0x9f426183850746 0x169c2c785c31166 0x188a13eca2d05d2 0x246c1fd827d07b6) (w 0x8dc04588290452 0x414544870f057e 0x15403381d1041a 0x5644798af084fb)))) (q (q (q (w 0x184033827d02ae 0x16e437f887703a2 0x178a13ec80509fa 0x16e60308ae1119a) (w 0x16e4082862d0579 0x1bfc1068205024e 0x24f4577412780c2 0x1b722dcc5d1057e)) (q (w 0x170e5a586170672 0x188e069810510ea 0x185c36e881d0dc9 0x20a616d82b7049a) (w 0x2152311c7cf0c45 0xb8434d487780c2 0x22242dc8633028a 0xc402a800f0caa))) (q (q (w 0x21cc33248b380ce 0x18cc0a2814705c2 0x23d42dcc8890b72 0x19c01880550cb6) (w 0x19442dc8ba88ccb 0x21dc4598665103a 0x154093820b1052 0x18403386230062)) (q (w 0x49e27e80ad0dfe 0x188c0938af7096d 0x2b437f806100ce 0x13bc402827d09fa) (w 0x49e18e84fd015a 0x2a5213ec3ad1105 0x74427e80ad0c46 0x16c03080670416))))) (q (q (q (q (w 0x209c4f88ae0875b 0x2a2401884b79516 0x81403084ef0572 0x49c03383ad041a) (w 0x215c0418132875b 0x41425b45b9857a 0x13f427780310b72 0x49c033820b041a)) (q (w 0x229c2ad420b80c2 0x22bc07885d110e6 0x814277803110ee 0xeb415f820b03a2) (w 0x3c602a812700ce 0x112c5a484af0a49 0x149c37e420b8e12 0x12cc5398c1f11ea))) (q (q (w 0x82e15f820b0c46 0x2b8c15c8af10c45 0x10c421780310416 0x15402d806109de) (w 0x2b410382090312 0x49c03380f1031e 0x3c619c878e8063 0x1ea2093c0310639)) (q (w 0x1e120c7c93310e2 0xcd445e42079222 0x1e6423e83fd08ca 0x1d8c1cf89f50f3a) (w 0x1bf43d48823123e 0x19ec04e820707b6 0x2efc05687270782 0x1dac27784f109e6)))) (q (q (q (w 0x5a417e841502de 0x1a7a103c2ff02da 0x1e944a883dd05aa 0xa7439f420b840e) (w 0xe1413581ef11e2 0xafc307820b0f0a 0x1e942dd895111da 0x5b40b486fd040e)) (q (w 0x2a8c3ce41ef82de 0x106417e89050417 0x5b45df82070f4a 0xa7638a816f02d2) (w 0x245c3d241ef83de 0x23b43ea820b040e 0x13ec2998bbf0b76 0x106417e81ef0eea))) (q (q (w 0x5bc0b68169040e 0x82e469831c83df 0x1cfc46980010639 0x13ec36080e30e4e) (w 0x1dd44cc8b1d09fe 0x78c3d483850bb2 0x1e1417e8817040e 0x63cc81ef07b6)) (q (w 0xff44da83031399 0x5a40b784fb177e 0x81c3d282ff02da 0xe7c3ce88ed0bd6) (w 0xf6c3cc80010ec6 0x88417640e383de 0x1b0402b86570976 0x38c29f826b01b6)))))))) (q (q (q (q (q (q (q (w 0xe7c3ce83d30b62 0x5a40b780010ec6 0xfa417e881702da 0x106420d8523057e) (w 0x60f783db0f0a 0x286418e8217115d 0xe7c2cf879d0e7e 0x2a1c23a8335035e)) (q (w 0x5a420a816f0002 0x148c15f82fd102e 0xf6c3c284190836 0x23f2000c29d03de) (w 0x442040e388fa 0x24c51d813082d3 0x23b42e783a68263 0x24c1bf86bb02db))) (q (q (w 0x30443a2416f8766 0x7be04984ea83c7 0x7bc1ca83dd0365 0x5be1d9808502de) (w 0x5bc042801f018d 0x5be42380b8818f 0x1b1a063c3b3018d 0x24dc1ca41ef9822)) (q (w 0x404280c5077e 0x81e06383b300c6 0x81c0618085159d 0x418040c7818e) (w 0xa76000883e840f 0x250217ec001127d 0x44c942ff8002 0x4600080108603)))) (q (q (q (w 0x296a005c0010015 0x438843958002 0xeb6000863c873f 0x1be21d9c0011471) (w 0x456843bf8002 0x1066000888c882b 0x1f3220dc00116f1 0x4542442f8002)) (q (w 0x12de000887a8897 0x254a29fc00117f5 0x44e4459f8002 0xd0600083408b73) (w 0x1c4a1a1c0010685 0x449b46238002 0x195e0008b708c7b 0x2752332c00113f9))) (q (q (w 0x4257467b8002 0x14de0008536895f 0x264234fc0011845 0x452e46c18002) (w 0x15f6000857c8df3 0xe6237fc0011381 0x44d843998002 0x1236000848c8e23)) (q (w 0x313a389c001118d 0x44b947278002 0x4ee000813a8e7f 0x2cc21f5c00107d5) (w 0x40e447638002 0x72617d86648003 0x2d0217dc09d04fd 0x1c543614775916a))))) (q (q (q (q (w 0x292453582a70842 0x9dc33381ad05f6 0x220c2e983d30b32 0xa428347858d76) (w 0x1d3c05489748f33 0x13ec1d2874e8f3b 0xbd417888830ba6 0x9f6054827c8f4b)) (q (w 0x1f36177820d1285 0x1f4c17a82f71225 0x20161f283948fa7 0xbd417b84d11759) (w 0xbd417889ae902f 0x16409f864e904f 0x1d3c03386b7104e 0x20a65018370904f))) (q (q (w 0x20fe3a682f105e6 0x1f4c413c533104e 0x1adc5ef86949083 0x22bc09f8145057e) (w 0x834115864f0abe 0x74450c83f70966 0x13dc13b88410e6a 0x1cd21fbc7a5104e)) (q (w 0x161421446958fa6 0xfdc381873582fa 0x1e943a982f705e2 0xbdc178873487ef) (w 0x13c44ba47358ea6 0x108c49284648fa7 0x23b413a85eb0bf2 0x1d4c17b82f305e2)))) (q (q (q (w 0xfde1fb87550f4a 0x1dac3a989b50eb1 0x161417b82f10e2a 0xbdc17888fa8847) (w 0x1d444c684d28eab 0x176c26182370792 0x23b4441895b0c1e 0x1d5c17a82f705e6)) (q (w 0x1d6c4a3875907ee 0x1d5c10b8759102e 0x13bc3a943c987ee 0xf2447685eb0eaa) (w 0x108c3ab43c98e06 0xf2634a83c907ee 0x1c0c1e487150e69 0x1ada211c0670793))) (q (q (w 0x14cc3a7842304fa 0x1f4a13ec2f505e2 0x10a4261875904f2 0x173c2f5860f136a) (w 0xbd417b82f111da 0x1d4c13e83f70eae 0x1e7402a86b684fb 0x9f441f42f78792)) (q (w 0x1e7403386b684fb 0x13ec44185d30792 0x13ec17b43c984fa 0x1d341b5837d0c9e) (w 0x1d5c17982f10792 0x174c2e3827d07ee 0x13fc38e427d9106 0x34c494427d84fa)))))) (q (q (q (q (q (w 0x31e04980c70252 0x1d3c44185d30749 0x9f617a82f104fa 0xbaa178c2d917c9) (w 0xbba094c1290f96 0x1d12179c12b0f96 0x91415a42f5807e 0x30405e883a848b)) (q (w 0xbde32b87e48183 0x203a1b5c165163d 0x51c14a43a58286 0x1f044b887448793) (w 0xa6c15a874487ef 0x9ec11b8203035e 0x151c608872d10be 0xafc13a884d11da))) (q (q (w 0x15c0c944238ba2 0xcc095464f83f2 0x193c0f786350406 0xca413f826113ce) (w 0x21ac2a3884d0a96 0x23b413a88830ba2 0x1bc43cd81f910be 0xca613e87bf0e5a)) (q (w 0x244234ac0a909d5 0x131a35bc77b0152 0x305437444c7886e 0x274a381c14b02a2) (w 0xff44b4471d84fa 0x174239ac5af1512 0x1d3e580874d82ee 0x3f607e810f020e)))) (q (q (q (w 0x2a41ee8b0102dd 0x41e299877b0d8e 0x1a940a189650d01 0x1f0416385d107ba) (w 0x1cb4083874507b6 0x11c42624107825e 0xf5c0838009087e 0x5be00680fd0722)) (q (w 0x13140b78715080d 0x340048107087e 0x110a083c39101fa 0x211c2ce416f8be2) (w 0x1b02221c74502ee 0x2a7c03f83e10506 0x8dc2218009001a 0x10ca141c0fd16aa))) (q (q (w 0xac1cf86a51602 0x2a7c03f823701a2 0xae3638009001a 0x2c043e083eb01a1) (w 0x1b1c054812d0056 0x240068a9f00fe 0x3454f80fd0266 0x220c2a588e30012)) (q (w 0x1cb412c816704ce 0x3454f807f0506 0x1dec08387450012 0x1d143d0893a8057) (w 0xae015877b020e 0x1f0427984ab0f7d 0x1d141ee83db0d4a 0xbf2015c02b020e))))) (q (q (q (q (w 0x22c01580fd12f6 0x96639a87ac8057 0x67c2e286c10d01 0x307c03386c70e5a) (w 0xa0e1ee86a484cf 0x2c021cfc107110e 0xe7c3e043e187ba 0x1efc2778258873f)) (q (w 0x99c1558523073e 0xf5c19a807f046e 0x24a424c87b5049a 0xf84083897b04a2) (w 0x3454f80fd00ce 0x966045802b0012 0xe7c42984ef0f7d 0x25140e3888503e2))) (q (q (w 0x19c1f0825902ca 0x966083802b04a2 0x99e47685470c75 0x1b1c02b882d0cb9) (w 0x4cc1f0439f84ce 0x13ec278832887d7 0xc741f5839f0ef6 0x3454f823704b2)) (q (w 0xac128872d0012 0x169c4b0425981fa 0xd4c1f585cd0846 0x2a7c07e800d09f6) (w 0x3412c82510012 0x1b1a12cc02b0116 0x2a7c1f581330d2a 0x34128872d0012)))) (q (q (q (w 0x9643bd802b01fa 0x9661ee874e8057 0xca627985b50f7d 0xac08383db0871) (w 0x17ec07e82b7049a 0x1a040a182828057 0xa0c43983e08507 0xff43da402b8056)) (q (w 0x96601582588507 0x96207ec0fd0ade 0x21f43bd439f9876 0x3f41cf893b0f42) (w 0x964083802b0e8a 0x3f6474880e8057 0x4bc27f826b0ef5 0x15bc069802b0f16))) (q (q (w 0xfec26783c6820f 0x1f0456c82cb09d2 0x96602a8169063a 0x2ba42b58181109d) (w 0x19742e5837b0dc2 0x1c7438a87ad04b2 0xf3458e833b066e 0x18a42e385db0fee)) (q (w 0x173444182750702 0xee43bd895d0e72 0x1e6c37880710ed2 0x22404380d30f16) (w 0xac00481410e8a 0x1cb42b780f30d4a 0x1b42043c27d020e 0x30a431483351566))))))) (q (q (w 0x282c2e68487035e 0xb2c01580d30f16 0x5a43e0831d0e8a 0x240a0808700ce) (w 0x21e2b780f30d4a 0xc72044c85f156d 0xe94352406780ce 0x17342d380870d02)) (q (w 0x9660798132820f 0x15c32e83c900cd 0x17342d380870d02 0xeac38a8b968597) (w 0x1e2c44185d314d6 0x21c56f877b0f42 0xb2e13b82cb0056 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,72846303838287613058605191),(1,62129319632943),(2,14794586003383372562438),(5,98967590600839),(7,981883686357368922),(8,98967590600851),(9,657604719695413264),(13,10847144921538958262311),(18,12214255649),(19,824251650810216583),(20,6899870500373311791134),(21,131956093378672),(23,792725903595675788),(24,571992982581065577735075553326),(31,1080966727188471920),(32,2080579606),(33,76473450479738993033724076),(34,8855148803290573307934),(51,13892837422),(67,1080951332012187760),(68,6288141257870824574615141059321903),(72,13423067166),(77,12215099446),(86,14362787926),(87,86871888511009),(88,70730646661362233630933022),(91,14362820694),(92,17594266632214),(96,9298127374490807648380),(99,86446867058562757462065183),(101,409860003831472150),(102,7896026205551488925727),(103,21476384800),(106,136351992635512),(111,93702598165046504173453352),(113,4612203994514123972650),(114,1288079527045750803),(117,122407096840672632358789126),(118,104584701487575831710801951),(120,9150566911256583331915),(126,4243016879569929216022),(128,707150362641645626),(131,8855153313493109571643),(137,837756402579759239),(138,139100771770541),(141,777520040665255825968759955489),(143,68727597850653),(146,2147737626),(147,69823362131476081516896302),(148,270233571908861974),(149,157232310509594),(150,157232310509590),(151,1499250),(152,19194405015),(154,10551929455767118389273),(155,1080950781651451934),(157,139103926280399),(160,8855279415932480438384),(169,91819019944070),(170,94018043199622),(171,98416089710726),(172,124804368777350),(174,14905419600110310195234),(175,92918531571846),(176,95117554827398),(177,99515601338502),(180,2072729),(182,5839142934),(183,15053047625036465766440),(184,194621209362531),(187,1080966175620202557),(188,11807051216545395376158),(193,10847144907794660253702),(195,963884132261617799),(197,7505070978810781671668024774901776),(199,68727060914236),(201,131953073455136),(202,1035927981128999046),(206,846825948315760488369074667635),(207,101716571013289),(209,8597218666330316988586),(210,59487983428382150590640564383324520527),(213,1116979579208007713),(214,963870386419859479),(217,7637776292119451017247),(223,13355924648406880313355),(224,80076315231497168894443141128726043989931039884722186),(225,777516413555760094553181634604),(226,10994736881380184383498),(228,1679517),(233,1058470171138973835),(235,34155954825249060334985233),(236,1053937981860438154),(237,8633913992795529773222),(240,247606446115881703097323814922),(241,1080966169043001376),(244,2176927492972508094490),(246,131953677172822),(247,1080950775141892126),(249,708174246064032567532456902743),(259,1671368),(261,118210050646062),(265,13577348635934796931113),(268,6107578442),(278,14362001441),(280,235851083300886),(281,131953543487662),(284,11585118260682304167978),(286,1139547055636545569),(287,1099002565838987378),(290,56524034390564292112203926),(291,11289668611578937106450),(292,2312442300355490579888528234397714),(295,102816485367922),(297,102816619585650),(298,102816350888050),(299,921139219441970303187357696050),(300,87421711728787),(301,819754100241612915),(302,56221839838157080735432850),(306,139098422403105),(307,47832447205407),(308,467997858884264306003884032134),(309,63228026216474),(310,120407127719969),(311,36574286205931623916429337),(312,626472622134709627167687671923),(313,134702725243050),(314,424),(318,67),(321,8855491060922825105507),(322,1053928081825472543),(323,11437373171306787553299),(324,175929444237359),(328,13892640814),(329,10604453918),(330,175925014822929),(334,2072776),(339,991336),(340,517946396431958042),(345,11142914363603156426799),(356,1049465171377447046),(357,8855153314042865385527),(363,2515266397298923014271456770277404),(367,86871620321313),(371,130872714015390714659561527),(372,21475328048),(373,21475328032),(374,175925887369248),(375,21475229728),(376,842272646657949843),(377,26390426804250),(378,1080964527627829306),(379,118208104431649),(380,842266599142613106),(381,1396163716931960857),(382,1761484),(383,2040012),(384,1671321),(386,108203325476538537428508710),(387,13208332681419567013961),(390,614053020050929689507282739247),(392,126458200121478),(393,8121098313),(394,32040297801453765893636102),(396,5801393134317497642352485331558432),(397,8560329705973458714759),(398,1425454),(399,100059182383134),(401,30239724167190),(403,15503638614),(404,9298239977673349554288),(409,1040428282691272873),(415,12175328519691929477130),(416,120410953343179),(417,129207046365387),(418,1085496717511073962),(421,1058470171944542347),(423,1630361895557537869),(425,8634062630277010899082),(426,623987672086856398450318598176),(428,9150666053128802877545),(431,6752323568832181616776),(432,16980517037),(433,130306021105862),(435,93698613920561149874987046),(437,8671005642625155195053),(438,183623811194954),(439,100953940049995807582715983),(440,183623744045126),(443,4612231017210795745367),(449,11585118278274758623263),(454,12470404365078758055954),(455,986406529451647123),(456,120410684416114),(457,119861130453107),(458,139104396075212),(459,117661905338483),(460,136905372565680),(464,1396146124410445865),(466,175925820104729),(467,188022327492630),(468,12765556771658379026443),(469,188022327394326),(470,2072825),(472,1085496167688233167),(473,2040027),(478,391843406298734618),(479,98968060395688),(482,6641602578040793202721),(485,1558308699096408090),(486,190221619118106),(487,1558295504352788506),(488,13356005721448724906026),(489,432),(495,139102919393461),(497,3154460710),(503,63144820480378256494269469948987801634),(504,1396179110094872614),(505,8892172917275381571719),(506,85772108693537),(507,11807051246234088898592),(508,837755302798901281),(511,194620672491619),(512,194621209395299),(513,15705333875),(514,129208120270962),(515,15705358563),(516,129758144422090),(517,16645005501),(522,8670951612624236003466),(523,7505070978808051422927532427984912),(524,1663176),(525,842273747646120104),(529,1080990366620311584),(531,111829881547431942942285874),(533,8633923006042299809964),(535,1139543212715466909),(543,842271545871089778),(546,13282196226605859799080),(547,15235440754),(549,1286297),(551,486447589735653418),(552,136905372278929),(553,1117019162029203486),(554,1666451723256750181),(555,5756041752418271371295),(556,614091105900306089425457766568),(557,136355549880488),(559,1135039062928728179),(564,9298140883638609731611),(565,1116979572227964958),(566,238047958712342),(578,15235178610),(580,14315231909132372639788),(582,9187564045424532250829),(584,1139539913509298381),(585,1139539913509036205),(586,1117025214175748296),(587,3991996744684384869592982791661288652735299618),(589,932353986195079307),(590,15906717885),(591,623994324019996184319509495980),(593,114859759342610678390005820),(594,20771641885508445931559944649900884002),(595,1657386792527716369),(596,508963937866612768),(599,6973711529761297465501),(602,25233924212),(603,2039965),(605,1139496477296320545),(608,8389091376),(610,8338874180054748971122),(611,206716307120231),(612,206716307144808),(613,14161436786),(614,1711436585663037500),(617,139098825056289),(619,11419263973348417458889450578661860031988794277894),(621,1116978479159509025),(623,10884029392041627942946),(624,104576326629737570555781146),(625,7018293144695921571928420030791706),(627,47758325767883441664434204),(629,2147737622),(630,1117019165787865203),(634,26390426804246),(635,15436898419),(636,47832447205401),(640,4612208486017445355549),(642,991348),(643,86871888756769),(644,37783396492984790827851801),(645,940939013525403965817992208413),(647,13651113095330943262770),(649,986399381619105906),(650,4243161012352003268639),(651,517970588104056911),(652,6899902034917157068915),(653,3959685149),(654,16175136817),(655,175930249535536),(658,76170997447705630625464474),(659,4612231017211802509372),(660,14429650968),(661,265742616732360726),(662,9150639005135713271921),(663,517972787932479526),(664,103367400792108542871592982),(665,1761394),(666,14351864145614343323654),(667,139104396042416),(668,14499438098204019736582),(669,14647012050793696149510),(670,14315123789751604543522),(671,65893098771575330949005467),(672,14942159955973048975366),(673,15089733908562725388294),(674,15089887040847405711394),(675,3449143),(676,68723436552224),(677,3514655),(678,3547451),(679,8080637788417044865139),(680,11437499287489785290777),(681,50031738748959),(684,3383583),(685,1080947483117223969),(687,393248),(688,8855419042361449373723),(689,3547423),(690,3318049),(691,14499591230488700059682),(692,14794739135668052885538),(693,3187043),(694,3186983),(696,3186987),(699,3318099),(700,10402136095),(702,70729023460508926341406892),(703,13429788193594314154028),(704,1085494517279613073),(705,56628540203050),(706,359),(707,3547439),(708,3186995),(710,711649014735487006),(711,3383607),(713,129207784546474),(714,36574175471412439111032854),(716,3547447),(717,3383611),(718,32989308665882),(719,98967590625448),(720,1711436585998639164),(721,1135020366264647741),(722,1035908187906162790),(725,1558330690402738255),(726,579421831705618386133667209248),(727,846779544618819698),(728,3547457),(729,9297807598024261525520),(730,9298239943588489093232),(731,6936818041062712983666),(732,1139547061341700296),(733,76171477031524700146016371),(734,981870490875019297),(735,9335169523759611019379),(737,57493857411620293063866376159171895322),(739,3514703),(740,684626315781218328),(741,1504258906229702735),(742,413),(743,3449175),(744,491552),(745,3514711),(747,9150639022733872717976),(748,3416411),(749,3514715),(750,916113412467674390415538610231),(751,1080944184179867760),(752,1058466323049701515),(753,702641815480746012),(756,8080637785666051260531),(757,3449191),(758,131953543487632),(759,13245325261404917006384),(761,981871590655082529),(762,9150287690829002579996),(763,136355616964813),(764,3481963),(765,1548320),(767,1116972981198831736),(769,927828394858102817),(770,7505115550092362133623752429551632),(771,1396172513025007638),(772,1504261105521393743),(773,8855491084563197567006),(774,3416435),(775,3449203),(779,1053922586415644778),(781,9298240006262598221958),(782,886401642377635721902182555727),(783,10551929453568162258970),(784,85771570913305),(785,6936818041063652671602),(786,896306371617738378730550288463),(787,71031291804385585078034547),(789,7896057746692873887830),(790,806231754809622662),(791,9335169526511544483992),(792,68723436568618),(793,626472622134709627167352127603),(794,117570471175457090184601610),(795,13893214406),(796,25233924197),(797,1396163716932059167),(798,1794248),(799,13577348635934461648913),(803,16175136973),(804,16980517071),(807,1080977720693088288),(811,1761437),(815,113648177709826069249294394),(818,1638557),(821,684627416971264024),(822,120410617364619),(826,12683968544),(829,65893357062023359596052636),(833,58829979639834),(837,517946946456313882),(838,927828394321231905),(839,9335151511563211866289),(842,47832447057951),(844,7018293144695921463842028973703194),(846,9150666050924142739590),(847,98967926169768),(851,8670987648569691291822),(855,9335137998015014060238),(856,9298240006267967348906),(859,72543444901316834076581919),(868,9334980326390671826968),(871,1441281085925613600),(874,927843788289327136),(876,837749804301860922),(878,927821796849270862),(879,8043627195683057156252),(882,981864992377716826),(883,119860593516699),(885,6936818045462168944774),(887,842273747041992855),(889,1540278906819698713),(890,1441254696841199648),(892,132504842797225),(894,1135006073687965820),(895,72844680538322124993282214),(896,126458200187082),(897,1612415116274950179),(898,76170997623352613364146330),(899,11806898094158065664090),(900,9298240006267967332527),(901,1035914783834906654),(902,981863889644036125),(903,1058448728716075162),(904,1085466478256726191),(905,132505043935377),(906,1892466),(907,7261716728910819167369514036420638),(908,9150301219222755262584),(910,2028456387322359838346022978994186),(912,226515569549344),(915,1794201),(919,770202957992124550),(924,6107578394),(927,129207314800844),(931,48060594305462168882036760),(934,1080966175620202528),(942,8634112156672665083962),(945,1794263),(949,2039922),(952,8634112154473641828406),(953,1053921485226065969),(954,623996742093032377855052742828),(955,1053969871657287846),(958,50031738830877),(959,70729060313450380912541810),(960,62126433763345),(961,7505070978810781734718419558088734),(962,64683361205123622986244126),(966,777520040665260331767813251119),(970,16711598166),(972,6899870500374049988638),(975,1630431714076123171),(976,8855256894083166822423),(980,416),(983,581897712522198554208329932938),(987,83566574952471),(990,963870379506655255),(993,9298276019114752237646),(994,842273747041992818),(996,15503671382),(997,2629919),(998,1441290985154633760),(999,347),(1000,86445058993852977741291542),(1002,3449209),(1003,544997684231397408),(1004,32438814507037),(1005,32438814482449),(1006,1950117466483327023),(1007,7932942212247070113825),(1008,579422134970316159343226077299),(1009,6936818044912748806259),(1010,86871888822305),(1011,3154452512),(1012,8782530966338483356790589680271378),(1013,1134992876326101023),(1014,68727597858920),(1015,16175169585),(1016,1540278906819895327),(1017,10670530583),(1018,74962403881174953736159346),(1019,3481959),(1020,1103481976277581939),(1021,175925820121117),(1022,64684246675877802044678174),(1023,11142297321521979711530),(1024,175929444130848),(1025,3357573164031870754841),(1026,16980517099),(1027,5839044630),(1028,8043618172539943247899),(1029,8634062628076712738963),(1030,1360145915297792047),(1031,175925820129309),(1032,8634062628074497925234),(1033,2040035),(1034,481918149437308975),(1036,2629947),(1037,481935193746874447),(1038,517972787127312463),(1039,1139513522008596634),(1040,118208171557017),(1041,56630687948822),(1042,963850593868234838),(1044,5302206534),(1045,3481935),(1046,3154378769),(1047,8486322008206566809616),(1048,2080587798),(1049,3416379),(1050,4611951758295341195293),(1051,34759975013172765759062041),(1052,7505070978810781986970028349177906),(1053,1134987379708313724),(1054,1022419930287661190),(1057,7600900817820719300686),(1058,102815008792726),(1060,1450016),(1061,1085496717980688557),(1062,3481903),(1064,12214755382),(1065,8486322025807343861928),(1066,842269349062525062),(1067,6899902032168378056819),(1068,927827290380279867),(1069,69519064483545852848431127),(1070,4612203964823819780118),(1071,8855473083357954695207),(1072,1544797898066550806),(1073,247718872374042646),(1074,8634004010904221769771),(1075,508963388580814865),(1076,3209981194294905790490),(1077,8120565792),(1078,56628540211247),(1079,810742502202212376),(1080,3416445),(1081,102815008759955),(1082,842260551895662682),(1084,1062978718233223343),(1087,58830449360938),(1088,8486344547104082747565),(1089,428),(1090,9334894774494520754291),(1091,563016481592573981),(1092,132506654728361),(1093,7505085835300621971024521898885170),(1095,76171182131347188388020378),(1096,138550948626493),(1097,1035930179346415677),(1098,311),(1099,8634112174271494750287),(1100,1135035759427665981),(1101,8634058098081557733406),(1102,7600878261331420241946),(1103,8389599347),(1104,8633787858466026315806),(1105,702640715096104976),(1106,8486340030308973068315),(1107,1974448),(1108,3481969),(1109,963870386017198226),(1110,4243233054552609906714),(1111,491568),(1112,481918149437284378),(1115,846779546565034131),(1116,1974321),(1117,9335137998013403193519),(1118,1035945575932575944),(1119,3948067150369521066031),(1120,1135037413930401981),(1121,71031291772857637833588850),(1122,238047421792273),(1124,950359589014364275),(1125,1010267275345448851108805279782),(1127,8633918497494601515146),(1128,2028404386284037923462673126735878),(1129,118210050777247),(1130,2170465435547780508135207559380998),(1131,837712415536955408),(1132,91277847448039477437923375),(1133,9298275992726473170974),(1134,70730241089747271422206090),(1135,136905372541104),(1136,1693422187489157224),(1138,8053899350),(1139,549957784193497929607120731413282958934050),(1141,563012079787966481),(1142,420),(1143,70729761325728686972256298),(1144,13651153631026661179442),(1146,1053941280395296874),(1147,96768433111086),(1148,132506721837225),(1149,13208332681418425950255),(1150,517973337956999210),(1151,129207784136843),(1152,15772434571),(1153,32438747373585),(1154,8121098343),(1155,70730646877534465519370282),(1156,1139543212648317098),(1157,4125806661722910743014263376384913609589063714),(1158,69521277926230652866912298),(1159,3691397142),(1160,63228026216470),(1162,1859767),(1164,116009148301459),(1166,11585073225236054728730),(1167,3416427),(1168,70730646787462470421659686),(1169,132506990731465),(1171,9298086821201158496334),(1173,7583563793),(1174,108203325485551235583762470),(1175,7261682063565781206096727329161263),(1176,131951059410991),(1177,1711436585461702716),(1178,13577366650333239574575),(1180,118211393175753),(1185,139104396075184),(1188,28723617905),(1189,233649442512938),(1190,74962034856219285826510962),(1191,10552519497145680920607),(1192,68727597850684),(1194,136353804820632),(1195,563012083009732650),(1196,9150566931048664883227),(1197,66528037167136),(1199,62126433886240),(1200,1441281085924556832),(1202,120407194804371),(1203,26391433527334),(1205,846820508149536170097108508694),(1206,8486186851289478258712),(1207,21476286524),(1208,175930249535520),(1212,1855551774073806877),(1214,716154811842256983),(1216,4612167953620597465117),(1217,1135007165749575709),(1221,175930249314333),(1223,13356005721448725102666),(1226,16174096433),(1227,1058449279075737739),(1228,12765628834200219279389),(1229,138554640253160),(1230,596757829582484924594895847593),(1231,63225878470678),(1232,136905037275306),(1234,235851083202582),(1235,10671570967),(1236,8855274888140710928435),(1238,8389091360),(1241,9298001285247925452954),(1243,1058472370632253645),(1244,12766061192959392145434),(1245,1058448728715944075),(1246,8043600154838469697559),(1249,1441220608355901472),(1250,1035948325181448397),(1251,86441553801710807428620317),(1253,100953940049993600305070159),(1254,1053962173465329862),(1255,1135039612953886924),(1256,15089999657227509891106),(1261,128654538801323),(1262,132506989830176),(1263,981886983818403975),(1264,1288061931168718877),(1265,15053083657681976754216),(1266,1441220607819079721),(1267,14315123789751940145186),(1271,43432857034774),(1275,792729753094414482),(1276,1080950781652107297),(1277,122407096840658888262115334),(1284,14020088512500852465771),(1285,32989308600346),(1287,2072781),(1288,222108463186019),(1289,1085496717980950733),(1290,13318999609771288756258),(1292,1062978719843836079),(1294,139104396075209),(1297,981863889644036127),(1299,14905419600110645796898),(1301,11806479189566281744401),(1302,986403780672577695),(1303,1646745),(1304,1135039612953878729),(1306,247605539200129040543652315146),(1307,10671497262),(1313,8670987639222433071242),(1315,13651153627726985224245),(1316,1540278906014588953),(1317,129207784562827),(1318,13208413748962376736809),(1319,11437508310083813433366),(1320,1288077325875019807),(1329,1135039612953886923),(1331,1338782651207984607975840436797446),(1333,1540294300586926102),(1334,1540294300586926150),(1335,8634062628076712550547),(1336,100615985512595),(1337,102816485294234),(1338,819754099772031030),(1339,1049465718582927530),(1340,1058449279075868826),(1341,563016481592795168),(1342,309521583996802971465259900962),(1344,8670987648019868237962),(1348,103366643761299),(1349,842260551895662620),(1350,8855148809893817745441),(1351,13651113095330338922551),(1354,103366643671194),(1355,139104395583661),(1357,1135011021960085660),(1358,8043496572600890507354),(1359,98416425255046),(1362,138554573168812),(1364,118210050646163),(1366,1058470171944542378),(1367,2089335797133173826439968242941962),(1371,1396179110363324454),(1372,487304290122605574901487157182466651111458),(1374,810742502202261534),(1377,1080994217395323052),(1378,963870386017198219),(1379,75264229273503114548084790),(1380,99517547667602),(1381,986399381686542483),(1387,1896063275570085919),(1388,108202661326189092844003375),(1390,1292580925502439455),(1392,96217938935824),(1394,7261716728910819203424703360581662),(1396,2028466291749516073564784185065478),(1397,1693489813963833434),(1398,14905446625006609326090),(1399,9335151511563211866284),(1400,71032730812578761746538634),(1401,1058470170803527855),(1403,1053962723153666195),(1404,138553096478876),(1405,12765664862997775114269),(1408,1080950782457413665),(1409,711652309847171095),(1411,8892141388779454971934),(1416,827016490278295077665666449487),(1417,139104932315166),(1418,1139544862318485692),(1419,136899801301022),(1422,1558304301049831450),(1424,623996742093032377855321178280),(1425,9298212975317508284491),(1426,96768768655499),(1429,136905372336297),(1430,86871082541087),(1431,113260302065808),(1435,6715317454403549782043),(1437,9298194903193631940710),(1439,13208386729564038815782),(1440,623996742093032377854448730280),(1442,108202698242195238399959087),(1443,224308023345251),(1445,12765664862997775466522),(1446,139098825097246),(1447,100615985537171),(1448,9150638968851158327395),(1449,9298276032309361516649),(1450,100615985512601),(1455,120407127621665),(1457,1058449279075877039),(1458,8043492070650799120522),(1459,4612208486017445126173),(1460,927828395059970182),(1461,103366643605651),(1463,1135033560404377661),(1465,1080950781651591198),(1467,124806650757288),(1471,9150404784419448447030),(1472,1135007722015465502),(1474,500184299868763656465291255862),(1478,15235211379),(1480,10551929466762301792281),(1483,8855473096552094556231),(1484,8486322015906839584791),(1485,8855148803289835233310),(1486,8080516174183870578843),(1487,8486430102296889712670),(1489,1396179110363324438),(1490,8375664084311025746090),(1491,1139513522210095258),(1492,927840490828922958),(1494,63779392733266),(1499,7896044219949998620695),(1500,963870386016215063),(1501,343),(1503,1035926881885814886),(1504,9150620988537844391975),(1505,927827290380050463),(1506,1396163716931960863),(1507,188030649032726),(1510,94906506713487256041439262),(1511,11807051242930184871984),(1515,9334903784441547784225),(1516,1035914785915191329),(1519,103366643671197),(1520,139098825359393),(1521,1058470171944280203),(1523,4026925088),(1526,87421711753363),(1530,29058531360),(1531,1441220607819079727),(1536,8855419025868774957083),(1538,8043708243427744768027),(1540,8043744286519219970071),(1542,981871590655615111),(1544,7583686688),(1545,132504641413265),(1547,6973711525362110013470),(1548,9298240005716868702286),(1549,2312442300355490579888528234397719),(1551,1080962878159519856),(1552,111829881506892948957519927),(1554,108203104088588605979025455),(1556,8855491099955487432747),(1557,86447494243346119557873696),(1560,9298140900131283918875),(1561,2312442301262406305528384630046738),(1565,120408805466259),(1567,824252750724522122),(1570,71031291808897980798419078),(1578,12322934004626561294353),(1579,8486484144393913065499),(1580,842273747645841542),(1581,247610677356250354299502420008),(1583,981871590654828571),(1586,1360149213027319846),(1587,12483747926),(1588,139100771573917),(1589,6936818045460759527558),(1591,74962293200719308108980422),(1593,9150427321111833264248),(1594,9150301213174770221176),(1595,203417369329699),(1596,1085468127255675049),(1597,104580717400720310446309402),(1598,109412029908202684592807978)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568064 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cb219bc12f0e59 0x41e08382cb169e 0xbea165c4ff0e59 0x17ec15b437b82fa) (w 0x18b40838745020a 0x1d14082800d0012 0x21c3408143020e 0x24443c543818d4a)) (q (w 0x2f43bd839f8126 0x41c3a28381108a 0x1c5442f40bd8056 0x9fc2ad8055063a) (w 0x2f42d782bf0ba2 0x2ec39683d30b32 0x4141c088450126 0x15604381070e8a))) (q (q (w 0x3ec2d7813d0bf5 0x200a043c0550d8e 0x1e2c0438745027a 0x21e02a86c70056) (w 0x21c05ec44b0d01 0x20dc05e4087866e 0x158427f877b010e 0xac3c580550d8e)) (q (w 0x21c015839e820f 0x23c1c9808c866f 0x220c2e986f30d02 0x1e2c1ce8385066e) (w 0xac08380fb04a2 0x7b402a86c7010e 0x23e416831c811b 0x23405ec13d0179)))) (q (q (q (w 0x1ada046c0550d8e 0x1b1c015878b0772 0x21c046872d00aa 0x142425b87be820f) (w 0x23439683e90f82 0x1dec1c281070d02 0xac3c580870cae 0x21c60080b8810f)) (q (w 0x2c0401580550d8e 0x1dea046c055010e 0x23405487b70772 0xb2c046c0550d8e) (w 0xe141948b66820f 0x1e2c3e081070ef6 0x1cb401586c70d4a 0x41e02a8087011a))) (q (q (w 0x1b1c04c81690d01 0x300405c810700aa 0x21c580802b0d8e 0xf9417e410780aa) (w 0x1cb408381ec8597 0x7b60978107811a 0x5a43e085cd12f1 0x15435286c70f7e)) (q (w 0xca6083876b010e 0x2e219bc3030c6d 0x2a340f6872d0f6e 0xac3638c010652) (w 0x2352043c055010e 0x9f429d41ed84fa 0x1613e80048653 0x150a1c0c27d0a81))))) (q (q (q (q (w 0x9f429a439384fa 0xf1e13e8538873f 0x27ea1e4c27d07dd 0x9f455743e184fa) (w 0xfbe13e863487d7 0x3aa219c27d11a1 0x9f453e40eb84fa 0x110e13e87e88873)) (q (w 0x135a238c27d0949 0x9f4533448784fa 0x70613e81c08933 0x217c13ec46d07a5) (w 0x169a236c72d063a 0x18ac05b44a58b9a 0x135e09088088957 0x76a0d9c1210365))) (q (q (w 0x124c38244e98042 0xc646980308927 0x126a14fc29f03fd 0xe42f4449b862e) (w 0x4bc1a4800d073a 0x13fc2a7439d98ce 0x2f9a1cec12f073a 0x1642834509841a)) (q (w 0x23e047864a8a6b 0x14e63dd89710e85 0x14ee02e804d16bd 0x126e02f849b0c79) (w 0x2b427580a9011d 0x15061a48372811f 0x1acc5cd886d0d85 0x14ec24d804d011e)))) (q (q (q (w 0xe7402f831d00ba 0x273c223834a811f 0xe5c2a0832d011e 0x341ed83d90c7a) (w 0x18f449c834907ae 0x7fa047c0390692 0x161459f432d842a 0x220c25c82308693)) (q (w 0x8c604e8505121e 0x1a1a1a5ca4f0969 0x5e2020c3c10082 0x265428f417996e6) (w 0x17342d386cb054e 0x1c48a8af0872f 0x2f3435e439d80ca 0xfa4269894f0d6a))) (q (q (w 0xf4c2a68563046e 0xfa44a781368937 0x126c145828d05be 0x253a24dc3d30ac6) (w 0xa340bc82df07ce 0x1d0462a82f482f3 0x158c61586310e6e 0x181444185c707a6)) (q (w 0x141a17ac8ed0c1e 0xbd41afc2df06be 0x127c0bc828b046e 0x14400e800b0936) (w 0x2dc27984f700c2 0x10540e581af09fe 0x158c2e685a7000e 0x63403284fd07a6)))))) (q (q (q (q (q (w 0x19020bcc39d003e 0x4dc11084eb0132 0xa3c16f81f30abe 0x158c0bc816704ba) (w 0x2dc030805107a6 0x2400f818d09fe 0x2edc2984099873a 0x25c439d87370e82)) (q (w 0x169c2b185d30632 0x2dc2e683d31106 0x97414782df02f3 0x13320f9c4ff02ce) (w 0x112c448894f1702 0x18a427f8c2b02f2 0xd7c1e985630b9a 0x7cc00584b108f6))) (q (q (w 0x72c10280990d5e 0x2400384f7082a 0x184028801d031a 0x7c1ce84fd00ca) (w 0x25c43314099825e 0xc24452812a82f3 0x1a5a0f9c371173e 0x7cc39b86b913c2)) (q (w 0x141c08985e9066a 0x220c2b185c707ba 0x26405b800907a6 0x19409784fd09fe) (w 0x2a032c05100c2 0xfcc63c86ff048a 0xf6c384400b831a 0x4bc00584fd09ee)))) (q (q (q (w 0x7c04c806503a2 0x19619e81be8017 0x208407a80610bbd 0x28c04a80b70d02) (w 0xfbc1cf86c700e2 0x1d140bb82c10a7a 0xa92038c6f10f36 0x2c0204cc2a30066)) (q (w 0x14f205ec6c7017a 0xc2441440f5873e 0x6fe4d4872c8227 0x7ce48e881905d5) (w 0x91c122c26105d5 0x6c40dc843284bb 0xf4c2a682a51416 0x1aac2fa86a4851f))) (q (q (w 0x10641b28408854b 0x196217ac2fd076a 0x194432a865b061a 0x1d8c27f8147004a) (w 0xc7429483b705ea 0xee4027806100c6 0xbda17ac53309f6 0xbd617a82f78772)) (q (w 0x1a2a186c3dd04d9 0x55454043199122 0x12c4498435f82b2 0x51c326439d841a) (w 0x1aa44a886aa876b 0xb2c32b88910286 0xee42948533076e 0x10263f586cc87e7))))) (q (q (q (q (w 0x1ad220acc5f0d15 0x1f1a24dc6930272 0x2342ef449f8a5a 0x163409f8012811b) (w 0x12e622585068027 0x4e4152452985be 0x16602c831c8a5b 0x1322115c22b0639)) (q (w 0x227c06044a38946 0xfa429985ff108a 0xbd41dc83b70fbe 0x3061f982f71552) (w 0xec06188570a65 0x2aa406081090266 0xcfa060c3f305ee 0x21fa061c3290b82))) (q (q (w 0xc7217ac033006a 0x71c18e42f7844a 0xcfe535878e838f 0x29421dbc6f50639) (w 0xfce18e86cf0f96 0x14ee301882317b1 0x26c3918b370171 0x150e3c286bc8a83)) (q (w 0x2ba41c98b47060d 0x173c1a583a6860f 0x1af21a5c7d50a8e 0x1aec36186b90a2e) (w 0x153e04e8822874f 0xc722adc91112d5 0xd2c19f456195e6 0x3ec178433f8b9e)))) (q (q (q (w 0xae01585de85e3 0x222a112c2251101 0x6fe3d4860d037e 0x1aec35e881d0d89) (w 0x1c8c57d86908adf 0x174c53645af8136 0x52c10145c19106 0x15940a445c5829a)) (q (w 0x159604d86908293 0x138a280c3850a01 0x88c1b544e38c3e 0x137e26f80de8b9f) (w 0x1b322f8cadd14a1 0xe4c2f345f5935a 0x18e43d144018802 0x18ae44885d08bcf))) (q (q (w 0x1f22217c48b085d 0x195c05b462d89c6 0x21ac10685368c6b 0x227c3a446418e92) (w 0x190632086b78e96 0x3a41b487cd0c59 0x169c2ec854b09fa 0x19042e687a91106)) (q (w 0x1f1c163891c8c5b 0x112c3db46c18e62 0x13f4065862b0136 0x3b2065c6410c5a) (w 0x1ea444185d90ba6 0x32c076c0c1045a 0x1fec34840cb8e2a 0x1c1c22589bc8c5b))))))) (q (q (q (q (q (q (w 0x1b3e22586768c83 0x4842f986d1827a 0x1c8c320852a8dc3 0x1b841e985b109fa) (w 0x32e09080cb0e76 0x1f32320c2c703e5 0x16ba379c3d30b62 0x13ec05b83850fe2)) (q (w 0x1ea444185d90ba6 0x18dc4e645af89fa 0x16be2d787148c6f 0x1c8237ac44b0d0d) (w 0x13ec05b863b0b1e 0x13f439182410f1e 0x16be38a85af0e76 0x484301844b1785))) (q (q (w 0x1c1622586708dff 0x4f438985150ce1 0x2cb437080c1045a 0x9406586ff0242) (w 0x32e38a85af09fa 0x1f4228ac3ef0a79 0x5a43db8a6b0c6a 0x220c2a585d30d6e)) (q (w 0x154e27e85530e36 0x2e8c3c881691379 0x166427e872312e2 0x154c39d83d30b62) (w 0x16be054899e8aa7 0x17941c0830b14d9 0xddc07283a907fe 0x158c2e985db103a)))) (q (q (q (w 0x5a41e988830e96 0x1b5c39b87490ce2 0x2a409e899f070a 0x1cea1d4c0c1045a) (w 0x9405483a9133e 0x304116841d09fa 0x13404643a98aa6 0x20c2026c9f900a6)) (q (w 0x134273870501d2 0x48427e80250152 0x4f409c822d0196 0xea41b485530182) (w 0x13436785f2809b 0x1c540908553027a 0x242c16085d0809b 0x1ea410e821f0c1a))) (q (q (w 0x1cc43df82410abe 0x1f1a029c7a30dee 0x87c26f408d935a 0xd2a065c2c30582) (w 0x25443a5434b8152 0xea61ee83db1122 0xf6c35488350f8d 0x3640f9455387ba)) (q (w 0x16843a587330d56 0x83417685a910e2 0xf6c22488910966 0x154a2d4c63d07ba) (w 0x16a43a487310482 0x2322a9c4fd009a 0x14e3a480530a22 0xea442880a90a55))))) (q (q (q (q (w 0x107402984fb016e 0x13422e84fd0aa6 0xc3402640538e2a 0xbaa029c12100a6) (w 0x13f4012408d8196 0x17342d387fa8197 0x52c63286f08753 0xdd410984708aa7)) (q (w 0x1d2c10b893508fa 0x1cdc3a487430e8a 0x84e2e686010e7a 0x18aa1bac3db0099) (w 0x11c627e83750136 0x2a429583750d6d 0x1c5427d80b708e2 0x267c393867086eb))) (q (q (w 0x8b4054813d004a 0xdd427e80250182 0x241a026c715009a 0xafc2844375921a) (w 0x21ac4ad808c88e3 0x1e4c37487290482 0x151c2e685a70f5a 0x15fc43f408d91da)) (q (w 0x185412b829b08ce 0xb0416185450bfa 0x119a23ec8ed0c1e 0xd220dbc1b703ce) (w 0x157c23e819b0332 0x1aa20f3c3fd0ba2 0x1d24233c80f07d2 0x1f1c23ec5cd0b4e)))) (q (q (q (w 0x1a84225867c8a13 0x151645c855e8a57 0x10f447e8c5b08c9 0x5cc2588b3f08f6) (w 0x7e43a1873d03b6 0x1d122bec57d04be 0x14242a2857f920a 0x1a822d4c04d0e82)) (q (w 0x24140bb45fd87d2 0xb140bbc5fd07d2 0x1342a285090ba2 0x117c28446018b52) (w 0x14262a28601009a 0x17342d389710e91 0x180444f85088c03 0xee405b45098a12))) (q (q (w 0x30c41f484d68c03 0x18d61ed874a8c2b 0x1852383c509025d 0xf74355473587b6) (w 0x185431a80d90e6a 0x18560b4867c81b3 0x2dc30f809b0c59 0x152c2e685a70a66)) (q (w 0x16a428487071106 0x142429940d981b2 0xd6c01a80c28b53 0xd605385cb06e2) (w 0x30e20984110999 0xb4c03c86071865 0x23b42e8890f0a8e 0x16a405b80a906b7)))))) (q (q (q (q (q (w 0x1b5c39e850901b2 0x1c1c38d804d0e82 0x16a41de80b68823 0x26b4383871b0822) (w 0x9ac3c740d981b2 0x2f62208c0c1045a 0x4e435084cd8896 0x4f438245098242)) (q (w 0x3a437045a989ae 0x8b22d4c0d90b52 0x16a437080c104d6 0x1c4c59645a981b2) (w 0xce408946078242 0x18d609780248c5b 0x1332251c4dd0945 0x4842d480af009a))) (q (q (w 0x3a4382470781b2 0x4842d480af027a 0xc1c2e540e981b2 0x2c74411833b014e) (w 0x220c2ed85c70e06 0x8b41c388ed0bd6 0x1c0437f43078182 0xf342f38335060e)) (q (w 0x176c2e686190e72 0x1d2a183c0c11106 0xc1a19dc67102d2 0x3642d4870701d2) (w 0x2bc09e86cf009a 0x3a606c81210b52 0xc32183c4cd04d9 0x36607480d90242)))) (q (q (q (w 0xbba074c44b05bd 0x7ac4a1421f843e 0x1eea021c9090086 0x18c43d941eb935a) (w 0x1bb44ab86fa85df 0x1f021c3c14d02a2 0x13443c744cd92e2 0x19c22d4c4bf0f22)) (q (w 0xe6c1c642318462 0x10021c6c4c3097e 0x13c43a4440182a2 0x172e3a18741125a) (w 0x8ec1f1830f03d9 0xa04490843b0486 0x1d0439e817d125e 0x17ac2a387430e36))) (q (q (w 0xe04576430f91da 0x160c436803303be 0x1cda0efc09f014a 0x179e3a0873b0a62) (w 0xbec33846cf9776 0xcbc4cd46ed82fa 0x1d1448287488e07 0x1edc05486008e0b)) (q (w 0x2ac18a8c208c03 0x30840758a10862b 0xc0c53183728e0f 0x24bc3a088fb086a) (w 0xd342f443038eba 0x16a2085c00d0216 0x143a1a6c2411842 0x143e3b2876d124e))))) (q (q (q (q (w 0xa9a2a8c5510ced 0x108652482fb0842 0x16a6338809d0bcd 0x1d2439b84371689) (w 0x186a39ac7450e82 0x1ce602d896500c2 0x1d243e3850b0f1d 0x1cec28b87368a17)) (q (w 0x228446d8a8e8e9f 0x2423a8c6b50d86 0x24625b83b315f2 0x1d22246c48d05fd) (w 0x1d4e05b82318462 0xc720c2c1850639 0x74418e41cb8396 0x6360c6831c83a3))) (q (q (w 0xc720c8c1910639 0x7e4036406180c2 0x1a60fc806880db 0x762114c2290639) (w 0x73c18e41d983f2 0x16e02d831c839f 0xc72104c2090639 0x62418e4205840a)) (q (w 0x89e113831c8313 0xc72111c2230639 0x29dc18e475590f2 0x1d660fc8a428eaf) (w 0xc7228cc5190639 0x2a5c18e43338666 0x1d8e583831c8eb7 0xc72028c0510639)))) (q (q (q (w 0x67c18e476593ee 0x1e76578831c833f 0xc723d1cae10639 0x2e1418e47a5964a) (w 0x1f2e564831c8f93 0xc72274c4e90639 0x2e7418e47d1974a 0x1f560fc89da8fa7)) (q (w 0xc72353c1f90d4d 0x1bac18e47df98f2 0x10e0fc80428dd7 0xc72134c1f904d1) (w 0x311418e47e997c6 0x188e311831c8fd7 0x1dfa3f8c1f9119d 0x160418e477f83f2))) (q (q (w 0x68e0d1831c8b03 0xc723fdca790639 0x124c18e470f8e1e 0x12be257831c8927) (w 0xc72215c1f90855 0x286418e403f807e 0x2026444831c9007 0xc720e9c1d30639)) (q (w 0x214c18e481796c6 0x208645d831c9033 0x8ca405c1f91015 0x12c18e423383f2) (w 0xa6014831c8097 0x64a388c7110639 0x230c18e419383f2 0x17e02f831c9047)))))))) (q (q (q (q (q (q (q (w 0xc72384c7090639 0x35418e45258a4a 0xb9e173831c81ab 0xc72413c8550639) (w 0x1ebc18e4225844a 0x16de2db831c8f5f 0xc72000c0010639 0x76c18e40318062)) (q (w 0x1e663cc831c83b7 0xc721b5c36b0639 0x7e4236482991f2 0x11b629a831c83f3) (w 0xc72038c0710639 0x15f418e400b8016 0x15f62e7831c8a6b 0x8b218ec7390639))) (q (q (w 0x564540422d8182 0x30445581328b9f 0x124027861a8e73 0x3084202483592ca) (w 0x100456c440587f6 0x23b42cc85eb050e 0xa842c1428787a6 0xb4c10788ae8543)) (q (w 0x9ec13f80750492 0x14142cc843d09ba 0x5f41e982a7113e 0x92636b873d0e82) (w 0x2ac147c2a1051d 0x16640be827b04fe 0x1006457821107a6 0x9ec0558211051d)))) (q (q (q (w 0xf4c2cc827f115e 0x12a61be84a8851f 0x1b1c26eca1d0b71 0x22ba2dcc6c3120a) (w 0x2106163883f9172 0x16e4366870b0d8e 0x15fa2dcc0d90d6a 0x1d042e685a70f9a)) (q (w 0x1c2e48288928aff 0x15fc2e8880f02ed 0x18ba0bbc5cd0b4e 0x5da2bfc6570896) (w 0x5de2e685a70f9a 0xa9a423ca370c99 0x211c427c97116a6 0x5dc1fb886b0442))) (q (q (w 0x214e2dc85cd0b4e 0x214c42ac8b910d5 0x21541fb485392b6 0x5dc2e685a710a6) (w 0x17dc39f83ec82ef 0x10dc11084a88bef 0x1d043a287370c9a 0x1cfe03085de8953)) (q (w 0x214e02d890500aa 0x17f62fe81430c29 0x13740bb85b910a6 0x5a4482868089bb) (w 0x8b41e9859906f6 0x5dc2fe84dd02ee 0x241402a44dd900a 0x16c26e80610c36))))) (q (q (q (q (w 0xc4c1e445fd8b72 0x1e4c3d687b3058e 0x18a42fe87410dd2 0xc4e26e85cd0b4e) (w 0x2adc1a6841f054d 0x23b42cc860f0e9e 0x224441f43c987a6 0x153c39b45fd8896)) (q (w 0x19ca2a7c22d0ce2 0x174c1e985990842 0x22e428f44219106 0x10841848a490d0e) (w 0x169c2e985fd0a9e 0x19c11685cd1106 0x17f611588a68843 0x28dc29581450cb1))) (q (q (w 0x17f432c452b8192 0x1084295867d028e 0x16e40bb84dd0626 0x1d2c268865e8627) (w 0x22bc14d81fc8843 0x9ec2c389310e0a 0x7f61e9859902fa 0xa6c14382890ed1)) (q (w 0x1cd415081e90372 0x9fc05581fd00ae 0x169c2dc817d04f6 0x17ac1e985990b9a) (w 0xc4c22e845f11da 0x7f60bb822d09ba 0x1d043d68bf70f65 0x13742e685a703fa)))) (q (q (q (w 0x17dc1e441fd8626 0x2adc338844b0e4e 0xdec0be81fd09ba 0x8b418983d30b32) (w 0x147c37643c982ee 0x229c22586f5041a 0xdec0fe84dd0bee 0x14ae0bb822d0626)) (q (w 0x10022dcc2490e95 0x6e414d82870ec2 0x14ac2dc82a103d2 0x9ec13f80ab0792) (w 0x17341e985a70b32 0x5dc116845d02fa 0x1eca0bbc31309ba 0x5dc3a081b99082))) (q (q (w 0x119a0bbc1fd09ba 0x8f20f4c5cd0b4e 0x5dc3a481e907d2 0x88451b866083fb) (w 0x17342d387bf0a3e 0x7f43e382c70512 0x1b2c3a485cd0b4e 0xa1e0bb87bf01b2)) (q (w 0x1f1a14dc51b0d51 0x1d240fe83139082 0x12fa0bbc28702ee 0x242a0fec413081a) (w 0xb0c55b82c102ea 0x21b43a086e90482 0x5da143c2170512 0xeb40bb43c98ed6)))))) (q (q (q (q (q (w 0x157c1108846881b 0x2c0a233c6b50827 0xf4c2cc8ba302d2 0xbfc1f387e489bb) (w 0x304404443e78782 0xf4c2cc827703c6 0x9040fe82868113 0x88451b8662850f)) (q (w 0xa1c3e0452b8abe 0xf4c2cc85cd0b4e 0x2b2143c8ed0c1e 0x25242a584f114a2) (w 0x9dc3a587450d6a 0x13aa2dcc177081a 0x18064d686cd0c02 0x104c2dcc40d0b72))) (q (q (w 0x14ac3e0465f8e8a 0x10342dc865f135a 0x126e25b849a8a57 0x16e611685af0d99) (w 0x105232fc4b708d9 0xecc2dc82c7096e 0x1bb60bb840d0936 0xf741fc47058a56)) (q (w 0xf042d44735863a 0x25242e980670e6a 0x5dc206874b0e8a 0x16a6382852b045a) (w 0x4cc1fa85311539 0x301462b8a37134e 0x8b4448868b01a6 0x12dc39ac8830ba6)))) (q (q (q (w 0x16a43b0c0670766 0x5dc295870500b6 0x3044266452b881a 0x10340f185cd0b4e) (w 0x1d12266c6ed0a56 0x243a2d4c7410006 0x1a2c376c0d3134e 0x16a41208287058e)) (q (w 0x140c22e852b099a 0xa1e1e4840d02ee 0xe521e4c3c107f1 0x5f455b43958922) (w 0xf4c2cc87b307f3 0x1236060848c881b 0x18aa248c9ad0819 0x13dc1ca84cd896e))) (q (q (w 0x1dac0bb8287091a 0x139458a439582ee 0xa8c114869f057e 0x123648481af1286) (w 0x2ac07780050aad 0x243c2ce80990146 0x1cda272c3d30a9a 0x1ad2295c74115b2)) (q (w 0x179c04980a912fa 0x2b42abc3b30e76 0x174c1ca827709e2 0x1a2a2d4c1771106) (w 0xecc25b889108d2 0x16a4120848d135a 0x13dc0bb83d30a9a 0x20b40bc4469850e))))) (q (q (q (q (w 0xa1c021849082f3 0x1dac23485a909ee 0x155c0bb446982ee 0x1236234822d072a) (w 0x224420a805b0e69 0x1abc44185d3091a 0x11a41ca84f70766 0x5dc25b8177050e)) (q (w 0x12463a78740891b 0x315c4d3817d0501 0x9041e98599082a 0xb1c25b868b01a6) (w 0x1abc2468491081a 0xecc116839509ee 0x1dac0bb828708d2 0xa1e27d817782ee))) (q (q (w 0x14c35a84dd0be9 0x9dc14380ad02ee 0x137a143c7450826 0xb0c16081990296) (w 0x16642e8855f156e 0x23b430781fd07a6 0x218453541998482 0x10740cc8286872b)) (q (w 0xb0c04c428782ee 0x60c2b983c70ace 0x28c22084d506ce 0x141441985990156) (w 0x1ea41e9890f054e 0x1afc356822d0482 0x1b2c36381838d6a 0xa1c0bb8053083a)))) (q (q (q (w 0x1d4c0b486b686cf 0x103614383c78182 0x184079872f0b9d 0x904033890f134e) (w 0x2242079c3dd00b6 0x28dc069859d0976 0x3cc120890f134e 0x3ce2068367050e)) (q (w 0x1b32143ca3707e9 0xd9e36583e914f6 0x15ec06f815b0385 0x5c06fc3810aea) (w 0x3742c7859b04f6 0x3f40f985a701c2 0xd9c34482c5101e 0x904356841d08ba))) (q (q (w 0x3862c083c281bb 0xa4c07ec0c105be 0x5dc02986b501ba 0x2fb441d40dd81e6) (w 0x37a0adc05b00c2 0x2640a5801700e6 0x163c2cd8ab71746 0x5e17581f30b4e)) (q (w 0x2b4268826f0e75 0x195c3a5867107ba 0x3cc13b857f0896 0x201407940df8e92) (w 0x70c443874a8387 0x70e3a480df0d26 0x1bd43c8809d0729 0x19043f9885c83e7))))))) (q (q (q (q (q (q (w 0x195c1ee80ad03e6 0x5a137c2770afe 0x107422e88051122 0x70c137824102ee) (w 0x193200bc0f301ba 0x37c3498a37028a 0x1d1a06fc01701ba 0x24c04e813300c2)) (q (w 0x177457541c380b6 0x3aa0f9c1f309a2 0x1db43c785e50616 0x7cc360815107fe) (w 0x183430c83ab069a 0x16442c785d31066 0xf740e18ba30b2e 0x3ae22e82770896))) (q (q (w 0x54635581450cc5 0xb9a0f9c70d0d35 0xfd2137c5b112de 0x1842070c0c101c2) (w 0x5440f985dd04de 0x3843938a3709b6 0x37c40280eb1122 0x37400b822d00ce)) (q (w 0x5e0798177083a 0x243c11680a30885 0x304410b824107a6 0x1b1c35a86ad0d7e) (w 0x1d244ad874481bb 0x30443df40df802e 0x256c1f4874c81c3 0x3ac53d87c081d7)))) (q (q (q (w 0x38406f801712b6 0xb9422140df802e 0x52c09980d30b3a 0x24c0518ab703fa) (w 0x23b448785990c1e 0x386120822d07a6 0x147a075c3c701bd 0x16c42cc854d0f1a)) (q (w 0x38407540f3858e 0x5dc029801701ba 0x21543a440dd81be 0x1aa2075c0dd01bf) (w 0x1f1c21782e7901e 0x17342d3885512e2 0x3ae06e817701d6 0xa06055817b0501))) (q (q (w 0x46411e83a111cd 0xca41c0855501de 0x2640a681b10502 0x2c5415f859d0546) (w 0x101425f8389099e 0x153430781fd0986 0x11741e988ed0b32 0xfec120822d083a)) (q (w 0xf1c07540998086 0x5dc029809881df 0x3bc07580dd002e 0x38407986cc8133) (w 0x14c04c80dd87a6 0x3bc075801702ee 0xf2200bc1770e2a 0x13bc00b4053896e))))) (q (q (q (q (w 0x99c116401782ee 0xb1c27240998482 0xff461080990d5a 0x8b412088ed0c1e) (w 0x23604687b08133 0x1dc10e82c101e9 0x157c2e8814b0302 0xf4c2cc8ab71746)) (q (w 0x23b4307824103fa 0x1942e685a7043e 0x1bc40f387ac81d7 0x9040fe87a9123e) (w 0x1e52077c8ed0c1e 0x3e418c414b884e 0x9e42e540f981a6 0x9dc30f80b9015a))) (q (q (w 0x23b42f583d30ac6 0xb3c0f04177802e 0x38c4c780370ba2 0x1d1410f83db0e96) (w 0x1cf43a0875d0e86 0x1ea448f85cd0b4e 0x13743ca41b1802e 0x5c13b86c501b2)) (q (w 0xa0c3d641e180ce 0x19fc1d286a284cf 0xa8e06c88da8507 0xc2e0d883db0c01) (w 0x13c43de431980ce 0x23ac32c432989d6 0x3ac287434d8f66 0xff426187a9123e)))) (q (q (q (w 0xd9e12088ed0c1e 0x130c1bf805b06a5 0x28dc0f5834d07fa 0x90418c830b01f2) (w 0x5c1ed88ed0c1e 0x169c1ed83f70362 0x12dc26b41b18b9a 0x9dc06c814b02ee)) (q (w 0x1d0c3a088ed0c1e 0x5de39d8745002e 0x6c40bb80670d69 0xc2e17a8b1c82ef) (w 0x12fc1cd838b0382 0x183c44185db0986 0x119423f848111da 0x7063d4891f0672))) (q (q (w 0x70411d830b1469 0x31f419c84650902 0x220c2ed81770e6e 0x1d0439e87a9123e) (w 0x6c439d87430eba 0x17342d38745043e 0x7060f08177802e 0x36435e83e91799)) (q (w 0x9dc2d7879483c3 0x7040f0814b0d7a 0x153413b80670332 0x6c4476860f07a6) (w 0x1a6a0e0c1770482 0x52c35e83a9096e 0x6641fe84bf0546 0x9040f588ed0c1e)))))) (q (q (q (q (q (w 0x7040a5c2770362 0x7060338177002e 0x78600b83e90b59 0x15a4309890504ad) (w 0x17342d3821f03fa 0x904476860f07fa 0x1b6a12bc2c30582 0xa8e0a686e318fa)) (q (w 0x23415182570ba1 0x95e3d4891f04ee 0x130c27880eb1071 0x247c476860f07fa) (w 0x664075c2410f52 0x70428881e104ae 0x78600b81b102ee 0x1945d1818100e1))) (q (q (w 0x6dc52682eb04f6 0x157c3b480ef04ce 0x14440f087ad0f6a 0xf4c2cc85cd0b4e) (w 0x1ea448f88ed0bd6 0x7040bb8241002e 0x5dc00b814b00cb 0x9dc1b3808c80e3)) (q (w 0x3ac51b834c811b 0x7040f58071011a 0x5dc00b80650362 0x17342d3806507ee) (w 0x14c0b4823080cb 0xf9c06c4071845a 0x1c412080670f06 0x23b430783db045a)))) (q (q (q (w 0x9e4490408d802e 0x1b3c39b8309084e 0x5c3a087430e76 0x3be1be841681d7) (w 0x6943c18a371396 0x17ac44185c701b2 0x23b430780c1045a 0x2c420a5c241002e)) (q (w 0x28dc077c36f01de 0x20e40a583e702ef 0x6fc04680eb0482 0x220c2e3827707b6) (w 0x30400b88ed0c1e 0x1d22046c065045a 0x173430c80530842 0x1d420c0c08d00ca))) (q (q (w 0x5c32f81b181b2 0x3e44d341b780ce 0x3643a880f99746 0x23b430783d30b32) (w 0x70600b808d0302 0x78636284b70509 0x4e405480990081 0xb1c4994041845a)) (q (w 0x10412bc6cd0463 0xc1c05e85cd0c52 0x219c32d404183c2 0x102142c7670f56) (w 0xf4c2cc81c101f2 0x5c032808d0302 0x207404c87868083 0x16e43c181e10272))))) (q (q (q (q (w 0x90441c814b045a 0x23b4307808d036e 0x30413b81bf0302 0x5dc00b80650082) (w 0x6dc02081bf1072 0x8b404681810482 0x171c13b80650182 0x5c476860f1106)) (q (w 0x2eb2032c0890083 0xe8c0f684c304c6 0x10ec05580a318ca 0x1d14187817d11f6) (w 0x1d043ae892f0e86 0xf4c2c382770e7a 0x5c476860f0bd6 0xc3d540898082))) (q (q (w 0x23602080170f6a 0x267c06989a71731 0x22404688ad07f2 0x166413b8065045a) (w 0xbba020c04107a6 0x19612081bb07f2 0x1d14020804d08cd 0x22427780408113)) (q (w 0x23620e81988113 0x1b2a044c0410112 0xf9c05e804d0306 0x1360448041083a) (w 0x7cc54e82590dc9 0xc5204cc22d0aa2 0x2d2c01b80a308c6 0x220c2ed82a9133e)))) (q (q (q (w 0x8b41c28c771842 0x1bb401bc8ed0c1e 0x9041e985990132 0x16c51b83db0147) (w 0x1074038804d00c2 0x3620a5c0890082 0x10220bbc6b50936 0x2f41188181896e)) (q (w 0x52c35b40bd83c2 0x28a0c1c04109de 0x1664020841d01f2 0x18402d8a3707a6) (w 0x52c0c18089009a 0x2260a68552809b 0x1a9207cc1e30099 0x17441628c1107d2))) (q (q (w 0x1f020a5c0f9009a 0x7ac0dd86311002 0x169c07c82410296 0x3e600b804d0b9a) (w 0x1c1c01b414b80e2 0x8b4476860f0f12 0x161c10b83db101a 0xf4c2cc82410502)) (q (w 0xa7a01bc22d002e 0x1ed4456881505ca 0x2240a58241006e 0xf4c2c38041083a) (w 0xde07c8017009a 0x1d2c0298a090e91 0x173431487430e8a 0x10600b803701f2))))))))) (q (q (q (q (q (q (q (q (w 0x5c2e685a7179d 0x205201bc041006e 0x161c01b88ad053e 0x134020824107a6) (w 0x153407c80410236 0xde02683d30b32 0x24143a040418ed6 0xdc02087490e2a)) (q (w 0x11841b6404d8e8a 0x14e19684a706fa 0x3e602a805b0e7d 0x169c1fb884f093d) (w 0x46e02680170b9a 0x1d320a5c17b04fd 0x17440f483e90e16 0x60e01b804d0e2a))) (q (q (w 0x15b400d41998082 0x2b429e82fb1492 0x56c27d821f0d0e 0x22441fb86fb0f4e) (w 0x174c16382c10586 0x220c2e885a70b32 0x46c20e85cd07a6 0x66406c82770bea)) (q (w 0x127a00dc041009a 0x17342d383f712b6 0x10400b801b0306 0x1061f480ae8037) (w 0xa1a08dc0370036 0x1a8a0c1c16907d2 0xfd20ccc65b028a 0x7060b481bf87d2)))) (q (q (q (w 0x46e08d81830035 0x36436382570d89 0x5c3d48871009a 0x1343d48871017a) (w 0x2f600b811b0036 0x169c5e78a370ee5 0x28dc05e41e18b9a 0x8840a4815c83c7)) (q (w 0x147c4f284a3043a 0x4640ad82c70186 0x18a430c85a70242 0x63c0a840c98192) (w 0x7840f180c91122 0x127c0268387017a 0x5c08d801b0b9a 0x198c0a386868193))) (q (q (w 0xf0c19084388233 0x78c08c82c70186 0x1341c380c10192 0x6c2e68629093e) (w 0x2f407c80170236 0x54205ec0370ed6 0x203414140c982b6 0x17342d3816907d2)) (q (w 0x13410b83d30b0e 0x1a9208dc0bd002e 0xfa4090c6810286 0x6c08d814982d2) (w 0x85c4068bce8237 0x161c2e685a7009a 0x2f400b811b07a6 0x10cc055814a82a3))))) (q (q (q (q (w 0x279c2b5817105ea 0x1004458820f0422 0xb1c26082390c62 0x1e6c3e087b51852) (w 0x1664026803702a2 0xf4c2c380890a9a 0x5c00d822d0236 0x1c442a401b817a)) (q (w 0x76a01bc7490036 0x21ac026c173041a 0x1ec2038c01704f6 0x1c43dc86f703ce) (w 0x16641b085110942 0x7f43d4891f07a6 0xdc12088ed0c1e 0xdc046801b002e))) (q (q (w 0x15342258bcc80e3 0xf6c35e83d30f0a 0x36436580710182 0x662046c0370482) (w 0x308405183fd07d2 0x18402d8a370132 0xf4c47685990c1e 0x23403883db045a)) (q (w 0x1a2201bc017006e 0x1744162807187d2 0x6a046c0d90d6a 0x215400d409981be) (w 0x112c0e183aa8147 0x1ec43b6830905ce 0x169c2e980990146 0x14cc05685cd1106)))) (q (q (q (w 0xdc046871500ce 0x112c3c2408d84ee 0x30436580af0d7a 0x36401b818307b6) (w 0x1df40384037811a 0x1b140dd83db0d7a 0xdc06c80170d6a 0xb9446c889280e3)) (q (w 0x2660708714811b 0xcec1bd82cb0159 0xdc28882770e82 0x224c0dd85828157) (w 0x2ac40783e90d46 0x16642e685a70ba2 0x14dc01b801707a6 0x11f400d886b041a))) (q (q (w 0xf4c2cc80aa817b 0x37e0b482828157 0x205445882a118ad 0x2ac1f480df011a) (w 0x169c05e83db006e 0x5c1e985870b9a 0x2ae1da8670811b 0xfa434981430675)) (q (w 0x26404640df8a22 0x1c405e80df006e 0x1c611d82d6806f 0x5cc0ca827b032e) (w 0x8340f281db09d2 0x5c13b85d10abe 0x1cf436b83610a22 0x2361e985990036)))))) (q (q (q (q (q (w 0xc9404cca150889 0x6544908b3f032e 0x8340ed84e902e6 0x17442af82d1059a) (w 0x1b5c28183610942 0x17ac3a087430e7a 0xdc00b876b11da 0x1c205ec2770036)) (q (w 0x157c13d81e50422 0x1c61e985990ba2 0x46e0da820f0ffd 0x157c03882cd092d) (w 0x6c250875d0ba2 0x1cf436b85030a22 0x46c47685eb02fa 0x1d0401b83d30b0e))) (q (q (w 0x157a038c0170e86 0xd8400b8ab7009a 0x13600d83d30b32 0x1c603880bd0119) (w 0xfa4449404d809a 0x2adc026817d0ba2 0x1dac03883d30b32 0x13601b84ef006e)) (q (w 0xf9c06f80e10305 0xdc3b5804d006e 0x157c1678496806f 0x17ac2e685a705d6) (w 0x1d2c0be811b11da 0x1cf43a1875d0e82 0x161c00d84a10dae 0x13600b803707a6)))) (q (q (q (w 0xdc26680370d6d 0x5c01b81b080e3 0x195c27c80ac811b 0x174416388910dea) (w 0x1c4120803704ee 0xecc393875280e3 0x6dc11680c101d6 0xdc476860f00e2)) (q (w 0x12dc1d985f2817b 0x2340c080910706 0x23b430783d30a9a 0x2f41208071006e) (w 0x30413b84ec811b 0x32408c40df80e2 0x1c402d87608193 0x37c04680bd006e))) (q (q (w 0x1d2c44f804c80e3 0x14e2026c071006e 0x17342d3804d00ca 0x5c01b83d30b32) (w 0xc0c295404d80e2 0x17ac00d82770eba 0x1c400b803711da 0x1eea026c04d045a)) (q (w 0x1c4026806501e6 0x5c01b83d30b32 0x28c3b58748809b 0x84460d4065809a) (w 0x157c13d827f059e 0x16642e685a705d6 0x1343b5407187a6 0xdc42a87c6811b))))) (q (q (q (q (w 0x26b4026876b0036 0xb94147406580ca 0x1e9c3d988d902fa 0x210436640a3845a) (w 0x5dc00d803701b2 0x13405784b700ca 0x514349404d80ca 0x153c51b844b0c9a)) (q (w 0x19402680670e82 0x37e2fe80c8817b 0x13406f88410179 0x13600d803700ca) (w 0xdc3a582490e91 0xb1c20040bd809a 0xa3a070c7970f76 0x38405182c70186))) (q (q (w 0x18a40dc822d02fa 0x2f41e985870b9a 0x19400b80370036 0x2242026c08d009a) (w 0x13451882eb0cca 0xdc00d85cd0b4e 0x12e407e4017802e 0x5c00d804d0bfa)) (q (w 0x514225869280cb 0x17f41da864d0ce2 0xb1c1378714811b 0xf4c00b808d01be) (w 0x19402680370036 0x2364e8816e80cb 0x1d4c225889112a1 0xdc3a580170182)))) (q (q (q (w 0x1c52051c04d0e2a 0x5c06c80a301ba 0x5e01b804d00ca 0xdc00b83130e91) (w 0x5e02684ef0036 0x6e32d81470cfd 0x36400b84fd0d65 0x1eec3b98548806f)) (q (w 0x19600b80ca809b 0x28e348851b0e35 0x1b2a05ec0170136 0x186436186c7098e) (w 0x37606c80c38b9a 0x37206fc059026d 0x1a6a070c0bd09e6 0x19c07040eb874a))) (q (q (w 0x3f606c845281e7 0x19c079865f01b9 0x88402c864a81e7 0x1cb404d86910fb2) (w 0x37a08dc0170e36 0x19c08d84f301b2 0x46e27e80bc81bf 0x3cc00b80cb01bd)) (q (w 0x3ce00b885081bf 0x5c18f80d90ed6 0x37e32480de8297 0x37c36682c712a1) (w 0x13cc06c86cb0d6a 0x52c09780670296 0x94608872c81bf 0x7ba0a5c0df002e))))))) (q (q (q (q (q (q (w 0x54606f864f01b2 0x2fc05d8a6b0dc9 0x26e43ac415b8126 0x13dc1168b4f03e6) (w 0x18c09980d30d3a 0x13dc353815b00ae 0x220c2ed85d3045a 0x37402e814b01be)) (q (w 0x3760a5812f02a2 0x185a0adc0570565 0x15c02e8199169e 0x5145a7869282df) (w 0x1740ad864d0db2 0xf4c2c3816f00ae 0x3740a581510186 0x30c03180df01b2))) (q (q (w 0x1c8436540dd81b2 0x3742e680d90297 0xda441688d682a3 0x3720adc0d901be) (w 0x28ac3e3416f90aa 0x15c324816f0cc2 0x37c2e685a702b6 0x1b320a8c15101ba)) (q (w 0x36435a8649072e 0x19242fb415b81ba 0x9406e86d9169e 0x5440ad805d002e) (w 0x834260811882df 0x19244db80570602 0x56c031816f114e 0x56e0a880c101ba)))) (q (q (q (w 0x192438087030831 0x3740a880c102b6 0x5460b48be081bb 0x257c39688b90fb1) (w 0x1c6c04d8691058a 0x37427e80df002e 0x56e45c8be681bf 0x5c06e80cb01bd)) (q (w 0xae047802a8197 0x32c06ec4f301e5 0x92065c0cb0ed6 0x219439b40df89e6) (w 0x2b0c239416f8196 0x23dc08981cb066a 0xf642af8173041a 0x13dc27f80b715ca))) (q (q (w 0x1fdc06c86c30d72 0x5ce06580f304ea 0x5cc362861d18cd 0x1b1c36186cb0d72) (w 0x3cc13a87f701b2 0x13fc1d341738196 0x36406580f302e6 0x32c254874882e7)) (q (w 0x6063ed86a882ef 0xa945f383a50b91 0x17342d3831d1122 0x5cc0bb83dd07b6) (w 0x1f0c3f6876e8307 0x9d43fb84370c3a 0x198447587c6831f 0xf6c1a6804d031e))))) (q (q (q (q (w 0x2dc06581770306 0x5cc51b80f309fe 0x5de27f80f2809b 0x1cdc3a0863f0c99) (w 0x19520c1c0cb0e92 0x157c11086510a2e 0x19620c7ca370196 0x2dc51b818f1256)) (q (w 0x1360b9804d02ee 0x212402a87a50e7d 0x63402d815282ef 0x5cc026805502ee) (w 0x13cc05e404d81e6 0x13605e812f009a 0x1242ef40bd9822 0x13c05e805502e7))) (q (q (w 0x46c026819301c2 0x19340298742809b 0x18d2029c0cb0e6e 0x19402640bd802e) (w 0x38651b806581fa 0x2a0207ec16904c9 0xe40ff81af106a 0x30ec1a8411b96aa)) (q (w 0x255448087590c36 0x13401280c10196 0x213407e811b002e 0x13c06584f704ea) (w 0x85c00b804d004a 0x9409780e100ca 0x13208dc017009a 0x1f745e740fd81fa)))) (q (q (q (w 0x169c04480fd0426 0x9d42e683d3109a 0x46c07082170196 0x13400b8025025e) (w 0x282c0d78a8081c3 0x2d5418e80d300b6 0x3f60e080c9058e 0xfd45a7805b0c35)) (q (w 0x22a40c181c101fa 0x38406584f704ea 0x134012806500c2 0x5c012812f002e) (w 0xfa425d40fd809a 0x149c38c84da8237 0x5de1168b55050a 0x149c5a7805b0bfd))) (q (q (w 0xb1c0bb801b07ea 0x22a40c1811b0192 0x9403080cb04ea 0x3f40978017009a) (w 0x1340328017004a 0xf543ac40c981c2 0xe40ff81af1502 0x13401280cb16aa)) (q (w 0x46207ec931002e 0x169c0c180fd0a3e 0x9d42e688a9109a 0x24c402684f70382) (w 0x2f403280c901c2 0x1f741424065809a 0x22a4426882b00a6 0x32c116827507a6)))))) (q (q (q (q (q (w 0x3240328931009a 0x13401284fd01c2 0x13c0b94053802e 0x19606c86c700aa) (w 0x169c28f83e90f81 0x24c40a286a50b9a 0x1d1403280f90cba 0x14c02680d90d8e)) (q (w 0x5c026802509e6 0x2dc4d68354809b 0x1ad432b83dd07d2 0x1ad2029c0d90896) (w 0x14c34480d90a36 0x364149405381b2 0xf741d3812e80cb 0x5c35980650fca))) (q (q (w 0x32c06c80530182 0x5c0514037806e 0x14e01b844b09e6 0x19ba032c4f1006d) (w 0x1c6c04d8691026a 0xf4c2b184f3002e 0x19405b8053006e 0x37c01b8017162e)) (q (w 0x1d0a01bc017006e 0x240c35140538506 0x203c32140658cb6 0x169c03281bb065a) (w 0x1961e985870b9a 0x5bc60288591415 0x22440ad40a38196 0x2f602683db07ba)))) (q (q (q (w 0x2d3c02487210bfd 0x32601b804f009a 0x5a405b881d00a5 0x14e02682cb100a) (w 0x14c44885a10e95 0x36606587370e76 0x28c364805301d5 0x1284065880502d2)) (q (w 0x169c31480d90bfa 0x2f9a029c04d0b9a 0xfb444883650fde 0x2f42e680c900a6) (w 0x14e00b804d10a2 0xf2c28582cb016d 0x1d243c789590d52 0x15342ed80c900a6))) (q (q (w 0x17341e988830c52 0x14e00b8851017a 0x1b9436e85170b49 0x2d3c030805b016e) (w 0x2f401b80cb0cae 0x32c357862a8147 0x2f407980a309ee 0x151402640c9809a)) (q (w 0x83410d853481b3 0x19343a0875d0abe 0x9d42fc87f7009a 0x38606586d481bf) (w 0x203c44985170d35 0x3842e685a70ba2 0x1d6c06f84ff016e 0x28c02680530192))))) (q (q (q (q (w 0x28c31580bd01e6 0x32607984fd01e6 0x1d2407980a30535 0x28e07984fd0192) (w 0x5e2064c2950c99 0x3241f485cd0b4e 0x28c2e685a700a6 0x190c28086628193)) (q (w 0x85432686550b66 0x1d0a06fc89117ce 0x1cdc39d87410c5a 0x37c02180650196) (w 0x13dc27f80b70192 0x3cc0518053009a 0x10e07984fd017a 0x198410a80c90301))) (q (q (w 0x14c05180430e92 0x112c0a3866a8087 0x1845a7805b0f46 0x14e01b8017004a) (w 0x30ec2f181450f45 0x342032c06100b6 0xf14016807d051a 0x16c17b8229022e)) (q (w 0x2d45aa8a2f114e 0x14c03285fd07ea 0x9401b804d00c2 0x1412016c0170086) (w 0x5840af81630b76 0xdc5a7804904ca 0x112c00b8043004a 0x24c099803900da)))) (q (q (q (w 0xf7444185d30ab6 0x10c065822d005a 0xb94458404d806e 0x13c055801b101a) (w 0x34c1a88759009a 0x156c04981330072 0x220c1e985d30b0e 0xdc065822d09ee)) (q (w 0x10c1ee81c90896 0x10c01284fd005a 0x13c63a401b802e 0x6c34281470cc2) (w 0x10c0128b4f0896 0x1e4200dc037002e 0x5a4448826b12a2 0xdc3938b5501a6))) (q (q (w 0x5c0218025045a 0x12441d402d8036 0x224457c89511876 0x9406082650786) (w 0xdc01683f5002e 0xfd2016c01b0086 0x13c09989df0e4e 0xdc00b8025017e)) (q (w 0x1a14393850a806f 0x50c31485db0a9a 0x1aa42e6888307a6 0x6c01b802d047a) (w 0x174c2ad401b8086 0x37400d402d9106 0x5c31a80d88037 0x6e14c80178036)))))))) (q (q (q (q (q (q (q (w 0x144c2b0829102b1 0xde00b805f068e 0x14cc36383f30ef5 0xda021c0170e5a) (w 0x5c1a3856109ee 0x5c1ea8856806f 0x1342908a88809b 0x38c3e3404d802e)) (q (w 0xd6447040538f62 0x173430c87b90f76 0x1f606084ec80cb 0xd4a029c0530f7d) (w 0x29cc15e85191192 0x38c36640a3802e 0x2d612580168157 0x5a05bc24d002d))) (q (q (w 0xb6c00b40bd849e 0x32616c8016817f 0x5a065c1cd002d 0x74400b40d983aa) (w 0x37e21f801681bb 0x5a070c111002d 0x40c00b40eb821e 0x3e6086801681e7)) (q (w 0x5a07ec109002d 0xab400b41038562 0x3fe07f80168213 0x5a07bc0f7002d) (w 0x3ec00b4105820a 0x43615a801681f7 0x5a087c2b9002d 0xadc00b41118576)))) (q (q (q (w 0x4661708016822f 0x71208dc2bd002d 0x6c12341358036 0x56e1298016828f) (w 0x5a0b7c1c7002d 0x95400b4173839e 0x5e6128801682ef 0x5a0c0c2ab002d)) (q (w 0xabc00b418385ba 0x6564398016831f 0x5a080c01b0201 0x9cc00b419990ea) (w 0x6de3aa80168363 0x5a0dcc2f9002d 0x146400b41bb911e 0x70e45b80168383))) (q (q (w 0x5a0e2ca95002d 0x2aa400b41c78f3a 0x72e20d80168393 0x5a0e6c5e1002d) (w 0x2b2c00b41cf8f92 0x7565d3801683a3 0x5a0edc7d1002d 0x6c16b41e18fa6)) (q (w 0x79660b801683c7 0x5a0f3c6eb002d 0x1fac00b41e984d2 0x7f6635801683d7) (w 0x5a109cc73002d 0x210c00b421b9516 0x87e41e8016843b 0x5a110cbdf002d))))) (q (q (q (q (w 0x188c00b4231876e 0x9064d980168473 0x5a0a0c141002d 0x1dfc00b42478fe2) (w 0x92e3e280168493 0x5a126c67b002d 0x1fec00b424f8fc6 0x94e4dd801684a3)) (q (w 0x5a12ac70f002d 0x29bc00b42578926 0x98e377801684b3 0x5a132c4af002d) (w 0xfc00b42698856 0x9be4018016807f 0x5a139c817002d 0x202c00b42819042))) (q (q (w 0xa165b580168507 0x5a143c961002d 0x265c00b428d8c4e 0xa565168016851f) (w 0x5a14cc857002d 0x212c00b429b8ac2 0xa862628016853f 0x5a151c885002d)) (q (w 0x45400b40298052 0xaa636f8016822b 0x5a155cbd7002d 0x6c24c42ad9046) (w 0xac63848016855f 0x5a159c525002d 0x29cc00b4187830e 0x35606a8016856b)))) (q (q (q (w 0x5a15bcc69002d 0x89400b42b9904e 0xaee3d78016844b 0x5a15ec5b7002d) (w 0xc400b420b8416 0x49e09380168063 0x5a160c845002d 0x316400b42c38f32)) (q (w 0xb1e1788016858b 0x5a165c38f002d 0x6c12e4017903e 0xb3600d835a84bb) (w 0x30ca0efc01b03bd 0x6c03842cf8036 0x1cb43c0864a8037 0x1dc3b884c280e3))) (q (q (w 0xa8203ac09f00ea 0x1de15c80df0722 0xa863dc83d10f8d 0x1f0430f80a90599) (w 0x1cb4378879b0f5a 0x61a166c3d30ac6 0x9c414542d189fe 0xb5e27f86ba84e3)) (q (w 0x1dc43998b7f0979 0xb6e0b382e285b3 0xbb216ecb510f61 0x68c41442e18b62) (w 0xad408d87110022 0x1d8a172c2250532 0x782173c20d05e6 0x61414542ef88e2)))))) (q (q (q (q (q (w 0x432178cb410eea 0x33c08b42f9857e 0xc0e1e985b105f7 0x2bba183c0b70c65) (w 0xafc087430b8ff2 0xa440ab430f85d6 0x1ee2189c1b90236 0x3c6150876d01e2)) (q (w 0x1ca43918c7d0e3d 0x1e2c63e87688543 0x23fc0e343158f5a 0x1d7c0d2878a8633) (w 0x13dc1c28319034b 0x13ac0548070863b 0xc640e081c680e3 0x2d9400f821e863f))) (q (q (w 0xcb660c89068643 0x13dc24286e704a9 0xa0606e89090502 0xa1a18fc4f7063d) (w 0x45a143c3d30b62 0x82c276433b846e 0x16c03082ac869b 0x66434186dc86ab)) (q (w 0xd6608280fd01a6 0xd6e033831f06a9 0xae427683410595 0xad42fd824e8597) (w 0xae2165c2910596 0x1be21a0c0dd11ba 0x1ac1ed8aa5044e 0x164c13782570022)))) (q (q (q (w 0xd040518299056a 0xb2c27b84ed0382 0x1f841d7835280d7 0x2414c81c101ba) (w 0x1da035c2cb00d6 0xdc18984070522 0x111c3f440a3811e 0xf7415941cd839a)) (q (w 0xab401088f703e2 0x37412883db039a 0x1de0b980768043 0x4da0e6c1ad121d) (w 0x132c08d407180e2 0x1ac010840700ee 0x6e408d81570cda 0x1ac010840700ee))) (q (q (w 0xd4c265830280ef 0x28c0108077000e 0x68c259406b80d6 0x1484158871100ef) (w 0x954128826f056a 0x18ca0d1c4f701ba 0xbf427642ad8302 0x2ac36242b387ca)) (q (w 0x38c3c440ab8d86 0x14a071c7870f22 0xacc0d7806508be 0xec416440538346) (w 0x31bc14882050966 0x1ac0d180530593 0xb2e63e8b3a80a7 0x21c071806506ea))))) (q (q (q (q (w 0x17e415981af065a 0x1ac0d1805304ea 0x17f459742fd8572 0xbf602982b905fa) (w 0xc52071c0e30f15 0x38c03283750596 0x9d42fc81af065a 0x31f435e42cb8346)) (q (w 0xc5636186c50d72 0x2d040b3825b05f5 0x24165855f041a 0x14c2e685a705fa) (w 0x1ac0d1816f0566 0x68e2fd810e80a7 0x150c359405380a6 0x14cc0d680d509d6))) (q (q (w 0x73e0e788ee81ab 0x14c035816901a9 0xace05e81d481ab 0x14cc056805900e1) (w 0x1c602982bd057e 0x1a4439982d505d9 0xa4403842cb8136 0x1c8c0e7873280e3)) (q (w 0xbee0298532839f 0xb340e786950159 0x6bc02982fb015a 0x1ac038835701aa) (w 0x113a0e7c17301ba 0x1b3435c86bd0c16 0x1c40e782cd8d8a 0x3740d7806b01aa)))) (q (q (q (w 0x15040b481ac80e3 0x2b4441854b14a2 0x5a43fe40d58a66 0x267406a86c30d72) (w 0x1ac159859f0452 0x1c4299816f01ba 0x36c2b240d580a6 0x13ac0958a511812)) (q (w 0x36e441854b015a 0x1b0c35c889b0225 0x2b45a0899d01b6 0x8a433a82388227) (w 0x14cc06a8113041a 0x1ac06e816f00e2 0x17c189405380a6 0x1a444cc871e80bf))) (q (q (w 0x1ae391809b0e56 0x2b2029c0530345 0x2ac36340718772 0x16409581368157) (w 0x220c2a5805301a6 0xae407583b081ab 0x37406a84ed0522 0xcf407a41cf80a6)) (q (w 0x2934241807b0476 0x23f45d684bf10fe 0x1b3446d86b91142 0x1b0c35986cb0d8a) (w 0xf6c09286ad0d7e 0x34c07582b9002a 0x9d43fb8053035e 0x3740e788ed0c1e))))))) (q (q (q (w 0x3d6150872a802b 0x176c2a584e300e1 0x2e407a87b71106 0x9d42fc831501a6) (w 0x6bc06e81cf002a 0x17ec086401580a6 0x1ccc293872c80e3 0x13b207ac7310e56)) (q (w 0x73e27b84790686 0x17342d380150461 0x69c0d088f6802b 0x69e2f682e28343) (w 0xae211cc0d30255 0xa86075823b8522 0xa8432482050225 0x14c0b780d50a66))) (q (q (w 0x8fa089c287002a 0x1dc17380bd0362 0xa1c203811301aa 0x1de00a805301a6) (w 0x7c417180510bd9 0x15f411383be81ab 0x169c43482ca8227 0x43411b812b0ab2)) (q (w 0x2b410680dd01aa 0x10dc2f740d58a66 0x1b0c36587170d9a 0x10c05680d50363) (w 0xac430d83fb0a66 0x3ac0f0820d07b6 0x14c06980f301c2 0x10e03b80dd002a)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,72846303838283764163731502),(1,62129319632943),(2,1805962143481282566),(5,129204898291758),(7,981883686357368922),(8,98967590600851),(9,5829828732011913723937),(10,74961887138122916543447072),(11,139100167577754),(13,2535583481010590713603295122047008),(16,1058466319291007022),(18,12214255649),(19,824251650810216583),(20,711648458804830238),(21,1080984320984793200),(22,8486484171882576404502),(23,792725903595675788),(24,1040426082593824814),(26,3724368744993824620565539639631365104503808018),(27,1058472370967797806),(31,131953677172782),(32,139098825048097),(33,5030631863957349638692624862134304),(34,8855148803290573307934),(37,9731924014),(38,76473302833716164667195507),(40,9731891246),(41,74961887138122919160692768),(42,131952066846832),(44,13892722734),(45,10671448110),(47,932338591689752622),(48,10671415342),(50,76171477301774766809440362),(51,13892837422),(52,711647915223859247),(53,104580717454789900360925215),(54,927820697337643055),(56,11946770464),(58,916146359717950851494646571027),(59,74961887250726104252923936),(62,1117019163639832609),(67,16107331696),(68,166042362306595),(70,2535578530763325079249585648762914),(71,14698537099),(72,138555176501278),(76,2434166482744992814041768730624034),(77,12215099446),(81,8486488676034577055790),(85,623994323983120677579142807582),(86,14362787926),(87,86871888511009),(88,70730646661362233630933022),(90,12282405043),(91,12148170899),(92,17594266632214),(94,12148170866),(95,16980091061),(96,1761313),(97,1117024664419549214),(99,86446867058562757462065183),(100,12685058205),(101,15772000427),(102,7896026205551488925727),(103,21476384800),(108,15771984011),(109,981902378725015583),(110,15771983918),(111,98415552807026),(112,14698111115),(113,623994323983120710564492034090),(114,1288079527045750803),(116,86871955865633),(117,14698111123),(118,63228025774111),(119,33800949914435241425996497315494789556624027148338),(120,7342856273263739399358935544504362),(121,14698127515),(122,623996742056138863314656002102),(123,10671595675),(124,14698143899),(125,10537361555),(126,10671579275),(127,10537361547),(128,86322065752154),(129,12013887643),(130,10671579283),(131,131951261278320),(132,12685041819),(133,8670956120620299018355),(134,12617924778),(135,12617859226),(136,103366039781530),(137,581901338414182159561507610670),(138,16980041901),(139,12617924762),(140,16980091037),(141,11946770586),(143,68727597850653),(144,1080949682677350433),(146,2147737626),(147,8523359626942741372974),(148,270233571908861974),(149,157232310509594),(150,157232310509590),(151,1499250),(152,19194405015),(154,1342130966025822218),(155,1080950781651451934),(157,139103926280399),(160,1080951332146298992),(163,1378131176279400466),(164,139104327958561),(165,15201234141946013024286),(168,16979836961),(169,91819019944070),(170,94018043199622),(171,98416089710726),(172,124804368777350),(173,12282388594),(174,14905419600110310195234),(175,92918531571846),(176,95117554827398),(177,99515601338502),(180,2072729),(182,5839142934),(183,11611234350),(184,194621209362531),(185,11476754478),(187,12013690994),(188,12282388627),(192,12685041835),(193,12684992669),(194,100616656707630),(195,117661637206151),(196,127004935774254),(197,7505070978810781671668024774901776),(198,100616522227758),(199,12684976283),(200,127004801294382),(201,131951059394592),(202,10671562899),(204,87421577379930),(206,846825948315760488369074667635),(207,101716235460654),(208,93469830881326),(209,11409768480),(210,59487983443238640430624668910894342234),(211,76171181924154666487349392),(213,1116979579208007713),(214,963870386419859479),(216,343045836792523123123123189225219470786590),(217,932345738648887327),(219,129758144315438),(220,93468824330354),(221,9298240006267967193242),(223,139098422640673),(224,819739803905843246),(225,103366375194771),(226,12617769114),(227,8670987648019867975726),(228,14429708435),(229,100617327837352),(230,7896026205551489114162),(231,74962071821763378284937331),(232,120410080772243),(233,1058470171138678830),(234,139100369076378),(235,34155954825249060334985233),(236,1053936882281431087),(237,1022418831782789166),(239,262474420197709230964178378775),(240,986385086827159598),(241,307039355139001662269479469084),(242,851272699154243614),(243,846777345595457582),(244,57128497300358411217584175),(245,8670793958046955520046),(246,264949393471234821048244518918),(247,1080950775141892126),(249,981870490338148385),(252,8855473083357954695190),(254,846777345595490438),(258,11879669806),(259,1671368),(260,11476983854),(261,14429708334),(265,1116980129165262968),(268,6107578442),(269,87421577379868),(270,927827845304074318),(271,124805107114118),(272,12617769117),(273,97318390079534),(274,1085493966248714286),(275,97318121644078),(276,132503030800430),(277,132503030603822),(278,704545),(280,175933269327904),(281,131953543487535),(284,157240564908063),(285,113810930286638),(286,1139547055636545569),(288,1135006074090520730),(290,175925417631776),(291,1053940179675463727),(292,8633769856713981050927),(293,100616723710066),(294,8043591158639566766236),(295,846776797584769139),(296,129205233991726),(297,129204562944139),(298,129204562903086),(299,1058470168857100334),(300,1053962723153600659),(301,819754100241612915),(302,11807294338350325170194),(305,100616723710103),(306,851277097871843374),(307,8855491124144945102947),(308,1053945678844493871),(309,63228026216474),(310,120407127719969),(311,129758144512046),(312,344406966260216775058047412409662939775091),(313,129205234171950),(314,424),(318,3691298838),(320,76473450479741194204725294),(321,1053962723153567791),(322,12617703571),(324,175929444237359),(326,8670789457197181001843),(327,129205234032779),(328,13892640814),(329,10604453918),(330,120410617757855),(332,819748601005752435),(333,129207784521774),(334,2072776),(335,132506923581613),(337,1139510772894089331),(338,9298276037809067155484),(339,991336),(340,981888084269580444),(341,1139514620178006049),(342,5132063720527541229725601855004787),(343,16322417255883433553510406),(344,1135039063265132590),(346,12148097178),(347,16979845277),(348,94018043166766),(349,71032435610597398697558062),(350,846761401334513710),(352,10671595670),(353,711654506118783006),(354,100617327558790),(355,12147990675),(356,614091105900292572028767395886),(357,11807051214339392798752),(358,623994323983066660774779109406),(359,282280554353289553171869614098),(360,13893034119),(363,100615917846558),(364,7505115550092952816780514607906870),(365,1135011021490299036),(366,9150639029324633497699),(367,86871620321313),(368,238048294338592),(370,72846266953803915175288878),(372,21475328048),(373,21475328032),(374,175925887369248),(375,8080525178083247243296),(376,343045836812815443501566690359688878538798),(377,26390426804250),(378,58830448975883),(379,132503030833198),(380,11946770493),(383,2040012),(384,1671321),(385,11946639392),(386,108203325476538537428508710),(387,5132063720527541265754398873772147),(389,5132043911671826842771677682745459),(390,14698135585),(391,175933270212640),(392,126458200121478),(394,7342811701981568587523265040564254),(396,8670987648019868114990),(397,8560329705973458714759),(398,3992170990526472480853507570258210755042762798),(399,71032878386531351086915630),(400,8375803681054724907146),(401,30239724167190),(403,15503638614),(404,1121496366464630815),(406,623994323983120703967422169130),(409,1040428282355720238),(411,13893214279),(413,12617728051),(415,127248593081348227099713558),(418,1085496717511073962),(420,517972787999858726),(421,15532703508846111809567),(422,9150620988540462194734),(423,1630361895557537869),(425,8634062630277010899082),(426,1058433333942173742),(428,927828944815702123),(429,71032878386518155404197934),(431,8670951612621752713350),(432,16980517037),(433,130306021105862),(437,8671005642625155178542),(440,183623744045126),(442,579425459663894030720105799722),(443,4612231017210795745367),(445,11437445244293988343833),(448,1823976541990764550),(454,916177787546131378791088799762),(457,1841990940500246534),(460,136905372565680),(462,129752036155439),(463,1751918947952836614),(470,2072825),(473,2040027),(478,391843406298734618),(479,98968060395688),(482,6641602578040793202721),(485,1558308699096408090),(486,190221619118106),(487,1558295504352788506),(489,432),(495,139102919393461),(496,14942272545964605792262),(497,3154460710),(499,16711401505),(501,255045873156951779398740230154),(503,14351814606019314769930),(504,1396179110094872614),(506,85772108693537),(511,194620672491619),(513,15705333875),(517,16645005501),(520,9150566911257119825946),(529,1080990366620311584),(549,1286297),(552,136905372278929),(554,1666451723256750181),(555,5756041752418271371295),(556,614091105900306089425457766568),(557,136355549880488),(565,1116979572227964958),(566,932331994753646625),(578,15235178610),(579,1393953121746632990587091135090559083788517382),(580,14315231909132372639788),(586,1117025214175748296),(590,15906717885),(594,321),(597,963874235381686358),(602,25233924212),(603,2039965),(612,206716307144808),(617,139098825056289),(621,1116978479159509025),(624,104576326629737570555781146),(625,470998320466051795553780915749505871372314),(627,47758325767883441664434204),(629,2147737622),(630,1117019165787865203),(634,26390426804246),(635,15436898419),(636,47832447205401),(642,991348),(643,86871888756769),(644,126450682568735),(650,2028377149487147582856308617043978),(651,517970588104056911),(654,16175136817),(660,10604380193),(662,76171477301731878137765919),(663,517972787932479526),(664,103367400792108542871592982),(665,1761394),(669,69520835398051855727861782),(671,65893098771575330949005467),(674,1974304),(675,3449143),(677,3514655),(684,3383583),(685,103371644061222677013782550),(687,393248),(693,3187043),(695,70730204191729133478862878),(696,3186987),(699,3318099),(700,10402136095),(705,56628540203050),(706,359),(707,3547439),(708,3186995),(710,711649014735487006),(713,129207784546474),(714,36574175471412439111032854),(716,3547447),(719,98967590625448),(721,1135020366264647741),(722,1035908187906162790),(725,1558330690402738255),(728,3547457),(730,9298239943588489093232),(734,981870490875019297),(735,9335169523759611019379),(736,63228026216518),(737,57493857411620293063866376159171895322),(738,20267261987),(739,3514703),(742,413),(744,491552),(745,3514711),(747,9150639022733872717976),(748,3416411),(749,3514715),(751,1080944184179867760),(756,8080637785666051260531),(757,3449191),(758,131953543487632),(760,391843406701395999),(761,981871590655082529),(763,76171477306278916193378460),(764,3481963),(765,1548320),(766,16174424110),(769,927828394858102817),(770,7505115550092362133623752429551632),(771,1085481319917690911),(772,1504261105521393743),(774,3416435),(775,3449203),(778,139103656787992),(779,1053922586415644778),(781,9298240006262598221958),(783,10551929453568162258970),(784,85771570913305),(786,896306371617738378730550288463),(790,481941791085092943),(791,9335169526511544483992),(793,626472622134709627167352127603),(795,128657491878086),(796,25233924197),(797,1396163716932059167),(798,1794248),(803,16175136973),(804,16980517071),(815,1121510117272305697),(818,1638557),(821,684627416971264024),(826,12683968544),(838,927828394321231905),(839,9335151511563211866289),(842,47832447057951),(844,7018293144695921463842028973703194),(855,9335137998015014060238),(856,9298240006267967348906),(872,981871036469616671),(878,927821796849270862),(880,119852807495711),(889,139104396075040),(892,132504842797225),(894,1135006073687965820),(895,113254932422687),(904,1085466478256726062),(905,132505043935377),(906,1892466),(907,7261716728910819167369514036420638),(910,2028456387322359838346022978994186),(912,226515569549344),(915,1794201),(924,6715330999843625779233),(939,1049465718582886446),(946,792727003308638254),(949,2039922),(952,8634112154473641828406),(955,1053969871657287846),(961,7505070978810781734718419558088734),(962,64683361205123622986244126),(975,1630431714076123171),(976,8855256894083166822423),(977,87420972679184),(980,416),(997,99516473819182),(998,1441290985154633760),(999,347),(1002,128654404575279),(1003,544997684231397408),(1007,1085468126920122414),(1008,579422134970316159343226077299),(1010,86871888822305),(1011,3154452512),(1018,74962403881174953736159346),(1019,3481959),(1024,175929444130848),(1026,16980517099),(1027,5839044630),(1028,132506654679086),(1032,8634062628074497925234),(1033,2040035),(1036,8486322025807008301102),(1037,481935193746874447),(1038,517972787127312463),(1042,963850593868234838),(1046,3154378769),(1047,8486322008206566809616),(1048,2080587798),(1051,34759975013172765759062041),(1052,7505070978810781986970028349177906),(1053,1134987379708313724),(1062,3481903),(1064,12214755382),(1069,69519064483545852848431127),(1071,8855473083357954695207),(1073,247718872374042646),(1075,508963388580814865),(1077,8120565792),(1078,56628540211247),(1079,810742502202212376),(1080,3416445),(1087,58830449360938),(1089,428),(1098,311),(1099,8634112174271494750287),(1100,1135035759427665981),(1102,7600878261331420241946),(1103,8389599347),(1104,8633787858466026315806),(1105,702640715096104976),(1107,1974448),(1111,491568),(1116,1974321),(1118,1035945575932575944),(1119,3948067150369521066031),(1120,1135037413930401981),(1122,238047421792273),(1125,1010267275345448851108805279782),(1133,9298275992726473170974),(1135,136905372541104),(1138,8053899350),(1142,420),(1144,13651153631026661179442),(1146,1053941280395296874),(1147,96768433111086),(1149,13208332681418425950255),(1150,517973337956999210),(1151,129207784136843),(1152,15772434571),(1156,1139543212648317098),(1159,3691397142),(1160,63228026216470),(1162,1859767),(1164,116009148301459),(1167,3416427),(1169,132506990731465),(1176,131951059410991),(1185,139104396075184),(1189,233649442512938),(1190,74962034856219285826510962),(1192,68727597850684),(1194,136353804820632),(1197,66528037167136),(1199,62126433886240),(1203,26391433527334),(1206,8486186851289478258712),(1216,4612167953620597465117),(1217,1135007165749575709),(1221,175930249314333),(1229,138554640253160),(1232,136905037275306),(1234,235851083202582),(1249,1441220608355901472),(1250,1035948325181448397),(1251,86441553801710807428620317),(1262,132506989830176),(1265,15053083657681976754216),(1267,14315123789751940145186),(1271,43432857034774),(1276,1080950781652107297),(1284,14020088512500852465771),(1287,2072781),(1289,1085496717980950733),(1297,981863889644036127),(1299,14905419600110645796898),(1303,1646745),(1307,10671497262),(1315,13651153627726985224245),(1316,1540278906014588953),(1317,129207784562827),(1318,13208413748962376736809),(1320,1288077325875019807),(1336,100615985512595),(1338,819754099772031030),(1357,1135011021960085660),(1359,98416425255046),(1366,1058470171944542378),(1372,487304290122605574901487157182466651111458),(1374,810742502202261534),(1378,963870386017198219),(1379,75264229273503114548084790),(1387,1896063275570085919),(1399,9335151511563211866284),(1403,1053962723153666195),(1404,138553096478876),(1417,139104932315166),(1422,1558304301049831450),(1424,623996742093032377855321178280),(1425,9298212975317508284491),(1429,136905372336297),(1431,113260302065808),(1442,108202698242195238399959087),(1445,12765664862997775466522),(1446,139098825097246),(1447,100615985537171),(1449,9298276032309361516649),(1450,100615985512601),(1458,8043492070650799120522),(1460,927828395059970182),(1463,1135033560404377661),(1467,124806650757288),(1471,9150404784419448447030),(1478,15235211379),(1480,10551929466762301792281),(1483,8855473096552094556231),(1487,8486430102296889712670),(1492,927840490828922958),(1494,63779392733266),(1500,963870386016215063),(1503,1035926881885814886),(1504,9150620988537844391975),(1506,1396163716931960863),(1507,188030649032726),(1516,1035914785915191329),(1523,4026925088),(1530,29058531360),(1542,981871590655615111),(1544,7583686688),(1545,132504641413265),(1551,1080962878159519856),(1554,108203104088588605979025455),(1567,824252750724522122),(1591,74962293200719308108980422),(1597,104580717400720310446309402)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568064 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe41a88521036d 0x54242810d141e 0x14c021831901ba 0x54299404380ee) (w 0x206407d82da81ab 0x3741b582730eca 0x8fe1de80ac836f 0x11aa139c4a50595)) (q (w 0x6dc1068273047e 0x14c069804301aa 0x3741ea84788087 0x2e7c5248666847f) (w 0x17540d681290d66 0x43415f82e10602 0xd14106823f090a 0x1dc02980d303c2))) (q (q (w 0x10c29980ad01ba 0x30345b44129802a 0x8ac1148b770192 0xa0424281b7021a) (w 0x10c11281290632 0x1dc00a805301ba 0x1b344c586888087 0x2e439381ac8253)) (q (w 0x5429980d3036f 0xb542e8401580a6 0x54114c6cd0d12 0x5602980f307b6) (w 0x176c2a5861f00d5 0x1af2115c0ad1106 0x176c06a822b18f6 0x1dc02180151106)))) (q (q (q (w 0x2ba00ac05301a6 0x304276802101e6 0x73c18f4043802a 0x71a029c04301ba) (w 0x95402f84851202 0x17e029804301ba 0x54402c80e90bed 0xa4410f4077802a)) (q (w 0x54403b82b1015e 0x1de02f8053002a 0x20c206ac22705bd 0x352074c0a901a6) (w 0x60c0ed8b7701a2 0x8b206ac0c9023a 0x27e40d8802501d2 0x1c4418c83fb045a))) (q (q (w 0x35408680bd0226 0x743b2820d0082 0x2bc10f80fb003e 0x14c02f80770632) (w 0x10600a80dd0086 0x4a021c07d0029 0x112c2eb401381f6 0x28c05780538182)) (q (w 0x17e02180150082 0x17c05780f300a5 0x10602080150086 0x9b202fc5fd0a51) (w 0x112c29d407781e6 0x9411680a9045a 0x14415c40bd815e 0x17c05e80c281d3))))) (q (q (q (q (w 0x560218041002a 0x52020c56f0d71 0x164c17f40438766 0x2f627b801501ba) (w 0x1e0c089c2bf0675 0x2b402c80db008a 0x1ea4306801509e2 0x1eaa0d8c043017a)) (q (w 0x38c1968531103a 0x176434a806a839f 0x540d884f1015a 0x10402180bd0f52) (w 0x2f400a81b109e2 0xf2c35e40bd8086 0x5427880ad0472 0x220c2a587a90bb2))) (q (q (w 0x10e05e80d30086 0x5417f850d0c8d 0x6bc08740438086 0x54021876a817b) (w 0xf741e087e48087 0xb419b88068363 0x6c41e082ff035a 0x10c060822d002a)) (q (w 0xd3400ac0150ed6 0x169443385de8087 0x2bdc03087a30dba 0x18406241b180b6) (w 0x20440edc20b0266 0x10c01080a30e4e 0x52010c01501f2 0x1840ac40a380ce)))) (q (q (q (w 0xd540e38105043f 0x84021801500b6 0x102c3fa40218146 0x4cc0ed8177010a) (w 0xaf20bbc20b038a 0x5402185fb00c2 0x185c58e86dc8087 0x3f406980610332)) (q (w 0x220c2ed8015020a 0x10c051802103b7 0x57c22583c48043 0x28dc0ca87cb02c2) (w 0x10e00a805b00c2 0x1ce412c855b02ed 0x95444185d30086 0x4cc0498061153e))) (q (q (w 0x82c056806700b6 0x71a010c021002a 0x3f408281db043e 0x5401080f900ce) (w 0xf740268a9a8043 0xd6c12b825504a2 0x204c23c89a10ed6 0x10e06e8021002a)) (q (w 0x13607c80670631 0x8400a88130086 0x1f8404583028087 0x1dac10581c106a6) (w 0x5402180a30042 0x81428684b282ef 0x706010876b05ca 0x5414c80610571)))))) (q (q (q (q (q (w 0x8dc0778838838f 0x28dc0e380870606 0x23b430788830b8e 0x2b4051804302ee) (w 0x843b580150416 0xefc3888b2a81df 0x1dac0e38303016e 0x3be01080ef044a)) (q (w 0x307c5d486250df9 0x3e0078bbf11ea 0x1a6a0bbc3ad0041 0x9ac0e3c7911316) (w 0x2b40bb83d30b62 0x3bc07c80f701a6 0x843b580150416 0x3e40e081b081df))) (q (q (w 0x10c00a820b015a 0xafc05e40438146 0x24c01680ac817b 0x5410581330ed6) (w 0xb601080430146 0x2b41e0826b0b79 0x1dac07b80d30416 0x8402180ef005a)) (q (w 0x67c1454015802a 0x2fc5b2824d030a 0x8606e810d0232 0x794255883710dd) (w 0x17dc06980c90202 0x1f7c02f84ff0602 0x4340fa80210562 0x164c0e982c503d6)))) (q (q (q (w 0x4bc27b84f304de 0x37400a800b006e 0xb1427b89008043 0x5400582550496) (w 0x115c179402d81ba 0x3840f0858d041a 0x5400580f301d6 0x2e01680d301ba)) (q (w 0x5400589150631 0x79a005c02d0042 0x5416880218bf6 0x2ac1ee81b2805b) (w 0x46c0d783db005a 0xb44005808f058a 0x8d201bc015025e 0x6ca021c2650306))) (q (q (w 0xb432f80c300a6 0xb600a800b006e 0xf6c46082050961 0xb1427f811b138a) (w 0x54168808f03ce 0x28e27f8014806f 0xbdc077c1cb0235 0xb243ef84590966)) (q (w 0x5201bc015006e 0xb401b817789e6 0x8400a402d8016 0x1f840974021861a) (w 0x540b980210012 0x86005802d0146 0xde2f4803d0fc1 0x84125811b02f2))))) (q (q (q (q (w 0x54005802d0146 0x2d4156815a8043 0x6c60b482aa82b7 0x56c08b82bf0ba2) (w 0x56e0b7800b002a 0xde45918517090d 0x48c0538897079e 0x174c11681cf070a)) (q (w 0x17e43cf88830bb6 0x1154071832d04ea 0x17ec053c8ed0c1e 0x48e09781af007e) (w 0x48c072822d0ba1 0x152c0718117057e 0x5409781af1106 0x70630286528247))) (q (q (w 0x29a0e7c37d112d 0x152c071822d01ca 0x48c02040a79106 0x840ad80a3025e) (w 0x38e0058015005a 0x8dc16280510381 0x23b430781cf01c6 0x56c051812f065a)) (q (w 0x2c01681af02e6 0x38e0108015007e 0x6c45f3820d11ed 0x46c15f81cb030a) (w 0x540718115021e 0x89c11181ca81cb 0x23dc0c682c48247 0x73c0e081230096)))) (q (q (q (w 0x13fc08d82371072 0x92c476860f01ca 0x2c016802101c6 0x3ba010c015007e) (w 0x13cc010404b822a 0x1be40e54021802a 0xf9418180b50e22 0x5bc00a802100be)) (q (w 0x5e410282f081c7 0x28c1a987e1010a 0x5cc0b78015025e 0x1e2428b877881cb) (w 0x12c423d83750f56 0x2d438884ff1072 0x38c0728303046e 0x23b4307805f035e))) (q (q (w 0xb400a8021025e 0x834590402d8016 0x12c08782bf17ce 0x17c005802d0fbe) (w 0x5427980150042 0x20410482708043 0x2c00a82d10572 0x840c7810302de)) (q (w 0xc542698124805b 0x34c13a85f9005a 0xf6c010800b035e 0x4aa016c015025e) (w 0x2ac01080d300ee 0x220c2a581af005a 0x141c095404b8016 0xb4415c805901f6))))))) (q (q (q (q (q (q (w 0x20601080d3002a 0x28c04080a70255 0x2ac441854b0096 0xfc01081af01a6) (w 0x4bc016800b002a 0x4ac18a402d802a 0x220c13a854b0bf2 0x34c00583db0592)) (q (w 0xb4097805f035e 0x4a201fc0150042 0x3cc1e985b1024a 0xfc010805f01a6) (w 0x494020403f805a 0x4bc27f803f0592 0x54005802d00be 0x432016c02101a6))) (q (q (w 0xfe010802d05de 0x12e05a81090c65 0x6140cf81310515 0x2fc08c83db0a7e) (w 0x220c2a5804b021a 0x454005802d0042 0x12e00a812f002a 0xfe0108077007d)) (q (w 0x152c02c812b0089 0x8406982f91106 0x1640094045805a 0x11406180390366) (w 0x4e00a802105a2 0x152c09584ff0081 0x4c01080d31106 0x10600a800b007e)))) (q (q (q (w 0x57c028802705bd 0x4740648183001e 0x3fc07d800b002a 0x4e4152810d0042) (w 0xfc00980410186 0x9d42fc804b005a 0xb4401c82c4801f 0x4e00a800f0042)) (q (w 0x82013c8db0161 0x3c11b80270af2 0x2c8a013c00b0096 0xc745a5841111e2) (w 0x8b403b81a51072 0x8dc00980270182 0x176c3fb860f001e 0x34c441827511da))) (q (q (w 0x4bc025800b0042 0x17c038400b802a 0x1d92007c02d0016 0x3c05a81790e22) (w 0x8400a802d0016 0x17ec0e1400b82ee 0x30fc15c82c107ea 0x18451b8b5502e6)) (q (w 0x3e08d800b002a 0x184007805b0589 0x2092007c00b002a 0x176c03081990b86) (w 0x41402680671106 0x13dc00780d301fa 0x2c1058015025e 0x1ccc4e387908017))))) (q (q (q (q (w 0xa9409482eb05aa 0x4e1ee846c801f 0x56161813909cd 0x86043836907ba) (w 0x21c1b480530029 0x11b200ac2550042 0x54181402180a6 0x8ec00584fb015a)) (q (w 0x5c0748506802b 0x288c40e865a802f 0xb3409f80e90d1a 0x2b43f08303002e) (w 0x5cc0d7800b09f6 0x3c200bc255002a 0x6bc18682cd0696 0x95413a85f911da))) (q (q (w 0x9404384d3045a 0x1c5400a80170606 0xab200ac11b0016 0x5411d80b701ba) (w 0x11343bb401782de 0x112c0e64027862e 0x9c31e800f0136 0x220c2a584fb015a)) (q (w 0x5c06e83d30b62 0x5bc05b859f0312 0x2c00a82370476 0x6040b7830a801f) (w 0x6040b7830701ba 0x18ec035401781ba 0x13ec05687e1059a 0xf4c2cc88830bb6)))) (q (q (q (w 0x3740b9800f002e 0x2c00a8237035e 0x1ac31d8326804f 0x9c0458353059a) (w 0xf4c2ed8599002e 0x8dc005800f1106 0x37400a8173035e 0x5e00b8014801f)) (q (w 0xb7a009c0130041 0x374009402181a2 0xb631d82cc804f 0x3040b981af0fc2) (w 0x3741e98599045a 0x22c1a9802c8073 0x9c1e985990072 0x3c1168025002e))) (q (q (w 0x5cc06e81af046e 0x3e0058715002a 0xefa00bc33f0ab9 0xc3a013c2a3056a) (w 0xb61e985b1001e 0x4402c81830a0d 0xb408782b50532 0x14b40144039801e)) (q (w 0xa640088b2f0306 0x9c01c810f056a 0x9e016800f002a 0x89c03f80830041) (w 0xccc0cf81a104b6 0x2c016802702ce 0x2c38a800f002a 0x10b41b188c0801f)))))) (q (q (q (q (q (w 0x45c10284b30962 0x2c404859f03aa 0x2dc0b7800f01ba 0x20242cf82910572) (w 0x560b7800f0016 0x5cc00584fb0fc1 0x2604348402181ba 0x1cac399871f0e46)) (q (w 0x112418d40278d66 0xae40c8829d005b 0x2c404859f016e 0x374201816f001e) (w 0xb433240398606 0x167c05b82b90322 0x2c00784031012 0xfe06e830302de))) (q (q (w 0x243c2d880a90251 0x2b401f802707a6 0x167c05b802109f6 0xc0c11b80391012) (w 0x5bc007800b002a 0x56007805f01ba 0x1d5c25940218236 0x3c01082b50e22)) (q (w 0x2c38a80150016 0x2a400b861e801f 0x5627d80ad10a2 0x1acc35e81690f09) (w 0x3ac27d80d3002a 0x2c00782910572 0x1b2c1de8730802b 0x8613586bc802f)))) (q (q (q (w 0x841de898301e9 0x3ec0758015054a 0x2b400b82910572 0x34c06e800b09f6) (w 0x14409b4015801e 0x3ac15c84fb036e 0x5e00780d30016 0x1a62010c4fb0015)) (q (w 0x5c01080ad09c6 0x54441854b0bb6 0x5606e800f01a6 0x3ac07d826b0be5) (w 0x8b406982910572 0x1a64054833e802f 0x220c47685db00ee 0x541168025002e))) (q (q (w 0x5606e800f01a6 0x167c1ef889d0451 0xa4401680ad1012 0x3ac15c819109f6) (w 0x5bc069800b01e6 0x5406e8403001e 0x2c06e813a802f 0x18dc216899a8043)) (q (w 0x5406e800b0042 0x34c1154021802e 0x374005802109f6 0x1a62013c017001e) (w 0x13ec05680270f9e 0x37400780d30016 0x5402f8021002e 0xa6a00ac00b0e2a))))) (q (q (q (q (w 0xd1c07580e102b2 0x186c08c824e802f 0x8607d80ff02c6 0x23dc02c81f1034d) (w 0x8c2013c6b10862 0xb61e985b1002a 0xaa201ccaf90785 0x5c0108151004e)) (q (w 0x3c009800b0522 0x93a009c02d002a 0xc8400e85ed01aa 0x8418c87650576) (w 0x5e07980fb01fe 0x141c01480a91061 0x3c0698017003b 0xb4012822d002a))) (q (q (w 0x138430b40178026 0x3ec07f8101043a 0x8b4069801d01a6 0x116a00ec8830bb6) (w 0x1d9401187770352 0x5c00e80090322 0x54007800b0026 0xb402f802d004a)) (q (w 0x2c27e800b0e2a 0x3ac07081628013 0x2c2778008801f 0x4e01887148013) (w 0x56004800b02de 0x59451b8043021d 0x7600a81a2802f 0x16c0b0819507e9)))) (q (q (q (w 0x49c00b801d146e 0x2c00a80610416 0x5600587150012 0x41407e806102c1) (w 0x5400980178012 0x68a009c0090016 0x56105812702de 0x654087818307e9)) (q (w 0x28dc0008161002a 0x5940b7805b002e 0x82c005812702d6 0x2c38a80130012) (w 0x1eec5a98c248003 0x243a004c7330f66 0x23b42a3827b10b6 0x4e21180008017))) (q (q (w 0x7fa00acc110001 0x21340d78017842e 0x2f1200ec00104ea 0x74010c6c710be) (w 0x151c009822d004a 0x5a00ec00111da 0x4aa00bc275109a 0x68a011c4eb03be)) (q (w 0xc30a4027803a 0xa60128001027a 0x401480030d85 0x23b42a38021004a) (w 0x4013822d004a 0xb611b81108053 0x2018c4f70375 0x28243d8403f90da)))))))) (q (q (q (q (q (q (q (w 0x85c3d48871007e 0xc403280090002 0x9c11680250042 0x9d447687f70a8e) (w 0x26000801d0052 0x151c2788bc50159 0x1cb4363800911da 0xf9c00a800110be)) (q (w 0x17ec2df40098012 0x185200ec0090916 0x40be84eb012e 0xd2420781ec8043) (w 0x8c03a80a50422 0x220c2a584eb10da 0x23b42a383f10c1e 0x80a013c583029a))) (q (q (w 0x9fc12180a503da 0x1eac5df827b032e 0x841f880270f26 0x151c13a884d06c2) (w 0x16fa010c00111da 0x169c47e847b019e 0x7ec5fa40298b9a 0x162c12e84be8063)) (q (w 0x640f6800509aa 0x17342d384eb00ea 0x6f436988ed0c1e 0x109421e84290e56) (w 0x1dc41e987250062 0xa439482750fee 0x8439487310e56 0x6bc01640058002)))) (q (q (q (w 0x5f4014827b057e 0x1b0c35986c50ba2 0x744768547000a 0x9a002c0010012) (w 0x114432c401d82fa 0xd8400e8bbf118a 0xe7c244402187a6 0x23f443f817f06ba)) (q (w 0xa613a884d0406 0x1bcc5a6802110a1 0x2400080050a06 0x152c2e28022800b) (w 0x8613a884d1106 0x5f4175811304f5 0x17342d388ed0a8e 0x227c3d940238002))) (q (q (w 0x8e00280230f62 0x1322016c6190969 0x4d2018c731083e 0xc4019c2030066) (w 0x15c42c48147097e 0x2fd4039820f13ce 0x1b4c22e84eb0256 0x220c2a583d30e4a)) (q (w 0x9d442685cd0c32 0x270c018c8ed0c1e 0x1cc45bf85cd0b4e 0x8c39486b30e66) (w 0x572011c0050002 0x30941c08a4d081e 0x2940de81b507fa 0x17142c1802100ea))))) (q (q (q (q (w 0x9d43fb884d09d6 0x151c0be83f10c1e 0xe4c465403f91da 0x1d4052819b037a) (w 0x183c275886d0b06 0x1fdc0be842511da 0xb743dc804184ea 0xfe250803f0dee)) (q (w 0x1ecc016c4d10059 0x42e6803f0f62 0x10e00c827e807f 0xfc4121858303da) (w 0x5f452688fb097e 0x236c36586c51142 0x1fdc01f86bf0d86 0x23b4307854704ea))) (q (q (w 0x9844a8403f8002 0x14ba022c07b055e 0xbd4022817f0032 0x220c2a584eb0256) (w 0x116476860f097e 0x1dc43988b7f0e56 0x1ca435982d90e66 0x23b4307803f0da6)) (q (w 0x1400480010046 0x259a025c3290047 0x169c10a82ed017a 0x2af422886450b9a) (w 0x12c361817d053e 0x427b80090046 0x841fe80408097 0x128413a884d0b8a)))) (q (q (q (w 0x13600085030083 0x152c2818a5111c9 0x262026c04d1106 0x21b42c1819b036a) (w 0x23ec1928a4700a3 0x1b1436688a1184a 0x13435686bf0d86 0x9d447687f70c1e)) (q (w 0x1425080010096 0x12e00480230a06 0x2b1c1e9851d17e9 0x12fa026c4a1053e) (w 0x7741f584d9048a 0x183c2e685a70e4a 0x8345fa405391da 0x278a02cca751656))) (q (q (w 0x64192819b0726 0x16e29783490402 0xbd402d805300b1 0x1284275812b00ea) (w 0xf4c39986d30a06 0x9d442688830a96 0x1dc439488ed0c1e 0x12c359804d0e56)) (q (w 0x13dc00080050046 0x5f413e40058012 0x8b401280a90002 0x260028509000a) (w 0x2403e8b130121 0x6bc15a4005800a 0xe00186c68013 0x9d2011c17d12cd)))))) (q (q (q (q (q (w 0xf841c6404b9296 0x2944095809f04f2 0x152c2bb817b09d6 0x80c476860f1106) (w 0x15ac1ff8275109a 0x42af8a2713ce 0x1ba422e800504be 0x1400486c30f26)) (q (w 0x2422e80208013 0x32419d40218002 0x14010812904f6 0x151c2e685a702fa) (w 0x86000800911da 0x250c0d7820d0045 0x400480211212 0xe62004c01309ee))) (q (q (w 0x5fc1f087231426 0x1ca436984f70002 0x152c22e812b0066 0x413a884d1106) (w 0x289c4f3820f0ae2 0x1412f8273041a 0x1acc39286d30026 0xc2010c0010012)) (q (w 0x97c399802116fe 0x2439486b3000a 0x8340ff40098002 0x244848943035e) (w 0x13dc0008275109a 0x5d428a40098026 0x80427581b5037a 0x8613a884d0096)))) (q (q (q (w 0x25c05683bb0cf9 0x220c2a584eb14a2 0x243618013007e 0x1ba412f80208063) (w 0x78c17540218f26 0x13ac09583ef01ae 0x844f38211041e 0x1b0c3d580310a22)) (q (w 0x1412f86e90f26 0x17342d388830a96 0x21b4010c0010012 0x83c55c40318002) (w 0x1ab435f88a10422 0xfc28180310082 0x4c250800504be 0x5f400482750fee))) (q (q (w 0x9ea009c0010042 0x8c0d78111046e 0x2fc0be88ed0a8e 0x90c00c81ec8047) (w 0x14bc13d827f07c6 0x84401386bf0d8a 0x840be80130046 0x23b42a3800504be)) (q (w 0xfaa009c0010012 0x13ac0de81b500ea 0x9d4426804b0402 0x1c9412f88ed0c1e) (w 0x8639586b30e52 0xe041f580190851 0x13ac095807505ea 0x9d43fb88830a96))))) (q (q (q (q (w 0x83c51388ed0c1e 0x1acc3b8872b0042 0x4c36987250e52 0x1412f80010012) (w 0x5f456b88ec800b 0x8b400085090013 0x6b2009c005004a 0x151c13f80218526)) (q (w 0x4c361817d11da 0x1401280c10002 0x4e358824e800b 0x1af2011c5790009) (w 0x11e45568335079a 0x9e27b800501a6 0x401381af0b05 0x3cc09440278d86))) (q (q (w 0x6bc2c9847906a2 0x13dc00288ff0b06 0x176c01385cd0b4e 0x8c00086c31106) (w 0x9c09286b2804f 0x1b1a013c00501a6 0x17342d388010f9a 0x9e01380010046)) (q (w 0x7b2018c0150e59 0x134452684bf0486 0x183c523858300a2 0x5f4297832511da) (w 0x10c13a87f7184a 0x23b435f86ad0a8e 0x2284250817d0a5e 0xc36186c50d9a)))) (q (q (q (w 0x401380230d86 0x25c00e86148007 0x7600080d30172 0x9fc12180190701) (w 0xfc41008a2704f6 0x6f41e985990b0e 0x1b140be852f07c6 0x7436186ad0d7e)) (q (w 0x9c00080050006 0x2a4193400390a2 0x7bc002c00309d6 0x13ec010401d8002) (w 0x9a2010c003000a 0xafc010890f046e 0x7400083610ba2 0x860f78000803b))) (q (q (w 0x1bcc00ec01d10a1 0xc2010c0050042 0x76010801d0de6 0x13bc010c89f0d95) (w 0x7400180050d9a 0x1627e800390a2 0xa00ec4ff0005 0x28401a402389e6)) (q (w 0x13ac0958517172e 0x30443b4877b0f5a 0x152c2e385870112 0x1174000888307a6) (w 0x1b2a013c005003a 0x1b0c27980318fae 0x400186c7000a 0x2e443bd4027804e))))))) (q (q (q (q (q (q (w 0xce0b4868109fe 0x16d43e080451759 0x152c27987bf0066 0x13f413387ad1106) (w 0x5437887690f6a 0x9c000800304ee 0x13cc38b82d68067 0x1b0c1fe88ed0bd6)) (q (w 0x9c01986c5000a 0x13540f640278006 0x14bc11b8019097e 0xa40d781fb0236) (w 0x1cc17a820f0422 0x13ac0958bf501a6 0x183c441854b07a6 0x9a00cc3fd11da))) (q (q (w 0xb1412340278a8a 0x177a014c001011e 0x292c00a8033820e 0xaa01ac2d109ee) (w 0x2d4319402b802a 0x1efa01fc11504d2 0x257c3d687b50032 0x224288803f057e)) (q (w 0x1f0200cc3d30b0e 0x1dec3c5826706ee 0x115400c80150f7e 0x23b4307802b09fe) (w 0x8c00280350002 0x9c1688003004e 0x304c00840198006 0x3ac0e881e9117a)))) (q (q (q (w 0x31c556815500d2 0x61c14f8001068e 0x1c4c0ce402b9496 0xac2e9882d0cc2) (w 0x13dc27f88830a96 0xc0138023000a 0x6439080190002 0x1c9c14b402b8b9a)) (q (w 0x54c0af80930516 0x34c075800f0172 0x3e0478029058a 0x61c007831118dd) (w 0x64002802b003a 0x1601180270006 0x5436384f30295 0xe00180050b9a))) (q (q (w 0xa002c33f11d9 0x2444370400f861a 0x8b401280a9001e 0xa9200cc4fd0006) (w 0x7609c87e502d2 0xc2400785c10dc1 0x8b400c85090dfe 0xf9c00e40198006)) (q (w 0x3b4368401d8006 0x3e0078003003a 0xdcc1c283350431 0xf0c1ee832b0dc2) (w 0x30430383e70fca 0x640078003045a 0xf9c01086cc801f 0xe007800302a2))))) (q (q (q (q (w 0x1b2007c1550531 0x12a00cc133003e 0x177a00ec10f035e 0x5ac0ec4015802a) (w 0x86123829904b6 0x8e109895b0281 0x3e001828d001d 0x12c1018215105d)) (q (w 0xa648a86ae804f 0x72015c5fb0509 0x2a7c123401d8cea 0xfe0418246806b) (w 0xda020c2150315 0xec14c40378506 0x72400740218042 0xba021c4ff0006))) (q (q (w 0x13b40b389230466 0x32c2378047005f 0x4cc54f811b0482 0x18f41ed83d90766) (w 0x42c0078919052a 0x6400180010086 0xc021810b0002 0x46c61f8132808b)) (q (w 0x42c022804d858a 0x2142021c0030086 0x24c05683ad000a 0x4ca002c0030266) (w 0x116001800f0056 0x13600180490099 0x24c400a8675051d 0x5600180010052)))) (q (q (q (w 0xb14014c1550235 0x7d401e847680a3 0x364129828f1536 0x134001801500a2) (w 0x54006806c802b 0x40218045009a 0xb04015800e802b 0x98a01ec0150006)) (q (w 0x2d3c028804381b2 0xc00a82c1007a 0x1924498801c802b 0xf600180570002) (w 0x11d4009848f1535 0x4e15a811b049e 0xf400981af004d 0x15c00083d30b0e))) (q (q (w 0x9e00184fb09ee 0x43248c1100a9 0xb4330403d8006 0x1734277882d0cc6) (w 0x237c23788bc805b 0x4498820d073a 0x13dc009801d09da 0x15c000803d005a)) (q (w 0x5400780270006 0x4c01582c08027 0x292a009c003001e 0x24c4025401d971a) (w 0x7a41208649004f 0x46c5a780bb035e 0x7416281fd00a2 0x400a80570026)))))) (q (q (q (q (q (w 0x228c33140138006 0x8200ac82d0ba2 0x4ca00ec0010026 0x4001800d007e) (w 0x44200ec013003a 0x7416281550bf6 0xb641686528057 0xafc11b804117cd)) (q (w 0xb401d810f0236 0x23b430784fd006e 0xac00180490002 0x29c4009801d09fe) (w 0x24c2009c003003a 0x42af820d114e 0x4e001801300ae 0x13c00380190001))) (q (q (w 0xc03180030026 0x3c01040078026 0x2d540ca81330166 0x1c007c0010006) (w 0x19f40a186a0800f 0x425b84ef0b06 0x6bc0268025001e 0x7c0248a9f0236)) (q (w 0x4e00180070266 0x13406083db0009 0xc0038133003e 0xb8c237802e800b) (w 0xf741eb863d008e 0x714060800107b2 0x12454f811b0196 0x1340098739010a)))) (q (q (q (w 0xc0038133003e 0xca00cc005001e 0xb1c01c4017802e 0x5c453822f0022) (w 0x32c00980050032 0x13408d8739035e 0x2a7c00780c10002 0x1c099801f0092)) (q (w 0x12454f82470006 0xc099801f0002 0x1b4021828c800b 0x14099801f0002) (w 0x188433e400f8006 0x65400284ef096e 0x30fc012858302aa 0x17454f811b035e))) (q (q (w 0x1c099800f003e 0x12b2008c0010006 0xcac197837308de 0x65400880270786) (w 0x2a7c08d81af02aa 0x304000800f00ba 0xc0038133003e 0x98c562400f800a)) (q (w 0x7c036803b0182 0x400180050266 0x2d540104007800e 0x4036800d000e) (w 0x140018133003e 0x17401a4005801e 0x4cc00f800f000a 0x432002c0030002))))) (q (q (q (q (w 0x5840aa816305c6 0x41407b80fd02ae 0xd7a003c003000a 0x1407c810501fa) (w 0x13c001400d8006 0x50c335400d801a 0x3e08280fd0436 0x64a008c3f50029)) (q (w 0x3dc1fa8001100a 0x4e0068003000a 0x3400980f70021 0x3600180050002) (w 0x13c008c3590c2d 0xc002810501fa 0x3f40084013801a 0x2c7432a4011820a))) (q (q (w 0x176c416865b0ca2 0x3407c80d31106 0x3dc00983f50002 0x360b48003000a) (w 0x54116826b03e5 0x40068007009e 0x1407c80f701a6 0x3c011400d8006)) (q (w 0x41d6864900c6 0x4e001800d000a 0x340018063000d 0x4e1e080078026) (w 0x5a4082811f1075 0x4c109821b01fa 0x14006800700c6 0x163b580038006)))) (q (q (q (w 0x14ca003c003025d 0xc38a400d8006 0x5e10b84f48027 0x5c396885f0be1) (w 0x1b1c01886c28033 0x6b40a8862f0032 0x4009800d015a 0x66001812f000a)) (q (w 0x1ccc04d898b0d21 0x218c45c885e803b 0x13d42ac85a7003a 0x2ee200bc12d002e) (w 0xc00080170a66 0x6a00bc0130032 0x5f42af801f841e 0x1afc35986c30d9a))) (q (q (w 0x6400180170d5a 0x165a00bc0130002 0x5f4184827f134a 0x9430181ad17b2) (w 0x4c00b80c1045a 0x5e001812f0002 0x6b44f786950e3d 0xd3a00cc00d015a)) (q (w 0xdc42f2871d02e2 0xce41f0860901ce 0x2f1433b817b1036 0x166448f807907ba) (w 0x22fc418890f0b8e 0x19fc44183d30f52 0x6b4191813d0cf2 0x8b405780250c06))))))))) (q (q (q (q (q (q (w 0x5c00180190182 0x25413f40198002 0x1b0c005817d059e 0x17442cc820f0026) (w 0xc1e987e70abe 0x199c35f86ad0002 0x2f1c4a6400b8d66 0x13e444182370ba6)) (q (w 0x2bc0d684b70356 0x1acc00580c1045a 0x5c00180190cce 0x6a005c003025e) (w 0x1a1c33e82d302fa 0x5e2e886790cd2 0x6660887a103f1 0x6e02780c50265))) (q (q (w 0x2dba010c0190001 0xafc13f822102fa 0x2741e985d10b32 0x8431780170002) (w 0x438a800d015a 0x8e002800b0006 0x1a8434b83090b29 0x8841168143013a)) (q (w 0xa2413f82bf1782 0xf4c0fc85a70b32 0x4116809d0b9a 0x10dc2f58b44804f) (w 0x1a14340867d11da 0x8b400580270ce6 0x23445740278002 0x1ecc45c82a7064a)))) (q (q (q (w 0x5d40be88070c72 0x16640a7827f1782 0x17341e9890f0c32 0x1284000822d013a) (w 0x13c007402b804e 0x24c160813307ea 0xf4c0be859904fe 0x9c317802b0cfa)) (q (w 0x401180c10e2a 0x3e002800b0006 0x1cc401287d70001 0x9e24589dc8047) (w 0x1cb401384a50039 0x1cc438a87290046 0xc002800f004a 0x14cc00d8014801f))) (q (q (w 0xa0c39c83dd07b6 0x3c005800301f2 0x16ac0e2401b8002 0x7615f85a31132) (w 0x2b400187150041 0x7dc0374021801a 0xafc57785230d1e 0x85c28288af099e)) (q (w 0x52411e82070662 0x2c0df82b712aa 0x840608001001e 0x742de4023800a) (w 0x169c14482bf0442 0x444185db0b9a 0x48407b8738804f 0x8c013802b810e))))) (q (q (q (q (w 0x6c007800b0042 0x9ec04e896c8043 0xd841348237121e 0x8e1e985990002) (w 0x1cac391862d0e51 0x174415f80230e3e 0x6c007800d015a 0x9e01080030e2a)) (q (w 0xafc110801d038d 0x220c2e885a70bb6 0x6c00780270b9a 0x1274256401d8016) (w 0x8f41538023086a 0xc38a8005056e 0x8b4007800b0042 0xe2010c01d004a))) (q (q (w 0x1f540dc40238182 0x3dc11081830e72 0x1400e80210046 0xc000800f0036) (w 0x2b2003c0070016 0x4bc000800d0032 0x1c32480130006 0x332007c1510017)) (q (w 0x66001812f001a 0x1afc356801f10d5 0x5f435980030002 0x1acc36186cb0d9a) (w 0x400280130032 0x160078003025e 0x4009800917b1 0x4bc0028025045a)))) (q (q (q (w 0x22541bd40098006 0x199c38a8bd9001f 0x1411680250012 0x16001812f0002) (w 0x1ba40b6807b059d 0x3c04e84f90f26 0x2b400b80030002 0x157c1078211001a)) (q (w 0x2c001812f0ba2 0x192a004c0130002 0x4004882d00ae 0x140018007025e) (w 0x88402b83f48013 0x1e00380050012 0xa2410688a70055 0x169c00382bf05d2))) (q (q (w 0x4bc00280090b9a 0x1c9c002c0030002 0x260b48004800f 0x36a005c44b015d) (w 0x141498007001a 0x4bc00280030016 0x12412440078006 0xc000804f0022)) (q (w 0x3f407c835e8017 0x12406f8028801b 0x13c001800d801a 0x112c00a8005032a) (w 0x2400280070002 0x112c0058014801f 0x140038001001e 0x3dc171400f8012)))))) (q (q (q (w 0x5840b1811b021a 0x18c02e80df02aa 0xc004800f0023 0x260028007032a) (w 0x20bc32883050cb1 0x75c34b400f8cba 0x8b40a286a50d42 0x13c006800a802b)) (q (w 0x2e00281950006 0x136c00a8585001d 0xba2006c025045a 0xf4c11085b1057e) (w 0x4c498876b001a 0x2400580030002 0x12541804001800e 0x438a8a2f0782))) (q (w 0x42000c0050006 0xc0ca800102d2 0xc0978007000a 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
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
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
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
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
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
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h28 h31 h32 h55 h59 h61 h71 h80 h95 h96 h97 h104 h112 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u110 := (R (R u112 (R (R (R Z2485 u80 80) u104 104) u111 111) 112) u128 128)
  have u108 := (R (R u112 (R (R (R Z2486 u80 80) u104 104) u111 111) 112) u128 128)
  have u106 := (R u110 (R u108 (R u98 Z2154 98) 108) 110)
  have u44 := (R u108 Z2223 108)
  have u46 := (R u110 Z2329 110)
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z1154 u7 7) u31 31) u55 55),Z2512,Z3826⟩,⟨(R u65 Z443 65),(R (R Z1367 u31 31) u59 59),Z2757,Z3936⟩,⟨Z653,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u106 106),(R u123 Z3068 123),Z4018⟩,⟨Z937,Z2065,Z3539,Z4123⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u32 Z1202 32),Z2604,Z3862⟩,⟨Z525,Z1464,Z2859,Z3955⟩,⟨Z724,Z1799,(R u110 Z3223 110),Z4039⟩,⟨(R u82 Z999 82),Z2183,Z3596,Z4148⟩⟩,⟨⟨(R u65 Z238 65),Z1248,Z2665,Z3895⟩,⟨Z556,(R u32 Z1501 32),(R (R Z2935 u59 59) u61 61),Z3974⟩,⟨Z788,Z1880,Z3325,Z4059⟩,⟨Z1044,(R u112 (R u108 Z2268 108) 112),Z3665,Z4164⟩⟩,⟨⟨(R u71 Z343 71),(R u18 Z1293 18),Z2710,Z3916⟩,⟨Z626,Z1536,Z2992,Z3996⟩,⟨(R u82 Z902 82),(R u110 (R u98 Z1936 98) 110),Z3465,Z4106⟩,⟨(R u18 Z1081 18),(R u110 Z2364 110),Z3763,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u71 Z1167 71),(R Z2538 u97 97),Z3832⟩,⟨(R u65 Z450 65),(R u123 Z1383 123),Z2779,Z3940⟩,⟨Z658,Z1763,(R (R (R Z3094 u28 28) u44 44) u59 59),Z4024⟩,⟨Z950,Z2080,Z3553,Z4128⟩⟩,⟨⟨Z184,Z1215,(R (R Z2620 u55 55) u59 59),Z3873⟩,⟨Z531,(R (R Z1473 u31 31) u61 61),(R Z2884 u55 55),Z3959⟩,⟨(R Z747 u31 31),(R u34 Z1815 34),(R u63 Z3265 63),Z4044⟩,⟨(R u82 Z1009 82),(R (R Z2194 u44 44) u59 59),Z3615,Z4152⟩⟩,⟨⟨(R u71 Z328 71),Z1260,Z2679,Z3900⟩,⟨Z565,Z1507,(R u123 Z2953 123),Z3978⟩,⟨(R Z799 u48 48),Z1893,Z3335,Z4063⟩,⟨Z1052,(R (R Z2297 u46 46) u61 61),Z3704,Z1052⟩⟩,⟨⟨(R u71 Z347 71),(R u82 Z1319 82),(R (R Z2724 u55 55) u61 61),Z3920⟩,⟨Z634,(R u32 (R (R Z1628 u28 28) u31 31) 32),(R Z3016 u106 106),Z4005⟩,⟨(R u82 Z909 82),Z1958,Z3489,Z4110⟩,⟨(R u18 Z1094 18),(R u112 (R u110 Z2371 110) 112),Z3784,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u32 Z1187 32),(R u34 (R u18 Z2560 18) 34),Z3841⟩,⟨Z497,Z1430,Z2787,Z3944⟩,⟨Z664,Z1769,Z3177,Z4029⟩,⟨Z962,Z2109,Z3574,Z4132⟩⟩,⟨⟨Z194,(R Z1229 u96 96),(R u123 Z2635 123),Z3879⟩,⟨Z541,Z1490,(R (R (R Z2909 u104 104) u119 119) u128 128),Z3963⟩,⟨(R u71 Z761 71),(R u108 (R u98 Z1840 98) 108),(R u63 (R u32 Z3271 32) 63),Z4048⟩,⟨Z1025,(R u123 (R u108 Z2204 108) 123),Z3619,Z4156⟩⟩,⟨⟨(R u71 Z332 71),Z1273,Z2691,Z3906⟩,⟨(R Z612 u80 80),(R u32 Z1514 32),Z2966,Z3982⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1900 u97 97),Z3428,Z4083⟩,⟨Z1064,(R u110 Z2307 110),Z3721,Z1064⟩⟩,⟨⟨Z406,(R u82 Z1331 82),Z2745,Z3924⟩,⟨Z643,(R u34 (R u1 Z1663 1) 34),(R u127 (R u123 Z3050 123) 127),Z4009⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z1984 u7 7) u55 55),Z3498,Z4114⟩,⟨(R u82 Z1113 82),(R u63 Z2396 63),Z3800,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1192,(R u98 (R u82 Z2586 82) 98),Z3858⟩,⟨Z519,Z1447,Z2800,Z3950⟩,⟨Z671,Z1779,(R (R Z3200 u46 46) u61 61),Z4033⟩,⟨(R u18 Z971 18),(R (R Z2115 u97 97) u106 106),Z3579,Z4144⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z1236,Z2653,Z3883⟩,⟨Z546,(R (R Z1497 u95 95) u125 125),Z2922,Z3969⟩,⟨(R u32 Z780 32),Z1866,Z3319,Z4054⟩,⟨Z1037,(R u112 (R u108 Z2256 108) 112),Z3639,Z4160⟩⟩,⟨⟨(R u71 Z336 71),Z1283,Z2697,Z3912⟩,⟨Z621,Z1532,Z2972,Z3986⟩,⟨(R u82 (R u65 Z866 65) 82),Z1905,Z3460,Z4099⟩,⟨Z1072,(R u112 (R u110 Z2357 110) 112),Z3735,Z1072⟩⟩,⟨⟨(R u1 Z423 1),Z1355,(R (R Z2752 u119 119) u125 125),Z3932⟩,⟨Z648,(R u34 (R Z1729 u2 2) 34),(R u127 (R u123 Z3057 123) 127),Z4014⟩,⟨Z926,Z2017,Z3521,Z4119⟩,⟨Z1129,(R u63 Z2402 63),Z3806,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z1155 u7 7) u31 31) u55 55),Z2513,Z3828⟩,⟨(R u65 Z446 65),(R u123 Z1371 123),Z2762,Z3937⟩,⟨Z654,Z1746,Z3071,Z4020⟩,⟨Z940,Z2070,Z3540,Z4125⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1211,(R (R Z2615 u55 55) u59 59),Z3864⟩,⟨Z528,(R (R Z1469 u31 31) u61 61),Z2872,Z3956⟩,⟨Z725,(R u34 Z1800 34),(R (R Z3225 u125 125) u128 128),Z4040⟩,⟨(R u82 Z1000 82),Z2185,Z3602,Z4149⟩⟩,⟨⟨(R u65 Z239 65),Z1251,Z2670,Z3896⟩,⟨Z557,(R u32 Z1502 32),(R (R Z2938 u59 59) u61 61),Z3975⟩,⟨(R u32 Z789 32),Z1881,Z3327,Z4060⟩,⟨Z1046,(R u108 (R Z2273 u106 106) 108),Z3680,Z4165⟩⟩,⟨⟨(R u71 Z344 71),(R u18 Z1297 18),Z2719,Z3917⟩,⟨Z628,(R Z1552 u96 96),Z2998,Z3997⟩,⟨(R u82 Z903 82),(R u98 Z1937 98),Z3467,Z4107⟩,⟨(R u18 Z1083 18),(R u110 Z2365 110),Z3765,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1177 u95 95) u119 119),(R Z2539 u97 97),Z3833⟩,⟨(R u65 Z452 65),(R Z1388 u95 95),Z2781,Z3941⟩,⟨Z659,Z1764,(R (R (R Z3096 u28 28) u44 44) u59 59),Z4026⟩,⟨Z951,Z2083,Z3559,Z4129⟩⟩,⟨⟨Z185,Z1218,Z2624,Z3874⟩,⟨Z532,Z1478,Z2898,Z3960⟩,⟨(R (R Z748 u7 7) u31 31),(R u108 (R u98 Z1827 98) 108),(R u63 Z3266 63),Z4045⟩,⟨(R u82 Z1011 82),(R (R Z2195 u44 44) u59 59),Z3616,Z4153⟩⟩,⟨⟨(R u71 Z329 71),Z1262,Z2680,Z3901⟩,⟨(R (R Z590 u28 28) u44 44),Z1510,(R u123 Z2954 123),Z3979⟩,⟨(R u18 (R u1 Z833 1) 18),Z1894,Z3337,Z4064⟩,⟨Z1053,(R (R Z2299 u46 46) u61 61),Z3716,Z1053⟩⟩,⟨⟨(R u71 Z348 71),(R u82 Z1323 82),(R (R Z2726 u55 55) u61 61),Z3921⟩,⟨Z637,(R u32 (R (R Z1629 u28 28) u31 31) 32),(R Z3017 u106 106),Z4006⟩,⟨(R u82 Z910 82),(R Z1979 u55 55),Z3493,Z4111⟩,⟨(R u82 Z1103 82),(R u110 Z2375 110),Z3787,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1189,(R u34 (R u18 Z2561 18) 34),Z3847⟩,⟨Z512,(R Z1443 u96 96),Z2788,Z3945⟩,⟨Z665,Z1770,Z3195,Z4030⟩,⟨Z966,(R (R Z2111 u97 97) u106 106),Z3575,Z4141⟩⟩,⟨⟨(R u1 Z211 1),(R Z1230 u96 96),(R Z2643 u119 119),Z3880⟩,⟨Z543,(R Z1494 u95 95),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3964⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u98 Z1841 98),(R u63 (R u32 Z3273 32) 63),Z4049⟩,⟨Z1026,(R u123 Z2212 123),Z3620,Z4157⟩⟩,⟨⟨(R u71 Z333 71),Z1274,Z2692,Z3907⟩,⟨Z618,(R u32 Z1515 32),Z2968,Z3983⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1901 u97 97),Z3434,Z4091⟩,⟨Z1065,(R u110 Z2309 110),Z3722,Z1065⟩⟩,⟨⟨(R u1 Z417 1),(R u82 Z1332 82),(R (R Z2747 u119 119) u125 125),Z3928⟩,⟨Z645,(R u34 (R u1 Z1666 1) 34),(R u127 (R u123 Z3051 123) 127),Z4010⟩,⟨Z917,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3500,Z4116⟩,⟨(R u82 Z1115 82),(R u63 Z2398 63),Z3801,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u32 Z1196 32),(R u98 (R u82 Z2587 82) 98),Z3859⟩,⟨Z521,Z1452,Z2802,Z3951⟩,⟨Z672,Z1782,(R (R Z3201 u46 46) u61 61),Z4034⟩,⟨(R u18 Z983 18),(R u34 Z2125 34),Z3589,Z4145⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z1239,Z2654,Z3884⟩,⟨Z550,(R Z1498 u125 125),Z2932,Z3970⟩,⟨Z782,Z1867,Z3321,Z4055⟩,⟨Z1038,(R u108 Z2259 108),Z3641,Z4161⟩⟩,⟨⟨(R u71 Z340 71),Z1285,Z2699,Z3913⟩,⟨Z622,Z1533,Z2977,Z3993⟩,⟨(R u18 Z890 18),(R u34 Z1906 34),Z3462,Z4101⟩,⟨Z1074,(R u112 (R u110 Z2358 110) 112),Z3739,Z1074⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z1363 u28 28) u31 31) u59 59),Z2753,Z3933⟩,⟨Z650,(R u98 Z1735 98),(R u127 (R u123 Z3061 123) 127),Z4015⟩,⟨Z934,Z2018,Z3524,Z4120⟩,⟨Z1130,Z2488,Z3810,Z1130⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u71 Z1158 71),Z2525,Z3829⟩,⟨(R u65 Z447 65),Z1381,Z2767,Z3938⟩,⟨Z656,Z1751,(R (R Z3092 u44 44) u59 59),Z4022⟩,⟨Z948,Z2076,Z3542,Z4126⟩⟩,⟨⟨Z172,Z1212,(R (R Z2616 u55 55) u59 59),Z3866⟩,⟨Z529,(R (R Z1470 u31 31) u61 61),(R Z2881 u55 55),Z3957⟩,⟨Z737,(R u34 Z1802 34),(R u63 Z3235 63),Z4042⟩,⟨(R u82 Z1007 82),(R (R Z2191 u44 44) u59 59),Z3613,Z4150⟩⟩,⟨⟨Z288,Z1254,Z2673,Z3897⟩,⟨Z562,(R u32 Z1503 32),(R u123 Z2942 123),Z3976⟩,⟨(R u32 Z791 32),Z1886,Z3328,Z4061⟩,⟨Z1048,Z2276,Z3684,Z4166⟩⟩,⟨⟨(R u71 Z345 71),(R Z1311 u28 28),(R (R Z2721 u55 55) u61 61),Z3918⟩,⟨Z631,(R u32 Z1620 32),Z3004,Z3998⟩,⟨(R u82 Z906 82),(R u110 (R u98 Z1948 98) 110),Z3473,Z4108⟩,⟨(R u18 Z1087 18),(R u112 (R u110 Z2369 110) 112),Z3773,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1182,(R u34 (R u18 Z2551 18) 34),Z3835⟩,⟨Z455,Z1423,Z2782,Z3942⟩,⟨Z660,Z1765,(R u123 (R u108 Z3105 108) 123),Z4027⟩,⟨Z960,Z2086,Z3566,Z4130⟩⟩,⟨⟨(R Z190 u66 66),Z1224,(R u123 Z2628 123),Z3875⟩,⟨Z534,Z1479,(R (R (R Z2906 u104 104) u119 119) u128 128),Z3961⟩,⟨(R (R Z749 u7 7) u31 31),(R u98 Z1828 98),(R u63 (R u32 Z3268 32) 63),Z4046⟩,⟨(R u82 Z1012 82),(R Z2196 u59 59),Z3617,Z4154⟩⟩,⟨⟨(R u71 Z330 71),Z1267,Z2683,Z3902⟩,⟨(R u108 Z600 108),(R u32 Z1512 32),(R Z2963 u125 125),Z3980⟩,⟨(R u18 (R u1 Z836 1) 18),Z1898,Z3339,Z4079⟩,⟨Z1058,(R (R Z2300 u46 46) u61 61),Z3718,Z1058⟩⟩,⟨⟨(R u71 Z349 71),(R u82 Z1325 82),Z2732,Z3922⟩,⟨Z638,(R u32 (R Z1630 u31 31) 32),(R u127 (R u123 Z3045 123) 127),Z4007⟩,⟨(R u82 Z912 82),(R (R Z1982 u7 7) u55 55),Z3495,Z4112⟩,⟨(R u82 Z1107 82),(R u110 (R Z2380 u106 106) 110),Z3789,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨Z88,(R u32 Z1190 32),(R u98 (R u82 Z2577 82) 98),Z3849⟩,⟨Z515,(R Z1445 u96 96),Z2793,Z3947⟩,⟨Z666,Z1777,(R (R Z3198 u46 46) u61 61),Z4031⟩,⟨Z967,(R (R Z2112 u97 97) u106 106),Z3577,Z4142⟩⟩,⟨⟨(R u1 Z212 1),(R Z1234 u96 96),Z2647,Z3881⟩,⟨Z544,(R (R Z1495 u95 95) u125 125),(R (R Z2911 u104 104) u128 128),Z3965⟩,⟨Z778,Z1852,Z3317,Z4051⟩,⟨Z1027,(R u112 (R u108 Z2254 108) 112),Z3632,Z4158⟩⟩,⟨⟨(R u71 Z334 71),Z1280,Z2694,Z3908⟩,⟨Z619,(R u32 Z1516 32),Z2969,Z3984⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1903 u97 97),Z3445,Z4093⟩,⟨Z1069,(R u110 Z2311 110),Z3724,Z1069⟩⟩,⟨⟨(R u1 Z420 1),Z1337,(R (R Z2748 u119 119) u125 125),Z3929⟩,⟨Z646,(R u34 (R u1 Z1668 1) 34),(R u127 (R u123 Z3055 123) 127),Z4012⟩,⟨Z922,Z2014,Z3505,Z4117⟩,⟨(R u82 Z1120 82),(R u63 Z2399 63),Z3803,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u32 Z1197 32),Z2594,Z3860⟩,⟨Z522,Z1453,Z2804,Z3953⟩,⟨Z703,Z1789,(R u110 Z3220 110),Z4036⟩,⟨(R u82 Z997 82),Z2170,Z3591,Z4146⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z1242,Z2656,Z3885⟩,⟨Z551,(R (R Z1499 u95 95) u125 125),(R (R Z2933 u59 59) u61 61),Z3971⟩,⟨(R u32 Z783 32),Z1868,Z3323,Z4057⟩,⟨Z1039,(R u112 (R u108 Z2266 108) 112),Z3644,Z4162⟩⟩,⟨⟨(R u71 Z341 71),Z1286,Z2700,Z3914⟩,⟨Z624,Z1534,Z2978,Z3994⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1911 34),Z3463,Z4103⟩,⟨Z1076,(R u112 (R u110 Z2359 110) 112),Z3741,Z1076⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z1364 u28 28) u31 31) u59 59),Z2755,Z3934⟩,⟨Z651,(R u98 Z1737 98),(R u127 (R u123 Z3062 123) 127),Z4016⟩,⟨Z935,Z2021,Z3536,Z4121⟩,⟨(R (R Z1151 u31 31) u55 55),Z2499,Z3817,(R (R Z1151 u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u71 Z1161 71),(R Z2537 u97 97),Z3830⟩,⟨(R u65 Z449 65),(R u123 Z1382 123),Z2768,Z3939⟩,⟨Z657,Z1754,(R (R Z3093 u28 28) u59 59),Z4023⟩,⟨Z949,Z2077,Z3543,Z4127⟩⟩,⟨⟨Z175,Z1214,(R (R Z2619 u55 55) u59 59),Z3868⟩,⟨Z530,(R (R Z1471 u31 31) u61 61),(R Z2883 u55 55),Z3958⟩,⟨(R (R Z745 u7 7) u31 31),(R u34 Z1811 34),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4043⟩,⟨(R u82 Z1008 82),(R (R Z2193 u44 44) u59 59),Z3614,Z4151⟩⟩,⟨⟨(R Z298 u66 66),Z1256,Z2678,Z3899⟩,⟨Z564,(R u32 Z1504 32),(R u123 Z2952 123),Z3977⟩,⟨(R u32 Z794 32),Z1892,Z3333,Z4062⟩,⟨Z1051,Z2294,Z3686,Z4167⟩⟩,⟨⟨(R u71 Z346 71),(R u82 Z1316 82),(R (R Z2722 u55 55) u61 61),Z3919⟩,⟨Z633,(R u32 (R (R Z1627 u28 28) u31 31) 32),(R Z3015 u106 106),Z4004⟩,⟨(R u82 Z907 82),(R u110 (R u98 Z1949 98) 110),Z3488,Z4109⟩,⟨(R u18 Z1089 18),(R u112 (R u110 Z2370 110) 112),Z3774,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u32 Z1184 32),(R u34 (R u18 Z2557 18) 34),Z3837⟩,⟨Z486,Z1428,Z2783,Z3943⟩,⟨Z663,Z1766,(R u123 (R u108 Z3107 108) 123),Z4028⟩,⟨Z961,Z2103,Z3572,Z4131⟩⟩,⟨⟨(R Z191 u66 66),Z1227,(R u123 Z2629 123),Z3876⟩,⟨Z539,Z1481,(R (R Z2907 u119 119) u128 128),Z3962⟩,⟨(R (R Z750 u7 7) u31 31),(R u108 (R u98 Z1839 98) 108),(R u63 Z3269 63),Z4047⟩,⟨Z1023,(R u123 (R u108 Z2199 108) 123),Z3618,Z4155⟩⟩,⟨⟨(R u71 Z331 71),Z1268,Z2690,Z3904⟩,⟨(R u108 Z611 108),(R u32 Z1513 32),Z2965,Z3981⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1899 u97 97),Z3341,Z4081⟩,⟨Z1063,(R Z2302 u61 61),Z3719,Z1063⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R u82 Z1329 82),Z2736,Z3923⟩,⟨Z640,(R u32 (R (R Z1631 u28 28) u31 31) 32),(R u127 (R u123 Z3049 123) 127),Z4008⟩,⟨(R u82 Z914 82),(R (R Z1983 u7 7) u55 55),Z3496,Z4113⟩,⟨(R u82 Z1109 82),(R u63 Z2394 63),Z3792,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u32 Z1191 32),(R u98 (R u82 Z2583 82) 98),Z3854⟩,⟨Z518,(R Z1446 u96 96),Z2794,Z3949⟩,⟨Z669,Z1778,(R Z3199 u61 61),Z4032⟩,⟨Z970,(R (R Z2114 u97 97) u106 106),Z3578,Z4143⟩⟩,⟨⟨(R u1 Z213 1),Z1235,Z2652,Z3882⟩,⟨Z545,(R (R Z1496 u95 95) u125 125),Z2912,Z3967⟩,⟨Z779,Z1854,Z3318,Z4053⟩,⟨Z1032,(R u112 (R u108 Z2255 108) 112),Z3635,Z4159⟩⟩,⟨⟨(R u71 Z335 71),Z1282,Z2695,Z3911⟩,⟨Z620,Z1525,Z2971,Z3985⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1904 u97 97),Z3446,Z4095⟩,⟨Z1070,(R (R Z2328 u111 111) u125 125),Z3733,Z1070⟩⟩,⟨⟨(R u1 Z421 1),Z1341,(R (R Z2750 u119 119) u125 125),Z3930⟩,⟨Z647,(R u34 (R u1 Z1669 1) 34),(R u127 (R u123 Z3056 123) 127),Z4013⟩,⟨Z924,Z2015,Z3517,Z4118⟩,⟨(R u82 Z1121 82),(R u63 Z2401 63),Z3805,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u32 Z1200 32),Z2598,Z3861⟩,⟨Z524,Z1455,Z2805,Z3954⟩,⟨(R Z718 u80 80),(R Z1796 u97 97),(R u110 Z3222 110),Z4038⟩,⟨(R u82 Z998 82),Z2181,Z3595,Z4147⟩⟩,⟨⟨(R u65 Z237 65),Z1247,Z2664,Z3886⟩,⟨Z555,Z1500,(R (R Z2934 u59 59) u61 61),Z3973⟩,⟨(R u32 Z785 32),Z1877,Z3324,Z4058⟩,⟨Z1043,(R u112 (R u108 Z2267 108) 112),Z3651,Z4163⟩⟩,⟨⟨(R u71 Z342 71),Z1288,Z2707,Z3915⟩,⟨Z625,Z1535,Z2991,Z3995⟩,⟨(R u82 Z901 82),(R u34 Z1917 34),Z3464,Z4104⟩,⟨(R u18 Z1077 18),(R u110 Z2363 110),Z3756,(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z1366 u28 28) u31 31) u59 59),Z2756,Z3935⟩,⟨Z652,(R u98 Z1740 98),(R u127 (R u123 Z3063 123) 127),Z4017⟩,⟨Z936,Z2064,Z3538,Z4122⟩,⟨(R (R (R Z1153 u7 7) u31 31) u55 55),Z2511,Z3823,(R (R (R Z1153 u7 7) u31 31) u55 55)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
