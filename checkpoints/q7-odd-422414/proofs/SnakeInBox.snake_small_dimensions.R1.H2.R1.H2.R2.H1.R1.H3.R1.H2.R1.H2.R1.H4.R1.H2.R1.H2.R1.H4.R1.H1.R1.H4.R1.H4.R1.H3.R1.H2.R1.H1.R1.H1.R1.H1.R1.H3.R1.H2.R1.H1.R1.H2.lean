import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2577738 : Store4 := (node (node (node (node (node (lf 548871) (lf 3825639475) (lf 1941733) (lf 10469359644)) (node (lf 6493974569610265067656) (lf 35738222026805) (lf 7449960495) (lf 138550679928886)) (node (lf 103914386137229) (lf 14564270217) (lf 66527500640313) (lf 16644874360)) (node (lf 12416524455) (lf 7852499029) (lf 3195139) (lf 12416524455))) (node (node (lf 11208351879) (lf 4353710854812276670486) (lf 136904835670185) (lf 12215148598)) (node (lf 14161436819) (lf 851282596235411612) (lf 132507057856721) (lf 827456)) (node (lf 122056529363094) (lf 14832771277) (lf 8389615723) (lf 138555109113976)) (node (lf 1053944578863022218) (lf 5973401673) (lf 3318163) (lf 1053944578863022218))) (node (node (lf 13624254603) (lf 31339772715033) (lf 1071986469458690250) (lf 16241680498)) (node (lf 12282159239) (lf 581699) (lf 134156727763122) (lf 15704342595)) (node (lf 88521223381137) (lf 8781650092566125297806) (lf 139104664395965) (lf 88521223381137)) (node (lf 4058562945234340462606) (lf 67075712827418) (lf 100065222246416) (lf 4058562945234340462606))) (node (node (lf 1171471) (lf 1116994424628740264) (lf 139104127639725) (lf 16241279022)) (node (lf 7969822190145161560200) (lf 1876169) (lf 9298276040563618513076) (lf 136353267253326)) (node (lf 1482925) (lf 114912858284177) (lf 974911) (lf 1482925)) (node (lf 1466419) (lf 50583441113120) (lf 100065759117336) (lf 1466419)))) (node (node (node (lf 1204359) (lf 12685058227) (lf 4353927054535982366758) (lf 13087506460)) (node (lf 7674638256168252850312) (lf 35738221977629) (lf 16175194347) (lf 12482953274)) (node (lf 8117414157133615939732) (lf 113813212455051) (lf 4722911483302723125304) (lf 16241279078)) (node (lf 15637815465) (lf 14295916693) (lf 3195173) (lf 15637815465))) (node (node (lf 13356032135) (lf 828762948696850582) (lf 4501501009324950700106) (lf 548899)) (node (lf 117108525703317) (lf 1135011022027194524) (lf 1085498367650955440) (lf 16107044928)) (node (lf 1318945) (lf 14832738445) (lf 1007731) (lf 1318945)) (node (lf 11611234445) (lf 5973385241) (lf 3244397) (lf 11611234445))) (node (node (lf 11476885643) (lf 66524816023593) (lf 1062978719843958954) (lf 12214255662)) (node (lf 101715631349911) (lf 1630403) (lf 68727597867093) (lf 16241942642)) (node (lf 811043) (lf 5436465229) (lf 139104597278908) (lf 811043)) (node (lf 62125695688745) (lf 1024093) (lf 113259361976336) (lf 62125695688745))) (node (node (lf 9731956875) (lf 4501284810151336230938) (lf 132507057627309) (lf 12214337590)) (node (lf 10537361547) (lf 1026937276964864194) (lf 8121147507) (lf 835670)) (node (lf 1368103) (lf 1080978823360118984) (lf 1949918) (lf 1368103)) (node (lf 92487031301390908245950482) (lf 576511335744536608) (lf 13087473688) (lf 92487031301390908245950482)))) (node (node (node (lf 1335435) (lf 16443187381) (lf 62129454243913) (lf 128653330300956)) (node (lf 10403094675) (lf 68723839311901) (lf 1974385) (lf 131953878499386)) (node (lf 14966595739) (lf 1053954476615417994) (lf 136904835801273) (lf 133056611369066)) (node (lf 8560118009301034123400) (lf 16443482325) (lf 3326245) (lf 8560118009301034123400))) (node (node (lf 92919001391241) (lf 101167352037526) (lf 131407546245347) (lf 704547)) (node (lf 47832447000599) (lf 4228341815) (lf 4501537042520553046066) (lf 13825065027)) (node (lf 4362346525) (lf 495439944778072078) (lf 1007675) (lf 4362346525)) (node (lf 15906250925) (lf 136903761928345) (lf 3342709) (lf 15906250925))) (node (node (lf 86321394720907) (lf 101717107974297) (lf 68727060930637) (lf 1597486)) (node (lf 119309428007063) (lf 598083) (lf 139104933028083) (lf 16913031292)) (node (lf 1859747) (lf 62127843434513) (lf 1056891) (lf 1859747)) (node (lf 35737416572945) (lf 8389369885) (lf 131951059927056) (lf 35737416572945))) (node (node (lf 13892722831) (lf 103916399583387) (lf 9298240007367613317292) (lf 12214517814)) (node (lf 12550627475) (lf 7047159881) (lf 7986896999) (lf 16643981398)) (node (lf 100616656707719) (lf 7718232147) (lf 8658067521) (lf 100616656707719)) (node (lf 133603213615283) (lf 1053967672365564066) (lf 15369175064) (lf 133603213615283)))) (node (node (node (lf 873787397950750854) (lf 1499191) (lf 108807751488355205353373736) (lf 138548935098396)) (node (lf 12013723795) (lf 139100906021037) (lf 4722875450107926020144) (lf 548928)) (node (lf 14966546575) (lf 14027432139) (lf 1121530463204868280) (lf 136355548954736)) (node (lf 129205167038635) (lf 531473140380483606) (lf 3178821) (lf 129205167038635))) (node (node (lf 900812294652502150) (lf 31339772813337) (lf 130307900334251) (lf 15704809578)) (node (lf 10268893319) (lf 4722659250934311747632) (lf 134706483716275) (lf 827459)) (node (lf 4362346513) (lf 114912858300559) (lf 4722929499901061201980) (lf 4362346513)) (node (lf 8707709976289488486540) (lf 8255152203) (lf 83572547584016) (lf 8707709976289488486540))) (node (node (lf 95118293082253) (lf 136901614297241) (lf 139104396091627) (lf 1876014)) (node (lf 7969714099905612644488) (lf 1679555) (lf 139104664576181) (lf 13825261646)) (node (lf 1482915) (lf 7583965201) (lf 1007735) (lf 1482915)) (node (lf 97318323159184) (lf 121510263619740) (lf 85772107743256) (lf 97318323159184))) (node (node (lf 1187857) (lf 103366643761306) (lf 7584211023) (lf 128655075131446)) (node (lf 103914386186389) (lf 14564335817) (lf 7986798647) (lf 16107044965)) (node (lf 3825541159) (lf 116562394103954) (lf 1056881) (lf 3825541159)) (node (lf 133603213598867) (lf 893029) (lf 133051108442136) (lf 133603213598867))))) (node (node (node (node (lf 548875) (lf 4094107701) (lf 2007269) (lf 100066027552796)) (node (lf 7674566190327676371080) (lf 35738222026797) (lf 7449927759) (lf 12482773050)) (node (lf 121508719730829) (lf 15638012041) (lf 4722911483303528562776) (lf 16913309820)) (node (lf 11342766217) (lf 14564368595) (lf 3350935) (lf 11342766217))) (node (node (lf 13355835527) (lf 101717107957927) (lf 1080992018976014504) (lf 12483584058)) (node (lf 7748434236364146507923) (lf 1135011022429913260) (lf 1085498367919587536) (lf 1876032)) (node (lf 122056529363086) (lf 15906513101) (lf 1024123) (lf 122056529363086)) (node (lf 1417261) (lf 8120901719) (lf 3309923) (lf 1417261))) (node (node (lf 10403045515) (lf 66524279136281) (lf 1071986469458690218) (lf 16643981347)) (node (lf 819738705199775878) (lf 614467) (lf 133605831098546) (lf 15705071722)) (node (lf 88521156264080) (lf 8781650092566125265038) (lf 139104127525053) (lf 88521156264080)) (node (lf 1450033) (lf 1810525) (lf 102264245534736) (lf 1450033))) (node (node (lf 43433863553039) (lf 1116994424494424216) (lf 130307900154029) (lf 16643981358)) (node (lf 1269787) (lf 1745101) (lf 9150688575524852891828) (lf 138552290541646)) (node (lf 1876141) (lf 132505178595473) (lf 909375) (lf 1876141)) (node (lf 63225610018867) (lf 70374918914080) (lf 102264782405656) (lf 63225610018867)))) (node (node (node (lf 1335431) (lf 12148170901) (lf 4353927053985891008550) (lf 113260167282716)) (node (lf 7674638256168252833928) (lf 68723839311925) (lf 16175194319) (lf 15369453626)) (node (lf 8117414157133615939724) (lf 129206509461643) (lf 136905641238745) (lf 16643981414)) (node (lf 12416524425) (lf 14832836821) (lf 3227941) (lf 12416524425))) (node (node (lf 84122371432583) (lf 101167352135846) (lf 4501501009324950700074) (lf 1597603)) (node (lf 954862087250813074) (lf 4362592315) (lf 1085497268139327664) (lf 16241279040)) (node (lf 35736342732825) (lf 15906480269) (lf 8255332411) (lf 35736342732825)) (node (lf 15906218155) (lf 5973286937) (lf 3342701) (lf 15906218155))) (node (node (lf 13624369291) (lf 66524816023577) (lf 1071985919098699946) (lf 12482723886)) (node (lf 119307817394327) (lf 1663171) (lf 68727597867061) (lf 16643981379)) (node (lf 1368227) (lf 5436465225) (lf 139104060407996) (lf 1368227)) (node (lf 35737416622097) (lf 761885) (lf 9664380944) (lf 35737416622097))) (node (node (lf 113809185431691) (lf 4501284810151336165402) (lf 139104127393965) (lf 12214362166)) (node (lf 12550643867) (lf 1630279) (lf 8121147495) (lf 15704342614)) (node (lf 56628003282983) (lf 941365585509941392) (lf 8658067577) (lf 56628003282983)) (node (lf 102816619602099) (lf 1859683) (lf 113259898847256) (lf 102816619602099)))) (node (node (node (lf 1597579) (lf 12685058197) (lf 62129454243881) (lf 131951865233436)) (node (lf 12013707411) (lf 103916399665309) (lf 62129856716849) (lf 133053390143546)) (node (lf 10805764239) (lf 1679437) (lf 136905574121688) (lf 136355146301546)) (node (lf 1400875) (lf 14832803989) (lf 3162419) (lf 1400875))) (node (node (lf 110511187435657) (lf 100617260679318) (lf 131407546245323) (lf 1335382)) (node (lf 10256632912558071889926) (lf 4228341807) (lf 4501537042520552914994) (lf 13826023502)) (node (lf 35736342700049) (lf 495439944778039310) (lf 2072701) (lf 35736342700049)) (node (lf 12684992653) (lf 136354006204616) (lf 3252619) (lf 12684992653))) (node (node (lf 95117487743115) (lf 136901614297269) (lf 68727060930605) (lf 13825065006)) (node (lf 119307817394325) (lf 630851) (lf 136905641320661) (lf 13825130574)) (node (lf 10773348927599370633250) (lf 7583965261) (lf 1056887) (lf 10773348927599370633250)) (node (lf 62126769446929) (lf 139103053717661) (lf 133050571571216) (lf 62126769446929))) (node (node (lf 13892706443) (lf 102816351084699) (lf 1957999) (lf 12214640694)) (node (lf 12550627467) (lf 14027399367) (lf 7986896983) (lf 16912449622)) (node (lf 92370185240710) (lf 5839151123) (lf 8658034801) (lf 92370185240710)) (node (lf 102816619585683) (lf 1089996469384528034) (lf 10201382936) (lf 102816619585683)))) (node (node (node (lf 9597689991) (lf 4353710855362368127014) (lf 136905372803273) (lf 376867)) (node (lf 14161207443) (lf 139100906021021) (lf 4722875450107657584688) (lf 1597504)) (node (lf 14966513807) (lf 14832738507) (lf 136904768684216) (lf 138554572243056)) (node (lf 129205167022219) (lf 531473140380385302) (lf 3260741) (lf 129205167022219))) (node (node (lf 5033287691) (lf 35737953558569) (lf 130307900137643) (lf 16107044899)) (node (lf 12282175639) (lf 4722659250934311747616) (lf 134706483585203) (lf 1876163)) (node (lf 10805813401) (lf 8781650092566125297862) (lf 4722929499900524331068) (lf 10805813401)) (node (lf 4058562945784431853606) (lf 67076383981642) (lf 85771570872336) (lf 4058562945784431853606))) (node (node (lf 112710479126669) (lf 136901614280857) (lf 132507057873101) (lf 835630)) (node (lf 7969822190145161576596) (lf 1745091) (lf 134706483601589) (lf 128656685744206)) (node (lf 1417385) (lf 132505178595533) (lf 1007727) (lf 1417385)) (node (lf 131953275011240) (lf 1827023) (lf 10200834072) (lf 131953275011240))) (node (node (lf 114908697059469) (lf 846779546229620890) (lf 7584210991) (lf 131953610063926)) (node (lf 121506572230805) (lf 15638077641) (lf 7986667575) (lf 16108003440)) (node (lf 7046766631) (lf 1089987672217763986) (lf 8657969217) (lf 7046766631)) (node (lf 6863008549520194945170) (lf 958565) (lf 136349643374616) (lf 6863008549520194945170))))) (node (node (node (node (lf 9518817198302440800262) (lf 7852204085) (lf 4353927054535982596166) (lf 102265050841116)) (node (lf 7674638247921714299016) (lf 35738222026781) (lf 7449927727) (lf 13087752250)) (node (lf 6936696433977169445004) (lf 1663051) (lf 4722911483303528562744) (lf 15704342630)) (node (lf 15637749927) (lf 14832804051) (lf 3211543) (lf 15637749927))) (node (node (lf 11208417415) (lf 101717107957911) (lf 1117020815994978472) (lf 524323)) (node (lf 86321931657363) (lf 1135011022429913244) (lf 1085498367919587504) (lf 835648)) (node (lf 122056529330318) (lf 14027432077) (lf 8389615675) (lf 122056529330318)) (node (lf 11879686315) (lf 5973401625) (lf 3309929) (lf 11879686315))) (node (node (lf 11476787339) (lf 35737953542169) (lf 8781713157805590528170) (lf 16644333688)) (node (lf 1253401) (lf 680003) (lf 2007157) (lf 16107044931)) (node (lf 319523) (lf 8781650092016033906830) (lf 139104597410012) (lf 319523)) (node (lf 35737416622125) (lf 761941) (lf 9664200720) (lf 35737416622125))) (node (node (lf 43433863536651) (lf 1531963) (lf 139104396091597) (lf 16912449582)) (node (lf 3959660571) (lf 1876173) (lf 9298262528114529304756) (lf 827478)) (node (lf 1876149) (lf 132505178579089) (lf 576527830432464958) (lf 1876149)) (node (lf 63225878470707) (lf 70374918848544) (lf 10201071640) (lf 63225878470707)))) (node (node (node (lf 1597575) (lf 16443154611) (lf 1908841) (lf 10469687324)) (node (lf 5570224147) (lf 35738221912093) (lf 16040943823) (lf 12483084346)) (node (lf 8117414155484147122316) (lf 1053955576194228418) (lf 136905641238713) (lf 16912449638)) (node (lf 15637881001) (lf 16443449557) (lf 3260709) (lf 15637881001))) (node (node (lf 92919001325703) (lf 101167352135830) (lf 4501501009324950503466) (lf 13825064995)) (node (lf 954862087519248530) (lf 4362592311) (lf 1990771) (lf 16643981376)) (node (lf 2214830105) (lf 1695823) (lf 1007723) (lf 2214830105)) (node (lf 12685025453) (lf 8120901657) (lf 3285391) (lf 12685025453))) (node (node (lf 13624500363) (lf 94298575369917379513745432) (lf 1941613) (lf 524334)) (node (lf 101715094462601) (lf 1728707) (lf 112434676543674628493180980) (lf 16644595832)) (node (lf 1400995) (lf 7583965263) (lf 1139544861982818492) (lf 1400995)) (node (lf 62126769446959) (lf 8389369933) (lf 9664512016) (lf 62126769446959))) (node (node (lf 9731956871) (lf 103916399648939) (lf 8855504637150434525356) (lf 13087719478)) (node (lf 102814874558611) (lf 56630687948871) (lf 8121147479) (lf 16107044950)) (node (lf 56628540203047) (lf 1728595) (lf 8658067569) (lf 56628540203047)) (node (lf 100617462112403) (lf 63229100089443) (lf 10201251864) (lf 100617462112403)))) (node (node (node (lf 1335443) (lf 16443220149) (lf 66528037642281) (lf 133051376877596)) (node (lf 14161191059) (lf 139100906021045) (lf 4722875450107926216784) (lf 136351925076026)) (node (lf 14966595735) (lf 7315497035) (lf 136905574121656) (lf 138554169589866)) (node (lf 58827831894059) (lf 16443416725) (lf 3211577) (lf 58827831894059))) (node (node (lf 110512261177481) (lf 1515577) (lf 131407546245291) (lf 835619)) (node (lf 10268893331) (lf 4228309039) (lf 4501537041969656250418) (lf 704579)) (node (lf 2214797329) (lf 495439394686681102) (lf 68727732084797) (lf 2214797329)) (node (lf 15906349229) (lf 119311240331416) (lf 3187075) (lf 15906349229))) (node (node (lf 95118293049483) (lf 101717107875993) (lf 110016824868412175078228012) (lf 704558)) (node (lf 119309428007061) (lf 11953940565911115726914) (lf 136905641320629) (lf 13825253454)) (node (lf 1384611) (lf 5436448785) (lf 1056879) (lf 1384611)) (node (lf 132503030833297) (lf 139103053652125) (lf 136349106503696) (lf 132503030833297))) (node (node (lf 13892706439) (lf 103366643826858) (lf 7584211051) (lf 15369420854)) (node (lf 837755303000948874) (lf 14564270279) (lf 7986896951) (lf 1876070)) (node (lf 100066766635142) (lf 133604958691475) (lf 1056889) (lf 100066766635142)) (node (lf 133603213631667) (lf 8929278099347788546210) (lf 128653061865496) (lf 133603213631667)))) (node (node (node (lf 11208302727) (lf 4353710855362368126998) (lf 136905372803241) (lf 1335342)) (node (lf 12013756563) (lf 139100905971869) (lf 132507192107241) (lf 13825065024)) (node (lf 87971266216078) (lf 15906480331) (lf 1121530463204868280) (lf 136355683172466)) (node (lf 837764100167843978) (lf 1777753) (lf 3293509) (lf 837764100167843978))) (node (node (lf 9597722763) (lf 35737953558553) (lf 131407411962027) (lf 16107462768)) (node (lf 100615582834823) (lf 4722659250934311682080) (lf 134156727894226) (lf 835651)) (node (lf 10805813393) (lf 8191291231262545068174) (lf 139104664527069) (lf 10805813393)) (node (lf 4058562945784431853582) (lf 67076383981594) (lf 10939924496) (lf 4058562945784431853582))) (node (node (lf 112711552868493) (lf 136901614182553) (lf 132507057873069) (lf 15704342574)) (node (lf 7969822186296669536392) (lf 1679561) (lf 139104933028053) (lf 131955220676686)) (node (lf 1482921) (lf 114912858316945) (lf 1007679) (lf 1482921)) (node (lf 131953275011216) (lf 6241853521) (lf 10939990040) (lf 131953275011216))) (node (node (lf 114910844559501) (lf 102816283967642) (lf 7449960551) (lf 133053121708086)) (node (lf 103914386186381) (lf 14027399305) (lf 2039929) (lf 16241279077)) (node (lf 7046897705) (lf 1744981) (lf 1056833) (lf 7046897705)) (node (lf 8929043885775664726162) (lf 1876195) (lf 138548666662936) (lf 8929043885775664726162))))) (node (node (node (node (lf 1138823) (lf 12416622771) (lf 4353927054535982596134) (lf 10469507100)) (node (lf 7674638256168252850316) (lf 68723839311931) (lf 7449731119) (lf 113262180548666)) (node (lf 8117288054694580748428) (lf 7181295691) (lf 4722911483303528431672) (lf 16107044966)) (node (lf 12416589993) (lf 16443416787) (lf 3178789) (lf 12416589993))) (node (node (lf 13355901063) (lf 100617327796375) (lf 1925227) (lf 1335360)) (node (lf 99516339658901) (lf 1135011022429847708) (lf 1085498367919390896) (lf 15704342592)) (node (lf 122056126677134) (lf 15906611405) (lf 8255332459) (lf 122056126677134)) (node (lf 12684992683) (lf 66526426882073) (lf 3342697) (lf 12684992683))) (node (node (lf 13624270987) (lf 35737953443865) (lf 1071986469458493610) (lf 16912769148)) (node (lf 119307280507029) (lf 811075) (lf 68727597867123) (lf 16107724912)) (node (lf 417827) (lf 1712209) (lf 139104597409980) (lf 417827)) (node (lf 35737416622121) (lf 761933) (lf 13087408144) (lf 35737416622121))) (node (node (lf 43433863536647) (lf 4501284810151336230954) (lf 139104396091565) (lf 102266795671606)) (node (lf 10537361555) (lf 1876181) (lf 9298276040562678857908) (lf 1876054)) (node (lf 1026919682631073954) (lf 132505178546321) (lf 1958111) (lf 1026919682631073954)) (node (lf 63225878437907) (lf 70374650413088) (lf 10201096216) (lf 63225878437907)))) (node (node (node (lf 1204363) (lf 12685090997) (lf 66528037642343) (lf 10469818396)) (node (lf 3422773267) (lf 68723839311917) (lf 131957436268750) (lf 128655343566906)) (node (lf 8117414157133615890572) (lf 927853687049044106) (lf 136905641107641) (lf 131957099724906)) (node (lf 15637749897) (lf 14564368533) (lf 3309861) (lf 15637749897))) (node (node (lf 110511187370119) (lf 828762948696850582) (lf 4501501008774590709802) (lf 13825761358)) (node (lf 1237015) (lf 4362592303) (lf 4501537042520553046098) (lf 16912449600)) (node (lf 2214830097) (lf 495439944778072134) (lf 8255266875) (lf 2214830097)) (node (lf 11879686285) (lf 136903762026649) (lf 3309941) (lf 11879686285))) (node (node (lf 7453250302387237781643) (lf 94300641405253634983526424) (lf 68727060930667) (lf 548910)) (node (lf 119307280507017) (lf 1859779) (lf 112434676557187076642734132) (lf 16912449603)) (node (lf 1466531) (lf 5436465169) (lf 1139544861982818492) (lf 1466531)) (node (lf 62125695688721) (lf 8389369885) (lf 128652524994576) (lf 62125695688721))) (node (node (lf 113809185431687) (lf 103916399648923) (lf 9298226494919463764140) (lf 113261912113206)) (node (lf 102814874558603) (lf 109964519030918) (lf 8121147447) (lf 16241279062)) (node (lf 56628003266567) (lf 5839167571) (lf 1056893) (lf 56628003266567)) (node (lf 133602945179827) (lf 106994141370980030466244642) (lf 10201374744) (lf 133602945179827)))) (node (node (node (lf 1597587) (lf 9002857885867424759956) (lf 108807751456828358694338600) (lf 136349911810076)) (node (lf 10403111059) (lf 103916399599773) (lf 4722875450107926216752) (lf 138550948364346)) (node (lf 14966546583) (lf 6241787981) (lf 136905573990584) (lf 133057014022256)) (node (lf 102815948431499) (lf 531473140380483654) (lf 3277113) (lf 102815948431499))) (node (node (lf 900803498022609030) (lf 35737953558581) (lf 130307900334283) (lf 1335398)) (node (lf 100615582834835) (lf 35738221944865) (lf 134706483716307) (lf 1597526)) (node (lf 4362346521) (lf 122609573945547) (lf 4722929499901061333084) (lf 4362346521)) (node (lf 15906218125) (lf 8255152211) (lf 3219847) (lf 15906218125))) (node (node (lf 112710479093899) (lf 136901614297257) (lf 110016824881924623227781164) (lf 827438)) (node (lf 6789122479188201341064) (lf 1646787) (lf 139104664576213) (lf 15369617486)) (node (lf 1417379) (lf 7583965257) (lf 1056831) (lf 1417379)) (node (lf 132503030800529) (lf 138553297895628) (lf 138548129792016) (lf 132503030800529))) (node (node (lf 927820697673220230) (lf 103366643826842) (lf 7584211047) (lf 12214648886)) (node (lf 86322065875085) (lf 15638012103) (lf 7986798679) (lf 15705350250)) (node (lf 1384489) (lf 133055135768770) (lf 8658034753) (lf 1384489)) (node (lf 133602945163411) (lf 860261) (lf 131951596797976) (lf 133602945163411)))) (node (node (node (lf 10134610055) (lf 4353710855362368028694) (lf 132506789159081) (lf 12214255651)) (node (lf 14161240211) (lf 139100905906333) (lf 132507192074449) (lf 704576)) (node (lf 999887088542466190) (lf 13758980237) (lf 8389615731) (lf 138554706460786)) (node (lf 1053936882281627786) (lf 5973401685) (lf 3342661) (lf 1053936882281627786))) (node (node (lf 11476770955) (lf 66524816023607) (lf 129207851638955) (lf 16241279011)) (node (lf 12282159251) (lf 4722659250934043246624) (lf 134156727894194) (lf 1597542)) (node (lf 10805780625) (lf 8781587041621250719886) (lf 139104664527037) (lf 10805780625)) (node (lf 4058562945784431820814) (lf 67076383916058) (lf 9664053264) (lf 4058562945784431820814))) (node (node (lf 918828892453707914) (lf 833265998702641304) (lf 139104127639757) (lf 16107044910)) (node (lf 7969822190145161576584) (lf 1745097) (lf 139104933028021) (lf 133054732320846)) (node (lf 1876137) (lf 132505178595529) (lf 974959) (lf 1876137)) (node (lf 131953274978448) (lf 70374918914128) (lf 10200924184) (lf 131953274978448))) (node (node (lf 114910844690577) (lf 1548349) (lf 7449960527) (lf 136351656640566)) (node (lf 121508719763613) (lf 15638143177) (lf 66528440393817) (lf 16242221170)) (node (lf 11879653543) (lf 7852433491) (lf 3162371) (lf 11879653543)) (node (lf 8929061900174174208146) (lf 1908965) (lf 10940022812) (lf 8929061900174174208146))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x74e0e781d30c99 0x74c2df81cd0b89 0xd3423c832e83a7 0x11dc23c86d88e47) (w 0xb0416384048e4b 0x5140a484068e4f 0x1ca617c82e88293 0x196a395c4eb0809)) (q (w 0x197a396c70708f6 0x1cb63968477090a 0x102a397c1cb057d 0xeb42f9473182da) (w 0x1c641d685f68e67 0x1cce399870a8e6b 0x1cde20784eb0a05 0x1ce615782ad0c91))) (q (q (w 0x173239dc5310ac9 0x8b239ec70706b2 0x1d06119873f8302 0x86a3a1c4770ac9) (w 0x11023a2c2ad047e 0x1ca23a3c2cb059e 0xd8417447498632 0x16cc2d4435d86ba)) (q (w 0x8b21b0c4550b16 0x7d413a445583ea 0x16a60e682be8b17 0x184a2d9c3cb0c25) (w 0x2bc116474b850a 0x1d3e159864c8e9b 0x1d4627584ed0dd1 0x1bc23a9c47d0e0d)))) (q (q (q (w 0x1d563a8870b09ee 0x1d5e27684fb0cfd 0x1d5c37884ef0ce1 0x1d6e0ca81bc8eb3) (w 0x1d7615782ab0c95 0x18323afc3a307cd 0xeb42f683cb0276 0x4a41f383e50746)) (q (w 0xf9c280849a8ec3 0x7e400c4763857e 0x16d42c94765829e 0x7a60a981e90b0e) (w 0x6ea2c9c21109cd 0x105424b4767839a 0x103c28444158392 0x1dae10381fa8ed3))) (q (q (w 0x1db60d381ab0a8d 0x13023b7c4590945 0x1164220477189a2 0x1abc14d86828ee7) (w 0x48405d86708eeb 0x1adc31980188eef 0x1dee15582bc8ef3 0x1a0a3bec5230d2d)) (q (w 0x1b4400c477f8afa 0x189c00c47818c8e 0x188c00c46278d36 0x160c2cf46238d0a) (w 0x9a23c1c59105aa 0x100c2a2478583c2 0x13ec33447878802 0x188400c47898d3e))))) (q (q (q (q (w 0x8fc37846218cda 0x19fa3c5c69f0ce2 0x59a3c6c6710746 0x16dc2c4478f830a) (w 0x8b22c4c1530b2a 0x1cc091459584b2 0x623c9c0f30f23 0x147c29c479581e6)) (q (w 0x1b9c31981668f2f 0x100420185468f33 0x1c0c32381668f37 0x1a2427686948c8f) (w 0x54c2c185908f3b 0x164605a81208b07 0x134428b479f81e2 0x18cc35b87948f43))) (q (q (w 0x100c26a878e8c67 0x1e3e0a585170a36 0xff43cac403097d 0x9dc02482748f47) (w 0x1e9e03986268f4b 0x1a723d4c0730ca5 0xad432647a78f4e 0x1aaa3d5c7390cd2)) (q (w 0x1aaa3d6c6ad09d2 0x54a3d7c69f09e6 0x11cc2b4436186c2 0x1ece26884be8f63) (w 0x129a3dac4d10a25 0x15d435647b788ca 0xb2417747b98afa 0x14b4298868e8593)))) (q (q (q (w 0x1afc23b86c68f77 0x1efe1b887088f7b 0x1f0630082910cc9 0x19343e1c4870d39) (w 0x93e2c4824e8f8b 0x162630e86510031 0x2441c980fb0159 0x1acc31780188f8f)) (q (w 0x1f2610580ac8c5f 0x1f2e1fe84030979 0x12a20b9c14b02e5 0xbec21247cd830a) (w 0x1bba3e7c4a7094a 0x14523e8c4f709e2 0x8b23e9c3ff0806 0x12a23eac0b703e6))) (q (q (w 0x1c3a3ebc2f905fe 0x11d432e47538ea6 0xfd23a9c75308f6 0xfd6009804b088e) (w 0x1f6632a83a30cc5 0x1f6e0d381b5088d 0x9a23eec0b1043d 0x11404047df83ca)) (q (w 0x103c24a47e1807e 0x1f960f982768fc7 0x7623f3c1310575 0x113c29b47e9830e) (w 0x1fb60f084b08fd7 0x11ba3f7c1c30379 0x83c13b446f8802 0x6540e047f1840e)))))) (q (q (q (q (q (w 0x9f40d3819e8fe7 0x16d42bf47f584ee 0x54c00285870aff 0x16d61c780ac8b0f) (w 0x62179c2f30591 0x14ea3fbc0c1017e 0x9c1a147f9889e 0xd1417983408ff7)) (q (w 0x1ff60f0821c85e7 0xafa3ffc27f0575 0x8fc2fd48018386 0xfb42174803847a) (w 0x1a540ca8662900b 0x192411f864c900f 0x202e1af82e89013 0xfca406c16d0381))) (q (q (w 0x4921f9c15107fa 0x12c225480f80ea 0xbec1b548118092 0x112a409c4a5094e) (w 0xafa40ac045008e 0x11642214817847e 0x206e0f2821a9033 0x2076262827f0a91)) (q (w 0x6f240fc4590a89 0x8fc366482180c2 0x5b40df48238d36 0x152c10a8544904b) (w 0xfa61ac83e8904f 0xaf2414c1e10435 0x1c40a1482b84fe 0x20be1c8854a905b)))) (q (q (q (w 0x1622418c4c50a0d 0x5343fa483380ea 0x1aa241ac27d0feb 0x72c2e848378952) (w 0x20ee0e688398cbe 0x1ab241cc1d31071 0x113c24c483d8486 0x21060ad82a8907f)) (q (w 0xba239fc73f02e5 0xa419e48438716 0x1d43d348458042 0x62421247a78d3a) (w 0xba2423c4a3094e 0xa82424c38d0602 0x56c131484b835a 0x146c10884e4909b))) (q (q (w 0x131c282484f8a26 0x77c0ad81dc90a3 0x77e0b6840683bb 0x125a429c40d0811) (w 0x81c12f4855881e 0x145c0c6842290af 0x6040b948598a26 0x217639f823290b7)) (q (w 0x217e05f8121013a 0x17762f485dd0031 0x1662430c8310981 0x15fe16a80050afe) (w 0x16662a0821509cd 0x213a0aac1550031 0x48a427c5130806 0x7d4119486380d2))))) (q (q (q (q (w 0x219e0fa827c90cb 0x14e23c1c78302a5 0xe342a24869898a 0x21b6268854490d7) (w 0x15062a082150551 0xba21f8c3fd07e1 0x1aba01ac15f006a 0xf9a437c56f0afa)) (q (w 0x1cc092487186b2 0x21d61c884bc90e7 0x21de2ae85510575 0x154443cc3a507c5) (w 0x144c0c6851690f7 0x21fe2ac839890fb 0x8b2440c1f50985 0x13a42b241ed83da))) (q (q (w 0x22162b785649107 0x1592443c5770575 0x222e39c88898af6 0x10a2446c4c50a05) (w 0x223e2908475089e 0xdbe1b9836f0afd 0x9d21b9c307085d 0xf9a2bfc20d042a)) (q (w 0xeb42844891869e 0x6c01c4893881e 0x159200dc08b010e 0x92c2844895890e) (w 0x22662758564912f 0x125244dc1f5097d 0x1252208c41106ae 0x148c29b489d869a)))) (q (q (q (w 0x2c41cd489f8792 0x472451c5df1143 0xe6a452c069027e 0x4e432648a7815e) (w 0x1ff63fe84c09153 0xbb4455c3a71141 0x13bc32d85df0caa 0x22a41f348ad8c92)) (q (w 0x229c45285bf069e 0x22b432a82ed0fb2 0x13bc27e86530cb6 0x116433248a98c92) (w 0x22be22e8166915b 0x145c43e8859040e 0x192427c839a9163 0xebc05885de9167))) (q (q (w 0xe7432a82ed1166 0x187426984c11162 0x196c459c6490cb2 0x22b6456865e916b) (w 0x22a445bc5730ad6 0x22a632988b50cc6 0x22e62bc856f1159 0x228a454c3db1151)) (q (w 0x1304458839d075e 0x13e432c861d09a6 0xf8a451c6490cb6 0x3a430088bb8796) (w 0x1804098864c917b 0x1f6445e80e9117f 0x148c20788ac917b 0x22f2456c5650e56))))))) (q (q (q (q (q (q (w 0x22a432a82ed1146 0x228e32d83db0ca6 0x228c45b88b30cc5 0x228e32d83db0ca6) (w 0xf8a454c19b10cd 0x1d7432648b38792 0x120c27b8565116f 0x196c460c64b0a62)) (q (w 0xf6c32988a90caa 0x230432948c39146 0x7d446048c58caa 0x22f432d84d30982) (w 0x195446183db0ca6 0xe6a451c8b91146 0xf6c32988bd85da 0xe741d785df0162))) (q (q (w 0x195445884fb0cb6 0x187432c84d30982 0x130c21c827c9163 0x120c39d48c18eca) (w 0x192c15883db0ca6 0x198c27786511182 0xf441f142b18cb6 0x135c44f86649183)) (q (w 0x230e260889f898a 0x6422682b1013a 0x22c430e86511146 0x22c604b885c8563) (w 0xac432481f71185 0x228c00c844d1172 0x1592158c61d0ca2 0x230e32d88a38906)))) (q (q (q (w 0xf2c332829b0c01 0x7d446248c78792 0xf6c32988b50982 0x8c245ac65b09a6) (w 0x59a462c17104aa 0x5c413a84db0fb6 0x7d443284390982 0x167c16a44db9102)) (q (w 0x22dc24188988b3f 0x1fdc26d864b0a62 0x159c32886590c3a 0x136e3248653000e) (w 0x22b23fbc5250ac9 0x22b6176848309d6 0xfac45682ad0c99 0x1954226889f097a))) (q (q (w 0xf6c33184db0ca6 0xac632d82b1116a 0xac421b889f0979 0x197a158c8b9089a) (w 0x12342b444db8e6e 0x1cb4207872a915b 0x22bc42c48b58cbe 0x33404048af90fa)) (q (w 0x22d645a865a819b 0xf92464c073024d 0x148c2b248cb868e 0x233e2508512919b) (w 0x234633283c907bd 0x15a2469c7390ac9 0x227c25e88d58862 0x66c3b2489f889a))))) (q (q (q (q (w 0xac6158889e91af 0x196a44fc3eb1169 0xbb419744db89b6 0x23660948122865f) (w 0xf8a46dc3470929 0x8c19d48dd826e 0xd1c1ef40238682 0x238612c851691bf)) (q (w 0x2162471c13107c5 0xfbc45a48e58cb2 0xd0c2d082eb0b46 0x16fc16a806f0b3a) (w 0xd1c1ab835906a6 0xbae32b861b0c9e 0xac2473c5790cbd 0x131429b42b19172))) (q (q (w 0x19942b684bd1173 0xcec01182ee91d3 0x23ae45c84c08047 0x197c22688d511d1) (w 0x19941e4852308b6 0x194415882e908be 0xd3424c48ed8cb2 0x21641ce83de91df)) (q (w 0x1f8c33148f18cb2 0xf6c329834d11e2 0x197c2b688e90972 0xf24291872d0cb6) (w 0xbbc19f47e38cca 0x103424a42ef8ace 0x116c22687e291d3 0x194415882e908be)))) (q (q (q (w 0xf8a3f1c8ed0cb2 0x1f8c47548ed873a 0x197c2b6844d0792 0x117c332852308b6) (w 0x196432882b105d2 0x8b401281728563 0x23a428d47e38456 0x12ec47848e984ba)) (q (w 0x22e2475c65f0af2 0x23ac25f48b98af2 0xd3445c85690862 0xac422688ad0ca6) (w 0x199429183c90cbe 0xe1c42c48b988be 0x196445c82e90706 0x227245cc2b10ca2))) (q (q (w 0x236c011489d8af2 0x103c44e8653091a 0x1cb42bc88b90cc6 0x196c22686510cbe) (w 0x193424188d29173 0x22bc01182530ca6 0x196430e88cf0a2e 0x148c2b784890ca2)) (q (w 0x195427b84590cca 0x15bc46f48cf8cb6 0xbb41cb48d38792 0x8c475c65311b7) (w 0x13dc46787d911a6 0xba41c183870caa 0x122422c845b0cca 0xdb432886591172)))))) (q (q (q (q (q (w 0x239245cc65b0562 0x233e15883870706 0x6424a82eb0cbd 0x103c44e86530616) (w 0x1cb42bc88cf0cc6 0x109c256861d0cbe 0xdd41be8433089a 0x1964328831d05d2)) (q (w 0xeea175c65b0562 0x199429183758792 0x22e418282eb08b2 0x59a175c2b106da) (w 0x21642ef84d511d2 0x1234011437d874a 0x10ce24485688047 0x22e632d84f70ca9))) (q (q (w 0x1f62467c3db05d5 0xbb41cb839d06fa 0x118c4678653069a 0xdb422686590c3a) (w 0x22e4396865b0562 0xdf632a865f0af2 0x2274231c3db0ca5 0xe1c42c8663081e)) (q (w 0x19641be82e90706 0x196c158844d0ca2 0xdf6396865f05d6 0x177c32683a511b9) (w 0x187428b88af04b6 0xf2432a83870706 0x116c17484590cca 0xac432c865106fa)))) (q (q (q (w 0x1f641ed88ea915f 0x13dc175836d115e 0xac632d82b10caa 0x118a175c7d907c5) (w 0x15c432644638906 0xdf422c86650562 0xdf61a683de8563 0x26c11648af8ca6)) (q (w 0x13540f784be919f 0x2376010834291a7 0x2342472c3c307bd 0x222c32648d190da) (w 0x196c27b872d0cbe 0x22ba474c5230caa 0xc6c190839d0046 0x134443688590786))) (q (q (w 0xba447480238cca 0x197c2bc86590ca2 0x61421148af8562 0x8c4475c51b11d3) (w 0x177c478c2590176 0x194c1be839d074a 0x197c2bc8659115a 0x22be45783c90caa)) (q (w 0x23ce26a81ef0981 0x194417488af0045 0xac432f85790cb2 0x23c427b888a8047) (w 0xe741d285df0c9a 0x196c32c83c906fa 0x148c32a872d0cbe 0x15e4445c3db0ca6))))) (q (q (q (q (w 0xbba457c0230cbe 0x6743298007008a 0xe74223826d06fa 0xf0c18d83210fb6) (w 0x21b42a384c110b2 0x159c457866509a2 0xac430e85790046 0x197c32c865105d2)) (q (w 0xbbe2ce82d48047 0x12f4261820d09cd 0x1cae176872a915f 0x15cc1f5888d0979) (w 0x197c32d840f09d6 0x23c609582ba911b 0x194c176888d1169 0x196c3ec88ad111b))) (q (q (w 0x140a45ac6550cc6 0x23d620784eb0ae6 0x223245ac0231169 0x198c32d87d907b6) (w 0x8e01188b50caa 0x1062446c365094d 0x5ee202840b02f6 0x59a20cc4330045)) (q (w 0x8243ed84a3083a 0x13042a3831b0642 0x22d624484d110da 0x1ce220cc3db0831) (w 0x754326816711e6 0x10741ef834f0b7e 0x196430e84a3094e 0x12242b288f791be)))) (q (q (q (w 0x19941e4856f0a46 0xac432882e9116a 0x13dc241861d0cb2 0x96422a48b58caa) (w 0x23e639c875d0176 0x168c2d283ef02f5 0xe7c16a859d0b42 0x13dc17688b50742)) (q (w 0x106432984830caa 0x12b432b861b0c9e 0x1244189865b084e 0x1944174802309fa) (w 0x15c42b2417b8cb2 0x15941dc833087df 0x15d41ef43b987ca 0x8d43a688088833))) (q (q (w 0x1d7409c88870736 0xa6c25c827f0c9a 0x199430085450a96 0xbb420c83c90796) (w 0x11042df86550fb2 0xc6419083650ca6 0x211c275834706b6 0x196c158817b0cc6)) (q (w 0x122432c865105d2 0xe2c46840238046 0x239c42c834d073a 0x123424486530cbe) (w 0x15a426982b10cb2 0x159c47b417b8046 0x177c47c864c8b3b 0x194c2b2859d074a)))))))) (q (q (q (q (q (q (q (w 0x5ec158888b07b6 0x148c32d865509ee 0x5ec32d84630792 0x1676176840488c7) (w 0x168e29880e5077d 0xa643ed864b060a 0x82443e860102ce 0x151c1e1838b07a6)) (q (w 0x1874231866510da 0x134c26082b10cb2 0x5ee0bd85670046 0x5ec231c57d0c99) (w 0x136c46f884682f7 0x197c244884689b7 0x1f6420c8737068e 0x196c15886590792))) (q (q (w 0x1994262817b0cc6 0x12522d2c02309ae 0x103c395461b88a2 0x1224329865f0caa) (w 0x198c32d8473091a 0x169425e83eb02f6 0x13418745a58ad2 0x14da30ec4430882)) (q (w 0x12f21e6c451079a 0x14de32d82ed113e 0xf0c1e485450cc9 0x195e42383470832) (w 0x196432987d90a6e 0xf6c32a85670cc6 0x5ec33185750b4a 0xf2426d45378562)))) (q (q (q (w 0x131426b86650fb2 0x16942b386590a6e 0x8c0bd86630aea 0x10fc1a240238562) (w 0x10fe20684a482f7 0x221a26dc077024d 0x8f415f45378496 0x8b4012822a8b4b)) (q (w 0xfce16783f28e57 0xfc239bc0930f91 0x53c0ff43f182a2 0x5d60a5817483ff) (w 0x138a1bcc2cd06f1 0x100c27244e38806 0x7f60a781fc89cb 0x6721bdc2cd06f5))) (q (q (w 0x5340cf419d829a 0xc3e165830e833f 0x13821bbc2cd06ed 0x53c0fd44e18806) (w 0x164e201859283f7 0x682273c40309cd 0xb2c18841a1829a 0x11b6200846c8623)) (q (w 0x1d22186c2cb0619 0xffc21147498596 0x11c620084708847 0x1daa212c3ff0849) (w 0x1cc419474d829e 0x1f2620188488ed7 0x13322ccc3910b31 0xfdc20b44cd87f6))))) (q (q (q (q (w 0x133e1fd84ce882f 0x21ca22bc3f908ad 0x2f4462480987b6 0x10562b984149067) (w 0x7a2424c57910e1 0x148c4424147828e 0xfd60a883f483d3 0xdba439c57d07c5)) (q (w 0x15e424a436f858a 0x222e2ba8892910b 0x1592449c3a51141 0x15dc3b1489f89f6) (w 0x10661d184188ec7 0x121f4c57907d1 0x16340a940058b02 0x54e2c781528b03))) (q (q (w 0x1216ac59b05a9 0x16b42c040058b6e 0xb562d682d48b03 0x62177c5a105dd) (w 0x56400c414b8296 0x5460a8801882b3 0x620a6c14d0031 0x55c00c414f829e)) (q (w 0x163631b801882af 0x622c7c6410031 0x17fc00c459b8c7a 0x16b632280188b43) (w 0x622dbc6390031 0x2c0b340198b7a 0x4600881668017 0x59a00ac01502cd)))) (q (q (q (w 0xb3c1f841678c56 0x1666201859887e3 0x59a0a8c2cf02a1 0x1afc2c641678d76) (w 0x163e364858e8b1b 0x16822cdc6c70b35 0x1b342d645a18c12 0x16de36185b68b5b)) (q (w 0x105200cc5c70031 0x13bc3a2441588f6 0x171e2ba87608b7b 0x22ca1fac04907e9) (w 0x13ac44545ff8ade 0x18ae27d88928c13 0xcbe23e8307065d 0x8ca31bc0a1097d))) (q (q (w 0x2c0a746398042 0x18dc1bc463d8022 0x14b42b24637897a 0x191619384a68c83) (w 0x67a35dc01f0185 0x26c42e40498092 0x27c41a47458012 0xa1c3bd4761801e)) (q (w 0x228618383c09117 0x21d245ac0b10731 0xe1c2614875870a 0xc1c44748c5897e) (w 0x234623f8640911f 0x237e2a481b508d9 0x160a473c0eb04ed 0x2fc0a8428f851e)))))) (q (q (q (q (q (w 0x26c1bc48f78182 0x23ee022819e91f3 0x129a47ec2910579 0x2c2c448ff9002) (w 0x1302480c011002a 0x2407a490386da 0x7dc05f822c81eb 0x7d43fa8866920b)) (q (w 0x241e24585688feb 0x14ee29d844d094d 0x1252484c0e50779 0x2fc2c44495889a) (w 0xa6c2a4490b8182 0x243e2948882921b 0x1da2488c4790ac9 0x207428349138496))) (q (q (w 0xdc446d481d8576 0x245e0368124922b 0x10a248cc4c711e9 0x14ac2b2491b87da) (w 0x114c2288782923b 0x1e0e294856488a3 0x151248fc4f30ac9 0x145a46fc4dd11be)) (q (w 0x2843a24921898a 0x248e10a854a8e8b 0x195a492c31b0881 0xac43318659096e) (w 0x240225bc4890046 0x4c443946578cb2 0x249e0d686569203 0x152a494c4eb0cb5)))) (q (q (q (w 0x197a463c3c3118e 0xc64423492b86fa 0x194430e8441125b 0xac624482b10cb2) (w 0x246a497c4830cb5 0xf541744931860e 0x160c2d5493387a6 0x21ae1c5886a926b)) (q (w 0x129249bc1370bbd 0x8b249cc4a705f6 0x24a4461493b84a2 0x81426649298cc6) (w 0xf9a102c5030a12 0x12243b744cd8fb2 0x169e2c185a68edf 0x67a49ec34d07cd))) (q (q (w 0xaea49fc27d0532 0x107c4934941846a 0x1dbc2a5893909b2 0xd3432f8459103e) (w 0x11644638419068e 0xedc1ef48c78912 0xd3432d82ed072e 0x156401188c70cbe)) (q (w 0x14a433085310c96 0x14b432e85230cca 0xac625b82b0918f 0x196a25bc559072d) (w 0x231c1b684b705da 0x1f6432a89290cc6 0x1f64219892a918f 0xf0c494852d0cba))))) (q (q (q (q (w 0x12e42a34927918e 0x187414d80eb04ee 0xac416e82df07b2 0x24ac196865108b2) (w 0x231c1e189270ace 0x192c33086650cba 0x14c429485230a5a 0x1dba158c9290fb2)) (q (w 0x12fa463c2f905fe 0x9e2493c4d903e2 0x8b2494c19b01de 0x38c3c2492b813a) (w 0x1d8605087608f0b 0x16224a1c19908e1 0x250c220494580da 0x66413c49438896))) (q (q (w 0x12241f9861c928f 0x7d4115461d88b2 0x252e14c86569293 0xf92198c3070661) (w 0x13c4451494d869a 0x81c0ff494f8cb6 0x145a4a8c2330462 0x106c1744953873a)) (q (w 0xec41d782e892ab 0xe2c190872892af 0x256610786568e53 0x256e23082990a95) (w 0x257626f82950a91 0x257e13c809d03f9 0x7cc119496184ea 0x2596129851692c7)))) (q (q (q (w 0x259e14981eb04ed 0x25a6230829f0a95 0x146a4b5c2570a35 0x1074252896d830e) (w 0x37a4b7c4590912 0x24dc32649718062 0x25ce0588648926f 0x25d614e829f0cad)) (q (w 0x21ca4bbc46b0a95 0x4dc1f34979873a 0x2456278891492f7 0x253e3308529129d) (w 0x16fa4b2c4d512c9 0xd1c1a784a703aa 0x7d40cc827492fb 0x2216227888492ff))) (q (q (w 0x12aa4c0c13710e5 0x123c2b4498383aa 0x261e0da8548930b 0x151a45fc975117d) (w 0xd341f288bf092a 0x25d60fa8276892b 0x262645c85231185 0x1302461c8b91185)) (q (w 0x19924c5c4d503e2 0x7d44b949899312 0x8c26083b10bbe 0x12dc325839b06da) (w 0xbb4461839d0a62 0xac426888b90cb6 0x12de32a894f1312 0x11fc45cc8b90c81))))))) (q (q (q (q (q (q (w 0x12de25b88c38cba 0x24de32b825b126d 0xf624b9c0590101 0x134443685470536) (w 0x103443e8494931b 0x12dc2688513125e 0x12561588989129e 0x22fc4c7c4670a8d)) (q (w 0x83c4a548bf926e 0x151c4be8958926f 0xf9446184590912 0x21f424a865f117e) (w 0x12dc4c484d10a2e 0x256224ac2b1129e 0xf0c4368549036a 0x134443e8517092a))) (q (q (w 0xac44a784b71312 0x12560fa87e28563 0x12de038813d0245 0x22fe15888ad0ca5) (w 0xba2461c1890845 0xdc41cb494b88b6 0x25660d5819c929f 0x25f616f84dd10b1)) (q (w 0xba24c4c41d02e5 0x754253499189ba 0xe9445a499388ba 0x237e46f82e8932b) (w 0x265e1ac812f07c9 0x1e5a4ccc21504ed 0xb7c1ec499b898e 0x51e1008146933b)))) (q (q (q (w 0x22e2100c31b1085 0x22e645f865d0ea6 0x194a45fc2f70675 0x22e645c82b1120e) (w 0xba21adc35b1015 0x202e22c88c710d6 0xeca463c1870951 0x48a1d9c2dd05c6)) (q (w 0x7ea4cfc3450096 0x7e413e49a18412 0x194c1ed88b89347 0x131425942b18562) (w 0xbbc2d782049173 0x16be42485be840b 0x47a4d2c3710731 0x1d542b249a781ce))) (q (q (w 0x26ae05f81209353 0x144a4a7c4f3129d 0xc141df49ad8a7a 0x26c626f8516935f) (w 0x26ce2a287290a25 0x128a158c4630561 0x118e23285450a16 0x14524dac38d09c9)) (q (w 0x2fc0ff49b7842a 0x4924dcc22b0462 0x155c4cd49bb8176 0x132c26484509337) (w 0x26f62ab83e288a3 0x19e24dfc3a50ca9 0xf2443949c18a5a 0x27161e588729387))))) (q (q (q (q (w 0x6f24e3c0e70c41 0xe941f349c98326 0x27361e888729397 0x19fa4e7c2910c05) (w 0xd343b149d18496 0x27561e583e493a7 0x20fa4ebc12d07cd 0x3a44e3483f88ea)) (q (w 0x27660cd827c938f 0x1fe24edc5250ccd 0x73415e47f98a42 0x1ede1b287b693bb) (w 0x54e0e281c702a5 0x19d400a80110c41 0x27861ed834293bf 0x277a4f1c3db0f61))) (q (q (w 0xe0c25e49df8016 0xa6c13c49e5871a 0x4e40e5888a93cf 0x27ae1c1837893d3) (w 0xd024f6c2090a91 0xf6c45649ef87b6 0x27ce14e854893e3 0x27d633784870c91)) (q (w 0x3c431049f793c6 0xc7418749f981e6 0x277a4fdc44b0886 0x7e413b49df8cea) (w 0x27fe2be856493fb 0x28060858091021d 0x22c0c783030035 0x9d4079819e9407)))) (q (q (q (w 0x9e404e8274940b 0x28260d684a6940f 0xefa4d2c4f31349 0x65421543bf860e) (w 0x283610681fc9417 0x283e04c801f029d 0xaea508c31906d5 0x8241544a13847a)) (q (w 0x53a50bc1ad142b 0x8340fd4a198132 0x102a50dc4c3097a 0x1cc4cf440b87da) (w 0x112c4ac8440933f 0x28760b6858c92b3 0x5740c081ff0459 0x161a50fc95102e6))) (q (q (w 0xf620b7c16f02d6 0x15242a38587864e 0x288e3e987009443 0x101a512c1cd0b49) (w 0x8342a34a27881a 0x28ae0b684089453 0x762516c3ed080d 0x18c0df4a2f86c6)) (q (w 0x28ce24489589463 0x254251ac19504cd 0x1baa4a8ca1f0042 0x2fc3bc4a1f915a) (w 0x24fc13b4a378182 0x1c00780c2927f 0x28e60c988208187 0x8c411580c11431)))))) (q (q (q (q (q (w 0x28f60f082669477 0x252a51fc061037d 0xbdc164494b8fae 0x290e07481229483) (w 0x226a522c3ed0961 0x106c2514a4789a2 0x18da525c48b1493 0x293e4f28a4d89a2)) (q (w 0x18f423082990a8d 0x144c3a6820707fe 0x284527851710fa 0x134425f84bd059a) (w 0x110c18e844a94a3 0x294e1a685c88897 0x265252ac5791279 0x11e444e499589f6))) (q (q (w 0x122422e8442913b 0x296627d88cc94af 0x296e32488810cc1 0x1bfc008800b0b1d) (w 0x44005862294bb 0xdc41de4a5f8d16 0x297e00a8a5e94c3 0x9e2407c3db101d)) (q (w 0xdc42594a6381e6 0x151c1c884e294cb 0x189a534c54b14cf 0x1a8c0058011002a) (w 0x12fc462859294d7 0x1d3e3a786828b27 0x11ba4cdc3d11335 0x11be25284a90646)))) (q (q (q (w 0x49a536c2590f55 0x2142537c0b501e2 0x131c5224851881e 0x2ec1194a718d56) (w 0x29d61d1869e94e7 0x29c253bc34f07c9 0x1934159868310ca 0x219425986aa94e3)) (q (w 0x29c253cc5610aba 0x1a7a538c5610aba 0x219453c86ab06e2 0x1ab253dc0bb14f3) (w 0x78405d825914e2 0x29c635287ab14e6 0x13f429982230b25 0x164a539c4c70d56))) (q (q (w 0x1aac5398261040e 0x109c1f88533098e 0x29c627e8a710302 0x155c539ca750a0d) (w 0x29c653882350ac2 0x29c65388a6d0d59 0x29f607880f30c4d 0x29fe13e81a704ed)) (q (w 0xcc62b1834f0661 0x29ea540c0bb0f55 0x1aac263823303c2 0x1934159868310ca) (w 0x29ee3d582590d5a 0x26be2ae89af0fb5 0x4fc2e28a7507d1 0x122409286a90252))))) (q (q (q (q (w 0x181c1e789af0ace 0x9f413a80e301d6 0x9643568a7b0446 0x9541288a6b0332) (w 0x1eac32682b30d06 0x9f21f4ca710d4e 0x26be111802114fa 0x131c11981e114f1)) (q (w 0x96435688650d56 0x1a9c0cc83e9135e 0x9541288a6b14e2 0x193415986830f56) (w 0x1a94176869e87d3 0x1a7c176869c935f 0x2a041f44a7187b6 0x29e6107827487d3))) (q (q (w 0xa642308a6712b5 0xa6413a81f514cf 0x9543418a6b0332 0x1eac159825104b2) (w 0x29ee1f486af0c9a 0x29ca540c13f122d 0x15842ab8547098a 0xa6412c86ad046a)) (q (w 0x95453583e90d5e 0xdc44504a7384a2 0x15741ed869f0d3a 0x38c0fa86ab0ad2) (w 0x29cc0d5827904ea 0x1a9c1f486af0532 0x94412a8a6b14f6 0x157453048a18e9e)))) (q (q (q (w 0x2a0e1c2837894e7 0x1eaa542c5490982 0x7cc3d548a19142 0x20be41784e2950f) (w 0x954535876d0356 0x9dc54381fd04b2 0x2a1e1f486af04f2 0x15742628a650d3d)) (q (w 0x2a260f086ab0ac2 0x15241e18a730d3d 0x1aac1f486af1512 0x1db40cf4a8981c6) (w 0x152c0d5819e9517 0x138a546ca8b0722 0x9d45458a8d14da 0x1abc54380f31512))) (q (q (w 0x2a2a536ca7b07d2 0x84413b827501e6 0xfa43578a6d040e 0x9543d54a6d94f6) (w 0x29b4107829914d6 0x49a1f4c3e90d5e 0x1eac05d87f5008a 0x219c3d54a6d8ace)) (q (w 0xfa44508a7b14da 0x29b646283789143 0x2a1e0fa83f11102 0xfa445080f10f56) (w 0x261c2a243e994f6 0xfa61f4874e9143 0x8cc1f481f30eb9 0x1d7453f8656930f))))))))) (q (q (q (q (q (q (q (q (w 0x95412883e9055e 0x110a111c9870446 0x155c266498788c2 0x13361f482af04b2) (w 0x13324a2c8a51289 0x25142df834f0272 0xfa4157876b0ca6 0xf2c53b42238446)) (q (w 0x194c30085bf099b 0xf6c094813b027e 0x155c1118127023a 0xfa439c83e9055e) (w 0x88c05d87388447 0x81c53c422387d2 0x138641784e08e73 0x20be1a783590db9))) (q (q (w 0x25161e483cb0c31 0xbaa53cca730ca9 0x4c41e582590aae 0x1d7407586010f56) (w 0x88e1f482af0446 0x195a1f4c3cb14e5 0x52c1194657855e 0x29ee30486a894e7)) (q (w 0x155c4248a5307cd 0x2a2645d860494a7 0x2a2e300812d0bbd 0x22423a7c75d0e9d) (w 0x182432f475d8aae 0x224633185df0cb6 0x1292546c3cb0c09 0x195c5354a8f88b2)))) (q (q (q (w 0x2a4645d86068caf 0x9e250cca1909b5 0x25141f14a93832e 0x48c0228278952b) (w 0x10cc0cf4a9781e6 0x2a6e24483f09533 0x2a7633882b50ca9 0x283e0918a0f04ed)) (q (w 0xcca54fc4d10a8d 0x21e42f04aa180c6 0x283e54b8a0e9547 0xb406f85b501ad) (w 0xc9c23645b58172 0x2a5e14a827488db 0x2a9607880b50239 0xe6a481c4c51205))) (q (q (w 0x13043554aa7874a 0x151c23685489553 0xbec250836888db 0xc841ec44a18646) (w 0x23a2555c3911266 0x23a628a851705fe 0x13941c682df11d5 0x11ec24d48eb91d2)) (q (w 0x2abe171836a955b 0x2ac624281cd10a9 0x362559c4b907e5 0x15f415f4ab58066) (w 0x1164491881e956f 0x151c555854a903f 0x134451e84be9247 0x24262988908947b))))) (q (q (q (q (w 0x151a212c4250955 0x151a555c4df052a 0xdc425a4ab988b2 0x16962be85a49577) (w 0x101255ec36705d1 0x164c1164abf89e2 0xcf42b3833e9583 0xa940b082a6867b)) (q (w 0x24cc14f854e854b 0xcfe2458422854f 0x28ea2d2c1370b49 0xe942fd4ac38296) (w 0xeb42f64ac58746 0x2b261f884bc958f 0x2b165628ac70de1 0x1b4a484c3cb1211))) (q (q (w 0x17d2563c5eb074a 0xe942fc4acb874a 0x27a62b789e8959b 0x11bc28a838d1295) (w 0x1074237494b8a36 0xe7428d8ac4959f 0xffc1da851295a3 0x2b4e170840305ce)) (q (w 0x2b5633d834d0cdd 0x2ab2020c04100bd 0x12042b24ad78af2 0x1d6e240875a95b3) (w 0xa1456dc1310579 0x2d405c862095bb 0x16c150854a95bf 0xb8c1da4ae18656)))) (q (q (q (w 0x121c4974ae385ba 0x8061658200925f 0x222a56fc0bb15bd 0xf6c25b488b8ae2) (w 0x20fe2b6883e896f 0x292a31ec0150c79 0x15b43fc435f86be 0x1fe605c8a808adb)) (q (w 0xfd2525c489151d 0x11dc20843f587fa 0x267e1ed899e8823 0x299a4a6c5791299) (w 0x14bc5054a6782c2 0x2a062b98ab09417 0x25f23e5c7cb115d 0xab451248af85ce))) (q (q (w 0x23a63e988e892fb 0xa9a4e6c1311399 0x5742da42a782c6 0x28960ad8ace8b6b) (w 0x24422b5c56b1105 0x15c429c49118af2 0x187616b861c951f 0x6f2228c3f908a1)) (q (w 0x5140b74ab1855e 0x5be2bb8912828b 0x102a442c4751109 0x15d41f3491388fa) (w 0x169615685a4959f 0x2b82572c2af0b51 0x15dc47f405d80ba 0x110c026830e95c3)))))) (q (q (q (q (q (w 0x59c31e4ae78882 0x10462bc84108c7b 0x25f2505c4811415 0x242da497d8af6) (w 0x15ae28f856a8b6b 0x1872574c47f06e5 0x4dc29b461d85ba 0x5be275816e8a6f)) (q (w 0x2b92489c4f11225 0xca402e4ae58af6 0xbb41a78aa080bb 0x297e3458a5e9543) (w 0x139e46284e7097d 0x241a07ac00701e9 0xd3c2eb4aeb87b6 0xd3c3054aed8dc6))) (q (q (w 0x2fc0f64aef8b76 0x2bc618c830e83db 0x8b2579c1150ad1 0x240b94af58412) (w 0x10042524af783fe 0xbb43864af987fe 0x7c1184afb8dc6 0x2bfe07389aa95fb)) (q (w 0x1742580c09f0985 0x155c1f38a53105e 0x2c0e48a86aa94a7 0x532582c12d0c0d) (w 0x7b400a4b07817e 0x1c34207872083db 0x2fc49589aa9613 0x2c2e43a86369257)))) (q (q (q (w 0x672586c0bb0241 0x1362218441009a 0x2aa20bc5a7082d 0xaac32645a7872a) (w 0x20c42a342ab8566 0x20c6106822c8567 0x2c3e384840f0e39 0x16b2588c2a10a91)) (q (w 0x2c4e0058011002a 0xc2c1794b158e02 0x343bc4b17800e 0x2c6e183842c9633) (w 0x17a58ec3030071 0x25c13b405f8656 0x2c7e02482768657 0x266e300899b0cc9))) (q (q (w 0x152a2c9c1f50b25 0xfc42734b2188ce 0x13844c74b2383ea 0x6ac13a4b2588ce) (w 0x2ca62468442964f 0x2cae24a817f1291 0x1c0437f84c70e05 0x1e042638a5c965b)) (q (w 0x2c00880150b5a 0x540a84b2d965a 0x2cbe1fe800b0022 0x52a598c1eb0c79) (w 0xfb425a4b33802a 0xe241c38216966b 0x108c17d88be842f 0xb2c16c8942870f))))) (q (q (q (q (w 0xf242b64389859e 0x250e2ab8996917f 0x1600285850165 0x9f4598829704f1) (w 0x16161f984488167 0x7d44a480250459 0x5c4598822c932f 0x15742154025804a)) (q (w 0x9d2215c44f0ac6 0xe9c4d24b378fda 0x13741c585169673 0x2bf60108afc9677) (w 0x2cf617d82f90a35 0x13960fa81eb09c9 0x14e259fc09704f9 0xf8a1dec3bd1206))) (q (q (w 0x148c29c49038746 0x14544da851a9683 0x2d0e12187dc936b 0x2d161298257165d) (w 0x226a5a3c29504ed 0x3042ee49999332 0x542ee4b49817e 0x17c400585f10022)) (q (w 0x2d363b084c09697 0x54008800b0b6d 0x2c0a64b4f8dee 0x2c3174b51802a) (w 0x2d4e36b80150022 0x1294254846506d5 0x1b640b6866e96ab 0x2d66155826a96af)))) (q (q (q (w 0x2d6e28a853f0949 0x2d7624284810e09 0x1d6a45bc8b70561 0xfb45054b5f8556) (w 0x2d8e268851496c3 0x14bc0ca84810859 0x1f7e29587de885b 0xad427c816d1035)) (q (w 0x2d9624488189037 0x1a3a5b3c3a51349 0x1c225b4c52b0a4e 0x13e42044b6b89f2) (w 0x1434252440982da 0x2dbe2ba856496db 0x16e25b8c3cb0b41 0x16325b9c12f025a))) (q (q (w 0x2dd600880150016 0x5452e4b778dea 0x19fc0b6870a94bb 0x9a6155826896f3) (w 0x2d0a4c3c199130d 0x941184b7b82da 0x21bc26f87b896fb 0x2e06242856496ff)) (q (w 0x254a5b5c4f516d5 0x254e29c83e3098a 0x2e0e20183ff0a25 0x20ee41d81d30d51) (w 0x2e1624384810db5 0x1f2a5c3c18703b5 0x1f2e16782cd05b6 0x2e2612d825d16a5))))))) (q (q (q (q (q (q (w 0xcca5c5c1f50981 0x21325c6c2ed0906 0x6c4043484d82c2 0x4e415e4b8f836e) (w 0xa2e145828e9723 0x482147c0e90ef1 0x2e4e0758a0f941e 0x8c230dc3530c35)) (q (w 0x3ac25b4b95817a 0x2e660738590972f 0x218a5cdc4f90dd1 0xaac15d4b9d81d2) (w 0x15c61438571173f 0x10a25d0c2ab0ac9 0xf245474429860e 0x29b653684c2951f))) (q (q (w 0x2d622b8c23f0ae1 0x14941f74b598326 0xa7414f879887df 0x152c49c89329747) (w 0xaac4154ba588ce 0x2ea62bb8816974f 0x19c25d5c57d0579 0xaac39d4bad9736)) (q (w 0x2ec62be8adc975f 0x1ba21bfc37f099d 0x255c28d44cf88fa 0x2ece12e8465083a) (w 0x1f7a5dac52b1741 0x13442a447df8556 0x2ee64ea860c976f 0x1bbc5ddc461153d)))) (q (q (q (w 0x2ef6297852b0dd6 0x1ba25dfc1cd1115 0xc1c2164bc1890a 0x1fe4073828e885b) (w 0x18342f685cb096e 0xf6c09881370272 0x1f5c19382e8851f 0x280c2554bc3894e)) (q (w 0x2b661558ad8978b 0x121427c857d1741 0x1a24338869f0a62 0x13741ad4bc78caa) (w 0x12c41bf84b49793 0x2f1e5e386e886ff 0xb7c171887511bd 0x2f3605081fa9797))) (q (q (w 0x129a5e7c4d70a91 0x2f4e22c8bd18912 0xfba5e1c38b1785 0x1b43bc43ef8556) (w 0xfba5eac11d114a 0x1bcc32a8bc10eaa 0x95c3cc43ef8d12 0x6c42234bc184a6)) (q (w 0x11a44aa41b1834a 0x2af2234c4a70952 0x2af6234895586ca 0x232a5ebc57d0ef5) (w 0x222c0e1853b0afa 0xa1c292857d0792 0x51a29dc6890de6 0xaac1358267011e))))) (q (q (q (q (w 0x222c0e381c50576 0x122432a86eb032a 0x86415586e50a76 0x1bcc14385250afa) (w 0x23e5e384ad0d12 0x35c0ea838f1579 0xac3cc856701be 0x3a43bc88330ff2)) (q (w 0x24141168bd503de 0x17b42e582590176 0x4c409b81390c1a 0x1adc373808f0252) (w 0x1952047cbc707de 0x1bb434486f3177e 0x1e145ea408f811e 0x96405d8905045a))) (q (q (w 0x4dc09c85ed0b96 0x1494155808f0252 0xfbc34486f3050e 0x1f442b2408f978e) (w 0xaac3748485028f 0x1a2437985250afa 0x23e34f8655011e 0x23aa133c7d115b1)) (q (w 0x1a22135c8e9041a 0x151a1f7c57d0ef6 0x23e229dc211041e 0x1364260822d070a) (w 0x24e4491478583de 0x248c5d18bb891f3 0x292c49c8347083a 0x7dc1bc4bd997a6)))) (q (q (q (w 0x12fc3d084bd13ca 0x13a43774bdb89a2 0x2f7e15589a897bb 0xbfc4614be18afa) (w 0x24ca461c7a116c6 0x1e845b18bb705fe 0x15f45d3868897c7 0xaac2988b6e97cb)) (q (w 0x195437484850d12 0x2f925f3c7550de2 0x24d422b4be5839a 0x14bc2408bde926b) (w 0x115a5efc57d0d12 0x115e505842f062a 0x15f43448ba7153d 0x1f4448e4ba788b2))) (q (q (w 0xaac5d3891d8dde 0x2e9e374857d0d12 0x11645d381c317b1 0x12142be86b70dce) (w 0x263c5e04ba78dd2 0x1adc37384d117c6 0xc540b5893497b3 0xfb4505842f0376)) (q (w 0xa043068bd90dde 0x1dec13f8283050a 0x2f1c15586310dca 0x14bc24284910a66) (w 0x2f6a18ac689032a 0x2f1c34482ab1282 0x2506344852f04ce 0x16ac37783ed08ad)))))) (q (q (q (q (q (w 0xa04306858317b2 0x7144a0827f050a 0x14bc0ca8315038e 0x12145d386eb07e2) (w 0x1a2431886e50dd2 0x1244299857d178e 0x7145f286ec838b 0x23c32a869f17ce)) (q (w 0x167c1e283e2838f 0xd4c28d8583073a 0x104424c840d0826 0xfcc026844d092e) (w 0xa14140860d17c6 0x1ad45e08bd70506 0x1adc31886e70dca 0x1ba45e3857d0d12))) (q (q (w 0x2ef454f8146862b 0xaac374831508c2 0x73423d857d0d12 0x2f9c0e381c50dda) (w 0x51e32a869f011e 0x160c0f385b106fd 0x6ec0bc803b028a 0xfb415f842f0eb6)) (q (w 0x1b9435a86ef0fa2 0x65429782ab0c62 0x13445e586368077 0x1dec14182810076) (w 0x1adc37386e907e2 0x73423d84fd0a66 0x51c01dc6eb0dda 0x1a2432a8be7038a)))) (q (q (q (w 0x516047869f0afa 0x35c05280f917a9 0x2ec5d182550062 0x75c26c8798828f) (w 0x24cc49c861d03aa 0x1b9c22c85470a96 0x103c55641c58d6e 0x7341a686f10dd2)) (q (w 0x51c2be81c50dda 0x71e3698bc70caa 0x1de20f3cbdf0ca9 0x1ddc09287f90086) (w 0xa0605d821915fe 0xa3c0e381e70dd5 0x4dc2f681390b96 0x71e09481310c1a))) (q (q (w 0xaac37487d11221 0x2f1c12c8be30d12 0x71437686e70d6e 0x201437441c58da6) (w 0x1bac0ca81e7860e 0x9645f186ef038a 0x195424381c70a62 0x172c14786d3028e)) (q (w 0x4dc09c860d0bda 0x1b9c0a281290262 0x1a7c5e386890d6e 0x1d8c3784145811e) (w 0x19540e684730556 0x1b4c24486ed069a 0x2f8c48e4147891a 0xa1430682bf046a))))) (q (q (q (q (w 0x7340a383ef04fe 0x122432a86ed0dd2 0x1a2415586b70dce 0x2f820a3c4730afa) (w 0x716344852f08e6 0x1baa0e3c1cd13a5 0x28f20e2c147038a 0xfc4133827f0556)) (q (w 0x714297857d0dd2 0x1bac3448655032a 0x1a7c0478145028e 0x12745e08b62851f) (w 0x99c2688a9f131e 0x14bc5e386e90076 0x195414786eb0d12 0x1a7c2be8147038a))) (q (q (w 0x172a01dc145011e 0x4e430685ed0502 0xec0948131026e 0x1a7c5e381450ace) (w 0x5160318ab08077 0xaea0a3c94b0949 0x17fc35741c5847e 0xa0611f860284cf)) (q (w 0x1b82147ca1704f1 0xc561f183a314ee 0xd4e4a283db10de 0xdfe27684f30e39) (w 0xd4a1f7c4871199 0x7842de43538252 0x10be57683e68827 0x269222bc1cb102d)))) (q (q (q (w 0x4ec1a94497815e 0x127609485fe86a7 0xd4c2eb85d50746 0x2c0088a7286a7) (w 0x16ae5988167002a 0x9dc13e81a70551 0x18c61d188c08b63 0x6d4372c1ab04f1)) (q (w 0xef629183bc8eb7 0x19ea1a9c13f06a5 0x1cb23bbc9df083a 0x17fa48ec51b083a) (w 0xd542cf4941873a 0xafa1aac3a1073e 0x21fa0e8c23b03a2 0x1c2211dc3e3076e))) (q (q (w 0x2d0243fc4f709e6 0x13cc33e494b8792 0x147c38849d389f6 0xbb43984a0b8a42) (w 0x28f62438664942f 0x1594539c4870561 0x2e8e24286d89683 0xab427d85650562)) (q (w 0xab42b283db14e6 0x2e8a5d3c86f09f6 0x25e428b4bbd890e 0x2e9e2918ba69783) (w 0x4fc3378a770b81 0x4a44a28ba707b6 0xf925d3c13b10de 0xf6c09f8aed128a)))))))) (q (q (q (q (q (q (q (w 0x4ec4378129174e 0xe7445c8516974f 0x13cc1b885ff1173 0x9dc0f081f50c2a) (w 0x2f2e12c827f0522 0x16c411680cb12c9 0x254a5ecc25903ea 0x21bc09489451796)) (q (w 0x254e291811104b2 0x19925e5c5290e3d 0x28f42b28bdb855e 0x13cc43783db0dc6) (w 0x254c0888bd90e3e 0x14a41a9813b174e 0x254c0888bd90e3e 0xd4e1a9813b174e))) (q (q (w 0x17141ed8a770d39 0x181c1e8886f0252 0xd4c09f86af0276 0x240e481872086a7) (w 0xc541f183a30ba9 0x11fc23a86dc862b 0x185c577875e88eb 0x17241a685d092a7)) (q (w 0x148c5e5482f905e 0x1bd2577c1f5147b 0x2c8a5d3c6d70906 0x8ac3e5814b1152) (w 0xf461e889429647 0x139210ec23f0439 0xe942f249438722 0x13ec27b86769797)))) (q (q (q (w 0x159444a8ba297b3 0x2f7e11e88769747 0x178452cc48714b1 0xac445983a5158e) (w 0xe2c17f83b497c3 0x16925f2c5170a2a 0x1a042eb85fd0396 0x4a41588be10d5e)) (q (w 0x1eac1a983db10de 0x10841c482e88b4b 0x75c2544be1883a 0x4f42d24be7883a) (w 0x200c4e885e08b4b 0x200c41e85e493a3 0x159424185f29007 0xe9456385fd0a46))) (q (q (w 0x21bc09483e3107b 0x1eac1a9894507b6 0x13ec5514be98b4a 0x2514437812917d2) (w 0x295a2d2c5a506a6 0x2d045634aa38332 0x2b342fe851f07b6 0x7d44378353074a)) (q (w 0x127624e8b418b4a 0xf6c24e813d085d 0x10be43781291682 0x12762f282af0bbd) (w 0x1aba5a0c3a51165 0x10bc24e8b4117b6 0x10be1a9886f0252 0x13cc38f81291165))))) (q (q (q (q (w 0x10bc2798acd03ea 0xd4c2d281f510de 0xe9424e883c885f 0x273430a483d87c6) (w 0x13cc3d78acd0e3e 0x10bc1ed8945107a 0x7d443783530252 0x445a8442f8b4a)) (q (w 0x96c28b45a582ce 0x26406e483d89be 0x1e8426e81fd0e6e 0x20f4018825d10fa) (w 0xdc429484b29683 0x20f45a0863c96a3 0x2edc2c38a9e9683 0x2d065c18b408b0f))) (q (q (w 0x1ecc5edc87d165d 0x14b43884be989a2 0x2fae2b287118a52 0x15925f6c0ad01b9) (w 0x24a42c74bef96ba 0x20925f8c5290e22 0x272413c4825890a 0x7540eb863c9393)) (q (w 0x22ee45d861097e7 0x16a25fac7830e39 0x9442d54bf7847e 0xa645934bf984aa) (w 0x2fe65fc822c964f 0x257e0b081ab12bd 0x7f4007819f140d 0x11b64af846d09be)))) (q (q (q (w 0x1b7a489c2ed1225 0x9d25fdc6db0a4e 0x10740b34b1f963e 0x2ff628b851512ae) (w 0x159c20e81d70949 0x297637f8a5c97ff 0x159c59785a50885 0x251e14c89469803)) (q (w 0x1b92477c1cd11dd 0x117c4ab46e58532 0xfc4602c2cf1807 0x18f443e83af0c6e) (w 0x301e20084d103e2 0x2e1423d84590db9 0x20f40fe4c09890e 0x1194009800f12ae))) (q (q (w 0x100413c846d033e 0x20bc1f3446d8dca 0x21f45d9839d1817 0x14fc0fe863d002e) (w 0x1c5a0fec401052a 0x20ec24c8c0d8f06 0x7f42368459105e 0xac460486e5089a)) (q (w 0x303e3c186aa83fb 0x1b9460389d303f9 0x304641783e483fb 0x6941ec8321094e) (w 0x151c13c83c30722 0x304e2b382990a96 0x21f260ac52d0db5 0x305e5a78873073a)))))) (q (q (q (q (q (w 0x2cbc18d895710f9 0x294422382cf07fa 0x306643684d10ace 0x305c2968bd90ac9) (w 0x1e2432086a6982f 0xf0c5de8c19182e 0x134454f886d04da 0xf2c4764c179556)) (q (w 0x182c36e896f1833 0x121c5c2847b0c7a 0x274c5f54c1b974e 0x307e1f98440983b) (w 0x151c1c883d90636 0x110a610c5670a96 0x3074610826d07e6 0x304c60b8c1b0ace))) (q (q (w 0x7f615881fd1556 0xe7428a841d1815 0x14fc2d2887d04ba 0xf0c4764c138802) (w 0x23b6094886d17d2 0x182c5c48c191239 0x24765d384870b4a 0x1b7a0a2c1cb0289)) (q (w 0x1e0c2e94ba78f06 0x303c1588ba7028a 0x304c47689d3123a 0x2d1c13e82990326) (w 0xf6c09481fd04ee 0x44409d82b106a6 0x14a444f41fd827e 0x137447c846891db)))) (q (q (q (w 0x1b9413c898f034a 0x11b2234c5670532 0x2ecc22c863d052a 0xf82236c469180e) (w 0x97420e851b073a 0x11a42368aab0c7a 0x1292236c6a30d36 0x64c5d9841d0fde)) (q (w 0x11b45a3827d14d6 0xd3c03183cb08d2 0x1714303869b0d52 0x15f42bc86a30d3a) (w 0x11b62aa82b10ace 0x11b23f7c4c514c9 0x4a409d8111027e 0x7f60fe835307b6))) (q (q (w 0x2ffa236c2991641 0xf2c4a948f99766 0x11ec36e4315862a 0x8fc2e0491d890e) (w 0xaec0e589538baa 0x1ee418a4a65857a 0xf6c094813b027e 0x8aa0fec1fd174f)) (q (w 0x2ffe00580110296 0x9643e980bd16f9 0x303e279878296fb 0xe741d88b551815) (w 0x302e0bf81850a36 0x3042609c2590ace 0xf0c1ec82d908d2 0x1b943b6854b09ba))))) (q (q (q (q (w 0x1f4c13c8c131662 0x18c2e24c1184b2 0x302c31e4c138d3a 0x1f4c2b38c110532) (w 0x1292605c1eb04b2 0x18f44c4817f1766 0x1a6c354846916fa 0x1f4c2b3857d0af2)) (q (w 0x8c460581eb04b2 0x44408a813f045a 0xf6c09482590276 0x2fb20fec1fd06a6) (w 0x2fb65aa82df0fae 0x18f40fa86e514d1 0x1e1a605c79b04ee 0xb941738c1187b2))) (q (q (w 0x306614c8c0a982f 0x16da0fec1fd174d 0x244e2c7858d1226 0x7406e839d14a5) (w 0x2b416c8469029e 0x151c0cb839107b2 0xa6437282790a96 0x7ac1188c170faa)) (q (w 0xb663d58223045a 0x1b962c482af0c4d 0xe741d88b5514a5 0x195c0bf81850a36) (w 0x7ac118856705b2 0xb663d58223045a 0x2fb25aac15b1831 0xabc3564ba78ace)))) (q (q (q (w 0x196a5f6c3a30fb2 0x30663298661122a 0x6145d38bed14a5 0x2d5432b818302fe) (w 0x8b411881eb05b2 0x4ec0888115027e 0x7f411187ab0faa 0x4461ed812906a6)) (q (w 0x24604883950159 0x2b630982910e35 0xac40fec83b057d 0x18f42d2827c8523) (w 0xd3c09d8bb885b3 0xf6c09486d30b96 0x15f434f43538222 0x446088835314a7))) (q (q (w 0xf621a9c7e90a35 0x11b41c884a706ca 0x7542b3898f08ce 0x7160e287188fd3) (w 0x1a7a088c13f0221 0x15925aac655055e 0x243c3554aef95de 0x75c3e68230974f)) (q (w 0x2fe23e6c56704aa 0x227c3404bb99662 0x1a1c52c869697db 0x121c44f4a598cce) (w 0x4ec4ea86049837 0x1a1c2e1834f183b 0x2b743054c218252 0x121c2e4813b0396))))))) (q (q (q (q (q (q (w 0x309627d873a9847 0x170430181cb15b9 0x308c45b813b184a 0x1d3c01d83db1842) (w 0x28aa56ec111116e 0x15f456e4a2b85da 0x1f145d74add827e 0x29aa610c68307b6)) (q (w 0xc9c5d98957107a 0x1a8c2a48547131e 0x2a843524bb38d36 0x30842aa83db0d3a) (w 0x1e2401d88b70b8a 0x2b7609f811115ba 0x1a1c1a781291839 0x307608885c307b6))) (q (q (w 0xa241468179049d 0x5e615e82bf037e 0x18da127c13f1839 0x13445f183af059e) (w 0x308a60ec7d30f42 0xa7c5904c21827e 0x16ec518860a9643 0x9a23bdc77b050a)) (q (w 0x72c2dd828501ca 0x8b40b481e10ef6 0x4a409d81150462 0x93c12c83db1842) (w 0x44445b874f15ba 0x93e09f824f0a62 0x1592134c9571079 0x13b439d4a318f76)))) (q (q (q (w 0x184c5e986109843 0xfec1fb85029847 0x4ec09f831487f7 0xec12783db0252) (w 0x1712127c57d0222 0x4fc34e8607099a 0x93c09483db0276 0x21b41f9804c862b)) (q (w 0x13362b3845912d2 0x111c5e989391421 0x1a9a281c56708b2 0x64c0e18503032a) (w 0x5a403181c1037e 0x4fc34e82310b8a 0x96435483db022a 0x155443787b90af2))) (q (q (w 0x2b741278683062a 0x446088874f116e 0x5420e0c2350461 0x7d44cb8a6d0f4a) (w 0xc5627d89fe849f 0x16921aac58306a9 0x18f23d2c275164e 0x1e963cd87a512be)) (q (w 0x11645e981d51801 0x152c5db87a492bf 0xebc2c347a592ba 0xc945f04a118f42) (w 0x62426980890102 0x2b762b3851b0a2e 0x265c593c15114d9 0x2dc5914be183ea))))) (q (q (q (q (w 0x2cbc5fc82551066 0x139c13b83fd052e 0x42a591c96703ea 0x16a40564c0180b2) (w 0x66422140ad8576 0x1cda612c5670eb6 0x1cde06f80d7071e 0x309e38983a31175)) (q (w 0x30a60088b31168d 0xa5c13c81a90209 0x2a4e14b8a929857 0x1d92558c1931561) (w 0xb62616c2771252 0x1cda16cc2950532 0x2f43958231003a 0x30c62ff8680985f))) (q (q (w 0x146a600c29f1801 0x30ce4ab82e90836 0x1a4261ac41d0a35 0x30de38d87f78fee) (w 0x286c3108a1d1225 0x4c00b82cb12b2 0x159c167800d059a 0x255c0704a1d8562)) (q (w 0x54083803100b6 0x2a417440e1814a 0x108431e87e28153 0x35a61cc2590fa6) (w 0x89c06f4c3b814e 0x137417483030fc6 0x1f4c4ab851b0a2e 0xf544bb4c3d84b2)))) (q (q (q (w 0x30e44c84977853e 0x255c41e851b0a2e 0x26e24c8c2590fa6 0x30e628d87a1030a) (w 0x26e4008800b0295 0x30fe3e987a11872 0x2d8a5ffc63d17fd 0x8b411881ff030a)) (q (w 0x55402b8107018e 0x1f4c61f8bff1066 0x35a02bc3d504b2 0x2dc00a82310306) (w 0x42202bc057014a 0x26e2053c0a7053a 0xa7c4bb8c3d17c6 0x9643e9816102b6))) (q (q (w 0x2c00e8c3a83ff 0x30ee05e88330462 0x15a61ec1830461 0x1c4a02bc2590fa6) (w 0xa645dd4807900e 0x1b8c36f87a11712 0x2eee60a85230a52 0x2cbc16e84611319)) (q (w 0x294443e8859115e 0x1c5c387883d09a2 0x1b7a61fcb830e36 0xa644bf4c4189d2) (w 0x159c5d287e89887 0x25c612a89708fd3 0x2fe25d2c2cf15cd 0xa7c54f4c4583ea)))))) (q (q (q (q (q (w 0x15f444a4c4788c2 0x1ede2b387b69893 0x264a5fbc57717ed 0x9443f149938ace) (w 0x31360ae81eb1897 0x313e11680b714d9 0x1622628c4e50a2d 0x1f5407580f3185e)) (q (w 0x31561f9881498a7 0x1a42df83310cba 0x4740308afd0dca 0x8b432981f518a6) (w 0x1eac1ed80bb0faa 0x159c15888b70446 0x314e15789fe8663 0x4c447e4c57890e))) (q (q (w 0x31660b685bc91fb 0x18ba62dc2af113d 0x3ac494811d0172 0x3cc1874c5d954a) (w 0x2ef4157831498bf 0x23f43064c6187b6 0x31845cd89fe91fb 0x31861ed8bbd055e)) (q (w 0x31843388bd913fd 0x31861ed8bbd055e 0x1592631c1110662 0x22543434c65855e) (w 0x31a605c878098cf 0x2a940758929023a 0x96c12e800a9253 0x30fc1a380df1326)))) (q (q (q (w 0xf8c4a683e5073a 0x45c07987810056 0x1b8c38a87030afa 0x1864098894507b6) (w 0x4740cd8c6898d7 0x240a634caa504f2 0x18640988c6918d6 0x18c2eb8929128a)) (q (w 0x1c541ed8aa50dc6 0x14a429686f30d2e 0x15f40308c630a46 0x314a481c1110662) (w 0x3ac4e44c638a46 0x318c27d88fd18db 0x30b247ec2af0afa 0x31be075811d0172))) (q (q (w 0x23f61ed8bbd11f9 0x31b2631c48718c5 0x31b61ed866f090e 0x31b4301813102f1) (w 0x13f4157857d018a 0x19bc243861f0ce6 0x4644e4417987b6 0x5e647e81788c3f)) (q (w 0xf6c0bc87591745 0xcc4157857d0a46 0x316a0bcc9030222 0x19ce243857d0a5a) (w 0x14a46358aed0771 0x31a430c813117da 0xabc2be8aa51252 0x19cc38a848709f6))))) (q (q (q (q (w 0x1bcc34083db0dc6 0x1b8c24382af0c3e 0x315c37143b987b6 0x238c30c461f87b6) (w 0x1c32339c57d128a 0x30b40368aed171a 0x1f2c33980eb1252 0x187c2968a3d0e2a)) (q (w 0x1b8c1dc87210746 0x1bcc34083db09f6 0x240c088833102f2 0xf6c2918c6682f3) (w 0xec333869709f6 0xcc4157857d02f2 0x4c455b41798222 0x255c25085128773))) (q (q (w 0x2a14603846b171e 0x2a943cd84d1153e 0x187e2b389fa8943 0x118421c8c0704e9) (w 0x20f2339ca9f14a2 0x16d23e5caab1806 0x4e42dd45b584ba 0x128414888fd8262)) (q (w 0x28442c3823505b6 0x301c4c7875b01d6 0xabc2be8aa5150a 0x13441ed81110662) (w 0x1d6c6034291953e 0x2a7c148811904ee 0xc9c1d783d88523 0x3ac555883d12ba)))) (q (q (q (w 0x2faa250c27912c2 0xabc2be8903970a 0xf6c5de492987b6 0x16d24fdc5651393) (w 0x1f2c08e85a501d6 0x16d60cc800d0172 0x16d42c7852913f5 0x16d60cd879b154a)) (q (w 0x2e3e00680170b1d 0x16d40308bbd0379 0xf6c157857d1252 0xa442508b6b0326) (w 0xee22dac1110662 0x19043898611047e 0x2e14157857d01d6 0x2e146324bed87b6))) (q (q (w 0x14b410e87129807 0x18408e80af1806 0x6f41ed82af0afa 0x9dc13c81e10326) (w 0xf6c1578b8517da 0xb41c580d8843b 0xc9c3e3800b07b2 0x12e42a3854908c2)) (q (w 0x3ac079861f02a2 0x9e450381f1022e 0x2fb61ed879b04ea 0x317411f83b90c15) (w 0x166a601c3db0dc2 0x163422684591502 0x3416586cd0882 0x2a942b38c6f059e)))))))))) (q (q (q (q (w 0xf641d980d8980f 0x5442d2854b005a 0x136426b80910872 0x45c1398a8514da) (w 0x2fb40cc819b0f36 0x168441183b8805b 0x9dc08e80b911ae 0xabc5528c07005a)) (q (w 0x1d6410e8bed0336 0x24608883310b6a 0x2c2a1d9caa10e15 0x208e2a385490872) (w 0x64c5de88210121 0xf6c157821d17da 0x16d43ac81110662 0xe2c01782e88123))) (q (q (w 0x35c1678151064e 0x187c2a3854901b6 0x3cc105857f0e72 0x9e45038961022e) (w 0xbe1ed879b04ea 0x314c29483b90c29 0x15f40758bf5047e 0x1e0c2c7420b855e)) (q (w 0x121c105811d0172 0xabc2be8aa51806 0x1d64494802f0336 0x8765148a688417) (w 0x9dc10e8c090379 0x64c10580610232 0x1d640488929005e 0xcc415783db0b6a)))) (q (q (q (w 0x274c3c1402f8222 0xabc2be82910cfa 0xf6c33784870ce2 0x2460888331005e) (w 0xf6c33784870c81 0x3ac078802c8417 0xb4410811c805b 0x2fb40c9819b15be)) (q (w 0x8761ed866f090e 0x19e410e890f0cf9 0x2443ac867f0416 0xbc1ed866f090e) (w 0x44419882af0afa 0x255c41e8bda805f 0x2a7c528846108be 0x23bc348409189a2))) (q (q (w 0x121c2be844d08b2 0x2443c186928417 0x1a2c157857d1462 0x246243866709f6) (w 0xf6c34384871461 0x15f410582b2843b 0x1a5411f83a30417 0x199c27d83db0d0e)) (q (w 0x1a1c50e8091043a 0xec33384fb07b6 0xabc2be8179005e 0x1ba2017c1110662) (w 0x93c048c7d110fe 0xbcc2590faa 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,163424406938721689829441093638),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(13,515043509127709532471063355532),(17,1094503916161794094),(18,68915671629080378624761991),(22,42041866005989561807539846684154749081),(23,67404551239026540464783408),(26,7822338328240803946633),(29,1523798),(32,918845935957803149),(36,128654404575387),(38,8781713157805590397100),(43,2821383222916979722134465161832726648109351065),(46,9334975841487306236045),(47,1067447680156934282),(71,16912957526),(72,1982583),(83,76472675473257231524511897),(84,68916298890442525094650005),(86,5111761478491907553588130760482848),(89,68915671624569631903293594),(97,100065759912075),(102,458091013175300982749267083404),(112,22747161815395529557315689814481811855488608002193),(122,102265051635847),(136,14966595737),(162,4058639516323945988113),(163,41875732783975197844542025782923755692),(164,531485236149411875),(165,873790146729820294),(166,873792345753075846),(167,873796743799586950),(168,124804368777350),(169,122105197422654854925770786),(170,873791246241448070),(171,873793445264703622),(172,873797843311214726),(179,107214464712872),(183,4464621029226359300121),(185,11275657350),(186,12215181446),(188,9187325328253921730679),(189,589330491467565092710152233102),(206,102266125508746),(207,128654404575370),(208,128655344099466),(216,1071985917487882413),(224,100616455241785),(226,5030631831614229838779579095244832),(227,299615645720105656124726173728),(232,38688024583651132050767889),(233,9664602161),(238,16107577488),(239,35667370430758769427669039),(243,36876480744837931680260138),(244,68727396483134),(246,8412544060559849750675),(253,837769598330101906),(254,594254744909147909535912288288),(255,5132066182503202000994339568984217),(256,1026942225639629000),(258,1427416492866919709398011996156749585058431042),(261,2821364164279660238308882223282758865658511407),(267,7859263338288086687922),(273,12416393279),(285,4722920474008162140182),(295,8965964399369474465938),(307,138544371204128),(308,76473745596106880903979161),(309,623997044361407790157951033511),(320,6715317470896962609180),(325,123617277192009961460531234),(327,76169226524246856866955418),(328,626472924476795455671471644737),(338,138551150198940),(339,76473561164692741804105885),(341,516155),(344,507950),(356,13423403142),(362,14794739153262386675778),(364,9335079425928473149594),(373,1116963082506453024),(375,14942313105852063088706),(377,8781650092016033448070),(390,128656686547147),(391,113263389532298),(392,128656552321162),(394,4501500997777259741239),(405,846779546229465235),(407,481941790816600143),(408,122606285168686),(414,936862535504150670),(415,1076488417939357864),(425,9187523502580042137744),(426,16617155297192223428673112734328700945),(429,8892357580805304344770),(430,8412670175645416308881),(431,1121528814205788361),(432,2515288693821595256373964144181282),(439,247614305056154502556540813318),(441,4501501008774590750762),(442,68727664689226),(443,16242082003),(444,14228807826),(445,133055135768722),(446,576522880885129295),(447,136355683164247),(451,72544330876517609090138280),(452,9298240007917838819515),(473,74957828530128492192718865),(478,73448811159008440918442010),(479,549497984585949210),(486,4722929499901061374029),(488,563012080056377361),(500,517961790131511322),(503,4722929497699554672687),(504,1917155),(505,1982691),(506,8929296118144344219787),(509,576527280676577368),(516,4058752127206894788655),(517,35667554925223303646330918),(520,62129655570505),(521,806210858115325990),(522,544997684566941737),(523,2434149150677748454006948261855266),(524,66526628208720),(529,131957033337000),(530,74962293209714411527602344),(532,4501501009324950700111),(533,4612194984015730040874),(534,486447588930183215),(535,9298163418682868637783),(537,16175161566),(543,1085498367919128681),(549,1071985919098724522),(552,2535600817311215543840439949131810),(554,1094477526137757846),(555,316949222461456675905573486609),(561,626472924403076050965243756749),(564,5132066196709630088123955753099418),(566,1139543211641364653),(567,76171219038350535755694252),(568,1135039063399170220),(570,131955220668523),(586,1094477526137757864),(587,83020846137431),(590,10201063448),(592,626472924439744340987003355289),(603,113809990828177),(614,626472924403062541815830233245),(615,7449960534),(621,67102983740807103183405190),(624,9150688575525389566132),(625,1117027414004367540),(626,9298262511619103187123),(627,9298276039463032750258),(641,626470506330008331128635998352),(667,544971293200973849),(669,139104060121269),(672,1103503417425625244),(693,563016481593212990),(694,563012083009683516),(696,4612230989720387510304),(704,14794739135668052885538),(705,15089887040847405711394),(706,1090000867967975594),(707,9335174031209139765404),(708,80273610948654),(709,1094478076094898346),(710,80273610948710),(711,1089951383434608754),(712,999887088542490771),(713,76171477315281164759933111),(714,1121496924475826326),(716,136355885326525),(717,1080944184179867760),(718,35667370430758769427931215),(719,15052993570294320398402),(720,702641815480746012),(721,50582501416989),(722,1026919682631098536),(723,1103480874954039442),(724,38689795484596856347287584),(725,68915671624575129729958038),(726,1116972981198831736),(727,648580474654277664),(728,9298001285247925452954),(729,131951865233501),(731,1053922586415644778),(734,544971292731129894),(739,10805518416),(750,684627416971264024),(767,8389328928),(772,544997684231471129),(781,4722929494952856322125),(782,9335142504913780195529),(783,8670987650768647307402),(784,819735405792378934),(785,837749804301860922),(787,80273610948672),(789,47833453879321),(791,927821796849270862),(792,4722929499349358739485),(793,842258352268427350),(795,134156727894228),(796,824256598411174023),(798,1026919683100868776),(800,576525630872313918),(802,8892402621749313249456),(803,1135006073687965820),(811,98967590600767),(825,626472924476849498867000328345),(861,819738705199775887),(882,80273610948671),(904,16242262139),(913,62127709175878),(914,13825351791),(915,531485236149411907),(916,1026942225639678146),(917,101167352135815),(918,1966191),(919,38688024583651682209234961),(920,35667370426252419142180911),(921,136349643227225),(922,1117024659184681049),(923,55617192357313042611093640),(924,102816753819818),(925,576525630871945275),(926,131951059845201),(927,824256599552082054),(928,100617260703894),(929,4722915986902954598462),(930,14161469587),(931,130857723322563),(932,1026940026280878283),(933,8855139778499468304443),(934,837771247731761298),(935,1523775),(936,991351),(937,16108044399),(938,2031735),(939,136351656632407),(940,16644489335),(941,130304678666394),(942,396360202146021393),(943,576527278596030496),(944,128657021952147),(945,299615645720110159724353552416),(946,8965991420966902775942),(947,34156212980577554080808998),(948,38690090871220856651710520),(949,113809252540462),(950,139104596893867),(951,1139543212648366288),(952,1139547611231568050),(953,9335137999664885547210),(954,851266649557827642),(955,75264229273503114548084790),(956,80273610948694),(957,2297189115574313194103589228935013103019802656),(958,138550948356154),(959,12483305530),(960,1134987379708313724),(961,576525631207882814),(962,9335146997514868547765),(963,16980418780),(964,12214788160),(965,136351656362041),(966,136351656386614),(967,9187573042176412975271),(968,999912927468404875),(969,999912929280393355),(970,133606032556210),(971,4722929496602459209788),(972,98967590600790),(973,16980418748),(974,136351925067834),(975,999901932352118931),(976,1139547611231617208),(977,16309330098),(978,76473745560069287322239144),(979,80273946034240),(980,78624410157102),(981,1491007),(982,136355683164224),(983,16241320000),(984,1818735),(985,1139547611231699122),(986,1139547611231748312),(987,9335137991416534663313),(988,2031745),(989,15704998011),(990,16107724911),(991,133047752777811),(992,1134992872366907438),(993,113257147269167),(994,13825335360),(995,121508115734677),(996,1103501219409182857),(997,626472924181670071788790784153),(998,596754504224666594391851450513),(999,74962293218737005824180392),(1001,16711983288),(1002,842274297670213779),(1003,1085498366644265136),(1004,16643727406),(1005,1071985917487980717),(1006,35666521691354353029660697),(1007,517946946456313882),(1008,6494024117452704669832),(1009,101167352135848),(1010,846779546565034131),(1011,4722659250934311747613),(1012,42041723991980507219915470644817797265),(1013,38690238463189494776291420),(1014,6604483882421530288226),(1015,9039454100151123763250),(1016,102816753819802),(1017,33249407921889691792883726),(1018,8966171564952266162314),(1019,594267438630524109909973123134),(1020,122056059527303),(1021,71939277558301695017074823),(1022,604188189162971132675796426774),(1023,6973445756352803045408),(1024,6530723898583773806624),(1025,136349642858551),(1026,36876480744837932821069866),(1027,1117021362931564587),(1028,113810192121995),(1029,76473450479740094625972418),(1030,33249260347934903093248014),(1031,113810192121991),(1032,1071985919098314891),(1033,72846562344923268971364496),(1034,1071985919098216587),(1035,38690090632502035633012768),(1036,9335137999664885547178),(1037,4243215040154167599151),(1038,42041297813759992265004813484311380000),(1039,1139543212648267957),(1040,5276264235128024588330),(1041,9335151513212546416811),(1042,3800308532600855977998),(1043,139104060407989),(1044,6604465837232668205094),(1045,6973445756352802979872),(1046,932333644021956751),(1047,131955220938833),(1048,1103483076057931926),(1049,100616656593031),(1050,1053945129088532618),(1051,8781695128560317890624),(1052,131951059542065),(1053,131951059410991),(1054,1139547609419391129),(1055,563012083009585200),(1056,1135011022027169948),(1057,8412710712439907877058),(1058,8191291231262544814215),(1059,74962293218737005824442568),(1060,62128312811537),(1061,851282596235452572),(1062,136351858401432),(1063,9298280542513307254996),(1064,316950433453563861359129321528),(1065,8596714223584733085734),(1066,38690090848701209583083568),(1067,833265998635532440),(1068,9187577558973133029576),(1069,12416508038),(1070,100617260548230),(1071,999899733328814214),(1072,601702334265841999153923293240),(1073,999887088542425227),(1074,1094477526070509718),(1075,1094477526070542490),(1076,9039481125597648486460),(1077,139104060383445),(1078,1139547611231781084),(1079,2064513),(1080,576522880616235025),(1081,50583440990240),(1082,133605831188693),(1083,553978492321464352),(1084,576511335677034521),(1085,553993337540182041),(1086,136905573990569),(1087,16241320023),(1088,1094498968359362743),(1089,4722915988552356315198),(1090,563012083009781840),(1091,4464404833902378024992),(1092,4501537040870949789758),(1093,562985691509030944),(1094,8892402629995448893585),(1095,563012083009732687),(1096,1117024659184222254),(1097,531472589483597849),(1098,4722915986900672561199),(1099,38690090871215907842564121),(1100,4722915988552020713534),(1101,1099011914909311159),(1102,62129655578703),(1103,4722915982503162921015),(1104,139104597278893),(1105,4722915986902283313214),(1106,693638465322098827),(1107,680108420825276486),(1108,8966176068551893532811),(1109,4464643538427195088921),(1110,15772401871),(1111,1139547611030290645),(1112,824256598746751110),(1113,70377133506592),(1114,4353827965996921970713),(1115,1523758),(1116,616549754653358691810852618290),(1117,8633778858413798391840),(1118,4353895520541424082966),(1119,68727060914236),(1120,576529477686001693),(1121,9335174031211018780849),(1122,133605831123122),(1123,8892402627796627038377),(1124,999912927065718923),(1125,114907555790880),(1126,576529479699906622),(1127,950360688727310483),(1128,576525630670757950),(1129,1121529913046130869),(1130,130307900334302),(1132,122056126611489),(1133,4353895520541424107599),(1134,71939277558301698171396231),(1135,5132066196407620016681475903127746),(1136,1121530462130856089),(1137,576511335744413725),(1138,121504625524816),(1139,103366643826845),(1140,1121530463741477031),(1141,623997044361407790157951041703),(1142,4722884457305771327543),(1143,38689795687284129890050095),(1144,38688024583653881836445721),(1145,1121529911972389045),(1146,544999334170386520),(1147,124806851911818),(1148,5132066196709630088123954544976017),(1149,128654404575375),(1150,85771571175457),(1151,4888650045273050192476414616731680),(1152,50583440990237),(1153,73148646090723461041733679),(1154,133603012305043),(1155,16175055055),(1156,5503410205),(1157,100615448510510),(1158,1139544860908806301),(1159,576527280475324478),(1160,549504033309188158),(1161,599233706561642348802780815398),(1162,517970587902730319),(1163,999887088273989767),(1164,4612231017211802476632),(1165,36876480744838482845556810),(1166,131955220668463),(1167,4722915985253485699134),(1168,136903694680181),(1169,76473265980763713637466300),(1170,8781713157805590683853),(1171,1139544311555645621),(1172,8929278096591693553711),(1173,999900284628238483),(1174,614091106047893551713632215240),(1175,909391),(1176,36876480744838482845556815),(1177,9335079443521531822237),(1178,2515296122368525333366585419956258),(1179,9334903784443359854638),(1180,1085498367919333552),(1181,824258249557745814),(1182,576522880616620064),(1183,9335106446426121650314),(1184,14563647520),(1185,9298262516566905512115),(1186,16912711773),(1187,1139539910891774106),(1188,1094477526137757862),(1189,70377133735996),(1190,62128581632032),(1191,63227824889926),(1192,8929061901821495361679),(1193,9150404794861318774800),(1194,8892357580805304238225),(1195,9187505488733100589209),(1196,8781708649256550088842),(1197,1139539913106481325),(1198,1139547609687875765),(1199,5132046387855612792625309716643985),(1200,8929070911221921120426),(1201,842273746773524627),(1202,1121529912375042229),(1203,842273747780214938),(1204,1139539913106366621),(1205,1121523865061089449),(1206,1121523865061040297),(1207,9335174030111171870889),(1208,65288746528717261354746001),(1209,53199119357155448965939336),(1210,1094478076094898330),(1211,139101979648157),(1212,119303186161696),(1213,576509136184287257),(1214,4169256924873861890073),(1215,8966176069101918019757),(1216,50583440990233),(1217,8892393620597372199057),(1218,131957100626126),(1219,9335124487216131694765),(1220,1121528814004134022),(1221,1121529911972421813),(1222,76473745663678468708729019),(1223,1139544862318100653),(1224,76473745488014991550677145),(1225,8892389112049942503569),(1226,47834259185689),(1227,1094477526137757831),(1228,73450582312183786861117594),(1229,76168082564871416445370414),(1230,121509726724252),(1231,1071970524056518795),(1232,851282596369686674),(1233,1094477525197996179),(1234,63227824889878),(1235,8191075030989150511246),(1236,1116963084520243262),(1237,999899733328871571),(1238,9335174027911947329752),(1239,5302181952),(1240,1139547609419415733),(1241,626472924513747514806054297794),(1242,9298280542513306992820),(1243,1121523863249158325),(1244,8929061902373466046630),(1245,999899733328863374),(1246,50583440973856),(1247,5973065753),(1248,128655075270710),(1249,68725382848544),(1250,48382873960477),(1251,819741454247182390),(1252,14966186031),(1253,576508586428203033),(1254,68725382848541),(1255,6715317473095985897526),(1256,1116992773347090489),(1257,133053121749079),(1258,70374113148957),(1259,576509136183992345),(1260,1058448728715903115),(1261,837769594638655542),(1262,38689795484596856615723040),(1263,819754099772031030),(1264,1071971074416623758),(1265,1695855),(1266,133605831155925),(1267,1139513521471725722),(1268,562985691509022737),(1269,14564352146),(1270,1139544860908757171),(1271,1071971074416656526),(1272,1925327),(1273,1139544860908757149),(1274,113261912383542),(1275,12214722614),(1276,842273196279382070),(1277,8227824384704892092463),(1278,1094478076094660755),(1279,549504033107746878),(1280,8117414157133615882380),(1281,70427603630808318149271692),(1282,8633923006042299793563),(1284,8892402629995650326701),(1285,133056611459195),(1286,1103514961828012178),(1287,8191228170421394473114),(1288,76473745663652078550220953),(1289,38688024583653881769361433),(1290,1135011021960085660),(1291,292187098531859826960205537327),(1292,549707644280561925062374015110),(1293,8966135548799832473746),(1295,122059683086422),(1296,1139544860371943580),(1297,15369437304),(1298,76171514199768713148104873),(1299,8596714223584733315110),(1301,292187098568775833105761493039),(1302,35667554925223303713710118),(1303,8892272009661457465512),(1304,8633913966403424993342),(1305,8892389113698807398538),(1306,36876185380734129878220847),(1307,100615448510550),(1308,6309430548432681304111),(1309,873799495061913738),(1310,16913416315),(1311,5276264235128024588326),(1312,15637995654),(1313,999887088743727243),(1314,36876591452328371157786674),(1315,9335174031210079281335),(1316,9187564047075276095689),(1317,1139543212648366256),(1318,1139547611231699156),(1319,1139547611231699161),(1320,9335174031210683580598),(1321,1056854),(1322,62128313196576),(1323,1085496717980573866),(1324,5111677307638172326939637884338223),(1325,8338874180050453184558),(1326,1089970077414260850),(1327,837768498281513018),(1328,549502382632525850),(1329,103366643761291),(1330,5030488235405966308936566201245728),(1331,9335169527061300076717),(1332,9335169527061367193780),(1333,98967590600768),(1334,133605830836370),(1335,999901931882307726),(1336,122602459291712),(1337,7449731134),(1338,8120901696),(1339,576511335140163601),(1340,517964538910720026),(1341,8854982147564640862233),(1342,102814740168768),(1343,102816283992218),(1344,4464621031976145002543),(1345,14832787602),(1347,1094503364862337170),(1348,6862891427336473231392),(1349,85772107890721),(1350,102265051127866),(1351,563017031415767100),(1352,702631916520079392),(1353,842268248611438731),(1354,1134992876594987040),(1355,1139513522210095274),(1356,1085489567531098250),(1357,16175194339),(1358,12214517823),(1359,1139547611231781052),(1360,4058747614811778310161),(1361,1085496717980688557),(1363,531472589483352086),(1364,1098993769745629248),(1365,1139547610761617589),(1366,4722875446807511826479),(1367,959381633421082768),(1368,6309281904905026920462),(1369,16443531443),(1370,65289410570967669760229521),(1371,292768064398032928),(1372,1139544862318485692),(1373,4501537041969656291378),(1374,5050916750347700426093199841665169),(1375,4243246590093725286470),(1376,76171477315281164491440278),(1377,7158165463545855164550),(1378,16644243545),(1379,113259898937422),(1380,134156727959762),(1381,1053925882802675799),(1382,1089954680358510679),(1383,66526359715872),(1384,127555698098265),(1385,16711983256),(1386,1080977172481056822),(1387,508963937866612783),(1388,4722915986902551584815),(1389,4722659250934311682077),(1390,188591534584073825228874562612177932517661779139084424),(1391,84122774093878),(1392,4888650045273050160951217225138208),(1393,14564303000),(1394,508942495779250208),(1395,8781713157805590560972),(1396,549497984988602410),(1397,1974479),(1398,1135020365459718225),(1399,623978303834213188150735257662),(1400,114912791191690),(1401,15973228695),(1402,851281496925184150),(1403,8929061900174174257319),(1404,132507124932784),(1405,1135020364117237831),(1406,101167351849095),(1407,999899733328896147),(1408,1094498966211616915),(1409,8928688050821392883776),(1410,85766202204185),(1411,7158160953349493571718),(1412,1135043453861634153),(1413,134156727894237),(1414,999899733328871577),(1415,1117025756146180201),(1416,76473561092627450245251228),(1417,9150611980242568675448),(1418,1116991675178483832),(1419,8781708647057862017163),(1420,107212182732886),(1421,4501501009324950544426),(1422,1049431082355728518),(1423,1053945679448522924),(1424,1139543211641249949),(1425,623996742166607659127002054809),(1426,76473708765689468830515373),(1427,1094472575784927366),(1428,1062978719843999914),(1429,1094477526137757873),(1430,76171477310752275358351477),(1431,124806650757288),(1432,8412557571359201657000),(1433,564559297457987292910505246854),(1434,36876591447820373215297586),(1435,465521978325812456370746581090),(1436,544998782669103126),(1437,1139547609755197624),(1438,136903225057464),(1439,842270998262898835),(1440,5132066189152146416907261819691153),(1441,36574359866791184122036249),(1442,1121521114201645228),(1443,1139513522210095258),(1444,824242304827080728),(1445,810742502202212376),(1446,9003105611335123484819),(1447,1053941280395296874),(1448,531488535422361650),(1449,927840490828922958),(1450,704575),(1451,927841584031326247),(1452,770182610516664346),(1453,626472924403076057560434278576),(1454,15704383535),(1455,481917598943272974),(1456,4243237584543737667631),(1457,1139547611231748280),(1458,1139543212648317098),(1459,63227757273110),(1460,128655343706227),(1461,16241319991),(1462,75264672261105151724953776),(1463,549505682912428094),(1464,702641815480746077),(1465,83572547657757),(1466,1026919682631073894),(1467,98967590600806),(1468,1116992771199459367),(1469,299617156619161784526542594073),(1470,9187320822454532907143),(1471,16443154561),(1472,4722915986902283173935),(1473,16711983320),(1474,128656685785135),(1475,131953811923116),(1476,9187406391946964574286),(1477,1099011913835569335),(1478,463918595744325646),(1479,133053994319986),(1480,4722659250934311682065),(1481,8191228170421394473117),(1482,828762947891437703),(1483,113812004118673),(1484,999887088743817363),(1485,7986659383),(1486,999887088743751819),(1487,4722659249834733010976),(1488,576527830432464955),(1489,7600635086198767337519),(1490,8781713157804248367299),(1491,8928800658955562385470),(1492,4464404833902042415136),(1493,292768064666468384),(1494,12214788182),(1495,70376663924795),(1496,292768064599359517),(1497,76473745668184815504138304),(1498,576525631207882811),(1499,1139547611231649980),(1500,68915671624570731414888598),(1501,75263602192294846495940686),(1502,13825335343),(1503,4612194960923368480800),(1504,9187577528177679409184),(1505,596759038434531075377449156784),(1506,596758433233548811791408177292),(1507,12483739734),(1508,626472924550663518751311913154),(1509,83568857112640),(1510,950361788171845811),(1511,1139544311153205436),(1512,1085497268340654256),(1513,1139543212648169648),(1514,48362715070893085688995926),(1515,292766965087731744),(1516,12214788183),(1518,133049028108374),(1519,4538191809097368862745),(1520,8965959894120512241802),(1521,626472924476817976968210743453),(1522,1121530462466408600),(1523,9187564047073396727953),(1524,76473745663667471444754604),(1525,8929278044364891603006),(1526,5132051339615585309068139716411545),(1527,8633652754326502228015),(1528,73146948904716231641186427),(1529,8892357563211104788625),(1530,74962329616765415175602238),(1531,36574175300271255224442912),(1532,68915671624574030218207382),(1533,1089999766509543502),(1534,5050924178894630467051526808764569),(1535,564559297605610791693488291986),(1536,76472675437228434505547921),(1538,626472924255488591975402905753),(1541,626472620216036571570293244058),(1542,73148867100366076661055550),(1543,576523981604708414),(1544,1139536614034866332),(1545,927820692370874383),(1546,128656685883470),(1547,16980418716),(1548,1089984365427613742),(1549,38690127625078721172922415),(1550,76473745663652078550229145),(1551,1090001967546982602),(1552,4722911478903535550523),(1553,76472232728879262314872860),(1554,8670987650767372263578),(1555,74962034594965422630166560),(1556,626466575550026989830371754123),(1557,6899861494274374975636),(1558,601709890642780653209114591366),(1559,6789226065828324253831),(1560,1135007167561515040),(1561,616566985757421331203304652953),(1562,1121528812863422633),(1563,623994322211773857350600736830),(1564,626472923480504640305651679401),(1565,564556275254118716381108314247),(1566,828762948092739721),(1567,41377089681957003913687966512510271594),(1568,1089984367642468430),(1569,9335147005211651268781),(1570,73450656099160081095139478),(1571,9335174031210683146397),(1572,4501537022176232194095),(1573,824258249557868697),(1574,102816619602073),(1575,8966135534505979953305),(1576,623997043402050974995499638963),(1577,549504033107746863),(1578,1090001967479120011),(1579,549504031027372079),(1580,4464575972337149952047),(1583,927853687048986779),(1584,1004402780649562159),(1585,563014829909483567)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577738,get4 s2577738 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577738 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x87661781510c3d 0x93c159ca3d1745 0x9643ea817907b6 0x2b02127c2af0afa) (w 0x472193c1f507e2 0x314a1dcc2791472 0x16d61ed857f970a 0x1f461bf8bdd0de1)) (q (w 0x2ec1938a3d0b6a 0x2b041fe8bf8864f 0x27ea46bc97f03ea 0x28f4503c2af0afa) (w 0x1f4405d832711ae 0x93c05d832711ae 0xa440bc8bea849f 0x2e1412782af0afa))) (q (q (w 0xc9e088833107b6 0x3c446bc3f114d9 0x28a60fa8277143b 0xc9c51487d11252) (w 0x872193c1110662 0xf6c07580f304e6 0x87605d822d0faa 0x66c5be85290b1d)) (q (w 0x87413c894713f6 0x96414881790faa 0xcc412782af0afa 0x311251cc3270222) (w 0x8741dc4a8592fe 0x299c5dc82551392 0x2ec1938a39150a 0xcc4157824f0f36)))) (q (q (q (w 0x13dc346424f8222 0x4441988c57064f 0x1eec1ed86870076 0x15921dcc02f049e) (w 0x30745084a398f3a 0x28c42798a118d26 0xfba518ca3904b2 0x1a1c157857d064e)) (q (w 0x28421f7c69707b6 0x28e612c8c570a52 0x299e1ed8c570d0d 0x744b487c701ad) (w 0x1a2c07486231876 0x238a3e3c0bb0462 0x1f1c471c605151a 0x28fc08e47c78afa))) (q (q (w 0x24140f781690f8e 0x2ec157822d0462 0x1f1e1ed8687090e 0x1a4c3e382350415) (w 0x1a541d18a670a52 0xfbc1ed86871472 0x13cc12c8a108417 0xee41f7820b0f3a)) (q (w 0xcc4017824f0076 0x97461a402f8222 0x96c26a85168417 0x159c22d888c849f) (w 0xfbe27d8bac8773 0x1f1e1f78bd90ce1 0x14b438a45b58b6a 0x16d62da888d8a46))))) (q (q (q (q (w 0x1c3c36e8b6b11a1 0x2cec61949698cf6 0x1fa43db87a51712 0x1e6c35985c911f2) (w 0x1edc1348b4e8f4b 0x1b0c2e788f90fd2 0x79c37742698f36 0x274c1ed890283cf)) (q (w 0x25a43d2826903ce 0xa4425087110326 0x70c157857d0b6a 0xf6c5c281cb039a) (w 0x15920f3c1110662 0x79c33387bb07de 0x2e1401782af0afa 0x79e088833107b6))) (q (q (w 0x1422134c75913fd 0x15f411f82918746 0xf6c3ac857e8b6b 0x1c3a3d2c88d0aff) (w 0x316438249038a5a 0x173c3f48b1f03c2 0x1e6c29686c30e26 0x1e942bf89031382)) (q (w 0xcc40e581cd0386 0x1eec4ff457f8222 0x2e140f387590afe 0x444198802f055e) (w 0x13ec50b41e787b6 0x340ba81908aff 0x9e462f844682eb 0xf6c2b3819908ba)))) (q (q (q (w 0x27c10b837888bb 0x96c0f8898b04ee 0x1e96291871a842f 0x10740188175028d) (w 0x2be422e864704ba 0x148c2eb83b90ace 0x318451e82170f4a 0x5d60e581cd0386)) (q (w 0x247410bc7a50ac9 0x1d640e682af0afa 0xade15b879688bb 0x9a61578bbd04d1) (w 0x129421c80f114d9 0x784206827504ee 0xe8c3868c590a12 0x1bcc3408721047e))) (q (q (w 0x11741348a3d0a46 0x15f42b381750eb2 0x444198802f0386 0x1c5a0bac1e707b6) (w 0x2ef433d86ed11da 0x2aac2d242698ce6 0x9a45258459083a 0xf6c33984a10332)) (q (w 0x247462942698f36 0x472250c3db08bb 0x66c2cd80b900da 0x1c5c5f6802d13fa) (w 0x1d6441c84a10a52 0xabc0e181cd04d2 0xc845d2402d8afa 0x116417d854b1246)))))) (q (q (q (q (q (w 0xb4134ca4b17a6 0xcc42b381750f36 0xf6c01781c30222 0xbec491402d83ce) (w 0x1a5c5258bd308b2 0x1a4434383ef18c6 0xb434586670d0a 0x7340e183db03ce)) (q (w 0xb60888331005e 0x28a438b84f311a1 0xf6c36e86ed0e1e 0x2a1448f871682eb) (w 0x1a4437687a502ea 0xabc2be891d0df6 0x79e05d83db039a 0x30bc57e80eb0239))) (q (q (w 0x964512823102e6 0x27fa17dc0bb0ace 0x23321f7c37f0e22 0x1bcc37886ef09d2) (w 0x15f451482fb07de 0x25cc61d42fb8386 0x5cc6178afd003a 0x2be412c8a250462)) (q (w 0x1e744ff43ef8ace 0x170c3dd83ef0ce7 0x70c1578b8505f6 0x79c05d83db0396) (w 0x444198802f005a 0x27240bc856485f7 0x2a1451e82af0afa 0x1e5e2b38af90176)))) (q (q (q (w 0x131c1d182b707c5 0x1b8c36f86e10792 0x27fc2be84870da6 0x2a1451e83db055e) (w 0x159c0e18af90176 0x2ec54287970fa2 0xade2b381c315f2 0x30cc28b839501b5)) (q (w 0x19cc263c25912ae 0x1a5c1dc84870a46 0xadc34285c30d0e 0x2ec0f38af905f6) (w 0x70c157856707b6 0x444198802f0396 0x303c38b41e7805a 0x1a443768175150a))) (q (q (w 0x734157891d0df6 0x2f520bac0bb07b6 0x7cc118814b01e6 0x2ee45fc82551066) (w 0x2ec35b85cb0fd2 0xdfa15bc56715f2 0x28a415b892902f2 0x28c20bcc1cb0386)) (q (w 0x2e140bc803b0f76 0x79c0ba83db055e 0x15f4198802f005a 0x5d457c82690222) (w 0x159c01681e707b6 0x70c08883310afa 0x8fc15c402d805e 0x5d6597861e805f))))) (q (q (q (q (w 0x5e6157857d1721 0x97456e811b01bd 0x3840aa41e78062 0x22c034806d0e52) (w 0x16c018825d0102 0x1ca408340e192ae 0x47404180c704d3 0x16c3868b8d00c2)) (q (w 0x191c01881e712ae 0x1c0c07582970526 0x1862063c3db0dc6 0x175c06381e795b6) (w 0xd3438a838902f2 0x28f429186e30a5a 0x15f42b384a10f4a 0xf6c198827f055e))) (q (q (w 0x1bcc2918910856f 0xabc15b86d30dda 0x85a15bc3db0662 0x15f448e82b7039a) (w 0x85e1ed8331055e 0xade157857d1745 0xf6c2d2801102e9 0x15f414b81e682eb)) (q (w 0x5e42eb41e784fe 0x191c1a38be685f7 0x1bcc2b38293018e 0x8545e040c78da2) (w 0x1864154813104b6 0x79c17d80c7128a 0x28f4291852d0e2a 0x9fc19882af140e)))) (q (q (q (w 0x191c070820a818f 0x159c57c80eb0526 0x281c19840e18da2 0x229403480cc85f7) (w 0x134c187851701e6 0xf6c0d98abd0fb6 0x159c57c83b912ae 0x96c10a8516819b)) (q (w 0x3344ab80e10552 0x175c29687150772 0xbec51e85230da2 0x31c0e181cb15f2) (w 0x31e1988567042e 0x1b82066c2810c2d 0x1422070c66f047e 0x1c8411f83a31612))) (q (q (w 0x1e9429186f30d02 0x273210bc57d0942 0x1b4c30586e10746 0x121c07082b884b7) (w 0x15941ed82af0afa 0xa0613f82af0afa 0x148c340802f0e41 0x9fc157857d0502)) (q (w 0xade29182b68503 0x106413e80eb1289 0xd9c17488c50872 0x103425284a9068e) (w 0x1c3462c850903c2 0x28f429687150772 0x175c11f83a3140e 0x1bcc34086d10e42))))))) (q (q (q (q (q (q (w 0x70c0e58af9056e 0x159c06382170502 0xb408883310afa 0xea063c7c707b6) (w 0x15f41ed80c714b2 0x31e0888331055e 0x2eec10bc13112f1 0x2d045f442818c16)) (q (w 0x5e409885bb0c2a 0xabc2be8c3f13ba 0xade294852d0a66 0x21cc098837d0c25) (w 0x15f414082b7073a 0x30142a2428188ba 0x185415b84d114a2 0xa041e183cb0c22))) (q (q (w 0x305c22e852d0a52 0x9fc14a829907b6 0x33415c42818536 0xabc2be8adb0afa) (w 0xa6c13f8281019b 0x5b43d989128503 0x18f4008800b002a 0xade5ba8175165e)) (q (w 0x9745b187830c29 0x182c24382b7083a 0xa54157857d0c06 0x2d4a17dc2990536) (w 0xe7410589df056e 0xbec09883cb10e6 0x82a17dc299052a 0x1e6409883cb12f2)))) (q (q (q (w 0xa5460b82fb0c1a 0xbee14d829907b6 0xbec14d827f0199 0x33608883310502) (w 0xe745a08be91819 0xabc2be83e30afa 0x7142d986130262 0x184c1ed8131123a)) (q (w 0xabc2be88390cf6 0x23e42e441c5839a 0x277a140c6b316a6 0x9745ad42b7856e) (w 0x1e6217dc567083a 0xf6c14082fb056e 0x159c0e18af90396 0x182c07087e68503))) (q (q (w 0xd1c20c40e18afa 0x27fc2968c23056f 0xe5c176860e86fb 0xe8c1be8895076e) (w 0x70c0e6857d0c2e 0x38615780e1090e 0x22c044803d00bd 0x175401888cb094e)) (q (w 0xf8c2be83a31626 0x15f407081310796 0xf6c2b38af90532 0xa5414d81c30396) (w 0x1e2c3f3405f84fe 0x714140805f0c1a 0xa5414d8299019a 0x44419882af0afa))))) (q (q (q (q (w 0xabc5d5405f84fe 0xfac2bf868c819b 0x1eec294869314a2 0x15f42b284870cce) (w 0x1a52070c487055e 0xabc2be80e1005e 0xbe343866704fe 0x3863028a8d1201)) (q (w 0x232a017c3db005d 0x181454684a70262 0x20f452f829f036a 0x15f42b382fb12ae) (w 0x2f4a0e2c6850d16 0xa064ff87bb056e 0xedc1cb82ed0d19 0x1a541d18281112a))) (q (q (w 0x1a442e187b7038a 0xbc0e181cd0396 0xec1ed8687090e 0xcc4157857d00be) (w 0x1f1c063802d0222 0x20e4452859a805f 0x8b40fa82b280bf 0x15f412c83db0176)) (q (w 0xbc0888331055e 0x191c596894a818f 0x3ac14b82931646 0x2bbc11641c584fe) (w 0x96c2918c488503 0xaa20f3c2af03ce 0x7140f38bb902ca 0x79e05d83db0afa)))) (q (q (q (w 0x79c12a89c90501 0x79e05d82af0afa 0x1bb438c81310c61 0x7342be86130e36) (w 0x2ee40da87ce84b7 0x159c0e2825b15f2 0x7160e180bb0afa 0x17c23788150c3d)) (q (w 0x9b40c283f3023a 0x1f5411880eb03ea 0x95441982a917f2 0x7140ae815b02be) (w 0x2ec0f381c3039a 0xcc42b380c707b6 0x17e017802d0222 0x95411881830e6d))) (q (q (w 0x2ec60b85ab17f2 0x17c14a829b0532 0x17e017802d0222 0x31e1ed8c630d0d) (w 0x7fc30281310199 0x2020e2c68504fe 0xc402e80570232 0xa8431e899102fe)) (q (w 0x9fc0bc85c3038a 0x31c34b86850d16 0x82411881110662 0x17c05d8259045a) (w 0x131a02bc02d005e 0x72c34885c30f6e 0x1a2c02b81c3039a 0x31c34b80bb0d0a)))))) (q (q (q (q (q (w 0x17c0888331005e 0xa7c14e8a5e80af 0x3e4452815480bb 0xc411680d70126) (w 0x38402e82551066 0x1a1413f81790b86 0x17447140e18176 0x1f5c05440f98afa)) (q (w 0xc44b882a101ae 0x3e40ae815b04aa 0x72c34885c30f6e 0xe8c07081c3039a) (w 0x31c34b80570d2a 0xec34586850176 0x444198856700be 0x242016c02f005a))) (q (q (w 0x2ec12c822d03ea 0xbe016802f0eaa 0xea02bc0e91149 0xb4017805f864e) (w 0xcc415789fa805b 0x15f401685310222 0x2a6098860a805f 0x41a063c57d0571)) (q (w 0x15fa070c2a30366 0x69c02640f987d6 0x1d320bcc5670886 0x71625e84bf0142) (w 0x79e25e8bcd097d 0x18f414f8c2f02e5 0x964118822d0412 0xbec57c87c70176)))) (q (q (q (w 0x2a7c04841ff8ace 0x2e3c60e858684b7 0x11944c882db0026 0x1f1c12c825b08ce) (w 0x13cc27b870703fe 0x7340e1875503ff 0x2ec1f785cc84b7 0x4c1658a328503)) (q (w 0xee42e64293859e 0x2ec1408293098e 0x13dc2b38af90f8e 0x70c27b87070503) (w 0xec12d81cb039a 0xcc4016802f04ca 0x96e01787550222 0x24143d089eb1591))) (q (q (w 0xace12c809109a2 0x17340f7836512bd 0x13dc0ff817f0122 0x131c11682310922) (w 0x9643e982b30526 0x24cc26641ff8176 0x7fc03c81390ef6 0xacc14984c705ba)) (q (w 0x9643e9823102d2 0xabc2be87c70176 0x1e61ed855f04ca 0x8c404884d111d1) (w 0x1e43e380bb04b2 0x75c0b38bfe80f3 0x4e414085cd03aa 0x1f4c27b870d1116))))) (q (q (q (q (w 0x99404881ef120a 0x7fe05d8259045a 0x23a414383c910d1 0x8c40ff857d0e1a) (w 0x1e43e380bb04b2 0xcc43aa84f70ab2 0xb4132803b0222 0x152a016c25b005e)) (q (w 0x1e6220802f8636 0x1e20ffc17915ce 0x30ba03cc56702f2 0x2d8c43689891266) (w 0x96e1f6857e82f3 0x24b2140c41d16c5 0x159c573844105ba 0x13cc59a429388b2))) (q (q (w 0x37e61e80de8567 0x14b41b881e50565 0x2ecc10481e6856f 0x1aac3dc84d10f66) (w 0x21bc2bc86a9056e 0x79e33486830c82 0xb64171825d17f9 0x2ecc31b829904de)) (q (w 0x1aac49384d10f66 0x1ee42bc86a904b6 0xfc40f3864110de 0x1a7c33486a30d4a) (w 0x1a9c1ed869d0f12 0xf6c3e287ab0c9a 0x1e242b241e7805a 0x159c0ff425b8a62)))) (q (q (q (w 0x15e4354845901f2 0x1eac341825b10de 0x1a740f387c50d3e 0x193433486a507b6) (w 0x306c33441ff805a 0x96e1ed869d0d3e 0x1abc35580f914a1 0x19a412d85230a52)) (q (w 0x96e1ed869d0d3e 0xa4a15bc40f1455 0x1abc15b86a901f2 0x96c35685650a46) (w 0x1e2434f86690d46 0x96e1ed869d0d4a 0xc6c0ba84630415 0x110457381990632))) (q (q (w 0x11641ed85671032 0x1f2c35480f902eb 0x96c43787b90af2 0x193435186a503fe) (w 0x1a7c33487ab0d36 0xb41ed87c50d3a 0x1cec34140f983ce 0x15243ba860683cf)) (q (w 0x7fe29983c30796 0x171212dc567130d 0xd1c1a784a703aa 0x96c53542938ace) (w 0xdc40f082b2856f 0x149c05d869f045a 0x3e412c802d05b3 0xc9e3a7856485f7)))))))) (q (q (q (q (q (q (q (w 0x313c27b81f50a5a 0xcc632684850d3e 0x3e412c82fb0d56 0xb41f886a70d4a) (w 0x29d448a869e85f7 0x88c320437d8d3a 0x13ac32684850662 0x3e41f8837d0d56)) (q (w 0x1a9435382fb0d5a 0x146a17dc3db005a 0x24540b4839d10a6 0x2ec538869f0462) (w 0x121434e825909e2 0x1a9401680f90c9a 0x1ab2198c02d0d56 0x12143558331121e))) (q (q (w 0xcc6016864d0d4a 0x8b427b81f503cd 0x96424280bb0d3e 0xdf607c802d0c9a) (w 0xe6c1cb808d0009 0x19c5388a750d3e 0x1a6431280c500ca 0x1ab4275869d0432)) (q (w 0x29ac0f78c4a800b 0x2bc35489930f9a 0xe6c2e28347069a 0x19342428aa1171a) (w 0x1a741d186a505da 0xdf400286ad09d6 0x3e435282fb0662 0xb434f802d0c9a)))) (q (q (q (w 0x7d462a86e4800b 0x47411682310042 0x88c10e87d50176 0x12032c5670e9e) (w 0x44417d806507b6 0xb64355400581f2 0x3e43dc82590d4a 0x18da032c02d000a)) (q (w 0x1943d084d1075e 0x3e43dc825910de 0xfc401686a7000a 0x1e4626817480cb) (w 0x5e41f9406788b2 0x8c426382dd00ce 0x19422c82590176 0x1aa4437869b0d46))) (q (q (w 0x143dc802d0af2 0x2aea002c11101f2 0xf2c303402d87da 0x1aa4233829280cb) (w 0x2e9c3564067869a 0x236295868280f3 0x62407cc1a50b49 0x5d629387148223)) (q (w 0x1c120bcc52d0e25 0x18f4536421d8a5a 0xb6610a84be8527 0x149434742fb8412) (w 0x14bc29086968663 0x13643c2854886fb 0xe26298877c86ff 0x149438f43b98aca))))) (q (q (q (q (w 0x147c34943ef8a56 0x1baa1f7c3ef0d2e 0x2f942a44419984e 0x118e14e84df08bb) (w 0x146a1b4cb3d06d1 0x6c0458a030602 0x14a429886928037 0x4f402c801a88df)) (q (w 0x24cc26c861c8037 0x59422c881f0a8e 0x131e29885e28943 0x17ca266c0eb0fe1) (w 0x2eda28fc5e109f2 0x17e22afc4d117ca 0x14c433345878a52 0x8ee1d2823a8b57))) (q (q (w 0xa4a30ec29d14d5 0x1c1a149c015165e 0xeb4370463185da 0x14b41df46738bd6) (w 0x17541d685b8877f 0xf8c1f28673069e 0xd1c1a688368ce7 0x94c4d8468f8ace)) (q (w 0x1cde0758c0a8d27 0x2dcc2ec81350b75 0x1df604980aa8ef7 0x29ac3c2c06707cd) (w 0x17941d283db0d3a 0x1ab23cbc69f000a 0x133412986831842 0x1a7c1ed87c50f2e)))) (q (q (q (w 0x187614f861c8f2f 0x17941d287971521 0x2aa3cbc69f000a 0x43c50087cb89ba) (w 0x1643e6c8e50a92 0x1a74535826300ce 0x4a434f83a507b6 0x4d42e2812d0c0e)) (q (w 0x1f9e00285e50f2e 0x1aa421684a10d4d 0x1ab429884ed1222 0x14ec1298683089a) (w 0x1a6c34e87e7099a 0x4b4303869f07b6 0x187400285e50f2e 0x17943cb812d0c0e))) (q (q (w 0x272c2f2442d800a 0x2bc41844a18d3e 0xf8c1e189a50a92 0x19c535837f0d56) (w 0xe941ed869d0942 0x79a3cbc69f0bca 0x1a7c356873709da 0x1643e6812d0c0e)) (q (w 0xf6c34e8a6b00ce 0x181c094869f074a 0x1e5c09a85c5025a 0x118c03c40678bca) (w 0x4b4303806706fe 0x2a42033c5e50f2e 0x1e63c28a6b053a 0x1e4096861d0c0d)))))) (q (q (q (q (q (w 0x1f1434e842d00ce 0x142f283a507b6 0x7d447340678d3e 0x14c429486830d56) (w 0xf9c09686070aca 0x1e634f84ed074a 0x4b4303873b0ee9 0x1a3c276807907ce)) (q (w 0x95c0c3818d0d5a 0xf6c3e2869d0a66 0x1a7c00285e5074a 0x46c044407980ce) (w 0x6140c78231022a 0x1aa42e281d70d1e 0x1a741a3834d069e 0x7cc2d3437f87b6))) (q (q (w 0x10b607582770212 0x1ebc276855f0d59 0x1a0c29885650d3e 0x4a40ae8549085a) (w 0x4b430383df0786 0xe941ed87c507ce 0x19c03c837f0d3e 0x1a92231c0050bca)) (q (w 0x1dd439d855f89ee 0xf9c096860708c6 0x14cc033807906fe 0x17941d283db0f8a) (w 0x1aaa033c69f000a 0x38c411807987d2 0x1fc439c8b1f0c0e 0x98c5988211099a)))) (q (q (q (w 0x1d3c34f86a3109a 0x1db43f786aa88c7 0x9dc13c81e103ea 0x94c3c286568b4f) (w 0xe941ed869d08c6 0x118e34f80050bca 0x7cc3b687cb1855 0x1cdc13b82790cae)) (q (w 0x4b430380eb099a 0x142f284630252 0xa6432b44638e9e 0x118e3a78463041e) (w 0x1b92266c9cb0d3d 0x7cc3f0811d00da 0x3ac13b8279044a 0x4b409a86070b8a))) (q (q (w 0x142f284cd0252 0x634347818b0e9e 0xf6c34e8463030e 0xa6c4eb86068317) (w 0x634347818b099b 0xf6c34e8463030e 0x1a7c00285e5074a 0x169c32b418b8e9e)) (q (w 0x157434f80eb12ce 0xe94548874f0ac2 0x118e34f80050bca 0x25dc23483690035) (w 0x9e432b8737034a 0x181c2e280eb12ce 0xf6c231812d026a 0x1a6c35180050bca))))) (q (q (q (q (w 0x195a00dc18b0e9e 0x1d3c00d8299052a 0x7fc21686068037 0xf7c094812d0786) (w 0x1a7c2f283a507ce 0xdfc266837f02ba 0xaac3a7818b0036 0x179434f83a500ce)) (q (w 0xeb4390401b800a 0xf2457640678bfa 0x19a0c5c3e707c6 0x1bca0ffc6730792) (w 0x62a1b4c5fd074a 0x120420c41ff83fe 0x1bcc27b870c8833 0x118e1d285f2885b))) (q (q (w 0x13364b289eb11e5 0x1bc22d3c0eb04f1 0x1aba1d9c5d50766 0x7b4266461d9166) (w 0x1ebc27686ad04a6 0x1f140f48a6b0d46 0x1abc3a7808f07b6 0x280c34741ed8036)) (q (w 0x1aa41ef81d5068e 0x171402c855f1222 0x4a409681350c0e 0xf241d281ed0bfe) (w 0x14941ed808f0d3a 0x1794357874f0d06 0x259a047c0050036 0x4b42ff41ed81d6)))) (q (q (q (w 0x1abc53581ed0c0e 0x142f2869f074a 0x42c1c980aa83db 0x7cc21784cd820a) (w 0xa5c13c82770352 0x1872217c16101d6 0x1434f85e5074a 0x10bc303812d0036)) (q (w 0x1794047869f03da 0x1a3a047c0050036 0x1a741bf8187031a 0xf241d283df07b6) (w 0x1abc2f2808f0d3e 0xcc200dc0050036 0x18f43d9408f86fa 0x1e8417f833e831b))) (q (q (w 0x10841da41ed96c6 0xcc65b187a113ca 0x268c440843d0fe9 0xdfe0078745012e) (w 0x8121efc4330f75 0x23d41ab83170702 0x122422c804c862f 0x10be40a8b168703)) (q (w 0x1c7a339c01f10c9 0x1c320baca0b02ea 0x23c38a468f9166 0xd6441f408f86fa) (w 0x1cf4275871886fb 0x175238fc3e71092 0xf9c38f873d09d6 0x15ac38b471f8aca))))))) (q (q (q (q (q (q (w 0x17fc3c047378e36 0x1cde39b87188edb 0x1b823bac7d10ac9 0x13c436f47859882) (w 0x2c59947978db2 0x1a1a0b3c01102ce 0x13ac48847cb8a62 0x2b3c18b83e28f9b)) (q (w 0x220a18bc40f09d6 0x17ec2fb85f908f6 0xd640e78aac8fc3 0xa40b941cf881e) (w 0xb5422984108fcf 0x132c12685970b02 0x186c47a85090992 0x26e2126c4eb081e))) (q (q (w 0x1bd216ac7e315ee 0x13dc375441189d6 0xe9437644538e0a 0x2b2c37544c98bee) (w 0x160607487908997 0x165e38384f70dd9 0x186e30784f70c19 0x1a262f183a50d11)) (q (w 0x1e462eb88710e35 0x4940748afd1585 0x30456147e98242 0x245a3f4c9050fd2) (w 0x7dc42e47ef8182 0x21c17e80388feb 0x18c37040398102 0x63c58e40878baa)))) (q (q (q (w 0x205605d8b4885fb 0x2a4a40cc4fb1735 0xa6c02e483181de 0x20ce0098b1880bb) (w 0x2ba241bc13d1739 0x264195483f8a5a 0x214e2438aa08657 0x2662434c48d162d)) (q (w 0x15ec2d4487183d6 0x21562b988548b53 0x742397c2af0e5d 0x13bc2da41d1855a) (w 0x15fe241857e9107 0x73a459c52f1469 0x2be43e741cf8ae6 0x1f3e1078af48ae7))) (q (q (w 0x2c921fbc3f7082d 0x13bc5a1441782c2 0x7e60fc8b4c9197 0x11a2297c52f15b1) (w 0x121c477446982c6 0x238e12b8c38919b 0x115a472cbf108dd 0xad44124457855e)) (q (w 0x5162438144904b 0x2fda476c4831455 0xfe449a48ef856a 0x141e2ba850687f3) (w 0xae247cc4870379 0xab440b42b9855e 0x24060b18abc902f 0xeca2b7c56f1295))))) (q (q (q (q (w 0x13ac28443b3890e 0xace29382b29207 0x9aa475c7d311d5 0x2be40a3426b8fa6) (w 0x201623e8804828f 0x20ca102c3fb0409 0x11dc42a4833802e 0x22ce15588b290ab)) (q (w 0x238a466c57b1199 0x15dc22b48e382ba 0x23b627b88ec88af 0x205a489c2ab1761) (w 0x2be45e148178aee 0x24060ea8900922f 0x1b82293c5271009 0xb7c55743b38766))) (q (q (w 0x247e0608b06900b 0x16922ddc3cb0b75 0x29842c749298356 0x3cc0718b710ef2) (w 0x24d621883f0925b 0x170a4a5c40d0955 0xb3425e49678a62 0x110c246830e92d3)) (q (w 0x30440749718b0a 0x14242b58b0892e7 0x25e61a88b8c8ad7 0x53a4c4c0e50c1d) (w 0xf243c8499183e6 0x120c36e479187c6 0x2c3a392c7250e0e 0x1baa284c5090ad6)))) (q (q (q (w 0x266c15844cf899e 0x120c371456b8cc2 0x142628487369327 0x184239bc3170e19) (w 0x1b624ccc60f08fa 0x264c386499b88fe 0x268e298868c9327 0x1bb24d8c52b0d21)) (q (w 0x1a524e4c7190746 0x21442fc49cb8a56 0xeb439980670e6a 0x2e32399c7d10a12) (w 0x92c5724735869a 0x189c2cd85dd10a3 0x29f41258508939b 0x1d540918a3d0fc2))) (q (q (w 0x92c2ee49d3958a 0x1d5403485090c4e 0x1aa442485c493af 0x92c44849fb855e) (w 0x224624e89fb0c9a 0x230635788c10c0d 0x230415787c10ad5 0x17122b5c891106e)) (q (w 0x4d409b812300d2 0x1274079856b0252 0x28f438f456b8dca 0x20dc54a471f958a) (w 0x60e0c181728f83 0x230635789190d55 0x1cb438f87c11399 0x1c7e562856b0562)))))) (q (q (q (q (q (w 0x92c3e0c1350b89 0x28f43f089d70a12 0xac438f812913a6 0x1cb456287550ad6) (w 0x9dc0ae88408e3f 0x26ac114813d02e6 0x8a60f980bf01e2 0x1e4638f8ac50f22)) (q (w 0x1e4409480f11355 0x2304354471f8e3e 0x24642fc47918d4a 0x92c2fb85fd0be6) (w 0x1cb43a785090f22 0xaa409e88908a13 0x1f944d5820f0252 0x1ccc426856b01e2))) (q (q (w 0x1cb4284871f046a 0x141a284cac50eaa 0x3ac496456b8496 0x1a0c09b85e28e3f) (w 0xfc443882a88e67 0x219c4548277032e 0xaa60fa80f3106e 0x241405f885b10c9)) (q (w 0x2b1444882a90dca 0x21c427342a98a12 0x139e0fa88a907e2 0x1f860fa873f10c9) (w 0x27343f2c0f309cd 0xaa415887e106fe 0x1822154c5090ad2 0x1a4434685e30496)))) (q (q (q (w 0x1cda2f1c2ab0d06 0xfee1fd85ff0d9e 0x12b41fd872d186d 0x2b1428482a90bc6) (w 0x4f44d542a98eaa 0x205409b862687f7 0x178e3f080bf0fca 0xaac3d887550771)) (q (w 0xaa428485e30e66 0xee61c884c08553 0x180433283d10cbd 0xf4609d89fb0b7e) (w 0x14260798121114a 0x1b943cf822907a1 0x8a605d82230a12 0x49409080430dc9))) (q (q (w 0x2ec11481290f3e 0x20bc2e342298552 0x37c452812700e6 0x8c4372817301e6) (w 0x2ec1ce82230faa 0x1aa4157865e81bf 0xaa406f822887a3 0x1f5442d896281bf)) (q (w 0x1cb43e888888453 0x2dc1144509947a 0x37c28487908453 0x184c41b85d08a13) (w 0x1c6c2ff81310272 0xaa411485090b36 0x4fc3cf45098f22 0x178e41582768b8f))))) (q (q (q (q (w 0x1f441d188890d3d 0x37c3968a3d1392 0x2ec3f040df8a12 0x2ca206fc2a901be) (w 0x101c353819307d6 0x724226844f0376 0x93434e841502d6 0x13ac20785250f9a)) (q (w 0x189435286af0d06 0x1c320b5c6990d42 0x22243ce84eb177e 0x6ee10c80c502d6) (w 0x215424d835708a1 0x103c393814911ea 0x217c41b858c8293 0x26ea0e4c60f0b9a))) (q (q (w 0x52437185d700e2 0x1da424d8249069a 0x4e40e484eb081e 0x7340dd81290262) (w 0x22dc10c80c502d6 0x1ae0358868818b 0x1d3c39683890189 0x1fda062c2a901be)) (q (w 0x1c6c38384eb0e5a 0x31606f874f018a 0x5261c488990d49 0x1e7427f8287151d) (w 0x1c320b5c3891112 0x524444816b09d6 0x3143a783890e5a 0x1ec40f440c581be)))) (q (q (q (w 0x31438d870709d6 0x1a7a062c0df0e9e 0x258a06fc0af134a 0x1b940a4c1f30e7e) (w 0x224406f812700d2 0x1b9206fca7d0d56 0x217c09185c500d2 0x29f406f8129026a)) (q (w 0x4fc4fd40df893a 0x193406f8b0d0252 0x127206fca7514fa 0x196c2078561112e) (w 0x2c320b5c0df055e 0x171c09f86e501e6 0x16fc09c85ae8377 0x37c157816b0376))) (q (q (w 0x37e06f82af0fb2 0x3cc0b5c8a911ad 0x1f8405f86e50377 0x30a206fc0df03ea) (w 0x181a0e4c2790532 0x37c3a7424987d2 0x7d40b540df87a2 0xc5c275878282d7)) (q (w 0xeb435086990a66 0x93639686a50bca 0xaa653e8069024d 0x181c53e829b141d) (w 0x17941268129025a 0x73c2e2424d8d36 0x1a9453e8b0d027e 0x65c61441cf8562))))))))) (q (q (q (q (q (q (q (q (w 0x73c12641c98392 0x16e20e7c0df018a 0x93657288490496 0xc5e2f689a50bf1) (w 0xc5a1abc00f02d5 0x2bc1ab8ae50496 0x49c034824c862f 0x73c06f82b1062e)) (q (w 0x2a04226854c849b 0x27340f985e2862f 0xac40e781cd049a 0x243c384424d81be) (w 0x3cc07889cc880f 0x93606f82b1049a 0x1a402289e70285 0x93220ac1270242))) (q (q (w 0xa6c5c9424d958a 0x4dc2ec85e9089f 0x31412681290262 0x7cc0a6424d839e) (w 0xc5a228c27904ee 0x23d41f184c50786 0x1f84203882b0562 0x1cb415881cd0176)) (q (w 0x93406f81cf018a 0x101e29486de862f 0x1b4a0e0c1c115c9 0x15940e3852d143e) (w 0xc5c1d182b10eaa 0xc5e0e780df0e5a 0xc5c0948b0d0499 0x3c407585a0849b)))) (q (q (q (w 0x4c412680f309ff 0x1c5a0e7c1cf062e 0x2bc37683571672 0x73c06285f7082a) (w 0x9363f08c0c818b 0x37c39680c50176 0x3160e7870709d6 0x9fc29b82290bed)) (q (w 0x3142cd801708a2 0x3160e786a901be 0x3cc2cd80970499 0x13ac06f872d018a) (w 0x1cea062c1cf0e0e 0x1a9434181cf89d6 0xc5e39d8686849b 0x22244b3806b0f75))) (q (q (w 0xe8c42481c7062e 0x1cb43aa803b03ce 0x1ae06280df0562 0x22220e3c72d0499) (w 0x218c2dc41e789d6 0x71c09c8137161a 0x1f042f243178252 0x4a45868863082b)) (q (w 0x37c18b806a8a13 0x37c1264317818a 0x188a126c0c50e5a 0x50406b454d8a62) (w 0x14c454445a1814a 0x2dc11781830b42 0x259c263854d03ee 0x212411a824b08de))))) (q (q (q (q (w 0xac40f380b795ca 0x8be1d1803a8307 0x1d4444441838306 0x60c34685310b43) (w 0x93418b80c50e5a 0x2c342ee418381be 0x4a409b89ab0b5f 0x60e18b824d0306)) (q (w 0x181c05d812d0bc9 0x10c09480e9024a 0x1cb42d081c6849b 0x22c218bc0c501be) (w 0x79c2c685a1813a 0x3140c181c70e5a 0x2da0f3c06b01be 0x1ac0f382b1045e))) (q (q (w 0x1ae06f80c5038e 0x2de07480bb0bb1 0x2ec2ee41e7824a 0x10c0f34097812e) (w 0x79c42f854c83cf 0x4a40988137062e 0x37c0c181c700d6 0x1cb40e7406b818a)) (q (w 0x1c1c062869101be 0x2424303406b80d6 0x50408240c58d06 0xf9c24982be81bf) (w 0x60e2988682820b 0x15920e3c52b0d0d 0x4dc2d74105820a 0xa6c22841cf8c4e)))) (q (q (q (w 0xc5e298869083cf 0x1d0a249c0330105 0x1ab438c8663055e 0x198c0e689128b5f) (w 0x1d542d745e38d2a 0x1c722d7c06b0e16 0x14c4294869506ae 0x185c56289c48d33)) (q (w 0x1a5439081e70452 0x16b436685310a46 0x16bc03586ad0d32 0x1a6629886948b5f) (w 0x185a350c0f30b5d 0x1a8435680e90bc6 0x178e03587190b5e 0x1ac2f185a10b59))) (q (q (w 0x20dc2d645af8b5e 0x4e430b85d515fe 0x1ab42d781290262 0x125c093406b80d6) (w 0x26bc1cb449780e6 0x1a7c1b884970d3a 0x125e355869f0746 0xbac157841916dd)) (q (w 0xabc48742eb8eaa 0xf2c30086151332 0xbae1ab82eb0833 0x9f413c8a571429) (w 0xfcc175819b16ca 0x269432a42eb86ae 0xabc5f745af8cc2 0x4ec0578ac50b5e)))))) (q (q (q (q (q (w 0x1d540398a43024e 0x1a861ca810c8bc7 0x9dc10684e3007e 0xf0c14d854904f2) (w 0x2c320c5c3e30316 0x178c17544e38276 0x1ac3aa8357092e 0x138c56288370316)) (q (w 0x1d541ab849705d6 0x2d940ff418b80d6 0x62c244819b085e 0xbac271883707e6) (w 0x1ac3aa8357092e 0x1b9405f81488317 0xbae0c5877503ff 0xf8c0f383cb0c1d))) (q (q (w 0x1ba400b83a30d1e 0xac417584850b1a 0x16da0ffc18b03fe 0x2a62175c58d08fa) (w 0x7d413b827d034e 0x62e0c5806b03fe 0x7fe34e88530b89 0x22dc5ae874f1351)) (q (w 0x22dc5ae8326885f 0x62e0c5842e864f 0x62c217c43300d5 0x7dc3a284c28317) (w 0x2d940d38416892f 0x10cc38845e38702 0x1bcc11d85fc8d1f 0x148c27387810452)))) (q (q (q (w 0x24fa114c7e1015e 0x7d4114843306ae 0xf7c035422980d6 0x62c035868f0452) (w 0x2d940d383808317 0x8ee0a7893e8453 0x233a273cbef116d 0x8344f6468f8142)) (q (w 0x1c9e4d7869c8e13 0x2a5239bc99b0e09 0x1dd239dc76d01da 0x1f6434f84cf055e) (w 0x5d40c5873b0746 0x1f44193818b01e6 0x62a193c42f02ea 0xb2c0a644cf8e3e))) (q (q (w 0x11645b288110882 0x1c44267471f8912 0xfcc0c5806b0e3e 0x133e0c580f1064e) (w 0x1066548841907c5 0x3a431182eb1741 0x11bc3e8818b0832 0x120c36d4419899e)) (q (w 0x106238fc73708fa 0x62c2d084cf045e 0x1ac19383f30bc6 0x2d843554327899e) (w 0x106635386a50d06 0x2314267c09f06f1 0xc9c0c581f51102 0x1eec273418b87e2))))) (q (q (q (q (w 0x62e0c587550e9e 0xc3a193c09d1601 0x10bc0c543398672 0x4e409b85b88317) (w 0x142405d8863085f 0x26ac09081cf0252 0x13fa0e7c18b0252 0x139e53e80f30262)) (q (w 0x4940988137016d 0x2de0948043049a 0x31635583710189 0xc141838a330b6d) (w 0x1c431782ed066a 0x6404b812500c2 0x163409c8137090a 0x22dc0a887790c4e))) (q (q (w 0x1ac27380b710be 0x25e0c581cf0252 0x23f4303812f0b89 0x2ec56289a4816f) (w 0xecc0398127015e 0x198c2d6871d0de2 0x21c47c418b812e 0x10cc24588070dc2)) (q (w 0x72c0c583570ad2 0xabc2d6806b0baa 0x62e04b86ad0cc6 0x17ec56283cb1301) (w 0x218c41b813f0c2e 0x25c2d686ad0316 0xabc3e88bf48317 0x1c2c33184850d5a)))) (q (q (q (w 0x62c05f87f5012e 0x73e4508b108317 0x98a126c8ad07e1 0x53c56182330176) (w 0x52e0ac81550296 0x5661ff84010945 0x12fa182c0b9101d 0xd5e28b887d10ae)) (q (w 0x166a1d9c27f1425 0x286a27fc0f101e6 0x142616782cd002e 0x2b9a15cc27f0571) (w 0x200c33445a188b2 0x11d423c870e8e6f 0x1a7409c85c88e1f 0x1a9c09b85f48e77))) (q (q (w 0x1d0e0ca81448e7f 0xc6c0d883210c89 0x1d4620e896a8c8b 0x11d623a870f0db5) (w 0x1c3e36c84f90cdd 0x19e638284f90cf1 0x19ea3b4cb8310b1 0x17023b6c70709f2)) (q (w 0x13ac383477589f2 0x1e7609c85cc8f23 0x1c623e0c4f90d01 0x122449c47918f22) (w 0xb744ce47cd88b2 0x1046208870085bb 0x1aa220ac42f0829 0x2b823ecc5790afa))))))) (q (q (q (q (q (q (w 0x2a434e47e5847e 0x1aa409886128153 0x1fd61f180a91222 0x111a3a5c74b0d51) (w 0xabc4ee47f796b2 0xee61c283b89007 0x1772407c7651069 0x53413a45dd906e)) (q (w 0x25f2076c76501da 0x19bc2f58811826e 0x3b240ac69d0dba 0x5b433d40ed81de) (w 0x122432240ef8e0e 0x21060bc85648c8b 0x214e30881310d4d 0x230a42ac52d0be9))) (q (q (w 0x2cbc0c64857830e 0x122420e84a2831b 0xcd6183833490b3 0x168a42dc2cf12d1) (w 0x2e322d1c307079e 0xeac2cf485f80c2 0x84412f43a98752 0x218e03480808757)) (q (w 0x1cba434c3c914ed 0xf1c1f241338266 0x119c50443c78692 0x3ac09e812090e3) (w 0x5f60be83f69123 0x1fe409080e70b1d 0x185409c85d300ae 0x4a409b85f90262)))) (q (q (q (w 0xfde048856480af 0x163a44bc40d11d9 0x15c05a80b9106e 0x4e42fc86150ba6) (w 0x163a02bc1370262 0x1aaa44cc0b9016a 0x1f4087405780ae 0x43e44a86de80fb)) (q (w 0x41a452c0f313b1 0x1b7a458c05101d2 0x154440e48c1927a 0xabc444481d8aba) (w 0x1c409f89ba9113 0x19f412586df0bf2 0x2444778105127a 0x416157857700ae))) (q (q (w 0x49409f88510bf1 0x11ba461c07100ae 0x4fc44c812301e6 0x15c46188510bf2) (w 0x414460866100e2 0x198438e857700ae 0x4141d186ee820b 0x142fc41058e3a)) (q (w 0xc6419c45f9826e 0xd8c1f98ae68673 0x122422c8bd306ca 0x72c0e685d30e2e) (w 0x72e3888a3d0386 0xc3a44cc47b1111 0x233436f43f587ea 0x19842a8801b07b6))))) (q (q (q (q (w 0x113438884590e2e 0x49c41681209183 0x38c0758248905b 0x230e581869c8493) (w 0x230a462c32f0d39 0xa6c13b87ab03ea 0xf04357860701c6 0x15741ee83c90796)) (q (w 0x231418382ab0d06 0xc1c2ae83bb065a 0x1a7c05d8bca8783 0x189c45486ab134a) (w 0x2fc060869f14fa 0x7fc32648a9815e 0x49c15486a500e6 0x1932154c0071152))) (q (q (w 0x155c15488c38036 0x17941118afc8553 0x1b42e2875d074a 0x1a6c0f9814f0f4e) (w 0x18e631c885c829f 0x49c0908129029e 0x22a42ab82a91186 0x88c43c85e4829f)) (q (w 0xaa61e58557045a 0x22a415481f500f1 0x1e6075860701c6 0x4a409787ef0b89) (w 0x4bc03c869e825f 0x230c53e80eb0c0e 0x7cc59f40798aae 0xaa61d3839a825f)))) (q (q (q (w 0xf021cdc3510665 0x25c35643c186e2 0x21e605f87aa8ebb 0x1eac45483c10d4d) (w 0x231635582ab0d06 0x1eac2b485571185 0x17940578b669187 0x29f443386ab0176)) (q (w 0xaac34187ab0182 0xe74262887c919f 0x2ce44d284af0d5a 0x179405785610aba) (w 0x10ac35781c90176 0x1aac35283ed06e2 0x64c24586a9150e 0x22a435388c3119e))) (q (q (w 0x29f435188790c4e 0xaac34187ab0182 0x12b446286a48857 0xdca257c42b0d3a) (w 0x158c2ae8a6d07d6 0x10ac34e81930d4e 0x233c25786ab03ea 0x1a0c43c87ab1152)) (q (w 0x95c11643738556 0x11443e785b08857 0x79c30e44af83e6 0x88c2f28143074a) (w 0x1cc03881f3045a 0x49c09487a700ea 0xaac341869b0242 0x155c326801b06e6)))))) (q (q (q (q (q (w 0x1a9a0f3c32d0f56 0x79c34e83c1029e 0x1a943d582ab0d06 0x53e15586830492) (w 0x1a0c3d581f50c71 0x1e446b41e78556 0x79c00d812701e2 0x155c32687ab03ea)) (q (w 0x1aac155868306e6 0x30b203cc69f029e 0x143416a40ed81da 0x137c2b384a3083a) (w 0xac46098b5e829f 0x255449189390386 0x1a8c2b38557029e 0x151c26e87d90d36))) (q (q (w 0x79e34187b910de 0x61c124c00504bd 0x159c4918939167a 0x151c26f869b0d46) (w 0x8e412083f886e7 0x206c20c82398bca 0x19140d182b1000a 0x10741748a6b0626)) (q (w 0xdcc2518a490d4a 0x14cc2b385570cd2 0x1aac312869b0d46 0x137c2a587d90af2) (w 0x1ee4437854709ba 0x79c35342418d06 0x9040a784dd06b6 0x1a8c43787b90a8e)))) (q (q (q (w 0x2d920f3c7d90d36 0x6940f383c187e6 0x1ca449c875114d6 0x159c120814f1246) (w 0x137c3ec869b0d46 0x21bc2a587b90a8e 0x53e3dc886f153e 0x251c12d83f50361)) (q (w 0x1ca449c875114d6 0x159c491832106b6 0x152c54f869b0d46 0x6c62a384dd09be) (w 0x6c442c83f3056d 0x6c62a384df153e 0xfb453581a5166d 0x129c25186a5083a))) (q (q (w 0x1aac2b385530aa2 0x151c26f84c5153e 0x1f640a781b10d4e 0xb720d8c7b910de) (w 0x1d44535846901d6 0x53c0d889230e52 0x152c3ec869b0d46 0x1ee4437854709be)) (q (w 0x206c11c8b60829f 0xac400286a70d06 0x68c0d2864512c2 0x10741748a6b0626) (w 0x129c2518a490d4a 0x13740a7866906e6 0x151c2a586ab09be 0x1ee42b38557153e))))) (q (q (q (q (w 0x1a6c351886f0a66 0x53e3ec85790c4a 0xfc417d87df0d55 0xa7430380e504fe) (w 0x80407287f710de 0xa7441385170c0e 0x10745358215041e 0x15442518a4910e2)) (q (w 0x1a8c43787b90ace 0x3960a7827f0fb2 0x83c41387290a2d 0x2cf41da41b1842a) (w 0x61c26e80050a36 0x159c20e84a51366 0x1a6c351886f0f72 0x291435341e78fb2))) (q (q (w 0xd6c355850303ca 0x131426e84d112aa 0x21bc3dc85530aa2 0x8e63ec869b0d46) (w 0x151439482490a2d 0x1a6c0d882190472 0x6b40d3815b0d46 0x1ee435282990d06)) (q (w 0xf8211cc86f029e 0x1794096869f074a 0xf0c394851704b2 0xd1c34d86a30a8a) (w 0x53c14f86070f72 0x4b611c866910de 0x140c0b48a2d0d4d 0x25541ad86ab1372)))) (q (q (q (w 0x4b426e84d10a1a 0x1a9420682390cd2 0x69c0d68299094a 0x1f642b385550aa6) (w 0x1a8c34d814f0362 0x29aa096c7b910de 0x1ee40d8812d03ce 0x53c34d86a310de)) (q (w 0x8b405d8be4825b 0x209c34180e50cd2 0xa5410a820f0412 0x128c438841d14d6) (w 0x159c3ec814f025a 0x3962be886f0f72 0x2aa2096c3c30775 0xc1c1dd836d06e2))) (q (q (w 0xf0c1ed869f0d3a 0x154410782070a92 0x3943ec84590d4e 0x53e5bf857d10de) (w 0x25744f2829d0189 0x1a7c5f282e90a92 0x14544ab841b07e2 0x1ee45bf814f0a2e)) (q (w 0x116434d84650802 0x15f443780e50fb2 0xba41c187fc818b 0x21f433487d70162) (w 0x134411a818704ae 0x159c2ab855316c6 0x107434d84650802 0x21bc23380c514d6)))))))) (q (q (q (q (q (q (w 0x1ee43ec857d01ca 0x1aac1d2894e829f 0x1a720a7c57d029e 0x1a7c0a789af07b6) (w 0x255c105414f8afa 0x6c40a785e48363 0x119434d80c514d6 0x10043ec857d08ce)) (q (w 0x3163dc886f01ca 0x145c072c20f0a91 0x6cc045414f89be 0xc6c18741b1835a) (w 0x826062856883cf 0x822105c57d14d5 0x19a210ac7d90916 0x15f435286ab1036))) (q (q (w 0x57c0b1820a8473 0x15f434d424182ca 0xade2be86a484b7 0x82a17dc57d0d4d) (w 0xdce4378871041e 0x152c41388710415 0x15f435543bb90de 0x8542be869c87c3)) (q (w 0x245452783e087eb 0xfd43dc839d10de 0x95c3a643f994a6 0x12f410380a10416) (w 0x10663dc886f0f66 0x1f6415b8a9b07f1 0x154421442098412 0x19a21fcc3ed0aaa)))) (q (q (q (w 0x1cda214c5e50162 0xa143ef446993a2 0x140e14d8bb6850b 0xc3a2a9c37114a5) (w 0x2a6c2b445b1801e 0x3141f084d1097a 0x154c3dc80c590de 0xdea2a9c36d0fb2)) (q (w 0xac411a82390e8a 0x8243da85570a36 0xdda11cc86f0f72 0x1ee410487b5070a) (w 0x8e43bf460790de 0x151426e837b0ec2 0x1ee410487b50912 0xd4a11cc60710de))) (q (q (w 0x152c26e81ad12aa 0x129443782090a8a 0x1f6430382390946 0x8e612d82410f72) (w 0x21b42a284dd06ed 0xdca1a9c7b910de 0x1e8454f8a4d1536 0xe14174832106ee)) (q (w 0x8e420d841d06a6 0x1ee43ec820910de 0x1e8211cc25b0482 0x1ee4104886f0832) (w 0xd4c48d83e086a7 0xfc426e838512ba 0x1074174820b056e 0x21bc2aa85510836))))) (q (q (q (q (w 0x1ee412d82410fb2 0xf82120c2fb060e 0x1ee410487b507f2 0xbec12082b710de) (w 0x1134233846508b2 0x8e63ec886f0472 0xc6418d88590775 0x21bc24484410b42)) (q (w 0x2afa10ac7b9042a 0x82c17681ad1296 0x15542a5882714a6 0x85417d83ed10de) (w 0x31415b84ad07e6 0x82e3ec87b90472 0xd1c120c32f14a5 0x85417d82b70416))) (q (q (w 0x8e406284ad07e6 0xada105c7d90f72 0xfcc10a82fb0482 0x1ee411c80c5095a) (w 0x25b425542418fb2 0x82c20e8241068e 0x4b43ec87b90412 0x154410a82fb060e)) (q (w 0x31425683f30aa6 0x4b63ec87b90472 0x113422c893105f5 0x8e406282b7025a) (w 0x21bc2aa85510f72 0x12243a340c58fb2 0x5c00c412d8d86 0x26b425542098026)))) (q (q (q (w 0x31606283f48417 0x15920e4c0f30391 0x3142b2421589ee 0x9062018bc88473) (w 0x248a12dc0c507c9 0xac215bc4590e8e 0xc6457342fb8f56 0x2e7c343432f8882)) (q (w 0x4ac4c7827f0532 0x96415385eb0c16 0x144c28b841b046a 0x1a4c5a984670d66) (w 0x2ef432942a78ea2 0x194c09985c886a7 0xdce35984891202 0x82c0f0850d0fc5))) (q (q (w 0x17240ea89550962 0xdcc36d83ed0266 0x194c233854b0dae 0xd4c5da86870532) (w 0x137426887970dbe 0x2d4c36c82a7098a 0x4ce35987510d26 0x4cc5fd819916c9)) (q (w 0x1b7c3cb8bb50d0e 0xa9c26883f306a6 0x4ce3a8869316a6 0x2d9432281a70a95) (w 0xea44c0420b88ce 0x119c358854b0786 0x91431682470b06 0x1a4c5a981a30daa)))))) (q (q (q (q (q (w 0x1acc17483130ea2 0x146c20d86d709ba 0x1a741538133046a 0x1a1a099caeb018a) (w 0x101c09982991742 0xa9c26883530f2e 0x1a4c5a980c50d3a 0x1f8a099caeb0ea2)) (q (w 0x82c36d83ed0fda 0x146c20d82e9080e 0x1acc09985eb04b2 0x1a4c5a986d90dae) (w 0xfcc26e84c50ea2 0xa9c26886df0f2e 0x4ce57580c50d3a 0x1a7433782ad0ac9))) (q (q (w 0x31457581330e1e 0x263c14c81fa8347 0x12fc41e8b890142 0x1e842688357097a) (w 0x68a105caeb0266 0x101a0d1caeb06a6 0xa643e5424594a2 0x1e8454f853b165e)) (q (w 0x116412283f312de 0x4ce0d18aeb0266 0x4cc1f8820b17f5 0x1c320d1caeb0346) (w 0x122c253420b8a46 0x4c41f2424586c6 0x20dc2e38778848f 0x1a7a153c0050ff2)))) (q (q (q (w 0xa9c2f643538262 0x1a7c1a9860d026e 0x4e434f43538076 0x2f1a1a9c3530b96) (w 0xf243794357961a 0xdce1e1810b0536 0xd3c1b9835304b5 0x1de4039803d0da6)) (q (w 0x48409185cb0172 0x4ec1ab879f054e 0xa9c075803a854f 0x143c1088260854f) (w 0x9a603d826886af 0x26da1b9c0a5020d 0x5840ed4377841e 0x25f42f6437b82ba))) (q (q (w 0x1bcc281860c8753 0xeee1e183c90796 0xed21f0c35907c9 0xeac28d43f5800a) (w 0x255c5f243ab8a26 0x1f1c2b243f98f42 0x18241dd86f08833 0x1a7c1a9823d129a)) (q (w 0xf6c36980050bda 0x1e0a1ddc671178e 0x11ec54e85790f8e 0xeee1dd86ef0caa) (w 0x48a1d4c3530751 0x29bc09f87f90c66 0x15e41a989d4897f 0x183425f85cb06b2))))) (q (q (q (w 0x195433883a9054e 0x1a7c5e383bb00c2 0x1a7c0e68824854f 0xa9e15386550ce2) (w 0xea623d88890d3d 0x1a7a153c2a70dd1 0x7643e643bb857a 0x1e2c47f892312aa)) (q (w 0xd4c35b879909be 0x1a7c0628a9d0dce 0x11642a3854b0722 0x1e6414a82a70dda) (w 0x8fc4434503978e 0x154e22b85ca8a1b 0x1bba2aaca770b95 0x27822c1c5650a52))) (w 0x12142c1460780e2 0x195454e87c70dd2 0xb07 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1826969),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(13,1004403330808021039),(17,1094503916161794094),(18,68915671629080378624761991),(22,36876591447820373215338546),(23,1139540461855793340),(26,7822338328240803946633),(28,435805674616520401644369838214),(29,1523798),(32,918845935957803149),(36,128654404575387),(38,8781713157805590397100),(43,133055806062625),(46,1139514620849135674),(47,12483223610),(50,10469744704),(51,1135043455740772441),(53,9150666046528579223680),(60,524351),(62,544756790596415182150296567953),(67,9150512881256066572303),(70,102262836715584),(71,138554170097787),(72,1982583),(75,9150584960291521429625),(83,76472675473257231524511897),(84,113260167282721),(86,5111761478491907553588130760482848),(89,68915671624569631903293594),(91,10470162465),(97,100065759912075),(98,129),(99,292768064666533936),(102,292766964349526048),(111,56825306493165181198278796),(112,5111711970866114490478215791067284),(114,1139544860908789941),(118,73450914385105060206190726),(119,1080963973643624487),(122,102265051635847),(124,1026919682966642856),(130,74962330040117523775365185),(135,599225243416750193356694863919),(136,1049464069583937707),(150,132506990436458),(151,842273747041968275),(153,9335174030111171870798),(162,355820107844632593),(163,5111783787106347393113879137878188),(164,842273745699758214),(165,9150458859502760444038),(166,873792345753075846),(167,1139547609688113333),(168,124804368777350),(169,122105197422654854925770786),(170,873791246241448070),(171,873793445264703622),(172,132507124932816),(179,1026919682631073959),(181,8965959893568810270859),(183,4464621029226359300121),(185,11275657350),(186,138554707361915),(188,136355146326136),(189,589330491467565092710152233102),(190,297137347494716231541116469282),(193,12483256384),(197,9150584960292863656064),(198,76473745663674068514472104),(206,102266125508746),(207,128654404575370),(208,128655344099466),(209,1139547611097399374),(216,7674696810111240904840),(221,8965959893570420883595),(224,55314481242003827188949024),(226,9003105606937009922230),(227,927843786075037774),(228,9335079424828693086347),(229,8928778137106114813999),(231,9335151500564874297500),(232,4722659247084745785361),(233,9664602161),(238,16107577488),(239,35667370430758769427669039),(243,121509860958346),(244,68727396483134),(246,76473745663680117640462504),(252,1099011915446182035),(253,837769598330101906),(254,594254744909147909535912288288),(255,7600707133345364443183),(256,1026942225639629000),(258,174245177351918909838624457204208132227138),(260,107212048482320),(261,16912441446),(266,4722915982504236867646),(267,119303186161693),(270,15704481894),(273,12416393279),(276,9335137998015013822650),(279,12483240025),(284,67078129041470),(285,626468389197028833307495841926),(288,76473745672688416541237442),(290,1085497266461343889),(291,576511335207542813),(292,1004404433944477864),(294,15235530959),(295,1121529912375025817),(301,6174670880),(307,138544371204128),(308,37887399680271670017446015595208384655),(309,76171514204273408931684519),(320,9335174031211085889705),(322,4243043903368260198426),(325,123617277192009961460531234),(327,76169226524246856866955418),(328,4722911483302723117112),(329,1094500065857601704),(338,138551150198940),(339,12214739030),(340,4464643538427194843158),(341,516155),(344,507950),(345,4243233078744013488178),(347,626470506440742850863264497852),(348,6973445756352400326703),(356,13423403142),(362,8929061902373466046632),(364,1094498966950027442),(366,14832705692),(373,1053922586415644783),(375,14942313105852063088706),(377,8781650092016033448070),(381,1490990),(382,128103306305670),(386,113810192146567),(390,128656686547147),(391,113263389532298),(392,128656552321162),(394,4501500997777259741239),(395,131953878589552),(403,133605830647955),(405,103366643605651),(407,8781713157805590585550),(408,76473745663672969271255192),(410,495454788185014286),(412,114912589373578),(414,936862535504150670),(415,1076488417939357864),(425,704545),(426,16617155297192223428673112734328700945),(427,1103501218134016168),(429,8892357580805304344770),(430,8412670175645416308881),(431,1121528814205788361),(432,2515288693821595256373964144181282),(436,138548666663001),(439,247614305056154502556540813318),(441,66496823744058005826723980),(442,68727664689226),(443,136904768463029),(444,14228807826),(445,16107610289),(446,563012083009323025),(447,8966194082950402990227),(448,9335137998015013798060),(451,72544330876517609090138280),(452,16912957563),(461,4169459600052776476686),(468,549504033309245487),(469,9187523502580377649304),(473,57126467636042162480873497),(476,133605495578802),(477,4722753826526486462496),(478,73448811159008440918442010),(479,58830046748698),(480,1139543762806857898),(483,70374046408736),(486,4722929499901061374029),(488,16107044927),(495,132506050838651),(496,576522880884670481),(500,517961790131511322),(503,138554706968699),(504,1917155),(505,1982691),(506,122610110857416),(507,1089941486756020286),(508,5132066197616877877689981605527736),(509,8191178613780848468113),(515,133054732394574),(516,4058752127206894788655),(517,35667554925223303646330918),(520,16644874359),(521,806210858115325990),(522,10201727009),(523,9335169527061702738093),(524,819725509113790526),(529,131957033337000),(530,74962293209714411527602344),(532,819738700904136727),(533,1121496924475957398),(534,16912449655),(535,83572547919905),(537,16175161566),(543,1085498367919128681),(549,1071985919098724522),(551,9335052407079487930525),(552,58639839069354975732777094),(553,15704449130),(554,1094477526137757846),(555,4464404830053214715921),(558,9335174031757284933784),(561,83569729544279),(564,136351656902713),(566,1139543211641364653),(567,16241868923),(568,1135039063399170220),(570,131957100494959),(585,62871558931738411075223692),(586,1094477526137757864),(587,133605830877331),(590,10201063448),(592,684617517473726496),(599,41874617117732847225589548075828985990),(603,113809990828177),(607,8191196625979730673750),(611,102264782938136),(612,131951596798041),(613,128653061865561),(614,465519862336850895076083253388),(615,14228807835),(621,67102983740807103183405190),(624,9150688575525389566132),(625,999899733127544985),(626,9298262511619103187123),(627,102814740168737),(639,1080966725309087856),(641,76473339799250360581029974),(643,545000433883217976),(644,133603750527158),(646,4464404833902378016800),(655,100065759649816),(659,517972787932512298),(663,576525630670594095),(667,544971293200973849),(669,139104060121269),(672,1103503417425625244),(678,837749804301860987),(681,43525794005537793774051360),(682,5313238804563961176096),(687,7986667584),(693,4464643554371321733145),(694,563012083009683516),(695,8389558332),(696,4612230989720387510304),(697,9150670558927856730280),(703,3800470679781707800623),(704,999912927468429451),(705,133053121822806),(706,1090000867967975594),(707,133051108515864),(708,80273610948654),(709,1094478076094898346),(710,80273610948710),(711,1089951383434608754),(712,999887088542490771),(713,76171477315281164759933111),(714,1121496924475826326),(715,16107102320),(716,136355885326525),(717,1080944184179867760),(718,35667370430758769427931215),(719,15052993570294320398402),(720,76473450493254742402777292),(721,563008782595481629),(722,1026919682631098536),(723,103366643761309),(724,4169256928722756689952),(725,102266796204086),(726,1116972981198831736),(727,133046812917782),(728,113263389532307),(729,131951865233501),(730,4464643547774184857655),(731,1053922586415644778),(733,85771571404816),(734,544971292731129894),(739,999901931882307729),(750,67101175950878481436426264),(753,76473708765689471985008826),(764,1089993713021100065),(767,8389328928),(771,1071971074416623761),(772,544997684231471129),(781,10469957660),(783,8670987650768647307402),(784,819735405792378934),(785,837749804301860922),(787,80273610948672),(789,47833453879321),(791,927821796849270862),(792,1080925489059192903),(795,134156727894228),(798,1026919683100868776),(800,576525630872313918),(802,1085496717645291693),(803,1135006073687965820),(811,98967590600767),(825,8965959893569615552647),(828,128655075237994),(836,102264782659642),(839,116010826260627),(844,136351925100664),(848,74054823978158554413744268),(861,819738705199775887),(882,80273610948671),(900,139102986346675),(904,16242262139),(911,15705161839),(913,62127709175878),(914,16107815023),(915,13825007680),(916,1026942225639678146),(917,101167352135815),(918,1966191),(919,4722659247634904252433),(920,35667370426252419142180911),(921,102264782405665),(922,508963388580814862),(924,102816753819818),(925,113259361976353),(926,131951059845201),(927,128653061865505),(928,100617260703894),(929,3947959051882494025745),(932,1026940026280878283),(933,1080949679992578107),(935,1523775),(936,1121528812863414441),(937,16108044399),(938,2031735),(939,136351656632407),(940,16644489335),(941,130304678666394),(942,9150584960291521429568),(943,576527278596030496),(945,299615645720110159724353552416),(946,8965991420966902775942),(947,34156212980577554080808998),(948,1121530463741739208),(949,113809252540462),(950,131953610121328),(951,1139543212648366288),(952,1139547611231568050),(953,9335137999664885547210),(954,819734305005428752),(955,75264229273503114548084790),(957,85772108693537),(958,954862089062776981),(960,1134987379708313724),(962,1117025762320244814),(963,16980418780),(964,12214788160),(965,136351656362041),(966,136351656386614),(967,9187573042176412975271),(968,136355548946544),(969,999912929280393355),(970,133606032556210),(972,98967590600790),(973,16980418748),(974,79171682836513),(975,999901932352118931),(976,1139547611231617208),(977,16309330098),(978,138554572234864),(979,80273946034240),(980,78624410157102),(981,1491007),(982,136355683164224),(983,16241320000),(984,1818735),(985,1139547611231699122),(986,1139547611231748312),(987,9335137991416534663313),(989,15704998011),(990,16107724911),(991,133047752777811),(992,1135007169977966695),(993,113257147269167),(994,13825335360),(995,1491063),(996,1103501219409182857),(997,113262180917326),(998,1139543212648112304),(999,103916131229846),(1000,16644980855),(1001,16711983288),(1002,842274297670213779),(1003,1085498366644265136),(1005,1071985917487980717),(1006,35666521691354353029660697),(1008,1094477526070378630),(1009,101167352135848),(1010,4888650045273050160951217225130016),(1011,13356040359),(1012,601705961633848889066965409930),(1013,38690238463189494776291420),(1015,999899733328797831),(1016,102816753819802),(1017,33249407921889691792883726),(1018,4868288383325416359378038106554430),(1020,122056059527303),(1021,71939277558301695017074823),(1023,6973445756352803045408),(1024,6530723898583773806624),(1025,4722875425365692899360),(1026,117112015798416),(1027,1117021362931564587),(1028,113810192121995),(1029,76473450479740094625972418),(1030,33249260347934903093248014),(1031,73450877491616360816525446),(1032,508942495712141337),(1033,72846562344923268971364496),(1034,8855364996969582411823),(1035,544971292731113504),(1036,974903),(1038,5131994360520091781268433927602208),(1039,1139543212648267957),(1040,5276264235128024588330),(1041,9335151513212546416811),(1042,463901001410535438),(1044,6604465837232668205094),(1045,6973445756352802979872),(1046,8191286699622149587094),(1047,131955220938833),(1048,102815948316811),(1049,1597526),(1050,1053945129088532618),(1051,122056327962763),(1052,131951059542065),(1053,131951059410991),(1054,1139547609419391129),(1055,58830449401898),(1056,74962034468860235822776382),(1057,8412710712439907877058),(1058,8191291231262544814215),(1059,74962293218737005824442568),(1060,62128312811537),(1061,851282596235452572),(1062,136351858401432),(1063,9298280542513307254996),(1064,4464621008332886638617),(1065,128653330300961),(1066,128653062004760),(1067,9335174031211018723497),(1069,16376553667),(1070,100617260548230),(1071,644071377401937999),(1072,601702334265841999153923293240),(1073,6493974569610130841736),(1074,1094477526070509718),(1075,1094477526070542490),(1076,576529477082021905),(1077,139104060383445),(1078,1139547611231781084),(1080,9335137999663073304749),(1081,50583440990240),(1082,133605831188693),(1083,553978492321464352),(1085,553993337540182041),(1086,136905573990569),(1087,16241320023),(1088,1094498968359362743),(1089,544992735355478071),(1090,563012083009781840),(1093,562985691509030944),(1094,16913350779),(1095,563012083009732687),(1096,999901932150767761),(1097,531472589483597849),(1098,4722915986900672561199),(1099,8596646656944328073263),(1100,549504033309073455),(1101,1099011914909311159),(1102,62129655578703),(1103,4722915982503162921015),(1104,139104597278893),(1105,4722915986902283313214),(1106,129205167079563),(1107,680108420825276486),(1109,4464643538427195088921),(1110,15772401871),(1111,1139547611030290645),(1112,8117288054694178070667),(1113,481918149437308975),(1114,4353827965996921970713),(1115,1523758),(1116,616549754653358691810852618290),(1117,8633778858413798391840),(1118,4353895520541424082966),(1119,68727060914236),(1120,76473487382232690238382194),(1123,8892402627796627038377),(1124,999912927065718923),(1125,4464503913093844484121),(1126,508966136822898735),(1128,576525630670757950),(1129,1121529913046130869),(1130,130307900334302),(1131,133606367707282),(1132,122056126611489),(1133,4353895520541424107599),(1134,71939277558301698171396231),(1135,5132066196407620016681475903127746),(1136,1121530462130856089),(1137,9335174016363987919017),(1138,8929070894726830407803),(1139,103366643826845),(1140,1121530463741477031),(1141,76171514204273408931692711),(1142,3837386685927263756335),(1143,4464621008333423632416),(1144,38688024583653881836445721),(1145,1121529911972389045),(1147,124806851911818),(1149,128654404575375),(1151,4888650045273050192476414616731680),(1152,75264524673627466696597649),(1153,4722911475606074622008),(1154,133603012305043),(1155,16175055055),(1156,5503410205),(1157,100615448510510),(1158,1139544860908806301),(1160,549504033309188158),(1162,517970587902730319),(1163,72846562277375322143342768),(1166,131955220668463),(1167,873798944500670602),(1168,136903694680181),(1169,76473265980763713637466300),(1170,8781713157805590683853),(1171,1139544311555645621),(1172,1067478468093370536),(1173,999900284628238483),(1175,909391),(1177,9335079443521531822237),(1178,16040960227),(1179,9334903784443359854638),(1180,1085498367919333552),(1181,824258249557745814),(1182,576522880616620064),(1184,14563647520),(1185,9298262516566905512115),(1186,16912711773),(1188,1094477526137757862),(1190,62128581632032),(1191,63227824889926),(1192,8929061901821495361679),(1193,9150404794861318774800),(1194,8892357580805304238225),(1195,9187505488733100589209),(1196,8781708649256550088842),(1197,1139539913106481325),(1198,1139547609687875765),(1199,5132046387855612792625309716643985),(1200,8929070911221921120426),(1202,1121529912375042229),(1203,102264246067216),(1205,1121523865061089449),(1208,73148720008358026915692682),(1209,113811735707783),(1210,1094478076094898330),(1211,139101979648157),(1212,4169428079254035374094),(1213,576509136184287257),(1214,4169256924873861890073),(1215,8966176069101918019757),(1216,50583440990233),(1217,8892393620597372199057),(1218,131957100626126),(1219,9335124487216131694765),(1220,85768752554011),(1221,1121529911972421813),(1222,76473745663678468708729019),(1223,1139544862318100653),(1224,7158178974346951868550),(1225,138552290541679),(1226,47834259185689),(1227,1094477526137757831),(1231,1071970524056518795),(1232,851282596369686674),(1233,12483256422),(1234,63227824889878),(1235,8191075030989150511246),(1237,999899733328871571),(1240,1080966173405634672),(1241,626472924513747514806054297794),(1242,9298280542513306992820),(1245,999899733328863374),(1246,50583440973856),(1247,5973065753),(1248,128655075270710),(1249,68725382848544),(1251,819741454247182390),(1252,136355548889177),(1253,1116994970424639603),(1255,6715317473095985897526),(1256,1116992773347090489),(1261,837769594638655542),(1263,819754099772031030),(1264,1071971074416623758),(1265,1695855),(1266,133605831155925),(1268,562985691509022737),(1269,14564352146),(1271,1071971074416656526),(1272,1925327),(1273,1139544860908757149),(1274,113261912383542),(1275,12214722614),(1276,842273196279382070),(1278,1094478076094660755),(1282,8633923006042299793563),(1286,1103514961828012178),(1287,8191228170421394473114),(1292,549707644280561925062374015110),(1294,1094503364862296219),(1296,1139544860371943580),(1297,15369437304),(1299,8596714223584733315110),(1303,8892272009661457465512),(1307,100615448510550),(1309,873799495061913738),(1310,16913416315),(1312,15637995654),(1315,9335174031210079281335),(1316,9187564047075276095689),(1317,1139543212648366256),(1318,1139547611231699156),(1320,9335174031210683580598),(1322,62128313196576),(1323,1085496717980573866),(1325,8338874180050453184558),(1326,1089970077414260850),(1329,103366643761291),(1330,5030488235405966308936566201245728),(1332,9335169527061367193780),(1333,98967590600768),(1334,133605830836370),(1335,999901931882307726),(1337,7449731134),(1339,576511335140163601),(1340,517964538910720026),(1341,8854982147564640862233),(1342,102814740168768),(1343,102816283992218),(1344,4464621031976145002543),(1345,14832787602),(1349,85772107890721),(1355,1139513522210095274),(1357,16175194339),(1358,12214517823),(1359,1139547611231781052),(1361,1085496717980688557),(1363,531472589483352086),(1366,4722875446807511826479),(1368,6309281904905026920462),(1369,16443531443),(1370,65289410570967669760229521),(1371,292768064398032928),(1372,1139544862318485692),(1377,7158165463545855164550),(1378,16644243545),(1379,113259898937422),(1381,1053925882802675799),(1382,1089954680358510679),(1383,66526359715872),(1384,127555698098265),(1385,16711983256),(1386,1080977172481056822),(1387,508963937866612783),(1391,84122774093878),(1392,4888650045273050160951217225138208),(1393,14564303000),(1394,508942495779250208),(1397,1974479),(1400,114912791191690),(1401,15973228695),(1404,132507124932784),(1405,1135020364117237831),(1406,101167351849095),(1407,999899733328896147),(1410,85766202204185),(1413,134156727894237),(1414,999899733328871577),(1418,1116991675178483832),(1421,4501501009324950544426),(1423,1053945679448522924),(1424,1139543211641249949),(1427,1094472575784927366),(1429,1094477526137757873),(1430,76171477310752275358351477),(1431,124806650757288),(1432,8412557571359201657000),(1438,136903225057464),(1442,1121521114201645228),(1443,1139513522210095258),(1445,810742502202212376),(1447,1053941280395296874),(1448,531488535422361650),(1449,927840490828922958),(1450,704575),(1451,927841584031326247),(1454,15704383535),(1457,1139547611231748280),(1458,1139543212648317098),(1460,128655343706227),(1462,75264672261105151724953776),(1463,549505682912428094),(1464,702641815480746077),(1467,98967590600806),(1468,1116992771199459367),(1469,299617156619161784526542594073),(1472,4722915986902283173935),(1473,16711983320),(1474,128656685785135),(1475,131953811923116),(1477,1099011913835569335),(1478,463918595744325646),(1481,8191228170421394473117),(1482,828762947891437703),(1483,113812004118673),(1484,999887088743817363),(1488,576527830432464955),(1489,7600635086198767337519),(1492,4464404833902042415136),(1493,292768064666468384),(1495,70376663924795),(1499,1139547611231649980),(1502,13825335343),(1503,4612194960923368480800),(1506,596758433233548811791408177292),(1507,12483739734),(1511,1139544311153205436),(1512,1085497268340654256),(1513,1139543212648169648),(1515,292766965087731744),(1516,12214788183),(1519,4538191809097368862745),(1520,8965959894120512241802),(1521,626472924476817976968210743453),(1522,1121530462466408600),(1529,8892357563211104788625),(1536,76472675437228434505547921),(1543,576523981604708414),(1544,1139536614034866332),(1546,128656685883470),(1548,1089984365427613742),(1551,1090001967546982602),(1554,8670987650767372263578),(1560,1135007167561515040),(1569,9335147005211651268781),(1571,9335174031210683146397),(1576,623997043402050974995499638963)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577738 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ce43f884590091 0x3142c140498a76 0x11fc2968b1a8b07 0x18361a987fe8c17) (w 0x1adc47f89550aa5 0x12a22a9c6e706a6 0xafc2e581c312aa 0x1194174841f08ae)) (q (w 0x135c378878b0aa6 0x19c41a986b709a2 0x160c15386ed0dce 0x195434f8a9d018a) (w 0x1bac2408640857f 0x183432a854708b2 0x1bb40628a9d0d3e 0x1e2a20fc7c7054e))) (q (q (w 0x107c140c2350502 0xa9c3768799057e 0x28145a342bf8b06 0x5740f882950a06) (w 0xafe5e38583057e 0x160c15382810dd9 0x19c44148b1e8503 0x1ffc54e8bc70f8e)) (q (w 0x249c0b687990502 0xafc2448a9b0dd2 0x1bb433883530caa 0x3145e38583054e) (w 0xde2140c69f153a 0x20a413b84c3064e 0x154c54d86e902da 0x135c32a86f10f16)))) (q (q (q (w 0xa64233898f153e 0x1bb43e386710502 0x3145e38583054e 0x133a140c69f153a) (w 0x1f1c0f442a7870a 0x121415a82810de6 0xb6458f42818ce2 0x7c40b084891536)) (q (w 0x195414086e8857f 0xb6629486aa8503 0xc9e1cf83a10b3d 0x149a1bcc0c507cd) (w 0x271c0904307860e 0xdbe1b78396883f 0x133e34a823f0d05 0x19f435588ef0e39))) (q (q (w 0x56c23385728a07 0x4ce40581328a4f 0x1dba0a0c1411569 0x18aa2a9cbd30312) (w 0x2334158457385da 0x1c5a2c1c44d0aba 0x1c4422c85830a52 0x2b34377458385b2)) (q (w 0x1c5c50788490276 0x14a436480570ba6 0x1c4422c8407096e 0x160c23780eb0536) (w 0x95c0b88230896f 0x160e0a68a0d123e 0xd7c03088390379 0x241958a19024e))))) (q (q (q (q (w 0x64c2ad89330b06 0x152c270855d0562 0x1c440cc820d0b4a 0x4f420182d904f2) (w 0xa6c0758277096e 0x5c47241bd88de 0x6f42a3432b801a 0x3ac25b832b141e)) (q (w 0x101a0dec46f0536 0xd643b1432b915a 0x156c2ae85d30272 0x161c262856a86bf) (w 0x4140028549158a 0x257438b871d06be 0x11bc2ac8295103e 0xac40e58711147a))) (q (q (w 0x2b3449e435f8aba 0x142fc86ef080e 0xcaa25bc55107b6 0x6f430a83cb129a) (w 0x1c4451e84b700ae 0xcae388846f0336 0x1854123c3cb048d 0x154c2a583470536)) (q (w 0x1694195871708b2 0x28f423785510332 0xcae1af86ff0e22 0x154c30a8347048d) (w 0x256c2a58a5d0536 0x28f4237855108b2 0x27c420342478e22 0x1c5c38884b7869a)))) (q (q (q (w 0x169a123c35f048e 0x91c1f2435f8536 0xd7c30a83cb0262 0x28f423785510656) (w 0x72c330424785b2 0x15441f241cb85b2 0xd02195c2470786 0xcac1a383db1042)) (q (w 0x10d438b88cd080e 0x156c22684590876 0xac40e58711147a 0x1c42195c1930aba) (w 0x79c60f434193e2 0x11bc388819b0682 0xd821a0c2470656 0xf64144828d0626))) (q (q (w 0x23340de82bd0c2a 0x12242468717080e 0x151c1c883410ace 0x109c51e85230aa2) (w 0x72c12386fd0c7e 0x11bc0cd855d0562 0x6f619581770e22 0xa262ae85511055)) (q (w 0xd1c5e984b70e2d 0x15441f28a3d0e22 0xada189c2470786 0xade2448bd30f9a) (w 0x8fc0a6872b0cf9 0x9dc38e88ff01e2 0x84410684df12aa 0x151c0ec85a50722)))))) (q (q (q (q (q (w 0x1bfc2ae8551037a 0xb6418982470d92 0x66c51e84590912 0x72c144846f0e22) (w 0x28f438883c105b2 0x174c53b813283b3 0xa640ea84170c8a 0x28f4237855103b2)) (q (w 0xf0c36486ff0e22 0xf620ecc313048e 0x16141c8831b06be 0xa640cc84610a8e) (w 0x91c3888a3d08de 0x25840798a3a8513 0x1b2423781bd04f2 0x76c0bf8b8706f6))) (q (q (w 0xc4c16c81d90512 0x21cc1ce851c837b 0x11bc0de829b0a82 0x2e1c12383c3147a) (w 0x76414481db0312 0x4120dec31305b2 0x140c13f8a691182 0xdec0ee81bd057a)) (q (w 0x154415881d90e2e 0xc4c0e58a3d0aba 0x17e416c410585b2 0x210a02bc10500ae) (w 0x36e06b80db0602 0x239a082c0470671 0x14a402b41bd8536 0x72e0cd8a6280af)))) (q (q (q (w 0x1f20ecc40f0811 0x1ca448b407d80fe 0xb7c17f8c5080ff 0x7ac0fa89b50846) (w 0x11f422c812c83b7 0x91e2c687bd05d6 0x13cc1b888b91349 0x163c11280af03c2)) (q (w 0x15c51b81f503e6 0x1cb42b2428983ea 0x1b6401686d2857b 0x24402b86df0db6) (w 0xb664a18be4805b 0x1592175c3a50b71 0xc7c020431390fe 0xa2606082888083))) (q (q (w 0x90624582410945 0xdc23283650955 0x64418080cf0f92 0x250c35084e4806f) (w 0xb641c7810c819f 0x2ec14b8055076a 0x18f420d828901e6 0x1f4c0fa89b5083a)) (q (w 0xc3216cc1eb044a 0x13c5f9808506c6 0xf8a027c1130286 0x44e06289450ef6) (w 0x44a186c48b133d 0x6b4027811390c6 0xbf407982e314c6 0x65c52b80070176))))) (q (q (q (q (w 0x26d420e863d0512 0x8940f583f30fa6 0x13e16c839d03ea 0xe6216cc2af00f1) (w 0x9e2195c8a30f7e 0x2ec1da804f0366 0xa240cb841b01e6 0x1f4c4da841d0c7a)) (q (w 0x13e0fa822503d6 0x6dc0918567094d 0x26fa01ec03d035e 0xa3a0d7c49d05b2) (w 0x18f4144819701e6 0x7ac3e989b5083a 0xda20dbc22503ea 0x9e413f81130a72))) (q (q (w 0x201401e8945036e 0xbf40798143061a 0x3140038a410176 0xa240cb8a5702ea) (w 0x1f4c4da841d0c7a 0x13140fa81eb07e6 0x894027851709ca 0xa5c02a80ce807b)) (q (w 0xe424f8af280ab 0x2fcc0348053010a 0x18f400380bb05fa 0xb642b2408583d6) (w 0x154042803c8227 0x107431e804f0a2e 0x1f4c0f581f5136a 0xf614480f3044a)))) (q (q (q (w 0xb419583530775 0x31402b85af05b2 0xfcc5b2804f8122 0x9e413f853f0482) (w 0x44a02ac39d015e 0x24402b85af16ba 0xdc0e180550336 0x1d440628515073a)) (q (w 0x3cc01e81c9083a 0x2bc0fa81e10fa6 0x4c0038227044a 0x31408940378512) (w 0x1560488057007b 0x24401b87530079 0x7d405780570b5e 0x22141ee87ea810b))) (q (q (w 0x20ec5564143818a 0xc2419e834706ba 0x724457842105d2 0x1cc009814306d2) (w 0x103426580c5073a 0x13241ff80071482 0x12cc1f687be80e7 0x146a0bacacd0962)) (q (w 0x248402b839d00e6 0xa2405d8225073a 0x1ce04281f5006e 0x21403989bf0bbd) (w 0x2b4402740738176 0xed2042c1c30312 0x14540c8838d0602 0xb8c46f41b78a36))))))) (q (q (q (q (q (q (w 0x90628583f517ca 0x1fd400d81cd0b65 0x15c2d7804f05b2 0xea2027c091018a) (w 0x13240d782b102ea 0x145c262804f0996 0x2140db84210482 0x24402b827f0536)) (q (w 0x20ec1a68aac809f 0xbf40c48081005a 0x6bc56882b1081a 0xb2042c0c50992) (w 0xb643fa85b31222 0xfc26680850b5e 0x15c009804f04f2 0xfe0038091018a))) (q (q (w 0x11d402b803d0b5d 0xfc0e4404f8122 0x1034262814306d2 0x132c2648ad10a2e) (w 0x46c08a804f073a 0x15c07980bb015e 0xa2401b8073130a 0x7cc0f58225044e)) (q (w 0x146201fc1e103ea 0x100c17383ff076a 0x2ec112803f05c2 0x314089865e807f) (w 0x1ce0d789a4809f 0x1984042c6550562 0x21fc1a988028227 0x72c13f80571132)))) (q (q (q (w 0xf2089c113018a 0x44c3d7864d08f6 0x1cb4027411380ae 0x15c08986ed10fe) (w 0xdc05781f5007e 0x2aa01bc2890176 0x42c28b80d3071e 0x7ac0f980cf021a)) (q (w 0x1c0298038807f 0x95c20e89b4809f 0x3cc1f98c2480a7 0x6bc54583e2819f) (w 0xf2069c0c50562 0xe2089c091170a 0x1c094842f00d2 0x34c0678112822b))) (q (q (w 0xf6c4188945000a 0x8c2067c1f500ae 0x18f412b805304d6 0x14e01b81eb03ea) (w 0x44e3e9825915a5 0x14e08980cf00a5 0x295c38f803d01a5 0xf6c1f981db0122)) (q (w 0x2cc4a2800500ae 0x33e0fa816302b6 0xaec01688d10e7d 0xb641f980910886) (w 0x33c11a80d30036 0x2cc13f8945000a 0x159c0f0875b04f2 0x7d41ed816302b6))))) (q (q (q (q (w 0x1c7c02a402d818a 0xfa4300405587b6 0xac433086550167 0x7d41f9861f00aa) (w 0x3ac07183db00a6 0x2344563402d805a 0x14e43f83e31596 0x1b4c37583070dd1)) (q (w 0xf6c16c80530dde 0xf8a02ac945018a 0x15415880cf835e 0x1564a28005018a) (w 0x1cfc43f82d911a1 0x15405483531516 0x15600280c507b6 0x14e02985550da5))) (q (q (w 0x2ac40284a703f9 0xf0c01f810d046a 0x159c00d82d900a6 0x4a406281f507b6) (w 0x7cc0f584cd027a 0x199443485be807f 0x4a409e803f0ca6 0x6640028055099a)) (q (w 0x9cc0d581a9034a 0x314016819304da 0x7d41ed81eb03e6 0xfe0f7893a805b) (w 0x14e047871f0ac9 0x1560c087f10b49 0x2ca069c2ad00f1 0xaac32580e301d6)))) (q (q (q (w 0xdc0c540b38caa 0x7cc3b581270182 0xf6c2ab80b304ee 0x194c33082ab0c96) (w 0x214057882c821b 0x88c3ea408587b6 0xf6c05d81270ed6 0x192c14d8661010a)) (q (w 0x194c08680b30556 0xf2c4de40858cc2 0xf6c09380bb035e 0x7d40de86010262) (w 0x2ce155864b00f2 0x1ea43b5890b0291 0x192c32980b300ea 0x162a059c0850556))) (q (q (w 0xfc449b848d02f6 0x2194116802902e2 0x29b448585890ed6 0x7d405980f301e2) (w 0xf6c155864b010a 0x93453640858ca6 0x29e2059c3db03ea 0x2cc3308665079e)) (q (w 0x38c07880eb0c02 0x2ce155864b0c92 0x1ce32a80af00e5 0x242c039816b0cc1) (w 0x1924155864b017e 0x10ac04b866280e7 0x1f3c13e81a7002a 0x1d43b5845103e6)))))) (q (q (q (q (q (w 0x155c03988c9024e 0x194432c82ab0c96 0x1daa00ac64907b6 0x23240938075095e) (w 0x2cc00a84e30176 0x194c32883db010a 0x34c155864b0c92 0x1ce2b2801585b2)) (q (w 0x2161a283190685 0x22ca059c4f70a5d 0x7b416a410d83c2 0x5cc3f388dc8287) (w 0x5d601b823082d7 0x15a454d849714d9 0x84339417b83ea 0x15459787948317))) (q (q (w 0x6040fa8867034e 0xb344404055841e 0x25d20d4c14d02a2 0x7d4116823300aa) (w 0x241bf87e080ab 0x162c0e682b8836f 0x22b421e86dd0d3a 0x31400a82b107e2)) (q (w 0x8b411a856902f6 0x6dc536417b83ea 0x5ee0bd856903ea 0x1b820ddc1f50375) (w 0x6ec0d441c990a2 0x3cc59341bb90ce 0x6dc0fa80c10376 0x1ca0bdc56902f6)))) (q (q (q (w 0x5d41154073818a 0x1d603a812682eb 0x22320dbc161163d 0x29b20dbc1b7052a) (w 0x1c441f88835001e 0x23c42fa41bb84e2 0x15742a8823504aa 0x4bc07985b68397)) (q (w 0x18440e58997045a 0xa6414d86a7169e 0x1c440dd8867111a 0x25d2097c27f036e) (w 0x4be388812f143a 0x141a0dbc4011251 0x14b409741bb8746 0xe641b68860825f))) (q (q (w 0x76e1e1881c8397 0x214a097c12f0f75 0x1eec0de81ed8a5a 0x134425e41f3911a) (w 0x89652d88b683fb 0x200a115c0e707f5 0x4f445842338af6 0x93609d8b988483)) (q (w 0x91a135c57907c1 0x31400d4247801a 0x9b623c839a8037 0x25a03ac3db00e9) (w 0x240a440978aea 0x9e615787668293 0x13a03fcaf900fd 0x564423404f82b6))))) (q (q (q (q (w 0xa263cd892282b3 0x2032147c55312bd 0x3143ae4297890a 0xae62768b6e855b) (w 0x12217ec4f71145 0xabc532404982c2 0x2b615780ac860f 0x91a157c5770ac9)) (q (w 0x13f404b42478026 0x9e623d8278812f 0x168214bc2b5052d 0x166426042b58912) (w 0xc3629686a68613 0xcae13a83198766 0x5e41d382430395 0x9c40cf81ab153e))) (q (q (w 0x2c438885590aa2 0x3cc42a812f1382 0x7cc2a8832b111a 0x215409789c10aba) (w 0x67c18c8276833f 0x15742a888551382 0x22ea0cfc1f3025e 0x72e0f985510a5a)) (q (w 0x32c06487a1060d 0xc340938123027e 0x9fc14c827111f6 0x22340f987110aa2) (w 0x142ae82b1025e 0xe8c0e540c9833e 0x2a7c0bc888d037a 0x2c7c0d5888d0e22)))) (q (q (q (w 0x235c38840c98192 0x1eec064827d01e2 0x32e29686c28193 0x67e14c8295165d) (w 0x32414041ab8a92 0x7d43dd40c9825e 0x6d45e2412f825e 0x18c4bc41cb8366)) (q (w 0x90e45986c283e7 0x1f8c0f082718d0a 0x1d0c36c4295916e 0x114c27b868d0b9a) (w 0x25541ad803b0aca 0x6c0478b5d052a 0x2acc269856914ae 0x69c13f8163018a))) (q (q (w 0x1d3c0da81ad094e 0x1f8c0b082d5116e 0x27941fa408f82b6 0x41c0258af0852b) (w 0x1d241c783e70252 0xa541f88447066e 0x12e1ce8347018a 0x41c3f48043009d)) (q (w 0xba44ab836b071e 0x58c39481b3035a 0x138c07487e8809f 0x13a083c129085e) (w 0x6d40d6824506ca 0x1a0c059869e809f 0x13c08386a70d4a 0x173a027c0c50252)))))))) (q (q (q (q (q (q (q (w 0x2ce459871513d2 0x2ce05989c30d2d 0x58c394804b0ad1 0x6b425381b3034e) (w 0x58416a82a5036a 0x106c047851702b6 0x1a1422282428097 0x22dc02582cf0596)) (q (w 0x1f8c0f081a704fe 0x15a2025c1b502b6 0x56c3f1804b005a 0x5cc57e8126805b) (w 0xb540ba803704de 0x12e0628052806f 0x114c27b88b30d19 0x1d3c45b803b0096))) (q (q (w 0x1f8c0f0827f092a 0xb4245848902b6 0x5840168567006e 0x99a016c15b0fc6) (w 0x9fc4aa804f0166 0xa940b182f9073a 0x12ac0f0827f04e2 0x12242b3851b071a)) (q (w 0x8940da81ad094a 0x145455984ad0976 0x26d424a82190fc6 0xb60ad8161005a) (w 0x21ac03f8a9b0c6d 0x13443d0886d10b6 0x584016829905aa 0xb60da81ad02b6)))) (q (q (q (w 0x25ea01bc4f70079 0xac432685df035e 0xaec250404b818a 0xdac00380390252) (w 0xb7c062832d15e2 0xe6082834705c6 0xda2027c3a50bfd 0x3141f383e50792)) (q (w 0x2bc2047c34700a7 0x10cc1ed801b022a 0x56c01c8133011e 0x8d40d9827f02c6) (w 0x12c16c82e305b6 0x111c0d68bd1068e 0x9640d381b50912 0x4442514039805a))) (q (q (w 0x112c22d832f094e 0x41629186808097 0x1592070c0e10211 0x1dd42e6410789de) (w 0x4563e0870c8223 0x2edc43681b50c79 0x133c33341338f66 0x12e02582b482e7)) (q (w 0x1a943568a7b0bc9 0x1b8452a8718834f 0x2edc0da886c8367 0x129c0c484a2836b) (w 0x7242f542258ace 0x113446641c98dba 0x82c0b681048487 0x82e26c89f2820b))))) (q (q (q (q (w 0x7b2137c16d0439 0x32c3dd81291726 0x22343dd81ed0536 0x7d413789c083db) (w 0x9be3dd80570192 0x1102138c13d0fdd 0x1e411c41e783ce 0x4d609a83e6852b)) (q (w 0x224a16ac6310db9 0x276c34042db8ab2 0xc66298868a860f 0xcae0ae842306ed) (w 0x13440c182170ed1 0xf0c298860500ae 0x216c18c893307be 0xea10bc05709a2))) (q (q (w 0x10dc1c387cb0b3a 0x94c52883eb0862 0x10341ef85590ab6 0x63402b87bb1346) (w 0xb7410b432f90fa 0x19dc05885f28673 0x6321a0c8db0732 0xb841d8883d04ba)) (q (w 0x2f8c19787b4868b 0x134442d821705c2 0x2a7c19c87bb08c2 0x2c445e432f80ae) (w 0x2d1419d85ab0f96 0xec31b8431086e 0xcbc1ce82f905ea 0x11844d18345098e)))) (q (q (q (w 0x2a7c19c8be30f76 0x15c268885b0ab2 0xbd610b82e105be 0x60c045842f10ed) (w 0x61c15080ff0206 0x8d413f8057031a 0xea07fc5430a76 0x6c43bd410390f6)) (q (w 0xaec2f2432f8252 0x3fc14f832f0206 0x15441d882f90602 0x85c17083c30aba) (w 0x40e17a823504fe 0x21f40c6829f05b9 0x15c268853b0206 0xbd42a1821705c2))) (q (q (w 0xb8617f87a08207 0x15c10b810316c6 0x1aa41a6869c8207 0x40e0818388842f) (w 0xbd623087db153d 0x1a3417683db0d0d 0xfd2197c1030076 0xe2441e838b0762)) (q (w 0xd3434843398206 0x2d1416d85aa8677 0x2c2c01d82db97ca 0x131c02b838909a2) (w 0xb6c26343398672 0xb6e02b8b0b0076 0xec449982a11441 0x63443e838b05b6)))))) (q (q (q (q (q (w 0x159c3dd82f50672 0xe24268868b0d0a 0xa8619780570206 0x22ba081c0050205) (w 0x1741ec825f0072 0x2f94107887d0526 0x311c07f403989a2 0x804394830107b2)) (q (w 0x40c5f280390716 0xc6c3dd8437153e 0xe242688b0b0542 0x14c402b86850d16) (w 0xac09f80d88073 0xbfc22c832a80bb 0x53c38483770192 0x1f2a07fcbb710da))) (q (q (w 0x268c20282ed07b6 0xcc41f585590ab6 0x21b422f8957081a 0x21f4288803b10b6) (w 0x1e1c0da80ff031a 0x15c1c484d10072 0x60c09b8bde8207 0x9fc100c4c70b56)) (q (w 0x21f422f8957176e 0x21b412b84d110b6 0x3fc0c6810316c6 0xe2401c8787036a) (w 0x131a081c7bb00ae 0x802150c183026e 0x255c5db827f04ae 0x21b43dd845f10fa)))) (q (q (q (w 0x1e1c02b84d110b6 0xcc2100c3890072 0x21f44ab820111aa 0x40c268885b0f0e) (w 0xe2443687bb08be 0xcaa081c03900ae 0x634107837705c2 0x1e1c3dd84590206)) (q (w 0xe240da886d176e 0x1c1a01cc0570072 0x1a62081c6dd171a 0xe543be42018072) (w 0x20fa084c10904ee 0x134443e42778326 0x392170c18d05b7 0x1427140e58422))) (q (q (w 0xc6e09c85d48603 0xb6c5c1820f0319 0x2f3a0c6cbb70f42 0x71428b432b87a6) (w 0xcbe4c08b04838b 0xce62ec81310bc9 0xce4197813700c9 0xd162428730865f)) (q (w 0x20940e188970951 0xccc35483470912 0x9b6176848704da 0x121c13683350d4d) (w 0x31410a426d85da 0xcb43e280790d3e 0x9b613685c4866b 0xd86357807903d1))))) (q (q (q (q (w 0x19a443281830669 0x1e9c158869f04da 0x2403c806100da 0x9b601086a5003e) (w 0xad20c6c1b50319 0xad62448459124a 0xfe219acb810d49 0x9645ca436b89a2)) (q (w 0x3143af86ac86ef 0x1b405c811e86f7 0x2ac109810a86ff 0x4d2055c00f00a2) (w 0x157c34f410b869e 0x84e24282b0826b 0x1ca1c3c12912e5 0xe8c5674073865a))) (q (q (w 0x1d606080748733 0xac41d4c0c50669 0xece0c1832d002a 0x6c0bd80570669) (w 0x31419680150562 0x5ea09ac1350766 0x8c219ac32d07b6 0xcf401383b3908a)) (q (w 0xcb40bd8090804f 0xeee1d18396867b 0x9e013801f0765 0x15c06280150579) (w 0x241c196817b067a 0x1ba43af870a857b 0x4be0978056867b 0xf215ec3db0579)))) (q (q (q (w 0x6c415143b38e5a 0x145c1ca82e88547 0x44c4ab80dd167a 0x2f4006816b010a) (w 0x5c4010800504b2 0x761bb801d0052 0x6e41ce827f0165 0x77419283230a36)) (q (w 0xd74174833f070e 0x54158800d167a 0x6843e9848b065a 0x25ca042c007091a) (w 0x7740dc82a50276 0x1fe415e80070342 0x123418f831d000a 0x23ac2698085004e))) (q (q (w 0x8340a187d302ce 0x8b40f0848b11d2 0xddc0b8801d017a 0x9640028135057a) (w 0x134c04280270622 0x8340a1816711d6 0x8b43e988e903c2 0x5c400e848d0916)) (q (w 0x2f412c800506ee 0x7615e8007026a 0x9e15e803900e5 0x2eba039c01f0ff5) (w 0x118a042c70d090a 0x3141f3803b003a 0x7615e8aeb0e7a 0x13dc04883350075))))))) (q (q (q (q (q (q (w 0x2bac3968027003a 0x1d413880f4803b 0xe1c00e82bd07b6 0x92c00284c6803b) (w 0x69429340278402 0xe2422c8447033a 0x122c00e8007057a 0x541c38ae0803b)) (q (w 0xcdc09a848b065a 0x8040138459003a 0x10cc15e81350712 0x73456b401d825e) (w 0xc5c20789a280eb 0x802059c201003a 0x2f61c3803b0732 0x70415840dd868e))) (q (q (w 0xd0c014832d002a 0xe1c1ac896700de 0xc5c2468073017a 0x4bc06e8183003a) (w 0x9c148803a803b 0x8040c180b3003a 0x7615e8559018a 0x100c02b889b0631)) (q (w 0x26c02a402787fa 0x7d44408a6d013e 0x1be29185fc8053 0x25a039c33500ad) (w 0xf6c0398201003a 0x1ce2078882803b 0x47a04bc9a10611 0x1d6204dc0e900d2)))) (q (q (q (w 0x231c28d409f8432 0xa433040b3883a 0x33a05ec2d90e9e 0x2bf42c440cf8aae) (w 0x1e7c58689bb01e6 0x1d3c11182fb000a 0x29dc2df40dd85b2 0x155c06e8129027e)) (q (w 0xb6430083cf002a 0xfc40cd891e81bb 0x198405e886700aa 0x1d3c16c865105f6) (w 0x4ac1e780ce817b 0x180403c80dd0bbe 0x4dc06740dd85b2 0x3ac18085df0792))) (q (q (w 0xb6417d874f01ba 0xf2c13540cf80f2 0x3d616c866081bb 0x241c36f412b87ee) (w 0x4ac23d84870e2e 0x43c330805707b6 0x198407a809100ae 0xc4c34f40f5818a)) (q (w 0x1c443e28079018a 0xf6c53985ea821f 0x1592095c5630f62 0x14f40f341358542) (w 0x208c0f881091566 0x15c0de829b06be 0xf6c2b3806f10aa 0x1c2be81290aca))))) (q (q (q (q (w 0x3042f084fb022e 0x178427d81350bda 0xce4095857d0182 0x17ca060c49d0bda) (w 0x4ac2be8109842a 0x3ac150849d0bda 0x1b409480c1023a 0x3b2060c339085e)) (q (w 0x1bc42a80570536 0x42419c85e90542 0x15f42f6849d0182 0xe3c05540c18256) (w 0x1772055c0e90482 0x1ba076c7ef15fe 0x4a42f482a1089e 0x17b2037c0c10672))) (q (q (w 0x3b43d585e1113e 0x1bc095857d0252 0x1be21783390182 0x19ea060ca5101e9) (w 0xf8a076c5f70162 0x40a084c8490b76 0x40e19685d100c6 0x3d208bc83f16a5)) (q (w 0xdb445a412b8986 0x129c49c8288826b 0x59e1dc80f48287 0x1b720b5c77101e9) (w 0x71407a41038206 0x71606288408383 0x2406487650e21 0x6c32641dd801e)))) (q (q (q (w 0x2252106c78903cf 0x148436d4215818a 0x9241b542418dc6 0x67c0d5854708d6) (w 0x9261fe82cf165e 0xbb457d85210e09 0x1bc2f242418482 0xa46067869684d7)) (q (w 0x227a152c0c50831 0x3141e642bd818a 0xc460628a768613 0x41a189c0c51745) (w 0x7bc07a4107818a 0x7c60f880f483df 0x3d218ec4d501e9 0x130407a431f89b2))) (q (q (w 0xc963b280f48647 0xf8a19ac4b901e9 0x134407a4337818a 0xcfe26b80f48673) (w 0x12621a1c0c50a09 0x7d407a435d818a 0xdae26980f483eb 0xaea0fbc1f701e9)) (q (w 0x31424d42bb818a 0xe1e3c780f486ef 0x1eb21c7c4ad0f5d 0x12b41f94395895a) (w 0xf06256884e8773 0x3d21e6c86d01e9 0x23cc07a43cf90ca 0xf7648280f487a7)))))) (q (q (q (q (q (w 0x3d21efc0c51741 0x21d407a40238046 0xf8e4c680f487c3 0x3d21f2c63701e9) (w 0x279407a43e792ca 0xfce52380f487d3 0x2542102c0c50409 0x27f407a43f7895a)) (q (w 0xfee3d980f487f3 0x3d2202c59301e9 0x12b420b44079656 0x105e4cb80f48813) (w 0x3d220cc4ad1659 0x162c07a44219136 0x10c64a480f48857 0x3d221aca9f01e9))) (q (q (w 0x2d8c07a44379716 0x11064c580f48877 0x3d2221c97f01e9 0x12b42c241f983f2) (w 0x112e062852e888b 0x3d2228cbb701e9 0x234c07a445b8f42 0x11ae53680f488cb)) (q (w 0xef606283bd01e9 0x1cba237cbe101e9 0x12b460c4475818a 0x74606281d0891b) (w 0x24224ac4ad0fa1 0x3144814091895a 0x12662568784892f 0x3d224dc4ad12e1)))) (q (q (q (w 0x12b41f744a18fd2 0xcc619880f487df 0x178a035c0c500d5 0x311c07a44a5895a) (w 0x12be62180f4894f 0x3d2258c50901e9 0x215c07a44b7901e 0xf1e06283c68973)) (q (w 0x3d225dc0c5181d 0xa4c07a44bd90ce 0x130652680f48527 0x3d20fec1fd01e9) (w 0x31417e44c390b6 0xafe15f80f485fb 0x3d20bdc17b01e9 0x12b402b44c79616))) (q (q (w 0x6a60d480f480af 0x2b202ac05501e9 0x62c07a40ad818a 0x132e3d180f48317) (w 0x3d20dac1b501e9 0xb8407a42f585ea 0x82e10580f485c3 0x3d207fc0ff01e9)) (q (w 0xb6c07a41338266 0x115622a80f485b7 0x212266c0c51001 0xcac07a4085818a) (w 0x25e04b80f48657 0x3d219ec0c50679 0x63407a426d84da 0x42e062810a831b))))) (q (q (q (q (w 0x43a014c02901e9 0x314084410f895a 0x42612780f4818b 0x3d201fc03f01e9) (w 0x254c2e240f58492 0x93e3a586908493 0x48403880e7016d 0x12b61ed8129024a)) (q (w 0x8e2267c4730471 0x1c9411c44d181a6 0x135627a823889a7 0x135e23f80cf0471) (w 0x8e226cc71f0471 0xd1c12d44e18f8a 0x158c24082b089cb 0x199406782b08903))) (q (q (w 0xa461558290819f 0xcda155c3f108c9 0x4dc03744658786 0x107a281ca6b09df) (w 0xe7419b441f95be 0x141e1e583368a0b 0x96a284c1310cd1 0x4dc334450b8786)) (q (w 0x4e433445118bc2 0x50405286208a2f 0x20dc56f409b8136 0x19d4499809b0a33) (w 0x3ec0a0409b8cda 0x24cc04d837f0172 0x2b7a04dc6750cda 0x3ee08f808300a2)))) (q (q (q (w 0x27dc1d882b90cfd 0x1eac22785ab0136 0x19d433689330502 0x180c28b85c1000a) (w 0x26e09485110a12 0x1b44e383730c41 0x1ee091807b00d2 0x1ec0a0c7f9138d)) (q (w 0x15240c3835680f7 0x3f456f805d01ae 0x3ec02889c701ee 0x14603d80890106) (w 0x144034806d083d 0x300405389de80a3 0xc60158031138e 0x4a4018800500a1))) (q (q (w 0x142430140318136 0xc6288803100a3 0xc402ec5170b81 0xb8c1c980da8063) (w 0x4a456f80d680f7 0x1440a088d88137 0x1a40368620814f 0x29c052c0a501af)) (q (w 0x29c034809a81b7 0x26e02880a7014a 0x2040418955170d 0x9a410782a2814b) (w 0x2244073811f01be 0x19b433a80d501a2 0x26c02880310252 0x1ca40d6807c81bf))))))))) (q (q (q (q (q (q (q (q (w 0x35c0408083014a 0x19b433a82e301be 0x26c06a80510252 0x2244183823880fb) (w 0x1f4040c9570eb2 0xc43d5866d0cea 0x26c06889f700a2 0x1f402d808080fb)) (q (w 0xc43d5866d0cea 0x26c06889f700a2 0x16e28c80508063 0x4a402d80db01b1) (w 0x1642018c0510062 0x14409480d7138e 0x17405380310056 0x8e2015c511000a))) (q (q (w 0x1f940bc40318906 0x26cc2554051861a 0x1761b3898280b7 0x2a203ec29f0811) (w 0xbec05b8245042a 0x102414f81ad0103 0x34c02b88190432 0x2b14197408388ce)) (q (w 0x159c0ea85268137 0x10bc08386ac814b 0x141af84870542 0x1cec40980f905f6) (w 0x29405b897707b6 0x58410c856701a6 0x296233816302b6 0x259a053c31b0d59)))) (q (q (q (w 0xea2068c1830272 0x12142e640d58272 0x34c40c80d50472 0xd7c068821905f6) (w 0x58c0ad816101f2 0x1204361814281ab 0x7b411c40d988e6 0x35415b80d301b2)) (q (w 0x119c052881902c6 0x32c11c40d5816e 0x6e441b81a11726 0xd9421240db80b2) (w 0x36a06fc3d905ba 0xadc40c846701b2 0x75406f816303aa 0x152c052815b01aa))) (q (q (w 0x34c2338547067e 0x1092052c1290106 0x56c0e581b10066 0x1ec04d4033835a) (w 0xe1404b83230132 0xcc4aa833f0a8a 0xa7c13084b1016e 0x86404180a50532)) (q (w 0x119c0b1815b02c2 0x15341ef40338252 0x121c069831480f7 0x20c01b86a48107) (w 0x8640404037890e 0xa7c069881908ce 0xcc14c8039035a 0x86401b82808103))))) (q (q (q (q (w 0x15c10c82fb0152 0x2dc0ea8245086a 0xde23380330102 0x16435982770371) (w 0xfb410481d5048a 0x4b434d86bf0272 0x1662338435001a 0x2c8202ec41b00b9)) (q (w 0x119c0b1805d1266 0x10d45a8828080bb 0xdc41404083898a 0x7942a384c50966) (w 0x15c10c81390b86 0x4a42278467086a 0x2064040805900ba 0x151a02ec033006e))) (q (q (w 0x1a0c0f282190106 0xdc02c844f00ba 0x20421a81291032 0x2cf201bc03308ce) (w 0xba4524800504be 0x56c0b0897700b2 0x151c26e856702c6 0x7543db405988ce)) (q (w 0x137402c80b707b2 0x86401b854b0a8e 0xce040803308ce 0x20641dc82b509b1) (w 0x119c21a805701a6 0x68c1968b21053e 0x5c1238238806f 0x141401b40598e52)))) (q (q (q (w 0xde0198b210786 0x8fc0dd405d80fa 0x1f610c830d0502 0x119c2a384c50472) (w 0xbec5ae80d3053e 0x2d740e288190432 0xdc40c821905f6 0x205c270408181a6)) (q (w 0x77c352408381a6 0x1f943524097902e 0x128c2068097090a 0x20e069808306b6) (w 0x20c5d482750305 0x20e1f5848901a6 0x1b841ad8a270945 0x17545bc84850622))) (q (q (w 0xfac19a80830e16 0x75407c82fb16ca 0x122415b812d0386 0x58410c8081084e) (w 0xcc40c816302b6 0x152c1e1832b006e 0x119c14f805d0a8e 0x17640c84d0806f)) (q (w 0x2d7417d408180ae 0x20e239868d130e 0x20c04bc48505f5 0x20e1dc82190102) (w 0x262430782850d49 0x20c01b8219012e 0x8fc1a140818102 0xcdc1ce81c08107)))))) (q (q (q (q (q (w 0xc40d140979536 0x12c419c809700fe 0xc60da80390786 0x34c40c84cf0a4d) (w 0x266032825a80ff 0x60c525840d0105 0x26e40c82010f76 0x10d4438847307bd)) (q (w 0x16c40fd40a588ce 0xcb41f8816705ea 0xc840d181c107b2 0x16c052849f00b2) (w 0x1fc0da83390962 0x58c0b082190136 0x34c01b881908ce 0x56202cc2650102))) (q (q (w 0x20416e84350642 0x152c2a3839107b2 0xdc2338059035a 0xf6432287bb099e) (w 0x6b42a585470722 0x2064233826500b2 0x5e202cc0d3006e 0x1224069823900fa)) (q (w 0x20a02dc81908e6 0x152c34a81ad087e 0x1f640c846708da 0x5cc04184cd087d) (w 0x1fe06982190d2a 0x103424080830e25 0xc8402884a30472 0xa642a3839107b2)))) (q (q (q (w 0xcc40c846700fe 0x16c03e80d3006e 0x6b4293405180b2 0x19141ec833f1572) (w 0x20401b807d00a2 0x562028c05b00b2 0xa642a582dd0512 0x16c028869b0d06)) (q (w 0x14602c803708ce 0xa640d680310d19 0x86402c8051086a 0x34c019881908ce) (w 0xcc28540318102 0xb740ad8425068e 0x15144c781ad006e 0xde01884c508ce))) (q (q (w 0xdc04b84e510e1 0x15144c783c30532 0x119c10c8031098a 0x1c7a018c0810066) (w 0x4dc582403393c6 0x247411c403784d6 0x1a94098860e80a3 0x16e002826a80b3)) (q (w 0x7340e987f90c4d 0x1fe02b826c80fb 0x20632684870529 0x7c010838f079d) (w 0x20c02b80808107 0x1e9c010801f079e 0x1fc26a826c8043 0x193424380790cd2))))) (q (q (q (q (w 0x1112010c0210f4e 0x12f4087835d089a 0xd4453e8487065a 0x19a441286a480ff) (w 0x1142e2883b00fe 0x843138069008e 0x18424887a70c9a 0x1161a383788043)) (q (w 0x11e00c81390c4d 0x1fe34889090c25 0x58c0b2815f0cad 0x1c02041c2390103) (w 0x2ddc1f1816d0b7a 0x19d438181e10562 0xc6401385230996 0x100417382e500ae))) (q (q (w 0x58c0b2815f14d6 0x13c404180278102 0x2040f4408396ee 0x5940b1815f0c8e) (w 0x26e10986f4812f 0x9641ce84ef0bfd 0x19d43808a230782 0x26c04b84f509d2)) (q (w 0x20453583ff05ce 0x5940b1815f0c8e 0x16f411a8a22812f 0x2ddc27c816d0436) (w 0x5940af8a6b0562 0x78433a808102c6 0xff404b84cb0842 0x28bc36b40978806)))) (q (q (q (w 0x11cc24384a315f2 0x10041ff816302be 0x15ba04dc0810562 0x191c53582870832) (w 0x2960b2816302be 0x2943e98235018d 0x191c53582870102 0x2960b2816302be)) (q (w 0xa1c063c10d0995 0x58c0b2815f14d6 0x1bdc05280810562 0xff457c81c3009a) (w 0x191c04b868b0802 0x1360b2816302be 0x5940af81630105 0x57c5358287018e))) (q (q (w 0xac4345816302ca 0x13424486f70102 0x57c32380970136 0x45a026c16302ca) (w 0x5942458b7707da 0xac2041c16302be 0x33204bc0810896 0x288c12c85f1026e)) (q (w 0x13d427486750e02 0x20c57c81c3012e 0xac41c086f7032a 0x5940af8a6b07fa) (w 0x994026808102c6 0x20c13f879a8107 0x100c1fe83e5009a 0xa6c608408385ce))))))) (q (q (q (q (q (q (w 0xb94041868b0f36 0x1042026c04d05ce 0x13ec37340838226 0x29aa041c0830cea) (w 0x58c0b2815f1132 0x20c02686fb0562 0x1632013c0270102 0x1362428b5d0616)) (q (w 0x8e2040c8391755 0xe2411c40838a42 0x26e3968238812f 0x11aa052c3db0f25) (w 0xdf408a40c782a2 0x3363b686790222 0x2a008c0270021 0x9c405400b804e))) (q (q (w 0x356013895681a7 0xd6a06cc0270c79 0x9c59840db804e 0x96013802481bf) (w 0xa4a07bc027051d 0x9c17040f9804e 0x3f6013813281f7 0xada025c0270095)) (q (w 0x70c13f8027804e 0x41e11f8ab70a1a 0x43616282c306e9 0xeea041c47d0105) (w 0x193a087c2c50582 0x13e416382c1068a 0xb041cb41118d7a 0x148c0864113858a)))) (q (q (q (w 0x13dc087410d8d9e 0xe9447085e6821f 0xdbc088866b073a 0xb0408786cb0672) (w 0x431486b905a6 0x1af427b82d10006 0xf2000c10d0d6a 0xf6c2c04003890a)) (q (w 0x42798112821b 0xacc55186c0821f 0x1d4406c86bd0772 0x7ac0f08001058a) (w 0x1b1206cc1110cd6 0xb0c16080d90e46 0xb1416384b481b3 0x36435841138002))) (q (q (w 0x784089801d0072 0x1b2c2f380bb0b2a 0x43c1ce83a3074a 0x444335800109e6) (w 0x13dc01d40018d6a 0xf4352826501b3 0x189a087c531090e 0x1a92088c271106e)) (q (w 0x8ac08840d981b2 0x1abc23a85d68223 0x204435741138252 0x28c40c8134822f) (w 0x38402a83250056 0x1cfa051c3530252 0x64422381690fe6 0xfe42878733033a))))) (q (q (q (q (w 0x25404981010646 0x57423883d70146 0xe74135803702b6 0x46c030808b05fe) (w 0x1a40aa830f0232 0x2b8c01a808900da 0xb6420a82f90252 0x159c1fa87d7123a)) (q (w 0xa6c1fc409387b6 0x95c01582bd0072 0xb6448e80930876 0xbfc1ed803706a6) (w 0x55408c85670fae 0xd4044806d00d2 0xfd417c812915c6 0x4dc3264035882a))) (q (q (w 0xfd416b803480db 0x1aba01ac26b00da 0x8e401c8523121a 0xe3409b87c5041a) (w 0xf6c01b80350716 0xd6135806d05b2 0x226277820d0079 0x22429181370d5d)) (q (w 0x56c0ae803501f6 0xf6c135806d177a 0x148c08b87a4806b 0x28ec01587c7007a) (w 0xf5c1fa80ab05ae 0x145421d8ae306d6 0x61c0c481d70a36 0x1b45de803502fe)))) (q (q (q (w 0xdc20a826b07b6 0xcc201ac0050252 0xfa4260406d87e2 0x21ea044c2db07e2) (w 0x243415d85e500ca 0x1eac39682390072 0x8d412b82810f8e 0xce426180d3006a)) (q (w 0x9fc044800515c6 0x19616d838b08a2 0x8cc2fb8bdf0eed 0x2052049c15b02ba) (w 0x24c354889d07b6 0x113401a803903ea 0x5ac1c5845104fe 0x194011843b081a))) (q (q (w 0x130c0028ae301a6 0xe0c044886b0672 0xa92032c2df05b6 0xf6c36e409385b2) (w 0xec119870705fa 0x19404984370036 0x9fc011872d05b2 0xb7c1c5838308a2)) (q (w 0x2b8c04480d3006a 0xb6c19c84c3000a 0x19ec076821e8047 0x1f1c14085a901de) (w 0xf6c10b837880cb 0x95c17d82d900ca 0xed417f843b046a 0x130c04480d30046)))))) (q (q (q (q (q (w 0xb6c19c839d15c6 0x1a02011c005006a 0x30c2032c1050fba 0xd44a04089873a) (w 0x25657d862a8127 0x22404985fd07b6 0x8c00280350502 0x33c01c82148113)) (q (w 0x1c6c20e8147080e 0x159c1ed86e314aa 0x95c1ce803502b6 0x1c3427b86d10112) (w 0xfc2049c0230de6 0xa40fa846f114a 0x24c14880a387ba 0x250404482570046))) (q (q (w 0x222c3444089806a 0x6c2ff84c9039a 0x13dc042401b819e 0x33c00d870d0d2e) (w 0x1d441c384310076 0x1401a815b04ae 0x25200dc0890046 0xdac2b380b301b6)) (q (w 0x1b8a042c6d110fa 0x21438d8a5507b6 0x17f41b486810502 0x1401180890036) (w 0x13c1404085806a 0xa2c18483268127 0x17942fb83370ade 0x5dc04985ef0bb6)))) (q (q (q (w 0x148c140887d098a 0x2ca049c0010792 0x6c2b38093011e 0xd400280230112) (w 0x8ac26d401b810a 0x2fc073800f0012 0x8642ac80648047 0x1994357823d0de6)) (q (w 0x1963ac83b2806b 0x392042c13d134d 0x7bc1168323054e 0xad440f4089863e) (w 0x1a41cd85be811f 0xb6400a856300c2 0x140d78a548127 0x24c08e81270252))) (q (q (w 0x19740cd8b6507a2 0x195417683710566 0xee400a82d90cb6 0x21740f0874f01e6) (w 0x1e16c80cf000e 0x89c452840b0cb9 0x1d3c2b18561000e 0xb6432d865505da)) (q (w 0x1112003c169002a 0x664230849b005e 0xa641b882b30cba 0x8b401281e1019e) (w 0x1d3c003890b0dca 0xee416c865b0caa 0x2ec154849c800f 0x5d41188663015e))))) (q (q (q (q (w 0xbb43a78561000e 0x5416c865b0caa 0x162407980bc800f 0x1c3a782d9082e) (w 0x1c05f8148800f 0xe9c0b740078e9e 0x2d14024866307a2 0x6041f884af165e)) (q (w 0x127403c83cf0052 0xb6406780070446 0x88c0d740258e9e 0x94017c915000e) (w 0x3cc16c80151216 0x195416c865b0e9e 0x123402a402585b2 0x943a78015065a))) (q (q (w 0x229c03cc2d916aa 0x15841d3865b05da 0x88c24e8b55002a 0x42049c2d9000e) (w 0x24c331825704a6 0x1c3a782d9032e 0x242c0d780788023 0x1c11182d90022)) (q (w 0x2d540178014800f 0x1c012874f097a 0x1e3d582d90cb6 0x1c11c401185fa) (w 0x9600382bc802b 0x178420688ed08c5 0xbba017c281074a 0x78c55b8153078e)))) (q (q (q (w 0x131411a801b16a2 0xbc289851b0756 0x17842f785db09f6 0xe941cf805b0bca) (w 0xbec0028ac50742 0x1c0008281073a 0xbc0028ac6805f 0xe400a402f87b6)) (q (w 0x1e600381e880b7 0x29fc13f80e30779 0x1ba2049c1f50886 0x6140ba409588c6) (w 0x12a055c25712d6 0x37c54b404b811e 0x272419b408f8016 0x2f600384d28167))) (q (q (w 0x52028c00700a1 0x1c408f40bf80ae 0xa341aa40cf827e 0x74419b825b046e) (w 0x1be431d84750102 0x1c00085d10562 0x4a409d86130b66 0x2d435480cf0b22)) (q (w 0x93a067c6ed0cf6 0x4ec040807714de 0x3c0048129027e 0x8e203bc0070d52) (w 0x247403b879f062e 0x1bb427d82b1019e 0x2ca03bc0070cf6 0xdc403f40818b66)))))))) (q (q (q (q (q (q (w 0x2042ca81f71322 0x3c00b80090dda 0x138c4d58129016a 0x8bc19b400f80ee) (w 0x1aa430985b30262 0x39c04e85950e32 0x2d4004800f09fe 0x1a4418b83de80ef)) (q (w 0x1bb439684fb00ff 0x19ec007800909fe 0x2dea007c00500ee 0x1e9400a4077800e) (w 0x27600384ba8103 0x6fa04dc0070135 0x1c55b40b3800e 0x34e0038baa819f))) (q (q (w 0xaea06dc007043d 0x1c11040df800e 0x3960038ae081c3 0xac2073c0070a6d) (w 0x410240ed800e 0x40600388ca8003 0xaba082c00716dd 0x1c15c4117800e)) (q (w 0x46e00383128233 0x20a083c007020d 0x1c04b4083800e 0x1e0038034812f) (w 0x22aa01ac27f01bd 0x13b40dd40df89da 0x1de2758076823b 0xd0208fc47703b1)))) (q (q (q (w 0x165c00a412d97b2 0x4d627b80148267 0x5209ecb5d0029 0x1a3c4f541418122) (w 0x50e1f383d304a6 0x49201ac0350885 0x213400287f90226 0x1e04076818b046a)) (q (w 0x7d4452805501e2 0x17f403389808227 0x2514089864704a2 0xf3c0c086af01d6) (w 0x1012033c69700aa 0x19a089c69707e2 0x101408988a511ee 0x1aba033c69703ea))) (q (q (w 0x19c5a283f1006a 0x99401480a3046a 0x2ec09b85fc806b 0x19e01a86af00aa) (w 0x19c07581310c31 0x1bca01ac6af006a 0x18c0764067971a 0x18e1a7870d00ce)) (q (w 0x19e1c480570069 0x1a92089c7550029 0x23400a41258022 0x121409b86a4811b) (w 0x24bc2f5413181da 0x18bc23c859a828f 0x55623d80ec82a7 0xc1400c80b50959))))) (q (q (q (q (w 0x172405b8129021a 0x4c413580ed090e 0xc1425686268033 0x56e09487c51012) (w 0x2d4313810d0f89 0x6409c815b0172 0x4c4094826b016e 0x21605a80848033)) (q (w 0x18407080af024d 0x13e42b3829702da 0x18840f0827301da 0x5440c981a90256) (w 0x2be2c6814d059a 0x2bc2788473017d 0x13dc41940af8b1a 0x188c03d858d0173))) (q (q (w 0x1ee0a68473015e 0x2fa057c9590341 0x163427880ed090a 0x1214065801481c3) (w 0x6a431084f901da 0x534165807b015e 0x4362c680e102a2 0x1dcc2cd82790d35)) (q (w 0x1e02095c2cb02a2 0x64c086812b00f2 0x18840b684f9090a 0xb2c03d80af0352) (w 0x16340708151029a 0x5f203dc01701da 0x33c52a820305e2 0xf244c940af81a6)))) (q (q (q (w 0x34e5de80ec819f 0x2ca070c0ab11c5 0xe402e40b382d2 0x844103832280bb) (w 0x27e04f8014821b 0x3b2095c79d0d49 0x8f406d41398006 0x5462d583de81b7)) (q (w 0x1e7a0adc45f0799 0x143fc415d800a 0x586206849682bf 0x58e0ea81d701f1) (w 0xce42f681550139 0x142a0aac369158a 0x2404175834f04d6 0x17b42b385e909ba))) (q (q (w 0x5961ce8ac50346 0x11b44258b6d0059 0x17840b2854b1642 0x554264803108ce) (w 0xda456284df0ace 0x27604e85ec805b 0xe7456280e1005d 0x2b1426f802d1696)) (q (w 0x120c04a402d86d2 0xbe04e83db0bd6 0x21f40a788a11695 0x38657280ec813b) (w 0x17ac04a84f70b39 0x144c20685ed07b6 0x27401784c707d6 0x2b141ce8369005a)))))) (q (q (q (q (q (w 0x94c0db842a805b 0x1fc41538440805f 0x67c2a3802f01ea 0xf6c0a3402f898e) (w 0x252016c02d013b 0xb42f6807909ee 0x15c0a0402d813a 0x116c19c802e812b)) (q (w 0x2ac1f38799036a 0xfc204ec2810076 0x1e6401483c90126 0xec14080ab07ce) (w 0xb41d2809d06d2 0xb604a839d158a 0xf6c016892f158d 0x24e24a80be805b))) (q (q (w 0xf6c4a781370e4d 0xf6c069409d805a 0x98a049c0930157 0xa0c5eb40898112) (w 0x1134403860a817f 0x2c5407b82250e26 0x175430b820b1642 0x1c841e183cb068e)) (q (w 0x17fc19b83790216 0x79a07ac1b30dc2 0x3de1ed80f50496 0x392070c0e1062d) (w 0xc5c022c459008a 0x45c09789a30c12 0x3d407b81e70ace 0xb404983db0eaa)))) (q (q (q (w 0x185a04bc755012e 0x39601a81bd0a0e 0x28c02a87410111 0x392044c8a511ee) (w 0x28e0fa802d0bfe 0x22601481f50111 0x224064811703cd 0xd2044c0a303ea)) (q (w 0x25c3aa80890bfe 0x2260558093005a 0x92c07385350239 0x12a2049c4ed002a) (w 0x4dc0f3409782c6 0x1c7a044c0890147 0x15cc38540e587b6 0x39e140867f0dc2))) (q (q (w 0x19dc30480450cf5 0xa0404985670d02 0x26541db887a808b 0xb41408117008a) (w 0xa043ab83db01ce 0x116055808913a2 0x24e3ab81790029 0x45c44681db066d)) (q (w 0xa043ab802d0126 0x394022808913a2 0x1c9c3154045808a 0xf6c14086690127) (w 0x24a022c089008a 0xa0401583db026e 0x42022c0450112 0x1a7435786a50a46))))) (q (q (q (q (w 0x24e17680de8113 0x17b401689150be5 0x17aa055c3db0bd6 0x11405540e587b6) (w 0x3d601685fe81cf 0x4105840d012d 0xf2c1e285b90bb2 0xd241a7834b0786)) (q (w 0xde419b85f7068e 0x13b4016856714aa 0x14cc07385ed0bf6 0x39402285e500de) (w 0x3d42fe4001808a 0x11413580450002 0x12c06783368003 0x159c04a871f0e4a))) (q (q (w 0x1161ed83b9005a 0x401684650369 0xb42ff842c8097 0x17fc033803c812f) (w 0x12c01680ed012e 0x400d814301f2 0xbc5f24067808a 0x418e803901fe)) (q (w 0x400d8015005f 0x1b8c0038010812f 0x1e140870d0d02 0xb404b80cf8bfe) (w 0x39602280670f8e 0x19c016804b019d 0x400d80e501f2 0x1161ed80d3008a)))) (q (q (q (w 0xa7c22e40678146 0xd4a051c0010672 0x9204ec045013a 0x1e40034025805e) (w 0x27400d83db004a 0x19c01587c70002 0x222003c04506a6 0x140c12f80a3026e)) (q (w 0x27400d8067000e 0xd4c000803707b6 0x1e0228131008a 0x25c5a540258156) (w 0x120c2ff85fd0096 0x17cc27b83db0bd6 0x17b4000802d0036 0x6012800704d6))) (q (q (w 0x2ae2003c0110d0d 0x31200dc31f053a 0x1400040258746 0xdda002c4330003) (w 0xb623c834d015e 0xb2017c0010ad1 0x1160e6802d817e 0x175a025c3b90949)) (w 0xbdc0ac406380c6 0x33c4590ede 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,223),(1,67078128984111),(2,1974507),(3,7600896294976148398138),(5,98967590600839),(7,131951664193648),(8,67077122220111),(10,8188248174),(12,9664585761),(13,9335137998011993661554),(14,13893034107),(16,842253404264603712),(17,999912379256119443),(18,5756032735871758950432),(19,1139543212648005808),(20,124257364795506),(21,12214255649),(22,2434168957717602225318902014165024),(23,238),(24,139104395567159),(25,1917039),(26,1135009922716500082),(27,10470228001),(28,16711630971),(29,1523798),(30,67078129041455),(31,824258247879999602),(32,111611974221965),(34,2434168957717602225318901947056160),(35,657604719695413281),(36,1139543209426755765),(37,9335169526511544254579),(38,7637866357513452904495),(39,68725315469337),(40,1080977168454828079),(41,138548666302496),(42,842273745968218226),(43,1007731),(44,10469818401),(45,136901680873582),(46,136901680807991),(47,12483223610),(49,138548129792079),(50,1117024661198028847),(51,76473708761184223090049223),(53,1117024663882883206),(54,76473745623117481873965170),(55,83567246057496),(57,4464621029226292191287),(58,508963937866752047),(59,4464575984431777832985),(60,8389574766),(61,107213860454534),(62,67101028349899893801099311),(63,1080966173070065774),(64,1135039055412461678),(65,68727396458599),(66,8191061517991043801230),(67,9150512881256066572303),(70,837734409595371584),(71,76471457997162163891142791),(72,974963),(73,4464575984433388511257),(74,942190),(76,85767276199968),(77,16107126902),(79,136347630026807),(82,113812004143243),(83,136349106503713),(84,113260167282721),(86,76171181775474298347446304),(89,752161614132011022),(91,10470162465),(92,13087203431),(94,131955220758646),(96,9335174026812032729202),(97,100065759912075),(99,801721007282897010),(100,15704932475),(101,15705071739),(102,76171182126819396618739760),(104,102264246067233),(105,1687663),(106,1121515617918664857),(107,819735406262214710),(108,12483223616),(109,4353724365610353369110),(110,62124554690577),(111,544983388365709337),(112,8855274892535603331104),(118,46),(119,1080963973643624487),(125,9335174016363585175666),(126,76473745587108476802629746),(128,544983387358937113),(129,72543149884016043649269807),(130,67078330433646),(131,76473450479681260552118304),(132,1121515066619011186),(134,115461137539186),(135,43435004747823),(136,999899733127471168),(137,16643997806),(138,138550679928951),(140,67078330368087),(141,113257885909039),(143,4464621029225151258671),(146,67076048412736),(149,9664512033),(150,6715299438357987868751),(151,15704973435),(153,131949583532142),(154,67077592113239),(156,8188248167),(158,128651048697903),(160,8188223598),(162,355820107844632593),(164,102816619348115),(165,9150458859502760444038),(166,873792345753075846),(168,6863008515430703128630),(169,8855364977177434046575),(171,873793445264703622),(173,9335174026811630264434),(174,102815075868819),(175,10268844167),(176,1049405240543739960),(181,1139547609016713330),(188,136355146326136),(189,999901933895303246),(193,12483256384),(198,1139547609688113266),(207,1139535512979595432),(211,1117024659184287800),(213,9335151504415446753448),(227,927843786075037774),(228,614090802635468642497459511328),(231,9335151500564874297500),(238,1053948977983152251),(248,102816485367922),(249,4169428079254035619857),(250,102816619585650),(252,1099006964489412722),(254,1139547610090717298),(255,7600707133345364443183),(256,12483256440),(267,131955220422720),(270,15704481894),(276,9335137998015013822650),(281,508942496047685664),(285,626468389197028833307495841926),(288,9298212968720371474503),(289,1067415239395909679),(292,1116992772810154000),(294,122056328028307),(307,138544371204128),(309,10200817688),(311,128651115225127),(312,999899733127471239),(320,1491030),(339,14832787611),(341,1121524962358108274),(342,1117014765660586048),(351,1085498914386649202),(356,13423403142),(362,1080977167783485511),(365,1139547609419292786),(377,8781650092016033448070),(384,100615851294873),(386,113810192146567),(395,131953878589552),(402,7158178972145177116786),(412,139104933027954),(413,1080966170586767418),(414,136346287603744),(425,704545),(431,139100771664029),(432,138546384846912),(444,5906235424),(445,1116940541712924704),(448,9335137998015013798060),(452,16912957563),(458,136347428741184),(460,66526292607008),(476,1859699),(479,58830046748698),(486,1139547610761887858),(487,842273746773524594),(496,124259646742642),(500,124259378307186),(503,138550948356211),(504,1917155),(505,9335174021861613166706),(507,6863013036624933150835),(509,1139547610090455154),(521,806210858115325990),(522,10201727009),(529,131957033337000),(532,819738700904136727),(534,16912449655),(538,1139547610761625714),(541,1139547610493157490),(544,1121511768487010418),(551,9335052407079487930525),(553,15704449130),(554,842274297670189170),(555,4464404830053214715921),(557,1139547609419415666),(564,136351656902713),(565,124256760512626),(585,62871558931738411075223692),(586,16643973235),(588,1117005965272440910),(592,549704017134186217398575644786),(595,9335174026808475754610),(599,9335110950026084720754),(603,70729318626414208002080882),(604,9335174029557523357810),(607,8191196625979730673750),(608,1139547610090733682),(619,563017031550328911),(627,102814740168737),(631,10201079841),(639,1080966725309087856),(655,100065759649816),(694,563012083009683516),(696,4612230989720387510304),(703,3800470679781707800623),(710,80273610948710),(714,1121496924475826326),(715,16107102320),(717,1080944184179867760),(721,563008782595481629),(725,102266796204086),(726,1116972981198831736),(730,4464643547774184857655),(731,1053922586415644778),(739,999901931882307729),(771,1071971074416623761),(781,10469957660),(784,819735405792378934),(789,47833453879321),(791,927821796849270862),(828,128655075237994),(861,819738705199775887),(914,16107815023),(915,13825007680),(918,1966191),(922,508963388580814862),(925,113259361976353),(938,2031735),(940,16644489335),(950,131953610121328),(960,1134987379708313724),(964,12214788160),(966,136351656386614),(968,136355548946544),(989,15704998011),(993,113257147269167),(995,1491063),(1015,999899733328797831),(1034,8855364996969582411823),(1036,974903),(1047,131955220938833),(1051,122056327962763),(1053,131951059410991),(1066,128653062004760),(1071,644071377401937999),(1077,139104060383445),(1081,50583440990240),(1094,16913350779),(1095,563012083009732687),(1100,549504033309073455),(1106,129205167079563),(1111,1139547611030290645),(1119,68727060914236),(1147,124806851911818),(1166,131955220668463),(1173,999900284628238483),(1178,16040960227),(1214,4169256924873861890073),(1233,12483256422),(1237,999899733328871571),(1240,1080966173405634672),(1245,999899733328863374),(1248,128655075270710),(1253,1116994970424639603),(1255,6715317473095985897526),(1264,1071971074416623758),(1269,14564352146),(1271,1071971074416656526),(1272,1925327),(1274,113261912383542),(1276,842273196279382070),(1296,1139544860371943580),(1317,1139543212648366256),(1322,62128313196576),(1342,102814740168768),(1344,4464621031976145002543),(1345,14832787602),(1357,16175194339),(1363,531472589483352086),(1368,6309281904905026920462),(1377,7158165463545855164550),(1378,16644243545),(1386,1080977172481056822),(1387,508963937866612783),(1393,14564303000),(1394,508942495779250208),(1397,1974479),(1407,999899733328896147),(1414,999899733328871577),(1442,1121521114201645228),(1449,927840490828922958),(1451,927841584031326247),(1458,1139543212648317098),(1460,128655343706227),(1464,702641815480746077),(1474,128656685785135),(1478,463918595744325646),(1483,113812004118673),(1502,13825335343),(1503,4612194960923368480800),(1522,1121530462466408600),(1546,128656685883470)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577738 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x22634a85250e41 0x9a04bc33b0d0d 0x8a45b28381034a 0x2760a285cc804f) (w 0x482051c001024d 0x409140ab8002 0x2fe00089aa815f 0xbca062c0011255)) (q (w 0x457f40cf8002 0x39e00084a081cb 0x1fba07ac001106d 0x403540f78002) (w 0x3e60008b0c80d7 0xab207fc0010b8d 0x4126410b8002 0x47600084be822f))) (q (q (w 0x9c2090c00102f5 0x44dd41238002 0x4c6000844e824f 0x44203ec00100f9) (w 0x401141118002 0x600080848047 0x2f2042c473005d 0x2ba05ec03913e2)) (q (w 0x4c03d414380c2 0x1c346407b801a 0x2ac35d80ae800f 0x206404d41458252) (w 0x412025c04b00ae 0x26e39288190306 0x26c032823f01c1 0x26e10c80ed13e2)))) (q (q (q (w 0x1a943548727023d 0x1c9440c803c81c3 0x268c0398316820b 0x26c1a980e1020a) (w 0x192039c9f101da 0x3b403982190402 0x20640c1803c80cb 0x1ce07686a5090a)) (q (w 0x26e039810700c9 0x26c38582010005 0x278204dc0ed1032 0x12241b1807100ce) (w 0x1214068801480cf 0x3b440c80670256 0x2d4a068c0650136 0x2a439d801b03ae))) (q (q (w 0x6e1a980310afe 0x268c00d81611495 0xd4c11f811b0746 0x34440c802707d6) (w 0x26c03280ed0096 0x15fc370401b80e6 0x6c38580a700ce 0x9c1f5809b06a6)) (q (w 0x1c3200dc06501da 0x1a32018c8190006 0x3b401885710006 0xe24039801b1032) (w 0x149409c40038036 0x206434186a50d5e 0xc1402640318036 0xd8c03889ef0002))))) (q (q (q (q (w 0x642428bbd00b2 0x4a42448819002a 0xc4076813700de 0x6c1c480650006) (w 0x22409c870a8003 0x640c801b0002 0xe253810901f5 0xc06a83d502b5)) (q (w 0x206405e80008007 0x6639683608003 0x181a000c0050001 0x4fc061401b86c6) (w 0xb2c03d84488063 0x90c21a404b859e 0x1eea026c23304fe 0x166042809f0002))) (q (q (w 0x16200dc48b0035 0x6000803300ba 0x43ac85ab0079 0x44a019c0ed0e5a) (w 0x2bac019801d0e5a 0xce5df8680803b 0x166396805b0039 0x63202ec3e9115d)) (q (w 0x1302032c9eb1506 0x24402c405d80ba 0x199c019867a80cf 0x17400e40338002) (w 0x17606c8058803b 0x22fa02fc05f00b1 0x165c229842d050e 0x27c41f8801d00be)))) (q (q (q (w 0x2bac02e805900ce 0x3b448e808c803b 0x3b444c8059803a 0x29542808ad680bb) (w 0x14ac0e3809715ca 0x1640e6805d1396 0x11202cc01d01da 0xe5427886950c86)) (q (w 0x3b402c849909d2 0x18d40164045803a 0xe401e402d8d1a 0x247401d84f3008a) (w 0xf2022c01d01da 0x7448e803b09e6 0x11602280ed1362 0x14202cc0a100c9))) (q (q (w 0x123c0174051803a 0xcc026878c80bb 0x19a43378ad506f2 0x3b4022801d0002) (w 0x7410b837a8067 0x57c4178074808b 0x1b840e486d9081e 0x2b140af8086809b)) (q (w 0xbb419983790746 0x1341a6833d069a 0x3b448e806b008a 0xce019803b003a) (w 0x3b448e81350d49 0xcc01c803b003a 0x1b6427b8898808b 0xb2026c039003a)))))) (q (q (q (q (q (w 0x734026805109ee 0xcc27e8039008a 0x1fa016c0ed0076 0x74076891d0f22) (w 0x24740994033805a 0x7407680330072 0x3dc035402d805a 0x4016802b0252)) (q (w 0x20bc42f81268067 0x7439d84150256 0xb401583530252 0x2b0a019c0330002) (w 0x3e409380c50086 0x4dc088404384b2 0x3dc021826b006e 0xfdc07340438252))) (q (q (w 0x3a412c80bb024e 0x2dc20a80e50602 0x401581290086 0x2ca021c02d0066) (w 0x49c03e823100c2 0x4c12c80bb01da 0x4dc2f44045802e 0x4c0a98033008a)) (q (w 0x1b1c0068017003a 0x1a6c09480010056 0x27d2015c043005a 0xf2016c01d0002) (w 0xee4015802707de 0x3b400e8bbd092a 0x9c5b4803c804f 0x3b400e8bbd092a)))) (q (q (q (w 0x1e00e8006804f 0x4631780110b19 0x740768bbd0281 0x542013c0270072) (w 0x43338759005a 0xce06980148003 0x14097403d803a 0x1d5401e40438056)) (q (w 0x16a000c0010086 0xb63e38001005a 0x1a0c34e810f01d9 0x3d40084043803a) (w 0xea008c09d0246 0x1e0008039000e 0x1302022c06503f9 0xbc0e78a9b07c2))) (q (q (w 0x9c00282ab0672 0x9e016802b0002 0xf600080390079 0x13dc0ca80110db1) (w 0x1401c803b08a6 0xf402180010056 0x740768023000e 0x168c3464001805a)) (q (w 0x10b430d84f70db2 0x1400e803b08a6 0x4013803d0056 0x2003c1f10003) (w 0x3cc0004011864a 0x8e0758000803b 0x2013c0f10001 0x9f4000402b84f6))))) (q (q (q (q (w 0xe60fa8000805b 0x201dc15d0001 0x27e4000403d879e 0x1361f980008087) (w 0x2028ca7d0001 0x7e4000405b8882 0x19e0a4800080bf 0x2037c23b0001)) (q (w 0x13fc000407381fe 0x1ee25b800080eb 0x203ec8a50001 0x474000407f86be) (w 0x22615f8000810f 0x2024c0490001 0x67c000408d8242 0x15602a80008123))) (q (q (w 0x204bc1ab0001 0xa4000409b88aa 0x2760ee80008053 0x204fc4af0001) (w 0x139c00040a18262 0x2a65cb8000814f 0x2052c0a50001 0x23c00040218042)) (q (w 0x601a8000811f 0x5201ac0630dc5 0x2740224063911a 0x135c317409d80ae) (w 0x2232059c027003a 0x63c211409d813a 0x24e0498854817b 0x3b2061c13d01d9)))) (q (q (q (w 0x1a403740c59132 0x10a4553406f815e 0x2ba068c7270bca 0xc603480a30062) (w 0x13bc010c0210d51 0x4a405780bf01f2 0x2d5c06d85ea80d3 0x2160428094817f)) (q (w 0x2dc20a8117008d 0x2ac057801f00e2 0x1aa200fc129014a 0x1a7435285c503e6) (w 0x25611a80ac808f 0x742db80b30f01 0xa9c01540ab804e 0x151c003805b0872))) (q (q (w 0xb6c0c6809104be 0x1e060833908b6 0x1b45f2809701f9 0x2a6c014402b8672) (w 0xfac447405b805e 0xa043c480d080db 0x514004807a812f 0xdc20a80230062)) (q (w 0x1440574009810a 0x23dc04d40218042 0x1f404f804d168a 0xd82026c0850072) (w 0x1f0c02686a509ee 0x192028c09701da 0xe419c816b00be 0x1b40144065810a))))))) (q (q (q (q (q (q (w 0x14435380650002 0x25c34e80850d52 0x4bc09240518d3e 0x1a7434f8051000a) (w 0x1241334051812e 0x8d41318037034e 0x15411681710046 0xa447b810b007a)) (q (w 0x21404b803900fa 0x179402886ad075a 0x4bc08c869e8093 0x1f0c02886ad0092) (w 0x2ac2024c09701da 0x3b4051802d00c2 0xf3403f83d880a3 0x24d421e8ae310d6))) (q (q (w 0x1e01780c1000e 0x124277834d00a5 0x2054076891d0102 0x3b404280070f8e) (w 0xb5406f8718800f 0x3b4572867b0bee 0x1c234804909de 0x4b2003c05d0502)) (q (w 0x97c1b682db073a 0xae140802b03fa 0x2e1400a82410c55 0x17d404185f280a7) (w 0x14e07680530bfa 0x14c2f0804f0d01 0xbc0448a9b0056 0x1f1c00280090502)))) (q (q (q (w 0x2fa004c007010a 0x242f5866f0162 0x1243e3828101da 0x1e00280068013) (w 0x8740bc80931829 0xae0768b85002a 0x1c01589c10065 0x1e00482810eb2)) (q (w 0x43421c8a830a9d 0x98c04780910422 0xf4116806702e2 0x13401488f700d6) (w 0x1c01c807d013e 0xfc40144009810a 0x2604280070012 0x15411680230129))) (q (q (w 0x24042803901da 0xfc2004c049000e 0xa400488f700fa 0x2604280070072) (w 0x2401b802300d1 0x214003805b000e 0x402004c9f1000f 0x19ec2fb871901de)) (q (w 0x1a9403b86ac8057 0x11a457285e50cd2 0x1640fe402f8502 0x21400483f107f6) (w 0xcc017802a8067 0xcb4046828101da 0x1a015c085000e 0x3b2015c02b15d6))))) (q (q (q (q (w 0x13e400c402f92fa 0x17c02240198d4a 0xfc4019c0850672 0x23400c8668807b) (w 0x2401e8085065a 0x30a00cc00715d6 0x126004803d111a 0x1db428f802f0031)) (q (w 0xcb4046804915d6 0x15b2017c085000e 0x3341e480a9139e 0x2433c803d022a) (w 0x234024876d039a 0x2140038aeb065a 0x6601780ed0032 0xae004802b1119))) (q (q (w 0xac3ac80090279 0x214196808d0032 0xda004c00701da 0x1c004801f0046) (w 0x2442308434800f 0x21408482db01f6 0xc0c05e4009800e 0x21400480c08033)) (q (w 0x1c04280028013 0x10c06b80ae8007 0xec0af80c509f6 0xc42cd402b800e) (w 0x3e007815f00ea 0x29a017c03100f5 0x7e094801f060a 0x11a01bc13f0115)))) (q (q (q (w 0x10ec00c803710e6 0xf0c048825d0972 0x56c19083291442 0xe7406a83af0502) (w 0x27c400180090182 0x21419c800701da 0x18439a4003807a 0xc4057858d0c5e)) (q (w 0x1c039815f027e 0x4406340098502 0x2400cc085003a 0x1c0af8073001e) (w 0x185c06e85d48013 0xc1408025006f 0x4ec05040258012 0x94081403b800e))) (q (q (w 0x3b4004882f0502 0x103c2da40098076 0x16b40108087001e 0x1c4052858d0c42) (w 0x1c09f815f00e6 0xd6404c40258eb2 0x53201ec6a90b8a 0x1c028802d016a)) (q (w 0xda016c0850022 0x92457240378732 0xf4140803706b2 0x3b400180250076) (w 0x115c38c40378012 0xf401b867b0ba2 0xc0768009004a 0x104c4e040038076)))))) (q (q (q (q (q (w 0x26064817904de 0xb2007c00f000d 0x1cc0af80190062 0x8400781cd000e) (w 0x1c09f815f00e6 0xd200cc0ed0e5a 0x6439687c700f2 0xa02012c9f10006)) (q (w 0x2234003813f0056 0x57c039800f0042 0x940018007027e 0x22340668014801f) (w 0x20ec01280030e5a 0x50a001c0ed001e 0x1cec4178b8d0046 0x7c00c812b016e))) (q (q (w 0x1c001812906a6 0x3e04280448007 0x3c05580310021 0x21404e846b0f8e) (w 0xfc4003807302be 0x2dc41df400f800a 0x38c00e85b70c5e 0x57c09f803b00de)) (q (w 0xba008c00700e6 0x1d64008888d0156 0xc0428005001e 0x124a007c00702be) (w 0x33c16481570082 0x122c00d8363014a 0x1cc00780710152 0xc003813f02be)))) (q (q (q (w 0x460028002801f 0x2ef401987c700c5 0x6600883f101da 0x2200dc1ff0d49) (w 0x64140801b0022 0x2ef400a80ed001e 0x2bac00c875901da 0x1e400040038006)) (q (w 0xa43aa83f1013e 0x9c12a814b0016 0x165401f8487003a 0x2ec0468055045a) (w 0x21407680030072 0xe1678001800e 0x2003c00d0001 0x4c0004009859a))) (q (q (w 0x3600b80008017 0x1a6a007c0b90001 0x11340fe86cd1502 0x32c291804b0da2) (w 0x435f859b00ae 0x3400580090006 0x3c0a98015000e 0x34003800b0d7e)) (q (w 0x32a001c0ed0002 0x1e0008003000a 0x54000800f0d7d 0x1b0c359847f000e) (w 0x27c40008003000a 0x3c00a80010196 0x3b400086bf090a 0x0))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h45 h48 h79 h87 h95 h96 h107 h109 h112 h115 h123 h125 h128 h143
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u45 Z2385 45) 48) 63)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2577738 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R u18 Z1290 18),(R u98 (R u82 Z2586 82) 98),(R Z3943 u87 87)⟩,⟨Z400,Z1501,(R u63 Z2821 63),Z4049⟩,⟨Z714,(R u98 Z1840 98),Z3091,Z4150⟩,⟨(R u82 Z998 82),(R u34 Z2134 34),Z3319,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z126 65),(R Z1367 u155 155),Z2693,Z3984⟩,⟨(R u65 Z452 65),(R Z1547 u96 96),Z2897,(R Z4071 u96 96)⟩,⟨(R (R u79 Z773 79) u95 95),(R u98 Z1942 98),(R u63 Z3126 63),Z4167⟩,⟨(R Z1075 u87 87),(R u48 Z2228 48),Z3756,(R Z1075 u87 87)⟩⟩,⟨⟨(R u65 Z227 65),Z1402,(R Z2747 u125 125),Z4012⟩,⟨(R u79 Z555 79),(R u34 (R u1 Z1663 1) 34),(R (R Z2961 u123 123) u125 125),Z4093⟩,⟨Z814,Z2008,Z3222,Z814⟩,⟨(R Z1155 u151 151),(R (R (R u45 Z2302 45) u47 47) u173 173),Z3901,(R Z1155 u151 151)⟩⟩,⟨⟨Z300,(R Z1442 u96 96),Z2788,(R Z4031 u87 87)⟩,⟨Z617,(R u98 Z1737 98),Z3013,Z4112⟩,⟨(R u82 Z910 82),Z2044,(R u63 Z3243 63),(R u82 Z910 82)⟩,⟨Z1235,(R (R u48 (R Z2457 u47 47) 48) u176 176),Z3923,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u82 Z1319 82),(R Z2619 u179 179),Z3948⟩,⟨Z404,Z1512,(R u127 Z2834 127),(R Z4054 u107 107)⟩,⟨Z720,Z1882,(R Z3096 u188 188),(R Z4155 u115 115)⟩,⟨(R u82 Z1009 82),(R u98 Z2152 98),Z3489,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1388 u95 95),(R Z2721 u181 181),Z3989⟩,⟨Z498,(R Z1552 u96 96),(R Z2910 u128 128),(R Z4075 u96 96)⟩,⟨Z777,(R u98 Z1949 98),(R u63 (R u45 Z3136 45) 63),Z777⟩,⟨(R u82 Z1108 82),(R u48 Z2236 48),Z3813,(R u82 Z1108 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1412,(R Z2751 u125 125),(R Z4017 u87 87)⟩,⟨Z597,(R u98 (R u65 Z1689 65) 98),Z2977,Z4098⟩,⟨(R u18 (R u1 Z840 1) 18),(R u48 Z2013 48),(R (R Z3226 u125 125) u128 128),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1189,(R u48 (R u45 Z2332 45) 48),Z3906,Z1189⟩⟩,⟨⟨(R u79 Z328 79),(R Z1470 u157 157),Z2795,(R Z4035 u96 96)⟩,⟨(R u79 Z646 79),(R u98 (R Z1745 u66 66) 98),(R u63 Z3019 63),(R (R Z4118 u107 107) u115 115)⟩,⟨Z917,(R Z2058 u112 112),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z917⟩,⟨Z1259,(R (R u48 Z2461 48) u176 176),Z3927,Z1259⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1329 82),Z2653,Z3956⟩,⟨(R u65 Z437 65),Z1516,Z2859,Z4061⟩,⟨(R u79 Z754 79),(R Z1903 u109 109),Z3117,Z4159⟩,⟨Z1021,(R u98 Z2160 98),Z3496,Z1021⟩⟩,⟨⟨Z184,(R (R Z1392 u95 95) u123 123),Z2727,(R Z3995 u107 107)⟩,⟨Z522,(R u63 Z1566 63),(R Z2934 u185 185),Z4079⟩,⟨(R u48 Z793 48),(R (R Z1982 u47 47) u167 167),(R u63 (R u45 Z3140 45) 63),(R u48 Z793 48)⟩,⟨(R u82 Z1115 82),Z2269,Z3849,(R u82 Z1115 82)⟩⟩,⟨⟨Z275,Z1423,Z2767,(R Z4021 u87 87)⟩,⟨Z601,(R u34 Z1714 34),Z2992,Z4102⟩,⟨(R u82 (R u65 Z866 65) 82),Z2021,(R u63 Z3232 63),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1199,(R u48 Z2345 48),Z3914,Z1199⟩⟩,⟨⟨(R u79 Z335 79),Z1481,Z2805,(R Z4039 u107 107)⟩,⟨(R u79 Z656 79),(R u34 Z1813 34),(R u63 Z3029 63),(R Z4122 u107 107)⟩,⟨Z951,(R u45 Z2076 45),(R u63 Z3268 63),Z951⟩,⟨Z1268,(R Z2537 u115 115),Z3933,Z1268⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1341,Z2673,Z3960⟩,⟨(R u65 Z446 65),Z1535,(R Z2883 u184 184),(R Z4065 u96 96)⟩,⟨(R u79 Z765 79),(R u98 Z1932 98),(R Z3121 u123 123),Z4163⟩,⟨Z1058,(R (R Z2193 u47 47) u171 171),Z3632,Z1058⟩⟩,⟨⟨(R Z191 u66 66),Z1397,Z2733,Z4008⟩,⟨(R u79 Z543 79),(R Z1628 u160 160),Z2947,Z4087⟩,⟨(R u48 Z797 48),Z1988,(R Z3200 u190 190),(R u48 Z797 48)⟩,⟨Z1126,(R u45 Z2284 45),Z3895,Z1126⟩⟩,⟨⟨Z287,Z1430,Z2781,(R Z4027 u87 87)⟩,⟨Z613,(R u98 Z1731 98),Z2998,(R Z4108 u115 115)⟩,⟨(R u82 Z903 82),(R u48 Z2031 48),(R u63 Z3237 63),(R u82 Z903 82)⟩,⟨(R (R Z1229 u87 87) u96 96),(R (R Z2377 u109 109) u112 112),Z3918,(R (R Z1229 u87 87) u96 96)⟩⟩,⟨⟨Z353,(R (R Z1497 u95 95) u125 125),(R u63 Z2814 63),Z4045⟩,⟨Z703,(R u98 Z1836 98),(R u63 Z3036 63),Z4145⟩,⟨(R u18 Z972 18),(R (R Z2112 u107 107) u109 109),(R u63 (R u48 Z3272 48) 63),(R u18 Z972 18)⟩,⟨Z1280,(R u34 (R u18 Z2560 18) 34),Z3937,Z1280⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u18 Z1299 18),(R u98 (R u82 Z2587 82) 98),Z3944⟩,⟨Z401,Z1502,(R u63 Z2823 63),(R Z4050 u96 96)⟩,⟨Z717,(R u98 Z1841 98),(R Z3092 u188 188),Z4152⟩,⟨(R u82 Z999 82),(R u98 Z2145 98),Z3328,(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1369,(R Z2696 u115 115),Z3986⟩,⟨Z455,(R Z1548 u96 96),(R Z2906 u128 128),(R Z4072 u96 96)⟩,⟨(R (R u79 Z774 79) u95 95),(R u98 Z1943 98),(R u63 (R u45 Z3127 45) 63),(R (R u79 Z774 79) u95 95)⟩,⟨Z1076,(R u48 Z2229 48),Z3773,Z1076⟩⟩,⟨⟨(R u65 Z231 65),Z1404,(R Z2748 u125 125),Z4013⟩,⟨(R Z562 u107 107),(R u34 (R u1 Z1666 1) 34),(R (R Z2964 u123 123) u125 125),Z4094⟩,⟨(R (R Z829 u96 96) u112 112),Z2009,Z3223,(R (R Z829 u96 96) u112 112)⟩,⟨Z1182,Z2329,Z3902,Z1182⟩⟩,⟨⟨Z310,(R Z1446 u96 96),Z2789,(R Z4032 u87 87)⟩,⟨Z618,(R u98 Z1739 98),Z3015,Z4113⟩,⟨(R u82 Z912 82),Z2047,(R u63 Z3245 63),(R u82 Z912 82)⟩,⟨Z1239,(R (R u48 (R Z2458 u47 47) 48) u176 176),Z3924,Z1239⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u82 Z1322 82),(R Z2620 u179 179),Z3949⟩,⟨Z405,Z1513,(R u127 Z2840 127),Z4058⟩,⟨Z721,Z1894,Z3111,(R Z4156 u115 115)⟩,⟨(R u82 Z1010 82),(R u98 Z2154 98),Z3491,(R u82 Z1010 82)⟩⟩,⟨⟨Z172,(R (R Z1389 u95 95) u123 123),(R Z2722 u181 181),Z3992⟩,⟨(R Z509 u66 66),(R u63 Z1557 63),(R Z2911 u128 128),(R Z4076 u96 96)⟩,⟨Z789,(R u98 Z1950 98),(R u63 Z3137 63),Z789⟩,⟨(R u82 Z1109 82),(R u48 Z2241 48),Z3817,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1413,(R Z2752 u125 125),(R Z4018 u87 87)⟩,⟨Z598,(R u98 (R u65 Z1692 65) 98),Z2978,Z4099⟩,⟨(R u82 (R u65 Z859 65) 82),(R u48 Z2016 48),(R (R Z3227 u125 125) u128 128),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1190,(R u48 (R u45 Z2333 45) 48),(R Z3907 u107 107),Z1190⟩⟩,⟨⟨Z330,(R Z1471 u157 157),Z2799,Z4036⟩,⟨(R u79 Z647 79),Z1746,(R u63 Z3023 63),(R Z4119 u107 107)⟩,⟨Z924,(R Z2059 u112 112),(R u63 Z3265 63),Z924⟩,⟨Z1262,Z2488,Z3928,Z1262⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u82 Z1331 82),Z2654,Z3957⟩,⟨(R u65 Z440 65),Z1532,Z2869,Z4062⟩,⟨(R u79 Z755 79),Z1905,(R (R Z3118 u123 123) u128 128),Z4160⟩,⟨Z1023,(R u98 Z2161 98),Z3553,Z1023⟩⟩,⟨⟨Z185,(R (R Z1393 u95 95) u123 123),Z2729,(R Z3996 u107 107)⟩,⟨(R Z533 u15 15),(R u63 Z1568 63),(R Z2935 u185 185),Z4080⟩,⟨Z794,(R (R Z1983 u47 47) u167 167),Z3177,Z794⟩,⟨(R u82 Z1119 82),(R (R Z2270 u107 107) u112 112),Z3854,(R u82 Z1119 82)⟩⟩,⟨⟨Z276,Z1424,Z2768,(R Z4022 u87 87)⟩,⟨Z604,(R u34 Z1715 34),Z2994,(R Z4103 u107 107)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u48 Z2025 48),(R u63 Z3233 63),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1202,Z2374,Z3915,Z1202⟩⟩,⟨⟨(R u79 Z341 79),Z1490,Z2806,Z4042⟩,⟨(R u79 Z658 79),(R u98 Z1826 98),(R u63 Z3030 63),(R Z4123 u107 107)⟩,⟨(R (R Z966 u87 87) u115 115),(R u45 Z2077 45),(R u63 Z3269 63),(R (R Z966 u87 87) u115 115)⟩,⟨Z1273,(R Z2538 u115 115),(R Z3934 u115 115),Z1273⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1363 u155 155),Z2690,(R Z3981 u87 87)⟩,⟨(R u65 Z447 65),Z1536,(R Z2884 u184 184),(R Z4066 u96 96)⟩,⟨(R u79 Z768 79),(R u98 Z1936 98),(R (R Z3122 u123 123) u128 128),Z4164⟩,⟨Z1069,(R (R Z2195 u47 47) u171 171),Z3637,Z1069⟩⟩,⟨⟨(R u1 Z207 1),Z1399,Z2736,Z4009⟩,⟨(R u79 Z544 79),(R Z1629 u160 160),Z2948,Z4090⟩,⟨(R u79 Z804 79),Z2005,(R Z3201 u190 190),(R u79 Z804 79)⟩,⟨(R Z1151 u151 151),(R (R (R u45 Z2297 45) u47 47) u173 173),Z3896,(R Z1151 u151 151)⟩⟩,⟨⟨Z288,Z1436,Z2782,(R (R Z4028 u87 87) u115 115)⟩,⟨Z614,(R u98 Z1732 98),Z3001,Z4109⟩,⟨(R u82 Z906 82),Z2040,(R u63 Z3238 63),(R u82 Z906 82)⟩,⟨(R (R Z1230 u87 87) u96 96),(R u127 (R u79 Z2428 79) 127),Z3920,(R (R Z1230 u87 87) u96 96)⟩⟩,⟨⟨Z383,(R Z1498 u125 125),(R u63 Z2815 63),Z4046⟩,⟨Z704,(R u98 Z1837 98),(R u63 Z3037 63),Z4146⟩,⟨(R u18 Z974 18),(R Z2115 u109 109),(R u63 Z3273 63),(R u18 Z974 18)⟩,⟨Z1282,(R u34 (R u18 Z2561 18) 34),Z3938,Z1282⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u18 Z1303 18),(R Z2615 u179 179),Z3945⟩,⟨Z402,Z1503,(R u63 Z2824 63),Z4052⟩,⟨Z718,Z1852,(R Z3093 u188 188),(R Z4153 u115 115)⟩,⟨(R u82 Z1000 82),(R u98 Z2148 98),Z3424,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1370,(R Z2697 u115 115),(R Z3987 u96 96)⟩,⟨Z486,(R Z1549 u96 96),(R Z2907 u128 128),(R (R Z4073 u96 96) u115 115)⟩,⟨(R (R u79 Z775 79) u95 95),(R u98 Z1944 98),(R u63 Z3128 63),(R (R u79 Z775 79) u95 95)⟩,⟨(R u82 Z1103 82),(R u48 Z2230 48),Z3799,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1406,Z2749,Z4014⟩,⟨Z565,(R u34 (R u1 Z1668 1) 34),Z2965,Z4095⟩,⟨(R u18 (R u1 Z833 1) 18),Z2010,(R (R Z3224 u125 125) u128 128),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1184,(R u48 (R u45 Z2330 45) 48),(R Z3903 u96 96),Z1184⟩⟩,⟨⟨Z316,Z1447,Z2793,(R Z4033 u87 87)⟩,⟨(R u45 Z628 45),(R u98 Z1740 98),Z3016,(R Z4116 u107 107)⟩,⟨(R u82 Z914 82),Z2053,(R (R u63 (R Z3247 u47 47) 63) u191 191),(R u82 Z914 82)⟩,⟨Z1248,(R (R u48 (R Z2459 u47 47) 48) u176 176),(R Z3925 u96 96),Z1248⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u82 Z1323 82),Z2647,(R Z3950 u107 107)⟩,⟨(R u1 Z421 1),Z1514,(R u127 Z2846 127),(R Z4059 u115 115)⟩,⟨Z722,(R Z1899 u109 109),Z3112,(R Z4157 u115 115)⟩,⟨(R u82 Z1011 82),(R u98 Z2157 98),Z3493,(R u82 Z1011 82)⟩⟩,⟨⟨Z175,(R (R Z1390 u95 95) u123 123),(R Z2724 u181 181),Z3993⟩,⟨(R Z510 u66 66),(R u63 Z1560 63),Z2912,(R Z4077 u96 96)⟩,⟨(R u48 Z790 48),Z1958,(R u63 (R u45 Z3138 45) 63),(R u48 Z790 48)⟩,⟨(R u82 Z1113 82),(R u48 Z2242 48),Z3823,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1415,Z2753,(R (R Z4019 u87 87) u96 96)⟩,⟨Z599,(R u98 (R u65 Z1694 65) 98),Z2990,Z4100⟩,⟨(R u82 (R u65 Z862 65) 82),(R u48 Z2019 48),(R Z3228 u125 125),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1191,(R u45 Z2337 45),(R Z3912 u115 115),Z1191⟩⟩,⟨⟨(R u79 Z331 79),Z1478,Z2802,Z4037⟩,⟨Z650,Z1763,(R u63 Z3024 63),(R Z4120 u107 107)⟩,⟨Z935,Z2064,(R u63 Z3266 63),Z935⟩,⟨Z1264,Z2499,(R Z3929 u107 107),Z1264⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1332 82),Z2665,Z3958⟩,⟨(R u65 Z441 65),Z1533,(R Z2880 u184 184),Z4063⟩,⟨(R u79 Z757 79),(R u34 Z1911 34),(R (R Z3119 u123 123) u128 128),Z4161⟩,⟨Z1038,(R u98 Z2163 98),Z3582,Z1038⟩⟩,⟨⟨Z186,Z1394,Z2730,(R Z4005 u115 115)⟩,⟨(R u79 Z539 79),(R u63 Z1571 63),(R Z2938 u185 185),(R Z4081 u107 107)⟩,⟨(R u48 Z795 48),(R (R Z1984 u47 47) u167 167),Z3184,(R u48 Z795 48)⟩,⟨(R u82 Z1120 82),(R (R Z2271 u107 107) u112 112),Z3866,(R u82 Z1120 82)⟩⟩,⟨⟨Z281,Z1428,Z2778,(R (R Z4023 u87 87) u107 107)⟩,⟨Z607,(R u34 (R Z1729 u2 2) 34),Z2995,Z4106⟩,⟨(R u82 Z901 82),(R u48 Z2026 48),(R u63 Z3234 63),(R u82 Z901 82)⟩,⟨Z1224,Z2375,Z3916,Z1224⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z1495 u95 95) u125 125),(R u63 Z2808 63),Z4043⟩,⟨(R Z669 u109 109),(R u98 Z1827 98),(R u63 Z3031 63),(R Z4142 u115 115)⟩,⟨(R (R Z969 u87 87) u115 115),Z2100,(R u63 (R u48 Z3270 48) 63),(R (R Z969 u87 87) u115 115)⟩,⟨Z1274,Z2539,Z3935,Z1274⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1364 u155 155),Z2691,(R Z3982 u87 87)⟩,⟨(R u65 Z449 65),Z1545,Z2886,(R Z4067 u96 96)⟩,⟨(R (R u79 Z771 79) u95 95),(R u98 Z1937 98),(R Z3123 u128 128),Z4165⟩,⟨(R Z1070 u87 87),Z2223,Z3639,(R Z1070 u87 87)⟩⟩,⟨⟨(R u65 Z221 65),Z1400,Z2739,Z4010⟩,⟨Z546,(R Z1630 u160 160),(R (R Z2959 u123 123) u125 125),(R Z4091 u115 115)⟩,⟨(R u79 Z805 79),Z2006,Z3220,(R u79 Z805 79)⟩,⟨(R Z1153 u151 151),(R (R (R u45 Z2299 45) u47 47) u173 173),Z3899,(R Z1153 u151 151)⟩⟩,⟨⟨Z289,Z1440,Z2783,(R Z4029 u87 87)⟩,⟨Z615,(R u98 Z1735 98),Z3003,Z4110⟩,⟨(R u82 Z907 82),Z2041,(R u63 Z3240 63),(R u82 Z907 82)⟩,⟨(R (R Z1232 u87 87) u96 96),(R u48 Z2446 48),Z3921,(R (R Z1232 u87 87) u96 96)⟩⟩,⟨⟨Z395,(R (R Z1499 u95 95) u125 125),(R u63 Z2817 63),Z4047⟩,⟨Z705,(R u98 Z1838 98),Z3071,Z4147⟩,⟨(R u18 Z985 18),Z2117,(R u63 (R u48 Z3274 48) 63),(R u18 Z985 18)⟩,⟨Z1285,(R u98 (R u82 Z2577 82) 98),Z3939,Z1285⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1316 82),(R Z2616 u179 179),(R Z3946 u96 96)⟩,⟨Z403,Z1504,(R u63 Z2826 63),Z4053⟩,⟨Z719,(R u45 Z1866 45),(R Z3094 u188 188),(R Z4154 u115 115)⟩,⟨(R u82 Z1007 82),(R u98 Z2151 98),Z3488,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1381,Z2700,(R Z3988 u96 96)⟩,⟨Z497,(R Z1550 u96 96),(R Z2909 u128 128),(R Z4074 u96 96)⟩,⟨(R (R u79 Z776 79) u95 95),(R u98 Z1948 98),(R u63 Z3135 63),(R (R u79 Z776 79) u95 95)⟩,⟨(R u82 Z1107 82),Z2233,Z3800,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1411,(R Z2750 u125 125),Z4016⟩,⟨Z595,(R u34 (R u1 Z1669 1) 34),Z2966,Z4096⟩,⟨(R u18 (R u1 Z838 1) 18),Z2011,(R (R Z3225 u125 125) u128 128),(R u18 (R u1 Z838 1) 18)⟩,⟨Z1187,(R u48 (R u45 Z2331 45) 48),Z3905,Z1187⟩⟩,⟨⟨Z319,(R Z1469 u157 157),Z2794,Z4034⟩,⟨(R u79 Z645 79),(R u98 Z1742 98),Z3017,(R Z4117 u107 107)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2056,(R u127 Z3260 127),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1254,(R (R u48 (R Z2460 u47 47) 48) u176 176),Z3926,Z1254⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1325 82),Z2652,(R Z3955 u115 115)⟩,⟨(R u1 Z423 1),Z1515,(R (R Z2855 u87 87) u115 115),Z4060⟩,⟨Z723,(R Z1900 u109 109),Z3113,Z4158⟩,⟨(R u82 Z1012 82),(R u98 Z2158 98),Z3495,(R u82 Z1012 82)⟩⟩,⟨⟨Z176,(R Z1391 u123 123),(R Z2726 u181 181),Z3994⟩,⟨Z512,(R u63 Z1562 63),(R Z2933 u185 185),(R Z4078 u96 96)⟩,⟨(R u48 Z792 48),(R (R Z1979 u47 47) u167 167),(R u63 Z3139 63),(R u48 Z792 48)⟩,⟨(R u82 Z1114 82),Z2265,Z3848,(R u82 Z1114 82)⟩⟩,⟨⟨Z244,Z1418,Z2755,(R Z4020 u87 87)⟩,⟨Z600,(R u98 (R u65 Z1695 65) 98),Z2991,Z4101⟩,⟨(R u82 (R u65 Z864 65) 82),(R u48 Z2020 48),(R Z3229 u128 128),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1192,(R u45 Z2339 45),Z3913,Z1192⟩⟩,⟨⟨Z333,Z1479,Z2804,Z4038⟩,⟨Z652,(R (R Z1796 u107 107) u115 115),(R u63 Z3025 63),(R Z4121 u107 107)⟩,⟨Z936,(R u45 Z2065 45),(R u63 (R u48 Z3267 48) 63),Z936⟩,⟨Z1265,Z2513,Z3932,Z1265⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1337,Z2671,Z3959⟩,⟨(R u65 Z443 65),Z1534,(R Z2881 u184 184),Z4064⟩,⟨(R u79 Z763 79),(R u34 Z1916 34),(R (R Z3120 u123 123) u128 128),Z4162⟩,⟨Z1057,(R (R Z2191 u47 47) u171 171),Z3585,Z1057⟩⟩,⟨⟨(R Z189 u66 66),Z1395,Z2732,(R Z4006 u115 115)⟩,⟨Z541,Z1620,Z2946,(R Z4082 u107 107)⟩,⟨(R u48 Z796 48),Z1986,(R Z3198 u190 190),(R u48 Z796 48)⟩,⟨(R u82 Z1121 82),(R u45 Z2282 45),Z3868,(R u82 Z1121 82)⟩⟩,⟨⟨Z282,Z1429,Z2779,(R Z4026 u87 87)⟩,⟨Z612,(R u98 Z1730 98),Z2997,Z4107⟩,⟨(R u82 Z902 82),(R u48 Z2028 48),(R u63 Z3236 63),(R u82 Z902 82)⟩,⟨Z1227,(R (R Z2376 u109 109) u112 112),Z3917,Z1227⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z1496 u95 95) u125 125),(R u63 Z2811 63),(R Z4044 u115 115)⟩,⟨Z702,(R u98 Z1828 98),(R u63 Z3035 63),Z4144⟩,⟨Z970,(R (R Z2111 u107 107) u109 109),(R u63 Z3271 63),Z970⟩,⟨Z1277,(R u34 (R u18 Z2557 18) 34),Z3936,Z1277⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1366 u155 155),Z2692,Z3983⟩,⟨(R u65 Z450 65),Z1546,Z2891,(R (R Z4068 u96 96) u107 107)⟩,⟨(R u79 Z772 79),(R u98 Z1938 98),(R u63 Z3125 63),Z4166⟩,⟨(R Z1072 u87 87),(R u48 Z2224 48),Z3641,(R Z1072 u87 87)⟩⟩,⟨⟨(R u65 Z226 65),Z1401,Z2745,Z4011⟩,⟨(R u79 Z550 79),(R Z1631 u160 160),(R (R Z2960 u123 123) u125 125),(R Z4092 u115 115)⟩,⟨(R u79 Z808 79),Z2007,Z3221,(R u79 Z808 79)⟩,⟨(R Z1154 u151 151),(R (R (R u45 Z2300 45) u47 47) u173 173),(R Z3900 u87 87),(R Z1154 u151 151)⟩⟩,⟨⟨(R Z298 u66 66),(R Z1441 u96 96),Z2787,(R Z4030 u87 87)⟩,⟨Z616,(R u98 Z1736 98),Z3004,Z4111⟩,⟨(R u82 Z909 82),Z2043,(R u63 Z3241 63),(R u82 Z909 82)⟩,⟨(R (R Z1233 u87 87) u96 96),(R (R u48 (R Z2456 u47 47) 48) u176 176),(R Z3922 u87 87),(R (R Z1233 u87 87) u96 96)⟩⟩,⟨⟨Z399,Z1500,(R u63 Z2820 63),Z4048⟩,⟨Z713,(R u98 Z1839 98),Z3074,Z4148⟩,⟨(R u82 Z997 82),(R u34 Z2125 34),Z3317,(R u82 Z997 82)⟩,⟨Z1286,(R u98 (R u82 Z2583 82) 98),Z3942,Z1286⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
