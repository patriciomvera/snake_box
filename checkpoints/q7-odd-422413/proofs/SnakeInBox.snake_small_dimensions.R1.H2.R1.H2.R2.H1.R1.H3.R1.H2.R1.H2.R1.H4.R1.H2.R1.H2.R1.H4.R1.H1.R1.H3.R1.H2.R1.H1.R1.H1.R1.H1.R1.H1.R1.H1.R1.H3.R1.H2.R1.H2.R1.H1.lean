import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2554808 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 132503030800529) (lf 1810525) (lf 141838208024582)) (node (lf 7674638256168252833928) (lf 136901614297241) (lf 16175177937) (lf 7674638256168252833928)) (node (lf 102814874558611) (lf 1663051) (lf 3162419) (lf 102814874558611)) (node (lf 3825606697) (lf 1744981) (lf 3825606697) (lf 3825606697))) (node (node (lf 13355901063) (lf 102816619585683) (lf 6174670880) (lf 13355901063)) (node (lf 7748434236364146507923) (lf 846779546229620890) (lf 2007157) (lf 7748434236364146507923)) (node (lf 121508719730837) (lf 13758980237) (lf 3318163) (lf 121508719730837)) (node (lf 1342104577746755594) (lf 9003002018649834406036) (lf 1342104577746755594) (lf 1342104577746755594))) (node (node (lf 10403045515) (lf 12416622741) (lf 127558852821158) (lf 10403045515)) (node (lf 84023517546404981246148614) (lf 1745097) (lf 16712114361) (lf 84023517546404981246148614)) (node (lf 1318945) (lf 7583965261) (lf 102264782405656) (lf 1318945)) (node (lf 4094042157) (lf 66526426882133) (lf 4094042157) (lf 4094042157))) (node (node (lf 122887) (lf 101167352135846) (lf 15839543498) (lf 122887)) (node (lf 119307280490633) (lf 117661167575174) (lf 3227907) (lf 119307280490633)) (node (lf 56628540203047) (lf 63228026183699) (lf 131953878499386) (lf 56628540203047)) (node (lf 97318524477583) (lf 136903761928345) (lf 97318524477583) (lf 97318524477583)))) (node (node (node (lf 9799024774) (lf 32439284441139) (lf 761941) (lf 9799024774)) (node (lf 3422740499) (lf 1531963) (lf 16174948529) (lf 3422740499)) (node (lf 120409073885339) (lf 14698520779) (lf 3178821) (lf 120409073885339)) (node (lf 11342766217) (lf 7852466261) (lf 11342766217) (lf 11342766217))) (node (node (lf 92919001325703) (lf 837769598330101906) (lf 23757471843) (lf 92919001325703)) (node (lf 117108525703317) (lf 4094124085) (lf 8121131093) (lf 117108525703317)) (node (lf 8117414157133615939732) (lf 15906611405) (lf 3178857) (lf 8117414157133615939732)) (node (lf 102815948431499) (lf 48384350765126) (lf 102815948431499) (lf 102815948431499))) (node (node (lf 13624369291) (lf 1499191) (lf 66528037642343) (lf 13624369291)) (node (lf 118207768879239) (lf 5839069255) (lf 7852630109) (lf 118207768879239)) (node (lf 270353) (lf 663569) (lf 1277980) (lf 270353)) (node (lf 15906218155) (lf 66526426882121) (lf 15906218155) (lf 15906218155))) (node (node (lf 79174434898054) (lf 100617260679318) (lf 1941613) (lf 79174434898054)) (node (lf 7969822186296669536392) (lf 7047028807) (lf 3326231) (lf 7969822186296669536392)) (node (lf 127005338443943) (lf 133605092925651) (lf 1884262) (lf 127005338443943)) (node (lf 96768768655502) (lf 50033349713947) (lf 96768768655502) (lf 96768768655502)))) (node (node (node (lf 2617434119) (lf 63225610002451) (lf 121510733389981) (lf 2617434119)) (node (lf 10134659219) (lf 32989308665882) (lf 63779392733234) (lf 10134659219)) (node (lf 981886983818403986) (lf 119860459298954) (lf 3342661) (lf 981886983818403986)) (node (lf 15637815465) (lf 16443416787) (lf 15637815465) (lf 15637815465))) (node (node (lf 1812062219) (lf 4094074931) (lf 57731273482311) (lf 1812062219)) (node (lf 3691192343) (lf 103916399665309) (lf 134706416484532) (lf 3691192343)) (node (lf 2214813719) (lf 5436399631) (lf 3309933) (lf 2214813719)) (node (lf 12550791339) (lf 119311441649815) (lf 12550791339) (lf 12550791339))) (node (node (lf 95117487743115) (lf 30790016974886) (lf 132506789404873) (lf 95117487743115)) (node (lf 819738705199775878) (lf 5839052807) (lf 7785513020) (lf 819738705199775878)) (node (lf 1482921) (lf 131955422757064) (lf 117659958689846) (lf 1482921)) (node (lf 15906349229) (lf 8120901657) (lf 15906349229) (lf 15906349229))) (node (node (lf 97317584773263) (lf 66524279136281) (lf 16175177901) (lf 97317584773263)) (node (lf 3959660571) (lf 14564270279) (lf 3227941) (lf 3959660571)) (node (lf 100617059360903) (lf 133604958691475) (lf 119861129461846) (lf 100617059360903)) (node (lf 62125695688721) (lf 50033282596890) (lf 62125695688721) (lf 62125695688721)))) (node (node (node (lf 10134610055) (lf 100617462112403) (lf 6241787937) (lf 10134610055)) (node (lf 14161207443) (lf 102816351084699) (lf 134156727894226) (lf 14161207443)) (node (lf 121506572230805) (lf 7315529805) (lf 3342667) (lf 121506572230805)) (node (lf 1400875) (lf 14564368533) (lf 1400875) (lf 1400875))) (node (node (lf 5033385995) (lf 12685058227) (lf 128108608643271) (lf 5033385995)) (node (lf 3691175943) (lf 630857) (lf 66528238960696) (lf 3691175943)) (node (lf 2147696662) (lf 5369282574) (lf 3219847) (lf 2147696662)) (node (lf 1417261) (lf 118761685827734) (lf 1417261) (lf 1417261))) (node (node (lf 139279) (lf 101717107957927) (lf 1080992019110232232) (lf 139279)) (node (lf 3246879176145877778440) (lf 118210990497927) (lf 2031856) (lf 3246879176145877778440)) (node (lf 30239724216359) (lf 63228026200147) (lf 136351656640566) (lf 30239724216359)) (node (lf 26391433527334) (lf 136903762043081) (lf 26391433527334) (lf 26391433527334))) (node (node (lf 7674566190327676371080) (lf 101717107974297) (lf 62129655578704) (lf 7674566190327676371080)) (node (lf 3959644171) (lf 15638077641) (lf 3326247) (lf 3959644171)) (node (lf 819750800968704134) (lf 133605361344659) (lf 136354072559706) (lf 819750800968704134)) (node (lf 97318524493969) (lf 120960977617050) (lf 97318524493969) (lf 97318524493969))))) (node (node (node (node (lf 1138823) (lf 1080961229026328744) (lf 6241869909) (lf 1138823)) (node (lf 1204243) (lf 136901614280857) (lf 16175177905) (lf 1204243)) (node (lf 120407060603027) (lf 6107537483) (lf 3211577) (lf 120407060603027)) (node (lf 7046897705) (lf 5973385299) (lf 7046897705) (lf 7046897705))) (node (node (lf 13356032135) (lf 133603213631667) (lf 5906235424) (lf 13356032135)) (node (lf 86321931657363) (lf 102816283967642) (lf 8121131123) (lf 86321931657363)) (node (lf 121508719730829) (lf 14832771277) (lf 3228003) (lf 121508719730829)) (node (lf 102816082665643) (lf 1761367) (lf 102816082665643) (lf 102816082665643))) (node (node (lf 11476787339) (lf 16443187381) (lf 127558852591782) (lf 11476787339)) (node (lf 100615582834835) (lf 1745101) (lf 16712016089) (lf 100615582834835)) (node (lf 270365) (lf 663625) (lf 1245208) (lf 270365)) (node (lf 7315365933) (lf 5973401673) (lf 7315365933) (lf 7315365933))) (node (node (lf 385039) (lf 101167352135830) (lf 15839543466) (lf 385039)) (node (lf 6789122479188201341064) (lf 126457260597382) (lf 3293443) (lf 6789122479188201341064)) (node (lf 10847144907794660253702) (lf 12470404365078758055954) (lf 136351925076026) (lf 10847144907794660253702)) (node (lf 96768768688294) (lf 1117012018962530504) (lf 96768768688294) (lf 96768768688294)))) (node (node (node (lf 1105927) (lf 63225610018867) (lf 761933) (lf 1105927)) (node (lf 5570224147) (lf 33539064422427) (lf 1085497268139327664) (lf 5570224147)) (node (lf 120409073868947) (lf 120410282221707) (lf 3195205) (lf 120409073868947)) (node (lf 15637749927) (lf 6241820693) (lf 15637749927) (lf 15637749927))) (node (node (lf 92919001391241) (lf 1089971177462849682) (lf 16309346531) (lf 92919001391241)) (node (lf 954862087250813074) (lf 33539064438813) (lf 8121131061) (lf 954862087250813074)) (node (lf 8117414157133615939724) (lf 8707854109071898132620) (lf 3211625) (lf 8117414157133615939724)) (node (lf 12550774955) (lf 48384350765078) (lf 12550774955) (lf 12550774955))) (node (node (lf 13624500363) (lf 31339772796967) (lf 66527500755017) (lf 13624500363)) (node (lf 118209782161559) (lf 6912811079) (lf 7852630077) (lf 118209782161559)) (node (lf 88521223381137) (lf 7583965201) (lf 119857237147676) (lf 88521223381137)) (node (lf 12685025453) (lf 66526426882073) (lf 12685025453) (lf 12685025453))) (node (node (lf 95667109314694) (lf 1515577) (lf 7315497005) (lf 95667109314694)) (node (lf 7969822190145161576584) (lf 5436416009) (lf 3244315) (lf 7969822190145161576584)) (node (lf 100616656707719) (lf 118211795902611) (lf 1966192) (lf 100616656707719)) (node (lf 96218677297294) (lf 50583642456138) (lf 96218677297294) (lf 96218677297294)))) (node (node (node (lf 4764917767) (lf 63225878437907) (lf 121510666338508) (lf 4764917767)) (node (lf 10403094675) (lf 32989308600346) (lf 63779392602162) (lf 10403094675)) (node (lf 981886983818403978) (lf 5436448843) (lf 3342663) (lf 981886983818403978)) (node (lf 15637881001) (lf 14295916693) (lf 15637881001) (lf 15637881001))) (node (node (lf 2885804043) (lf 4094107701) (lf 57181517660230) (lf 2885804043)) (node (lf 5838675991) (lf 103916399599773) (lf 136355885252788) (lf 5838675991)) (node (lf 2214813711) (lf 5033746447) (lf 3285391) (lf 2214813711)) (node (lf 11745452171) (lf 118211661586583) (lf 11745452171) (lf 11745452171))) (node (node (lf 95118293082253) (lf 30790016974870) (lf 132506789404841) (lf 95118293082253)) (node (lf 963853893275631750) (lf 6912794631) (lf 7785381948) (lf 963853893275631750)) (node (lf 1482925) (lf 1728595) (lf 119858981978166) (lf 1482925)) (node (lf 8707709976289488486540) (lf 103972048106303450790821912) (lf 8707709976289488486540) (lf 8707709976289488486540))) (node (node (lf 114908697043081) (lf 66524279021593) (lf 15906480301) (lf 114908697043081)) (node (lf 6107144219) (lf 15638012103) (lf 3309861) (lf 6107144219)) (node (lf 127005875364007) (lf 133605361377491) (lf 133055269191766) (lf 127005875364007)) (node (lf 11216124826914660876304) (lf 121510733439179) (lf 11216124826914660876304) (lf 11216124826914660876304)))) (node (node (node (lf 11208351879) (lf 133602945179827) (lf 5973352481) (lf 11208351879)) (node (lf 12013756563) (lf 103366643826858) (lf 134156727894194) (lf 12013756563)) (node (lf 121506572230797) (lf 14027432139) (lf 3162451) (lf 121506572230797)) (node (lf 32438747504683) (lf 16443482325) (lf 32438747504683) (lf 32438747504683))) (node (node (lf 10403029131) (lf 12148170901) (lf 128108608413863) (lf 10403029131)) (node (lf 5838659591) (lf 696397) (lf 66528238829624) (lf 5838659591)) (node (lf 2147696654) (lf 4966629390) (lf 100065222246416) (lf 2147696654)) (node (lf 3288703019) (lf 118211594469526) (lf 3288703019) (lf 3288703019))) (node (node (lf 3154239499) (lf 101717107957911) (lf 1117020816129196200) (lf 3154239499)) (node (lf 84122774184073) (lf 127007083520135) (lf 3162371) (lf 84122774184073)) (node (lf 56628003282983) (lf 63228026216531) (lf 1523770) (lf 56628003282983)) (node (lf 26391433527310) (lf 119311441666201) (lf 26391433527310) (lf 26391433527310))) (node (node (lf 7674638247921714299016) (lf 136901614297269) (lf 62129655578672) (lf 7674638247921714299016)) (node (lf 6107127819) (lf 15638143177) (lf 3244331) (lf 6107127819)) (node (lf 1035923583082487942) (lf 981902380739747986) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 132503030849705) (lf 120960977551514) (lf 132503030849705) (lf 132503030849705))))) (node (node (node (node (lf 1204359) (lf 1080961228892078224) (lf 6241869901) (lf 1204359)) (node (lf 1812111379) (lf 1116994424628740264) (lf 16175145169) (lf 1812111379)) (node (lf 102814874558603) (lf 6107521035) (lf 3277113) (lf 102814874558603)) (node (lf 11879653543) (lf 6241820755) (lf 11879653543) (lf 11879653543))) (node (node (lf 7305658333200028598407) (lf 133602945163411) (lf 1859683) (lf 7305658333200028598407)) (node (lf 117108257235091) (lf 1548349) (lf 66528306159701) (lf 117108257235091)) (node (lf 6936696433977169445004) (lf 15906513101) (lf 3309923) (lf 6936696433977169445004)) (node (lf 96218878664843) (lf 48934106488855) (lf 96218878664843) (lf 96218878664843))) (node (node (lf 13624270987) (lf 12685058197) (lf 127008761233574) (lf 13624270987)) (node (lf 118207768879251) (lf 14228750536) (lf 16712016057) (lf 118207768879251)) (node (lf 2214797329) (lf 7583965257) (lf 119856968712216) (lf 2214797329)) (node (lf 11879686315) (lf 8120901719) (lf 11879686315) (lf 11879686315))) (node (node (lf 96216999387275) (lf 828762948696850582) (lf 15839346858) (lf 96216999387275)) (node (lf 7969714099905612644488) (lf 1646665) (lf 3326211) (lf 7969714099905612644488)) (node (lf 100617059377319) (lf 12470512453668838203410) (lf 1753174) (lf 100617059377319)) (node (lf 792729753094504590) (lf 1117012018828214424) (lf 792729753094504590) (lf 792729753094504590)))) (node (node (node (lf 1543626759) (lf 63225878454323) (lf 761885) (lf 1543626759)) (node (lf 5570256915) (lf 32439015923739) (lf 1990771) (lf 5570256915)) (node (lf 120409073868939) (lf 13758980235) (lf 3260741) (lf 120409073868939)) (node (lf 12416589993) (lf 14564368595) (lf 12416589993) (lf 12416589993))) (node (node (lf 110511187435657) (lf 1089973376486105234) (lf 16242229475) (lf 110511187435657)) (node (lf 954862087519248530) (lf 4094124077) (lf 136905641320629) (lf 954862087519248530)) (node (lf 8117414155484147122316) (lf 5436432455) (lf 3309929) (lf 8117414155484147122316)) (node (lf 11611234443) (lf 48384350666774) (lf 11611234443) (lf 11611234443))) (node (node (lf 7453250302387237781643) (lf 31339772698647) (lf 66527500754985) (lf 7453250302387237781643)) (node (lf 118209782145171) (lf 56630687899719) (lf 7852499005) (lf 118209782145171)) (node (lf 160532187676712) (lf 132505178579089) (lf 1425454) (lf 160532187676712)) (node (lf 15906250925) (lf 8120901717) (lf 15906250925) (lf 15906250925))) (node (node (lf 1187857) (lf 66524279136309) (lf 1639371844329504812) (lf 1187857)) (node (lf 7969822190145161560200) (lf 7047159881) (lf 3178789) (lf 7969822190145161560200)) (node (lf 127005875314855) (lf 133605361361107) (lf 1982578) (lf 127005875314855)) (node (lf 1450033) (lf 50583642456090) (lf 1450033) (lf 1450033)))) (node (node (node (lf 9597689991) (lf 11289920813158069854226) (lf 121510263619740) (lf 9597689991)) (node (lf 10403111059) (lf 32438948806682) (lf 63228495937586) (lf 10403111059)) (node (lf 981886983751221386) (lf 6241755211) (lf 3162443) (lf 981886983751221386)) (node (lf 15637749897) (lf 14832836821) (lf 15637749897) (lf 15637749897))) (node (node (lf 5033287691) (lf 7852204085) (lf 57181517430822) (lf 5033287691)) (node (lf 3691175955) (lf 103916332548268) (lf 2039929) (lf 3691175955)) (node (lf 2214780943) (lf 5369315398) (lf 3252619) (lf 2214780943)) (node (lf 12550758539) (lf 118761685926086) (lf 12550758539) (lf 12550758539))) (node (node (lf 112710479126669) (lf 30790016876566) (lf 136904835915945) (lf 112710479126669)) (node (lf 1253401) (lf 12027736550504451858438) (lf 7248511036) (lf 1253401)) (node (lf 12081004712) (lf 50033618231379) (lf 126456051843126) (lf 12081004712)) (node (lf 1433647) (lf 136903762043093) (lf 1433647) (lf 1433647))) (node (node (lf 114910844559497) (lf 11511025036863824265240) (lf 131957301805228) (lf 114910844559497)) (node (lf 3959644179) (lf 13490512009) (lf 3326245) (lf 3959644179)) (node (lf 127005338427527) (lf 120410953375891) (lf 131956025983066) (lf 127005338427527)) (node (lf 97318524526737) (lf 120410684874907) (lf 97318524526737) (lf 97318524526737)))) (node (node (node (lf 13355835527) (lf 102816485367955) (lf 6174736464) (lf 13355835527)) (node (lf 14161240211) (lf 103366643826842) (lf 134156727763122) (lf 14161240211)) (node (lf 121508719730843) (lf 14832738507) (lf 3342675) (lf 121508719730843)) (node (lf 32438747488267) (lf 14832803989) (lf 32438747488267) (lf 32438747488267))) (node (node (lf 11476770955) (lf 16443154611) (lf 127008828350631) (lf 11476770955)) (node (lf 5838921751) (lf 178126521466952) (lf 66527433523256) (lf 5838921751)) (node (lf 2147663886) (lf 1712209) (lf 1179664) (lf 2147663886)) (node (lf 4094009387) (lf 1777753) (lf 4094009387) (lf 4094009387))) (node (node (lf 122891) (lf 100617327796375) (lf 1117024664621220008) (lf 122891)) (node (lf 119307280507029) (lf 127008023044231) (lf 3187075) (lf 119307280507029)) (node (lf 56628540153895) (lf 50033618214931) (lf 117660227125306) (lf 56628540153895)) (node (lf 26391433494542) (lf 136903762043033) (lf 26391433494542) (lf 26391433494542))) (node (node (lf 7674638256168252850316) (lf 101717107875993) (lf 62129386946608) (lf 7674638256168252850316)) (node (lf 6107389979) (lf 14564270217) (lf 3309867) (lf 6107389979)) (node (lf 1035927981128999046) (lf 1089988771796639890) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 132503030849681) (lf 990912328639266970) (lf 132503030849681) (lf 132503030849681))))) (node (node (node (node (lf 1204363) (lf 1466419) (lf 761947) (lf 1204363)) (node (lf 1812127763) (lf 1116994424494424216) (lf 16175145137) (lf 1812127763)) (node (lf 120407060603019) (lf 1486237360156401674) (lf 3350935) (lf 120407060603019)) (node (lf 12416524455) (lf 6241853525) (lf 12416524455) (lf 12416524455))) (node (node (lf 84122371432583) (lf 133603213598867) (lf 23757373539) (lf 84122371432583)) (node (lf 99516339658901) (lf 33539064504349) (lf 7852679253) (lf 99516339658901)) (node (lf 8117288054694580748428) (lf 14027432077) (lf 3342691) (lf 8117288054694580748428)) (node (lf 11745468587) (lf 47834326425623) (lf 11745468587) (lf 11745468587))) (node (node (lf 11476885643) (lf 16443220149) (lf 1908841) (lf 11476885643)) (node (lf 100615582834823) (lf 1630279) (lf 1121530463204868280) (lf 100615582834823)) (node (lf 270361) (lf 925777) (lf 102265050841116) (lf 270361)) (node (lf 12684992683) (lf 5973401625) (lf 12684992683) (lf 12684992683))) (node (node (lf 96216999387271) (lf 101167352037526) (lf 15168258218) (lf 96216999387271)) (node (lf 7969822190145161576596) (lf 5973286983) (lf 3350935) (lf 7969822190145161576596)) (node (lf 96218610196615) (lf 120410953392339) (lf 1785946) (lf 96218610196615)) (node (lf 96768768688270) (lf 1794139) (lf 96768768688270) (lf 96768768688270)))) (node (node (node (lf 2617368583) (lf 63225878470707) (lf 121510733455517) (lf 2617368583)) (node (lf 5570453523) (lf 32989308665898) (lf 63779392733266) (lf 5570453523)) (node (lf 981870491076804746) (lf 14698504331) (lf 3293509) (lf 981870491076804746)) (node (lf 11879653513) (lf 14832804051) (lf 11879653513) (lf 11879653513))) (node (node (lf 1138699) (lf 1482805) (lf 1892455) (lf 1138699)) (node (lf 1237015) (lf 4094124061) (lf 134706483601589) (lf 1237015)) (node (lf 8117414157133615890572) (lf 5436432399) (lf 3244397) (lf 8117414157133615890572)) (node (lf 102816082649227) (lf 47834259308566) (lf 102816082649227) (lf 102816082649227))) (node (node (lf 86321394720907) (lf 30239992635415) (lf 13282160193960348811304) (lf 86321394720907)) (node (lf 118209782145159) (lf 6912925767) (lf 7785513052) (lf 118209782145159)) (node (lf 1417385) (lf 132505178546321) (lf 1490998) (lf 1417385)) (node (lf 12684992653) (lf 8120901705) (lf 12684992653) (lf 12684992653))) (node (node (lf 97316511015053) (lf 66524279136297) (lf 16175177933) (lf 97316511015053)) (node (lf 1269787) (lf 14027399367) (lf 3195173) (lf 1269787)) (node (lf 127004935774343) (lf 120410819158163) (lf 2031736) (lf 127004935774343)) (node (lf 62125695688749) (lf 50583642390554) (lf 62125695688749) (lf 62125695688749)))) (node (node (node (lf 11208302727) (lf 102816619602099) (lf 6241853473) (lf 11208302727)) (node (lf 12013723795) (lf 103916399583387) (lf 133605898215603) (lf 12013723795)) (node (lf 1286173) (lf 6241787981) (lf 3244363) (lf 1286173)) (node (lf 8560118009301034123400) (lf 16443449557) (lf 8560118009301034123400) (lf 8560118009301034123400))) (node (node (lf 2885902347) (lf 12416622771) (lf 56631426072614) (lf 2885902347)) (node (lf 5838659603) (lf 103915929829532) (lf 66528238960728) (lf 5838659603)) (node (lf 1812127759) (lf 5369315342) (lf 3187075) (lf 1812127759)) (node (lf 837765199746654346) (lf 118761685926038) (lf 837765199746654346) (lf 837765199746654346))) (node (node (lf 1171471) (lf 30239925518358) (lf 136904835670185) (lf 1171471)) (node (lf 3246879176145877778452) (lf 127008023060679) (lf 2040049) (lf 3246879176145877778452)) (node (lf 1368103) (lf 63227757764691) (lf 131953610063926) (lf 1368103)) (node (lf 26941189349415) (lf 119311441764505) (lf 26941189349415) (lf 26941189349415))) (node (node (lf 6493974569610265067656) (lf 11511308765289616048152) (lf 1974385) (lf 6493974569610265067656)) (node (lf 6107127827) (lf 14564335817) (lf 3211559) (lf 6107127827)) (node (lf 127005875298439) (lf 133605092909203) (lf 133055537627226) (lf 127005875298439)) (node (lf 132503030849709) (lf 120960977617098) (lf 132503030849709) (lf 132503030849709)))) (node (node (node (lf 11208417415) (lf 133603213615283) (lf 6174736416) (lf 11208417415)) (node (lf 14161436819) (lf 103366643761306) (lf 133605831098546) (lf 14161436819)) (node (lf 121508719763613) (lf 15906480331) (lf 3211609) (lf 121508719763613)) (node (lf 1342097980676988938) (lf 16443416725) (lf 1342097980676988938) (lf 1342097980676988938))) (node (node (lf 13624254603) (lf 12685090997) (lf 127558852821190) (lf 13624254603)) (node (lf 47832446984199) (lf 1679561) (lf 16712114393) (lf 47832446984199)) (node (lf 1745010702) (lf 663629) (lf 85772107743256) (lf 1745010702)) (node (lf 7315234859) (lf 5973401685) (lf 7315234859) (lf 7315234859))) (node (node (lf 3154239495) (lf 828762948696850582) (lf 15235375275) (lf 3154239495)) (node (lf 119307280507017) (lf 126458200129735) (lf 3195139) (lf 119307280507017)) (node (lf 30239724199943) (lf 63227757748243) (lf 119859250413626) (lf 30239724199943)) (node (lf 25841342136334) (lf 136903762026649) (lf 25841342136334) (lf 25841342136334))) (node (node (lf 7674638256168252850312) (lf 136901614297257) (lf 132507057856689) (lf 7674638256168252850312)) (node (lf 85232590957988797898440714) (lf 8560262142083443769480) (lf 3244337) (lf 85232590957988797898440714)) (node (lf 3825541159) (lf 1089990970819895442) (lf 3825541159) (lf 3825541159)) (node (lf 132503030833297) (lf 120410617757850) (lf 132503030833297) (lf 132503030833297))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7c629e81f10a99 0xb122bdc3470669 0x3f409c457d85ee 0x1606215843e8aff) (w 0x12da2c1c3db0589 0x9ac13145858892 0x16260c5845c8b0f 0xee22c5c1b103d5)) (q (w 0x3f409d458d8192 0x16460ba84428b1f 0x14022c9c2270011 0x53410a84ed0a6e) (w 0x140612184b2842b 0x165625582a909a1 0x165e17782f70771 0x16660f3804508c9))) (q (q (w 0x166e0a380b10279 0x11022cec2370451 0x9f4071459f82e6 0x168e08380088b43) (w 0x139c28845a58206 0x160a2d3c4f5057a 0xdcc1da458387ae 0x44c00381108b53)) (q (w 0x44e0b982688223 0x15462a883c50ab1 0x534281853909dd 0x16b628482bc8b57) (w 0x139e0a684e709e9 0x13d614e80470535 0x11922d7c375076d 0x26c00445b18362)))) (q (q (q (w 0x16d621584628b67 0x2b22dbc42b093d 0x2b6122839d0242 0x7aa090c1730885) (w 0x1044093424582e6 0xf5c1b583b6873b 0x30c11082628b73 0x16f622882fe8b77)) (q (w 0x16fe0e381d108c9 0x170601e804300ed 0x170e0a781530509 0xa722e2c19305fd) (w 0x136a2e3c237047e 0x55c21b45c98a6e 0x137426d80008b97 0x1376251849289b7))) (q (q (w 0x11c2e6c04908cd 0x10c02284668b9f 0x174e01181e88ba3 0xfe217fc44705fd) (w 0x72c0f345d58216 0x14dc28d45d7838e 0x145629b85148a37 0xffa138c2710add)) (q (w 0x8c1dd453786e6 0xe5416245d9803e 0x17760a982048bb7 0x5ea2efc30f07fd) (w 0x178e13185e1830e 0x172428445e584d2 0x9a2284c2bd0002 0x88c15145c98446))))) (q (q (q (q (w 0x169e2d3814c8bcf 0xeda2f4c2f105c1 0x160c2c645eb86e6 0x17b61cd84988b1b) (w 0xfe22f7c36d07f2 0x127a2f8c3ff063a 0x10f421645f38446 0x17d610c8262887b)) (q (w 0xfaa2fbc4a30975 0xc1428445f9880e 0x10ac24c45fb8606 0xd741aa85088bfb) (w 0x17fe02c813a86ab 0xc42300c0f10271 0xfba301c2c506ce 0x88c24d4605880e))) (q (q (w 0x1826027804c8c0f 0x108a305c1b50bcd 0x9f4133460d8686 0x101c20f460f82d6) (w 0x144628882bc8c23 0xc42309c02701c5 0x112421946158586 0x186605e83ac8c2f)) (q (w 0xed230dc061027d 0x841db461d85c6 0x187630e861f876a 0x984131801f02f5) (w 0x188e16783a88c43 0x4e22fcc3530bf1 0x6341334625817a 0x18a604c82628c4f)))) (q (q (q (w 0x1154315c16d0881 0x12b410d849a8c5b 0x18c61a3841c8c5f 0x8c1704633880e) (w 0x18de21f86358882 0x162621f85890889 0x107231cc30108c9 0x116231dc347077a)) (q (w 0x3f41f744598316 0x143e28782bc8c7b 0x12ca31fc30907ed 0x190624c849f047a) (w 0x94a321c10d07fd 0x2a41d04645817a 0x118402583108743 0x101c210464788c6))) (q (q (w 0x192e22384b68c93 0xedc326c0970011 0x16e606285b88c9f 0x2307c0c70c1d) (w 0x139400044e389c6 0x137e26f800089cb 0x532000c4e10001 0x13bc0a644e189da)) (q (w 0x13be278814c89db 0xaf20a6c4f30299 0x143415e44f18a16 0x137e29c84de857b) (w 0x13c2276c53909d9 0x14d429144f18a72 0x629a800089e7 0xaf2277c53509dd)))))) (q (q (q (q (q (w 0x148427142bd8a66 0x142e290850e89c7 0x13e2274c50709d1 0x141c27244f98a0e) (w 0x141e0a485fe89cb 0x5ea286c25b0b39 0x11342d3450f802e 0x2642f2444d8896)) (q (w 0xe3c2f64521800a 0x126c1c8849e8a47 0x2ec05b84e48a67 0xb242844535827a) (w 0xd4c24e453985a2 0x169e0ab84428b3b 0x17b602c834b066d 0x11d22ffc3610bf5))) (q (q (w 0x194e23386518392 0x17ea32ac01b0011 0x196616886578592 0x70c236850b0a61) (w 0x196e04a80088a63 0xfe404a80490011 0x19761db861f07ee 0x148232fc353076d)) (q (w 0x741dd4521813e 0x12dc0c1844e8cc3 0x128c26746638976 0xed404c837e8ccb) (w 0x114421f46678772 0xd4c1f6466985ae 0x19a621586688cd7 0x1182336c42b0c81)))) (q (q (q (w 0x32c1dc466f8856 0x19ce16b84428ce3 0x19d618b83150669 0xcd401a800d09c9) (w 0x22c1b246778672 0x147233cc3a9075a 0xeb404583650cee 0xc2423046778752)) (q (w 0xdd42d1467b88de 0xc1a33ec3f707f6 0xd619c8335006a 0x22190c32100f1) (w 0xb1c1dc467f86ea 0x19761b9865c8d03 0x1a0e086830f07f5 0x1102342c02b032d))) (q (q (w 0x12ca343c44505e6 0xc743234689848e 0xee2345c42b0cde 0x8e4115468d85ba) (w 0xa7a347c2a3053e 0x282348c1b5020a 0x2741be46938146 0xd4c1d4469587f6)) (q (w 0x1a661a984928d2f 0xc041fd469b840e 0x1a7e11182608d3b 0x1a86208840f0589) (w 0x118423383290ca1 0x13bc27d819e8ca3 0xd428a85ac8d47 0x5e2352c3150a2b))))) (q (q (q (q (w 0x1a9e220843f0046 0x9a413382370459 0xd7c05b83ae8d53 0xf641ea82c48d57) (w 0x10241df841c87b3 0x10fc17886368d5b 0xe54191857c8d5f 0x1a5634a83f68afb)) (q (w 0x8aa358c10307f1 0x1ace14d829f0136 0x17403084e50a31 0xb3c3558339006a) (w 0x1ade11082688d6b 0x3aa35cc2470961 0xd642ff46bb8056 0x1af61ad86228bff))) (q (q (w 0x1afe11181ab0535 0xfda360c379093d 0xb12361c329063e 0x88c14e46c58646) (w 0x1b2602980768d8f 0x6da365c2230c41 0x1a841fd46cd8392 0x29605280a08d9f)) (q (w 0x4f2368c4a309a5 0xc742ed46d3817a 0x1b5e086860a8dab 0x1b661bc810b07fd) (w 0x1b6e15f82c307c5 0x8a21f1c2fb07c5 0x128424e46dd8472 0x1b861bc86b08dbf)))) (q (q (q (w 0x5e2371c38d06fd 0xd6c1d546e5830a 0xbec0c8845c8dcf 0x162621585888dd3) (w 0x1bae00f80990011 0x1bb6232848303cd 0xa8a377c1af053d 0x10ac23346f18362)) (q (w 0x1bd60d981e68de7 0x139237bc06503fa 0x134a37cc0f501f2 0x3ec27146fb846a) (w 0x8e415146fd81ee 0x78437246ff853e 0xe3424c46e58036 0x19c0f44397872e))) (q (q (w 0x1c0e0d8829e8e03 0x12da382c42b072d 0x123421e47078946 0xfec04e83f6887b) (w 0x2ce059813c8e13 0x119c231831f0621 0x1c36113829c8e17 0x1c3e0958093025d)) (q (w 0x194e337842b0ca5 0x1c1435782fb0589 0x12b424d46af8856 0x5a40f14711843e) (w 0xa7c04d829a8e27 0xed437583b88e2b 0xb141ca83f88e2f 0x1c6e11c82b68e33))))))) (q (q (q (q (q (q (w 0x1b8c1dc471d8396 0xfec1c786c48e3f 0x8f411446c587fe 0xb8a390c49f0932) (w 0xeec1db872385e2 0x1c9e1b9849e8e4b 0xdcc24c823d093d 0x1ca4114849e8e53)) (q (w 0x6bc347472986e6 0x1c662f887188e57 0x5e2396c17304cd 0x10fe21f84450316) (w 0x1182397c32908e9 0x1c8a366c4670d9a 0x1c8e1dd83b7003a 0x1a02398c1d108e9))) (q (q (w 0x742224733877a 0xb5c38c47358036 0xee238cc3bb076e 0xe3c1fd473785ae) (w 0xdf239cc64306fa 0x26424e473b871e 0x824154828e8e7b 0x118c18f84668413)) (q (w 0x1d0616783388e7f 0x159a3a1c0630279 0x2f41d547458c22 0x1d260a4853c8e8f) (w 0x1d223a5c47108c5 0xcda3a6c1410102 0x1cc414f474f868e 0x1952398c73f08c6)))) (q (q (q (w 0x19560f381e30082 0x118a38ac29f0e2a 0x31c1344751839a 0x14cc280475382e2) (w 0x96414247558936 0xffa12cc187046e 0x1a1c1704757813e 0x1d66215844485c3)) (q (w 0x1d6e2b482cf0ac9 0xa6a3aec42b0881 0x61c0f1475f847e 0xe3c1bd4761831a) (w 0x1d960d381ea8ec7 0x175e0d185d7053d 0x15123afc2370ebd 0x1c922a2c57907a2))) (q (q (w 0x5c4134457986ee 0x1da620383ec8ecf 0x1dae203840d0a95 0x1db6182830306a9) (w 0x1672385c1b10e15 0x12742b6459d8942 0x1cd40ba81e88edf 0x1dce0b387008ee3)) (q (w 0x1dd600c801f03d1 0x1d2a3bbc47108c9 0x41c1fd4779834e 0xd1c210477b861e) (w 0x1dfe01680e48efb 0xfe23c0c34f0589 0x1417147838212 0x16023c2c37f0cce))))) (q (q (q (q (w 0x99a3c3c2fb05e2 0x11441624789898a 0x12408a478b88de 0x1e3e04e83b68f1b) (w 0x1e461da82f30c39 0x8b23c9c04303c5 0x1e561338261012e 0x7a22ccc1b30b31)) (q (w 0x62c0f447938f26 0xd1c2ab418b8322 0x1e5e05380ec8aaf 0x1dda35cc39b0d71) (w 0x33c3b34777834e 0x1cae003872a8ecf 0x1e6629984b30935 0x1aa2330c0190cc1))) (q (q (w 0x10ac31a479b82e2 0x8e413146358b02 0x1e7e17183b88f3b 0x223d0c01904cd) (w 0x86c1128155034a 0x1e8e0238654834b 0x1e96220868708b9 0x9d23d3c1a703c5)) (q (w 0x10b2276c4ed0a06 0x12c0db47a9892e 0xd520dbc46308c2 0x1cfc23a42cd859a) (w 0xb8422247ab88c6 0x15ce251857285c3 0xa723d6c095021d 0x32c13147af812a)))) (q (q (q (w 0x1d5611187548f63 0x12c23d9c21702a9 0x1d5c14e43918722 0xdcc24c47578216) (w 0x1ed61b9861e8933 0x190a3dbc10907f5 0x7f40f347b9861e 0x1ef621687308f77)) (q (w 0xa8c14f82b30f65 0x1f06111829a8f7f 0x88c34f801f04c5 0x5ac3d982628f87) (w 0xbc42ed47c5803e 0x1e82178c3b70776 0x85c25847a18036 0x5c40f544b18446))) (q (q (w 0x1f262e8858a8f8f 0x98a3a8c7510f55 0x5cc13047cb819a 0xfb42ce84d28f9b) (w 0x1f3e08586548b3b 0x94a33bc2cf0ced 0x1d840aa47d1841e 0x9fc0aa47d38ebe)) (q (w 0x12c29b47d584f6 0x3bc14a47d7808e 0x1642c747d987f6 0x152e078854a8fb7) (w 0xb123eec13b0b1e 0x3f42a547df869a 0x1f8605783b68a97 0xdcc2f882f107f1)))))) (q (q (q (q (q (w 0xbcc17d85a88fc7 0xbbc17b85a885f7 0x16a421c879085ef 0xbec16286d50a46) (w 0xdcc1fc85f10a6e 0x10e6031833a85f7 0x2f412a45a9859e 0x119c3d482a28dab)) (q (w 0x190e321810d036a 0xde4151845f0be5 0x181a2f9c10b0db2 0x162a260c7550982) (w 0x17661b986610bb2 0x1d4236cc30908c9 0x99a3a8c4630906 0x193439e47558f8a))) (q (q (w 0x5fc11a814c8e7b 0x3140648008846b 0xa0c13d80d08f23 0x104a068c0070006) (w 0x1ea6094812500aa 0x80a0f8c1f10ad5 0x63e03e8079031e 0x142a3f2c2230939)) (q (w 0x11ac26a450b8812 0x1d440e8871488d7 0x13560d884630f56 0x144238ac2270d81) (w 0x119a3f3c40b0812 0xf3c30647e9861e 0x142e205850a8c1b 0x1fae0bb80c704cd)))) (q (q (q (w 0x9b6137826d09cd 0x1cb4130801d0c99 0x6440c9818b0f26 0x167c0b984450f4a) (w 0x139e02781248317 0x190a2cfc5d10de9 0x3e426d4643861e 0x1b6623786d88deb)) (q (w 0xdee24f853306f5 0xa4226dc0b909b5 0x942157c2af01e2 0x95a128c26f02b2) (w 0x1bd23f6c1df026e 0x56427086f581ea 0x8243f682ad02be 0x136a104c295051e))) (q (q (w 0xf3c20e44db816a 0x17c02d84e28fdb 0x1fc621582e08fdf 0xf4e278851f07a5) (w 0x147e0e281cd08c9 0xcd23c0c34d0f01 0x144418382cb0686 0x1dd432642cb8a32)) (q (w 0x5cc39682610f26 0x18ae0c9862a8fe7 0x982074c02d01d1 0x163a3fac239047e) (w 0x5943ca47f780c6 0x1fee13c87968ff3 0x1ff615882b302a9 0x162a3ffc2c70885))))) (q (q (q (q (w 0x13ac07f480182ae 0xd4c3a340ff8002 0x200e20384d289d7 0xa8a239c47308c9) (w 0x1c6e0d8829f0e36 0x11ca402c217056d 0x13f40d044738356 0x20260da82a2900f)) (q (w 0x12c2405c4550885 0x9c42a1480d8736 0x203e0d5874a84e3 0x1a1a408c16103b9) (w 0x8040aa416f82de 0x81c148481383fe 0x205e0b68794902b 0x20662b880bd0aa5))) (q (q (w 0x133c26983190a61 0x133e18983ee8633 0x134e0018005021d 0x1e32298c055024d) (w 0x49a387c32b0e1e 0x38a3c6c40f0152 0x9f435d481b814e 0x207616e84428d77)) (q (w 0x207e13c821b0f61 0x1e2410c0a701cd 0x11c40e94823809e 0x11920e9c0530356) (w 0x1c3c09548258622 0x209e10782908e1f 0xfb23f6c3430fd9 0x39a2ffc3ef0bfe)))) (q (q (q (w 0x143a1efc3df0152 0x73c093450f8312 0x16ac13b41cf856a 0xeac16683ac8b57) (w 0xb3409a8610859b 0x17e1e2805f00b6 0x107c20e8133099d 0x17e1e2805f080a)) (q (w 0x77a166c1430a91 0x4c41f6428d851a 0x22267c35b0dce 0x7140aa4829820a) (w 0xfa61f48494838b 0x1e9224ac01f01c9 0x50c300417982f2 0x20ae0a385428c03))) (q (q (w 0x51e0a381430a7d 0x156a29fc3d10ac5 0x14fc2a0482d8b92 0x150600c85c88a7f) (w 0x22417c3470845 0x20ce0668831819e 0x134240bc151102d 0x6d423348358946)) (q (w 0x18c42648478906f 0x11261a384490b0a 0x17a20f7c1ef0299 0x157a1d8c0210762) (w 0x13b2264c54701e6 0x30c2fa44ed8306 0x5b40c884408a8f 0x17d60da80088bd3)))))))) (q (q (q (q (q (q (q (w 0x7c210ac2310429 0x25c3d741f183aa 0x17ce11385f28463 0x74a39ec0050e79) (w 0x8fc3ce41d383fe 0x74e15981d28f3b 0x1c7e330801d0e3d 0x1eaa0e4c1c902a9)) (q (w 0x88400447ab83a2 0x15761e2855c8f5f 0x1fe241cc4010da1 0xdcc1fb47f982a2) (w 0x197e1de865e9077 0x1f2a2aec55d0ac5 0x3342d745638442 0x20f61a387408f97))) (q (q (w 0x99c0bdc18902f5 0x210603181de907f 0x178e11185e30b91 0x210e11080cd0bc9) (w 0x1ada422c4a31005 0x16ee06185bb0bc2 0x32c1db869b0bc9 0xef42b685650946)) (q (w 0x4142a445e1878a 0x1a6e00481430c16 0x1ade134809f0d51 0xa7411086910011) (w 0x20a60808828908f 0xa720a1c1430a92 0x10b42e648498f5e 0x32c2d745cd808e)))) (q (q (q (w 0xf141e885650a86 0x52c07145af877a 0xedc2b2484b8146 0x1512426c3bd078a) (w 0x2bc065853f0afe 0x15160d987e88a7f 0xa8a3f4c14b0249 0xb32427c1b10442)) (q (w 0x8e411d814109ce 0x8ec09644e7845a 0x8ee3358724825b 0xfb2335c2250d81) (w 0x1e7a32fc41f0cbe 0x1b061bf82c1071a 0xa8c14f874b1009 0x1e7e21684d9036a))) (q (q (w 0x150a402c0650f75 0x18442f0c3d10bc2 0x17440da875103ce 0x20d2428c60b085a) (w 0x118c3488469054a 0x15dc216879f036a 0x222bbc60b10a2 0xc6421046919086)) (q (w 0xf3c2b9c573080e 0x11dc30883c5079a 0x1e7e2bb869109b2 0x1e7c41ac84f0011) (w 0x88c378479f8aee 0x1cf42508802909f 0xa9442785e30012 0x15dc3cf8223053a))))) (q (q (q (q (w 0x1b0439245778ace 0x14fc07e865e8d83 0x18441e28565080e 0x167a2bbc5770ab6) (w 0x78a2cfc1b30ea2 0x159a39ec1fb02ca 0x1c39c45778aee 0x1bbc424479f8096)) (q (w 0x21243cf829e8ddf 0xc3c33f85648f3f 0xd4c24784310752 0x12dc20083f907f6) (w 0x1784218c4a3083e 0x222f0c5690ada 0x1f2c1ff8849861e 0x21461de83c50aca))) (q (q (w 0x15a22f0c5e10aed 0x167c00444318862 0x10b42b684310b5e 0x18a604f86288863) (w 0x10c62bb84310bc1 0xfe41fd83791091 0x21422f0c5770862 0x107c1e2856506e6)) (q (w 0x178420085770862 0x15de20685488863 0x17862e7870b0d21 0x24080876b083d) (w 0x15c2424c42d0b9e 0xf141e683cf0ae6 0x136423b85e11092 0x222b8c431085a)))) (q (q (q (w 0x173c2b885738216 0x10c22b8c42d0862 0x4522f0c42d0b9e 0x1d1432d884d013a) (w 0x15c62b884310bc2 0x240818577083d 0x222f0c42d0b9e 0xef41e285650f96)) (q (w 0x10c42b885cf0bc2 0x1af42b64571885a 0x101c32f45e18ad2 0x26c04e849e8cbf) (w 0x5443af86ca9093 0x41427a85bf056e 0x88c0048049008e 0x15941e2874489eb))) (q (q (w 0x21342c384ba8b7f 0x27424e84a1012a 0x210c27a45878136 0x3bc29f865e89eb) (w 0x16fc27a85670c22 0x1c9227ac4310ae2 0x11c376453f813a 0x20922dfc0490082)) (q (w 0xb0c0aa8471034e 0x1274121850102ca 0x25404e826304d2 0x13d42df80090136) (w 0x12762b884d90862 0x10041fb875b0d2d 0x13d62b283c5083e 0xb0432fc3950c39)))))) (q (q (q (q (q (w 0x13d41b983f7082a 0x11c083846508de 0x136421880090092 0x10c42c3849d0ae2) (w 0x17842b344158ae2 0x1b02218c565078a 0x159a24ec82b0196 0x1ea4152856d108a)) (q (w 0x16e416687490282 0xb34218849d0146 0x127227ac4151056 0x20ac21880cb0a7e) (w 0x1a6a218c41509ea 0x1db224ec82b0b76 0x10cc1d485a90896 0x138c29284290eb6))) (q (q (w 0x3f409f80b70176 0x12342ad856700be 0x15a42b283c5005e 0x8ee203823a80bf) (w 0x32c2ad856701fa 0x1054415800900be 0x15941e286228853 0x28c050835306ee)) (q (w 0x127421482250186 0x153441582cd0ad2 0x159a214c431082a 0x2402f80cb0476) (w 0x10540a1882b01de 0x9ac36f84ba80bf 0x9940bd80e28287 0x24c04e884d0286)))) (q (q (q (w 0x153402f809b012a 0x50421884291056 0xa9441c405f882a 0x24e1be879f0f06) (w 0x160c0a1c30b0d9d 0x6a43df417b87b6 0x85c0bd86bb02aa 0x15b404980cb0bca)) (q (w 0x1d24004804f0f1a 0x24e16681411056 0x9d43f382a90da1 0x17dc25b81830896) (w 0x137c27285030946 0x1d6c1d686ab0176 0x15b40178565078a 0x32c2f2417b8ab6))) (q (q (w 0x15a406a824902f6 0x2404984e71056 0x24e20a805f0e92 0x17dc135883f1095) (w 0x30c3a4856d0b5e 0x17c04982cd1056 0x1d6c1d44093882a 0x15941e2817b8aca)) (q (w 0x60e2ef835306e6 0xde411280c30d25 0x20ac04981830012 0x24e20a805f059a) (w 0x24a081c1030011 0x105402f82cd0b4a 0x24e291841280bf 0x122a0c1c6f70e91))))) (q (q (q (q (w 0x104c15f832308b6 0xad402981d1024e 0xdc40b282790f52 0x894050826904c6) (w 0x30c05184f5109e 0xb340fe81830012 0x10540a0882b0e92 0x220c1c4d900be)) (q (w 0xc4c226423b8f46 0x12ac254841d0c0a 0x99620384bb097a 0x9e42b381550372) (w 0x9a4131816504d6 0x26c04a809d109a 0x1d242b481fd0476 0x10540c180ef1056))) (q (q (w 0x1f7a0c1c4d900be 0x17043c6807d005a 0x7f4402804f00ca 0xac3bc81548373) (w 0x8642fb826b1096 0x8ee05180c30142 0x8ec1a9837502f5 0x2421685af0ada)) (q (w 0x1d2416681410372 0x60c26c805f1056 0x894050417b882a 0x30c051817b06f2) (w 0x50426c81b90012 0xb343a4882b00be 0xb342d284150306 0xee202fc4150306)))) (q (q (q (w 0x1438f40238046 0x60e0d782a282f7 0x8ee003810d0e71 0xee2138c2710a9d) (w 0xfb213ac01d0032 0x20542ce430b81fa 0xafc160841286e3 0x10560b081de86fb)) (q (w 0x1a2c21583290125 0x18741a9830a8127 0x159c1be84010126 0xdc607e83708853) (w 0x10da218c0970a19 0x1ec4196854f0496 0x9ac103863d083a 0x15a407e8265052a))) (q (q (w 0x10940cc8371055a 0x92e2b7846108ca 0x92a132c4490ad5 0xc7419483bd0802) (w 0xdf42b3839507ca 0x24c21483950826 0xf74415841e8497 0x10a41de84010496)) (q (w 0xdc61a385748497 0x3921cac2d90b19 0x22214c0a3018a 0xd1c2b5443380ca) (w 0x172401185e28893 0x15a420a854e8047 0x68c0aa444b80c6 0x127614f829d043e))))))) (q (q (q (q (q (q (w 0x202a254c1750e01 0x92c2ad416982d2 0x12ae1c7865e8497 0x139e194831d0b61) (w 0x24c27384ab0825 0x112a273c24b06fa 0xca418e84650332 0x15341be84ab0826)) (q (w 0x552225c09309ce 0x17241f2816b103e 0x6d434888330046 0xca418e847308ca) (w 0x24c1be84ab0826 0x8e12584e70896 0x1f543e185630be9 0xc74232824b08e6))) (q (q (w 0x8c25584130652 0x8e225809306fa 0x14ba049c0b10e85 0x11c3e0424b89e6) (w 0x12ac3c243e58d8e 0x22225c0230c3a 0x11ce1348767019a 0x5f2255c0190f8d)) (q (w 0x16409e44e78036 0x5ee00c817a89e7 0xce227ac04f024d 0x1ffc19c4503858e) (w 0x148e03183388a1b 0x14be19f84050841 0x98c1db823d0721 0xe46078813a847b)))) (q (q (q (w 0x1fe229fc1090f7d 0x1c0694563831a 0x23428445718006 0x5fc0ec408d870a) (w 0xe2c0428508870b 0x114c13e8684810b 0x1484392438b82da 0x8f42634521800a)) (q (w 0x161e1e2841c847b 0x1676072857d0101 0x2022d4c32508c9 0x16be02a812701c2) (w 0x159a2d8c15108b9 0x5142a145bb8dce 0x1786216870a8bbf 0x15ba2f1c0190b15))) (q (q (w 0xd6c1f645e580be 0x18f613c82628beb 0xa4a32fc2810a9d 0x95a0dfc1c3037e) (w 0x162c2a64685841e 0x1a461ad83ae8d17 0xcea349c1a702a9 0x4fa1d3c13f074e)) (q (w 0xccc1d7469780c6 0x1fa34dc3f1027e 0x1682355c067004e 0x80a014c029018e) (w 0x16d2101c15102a6 0x139c0f145a1839a 0x27c11544e783ce 0x1b2e18487b68d83))))) (q (q (q (q (w 0x15a236fc2b102a9 0xf0c28846178c2e 0xd0428846ed877e 0x10342104345868a) (w 0x1bde16783ac881b 0x1f22380c3550751 0x72c0aa471f885a 0x1ce618084668e4b)) (q (w 0x1e4c0f580650409 0x153a3c1c1af0ef3 0x3f42b04785817a 0x128c24845618aea) (w 0x1e7e10782948aeb 0xd923d1c1fb0e25 0xd961d683af0706 0xee2190c31b0641))) (q (q (w 0xfd430f45038a06 0x1dfe0a5877e8f53 0xe523d8c02701c9 0x6142c54395857e) (w 0x17820f3c1b103ce 0x6c40fc80650e26 0xbf42ed45e183ce 0x49217ec0e301ce)) (q (w 0x85c13145db8202 0x88c38f47b784f2 0xb0c23a471f84ba 0xec426384650962) (w 0x1cf438f816908aa 0x1140d7825b029e 0x1e4c0e587828e3f 0x1c7c26b825d0dde)))) (q (q (q (w 0x552377c0410032 0x1cf40f1871f83ee 0x20ac3a14783842e 0x1e4e3d780c7015e) (w 0x96c3d0825d0d15 0x1a423c9c7930f5e 0x16ec2b24691859e 0x16a23d7c56d0b77)) (q (w 0xc3423245a98636 0x1f2605787428f8f 0xb343a4810509e9 0x1bbc0f547df8282) (w 0x6be3c9825d035e 0x131c1d884430f79 0x6bc3e4854c8ddf 0x37425884c68fff))) (q (q (w 0x131a405c25b0152 0x34c055839f07aa 0x96c10b82211016 0x1ef2055c7930006) (w 0x1f7c05587bf08aa 0x1e4c02084d70446 0x34a055c7ff059a 0x65436780ed0896)) (q (w 0x130c3df845708aa 0x1ae4377829f015a 0x1ffc0a082cd0156 0x88c0228041053e) (w 0xc12e825b0442 0x1cc2055c4d70f26 0xec4221842d0b9a 0x1f241cf87de815b)))))) (q (q (q (q (q (w 0x15343c9880d0962 0x64403b40d3835e 0x4143df804f032a 0x1ffc0a082cd0e92) (w 0x131a055c7930156 0x96c11180ab015a 0x34c26b879304ba 0x1cc2055c793036a)) (q (w 0x118a056c1b50b9e 0x86c31e40d38362 0x6be215884881db 0x85e0c385c702a9) (w 0x99a110c43b08b1 0x6c2a040ab8156 0x179c0e3821684b7 0x8c61188008842f))) (q (q (w 0x98c13482170d8d 0xa5c3e742178446 0xe7e1e2841e852f 0x9fc055c0ab04c1) (w 0x354415426182d6 0xf5613c85468763 0x8c21c5c2010715 0x52c2d7423187ca)) (q (w 0x6e60a581b887cb 0x148202fc4b500bd 0x41c0dc443b819a 0x115e1ee87b48373) (w 0xcda0c1c10d0305 0x13fc0f944598d3a 0x5942a641f389de 0x886179822082cb)))) (q (q (q (w 0x454088803b025d 0x4460e781288077 0x189a0e7c5cf0229 0x10408a42f3830a) (w 0x1400380688963 0x50409582cc898f 0x18c0f881da89df 0x13fe062884a83e3)) (q (w 0x156a290c5830851 0x15062b3853d0fb6 0x128625082a51005 0x4a2050c0c50141) (w 0x7ec38f403b8076 0xfec39d83fe83f7 0x11840e484668a8f 0x16be26b85e48393))) (q (q (w 0x1de22e6c6a50669 0xd0c3f346278366 0xea231ec41f0846 0x28c2ed43a9858e) (w 0x19c01386c88bb7 0x3ac12080e48d3b 0x13262a584c88483 0x1faa2a5c0450655)) (q (w 0x14dc01146a58502 0x15e600285788d73 0x1b1e1b483d7076d 0xb5c3c387170d0d) (w 0xe5c32746ef8856 0x108a1cbc3690a66 0x20042ad464f878a 0x166c12a87d100ae))))) (q (q (q (q (w 0x150c138854f0162 0x16c17580848e2f 0x36406b8255001e 0x107c18b859b0272) (w 0x2c41d883d10846 0x15bc2a187170a9a 0xcea007c2710a9e 0x3f4403405b8eb6)) (q (w 0x4fc0dd80fb0dfa 0x20b2042c4151022 0x21409f854f01fa 0x56c0e08214810b) (w 0xa4c0ef81db052a 0xd0c20d870081af 0x1d6c02d87410606 0x3f42c780d7033a))) (q (q (w 0x2dc2a785c90ab6 0x15c2a68085017a 0x159c00c800b091a 0x743ac85690aca) (w 0x96c3c240d78036 0x14f40a4854109e6 0x35e2b280d700ce 0x156c38584970de1)) (q (w 0x14f428380ef01fa 0x19842b3800300ce 0x4c404240d981ae 0x2c02b85670e8a) (w 0x153400c83b9077a 0x1d642b480d701b2 0x159c3b4801b003a 0x21606b866106a6)))) (q (q (q (w 0x4ea06bc3730cc1 0x1bb431140d980ae 0x52419f87408293 0x153c2e4855b0df2) (w 0xc0419d41498da6 0x3bc0a4835307fe 0x64005805701b2 0x35c3ad85690aca)) (q (w 0x6c00e8759010a 0xd4c20d862281b3 0x16c18083f70e82 0x21406b85690aca) (w 0x15c00d801d0eb2 0x197c2b7414981b2 0xef41e280bd01d6 0x5520adc623075e))) (q (q (w 0xbf401481ff04f2 0x46419e84490e9a 0xc041ff87410236 0x5042b4856500b6) (w 0x106c3a041198822 0x4642a780bd075a 0x1d6c0a4815b06a6 0x5043a482cd1056)) (q (w 0x21406b856501b2 0x5400e87590ad2 0x5602b80190036 0x1bc2042c0410205) (w 0x15c02d40d98b26 0x21402dc3ff0602 0x14d43764085802a 0x1d04311833f0836))))))))) (q (q (q (q (q (q (q (q (w 0xde4004802f00ae 0xe8c00a808506a6 0xb341c84085885e 0xb3436941038a92) (w 0x40c2ad85e70a9e 0x40e04280570086 0x40c004837900b5 0x16e21783a3002a)) (q (w 0x15c16683910ab5 0x104004810b0a92 0x16e00a808500b6 0x2f4042c15704ad) (w 0x127c2a782e1040e 0x174400483790cd6 0xe8c02d85690856 0x6bc3f1405b802a))) (q (q (w 0x17443938009012e 0x16c2b280150856 0x1e44415813c8207 0x1f8c29b80af008a) (w 0x46602d856500ae 0x10400480950e45 0x15941b980150232 0xb1200ac10300b6)) (q (w 0x161a02dc7050f0e 0x193c2b74103880e 0x135c19e87490233 0xe342fb876e8237) (w 0x55413582590486 0xb7c071802501ca 0x1dcc3ba80670d3a 0x2a42b784a9004e)))) (q (q (q (w 0xdbc35086b0804b 0x38c081856681c7 0x15bc3c082cd067a 0x52608d834f09ae) (w 0x5240adc5990011 0x504166882b004a 0xf141d184810912 0x1e041a784d70ade)) (q (w 0xcf426b81190236 0x19c2e9858c804b 0x166208dc5b902b6 0x1a020a4c4810912) (w 0x102c2a185150f22 0xef41e783cd07a2 0x15bc1f384230842 0x19242b3415b867a))) (q (q (w 0x52419e815b0383 0x526012856509ae 0x1e041a6811b1055 0x942b281490e92) (w 0x15b2012c4810912 0x49c15280230da2 0x18e41f7411b824a 0x101c08d80ef008e)) (q (w 0x41c3c6411b8ace 0x46e054804f0236 0x46c3c887b10011 0x46e05483d70b72) (w 0x168a0a4c0270929 0xfdc1c6814901c6 0x1d6c18084430d8a 0x103c2918337058e))))) (q (q (q (q (w 0x46c2b281030ace 0x18c166882b0152 0xd3c3c08141067a 0x135c2b784850902) (w 0x38e3a480250a9a 0x2bc21183bd0a05 0x18c32785650e86 0x15bc012854d01c6)) (q (w 0x4f2012c33d09ae 0x38e05780c70bbe 0x2aa08dc38d01c9 0x143cd4149898a) (w 0x85613c881a82b7 0x153208dc3930235 0x5442ee42438de2 0x7a4243844084b3))) (q (q (w 0x56a138c1750e6a 0x1eac2314293818e 0xbae25f85fc85bf 0x4b611486dd0259) (w 0x14942538427091d 0xbf618284e30bf6 0x78602b81e10a19 0xd3616783c50759)) (q (w 0x10321b7c01f0bc5 0xa041314379868e 0xd7405b869a8727 0xd1c1d2833886bb) (w 0x8dc08943ff905e 0x5c40b9805e881b 0x12060e587d28883 0x5521b2c51d06c9)))) (q (q (q (w 0x1e8c0fb87cd0ebe 0x12160b981e30f06 0x78c3e684810535 0x17b429e448182e6) (w 0x1f4c28f81f50602 0x1244251856f0156 0x13542128481040e 0x12142b5817303c6)) (q (w 0x1204111856d0362 0x10432d44818362 0x147c2418204890b 0x1d840b981e308ca) (w 0x91402280650f9a 0x78622381e08913 0x1a2244c4890011 0x4f224ac00703ea))) (q (q (w 0x1bc0388125028e 0x12540aa87f500d2 0x122400380c30122 0x78c3b08057090a) (w 0x2bc3e68173048a 0x20ac1cf406f8226 0x117c2b783fd0802 0x69c3e682e10faa)) (q (w 0x2640b984730aca 0x6cc00480c3012a 0x1592038c11300de 0x16dc3d74091878e) (w 0x11cc05780710122 0x30c2a1809902e6 0x44c03781b30012 0x15bc1e584bc80df)))))) (q (q (q (q (q (w 0x150c2b284470faa 0x31c3b387650886 0x9ac03780210032 0x660b981130f9a) (w 0x7f429e805901c5 0xa3c0e184e080b3 0x15ac14a86f508f6 0x111c25e827300b2)) (q (w 0x12ac0f684430332 0x8bc00587750042 0x5cc11686a90012 0x120400c82070ab6) (w 0x15c1d880b280b3 0x1e5414382f303d2 0x12040b98219012e 0x162037c0d50032))) (q (q (w 0x5cc03786a90ae2 0x12d406a85650902 0xd2c0f0847c80b3 0x15ac037c53d03da) (w 0x1d940f181fb03ea 0x1e5413f8155034e 0x120400c81730432 0x1242038c0590ade)) (q (w 0x109423d828f0996 0x110c2228199088e 0x7b400480210956 0x135c3f9856b0c4e) (w 0x1aa40a8815304f6 0x1642b78071045a 0x64103855b02e6 0x15941e384810ada)))) (q (q (q (w 0x9140fa806e80b3 0x7ec0e281550ad6 0x12042b180190432 0x10942ba406f8a9a) (w 0x189c26b82e10ade 0x1bc116800902a6 0x6410381730ac6 0x1642a182930ada)) (q (w 0x1a4a037c54d0902 0x1fcc0f1823704fa 0x5cc02c854300de 0x69202cc54d0032) (w 0x1fcc0f187710326 0x16840aa406f82e6 0x86c0378191038a 0x640b9875d0856))) (q (q (w 0x14f40a2813c80df 0x193406580650a86 0x8dc35487a1015e 0x640b981550432) (w 0x1c602b848100de 0x54c0fa84c70459 0x158c00c824500e2 0x1aa2038c48100de)) (q (w 0x6cc0e282191062 0x12040b9856300e2 0xcea038c06f0032 0xb1c2b3829507d2) (w 0x64c21281210e32 0x1aa40aa809b0c56 0x6640d380570d6e 0x78c0f48431046e))))) (q (q (q (q (w 0x15b402c80710fe6 0x156c00c820700de 0x662a681730902 0x1aba02cc0fd027d) (w 0x15b2037c42b0cf6 0x1db419a40718eb2 0x1bdc1d783c30836 0x10641f74091859e)) (q (w 0x10142d64099866a 0xcfc20e40b38806 0x1c9c2b640e3880a 0x48602d865c8227) (w 0x15b20a2c003087d 0x8341484147893e 0x18c02c4191854e 0x79c2eb815480b3))) (q (q (w 0x15b20c9c1b10dfe 0x1a2438641a58af2 0x89c424849b0a66 0x836031813a83c3) (w 0x8661ad84a3091d 0x8be07d830507e1 0x15aa11bc0f706b9 0x196419b42458c2e)) (q (w 0xa1e031852304e7 0xa9e33684af0bf9 0x1822170c1f70f4d 0x16d42b642f380ca) (w 0xcd61b9856c860b 0x15b2116c48d0459 0x87c2b6421b8436 0xd2e256856c843f)))) (q (q (q (w 0x15b21aec49b0ad9 0x164c2b643738856 0x8ae246822a8763 0x15b21bfc48d06fd) (w 0xdb42b6436986d2 0xdde1bb856c86db 0x15b2111c2230ad9 0x8942b64227844e)) (q (w 0xf1e29b856c844b 0x15b21e5c48d0859 0x19042b643e98bde 0x1016305856c87fb) (w 0x15b220dc5c90ad9 0x1234333442b8cda 0x10c6334856c885b 0x15b2222c5810ad9))) (q (q (w 0x123434a445f8cde 0x11ee2c4856c88e7 0x15b2240c6e10ad9 0x123435444858e52) (w 0x1256329856c8913 0x1caa24bc7110ad9 0x1abc2b6449b891a 0x129e3cc856c893f)) (q (w 0x15b2254c6350ad9 0x12642b644ab8f6a 0x12b63e1856c8933 0x15b2257c6070ad9) (w 0x1a7c2b644bd8f82 0x131635f856c897f 0x15b2265c7e50ad9 0x1f5c2b644f38e42))))))) (q (q (q (q (q (q (w 0x141e2ec856c8a07 0x15b2286c5eb0ad9 0xbdc2b642fb85f6 0x14563f1856c85ef) (w 0x15b2260c4c10ad9 0x1c542b6451d8be6 0x14d6317856c8a67 0x15b21bdc37b0ad9)) (q (w 0x123435945378de6 0x150624688168a7b 0x15b22b1c48d0ff1 0x12340bd45718cd6) (w 0x8ee246823a82f7 0x15b22bcc8490ad9 0x20ec2b640238046 0x127624e856c8b03))) (q (q (w 0x8f22c4c5e70ad9 0x12342f0423d891a 0x163e2db856c8b1b 0x15b22c9c75d0ad9) (w 0x8c42b64217842e 0x1666246868e8463 0x15b22cdc48d0dc5 0x96c2b6445788ae)) (q (w 0x151e246854684b7 0x15b22d0c65d0ad9 0x1bbc2b645a38d72 0x6be0d7856c8b6b) (w 0x15b202dc05b0ad9 0x12340ad4015802a 0xa4e246829282b7 0x15b206cc0d90ad9)))) (q (q (q (w 0x1b5c2b64397872e 0x1726363856c8b6f 0x15b2246c48d0d81 0x35c2b642eb85d6) (w 0x174e3f8856c81af 0x15b2037c06f0ad9 0x7842b641218242 0x3b6076856c83c3)) (q (w 0x3a2153c2a70ad9 0x52c1ce40e987c2 0x7e40fa8154873b 0x15b63f685fe87c3) (w 0xe361fb838d08e5 0xad22ebc0e100f1 0x8fc14242b58396 0x17661b984d4850b))) (q (q (w 0x68e0a781a309cd 0x139e0ff80530101 0x8d621382350921 0x44c2bc80970a29) (w 0x146c33c4485890a 0x14b433144918b5a 0x109c125846c8af3 0x17d426684928497)) (q (w 0x11b6107835b104e 0x49a067c0cf02b5 0xdea01fc03f0092 0x52c27a415b84ba) (w 0x50401f82cc8297 0xdee1bf8022807f 0x11ca266c2c30822 0xeb227ac2c30612))))) (q (q (q (q (w 0xfbc3b6832d017e 0x2fe20c834307da 0x2aa139c2730671 0x9ee0a9827b0f8a) (w 0x1264162839b0241 0x4861b984310cf6 0xcb63bb873d02a9 0x5c42a285731069)) (q (w 0x53c22e84a88737 0x86c353441988ea 0x8a2218c37302a2 0x164c21881c902da) (w 0x3ec09d443186e6 0x1b7c24e445d80ba 0x1266130815488eb 0x153420d80af0d2d))) (q (q (w 0x12b40aa87d302d6 0x12f415882b31052 0x1144221457381de 0xb7434686eb0c06) (w 0x1f1400445dd8c3e 0x1c622efc1b50356 0x33621d8375019a 0x162e2c581e702f9)) (q (w 0x222f0c3950589 0xdac05245e386ee 0x104c1c782f0814b 0xe3e22a859286d7) (w 0x1cda22ac73f0589 0x178a2f3c2c500b6 0x1d222f1c3b70d1a 0x117c3a281410642)))) (q (q (q (w 0xcd4261847b08de 0x111403883bb002e 0x1cd42da83bd00b6 0xdcc001868d05ba) (w 0xddc1cb842a802f 0x10c21cbc373000e 0x5e2114c2290b62 0x6cc11484a702a2)) (q (w 0x179c15f873f063e 0x241b984f306d2 0xeda0bcc017072e 0x8a602d85e706d2) (w 0x2418f883702f1 0xe5c114837308de 0x1ec0f84179802e 0x10c42f4819500f7))) (q (q (w 0xdcc2e884a702aa 0x55c42041958a9a 0x5e40ca81510f4a 0xc9401e854d08de) (w 0x6cc0d681b508be 0x5c1cb80090096 0xdcc114873f0332 0x18b429a81548097)) (q (w 0x62403d417986e6 0x17440aa838f030a 0xfb42af407b86e6 0xb3426480630fba) (w 0xd2c1ae812d0ed6 0x5e4279835300f6 0x11842a6846f064a 0x6cc0d681b50b46)))))) (q (q (q (q (q (w 0x1c2e7803d061a 0xdcc114873f0332 0xddc175403d8096 0x12c01e80090bc6) (w 0x16cc089403d802e 0x1cfc01e85030a2a 0xf61b980170452 0x1422025c27b0931)) (q (w 0xfac1f880310cea 0xf241e085fb0676 0xffc09e403186b6 0x117426d80b280f7) (w 0x2ce211841f0686 0x189402b80ef0325 0xb74038412d8da6 0x14f200bc017003e))) (q (q (w 0x131a0bcc2b30356 0x1cc20c2c1e70b1a 0x6d429b83730092 0xeb419884228093) (w 0x79e06282f0832b 0x7c619e81ed0101 0x89606182250725 0x282114c0c5076d)) (q (w 0x15cc2c442dd86ee 0xbc61bd876285d7 0x153a0bcc15302f1 0xfe218fc55b104e) (w 0x9c1904331866a 0x12b411882628643 0x172c0f5434b8446 0xd760d9859f084a)))) (q (q (q (w 0xa4614780370521 0xdde1f080a70fd1 0x13ca05fc0bf0205 0x19c219437b86e6) (w 0x1aac0278008871f 0xb34415814100fa 0x1d243c08749071e 0xf260578256871f)) (q (w 0x4cc37384170be9 0xb3c19d43ff826a 0x10ce396854c8863 0x1cb20d8c1b10a99) (w 0xc54210440d881a 0x156a230c33f066e 0x199223dc56701fa 0xf342d64499880e))) (q (q (w 0x117622e84db0166 0x1d22253c2a5104d 0x9c12041f583ea 0x7f41c744c38192) (w 0x132626d813e871f 0x1322279c0c90c25 0x5640af84e10dea 0x76c0ee819d0336)) (q (w 0x132616b82c4833b 0x160a281c5830a19 0x142628683350d86 0x1fe03f832700ed) (w 0x20ac3a483210b05 0x35c25581410b02 0x1a841ed882a81af 0x35e16684ab01ae))))) (q (q (q (q (w 0x20ac16683950d41 0x110c1e586cc8643 0xfd400e801b0006 0x19c08480d70cc2) (w 0xb342c1805500f2 0x1d2441580270282 0x35c23f86e881af 0xc8433083f50656)) (q (w 0x15403c808107ba 0x9c0a082cd0b06 0xb3206bc7491056 0x4ac05382b50d96) (w 0x15404080d7073a 0xb3419081410b06 0x35e4158749004e 0x204095818d0e49))) (q (q (w 0x55416c85c48643 0xb6602a8053058a 0xb641cec27500f1 0x130c07280eb0152) (w 0x1d24064802701ae 0x35e0a0882b059a 0x1d240a080270739 0x2a416c439d9056)) (q (w 0x9c26180eb01ca 0xe7441580c90e92 0x4ba16cc2cd0282 0x29c10a84f3050a) (w 0x324273820102aa 0x504013808107ba 0x1d24166858300aa 0xc84133428585b2)))) (q (q (q (w 0x14001825b022a 0x19c04082030036 0xb3402a814100f2 0x15c40840038e92) (w 0x6c01e85688037 0x133414280030a9e 0x35c002866102f6 0x153404081ed0192)) (q (w 0x504013807900ce 0x1d24166858300aa 0x20aa001c82b05b2 0x71200dc749004e) (w 0x35e0f481eb031a 0x3ac0c681c50b51 0xe54162807f0986 0x32407280a904ea))) (q (q (w 0xc166882b0036 0x136200dc1410e92 0x1d241eb878107ba 0xe001882b0036) (w 0x19ca00dc2cd0cfa 0x1b94408856908a2 0x2042a6805703da 0x5043c0838f00f2)) (q (w 0xb340018009009e 0x9243a4882b005a 0x11f416382fe80ff 0x20402b81ed0672) (w 0x169c2b440e580f2 0xf2208ac81103ba 0x5ee10483b903ae 0x4560bd80630229)))))))) (q (q (q (q (q (q (q (w 0x170414782a506ed 0x4542a682f30332 0xd1c07282f905de 0x504107807f0ad6) (w 0xc004804f0ab6 0x1d24415802d059a 0x55428f808080ff 0x32c10a86bb0b2e)) (q (w 0x103c0a0807f0a9e 0xb402784110b06 0x168c3a4882b0d42 0xc00481070036) (w 0x160c3bf407f859a 0x1fc06280a30d42 0xb34415801b0822 0x29c15a401b8e92))) (q (q (w 0x1fe027814b0256 0x1044350802d0a41 0x4a411c811081cb 0x28c1ba80a101ca) (w 0xc0a0830f0012 0x16943a482cd1056 0x6e00182cd0036 0x28619c81f103b9)) (q (w 0xf8403a80d10f2d 0x794182817c80eb 0xd440938325008e 0x1dc015802d01b6) (w 0x20ac0a0806500ea 0x1d63a482cd009e 0x49a03bc0470a6d 0x1cc16283230f1e)))) (q (q (q (w 0x3140a084290efe 0x148c00c40738146 0xb1c17181af063e 0x6c23d833d0006) (w 0x4bc152812707b6 0x5042c183270afa 0xeec166882b0146 0x15f41938127013a)) (q (w 0x31405180730b06 0x1d24166882b0282 0x6c319856680e7 0x1d243c0856b077a) (w 0x1a8c0bf825681a3 0x1e7c3e881bd0466 0x153c18f820f0d2e 0xdfc1db80af0196))) (q (q (w 0xc9422f801b08f6 0xbbc17182c50636 0x24017855b1056 0x396068800300e6) (w 0x15341b981b30e71 0x159c09f806307e2 0x1cc004801b08f6 0xd4c1dc80af0006)) (q (w 0x41e07280d1076a 0x119c2b784250489 0x6cc180833300ea 0x4fc03183f10a9a) (w 0xed40578353020e 0x11ec2b380230772 0x243a487810036 0x394338800300e6))))) (q (q (q (q (w 0x394216882b01a2 0x17ea039c01b01a2 0x2bc1b083cf0c36 0xc2c1f7841d0ade) (w 0x159c20084d706d6 0xedc065831e80eb 0x156c415830b06a6 0x50401d82a5080e)) (q (w 0xb3400d847b0ace 0x6c23d855b00ea 0xf5c1c082c30b72 0x1d6166882b0152) (w 0x16e401d84a10741 0xd4403a802306d2 0xb0416183d70152 0x20ac166856700e6))) (q (q (w 0x1ce19e801b0282 0xafc16182e30859 0x11a41e580030c8e 0x6c2b3856f0932) (w 0x7f40ff81b680eb 0x1614223856b0916 0x1cc03a83bd096e 0x11a425187490796)) (q (w 0x159c2b4856f0932 0x3140d240758036 0xcac237826481a3 0xef42c1856f061a) (w 0x3963a4804f0ad2 0x20403c84b100fd 0xee417182f5020f 0x8c039814101ca)))) (q (q (q (w 0x344004804f0036 0x1d416680031056 0x20442a640e58e92 0x1e40f683e100ae) (w 0x13c05380db0102 0x159c1a98768822b 0x4a406f861c8253 0x3bc2588079005a)) (q (w 0x32c2a78115024e 0x15a4004804f01ca 0x1cc00181410e92 0x34400d8023059a) (w 0x14c203ac82b00ea 0x16e41db82c5013a 0x1f2072c0c50146 0xec0a582b50962))) (q (q (w 0x4542a74129809e 0x41a08ac1410196 0x4541dc4107809e 0x15a425882e3024e) (w 0x41c016804f07ba 0x6c16680030012 0x1cc03a87491056 0x80c09441158282)) (q (w 0xee40be80db03d6 0x1fc02382e30ce2 0xac016811500fa 0x20ac1ee801b020e) (w 0xc004804f09ae 0x1cc03a8749059a 0xdf422540478282 0x20ac1ee801b008e)))))) (q (q (q (q (q (w 0x1dfc171404780ea 0x11c06280a30772 0x20ac166874907ba 0x1192023c00300ea) (w 0x49411f8155038e 0xedc073802b013a 0x28c06281410852 0xef4325848a80eb)) (q (w 0x100431d856b03fa 0x13b208ac56f0946 0xaa403184b7033a 0x199436881ed0386) (w 0x1534035807d0bee 0xf742b784a3022a 0xc740118075077a 0xb142ad80550652))) (q (q (w 0x1cc00d80030282 0x10042dc800701aa 0x52e1ed877e80eb 0x2620bdc4690931) (w 0x6bc0bd832b0602 0x159c2b783bb058e 0x49c1ee80ef013a 0xb1403a805501ca)) (q (w 0x1cc00d81410296 0x28c02385b9018a 0x153203ac2cd0e92 0x8842444099900a) (w 0x32c3388281047a 0x11a4176847881cb 0xfbc181863907a6 0xfb4318819906b2)))) (q (q (q (w 0x12d4072854f0f3e 0x35426c856b0892 0x8c20085670ab6 0x1d400d847b0746) (w 0xd4c3f0813e81cb 0x15bc2b683ed00c2 0x52c26b80e48297 0x159c200802308f6)) (q (w 0x8fc09440e58036 0xdfc05480e70076 0x6c0a080cb076e 0x243a482cd00e6) (w 0x4a6072800300ea 0x49c01d80ef094d 0xedc06d81068077 0x1cc0a080a906fe))) (q (q (w 0xb3400180750012 0xec00d80e50e92 0x6c0a081290a9e 0x1d4004804f0ab6) (w 0x3943a482cd0006 0x41e0fe854c8077 0x504093803f00ed 0x1d4004804f008e)) (q (w 0x3943a482cd0006 0x10c29b40778076 0x50406d8079008a 0x24027804700e6) (w 0xec3a4800300ea 0x3aa01dc2cd00ee 0x36e0158081031a 0xad40e8854b00f9))))) (q (q (q (q (w 0xb5c16280db02aa 0x1cc0a0803b0772 0x1d4004804f008e 0x29c07287490006) (w 0xee16680770152 0x55416281cd0e1d 0x1e403e802b005a 0x2a401d84ef0962)) (q (w 0x13c0728077014e 0x50416687490012 0x1d4039801b0006 0x4bc25885d68077) (w 0x1d24166814109de 0xd1c1a1831880ef 0x15341f683590a46 0x49408a82c701de))) (q (q (w 0x50406f80e10776 0xb1419484010e92 0xb341ed84a307ae 0x28206dc3dd0ade) (w 0x11ec34b856d0022 0x49406e83bb058e 0x15c03284b10a9a 0x8c17880db00f2)) (q (w 0x1cc0a080770802 0x15bc00d856707ae 0x1d4004804f07ba 0xec3a482cd0006) (w 0x20e403f83e48023 0x1de3a482cd0282 0x11402184b10a6e 0xb1400d804700e6)))) (q (q (q (w 0xf742b783d707b6 0xec00180750012 0xcaa021c011054a 0x1d24166804f007e) (w 0xfc08e8076807f 0x37c070803d02f6 0x44152804300f2 0x24162856f009e)) (q (w 0xf7416687490ace 0x1d401d83d707b6 0x1cc00d80030282 0x208a008c82b008e) (w 0x2401682f7008a 0xf1c2f881e70d42 0x50408483350662 0x1d24166882b0006))) (q (q (w 0x8c095401b8022 0x440a08105009e 0x40405182dc8077 0x4400180090762) (w 0x202201fc2cd1056 0x44166803f020a 0x95c05a80008087 0x6ec0d082d309f6)) (q (w 0x58440884150142 0x14dc2a680570ad2 0xbc0a082f3009a 0xbe3a482cd009e) (w 0x1e417785f90769 0xc340228583058a 0x10c103802f0602 0xacc15881550056))))))) (q (q (q (q (q (q (w 0x20ac14481410076 0x1d24027801b0ace 0x414202854f036a 0xbe00882cd007e) (w 0xbc05480230fbd 0xfc008801b1056 0xac4092401b859a 0x8ac1504023814e)) (q (w 0x2408281a9108e 0x54c02982b30bb6 0x20ac00880030282 0xbe00d8749059a) (w 0x50c3e3817b0acd 0xf6c1ee85830ade 0x4441581050036 0x166400d403b859a))) (q (q (w 0x441668105000e 0x6c06586ba8037 0x20ac3a4802f02aa 0x414011803b0282) (w 0x504008882b059a 0x167200dc011036a 0x55401584ff031a 0x3140518023024e)) (q (w 0x50400d80090202 0xb3441580110006 0x29200dc02f0e92 0xac1628155043a) (w 0x40406280a30efe 0x15400485830a42 0x1d24017801b009e 0xc0a0882b059a)))) (q (q (q (w 0x9440cf40038022 0x136c27184e109fa 0x209c0c880330556 0x3c405c80b50f3e) (w 0x4610786010722 0x60008517060d 0x6e2bf852f08b9 0x1414156846b0579)) (q (w 0x1bea011c2770b56 0xeaa011c0230466 0x1be2015c357077e 0x6041c2402f80c2) (w 0xee0fb854c8067 0x4f201fc1690a99 0x4b42a64043832a 0x11e0c9854c808b))) (q (q (w 0x13623a82b30939 0x124202ac5d90a99 0x108c33a84090686 0x3e409f4073883e) (w 0x58c27b84df00ba 0x83c3e8825704de 0x1de141882080eb 0x1ad203fc0bd0d09)) (q (w 0x1df41a382cf0cea 0x2960fb81a28143 0x1fca062c0d70e59 0x3ec1aa40cb8502) (w 0x5cc20680c481b7 0x108419783ee818b 0x2bc02b80c481bb 0x372062c1390276))))) (q (q (q (q (w 0x11ec06ec13b080e 0x6fc12540df8ace 0xfc418184990432 0x156c2b7835b01fa) (w 0x37c00185650ace 0x22070c477085e 0x167c138855d072e 0x3841b980fd0c22)) (q (w 0xf42ae40dd81ba 0x1d0c3fb80af0c22 0x37607080dd0a9a 0x4fc302832f0205) (w 0x15bc07e854f017a 0x75400c80030aca 0xfb43f6876c81c3 0xc2b284070c0a))) (q (q (w 0x3842a680590176 0x15942ad856f01fa 0x3762b380dd0006 0x2bc05e803d0ac9) (w 0x834062854c81c3 0x6c1e780b2818b 0x159c2bf80c50a9e 0x9ca00dc55b08f6)) (q (w 0x15941a383ff0806 0xdcc0c540b38006 0x6e00d856e818b 0x4d402e85390759) (w 0x38c20e840304e6 0x159411b8347078a 0x3742b585670006 0x108200dc01b0ade)))) (q (q (q (w 0x13f206ec33f0816 0x142c2bc40e389c6 0x164c2e782fa81cb 0x5c089825d0c9a) (w 0xc62078c373007a 0x107c21083cd0946 0x3bc1fd860d0802 0xed2080c56f041a)) (q (w 0x1a841ed82d70d32 0x83c25182af0a92 0x22082c55b0a9e 0x6643bd86d90bc2) (w 0xd9c15787d90a92 0x6c082870907ee 0x156c2a7820f0ade 0xf1405e8042820b))) (q (q (w 0x3c08281158aca 0x6c08080190a9e 0x123a080c4770ade 0x109c16a84a506ae) (w 0x1be429385130a22 0x118430684390026 0x4e031820d0e86 0x1e442ee867f076d)) (q (w 0x153c00781150b06 0xc2418780130032 0x6c21781010602 0x14e2007c56f0ab6) (w 0x1cc07c80f50812 0x18c1068461083e 0x643c280428027 0x4842b283c50026)))))) (q (q (q (q (q (w 0x156c00d83e7001e 0xb1c291400f8ade 0x19fa009c0190ce2 0x1dec3c883b70d1a) (w 0x4c2a780110a92 0xf4420085650a86 0x20bc2108119077a 0x11242b7855b0036)) (q (w 0x1592008c00f0ad6 0x6c07880138232 0x10e008800f0892 0xdcc02184850025) (w 0x6c00784490022 0x10640a781b6801f 0xc240bb86870f4a 0x15c407886cd0012))) (q (q (w 0xdea008c0c506e6 0xdcc1f4836d035e 0xeac1e085388027 0x3d41fc8353075e) (w 0x10e34b80ef01f2 0x10c077834108b1 0x9c08d40c58d2e 0x40616d85bc81e3)) (q (w 0xc6405783570755 0xe2c0aa8587042a 0x41625183c50c62 0x45625183190b0d) (w 0x4142a780bd0056 0xb42b5834f09ce 0x1004350863105ca 0xf143a4882b0282)))) (q (q (q (w 0x452082c0030aca 0x45615c82bb0816 0x123c1c68301074d 0x18dc054842501ce) (w 0xd3c27340a9858a 0x2a4016821502aa 0x45402180af0262 0x17dc25b826b088e)) (q (w 0x641c580630946 0xf143a4882b0282 0xb3408284f50aca 0xc00d855b0ade) (w 0x1d2054c477001e 0x454168835f0086 0x2f41e286190926 0x2a42a784a3041e))) (q (q (w 0xc2b2842f08ee 0x156c2b782cd020a 0x22021c01b001e 0x11cc38483f701e2) (w 0x31419b80af0602 0x1d24415814100c6 0x1d2054c0030aca 0x18643a382d106be)) (q (w 0x2a400c854f017a 0x1dec021856b0892 0x156c00d842f020a 0xc2b283c5059a) (w 0x1112021c00f0ade 0x117c24a878b0752 0x1044215835307e6 0xc2b283c5081e))))) (q (w 0x1b240aa40758ade 0x2a61c587fb1026 0x3162a784eb06f5 0xf140a0806f0152) (w 0x542b780030aca 0x12043bd8009004e 0x6c02182cd00ea 0x1be007882b0e92)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3320756248072293531654),(1,1761313),(7,136354945515552),(8,614090803558107646739518406770),(9,8523382167482679083122),(10,14698012786),(11,127008022519922),(12,15503646766),(13,136354945777850),(17,297133417821719698442601955352),(18,1974481),(20,6752269527285920596103),(21,63227757764630),(23,224854087524367),(24,299616249482084236729788809222),(25,31339235852329),(26,1486237360424845382),(29,132503030833198),(30,127008022642802),(31,1121523314097201198),(33,136354945515635),(34,842220962765455392),(35,102814673125422),(36,1080990916712423538),(37,1121499123834781831),(38,6899870505871676227698),(42,1080990916712218670),(44,50031738871830),(45,127008157302898),(47,126456119214201),(55,136355616972986),(56,127006881923186),(57,4206263021156591779872),(58,74961924207284987353776161),(59,75263602079690012673384598),(61,62128245702670),(63,517961789863288870),(66,91812912316438),(70,28110587807869520008265734),(72,3800439154581228929030),(73,30239724142617),(76,1085460978416574510),(80,4243260100341979078688),(82,8892366574258851537069),(85,1121499123901980838),(86,131956563468427),(89,4243260094844487606290),(95,36573363747128547328925722),(98,69822329091275658973872215),(101,9187518980838405824665),(102,8080642278821660410003),(103,7932937721842857205875),(104,1035946122064060530),(105,129757540212911),(107,833264898855452814),(108,6899870498173819601010),(109,27506272503542194532212742),(110,630816),(111,14631256096),(112,127001243869207),(113,164378196393990),(114,36574286192426872751194184),(116,75263048690874751508447377),(118,824258247879999602),(127,27202970889757340920266758),(128,72846304000435343800205447),(129,66526561099856),(131,132503030603822),(136,66497783078335928956305556),(137,1017933926738837618),(162,8523413684433464967307),(163,124258908258418),(164,1121524412870746278),(166,222104838832168),(173,559614792110191595643278082162),(178,100616656707630),(183,1040455772226789511),(188,842273197487530099),(193,986391134678147211),(194,8043622685486292820083),(199,594274089419844137426158207116),(215,127003996086386),(216,12550758446),(220,72845861093901949281116299),(224,14630387744),(228,124258371403944),(231,1017933375036678290),(233,1085470326144606353),(240,1117016964952383602),(247,14905478146905801613352),(249,4132304886632550826000),(250,97318524526625),(253,132503232192687),(260,265742617940451370),(262,3154378778),(266,55315034689386229911437448),(267,842273745968218226),(269,100617462112370),(271,102816485367922),(273,102816619585650),(274,1121496922798055538),(275,102816350888050),(276,972895731106128019),(278,837768498751094899),(279,6107578379),(280,6936818045460558168178),(282,1000362545920833692255079727143),(283,6107619347),(285,8080637785668265795699),(288,7969808679346279465096),(289,102816283836462),(300,131953543487632),(304,1121499123834757255),(310,1842038771873669164),(313,3357699280767576850446),(317,1121499123834855559),(323,3357699280767577088018),(326,2176945510119796596750),(328,32989308665867),(329,6863013050369298194547),(331,8080525187430506422427),(339,1117019715275235442),(346,103916332548273),(357,15053007084392274296842),(358,1277985),(367,131956563484842),(368,132502896615590),(373,842273747042017394),(382,284757040001714394091854381062),(386,129757875617906),(389,50583642456123),(396,4280149078842054156360),(406,8892240471270127689898),(410,120410953375858),(418,224307956056145),(421,846779546632380530),(422,66527366406166),(430,788208009444384838),(434,123314639863712781514752018),(438,120410819158130),(439,102816082485383),(440,131956025802833),(441,15504007282),(444,7583563805),(453,8892371075658583056529),(457,1121496924475826326),(458,118210990121095),(461,8338914712451731021991),(463,66526628208672),(472,842271545871089778),(485,15436898419),(490,100617461899411),(492,136903762043084),(495,75263491412736369298186390),(497,1117020815256895700),(500,1017933926604423282),(510,1117016966630621298),(522,463901001343385614),(525,842273746773524594),(536,56630687907854),(537,1040432681274490926),(541,1035946124077547667),(542,124807925784691),(543,8523413684433464967302),(544,100617059360889),(548,1966161),(550,36573880323514957748928556),(554,124259042656426),(555,9187464955233519591538),(558,36573363693077105463263255),(566,4243161012352003268634),(573,14631256091),(576,990912325082046578),(582,950359589014364275),(587,1121520564580032626),(589,6899902034917157068915),(591,1040450825297166450),(596,1044962121505898610),(598,842274297670066290),(599,1099002566443196530),(606,846779546565165170),(607,842274297670320242),(608,1017916332539568242),(610,846779546565189746),(611,9866182799),(612,1040449725651321031),(613,1098993770350174322),(615,4243165518152600313889),(617,119857237680263),(618,131956563468463),(622,66528171671602),(625,222652312666118),(626,224851335921670),(627,72845455256526777952116872),(628,3350807),(631,990895282450432033),(632,216059672625224),(636,3350823),(640,136355885252793),(641,8080642290365123182706),(643,8080642281020750618738),(644,8744743097464490475634),(645,27179851848),(647,126455515504777),(648,224306009833544),(650,986406526230118514),(653,3187027),(654,986391135013462130),(657,5369282607),(665,1017933924859535474),(666,1121520564311597170),(668,3210111812980367835146),(670,6936818044912748806259),(671,8080516178031825715357),(672,8523233532751855820915),(674,124259512213643),(675,8080637785666051260531),(680,1117010367546597430),(683,131953609809974),(688,1080983769819512859),(689,6863017558368448749683),(696,1017933924591100018),(698,66528171802674),(699,1278045),(701,7583907910),(702,14832836817),(705,119311441690777),(707,66526628208720),(708,842273747041992818),(709,8486344547104015368326),(711,127007687327858),(712,1044962120431952007),(713,127558852329586),(714,66527701721141),(716,6899902032168378056819),(717,981904029939548275),(719,15168037003),(720,990912329042026610),(727,132506587684998),(731,986391135013396594),(733,981902374229180438),(735,132502896468107),(737,136351858475181),(739,102816753819802),(740,968391028141899890),(742,3431499767861297610822),(743,15167873163),(745,1040449172807925874),(746,990912328639144083),(751,6899911046515599401106),(754,136354878382214),(762,517964540790104090),(763,66528171720760),(770,6107512858),(774,8120770592),(775,100616656593031),(776,6107627552),(778,119861063278730),(780,48384350666807),(781,1745010695),(783,118761685926023),(784,8486331036855090659496),(786,47832447057946),(787,8855225379884650250379),(788,116010826260627),(790,1121523315976364201),(792,7584055384),(798,27381137440),(799,120960977617101),(801,126458535567499),(802,47832514355250),(804,6107562016),(806,98416425255046),(807,66526292607008),(808,131956563747018),(810,792729753094414482),(811,27506272508045244336586758),(818,66528171884636),(824,972895730301067417),(827,34458186293668466460885072),(829,132506319544525),(833,120960977428619),(835,127008761258150),(836,136355885252797),(837,102815478431790),(840,517970588104056854),(843,3154329622),(850,1121523313090437255),(854,5839167568),(861,65288746528717261354746001),(862,517970588104065111),(869,990912328303599773),(870,1017924578943811722),(871,986399382491603098),(872,66528171753532),(873,47832447057934),(874,47832514355238),(876,132505849667754),(877,136354006221005),(883,517963990832963606),(885,116009685147786),(891,56630755123222),(892,224854087524358),(894,222657211752454),(895,102816485294234),(897,103366643802266),(899,66528171851864),(901,1017933375103950986),(905,1040428282691272873),(908,8523382168583801094294),(909,842269349129715866),(910,103915862761628),(919,131957301944492),(920,1080988167933608090),(921,118207567044679),(926,1085468127255675049),(927,15168282794),(928,56630687957006),(929,3154378774),(930,14630453280),(931,48384350765111),(932,1179681),(933,132506319167658),(935,7583907854),(936,15168053418),(937,824256600088977543),(938,6899911046515666370695),(939,986399381686542483),(941,15436791879),(943,102816753819818),(949,14631010397),(950,3357699280217485934598),(951,134154512908402),(957,120960977182859),(958,7584055328),(960,132505379938449),(961,72844680538322124993282214),(964,1121524412602171542),(974,103916131229846),(977,1085494515534741673),(980,8080646800015419990151),(982,981870491076845706),(985,842273747646120104),(987,842273747780182166),(988,120410617634955),(989,1085463728873414798),(997,986407080079843475),(998,1040432681274720431),(999,8080516174183870578843),(1001,842274846889312426),(1011,27381178440),(1012,56825306493165181198278796),(1015,222654258888719),(1022,103916399558813),(1027,1819486138248028170),(1031,132506319282349),(1032,463901001410535438),(1036,981902378725490711),(1038,1044962121572728967),(1043,517946946456313882),(1044,102814874558598),(1045,1245217),(1047,7584022560),(1051,124258371461259),(1054,62129319895054)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2554808,get4 s2554808 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2554808 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x120403780110189 0xb3400d80750ef6 0x3c0018565078a 0x18f2007c0430ade) (w 0x3743068511079a 0x4f401781388023 0x2e405a84e48037 0xf3c18c401b8036)) (q (w 0x101c3248611079a 0x2c2f2854e805f 0x3d400884e50036 0x3c2b7855b01f2) (w 0x10d416386708087 0x534136817f0a9e 0x159428587e70a86 0xef41e283cf07a2))) (q (q (w 0xab422684b9096e 0x13442ca840b0812 0x1be251855b0cca 0x4402e821309c9) (w 0x11a42318199052a 0x4e409d800d00de 0x15a42ad83cb0086 0x99a006c00f0ade)) (q (w 0x110406b40438882 0x86c13440438086 0xd32021c4410086 0x10042d0406f817a) (w 0x1d6417877d077a 0x17c008800b09c9 0x19e033854c80bf 0xcec18980390001)))) (q (q (q (w 0x153a000c0bb0e82 0x3d4008805f0036 0x4202fc55b01f2 0x174021854f0036) (w 0x83409d80af0a9a 0x15bc2ad805f0272 0x37c0068015001e 0x1a4405d8030801b)) (q (w 0xc635e82cf046e 0x17404784e506c9 0x10e09f861b075e 0x1aec1cc83e3032d) (w 0xa4100827d02d6 0x9c273821502aa 0x1d042f2833d0892 0x186405781350a9e))) (q (q (w 0x20ac2b481410dee 0x15942b783c50e92 0x3c16680030eb6 0xb9c01a400d801a) (w 0xd60bb881c8053 0x1e2202fc65107f5 0x5dc2c980710042 0x14d40e4830f0012)) (q (w 0x861b9862d0ae2 0x2047c27f0ac5 0xd9c2644001816e 0x2a62c183b70772) (w 0x23202dc6db00b5 0xb241688747062a 0x23601c86190c62 0x66c27185270469))))) (q (q (q (q (w 0xa4414780f50df2 0x2de0af820f104e 0x1a1c0ab828d04ad 0x4cc02f8309058a) (w 0xc2b280bd01de 0x51c37580ea8177 0x95c12a820704d6 0xb14343802d02ae)) (q (w 0xdcc1878309093e 0x2f405d8696818b 0xc2b283730a9a 0x1b3205dc0130a9e) (w 0x148c18082c7028a 0x3f42b083710e9e 0x23206bc54d0266 0x3dc3a78287077e))) (q (q (w 0x201a046c0bd027e 0x204401b81bb09c6 0x2d405c8137082a 0x4ec01c874e816b) (w 0x1b64281405d80ba 0xbe251802e81cf 0xd1c3be82cf0b99 0x8a2078c3c3077e)) (q (w 0x3c42b240f586ea 0x1844039407580ea 0x3c60d3854c80e7 0x153207cc1710a99) (w 0x59c2a6410582ea 0x4662c8854c822b 0x153208dc1e30a99 0x5cc2a6411d83d6)))) (q (q (q (w 0x1ae0ea806a8243 0x1532032c0650a99 0x126c2a6412783f2 0x4ae0ea843e8253) (w 0x1532096c7130a99 0x1c2c2a641318caa 0x4de3a9854c826b 0x15320a1c7bb0a99)) (q (w 0x75431041458a0e 0x5360ea818e8297 0x15320abc7d30a99 0x1cf42a6415f8f9e) (w 0x5a62df854c82cf 0x15320b5c5450a99 0x6e42a641718b3e 0x5d60ea850e82e7))) (q (q (w 0x15320bdc1d50875 0x34c2a6417d8e06 0x62e3d1854c81a7 0x15320c1c1830a99) (w 0x1f342a6418d852e 0x6463c1854c831f 0x15320c9c6270a99 0xa4c2a6419583f6)) (q (w 0x36606c854c832f 0x15320cdc4d50a99 0xdbc2a6419d8e36 0x68e170854c833f) (w 0x1532052c0a50a99 0xe6c2a641a5865a 0x136026854c834f 0x1532066c1d50199)))))) (q (q (q (q (q (w 0x6142a641a98b16 0x6ce0fa854c830b 0x15320dbc35d0a99 0x75405d40cb8196) (w 0x23e047854c8177 0x153206bc1d501ad 0xc2b240cf819e 0x6f620086308373)) (q (w 0xb2a0dfc5f50ac9 0x17432484090036 0x15ac22480dd0efa 0x11b206ec55b0ad2) (w 0x3f60dc856701fa 0xebc328835307ed 0x15ac2bd80bd0602 0x6e407e82cf0387))) (q (q (w 0x3741e585690ab6 0x70622481c081fb 0x10c0ae802304a5 0x4cc20b83c3086e) (w 0x1ab433b80bd084a 0x15ac22481c3107a 0x6e4167882b01aa 0x10e2b484b507ce)) (q (w 0x20f405e80610121 0x1862b381b90ad6 0x3f42b4855b0086 0x8a021c00d01ba) (w 0xac20b83c302fe 0x2f430c807f0c8a 0x83c41580d50372 0x3426b80428057)))) (q (q (q (w 0x2460c381548087 0x37607582410b86 0x1442007c00f0085 0x6a014c5190052) (w 0xe1c205802900ba 0x15ac224882f0842 0x6e0e0855b07ce 0x1f9a014c00f09ae)) (q (w 0x5fc0b1802309f2 0x1fc32282d10592 0x6e4415802b01aa 0xa2c05b4023841e) (w 0x82403f8645027e 0x156c1078063017a 0x10c21780290372 0x156c22486ad0046))) (q (q (w 0x6e400784b5085e 0x3c26b80430052 0x6bc08280088047 0x314163805f00e2) (w 0xdcc009816b0386 0x38441587490282 0x92402180230006 0x1db2009c01b0372)) (q (w 0x186c30286310786 0x159c23d84070616 0x156c0dc856b0026 0x8c02180e10036) (w 0x1a5c05d80d68027 0x4c1b9855b01c2 0x6c12480430046 0x3d2007c00f09ae))))) (q (q (q (q (w 0x3c2a7401387ba 0x1f2c06780088037 0x108c05083bd0aca 0x15a406f816b07ce) (w 0x642b584490796 0x1d441740238036 0x642b4856b07ce 0x6e0e080230036)) (q (w 0xef416383b90ac9 0x20bc291807b015e 0x15ac22480630e86 0x56c2e9401b8036) (w 0x6da011c3730042 0x15a4167802980ca 0x3c422a402b8372 0xf540aa83df01d2))) (q (q (w 0xac00480c30146 0xf2c14082cd0282 0x153c26c8197011e 0xae00d882b001e) (w 0x10e06380f904cd 0x10c11280290011 0x6e4167882b0502 0x6c007854f0ad2)) (q (w 0x148a014c4d90056 0x15a416780290892 0x6a014c01b0372 0x64c004402b8e92) (w 0x10c0d981270186 0xa409080cb0866 0x153c41582810056 0x10e26c800f0036)))) (q (q (q (w 0x4bc2be80410299 0x1e740538077024a 0x504131822d02a6 0x3c00d854f0502) (w 0x151a020c04f09b2 0x1d3c2b380ef0602 0xc03180590d2e 0x2402080af0ab6)) (q (w 0x153c41586a5059a 0x15ac0158029001e 0x10600d804309b2 0x44419182b500f9) (w 0x26c16280530fd2 0xf7c13180e902aa 0x30c05183d500d6 0xb340a08041000e))) (q (q (w 0xa42a086a50086 0x153c41582810056 0x1e26c800f0036 0xf7c16f841309dd) (w 0x73c02881ad061a 0x5540e480230012 0xdcc0b68535044a 0xc0a085d30042)) (q (w 0x1a9416680070502 0x153c01580291056 0x1e26c800f0036 0x1e00384d70019) (w 0xf2c0cd400d8512 0x18942b2400f800e 0x3bc0848145059a 0x542a780470352))))))) (q (q (q (q (q (q (w 0x22007c00f000e 0x14740c681cb0096 0x66c1e584bd0b12 0x6c426c800f0c86) (w 0x87c003400f800e 0x6e1588006802b 0x1a010c1ab000d 0x6c40034023836a)) (q (w 0xae1d880068053 0x1a020c10d000d 0x42400340438216 0x14614c8006809f) (w 0x1a029c29b000d 0xa740034059853e 0x196151800680bb 0x1a038c00d0341))) (q (q (w 0x89c00340758446 0x1f620d800680ef 0x1a03fc683000d 0x1cc4003408f8baa) (w 0x28624b80068137 0x1a051c129000d 0x1a2c00340a7826a 0x2ee2e38006816f)) (q (w 0x1a062c75f000d 0x1ee400340cb8f66 0x3562578006819f 0x1a06bc4bd000d) (w 0x1d5c00340df897e 0x3a6265800681c3 0x1a078c643000d 0x51400340f58eaa)))) (q (q (q (w 0x426262800681fb 0x1a085c4c1000d 0x1474003410d82ae 0x49629980068223) (w 0x3fa094c15f000d 0x74c00340ff801a 0x4ce11d8006825f 0x1a09ac829000d)) (q (w 0x16240034145906e 0x54e29e8006829b 0x1a0abc17d000d 0x14fc003415b8486) (w 0x57e3fe800682bb 0x1a069c0d3000d 0x98400341638306 0x5f60c6800682d7))) (q (q (w 0x1a055c0ab000d 0x85c003417f8322 0x61e11880068307 0x1a0c6c599000d) (w 0x1edc0034191901e 0x36606c80068327 0x1a0cbc5b7000d 0x674003419b8336)) (q (w 0x5260a48006833b 0x1a0cfc19f000d 0x1bfc00341a183c2 0x6ae25680068353) (w 0x1a052c0a5000d 0x9ec00341ad8d96 0x15602a80068363 0x1a0d3c1a7000d))))) (q (q (q (q (w 0x12c003404d809a 0x6ce17580068097 0x1a0dac5df000d 0x1140034047808e) (w 0x5e60bc8006808b 0x1a0c2c185000d 0x2b400340498092 0x1e1a58006815b)) (q (w 0x2aa006c00d0169 0x5f205ac27f02ca 0x34c02980650906 0x47c04041658796) (w 0x672040c2b70246 0x6240408781081e 0x6540aa808f0236 0x6340d484c7013e))) (q (q (w 0x4a2040c04702ae 0x34c0b280810906 0xa400780a50796 0x1594312854e811f) (w 0x3bc021800901fa 0x36204fc06502c6 0x46c098811501e2 0x5403b819502aa)) (q (w 0x3c052808f013e 0x20406c40158052 0x5cc0a1806702b6 0x20ac1668749009e) (w 0x5400780a50052 0x5fc1e581a6802b 0x1de014815b029a 0x240cf80f904bd)))) (q (q (q (w 0x32c02982b7018a 0x10402181290076 0xa40b3815d00ee 0x29a007c00f002a) (w 0x19242a940158146 0x173c05340778aae 0x70200ac0150103 0x15c023408f801e)) (q (w 0x11e09c813d01de 0x153c00780610ad1 0xf2c00a4061811e 0x23e0b880a6802b) (w 0xf3c19f845d008d 0x159c2b787450c92 0x18426b800f0a9e 0x19c09a80d8808f))) (q (q (w 0xb343a480990286 0x3c0148015008e 0x1bc2b4401580c2 0x23a023c56f0a9e) (w 0x692030c00f0796 0x3a411f85010c2a 0x243d6809d04c6 0x6cc26984d902d2)) (q (w 0x18403a814d01ae 0x1be00a800f0052 0x23e1dc859b0775 0xa40d9876b0ef9) (w 0x18400784d70ad6 0x132007c01500de 0x20ac1668137026a 0x2d40308075001e)))))) (q (q (q (q (q (w 0x4b2007c01500de 0x15dc3684015824e 0x6a4152815502f2 0x13640c5856f02ae) (w 0xc12026c029001e 0x1640d4815503a2 0x136402680290316 0x2741dd404d801e)) (q (w 0x121c08c4061812a 0x24082811d003a 0x13402180410252 0x1be007802909b2) (w 0x47408d810700d1 0x5a40878061087a 0x17d2034c081026a 0x1a42b285670ed6))) (q (q (w 0x13403780ef026a 0x15d2034c02909b2 0x55400d8053040e 0x41426981a30ade) (w 0x1bc040842500d2 0xa426c818b009a 0x1d44098401b801e 0x6c00781af06e6)) (q (w 0x63a00dc04d0052 0x46c0bf803b021a 0x6c26c81210052 0x1142a7401b801e) (w 0x25c24687190aca 0x3c0d4818d00ca 0x3cc1f6403b8052 0x116022855306b6)))) (q (q (q (w 0x5e40c6818502a9 0x1592026c03b0052 0x46c21e83bb008a 0x19342a4871d0ed6) (w 0x56c0ab80a3091a 0x13401d80290336 0x2201dc0290352 0x23a022c0430082)) (q (w 0x15c05b843d00c2 0x3bc09c80af0276 0x1340df8818809b 0x1dac0cd80ef0272) (w 0xee01d8045026a 0x81412c81cb02a5 0x46c033801d007e 0x55200ec105023a))) (q (q (w 0xb343a48179002a 0x6c014801d0076 0x4d41664015801e 0x6c014801d0076) (w 0x5401481a9001e 0x6c26b800f00aa 0x16ea007c00f0032 0x15bc2a783c5017a)) (q (w 0x3409d40158aca 0x153c2b48063027a 0x1fbc0f7400d801e 0x58420a81d90066) (w 0x640cc80648033 0x95c10382110416 0x2f42b481610daa 0x15ac007854f0372))))) (q (q (q (q (w 0x1bf41b14019801a 0x113c294852d0a36 0x12e4249838305da 0x564126824f0bee) (w 0x7ca00dc0b90946 0x204420a81810376 0x11dc3a4806d00c6 0x2f412b820b04aa)) (q (w 0x153c00781610372 0x662b48019001a 0x7601b80e300e1 0x64077820d001d) (w 0xc3c01184648053 0xde36985648067 0xc2436783790a91 0x15ac2a180a9057e))) (q (q (w 0x2bc058813b01de 0x7040148037027a 0x77c0dd801c806f 0x2f405c801b03ba) (w 0x15bc1068743010e 0x135c23b842f001e 0x3a00dc029006e 0x6e2a7801b00c6)) (q (w 0x20bc29180af0e65 0x1cba00ec3470e86 0x8c019805903a2 0xd2014c07f0082) (w 0x332019c1770292 0x3c01980090086 0x3c031807a8067 0xcc01ac5650ad6)))) (q (q (q (w 0x70400d84d90052 0x5b401081548053 0x98c13480650176 0xf643d483108067) (w 0x724010809b0e7e 0x240b581b10096 0xa40bd83cb015a 0xd426c801b001e)) (q (w 0x83401880008053 0x15bc2b287430eb6 0xa2000c56900c6 0xd4c38c403589ae) (w 0xce019820709ba 0x15941e280e5073d 0x3bc2b3860d0066 0x1d0c106802f015e))) (q (q (w 0x11dc217856f0946 0x6c0148035001e 0x2240458492805f 0x12ec1e880c08067) (w 0x3d4008826b09d2 0x41d185af0016 0xcc1e582490322 0x1d0c057856f0946)) (q (w 0xbc00780290036 0x1c1c2b74001806a 0x151c04180fe8017 0x148c180803905a2) (w 0xb3408b83470e9e 0x3bc1f381b90006 0x2f40078011827e 0x9ca00dc0010372)))))))) (q (q (q (q (q (q (w 0x109c2478389068a 0xb4427184e50a4a 0x1b9c07b80fb075e 0x6c2b3813f06b6) (w 0x6e405e800f00c6 0x10bc2a7856b0002 0x18c008856a8037 0x5600180148023)) (q (w 0x1004278833f0b0d 0xd5c22783f90a56 0x2c174826f06a6 0xf1430c85f70e8e) (w 0x4fc07784d70ade 0x6e405e800f00c6 0x2e23b842f0002 0x6c00584d70029))) (q (q (w 0xfaa005c0010a9e 0x14e432b8273062e 0x2f434b401585a2 0x3c00081b90a9e) (w 0x2e005801901de 0xc041d281bd07f5 0x13c224874f0a46 0x15ac0318011059a)) (q (w 0x4600780010372 0x2cc13983bf099d 0x8dc2b581b90892 0x6e400780630ace) (w 0x2aa008c0010022 0xe1c1f540198502 0xb9c168801505fa 0x561ad86e7075e)))) (q (q (q (w 0x57402e80210195 0x20ac027838b02be 0x64c0aa401b859a 0xe2c00a80af025e) (w 0x8bc21782cd1056 0x6e42b3823706b6 0x4403187490036 0x460058001001e)) (q (w 0xa0400c817501d5 0x1af42b780af077a 0x20ac2b380310d22 0x560dc81410ad2) (w 0xb4035812300f1 0x4cc367800501c2 0xcf418083fb0a8e 0x20ac02785230862))) (q (q (w 0xb3c0018141059a 0x15a400780630372 0x5400087490022 0x4007800b0022) (w 0x150c049854e8003 0x2bc0778182800b 0x400787430276 0x12a2005c00f00c6)) (q (w 0xa9c160815508a6 0x461b9819107fa 0x16007882b0009 0x91c16f874b02a9) (w 0x37c00381b502da 0x163c06a810b0c52 0x1e000807506e6 0x16415800b0009))))) (q (q (q (q (w 0x24162816f02a9 0x4941f483090042 0x12402f809b0142 0x3a00ac00106e6) (w 0x33c015401b8e86 0xdcc19a8113002e 0x10440d640298002 0x4c06780088057)) (q (w 0x40028457066a 0x159405e801a8027 0x1364009854f0037 0xbe014801a8027) (w 0xb12018c30f0289 0x44013836d0202 0xd2429d80310012 0xbc2ac864f067a))) (q (q (w 0x16c092867b0aca 0x1400083730052 0x76a008c01309ae 0x116c24581ed00c6) (w 0x1dbc2be84b302a2 0x160c0cc80510c7e 0x14542e4850901ce 0x24064861f072a)) (q (w 0x14000833501a2 0x9e00780f109ae 0x15542a882cf00e5 0x401385650036) (w 0x4600984d70022 0xe4c009c0c70011 0x13640008075000a 0x116c012848a804f)))) (q (q (q (w 0xfd407486890582 0x11c408484650396 0x9e40c181550042 0x1c0d580c70c1e) (w 0x65c01384d70012 0x1400080110222 0x15ac00e800e8023 0x4400d8076803b)) (q (w 0x2f43a14011803a 0x6cc15b401b8aca 0x52c0da8151029e 0x6406180c7030e) (w 0x1400783930502 0x1364003800100ea 0x4626b80078022 0x81c22980850b25))) (q (q (w 0xecc153814702aa 0xf400b80af0256 0x41b98191001e 0x44003800f0036) (w 0x1e005800d0a9e 0x232005c04f0029 0x159c0dc844900c6 0xb34007856b0016)) (q (w 0x2e26b80070a9e 0x1a1c016801f01b9 0xfa40d082c50012 0x14027802b0062) (w 0xdcc3a482cd0282 0x4003800300b6 0xd0c16880da8007 0x40c30c83ab067e)))))) (q (q (w 0x6e41e280bd017e 0x2c2b780030ace 0x20f2001c0070a9e 0x15a40dc800f00c6) (w 0x15aa004c0070006 0x6e2004c00909ae 0xc0048007008e 0x1406180128007)) (w 0x98c07680908013 0x8c010800900fa 0x1400080750366 0x382cd0006))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  intro h31 h32 h48 h55 h59 h61 h62 h79 h95 h96 h97 h103 h112 h117 h123 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3966 u32 32) u79 79) u96 96)
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u39 := (R (R (R Z4067 u32 32) u96 96) u103 103)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2554808 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1227,Z2329,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z405,Z1430,(R u128 Z2899 128),Z405⟩,⟨Z650,Z1852,Z3553,Z650⟩,⟨(R u18 Z981 18),Z2117,(R u18 Z981 18),(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z129 65),Z1273,(R (R (R u48 (R Z2459 u47 47) 48) u64 64) u176 176),(R u65 Z129 65)⟩,⟨Z455,(R Z1498 u125 125),Z2965,Z455⟩,⟨Z716,(R u98 Z1938 98),Z3756,Z716⟩,⟨(R (R Z1048 u17 17) u53 53),Z2166,(R (R Z1048 u17 17) u53 53),(R (R Z1048 u17 17) u53 53)⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1328 82),(R (R Z2642 u119 119) u123 123),(R u65 Z231 65)⟩,⟨Z536,(R u98 Z1736 98),(R u128 Z3110 128),Z536⟩,⟨Z777,(R u39 Z2014 39),Z3924,Z777⟩,⟨(R u18 Z1087 18),Z2226,(R u18 Z1087 18),(R u18 Z1087 18)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R (R Z1389 u95 95) u123 123),(R (R (R u117 Z2747 117) u119 119) u125 125),(R u39 (R u15 Z318 15) 39)⟩,⟨Z606,(R (R Z1794 u97 97) u103 103),Z3321,Z606⟩,⟨Z935,Z2083,Z4061,Z935⟩,⟨Z1161,Z2269,Z1161,Z1161⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1236,(R u62 (R u48 Z2341 48) 62),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u1 Z420 1),Z1447,(R u128 Z2905 128),(R u1 Z420 1)⟩,⟨Z654,(R u117 Z1886 117),Z3632,Z654⟩,⟨(R u82 Z999 82),(R u34 Z2131 34),(R u82 Z999 82),(R u82 Z999 82)⟩⟩,⟨⟨Z175,(R Z1282 u81 81),(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z175⟩,⟨Z498,(R u62 Z1507 62),(R u62 Z2977 62),Z498⟩,⟨Z720,(R u98 Z1948 98),Z3793,Z720⟩,⟨Z1057,(R (R (R Z2191 u47 47) u59 59) u171 171),Z1057,Z1057⟩⟩,⟨⟨(R u65 Z238 65),Z1341,Z2652,(R u65 Z238 65)⟩,⟨Z547,(R u39 Z1751 39),(R u62 Z3194 62),Z547⟩,⟨(R u48 (R u15 Z786 15) 48),(R u48 (R u39 Z2020 39) 48),(R (R Z3946 u32 32) u96 96),(R u48 (R u15 Z786 15) 48)⟩,⟨(R u82 Z1109 82),Z2231,(R u82 Z1109 82),(R u82 Z1109 82)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R (R Z1393 u95 95) u123 123),Z2753,(R (R Z348 u79 79) u103 103)⟩,⟨Z615,(R u34 Z1802 34),Z3430,Z615⟩,⟨Z950,Z2093,(R (R Z4073 u32 32) u96 96),Z950⟩,⟨(R (R Z1180 u95 95) u119 119),Z2294,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1251,Z2364,(R u1 Z102 1)⟩,⟨(R u65 Z434 65),(R (R (R Z1470 u31 31) u61 61) u157 157),(R (R (R Z2934 u59 59) u61 61) u185 185),(R u65 Z434 65)⟩,⟨(R Z667 u79 79),(R (R Z1900 u97 97) u103 103),Z3641,(R Z667 u79 79)⟩,⟨(R u82 Z1009 82),(R u98 Z2151 98),(R u82 Z1009 82),(R u82 Z1009 82)⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1293 18),Z2597,(R u1 Z205 1)⟩,⟨(R u15 Z518 15),Z1532,(R (R Z3016 u114 114) u126 126),(R u15 Z518 15)⟩,⟨(R u15 Z725 15),(R u39 Z1965 39),Z3816,(R u15 Z725 15)⟩,⟨(R u117 Z1064 117),Z2205,(R u117 Z1064 117),(R u117 Z1064 117)⟩⟩,⟨⟨Z276,(R (R (R Z1363 u31 31) u59 59) u155 155),Z2679,Z276⟩,⟨(R Z559 u79 79),(R u39 Z1764 39),(R (R (R u62 (R Z3199 u61 61) 62) u64 64) u190 190),(R Z559 u79 79)⟩,⟨(R u82 Z907 82),(R (R Z2058 u103 103) u112 112),Z4039,(R u82 Z907 82)⟩,⟨(R u82 Z1120 82),(R u48 Z2242 48),(R u82 Z1120 82),(R u82 Z1120 82)⟩⟩,⟨⟨Z387,Z1404,(R u117 Z2783 117),Z387⟩,⟨(R u15 Z621 15),(R u98 Z1827 98),Z3491,(R u15 Z621 15)⟩,⟨Z960,Z2100,Z4114,Z960⟩,⟨Z1192,(R (R (R Z2302 u47 47) u61 61) u173 173),Z1192,Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1264,(R u48 Z2450 48),(R u65 Z125 65)⟩,⟨(R u65 Z447 65),Z1490,(R (R Z2959 u123 123) u125 125),(R u65 Z447 65)⟩,⟨Z704,(R u34 Z1917 34),Z3670,Z704⟩,⟨Z1023,(R u98 Z2158 98),Z1023,Z1023⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1319 82),Z2623,(R u1 Z212 1)⟩,⟨(R u15 Z529 15),(R u34 Z1719 34),(R (R (R Z3093 u59 59) u64 64) u188 188),(R u15 Z529 15)⟩,⟨(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),Z3868,(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143)⟩,⟨Z1076,(R (R Z2221 u111 111) u123 123),Z1076,Z1076⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1369,(R Z2696 u114 114),(R u39 (R u15 Z309 15) 39)⟩,⟨(R Z590 u140 140),Z1781,(R u128 (R (R (R Z3316 u96 96) u112 112) u126 126) 128),(R Z590 u140 140)⟩,⟨Z922,Z2070,Z4048,Z922⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),Z2257,(R (R (R Z1151 u31 31) u55 55) u151 151),(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z401,Z1423,(R (R (R Z2880 u55 55) u64 64) u184 184),Z401⟩,⟨(R u15 Z632 15),(R u98 Z1837 98),Z3506,(R u15 Z632 15)⟩,⟨(R Z964 u81 81),Z2109,Z4131,(R Z964 u81 81)⟩,⟨Z1214,(R (R Z2325 u111 111) u125 125),Z1214,Z1214⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1230 u96 96),(R u48 Z2330 48),(R u65 Z24 65)⟩,⟨Z406,Z1436,(R u128 Z2900 128),Z406⟩,⟨Z651,(R u39 Z1854 39),Z3582,Z651⟩,⟨(R u18 Z985 18),(R u34 Z2119 34),(R u18 Z985 18),(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z130 65),Z1274,(R (R (R u48 (R Z2460 u47 47) 48) u64 64) u176 176),(R u65 Z130 65)⟩,⟨Z486,(R (R Z1499 u95 95) u125 125),(R u62 Z2966 62),Z486⟩,⟨Z717,(R u98 Z1942 98),Z3769,Z717⟩,⟨Z1051,Z2170,Z1051,Z1051⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1329 82),(R (R Z2645 u119 119) u123 123),(R u65 Z232 65)⟩,⟨Z541,(R u98 Z1739 98),(R u128 Z3114 128),Z541⟩,⟨(R u48 (R u15 Z781 15) 48),(R u48 (R u39 Z2016 39) 48),(R (R Z3925 u32 32) u96 96),(R u48 (R u15 Z781 15) 48)⟩,⟨(R u18 Z1094 18),(R u48 Z2228 48),(R u18 Z1094 18),(R u18 Z1094 18)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R (R Z1390 u95 95) u123 123),(R (R (R u117 Z2748 117) u119 119) u125 125),(R u39 (R u15 Z320 15) 39)⟩,⟨Z612,(R (R Z1795 u97 97) u103 103),Z3325,Z612⟩,⟨(R Z940 u17 17),(R Z2086 u33 33),Z4063,(R Z940 u17 17)⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2270 u112 112),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨Z88,Z1239,(R u62 (R u48 Z2343 48) 62),Z88⟩,⟨(R u1 Z421 1),Z1455,(R Z2908 u119 119),(R u1 Z421 1)⟩,⟨Z663,Z1887,Z3633,Z663⟩,⟨(R u82 Z1000 82),(R u34 Z2135 34),(R u82 Z1000 82),(R u82 Z1000 82)⟩⟩,⟨⟨Z184,(R Z1285 u81 81),(R u117 Z2525 117),Z184⟩,⟨(R Z509 u66 66),Z1508,(R u62 Z2978 62),(R Z509 u66 66)⟩,⟨Z721,Z1955,Z3794,Z721⟩,⟨(R u117 Z1058 117),(R (R (R Z2193 u47 47) u59 59) u171 171),(R u117 Z1058 117),(R u117 Z1058 117)⟩⟩,⟨⟨(R u65 Z239 65),Z1343,Z2655,(R u65 Z239 65)⟩,⟨Z548,(R u39 Z1752 39),(R u62 Z3195 62),Z548⟩,⟨Z814,(R u39 Z2021 39),Z3951,Z814⟩,⟨(R u82 Z1113 82),Z2233,(R u82 Z1113 82),(R u82 Z1113 82)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z1394,(R u62 Z2773 62),(R (R Z352 u79 79) u103 103)⟩,⟨Z616,(R u34 Z1812 34),Z3445,Z616⟩,⟨Z951,Z2094,(R (R Z4075 u32 32) u96 96),Z951⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R (R Z2297 u47 47) u61 61) u173 173),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1254,(R (R Z2376 u112 112) u126 126),(R u1 Z103 1)⟩,⟨(R u65 Z437 65),(R (R (R Z1471 u31 31) u61 61) u157 157),(R (R (R Z2935 u59 59) u61 61) u185 185),(R u65 Z437 65)⟩,⟨(R Z668 u79 79),(R u34 Z1906 34),Z3651,(R Z668 u79 79)⟩,⟨(R u82 Z1011 82),(R u98 Z2152 98),(R u82 Z1011 82),(R u82 Z1011 82)⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1299 18),(R (R (R Z2615 u55 55) u59 59) u179 179),(R u1 Z206 1)⟩,⟨(R u15 Z519 15),Z1534,(R (R Z3017 u114 114) u126 126),(R u15 Z519 15)⟩,⟨(R u15 Z726 15),(R u39 Z1971 39),Z3823,(R u15 Z726 15)⟩,⟨(R u117 Z1065 117),Z2211,(R u117 Z1065 117),(R u117 Z1065 117)⟩⟩,⟨⟨Z287,(R (R (R Z1364 u31 31) u59 59) u155 155),Z2680,Z287⟩,⟨(R Z560 u79 79),(R u39 Z1765 39),(R (R (R u62 (R Z3200 u61 61) 62) u64 64) u190 190),(R Z560 u79 79)⟩,⟨(R u82 Z910 82),Z2064,Z4040,(R u82 Z910 82)⟩,⟨Z1126,Z2247,Z1126,Z1126⟩⟩,⟨⟨Z392,Z1414,(R u117 Z2789 117),Z392⟩,⟨(R u15 Z622 15),(R u98 Z1828 98),Z3495,(R u15 Z622 15)⟩,⟨Z961,Z2102,Z4121,Z961⟩,⟨(R Z1208 u32 32),Z2307,(R Z1208 u32 32),(R Z1208 u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1265,(R u48 Z2453 48),(R u65 Z126 65)⟩,⟨(R u65 Z449 65),(R (R Z1495 u95 95) u125 125),(R (R Z2960 u123 123) u125 125),(R u65 Z449 65)⟩,⟨Z706,(R u98 Z1932 98),Z3697,Z706⟩,⟨Z1025,(R u98 Z2160 98),Z1025,Z1025⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1322 82),Z2630,(R u65 Z225 65)⟩,⟨(R u15 Z530 15),(R u34 Z1723 34),(R (R (R Z3094 u59 59) u64 64) u188 188),(R u15 Z530 15)⟩,⟨(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143),(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),Z3901,(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143)⟩,⟨(R u18 Z1077 18),(R (R Z2222 u111 111) u123 123),(R u18 Z1077 18),(R u18 Z1077 18)⟩⟩,⟨⟨(R u15 Z314 15),Z1370,(R Z2697 u114 114),(R u15 Z314 15)⟩,⟨Z593,Z1782,Z3317,Z593⟩,⟨Z924,Z2076,(R (R Z4050 u32 32) u96 96),Z924⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),Z2258,(R (R (R Z1153 u31 31) u55 55) u151 151),(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z402,Z1424,(R (R (R Z2881 u55 55) u64 64) u184 184),Z402⟩,⟨(R u15 Z633 15),(R u98 Z1839 98),Z3521,(R u15 Z633 15)⟩,⟨(R Z966 u81 81),(R Z2112 u97 97),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z1215,(R (R Z2326 u111 111) u125 125),Z1215,Z1215⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1234 u96 96),(R u48 Z2331 48),(R u65 Z25 65)⟩,⟨(R u1 Z411 1),(R Z1442 u96 96),(R u128 Z2902 128),(R u1 Z411 1)⟩,⟨Z652,(R u39 Z1867 39),Z3585,Z652⟩,⟨(R u82 Z997 82),(R u34 Z2122 34),(R u82 Z997 82),(R u82 Z997 82)⟩⟩,⟨⟨Z139,Z1277,Z2488,Z139⟩,⟨Z489,Z1500,Z2968,Z489⟩,⟨Z718,(R u98 Z1943 98),Z3773,Z718⟩,⟨Z1052,Z2179,Z1052,Z1052⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1331 82),(R (R Z2646 u119 119) u123 123),(R u65 Z233 65)⟩,⟨Z542,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u128 Z3115 128),Z542⟩,⟨(R u15 Z782 15),(R u39 Z2017 39),Z3930,(R u15 Z782 15)⟩,⟨(R u82 Z1103 82),(R u48 Z2229 48),(R u82 Z1103 82),(R u82 Z1103 82)⟩⟩,⟨⟨Z329,(R Z1391 u123 123),(R (R (R u117 Z2750 117) u119 119) u125 125),Z329⟩,⟨Z613,Z1799,Z3327,Z613⟩,⟨Z948,(R Z2089 u33 33),(R (R Z4068 u32 32) u96 96),Z948⟩,⟨(R Z1178 u119 119),(R Z2275 u112 112),(R Z1178 u119 119),(R Z1178 u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1242,(R u62 (R u48 Z2345 48) 62),(R u1 Z99 1)⟩,⟨(R u1 Z424 1),Z1464,Z2912,(R u1 Z424 1)⟩,⟨Z664,(R u117 Z1888 117),Z3637,Z664⟩,⟨(R u82 Z1007 82),(R u98 Z2145 98),(R u82 Z1007 82),(R u82 Z1007 82)⟩⟩,⟨⟨Z185,(R Z1286 u81 81),(R (R (R Z2538 u81 81) u97 97) u114 114),Z185⟩,⟨(R Z510 u66 66),(R u62 Z1509 62),Z2995,(R Z510 u66 66)⟩,⟨Z722,(R u39 Z1959 39),Z3799,Z722⟩,⟨(R u117 Z1059 117),(R (R (R Z2195 u47 47) u59 59) u171 171),(R u117 Z1059 117),(R u117 Z1059 117)⟩⟩,⟨⟨Z244,Z1349,Z2656,Z244⟩,⟨Z554,Z1754,(R u62 Z3196 62),Z554⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2053,(R (R Z4019 u32 32) u96 96),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1115 82),(R u48 Z2235 48),(R u82 Z1115 82),(R u82 Z1115 82)⟩⟩,⟨⟨Z353,Z1398,(R (R Z2776 u50 50) u53 53),Z353⟩,⟨Z617,(R u34 Z1813 34),Z3488,Z617⟩,⟨Z952,Z2096,(R (R Z4076 u32 32) u96 96),Z952⟩,⟨Z1182,(R (R (R Z2299 u47 47) u61 61) u173 173),Z1182,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1259 u17 17),(R (R Z2381 u112 112) u126 126),(R u65 Z115 65)⟩,⟨(R u65 Z443 65),(R (R (R Z1473 u31 31) u61 61) u157 157),(R (R (R Z2938 u59 59) u61 61) u185 185),(R u65 Z443 65)⟩,⟨(R Z670 u79 79),(R u34 Z1910 34),Z3661,(R Z670 u79 79)⟩,⟨(R u82 Z1012 82),(R u98 Z2154 98),(R u82 Z1012 82),(R u82 Z1012 82)⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1303 18),(R (R (R Z2619 u55 55) u59 59) u179 179),(R u1 Z207 1)⟩,⟨(R u15 Z524 15),(R (R Z1548 u96 96) u126 126),Z3071,(R u15 Z524 15)⟩,⟨(R u15 Z729 15),(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),Z3854,(R u15 Z729 15)⟩,⟨(R u117 Z1069 117),(R (R Z2217 u111 111) u123 123),(R u117 Z1069 117),(R u117 Z1069 117)⟩⟩,⟨⟨Z288,(R (R (R Z1366 u31 31) u59 59) u155 155),Z2682,Z288⟩,⟨Z565,(R Z1770 u33 33),(R (R (R u62 (R Z3201 u61 61) 62) u64 64) u190 190),Z565⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2065,Z4044,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1129,Z2252,Z1129,Z1129⟩⟩,⟨⟨Z398,(R Z1415 u32 32),(R (R Z2805 u114 114) u126 126),Z398⟩,⟨(R u15 Z630 15),(R u98 Z1829 98),Z3496,(R u15 Z630 15)⟩,⟨Z962,Z2103,Z4129,Z962⟩,⟨Z1211,Z2320,Z1211,Z1211⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1267,(R (R (R u48 (R Z2456 u47 47) 48) u64 64) u176 176),(R u65 Z127 65)⟩,⟨(R u65 Z450 65),(R (R Z1496 u95 95) u125 125),(R (R Z2961 u123 123) u125 125),(R u65 Z450 65)⟩,⟨Z707,(R u98 Z1936 98),Z3706,Z707⟩,⟨Z1037,(R u98 Z2161 98),Z1037,Z1037⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1323 82),Z2636,(R u65 Z226 65)⟩,⟨(R u15 Z531 15),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R (R Z3096 u59 59) u64 64) u188 188),(R u15 Z531 15)⟩,⟨(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143),Z2011,(R (R Z3903 u32 32) u96 96),(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143)⟩,⟨(R u18 Z1081 18),Z2223,(R u18 Z1081 18),(R u18 Z1081 18)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1381,(R Z2699 u114 114),(R u39 (R u15 Z315 15) 39)⟩,⟨Z595,Z1792,Z3318,Z595⟩,⟨Z926,Z2077,Z4054,Z926⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),Z2259,(R (R (R Z1154 u31 31) u55 55) u151 151),(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z403,Z1428,(R (R (R Z2884 u55 55) u64 64) u184 184),Z403⟩,⟨(R u15 Z634 15),(R u98 Z1840 98),Z3524,(R u15 Z634 15)⟩,⟨(R Z967 u81 81),(R Z2114 u97 97),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z1218,(R Z2327 u125 125),Z1218,Z1218⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1235,(R u62 (R u48 Z2332 48) 62),(R u65 Z28 65)⟩,⟨(R u1 Z417 1),(R Z1446 u96 96),(R u128 Z2903 128),(R u1 Z417 1)⟩,⟨Z653,(R (R Z1877 u33 33) u53 53),Z3613,Z653⟩,⟨(R u82 Z998 82),(R u34 Z2128 34),(R u82 Z998 82),(R u82 Z998 82)⟩⟩,⟨⟨Z172,Z1280,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z172⟩,⟨Z497,Z1506,(R u62 Z2971 62),Z497⟩,⟨Z719,(R u98 Z1944 98),Z3774,Z719⟩,⟨(R u117 Z1053 117),Z2185,(R u117 Z1053 117),(R u117 Z1053 117)⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1332 82),Z2647,(R u65 Z237 65)⟩,⟨Z546,Z1746,(R Z3121 u123 123),Z546⟩,⟨(R u48 (R u15 Z784 15) 48),(R u48 (R u39 Z2019 39) 48),Z3945,(R u48 (R u15 Z784 15) 48)⟩,⟨(R u82 Z1107 82),(R u48 Z2230 48),(R u82 Z1107 82),(R u82 Z1107 82)⟩⟩,⟨⟨Z332,(R (R Z1392 u95 95) u123 123),(R (R (R u117 Z2752 117) u119 119) u125 125),Z332⟩,⟨Z614,(R u34 Z1801 34),Z3328,Z614⟩,⟨Z949,Z2091,(R (R Z4069 u32 32) u96 96),Z949⟩,⟨(R (R Z1179 u95 95) u119 119),Z2276,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1248,Z2362,(R u1 Z100 1)⟩,⟨(R u1 Z426 1),(R (R (R Z1469 u31 31) u61 61) u157 157),(R (R (R Z2933 u59 59) u61 61) u185 185),(R u1 Z426 1)⟩,⟨(R Z666 u79 79),(R u117 Z1898 117),Z3639,(R Z666 u79 79)⟩,⟨(R u82 Z1008 82),(R u98 Z2148 98),(R u82 Z1008 82),(R u82 Z1008 82)⟩⟩,⟨⟨Z194,Z1288,Z2594,Z194⟩,⟨Z512,(R u62 Z1510 62),Z3001,Z512⟩,⟨Z723,(R u39 Z1962 39),Z3813,Z723⟩,⟨Z1063,(R (R (R Z2196 u47 47) u59 59) u171 171),Z1063,Z1063⟩⟩,⟨⟨Z275,Z1355,(R Z2670 u50 50),Z275⟩,⟨Z558,(R u39 Z1763 39),(R (R (R u62 (R Z3198 u61 61) 62) u64 64) u190 190),Z558⟩,⟨(R u82 Z906 82),Z2056,(R (R Z4035 u32 32) u96 96),(R u82 Z906 82)⟩,⟨(R u82 Z1119 82),(R u48 Z2240 48),(R u82 Z1119 82),(R u82 Z1119 82)⟩⟩,⟨⟨Z382,Z1403,(R u117 Z2782 117),Z382⟩,⟨Z618,(R u98 Z1826 98),Z3489,Z618⟩,⟨Z953,Z2097,(R (R Z4077 u32 32) u96 96),Z953⟩,⟨Z1186,(R (R (R Z2300 u47 47) u61 61) u173 173),Z1186,Z1186⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1262,(R u48 Z2448 48),(R u65 Z117 65)⟩,⟨(R u65 Z446 65),Z1481,Z2958,(R u65 Z446 65)⟩,⟨Z671,(R u34 Z1916 34),Z3665,Z671⟩,⟨Z1021,(R u98 Z2157 98),Z1021,Z1021⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1316 82),(R (R (R Z2620 u55 55) u59 59) u179 179),(R u1 Z211 1)⟩,⟨(R u15 Z525 15),(R (R Z1552 u96 96) u126 126),(R (R (R Z3092 u59 59) u64 64) u188 188),(R u15 Z525 15)⟩,⟨(R u15 Z735 15),(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),Z3866,(R u15 Z735 15)⟩,⟨(R Z1070 u81 81),(R (R Z2219 u111 111) u123 123),(R Z1070 u81 81),(R Z1070 u81 81)⟩⟩,⟨⟨Z300,(R (R (R Z1367 u31 31) u59 59) u155 155),Z2693,Z300⟩,⟨(R Z588 u140 140),Z1780,(R u128 (R u127 Z3295 127) 128),(R Z588 u140 140)⟩,⟨Z917,Z2067,Z4046,Z917⟩,⟨Z1130,Z2253,Z1130,Z1130⟩⟩,⟨⟨Z400,(R Z1420 u32 32),Z2859,Z400⟩,⟨(R u15 Z631 15),(R u98 Z1836 98),Z3500,(R u15 Z631 15)⟩,⟨Z963,Z2106,Z4130,Z963⟩,⟨Z1212,(R (R Z2323 u111 111) u125 125),Z1212,Z1212⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1268,(R (R (R u48 (R Z2458 u47 47) 48) u64 64) u176 176),(R u65 Z128 65)⟩,⟨(R u65 Z452 65),(R (R Z1497 u95 95) u125 125),(R (R Z2964 u123 123) u125 125),(R u65 Z452 65)⟩,⟨Z713,(R u98 Z1937 98),Z3726,Z713⟩,⟨(R (R Z1046 u17 17) u53 53),(R u98 Z2163 98),(R (R Z1046 u17 17) u53 53),(R (R Z1046 u17 17) u53 53)⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1325 82),(R (R Z2641 u119 119) u123 123),(R u65 Z227 65)⟩,⟨Z532,(R u98 Z1735 98),(R u128 Z3109 128),Z532⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R u48 (R u39 Z2013 39) 48),Z3918,(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143)⟩,⟨(R u18 Z1083 18),(R u48 Z2224 48),(R u18 Z1083 18),(R u18 Z1083 18)⟩⟩,⟨⟨(R u15 Z317 15),(R Z1388 u95 95),(R u117 Z2745 117),(R u15 Z317 15)⟩,⟨Z600,(R (R Z1793 u97 97) u103 103),Z3319,Z600⟩,⟨Z934,Z2080,Z4055,Z934⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),Z2265,(R (R (R Z1155 u31 31) u55 55) u151 151),(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z404,Z1429,Z2898,Z404⟩,⟨Z643,Z1850,Z3547,Z643⟩,⟨(R u18 Z972 18),(R Z2115 u97 97),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1224,(R (R Z2328 u111 111) u125 125),Z1224,Z1224⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
