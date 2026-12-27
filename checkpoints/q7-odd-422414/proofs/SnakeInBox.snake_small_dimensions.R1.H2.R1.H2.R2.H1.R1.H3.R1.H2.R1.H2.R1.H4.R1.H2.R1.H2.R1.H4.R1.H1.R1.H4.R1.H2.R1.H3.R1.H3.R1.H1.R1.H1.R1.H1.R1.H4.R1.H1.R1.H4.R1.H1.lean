import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s2387273 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 10201415704) (lf 90119) (lf 90119)) (lf 88858040197222780681601030) (lf 13691871370) (lf 132506990739632)) (node (node (lf 25840603766799) (lf 11677728814) (lf 25840603766799) (lf 25840603766799)) (lf 1360113478899417102) (lf 63228026216531) (lf 3514795)) (node (node (lf 1237015) (lf 868453) (lf 1237015) (lf 1237015)) (lf 1499191) (lf 136903762043081) (lf 3260741)) (node (lf 121508719730837) (lf 614467) (lf 57731273482279) (lf 3506539))) (node (node (node (lf 4764917767) (lf 131951865233436) (lf 4764917767) (lf 4764917767)) (lf 3288670247) (lf 15906513101) (lf 13724918087123332661300)) (node (node (lf 113811198713999) (lf 12214681654) (lf 113811198713999) (lf 113811198713999)) (lf 62125695688721) (lf 6241853525) (lf 3440927)) (node (node (lf 84023517546404981246148614) (lf 136355548954736) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 1515577) (lf 1810525) (lf 3244369)) (node (lf 18144022470681) (lf 56630687899719) (lf 66527500754985) (lf 3277173))) (node (node (node (lf 110512261177481) (lf 16107044894) (lf 110512261177481) (lf 110512261177481)) (lf 8560118009301034123400) (lf 936862535504150670) (lf 136905641107641)) (node (node (lf 7674638256168252850316) (lf 15369617486) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1466419) (lf 48934106488855) (lf 3440943)) (node (lf 84122774184073) (lf 136901614297257) (lf 6376087631) (lf 3440987)) (node (lf 6509830169) (lf 127008023044231) (lf 9150666052578913616040) (lf 3539327))) (node (node (node (lf 13624270987) (lf 1876131) (lf 13624270987) (lf 13624270987)) (lf 7315267629) (lf 62128917192721) (lf 8658034801)) (node (node (lf 12013723795) (lf 827482) (lf 12013723795) (lf 12013723795)) (lf 7852171315) (lf 53332287348821) (lf 3359035)) (node (lf 6107144219) (lf 1548349) (lf 106993846205060452603936802) (lf 3539297)) (node (lf 1482915) (lf 15638077641) (lf 15906480301) (lf 9664610320)))) (node (node (node (node (lf 1204359) (lf 10469228572) (lf 1204359) (lf 1204359)) (lf 127005338443943) (lf 6241755211) (lf 64329148555347)) (node (node (lf 43432789794827) (lf 11677810734) (lf 43432789794827) (lf 43432789794827)) (lf 96218744414351) (lf 102157552558725185994768402) (lf 3211535)) (node (node (lf 30238650343447) (lf 933989) (lf 30238650343447) (lf 30238650343447)) (lf 1396146674501828646) (lf 136903761928345) (lf 3211591)) (node (lf 8117414157133615939724) (lf 696397) (lf 1612345298024710182) (lf 3309933))) (node (node (node (lf 10134610055) (lf 1335326) (lf 10134610055) (lf 10134610055)) (lf 3288670217) (lf 8707854109071898132620) (lf 1117027413064843444)) (node (node (lf 927820697673220230) (lf 14362001475) (lf 927820697673220230) (lf 927820697673220230)) (lf 7583703057) (lf 14832804051) (lf 3178789)) (node (lf 118207768879239) (lf 8120639543) (lf 53332555767837) (lf 3342675)) (node (lf 18144022437905) (lf 56630687883271) (lf 108807751456828358694338600) (lf 3375481))) (node (node (node (lf 1812062219) (lf 11678277678) (lf 1812062219) (lf 1812062219)) (lf 3154468875) (lf 1712209) (lf 136905573990584)) (node (node (lf 1812111379) (lf 13825359950) (lf 1812111379) (lf 1812111379)) (lf 7717953587) (lf 12617996333166656798742) (lf 3211569)) (node (lf 119307280490633) (lf 833265998702641304) (lf 6375989279) (lf 3178845)) (node (lf 10805772432) (lf 1646665) (lf 1630362445917470794) (lf 9663963152))) (node (node (node (lf 7453250302387237781643) (lf 1335402) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 15906218155) (lf 132505178595529) (lf 1056881)) (node (node (lf 14161436819) (lf 16107044954) (lf 14161436819) (lf 14161436819)) (lf 7852236853) (lf 53332287348761) (lf 3522875)) (node (lf 50029859659787) (lf 12685058205) (lf 15302680738) (lf 3408231)) (node (lf 1482925) (lf 8560262142083443769480) (lf 62129722695729) (lf 10200834072)))) (node (node (node (node (lf 1335443) (lf 10469531676) (lf 1335443) (lf 1335443)) (lf 127005875364007) (lf 5436448781) (lf 1666395641519816754)) (node (node (lf 43433863536647) (lf 12214362166) (lf 43433863536647) (lf 43433863536647)) (lf 96768768688270) (lf 14363033811) (lf 3211543)) (node (node (lf 47830836371475) (lf 15435907174) (lf 47830836371475) (lf 47830836371475)) (lf 101717107957927) (lf 51133398278219) (lf 3342667)) (node (lf 18144022454287) (lf 1876169) (lf 1044962122311188646) (lf 3457393))) (node (node (node (lf 13355901063) (lf 13825064990) (lf 13355901063) (lf 13355901063)) (lf 12416524455) (lf 44535523106831) (lf 66528305946681)) (node (node (lf 82209907429036952849055752) (lf 15435874371) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 97318524493969) (lf 16443449557) (lf 3309861)) (node (lf 819738705199775878) (lf 8120639541) (lf 14832803997) (lf 3473751)) (node (lf 53328528793617) (lf 118211393167559) (lf 132506789404841) (lf 3219847))) (node (node (node (lf 5033385995) (lf 13825761358) (lf 5033385995) (lf 5033385995)) (lf 96218878664843) (lf 44535523123217) (lf 2007277)) (node (node (lf 3422773267) (lf 14362124374) (lf 3422773267) (lf 3422773267)) (lf 63225610002451) (lf 119311441649815) (lf 3359031)) (node (lf 7969822190145161576596) (lf 4094058523) (lf 53332555735073) (lf 3293533)) (node (lf 811043) (lf 5973352521) (lf 1941613) (lf 113259361976336))) (node (node (node (lf 95118293082253) (lf 1335410) (lf 95118293082253) (lf 95118293082253)) (lf 15906349229) (lf 132505178546321) (lf 3195139)) (node (node (lf 46731190542357) (lf 1876064) (lf 46731190542357) (lf 46731190542357)) (lf 12148170901) (lf 53332287332377) (lf 3440961)) (node (lf 85232590831888008332066826) (lf 4094042145) (lf 893029) (lf 3539303)) (node (lf 1368103) (lf 58829979639883) (lf 13577380161132188991536) (lf 10201096216)))) (node (node (node (node (lf 1543626759) (lf 10469769244) (lf 1543626759) (lf 1543626759)) (lf 8486285992611741450374) (lf 14832738507) (lf 66528306159701)) (node (node (lf 96216999387275) (lf 12214599734) (lf 96216999387275) (lf 96216999387275)) (lf 3288719405) (lf 1744981) (lf 3162395)) (node (node (lf 47832447049751) (lf 16107044970) (lf 47832447049751) (lf 47832447049751)) (lf 101167352135830) (lf 12765570287955625001034) (lf 3457359)) (node (lf 10551960966121102983182) (lf 125358554317000) (lf 66528037642343) (lf 3391859))) (node (node (node (lf 92918464454791) (lf 827422) (lf 92918464454791) (lf 92918464454791)) (lf 11879653513) (lf 12322848423588720590862) (lf 13872528070710125068344)) (node (node (lf 114910844690577) (lf 117661569302606) (lf 114910844690577) (lf 114910844690577)) (lf 132503030800529) (lf 9003002018649834406036) (lf 3309863)) (node (lf 48932092846103) (lf 94300641405253634983526424) (lf 6510338135) (lf 3211609)) (node (lf 2214830097) (lf 118210990497927) (lf 136905372803241) (lf 3408255))) (node (node (node (lf 11476770955) (lf 1335386) (lf 11476770955) (lf 11476770955)) (lf 3288703019) (lf 62128917192781) (lf 1941693)) (node (node (lf 10403094675) (lf 131955757547606) (lf 10403094675) (lf 10403094675)) (lf 98968060313746) (lf 972895731106496662) (lf 3506487)) (node (lf 1269787) (lf 172627352502314) (lf 106390194929471084095471648) (lf 3440993)) (node (lf 1859747) (lf 14564270279) (lf 13429734148748914294828) (lf 9664503824))) (node (node (node (lf 918828891648401546) (lf 11677491246) (lf 918828891648401546) (lf 918828891648401546)) (lf 26941189349415) (lf 50033618231379) (lf 3326211)) (node (node (lf 117110136348821) (lf 933984) (lf 117110136348821) (lf 117110136348821)) (lf 16443187381) (lf 103971162662587912732344344) (lf 3547567)) (node (lf 1286173) (lf 1441222253529727008) (lf 1941733) (lf 3342697)) (node (lf 30239724199943) (lf 99739700883462732043010058) (lf 132507057856689) (lf 10201333784))))) (node (node (node (node (node (lf 155655) (lf 131951596797976) (lf 155655) (lf 155655)) (lf 88859811084653856798556166) (lf 13826089098) (lf 132506990543024)) (node (node (lf 43432789811215) (lf 11677769774) (lf 43432789811215) (lf 43432789811215)) (lf 1360113478899384334) (lf 50033618214931) (lf 3547567)) (node (node (lf 17044108140563) (lf 1876074) (lf 17044108140563) (lf 17044108140563)) (lf 31339772796967) (lf 119311441666201) (lf 3293509)) (node (lf 6936696433977169445004) (lf 680003) (lf 1612345848116297798) (lf 3539307))) (node (node (node (lf 4765048839) (lf 10469916700) (lf 4765048839) (lf 4765048839)) (lf 3825541159) (lf 14027432077) (lf 16712114389)) (node (node (lf 113811198697611) (lf 131953610063926) (lf 113811198697611) (lf 113811198697611)) (lf 7583703085) (lf 7852466261) (lf 3473695)) (node (node (lf 100615582834835) (lf 16643981426) (lf 100615582834835) (lf 100615582834835)) (lf 3825655861) (lf 53332555817045) (lf 3162451)) (node (lf 18144022470673) (lf 56630687948871) (lf 66528037642313) (lf 3309941))) (node (node (node (lf 900812294115631238) (lf 933918) (lf 900812294115631238) (lf 900812294115631238)) (lf 1400875) (lf 114363102478478) (lf 136904835801273)) (node (node (lf 7674638256168252850312) (lf 126457662455886) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3691421747) (lf 47834326425623) (lf 3457327)) (node (lf 101715094462613) (lf 136901614297241) (lf 6376087583) (lf 3473755)) (node (lf 6509830161) (lf 963883583378350214) (lf 59930565173323) (lf 83572547584016))) (node (node (node (lf 11476885643) (lf 15435874339) (lf 11476885643) (lf 11476885643)) (lf 7315365933) (lf 101553901283135817486237712) (lf 8658034785)) (node (node (lf 14161207443) (lf 1876058) (lf 14161207443) (lf 14161207443)) (lf 4094107701) (lf 66526426882133) (lf 3391803)) (node (lf 2080595987) (lf 499765) (lf 106994141352965631956762658) (lf 3162467)) (node (lf 1417385) (lf 15638143177) (lf 1080994217999302828) (lf 136349106503696)))) (node (node (node (node (lf 1335431) (lf 10469269532) (lf 1335431) (lf 1335431)) (lf 100616656707719) (lf 7315497035) (lf 64329148424243)) (node (node (lf 43433863536651) (lf 131953073193006) (lf 43433863536651) (lf 43433863536651)) (lf 792729753094504590) (lf 102158438002440724053245970) (lf 3244303)) (node (node (lf 47830836387863) (lf 1876082) (lf 47830836387863) (lf 47830836387863)) (lf 1396146674501828630) (lf 1117012018962530504) (lf 3342663)) (node (lf 8117414155484147122316) (lf 11953940565911115726914) (lf 128108608413863) (lf 3342701))) (node (node (node (lf 11208351879) (lf 11677319198) (lf 11208351879) (lf 11208351879)) (lf 7046832169) (lf 1695823) (lf 2039929)) (node (node (lf 927837190347636870) (lf 737347) (lf 927837190347636870) (lf 927837190347636870)) (lf 91882494582086001678942224) (lf 16443416787) (lf 3195173)) (node (lf 118209782161559) (lf 66524279136297) (lf 53332555702301) (lf 3359063)) (node (lf 2214846489) (lf 98530627489893313900199942) (lf 108807751488355205353373736) (lf 3424633))) (node (node (node (lf 2885804043) (lf 12214255651) (lf 2885804043) (lf 2885804043)) (lf 7181033515) (lf 53331750412365) (lf 1121530463204868280)) (node (node (lf 1812127763) (lf 136353267253326) (lf 1812127763) (lf 1812127763)) (lf 63225475784723) (lf 12617996332616565440534) (lf 3162419)) (node (lf 119309428007049) (lf 1116994424628740264) (lf 53332555800657) (lf 3195229)) (node (lf 319523) (lf 5436416071) (lf 1630362445917470762) (lf 10939924496))) (node (node (node (lf 86321394720907) (lf 16107044899) (lf 86321394720907) (lf 86321394720907)) (lf 12685025453) (lf 114912858284177) (lf 1056865)) (node (node (lf 7748434236364146507923) (lf 933978) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 93091568025198314593337364) (lf 66526426882121) (lf 3350935)) (node (lf 6107160603) (lf 12684992669) (lf 1876069) (lf 3424615)) (node (lf 1876141) (lf 1663051) (lf 62129722499121) (lf 10939990040)))) (node (node (node (node (lf 89070240874630) (lf 113260167282716) (lf 89070240874630) (lf 89070240874630)) (lf 127005338427527) (lf 7315628109) (lf 1666395641519685682)) (node (node (lf 43433863667727) (lf 113261912113206) (lf 43433863667727) (lf 43433863667727)) (lf 96768768655502) (lf 117661972979858) (lf 3277079)) (node (node (lf 47832446984211) (lf 131956831289446) (lf 47832446984211) (lf 47832446984211)) (lf 101717107859607) (lf 51133398278171) (lf 3359055)) (node (lf 18144022421519) (lf 1745101) (lf 127558852591782) (lf 3482023))) (node (node (node (lf 13356032135) (lf 14362001438) (lf 13356032135) (lf 13356032135)) (lf 11342766217) (lf 43435743043599) (lf 66527500640313)) (node (node (lf 97316511015053) (lf 16107044931) (lf 97316511015053) (lf 97316511015053)) (lf 132503030849705) (lf 14564368533) (lf 3326245)) (node (lf 963853893275631750) (lf 3825541145) (lf 14832738461) (lf 3490135)) (node (lf 6509830175) (lf 127007486189767) (lf 136904835915977) (lf 3416479))) (node (node (node (lf 5033517067) (lf 14362001443) (lf 5033517067) (lf 5033517067)) (lf 95669055742114) (lf 62128917192783) (lf 2007261)) (node (node (lf 5570256915) (lf 15369683030) (lf 5570256915) (lf 5570256915)) (lf 7717937171) (lf 118211661586583) (lf 3408183)) (node (lf 7969822186296669536392) (lf 4093992987) (lf 53332287299617) (lf 3342685)) (node (lf 1368227) (lf 7047094345) (lf 62129722712141) (lf 117657408552976))) (node (node (node (lf 112710479126669) (lf 16643981347) (lf 112710479126669) (lf 112710479126669)) (lf 15906218125) (lf 941365585509941392) (lf 3227907)) (node (node (lf 86321931657363) (lf 15435874400) (lf 86321931657363) (lf 86321931657363)) (lf 16443154611) (lf 66526963769417) (lf 3473729)) (node (lf 10470252690) (lf 3825606689) (lf 958565) (lf 3211625)) (node (lf 30239724216359) (lf 50033081278475) (lf 13577380161132188794928) (lf 113259898847256)))) (node (node (node (node (lf 2617368583) (lf 10469810204) (lf 2617368583) (lf 2617368583)) (lf 8486322021408760414342) (lf 15906480331) (lf 66528306159669)) (node (node (lf 113809185431691) (lf 12214640694) (lf 113809185431691) (lf 113809185431691)) (lf 3288719401) (lf 5973385299) (lf 3391773)) (node (node (lf 47832446984199) (lf 933994) (lf 47832446984199) (lf 47832446984199)) (lf 828762948696850582) (lf 12765570287955625000986) (lf 3490127)) (node (lf 10551960966121102950414) (lf 1630279) (lf 62129454243913) (lf 3424627))) (node (node (node (lf 92919001325703) (lf 1875998) (lf 92919001325703) (lf 92919001325703)) (lf 15637815465) (lf 12322848423038629232654) (lf 13872528070709319761976)) (node (node (lf 6493974569610265067656) (lf 13825163342) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 797232803100295312) (lf 1761367) (lf 3244331)) (node (lf 48932092846089) (lf 101717107974297) (lf 6510338127) (lf 3342681)) (node (lf 6509830173) (lf 127008023109831) (lf 132506789159081) (lf 3441023))) (node (node (node (lf 13624254603) (lf 786467) (lf 13624254603) (lf 13624254603)) (lf 4094009387) (lf 53331750395921) (lf 1810621)) (node (node (lf 12013707411) (lf 14362230870) (lf 12013707411) (lf 12013707411)) (lf 1482805) (lf 118761685827734) (lf 3522871)) (node (lf 2080612379) (lf 172627352502298) (lf 106390194929471083827036192) (lf 3473761)) (node (lf 10773348927599370633250) (lf 15638012103) (lf 16175177933) (lf 126453501706256))) (node (node (node (lf 1171471) (lf 113261375242286) (lf 1171471) (lf 1171471)) (lf 26941189316623) (lf 63227757764691) (lf 3350935)) (node (node (lf 810733705035423890) (lf 16643981408) (lf 810733705035423890) (lf 810733705035423890)) (lf 16443220149) (lf 103972048106303450790821912) (lf 3178821)) (node (lf 85837127663781805736280084) (lf 1441222253529661472) (lf 2007269) (lf 3391851)) (node (lf 56628540203047) (lf 99740291179273090748661770) (lf 132507057660081) (lf 10201374744))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 10201481240) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 88859811120682653817520134) (lf 1679437) (lf 132506722107568)) (node (node (lf 43433863553039) (lf 15369355310) (lf 43433863553039) (lf 43433863553039)) (lf 1360112928808026126) (lf 63227757748243) (lf 3383707)) (node (node (lf 47830433718291) (lf 16107044965) (lf 47830433718291) (lf 47830433718291)) (lf 31339772796951) (lf 136903762043033) (lf 3342661)) (node (lf 8117288054694580748428) (lf 811075) (lf 1612345848116297766) (lf 3178861))) (node (node (node (lf 11208302727) (lf 136349911810076) (lf 11208302727) (lf 11208302727)) (lf 7046766631) (lf 15906611405) (lf 16712114357)) (node (node (lf 113811198697607) (lf 12214747190) (lf 113811198697607) (lf 113811198697607)) (lf 3288670225) (lf 7852499029) (lf 3490079)) (node (lf 118207768879251) (lf 3825655849) (lf 53332555817037) (lf 3277139)) (node (lf 2214846493) (lf 47834057990151) (lf 66528037642281) (lf 3342709))) (node (node (node (lf 900812294652502150) (lf 16643981342) (lf 900812294652502150) (lf 900812294652502150)) (lf 3154485291) (lf 114363102445710) (lf 136905574121688)) (node (node (lf 7674638256168252833928) (lf 13825294414) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 63225610018867) (lf 12617996333166656897094) (lf 3506479)) (node (lf 119307280507029) (lf 136901614280857) (lf 6376054863) (lf 3490139)) (node (lf 88521223381137) (lf 1035941177416278150) (lf 59930565173291) (lf 85771570872336))) (node (node (node (lf 13624369291) (lf 15436374118) (lf 13624369291) (lf 13624369291)) (lf 11879686315) (lf 132505178595533) (lf 1056889)) (node (node (lf 12013756563) (lf 15435874394) (lf 12013756563) (lf 12013756563)) (lf 7852204085) (lf 53332287348809) (lf 3440955)) (node (lf 50029859659795) (lf 499757) (lf 106994141370980030466244642) (lf 3309923)) (node (lf 1482921) (lf 14564270217) (lf 1974385) (lf 85772107743256)))) (node (node (node (node (lf 1204363) (lf 95667980976156) (lf 1204363) (lf 1204363)) (lf 127005875314855) (lf 6241787981) (lf 63228563054643)) (node (node (lf 25840603750407) (lf 11677876270) (lf 25840603750407) (lf 25840603750407)) (lf 96768768688294) (lf 102158438020455122562727954) (lf 3490065)) (node (node (lf 47832447000599) (lf 16643981413) (lf 47832447000599) (lf 47832447000599)) (lf 1396146674501730326) (lf 977398781112287384) (lf 3162443)) (node (lf 8117414157133615890572) (lf 1679561) (lf 127558852821190) (lf 3285391))) (node (node (node (lf 13355835527) (lf 12214255646) (lf 13355835527) (lf 13355835527)) (lf 7046897705) (lf 44535523139655) (lf 66528306077785)) (node (node (lf 1187857) (lf 786499) (lf 1187857) (lf 1187857)) (lf 97318524526737) (lf 14295916693) (lf 3227941)) (node (lf 118209782145171) (lf 66524279136281) (lf 12839352759550854397980) (lf 3408215)) (node (lf 53328528793625) (lf 98531217785703672605851654) (lf 136905372803303) (lf 3449251))) (node (node (node (lf 5033287691) (lf 12215148598) (lf 5033287691) (lf 5033287691)) (lf 7181000715) (lf 62127843434573) (lf 136904768684216)) (node (node (lf 3422740499) (lf 14362034262) (lf 3422740499) (lf 3422740499)) (lf 3691405331) (lf 119311441748167) (lf 3309875)) (node (lf 6789122479188201341064) (lf 1116994424494424216) (lf 53332555800609) (lf 3244381)) (node (lf 352291) (lf 5973286983) (lf 1630362445917274154) (lf 95667175669776))) (node (node (node (lf 112709673787531) (lf 16107462768) (lf 112709673787531) (lf 112709673787531)) (lf 11879686285) (lf 132505178595473) (lf 3162371)) (node (node (lf 15944596496403) (lf 16643981402) (lf 15944596496403) (lf 15944596496403)) (lf 12416622771) (lf 66526426882073) (lf 3375425)) (node (lf 6107127827) (lf 4094107697) (lf 827491) (lf 3457383)) (node (lf 1876149) (lf 50033081294923) (lf 62129454063665) (lf 95667712540696)))) (node (node (node (node (lf 1105927) (lf 117658213859356) (lf 1105927) (lf 1105927)) (lf 127005875298439) (lf 6241755149) (lf 1666395090623021106)) (node (node (lf 81605370651179753903570950) (lf 117659958689846) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 96218677297294) (lf 14228807826) (lf 3293463)) (node (node (lf 30238650327047) (lf 15435972710) (lf 30238650327047) (lf 30238650327047)) (lf 828762948696850582) (lf 51133398212635) (lf 3408207)) (node (lf 17044242358287) (lf 1876173) (lf 127008761233574) (lf 3506545))) (node (node (node (lf 7305658333200028598407) (lf 737310) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15637749927) (lf 12322848423588720623686) (lf 13872528070710125199448)) (node (node (lf 97316511015049) (lf 933955) (lf 97316511015049) (lf 97316511015049)) (lf 132503030849681) (lf 14832803989) (lf 3162407)) (node (lf 963870385950048390) (lf 8120639529) (lf 53332690034767) (lf 3539287)) (node (lf 18143888220177) (lf 113812943986823) (lf 136904835915945) (lf 3359103))) (node (node (node (lf 9597722763) (lf 14362632278) (lf 9597722763) (lf 9597722763)) (lf 94569476931722) (lf 53331750412305) (lf 2007229)) (node (node (lf 5570453523) (lf 126458199326806) (lf 5570453523) (lf 5570453523)) (lf 92487031301390908245950482) (lf 118761685926086) (lf 3424567)) (node (lf 7969822190145161576584) (lf 3422904347) (lf 106390194929471084095537232) (lf 3318163)) (node (lf 1400995) (lf 7047159881) (lf 62129722712109) (lf 9664413712))) (node (node (node (lf 112711552966797) (lf 16644333688) (lf 112711552966797) (lf 112711552966797)) (lf 8707709976289488486540) (lf 1080978823225868432) (lf 3260675)) (node (node (lf 99516339658901) (lf 868448) (lf 99516339658901) (lf 99516339658901)) (lf 12685090997) (lf 53332287234073) (lf 3506497)) (node (lf 10470252682) (lf 1441184869865881632) (lf 1876195) (lf 3260777)) (node (lf 56628003282983) (lf 58829174300683) (lf 13577380161131920359472) (lf 117657945423896)))) (node (node (node (node (lf 4764852231) (lf 126454307012636) (lf 4764852231) (lf 4764852231)) (lf 8486322024707295297670) (lf 13758980237) (lf 66528305913909)) (node (node (lf 96216999387271) (lf 15369420854) (lf 96216999387271) (lf 96216999387271)) (lf 3288719377) (lf 6241820755) (lf 3359007)) (node (node (lf 84022336846697872777953286) (lf 16643981418) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 101167352037526) (lf 12765570287955624935450) (lf 3539279)) (node (lf 10551960965571011592206) (lf 47834058006599) (lf 62129454243881) (lf 3178869))) (node (node (node (lf 92919001391241) (lf 15435874334) (lf 92919001391241) (lf 92919001391241)) (lf 15637881001) (lf 114912858267791) (lf 136905641238745)) (node (node (lf 7674566190327676371080) (lf 13825212494) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1080961229026328744) (lf 48934106587207) (lf 3309867)) (node (lf 84628054252200188107210772) (lf 136901614297269) (lf 6510338079) (lf 3359067)) (node (lf 2214797329) (lf 118211393151111) (lf 8855486620552901755048) (lf 3473791))) (node (node (node (lf 10403045515) (lf 1335392) (lf 10403045515) (lf 10403045515)) (lf 7315234859) (lf 62128917192777) (lf 134156258083004)) (node (node (lf 14161191059) (lf 136353804124246) (lf 14161191059) (lf 14161191059)) (lf 3825639475) (lf 118211594469526) (lf 3211577)) (node (lf 50029859676187) (lf 172627352436762) (lf 1859683) (lf 3490145)) (node (lf 1384611) (lf 13490512009) (lf 16175177901) (lf 9664544784))) (node (node (node (lf 17043571204107) (lf 117659421818926) (lf 17043571204107) (lf 17043571204107)) (lf 25841409253391) (lf 63228026200147) (lf 3449251)) (node (node (lf 954862087250813074) (lf 15435874405) (lf 954862087250813074) (lf 954862087250813074)) (lf 16443154581) (lf 136903762043093) (lf 3195205)) (node (lf 85837127663781805736280076) (lf 1441222253261226016) (lf 1892455) (lf 3441003)) (node (lf 56628003266567) (lf 99740291233316286277107722) (lf 132506789224625) (lf 15369175064))))) (node (node (node (node (node (lf 1138823) (lf 136349643374616) (lf 1138823) (lf 1138823)) (lf 100617059377319) (lf 5436448843) (lf 1085497268139327664)) (node (node (lf 25840603750411) (lf 126455514972206) (lf 25840603750411) (lf 25840603750411)) (lf 97318524477583) (lf 63228026183699) (lf 3162383)) (node (node (lf 17044108140551) (lf 16108003440) (lf 17044108140551) (lf 17044108140551)) (lf 31339772698647) (lf 136903762026649) (lf 3162439)) (node (lf 8117414157133615939732) (lf 696393) (lf 1612345848116068390) (lf 3244397))) (node (node (node (lf 13355786375) (lf 286750) (lf 13355786375) (lf 13355786375)) (lf 3825606697) (lf 15906480269) (lf 16443416757)) (node (node (lf 783705509597364358) (lf 136351656640566) (lf 783705509597364358) (lf 783705509597364358)) (lf 7583703081) (lf 14564368595) (lf 3522847)) (node (lf 100615582834823) (lf 3825655833) (lf 53332555816989) (lf 3293523)) (node (lf 53328528793629) (lf 56630151012359) (lf 108807456308923179341512744) (lf 3252619))) (node (node (node (lf 1138699) (lf 11677319203) (lf 1138699) (lf 1138699)) (lf 7181017131) (lf 113813011087502) (lf 136905574121656)) (node (node (lf 1204243) (lf 131955220676686) (lf 1204243) (lf 1204243)) (lf 3557187603) (lf 12617996333166656897046) (lf 3522863)) (node (lf 119307280507017) (lf 136901614182553) (lf 6376054815) (lf 3539291)) (node (lf 10805805208) (lf 1035945575462789254) (lf 58830516477995) (lf 9663922192))) (node (node (node (lf 13624500363) (lf 868387) (lf 13624500363) (lf 13624500363)) (lf 12684992683) (lf 114912858316945) (lf 8657969249)) (node (node (lf 14161240211) (lf 868442) (lf 14161240211) (lf 14161240211)) (lf 4094074901) (lf 66526963769431) (lf 3506491)) (node (lf 2080595979) (lf 499741) (lf 126459139874978) (lf 3342691)) (node (lf 1876137) (lf 15638012041) (lf 62129722695761) (lf 10200793112)))) (node (node (node (node (lf 1335435) (lf 100066027552796) (lf 1335435) (lf 1335435)) (lf 100617059360903) (lf 7315529805) (lf 1666395641519816786)) (node (node (lf 43432789794823) (lf 136351119769646) (lf 43432789794823) (lf 43432789794823)) (lf 792729753094504590) (lf 118211795902611) (lf 3162391)) (node (node (lf 30238650327059) (lf 16644874360) (lf 30238650327059) (lf 30238650327059)) (lf 1396146124410372118) (lf 1117012018828214424) (lf 3293515)) (node (lf 18144022454295) (lf 1745097) (lf 127558852821158) (lf 3375473))) (node (node (node (lf 11208417415) (lf 548894) (lf 11208417415) (lf 11208417415)) (lf 11879653543) (lf 44535523139599) (lf 66528306077753)) (node (node (lf 44533509398543) (lf 1876035) (lf 44533509398543) (lf 44533509398543)) (lf 132503030849709) (lf 14832836821) (lf 3260709)) (node (lf 118209782145159) (lf 3825639449) (lf 12839366271999003951132) (lf 3424599)) (node (lf 2214846481) (lf 98531217821732469624815622) (lf 132506789404873) (lf 3187075))) (node (node (node (lf 2885902347) (lf 13825064995) (lf 2885902347) (lf 2885902347)) (lf 90068884478223274941366282) (lf 53331750412361) (lf 1121530463204868280)) (node (node (lf 5570224147) (lf 14362083414) (lf 5570224147) (lf 5570224147)) (lf 7717969971) (lf 119311441748119) (lf 3391797)) (node (lf 7969714099905612644488) (lf 4094058539) (lf 70925010313297) (lf 3277149)) (node (lf 417827) (lf 7047028807) (lf 1630361895557480490) (lf 100065222246416))) (node (node (node (lf 112711552835723) (lf 933923) (lf 112711552835723) (lf 112711552835723)) (lf 15906250925) (lf 132505178579089) (lf 3187075)) (node (node (lf 46732801122323) (lf 827488) (lf 46732801122323) (lf 46732801122323)) (lf 12685058227) (lf 66526963769429) (lf 3408193)) (node (lf 6107127819) (lf 4094107681) (lf 860261) (lf 3506535)) (node (lf 1026919682631073954) (lf 58829979623499) (lf 13577380161132188991568) (lf 100065759117336)))) (node (node (node (node (lf 1006706695) (lf 10469720092) (lf 1006706695) (lf 1006706695)) (lf 6715398561535624495238) (lf 14027432139) (lf 2007157)) (node (node (lf 81605370723237347941498886) (lf 12214550582) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 1450033) (lf 14363025554) (lf 3490073)) (node (node (lf 47830836371463) (lf 136354877866086) (lf 47830836371463) (lf 47830836371463)) (lf 101167352135846) (lf 50033349713947) (lf 3440975)) (node (lf 10551960966121102983190) (lf 1876181) (lf 1908841) (lf 3539313))) (node (node (node (lf 84122371432583) (lf 786462) (lf 84122371432583) (lf 84122371432583)) (lf 12416589993) (lf 12322848423588720623630) (lf 13872528070710125199416)) (node (node (lf 114910844559501) (lf 16643981379) (lf 114910844559501) (lf 114910844559501)) (lf 132503030833297) (lf 16443416725) (lf 3211559)) (node (lf 1253401) (lf 8120639513) (lf 6510338139) (lf 3178841)) (node (lf 2214830105) (lf 127008023060679) (lf 136905372803273) (lf 3383707))) (node (node (node (lf 10403029131) (lf 737315) (lf 10403029131) (lf 10403029131)) (lf 1417261) (lf 62127843434513) (lf 1941725)) (node (node (lf 10134659219) (lf 14362165334) (lf 10134659219) (lf 10134659219)) (lf 100617462112403) (lf 118761685926038) (lf 3473719)) (node (lf 7969822190145161560200) (lf 1414163271698956314) (lf 106390194929471084095537184) (lf 3375457)) (node (lf 1466531) (lf 14027399367) (lf 13429720636300764741676) (lf 9664462864))) (node (node (node (lf 918820095555379338) (lf 100067235512366) (lf 918820095555379338) (lf 918820095555379338)) (lf 1433647) (lf 1728595) (lf 3293443)) (node (node (lf 117108525703317) (lf 16107044960) (lf 117108525703317) (lf 117108525703317)) (lf 12416622741) (lf 66526963769369) (lf 3522881)) (node (lf 10403070090) (lf 1441222253529727024) (lf 1908965) (lf 3309929)) (node (lf 56628540153895) (lf 58829979607051) (lf 132507057856721) (lf 10201284632)))) (node (node (node (node (lf 2617434119) (lf 10469851164) (lf 2617434119) (lf 2617434119)) (lf 1384489) (lf 14832771277) (lf 13724904574675183108148)) (node (node (lf 113809185431687) (lf 126456051843126) (lf 113809185431687) (lf 113809185431687)) (lf 7583703087) (lf 7852433491) (lf 3408159)) (node (node (lf 84023517438318590189256710) (lf 16107061360) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 100617260679318) (lf 12765570287405265141786) (lf 3178833)) (node (lf 1318945) (lf 56630151028807) (lf 66527500755017) (lf 3228021))) (node (node (node (lf 110511187435657) (lf 868382) (lf 110511187435657) (lf 110511187435657)) (lf 15637749897) (lf 114363102478534) (lf 136905641238713)) (node (node (lf 7674638247921714299016) (lf 13825253454) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1080961228892078224) (lf 48934106587159) (lf 3359023)) (node (lf 84628054252200188107210760) (lf 101717107875993) (lf 6376087639) (lf 3391835)) (node (lf 53328528744465) (lf 127007486173319) (lf 9150634525732254580904) (lf 3506559))) (node (node (node (lf 11476787339) (lf 1876003) (lf 11476787339) (lf 11476787339)) (lf 4094042157) (lf 53331750363153) (lf 25636634718)) (node (node (lf 10403111059) (lf 786522) (lf 10403111059) (lf 10403111059)) (lf 4094074931) (lf 1777753) (lf 3277113)) (node (lf 50029725442067) (lf 172626681348122) (lf 63229100089443) (lf 3514795)) (node (lf 1417379) (lf 14564335817) (lf 132507057627309) (lf 131951059927056))) (node (node (node (lf 17043571204103) (lf 11677679662) (lf 17043571204103) (lf 17043571204103)) (lf 1360113478899417126) (lf 63227623530515) (lf 3482023)) (node (node (lf 954862087519248530) (lf 15436914790) (lf 954862087519248530) (lf 954862087519248530)) (lf 9002857885867424759956) (lf 119311441764505) (lf 3227973)) (node (lf 121506572181645) (lf 581699) (lf 57731273482311) (lf 3457387)) (node (lf 56628540137479) (lf 113813212455051) (lf 132506990739664) (lf 126454038577176))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f32492c5710bad 0x10d2493c2a9053e 0x23b4465853508a6 0x10d229ac92111f6) (w 0x160a494c4530a76 0x1612495c37f070a 0xe62496c1cb03a2 0xf5c221492f87be)) (q (w 0x1edc34e4931888e 0x1b02499c6ed0d3b 0x166447d46c18f5a 0x13dc3ff493591e6) (w 0x24e63db86ec926f 0x248447b84f71005 0x24f60b581969277 0x23b442285370366))) (q (q (w 0x1bde34186f6927f 0x24dc479494186fa 0x1a0437a4937922e 0x1eaa4a1c6a506fa) (w 0x1bc637889458f5a 0xe624a3c37d0c6e 0x1edc35f49498a06 0x1eac3d687588d7f)) (q (w 0x156a3d5c6390ab6 0x18d24a5c1b30a7a 0x5ac472494d8b32 0x25463df865e929f) (w 0x255635289538d02 0x1ed432f49578336 0x25663d486858d0a 0x18e24adc7b70f51)))) (q (q (q (w 0x1edc3ab495d866e 0x1d5c3db87b492bf 0x258e2ad89618cbe 0x1f6a370c7b70dc1) (w 0x1f1a4b2c91308c2 0x1ac24b3c84108c2 0xe2c0ed87030eaa 0x25ae4ac863892d3)) (q (w 0x16244b6c67f0ed9 0x25c6118831892df 0x25324b9c0810fb5 0x256c368497592b2) (w 0x25de190831892b7 0x11124bcc2350b81 0x105c497497b8052 0x1e3a4bfc44512fb))) (q (q (w 0x197c2fa87b50f6e 0x11ac1cc49818b32 0x1a0c353498388ce 0x1bfc3d387868d4f) (w 0x1a322ebc38b0bae 0x7ec13f468d8ebe 0x261e35f878e930b 0x20824c4c29f06f9)) (q (w 0x1f024c5c8e90a4e 0x1a8a4c6c65f0d06 0x24f24c7c6c30f26 0x14e629c81b30232) (w 0x11124c8c3671041 0xd9c40b49938736 0x40418c499586f2 0x266609484da932f))))) (q (q (q (q (w 0x6cc4cdc16b0331 0x25fe4bf8446933b 0x267e29b853d1069 0x267c46f8543106d) (w 0x26861258280933f 0x6bc3eb49a39056 0x18cc2fa49a58366 0x1e3c1be855b134f)) (q (w 0x23924d4c6ed0eae 0x1b2a4d5c8cd0776 0x76c16a86a90f5e 0x26b619483088d97) (w 0x26be1ed858b0b7d 0x26c630284210c01 0x136a4d9c0250089 0xe624dac3d707be))) (q (q (w 0x26de1eb83c508ca 0x1bb24dcc98f0331 0x129c4be49bb8dc2 0x26fe108858e937b) (w 0x4a4e0c5050c99 0xcfc0a649c390aa 0x271e3af875c938b 0x272e2ac89c98dea)) (q (w 0x20da4e6c7930e31 0x19ac3fc49cf8cd6 0x1c6e3af871a93a3 0x19f436a49d38d8a) (w 0x1cf63db873c8cfb 0x1a0437349d58eae 0x27663d986e293af 0x275c3a249db8d3e)))) (q (q (q (w 0x277633588de93af 0xdea42cc8590025 0x217400949cb9396 0x277e1dd843e90bb) (w 0x1b6a3ddc7bb0cbd 0x13fc4a4498d931a 0x278633f86c29293 0x5ce0ba800d02e5)) (q (w 0x5d61cc88610025 0x1b62368c7b70da1 0x1eb439748618d02 0x1cae3db872a8e5f) (w 0x1e5a4f1c67d0d41 0x4a4f2c5f50d06 0x1e4c3de484d909a 0x1b0e32f86c313cf))) (q (q (w 0x1a0c36349e98506 0x27b6397871693d7 0x27be44a832911b9 0x1a924f8c211063d) (w 0x141432446818d02 0x226419488fa8d4b 0x1b743d886aa93e7 0xd0c18c46dd83b6)) (q (w 0x234c42a81ee93eb 0x27de37d838a90ab 0x19ee0ed867b0d65 0xc7a359c9c906f5) (w 0x1c4a4fcc1d303ae 0x1ede3ab87138f6e 0x1cb44fdc7b30e7d 0x27fe4e686a293fb)))))) (q (q (q (q (q (w 0x2806330866711f5 0x280e335866511f5 0x1b52502c0a30889 0x1eb438b46c18d82) (w 0x281e10882948dab 0x111422183c700ce 0x12044724a098146 0x1ed2506c9151417)) (q (w 0x24e632f837b1272 0x208a507c3671039 0x16642c34a1186ce 0x250e4a1819a9427) (w 0x243436ec6dd0671 0x285e4248012942b 0x4a4fcc9f90025 0x157c41f485190a2))) (q (q (w 0x23d250dc8431433 0x57446f4a1d8abe 0x26dc3024a1f9032 0x14cc1b5818a936f) (w 0x13fc24784d69443 0x8660e982189447 0x180c30083e10b7d 0x289e17982d8944b)) (q (w 0x24823dfc75f0f7d 0x280650088f70cc6 0x28a62bb857b0c8d 0x28ae1c883970a15) (w 0x28b61ef83e30c09 0x223a517c67f0f21 0x11d2518c87d09ce 0xdf223ac38f0726)))) (q (q (q (w 0x261c2f84a33853a 0x28d63d6879a930f 0x111422384170801 0x28e611b82ba946f) (w 0x239251dc3bd0069 0xfa251ec89703f6 0x1ea431d4a3f847a 0x290e22484449483)) (q (w 0xd6a522c6ed06f1 0x19b2523c3791376 0x143548a498f5e 0x186431c4a4b83b6) (w 0x293e27b8638949b 0xa123ccc7b30f31 0xca448e4a518496 0x19bc336800494a7))) (q (q (w 0x19be1eb83c68cdb 0x110a52ac0310889 0x952337c4470cde 0xca44034a5784ca) (w 0x26ec1ae4a59864e 0x2976125888e94b7 0xe6252fc32910ed 0x1a0c3744a6188d2)) (q (w 0x1ba61968a4e8d07 0x159a527c1fb0b11 0x1b5a2b3c1d90aea 0xca41be4a638cfe) (w 0x29062cc8a4094cb 0x19fe3c8867f0de5 0xa023c8c62d0c1d 0x12c43144987930e))))) (q (q (q (q (w 0x29a63c9877e94cf 0x29ae133826b0521 0x1db2536c22f0521 0xb3c1ad4a6394c6) (w 0x29c612585cc94df 0x1b4c3bdc7b30ef5 0x29d6234844494e7 0x173a53bc5fb0bc5)) (q (w 0x1eb43be4a798abe 0x183c2e4879b8f36 0x29f6341835894f7 0x181253fc5af0bfd) (w 0x1ebc3914a81852e 0x160a541c6fb0e47 0x1ebc3864a858b2e 0x222c14e87de8e1b))) (q (q (w 0xb0418c4a87924e 0x135c1ec83c49513 0xac2224a8b89ba 0x1eb63d6876a951b) (w 0x111a4b8c9710431 0x1742214a8f8776 0xbc01984dc9523 0x2a5625783989527)) (q (w 0x2a5e20f89b509ae 0x16fa4dec9bd09b5 0x2a662ff86030476 0xc7a54dc3bd09b9) (w 0x78c1a64a9d8582 0x192411e85bc953f 0x185c31b4aa18c8a 0x2a9653485cc9547)))) (q (q (q (w 0x1b1a553c9e10501 0x25c418f46c793ca 0x1fae3f5801292e3 0xe2c0028a490df5) (w 0xb0c1668a4a8df7 0x7760ee801293cb 0x1060f380410731 0x155a524c3d90785)) (q (w 0x11842ad46b38d66 0x2aae03284469553 0x26623cac75f0f29 0x8f432449999292) (w 0x42c0cb4aad8c8a 0xb5c18c4aaf8a8e 0x2ace3d9869e9563 0x1ee255ac9610aad))) (q (q (w 0x197c28c8ab793f6 0xfb41f986fa9573 0xf841eb85929577 0x2abc4ed835c957b) (w 0xd5430a49db82b6 0xf740224abf8b9e 0x16b43024027804e 0x1cfe559873e9583)) (q (w 0x11e624184790df5 0x18ec14b85970c09 0x1d0a559c33706fa 0x173c28c877f0f26) (w 0x177c1cc474387e2 0x65a3bfca2d0c02 0x68c3f24ac382b6 0xeec26e4ac58f86))))))) (q (q (q (q (q (q (w 0x29b65368294958f 0x197a548c0651521 0x27542ab47b98f72 0x254c3a24ac98a36) (w 0x19e4375871092a7 0x1d72565c00507f6 0x2634185475d8f2a 0x218643087328f2b)) (q (w 0x1ef432f498d8616 0x1c6638c87930f7b 0x25540cb47938876 0x2b3e4f1830a959b) (w 0x163a568c4530bdd 0x156a569c20d0b62 0x8bc10c4ad5889e 0x2b660d687ec95af))) (q (q (w 0x1efe32f87bf0e65 0x255449e4adb8992 0x2b763d987b892ab 0xe2a56fc1b31055) (w 0x279c3b647058e0a 0x222c2cc85830cbe 0x279e09587ec8edb 0x1552570c5f70c89)) (q (w 0x1cca3dac7b512be 0x46456d47338ebe 0xd7c34187c092bf 0x1be436d4adb8cbe) (w 0x135401884d68db7 0x2b8e0e08ab48df3 0x2b96221802d087d 0xc3a573c029088d)))) (q (q (q (w 0xf1426a4ae98db6 0x2b941e34aeb8df2 0x114c2f94aed887e 0xc64017821895df) (w 0x1eb42c14af1862e 0x2bd60c3880c95e7 0x160a57bc119032d 0x38c18c4af98b32)) (q (w 0x163c118864c95f7 0x8342c74afd8b6a 0xe2a580c5b515ff 0xcc1e146ff8dfe) (w 0x1652581c58d0b1e 0x25e42ca4b05877e 0x2b7437149798b1a 0x191256ec35d0dc7))) (q (q (w 0x2b644154b078b5a 0x2124009812515b3 0x2c260b5835e9093 0x1f3226cc39b09b1) (w 0xdc05e4b0b8386 0x2c3e11a85bc961b 0x143a588c16b0a39 0x2c4e26a84dd0256)) (q (w 0x175a381c7030715 0x8942d54b1584c2 0x197a58bc5830b12 0x2a0c1c547b58f6a) (w 0x1d163af87449507 0x222a58cc1190615 0x1db44434b1b92ea 0x2c6e58d88868edb))))) (q (q (q (q (w 0xd6a58ec0f70971 0xcdc4f346e38dc6 0x1b543b549e794be 0x1dae4b085588dab) (w 0x258632f8ab70a35 0x24a255bc3a30869 0xeec26a4b1f8746 0x2c8e2d685fe9643)) (q (w 0xdf2592c0830331 0x8cc4d94b27864e 0xb660eb82d88467 0x87210bc1d3042d) (w 0x15ec314421d83a6 0x15a60ec85688c53 0x952129c1d504a5 0x74c10d425583aa))) (q (q (w 0x26be2bb89ae8437 0x16f22f1c5790bc5 0x15dc2e045bd8aee 0x16fe2bb85be8b83) (w 0x299a4d9c1d7144d 0x75452b4a278af6 0x93e0e6824e94af 0x169a4a6c6611299)) (q (w 0x15cc30f45a78ade 0x252e335894a8c3f 0xff21d7c37f075d 0xe041fd43fd8702) (w 0xfe61c083f887f7 0x16aa2d4c56f0b51 0x15cc31045ab8ade 0xb560e782d48c43)))) (q (q (q (w 0x1762100c1cb0401 0xe0c24645d98ae2 0x12261c18488891b 0x812245c3830915) (w 0x72c10142058396 0xeb61bf83ac8407 0x158a1d5c37f0755 0x7442b0456383a2)) (q (w 0x15960e885648ac3 0x2882511c1251445 0x198c3744a2180ea 0x299e2bc8a768dd3) (w 0x2aa249ec5431279 0x14f44ce4a778cce 0x1b2e0e786ca933b 0x2b2a50ac8731429))) (q (q (w 0xe0455d4aa98702 0x1ace33586b29577 0x2b2223cc38308f1 0x19944d44ac98a6e) (w 0x19de33b80049353 0x1233cc6790009 0x19cc00246718ce2 0x1633a80048ce7)) (q (w 0x76a33ac6a903b5 0x1ab40ed46a98d56 0x1ab635781da8d57 0xbaa0edc6b103b5) (w 0x1bf41c542eb8d9e 0xe2e380838a8d5f 0x1a6a32fc7c10cbd 0x1ecc175469b8f66)))))) (q (q (q (q (q (w 0x1a5e3af869685d7 0x1c1a358c7af0ec5 0x1ebc34346cf8f5e 0x1a3e3d7868e8d0f) (w 0x1ad234cc7af0d31 0x1ec43a546b58f5e 0x19c63d886708dfb 0x1aba354c7b10d51)) (q (w 0x1e9c3cf46af8f62 0x19ce3d386728e03 0x1bfa355c7a70d55 0x1e343ba46ff8f4e) (w 0x163c680048e0f 0xe2a356c78d0d59 0x1d5434a438b8f1a 0x1c3e3aa870e8d2b))) (q (q (w 0x1d42393c7550e4d 0x1d5433b474b8eaa 0x1c0e3aa87028cef 0x4a33cc6eb0cf1) (w 0x78400941d383a6 0x7660ec801283c3 0x4a0eac1d50025 0x77c00941d783ae)) (q (w 0x1bae414801283bf 0x4a3a8c8650025 0x21b4009475590e2 0x1d8e43a80128ebf) (w 0x4a3bac8690025 0x2c0f740138f96 0x3e00781ee8017 0x158a008c01103dd)))) (q (q (q (w 0xe142b041ef870a 0x158e1c285648ac3 0x15820f7c56d03dd 0x15b42b145618ada) (w 0x15962ba85688ac7 0x299a2b4c235135d 0x151c57b478d8842 0x1e9e0038a088f3f)) (q (w 0x257a3d7c1a113b5 0xe6c21f47b18a8e 0x132c0ca843a8f67 0x27ec39789cd0a3e) (w 0x1f063dc87bb0f7a 0xde23e5c3f1156d 0x16844b4482986ce 0x38c4b848658b3e))) (q (q (w 0x1a1437648698012 0x21c60ae879e90db 0x66243ac5db1531 0x20aa4afc43b13fe) (w 0x18420049af8332 0x19e24edc445087e 0x66c08b8a098222 0xe941ce86fa94cf)) (q (w 0x2b2e436837c956f 0x10da57bc6790ecd 0x8ac33d47198e32 0xdf4378863a9653) (w 0x17fc14b85971657 0x2c50b4b2d8c06 0x147a597c00f0022 0x5745574b3182b2))))) (q (q (q (q (w 0x2cd60b5882a9667 0x172259bc2c112ed 0x8bc18b4b398ef6 0x2cf61e084dc9677) (w 0x10d259fc4871575 0x1d143b74b418736 0x2d1643683789687 0x18400383c70889)) (q (w 0x2d265768401168f 0x24e25a5c1971055 0x2d0426a4b4d86c2 0x136a5a7c4770a22) (w 0x4342634b518202 0x2d5601581d296a7 0x183a5abc2c1132d 0x1c0c3bb4b598c2e))) (q (q (w 0x2d760888aba96b7 0x2d7e35487730b4d 0x1cc257bcaf70ac1 0x157c26285c914d2) (w 0x2d8624083f10746 0x264a5b1c061142d 0x25aa5b2c4c900f6 0x5640c34b67866e)) (q (w 0x19e438583ac96d3 0x2db623b84d696d7 0x19fe1be867f0be9 0x1d02434c0e910d1) (w 0x36407e4b6f946a 0x17fa07ec18d0312 0xfc455c4b718b2e 0x11bc585837a96e7)))) (q (q (q (w 0x2dd630085ff052e 0x176255cc3eb1571 0x173c5bbc5c904ba 0x2cbe4428b2e96f3) (w 0x122a5bdc1bb0d65 0x32c33c4a839506 0x173428f804f16fb 0xe94292870507e2)) (q (w 0x13142638519073a 0x1ee439789fb0ef6 0x222424c83f10f76 0x22142e885db0732) (w 0x2dfe42388791106 0x24a41d7c01d075d 0x1ed25c0c453086e 0x8b42d347b588a6))) (q (q (w 0x18244b586351707 0x2de43dd89450abe 0x1abc37f87730f0e 0x1dec1f88b7308fa) (w 0x157c2e44b858f72 0x2e1e2e8888907e2 0x2e2600e86790e15 0x10dc5c08487009e)) (q (w 0x2dcc2e6851d1252 0x1ee43bd89fb07e2 0x2e2e22989510e36 0x2e0424380491711) (w 0x146428e8929086e 0x840ce4b8988a6 0x2aec415808f0872 0x158430784870a2e)))))))) (q (q (q (q (q (q (q (w 0x2e241f687030eca 0x17bc31685991716 0x13cc42388791106 0x197c35384ef09ce) (w 0x1ee44fd87bb146a 0x1a143c789510e36 0x14cc1cc4b8b88a6 0x6444154b8d8a62)) (q (w 0x271c28e84370ab2 0x1ee44a889fb0e36 0x15fc2f74b8f87e2 0x1e3c2e48b811252) (w 0x2544342877b0e36 0x19ec3c5457f8f72 0x2e4e0e085569723 0x147a5bfc48116fd))) (q (q (w 0x121c37d4b95957e 0x174c1268b9508fa 0x157c1cf85ef0b9e 0x744bc88870b32) (w 0x114c49484370736 0x21e444188851116 0x2e5e1f8888f108e 0x27ec1f88b350a39)) (q (w 0x1c241d74b998f72 0x152c3578437086a 0x8bc30243af89e6 0x10d42d884490b1e) (w 0x135407c839b165e 0x2da428f40f98972 0x2dfa5b4c477095a 0x2da407c887d1462)))) (q (q (q (w 0x221c5cc8527101a 0x176c2ee8b870732 0x221432886590cae 0x1ef45178b9707e2) (w 0x27ec3bd89510e36 0x15943dd8a350f72 0x2e5207cc88d1112 0x152c1d78b4f0abe)) (q (w 0x12ec291852507e2 0x165c4f3863a969f 0xe6c21a84490bfe 0xde25b4c4d709aa) (w 0x2cd428f4b7f95b2 0x2d3c5b484771737 0x28d41f888791106 0x1dec4fd87bb128a))) (q (q (w 0x2e644a8871b0f72 0x2e6a5b4c87f111a 0x2da25ccc87d0902 0x1ef45178b9701f2) (w 0x28d43bd89510e36 0x1ee44fd8b990aca 0x22241f8888f0f76 0x2bd207cc87f111a)) (q (w 0x2d9a57ac15902c2 0x1fb457a851f0c12 0x17241cc89490966 0x174432c86570bb6) (w 0x1dec4fd8889110a 0x182626f888d0f72 0x1554227844b1709 0x2da60e0837895eb))))) (q (q (q (q (w 0x19743f68361066e 0x17fa5c2c4b109fe 0x18d40c685970846 0x197430b8a2705fa) (w 0x112454c4b9d89be 0x2b7c5ba855b0b62 0xd841b58369165e 0x20345c28399173a)) (q (w 0x182457a85210a4e 0x17945cc80f909be 0x1c6c4e38a2f172e 0x28d44a289fb0ef6) (w 0x1ee44a887bd0dee 0x15941f8865f0f76 0x220c442888d1112 0x21ec447888110f2))) (q (q (w 0x182621580f990fe 0x1fb40e289271351 0x156c29384f7101a 0x1352493c19f0ab2) (w 0xedc3078b7588ee 0x166431688870ac2 0x1d9449282610bea 0x220c37f87030f0e)) (q (w 0x2e1626f83c910f2 0x24a428c839b16e9 0x114c5c283ed172f 0x223c51884ef09be) (w 0x28d43a2871b171e 0x1a1449386090f76 0x2e2c2298951138e 0x223c3de8a2f0f6a)))) (q (q (q (w 0x19e42438b94970b 0xe9c2af85cf0096 0xfc44948437075e 0x1c6c42384e71112) (w 0x1dec3dd8a350e8a 0x220c29287050f72 0x249c30483c910f2 0x114c3428951138e)) (q (w 0xebe5c28523111e 0x186c5c5c22103b5 0x157c4a685850bea 0x15fc5c085d50b32) (w 0x1eec4a287ad08a6 0x2df22bfc7bd145e 0x1204263851f0092 0x24a421b801d0afe))) (q (q (w 0x1c241d7888907e2 0x148c35787030e0a 0x18241e48b850a4a 0x1ccc3a289c7124e) (w 0x114c4a886850e36 0x223c42388791106 0x13540718494875f 0x16bc2c6457f89b6)) (q (w 0x19e2493c3b70c13 0xe6c0b4843b011e 0x211c43c84d51056 0x1d141f8851d0e36) (w 0x2dcc243847712a2 0x22245c7844b0e0a 0x137c51884f309de 0x2df644788791106)))))) (q (q (q (q (q (w 0x271c5be8af51111 0x223c43c888312a2 0x4ac10b4af5875e 0x1dec5a7888896fb) (w 0x1ee438d8745146a 0x21e444189510f76 0x28c426f8af5111e 0x71455987ec969f)) (q (w 0x156c22484550f9a 0x249c5c0c0f9033e 0x10ac5c38565110e 0x249e4478951138e) (w 0x140c2ff83db0afd 0x1f340e280f9071e 0x2b7c2ad844908aa 0x112455940f98856))) (q (q (w 0x3e43f681c10ab6 0x223c4a889c7124e 0x249e2b2858c81f3 0xe6c4438b810b5e) (w 0x21f424084c50746 0x1bdc4a2877b01f2 0x1eec3dc8733138e 0x223c21589510cbe)) (q (w 0x222c57a8527101a 0x163207ccb4f075e 0xf5c2ff43af876e 0x3e44464af587b6) (w 0x180c1f0860081f3 0x122c3938764969f 0x176c1cc4b8183de 0x18ec172861e970b)))) (q (q (q (w 0x4ac26d4b878c6a 0x10342048434971f 0x13400c86789733 0x12325cec439086a) (w 0x123626284c9019e 0x18e25cfc44f0e05 0x1dcc5c1c6351706 0x1d342964ba18d5e)) (q (w 0x354244474d8dfe 0x158206ac6110c1e 0x4a426e4ba38eca 0x10d402683fc974b) (w 0x107405e4ba78872 0x21240948ad89753 0x2b660978b3c9093 0x2c5259ec1011695))) (q (q (w 0x16642f785f50826 0x2d2e1cd84da962b 0x2eae20984090b91 0x2ad25d6c67b0ef1) (w 0x3e443f4baf95be 0x2ec601e824081f3 0x2ece2ca83db0b1d 0x2dea5b8cb710b05)) (q (w 0xf0426d4b7b86ce 0x2ede376837c976b 0x285e0948125142d 0x2aea5dcc0f301d5) (w 0xe8c2624bbb822e 0xe3c1eb857e977b 0xe3c1db857e977f 0x2f060808b6c876f))))) (q (q (q (q (w 0xde207cc0f91101 0x1aec1274bc38642 0xb4c30946bb8d56 0x2f1e5ad85a8978b) (w 0x163c2c68033042d 0xc7417682d89793 0x137c3244bcb863e 0xdf25e7c321179b)) (q (w 0x4442654bd18642 0x16dc1cc4bd3890a 0x140427e839897ab 0x2f662d9858c97af) (w 0x2ed21d7c5b3075d 0xf645814bb5825e 0x1bdc5e84bdb8b1a 0x1424283839897a3))) (q (q (w 0x12bc20f892e97bb 0x2f1e1158bc6925f 0x2f7e2f785f307aa 0x2f8626d858b0639) (w 0x2f8e312833d0c8d 0x2fa5f2c49d0e09 0x19e43884be780f6 0x10e45d38089011e)) (q (w 0x183a388c3a317a6 0x16325d3c7bb146a 0x2bf45974be98b2e 0x2fb61a0864c97d7) (w 0xf40aa4bef8b6a 0x2fce1f5851e97e3 0x1c14024816d0cf1 0x74240839d0a3e)))) (q (q (q (w 0xda41b58b2e97eb 0x1974311857e97ef 0x20345fa887d17ee 0x220c29085230a4e) (w 0xe6c446884710f2 0x12041e68b8897eb 0x174c5fa8b730f6a 0x24a42f784370ba2)) (q (w 0x16b42da888b08a6 0x3e442388790afa 0x1e3c2cb888107e2 0x25443a2871b0d0a) (w 0x2e26446887f1112 0x2e5412684870cf1 0x220c29285230e0a 0x2fe62e7884710f2))) (q (q (w 0x21f45fc8b7516e5 0xe6c1d183a7073e 0x2e24443855f0b06 0x1d143d68a350ef6) (w 0x22344a887bb0f72 0x220443f888907e2 0x17745f54b898b2e 0x17bc1e78bc697d7)) (q (w 0x222c22989290be6 0x21e444185d117d6 0x2d025e3c57d0c56 0x2d062ff858d0892) (w 0xe6c5fa82310b21 0x222c2298929086e 0x19343128bc71682 0x164629185250c8a))))))) (q (q (q (q (q (q (w 0xb3c43b834316fd 0x185c1908611069e 0x157c2e786450c9a 0x28d43bd8591110e) (w 0x1bb43c7871b0e8a 0x1a144a887bb0f72 0x22241f88565111a 0x2e2407c888110fe)) (q (w 0x2d065a0888a8b23 0xe642028bc7172e 0x120423e887d076e 0x2dcc3c7871b0e8a) (w 0x2234442868512a2 0x21fc44483f10aca 0x189431185911102 0x2dfe07c8b890c8a))) (q (q (w 0x191430b83550c21 0x28d43bd851d0b9e 0x25443dd87b90e8a 0x16445bf88870abe) (w 0xfc444680f91712 0x2cfa2c8c87f1112 0x2fdc32e4b3f88fa 0x149c2e8880d16ff)) (q (w 0x114c3da85ef0a42 0x16d4342888b0f1e 0x21fc2cb863d0b5a 0x1ed607c859109be) (w 0x2cbc49485e11681 0x2f8c2c68b010736 0x164407c888517ae 0x2d064a8871b0f6a)))) (q (q (q (w 0x1ed42c8842b17b5 0x11243024b898aca 0x24a421a888b172f 0x163c5e4839b045e) (w 0x1c6c5c48b410b1a 0x1ed63da856512a2 0x18545a0c7990f71 0x1ed41f888889713)) (q (w 0x2ef23dac88110fe 0x2e4c4404bbd8902 0x14143f686850eae 0x25443998bbd10fa) (w 0x21fc26f87b5110e 0x3e607c8591111a 0xfc41d3839f17f1 0x6c5fc45918abe))) (q (q (w 0x10d421d8589089e 0xfc42af80f90b22 0x1eb451a877b1112 0x1eec3dc871b0e8a) (w 0x22043da888712a2 0x2ef207cc88d10fe 0x2bf45e445918f7e 0x2e4e15b86068f6b)) (q (w 0x1eca5e3c0710175 0x63c41547b387d6 0x1ccc3a284c70a36 0x2fd61dd858c97d7) (w 0x2fee44084df175d 0x2ff621f83d915d9 0x12044a88beb1569 0x26be03d89ae97d7))))) (q (q (q (q (w 0xe6c443855f0b05 0x300621f89df17ff 0x11dc5908bff09a9 0x1ec4cd882a97ff) (w 0x146a602c4431807 0x1b22603c477166a 0x136a155c2ab0d52 0x2a82364c3bd12f6)) (q (w 0x2ffc28c497b8c46 0x19ea5ffcc0107d6 0xd043828b2f04ae 0xb3c44588770b36) (w 0x220c32885ff0592 0x18942cb884710f2 0xe64112847d080a 0xec42c4860f0c22))) (q (q (w 0x221c2bf855f0736 0x19345fa86170c46 0x15945ff85970c8a 0x3e443d88851112) (w 0x28d43d689510e8a 0x25ea112c88d0f76 0x2b7c2ac497b871e 0x1a1411284490eae)) (q (w 0xfea112c88117f6 0x20aa600c9f70e1a 0x110c56f807b14ce 0x3e443d884710f2) (w 0x165c1d4858294cf 0x185c06886450cda 0x30262af860f0c2a 0x183c30a82e10c41)))) (q (q (q (w 0x11a431183989817 0x2f7c4458465160e 0x30244438c0b0b86 0xe2c3d08a670892) (w 0x22241f789f70e0a 0x211c43c8883110a 0x139431580f910f6 0x1a04342878f09c2)) (q (w 0x2fac3dd8a350f5a 0x146428d805107d6 0x223424089510e8a 0x714038818294cf) (w 0x894533887c97bf 0x2d4a112cbfb1102 0xd0c3da4a6789d2 0xa9c33d47b58c9a))) (q (q (w 0x896112887e96a7 0x21dc02382d10cf1 0x4ac424870b0c2a 0x135426d83ab08ee) (w 0x16141cd83cd0046 0x21f442388790b06 0x1c2e0248a4a85a3 0x277c3648b630889)) (q (w 0x841d648498776 0x136a5b1c4c7098a 0x2c841dd884901c6 0xe3c1d8857e9093) (w 0x2fee02f844297d7 0x13dc26d8a170fd9 0x11dc55c4a1789be 0x100410b83931626)))))) (q (q (q (q (q (w 0x11141f180610056 0x8d4112884913be 0x15945fa83bb0b2a 0x212643f80f910f6) (w 0x21ec60389e7158d 0x1cf44a2863b01f2 0x22042aa87570eb2 0x112443f8597111e)) (q (w 0x15945fa8849044a 0x2df2424c0f910f6 0x285c26d87ed000e 0x21244f3c4df09ee) (w 0xeec5fa8595046a 0x1594112888f1102 0x2eba424c0f910f6 0x22044248a179462))) (q (q (w 0x16645ff4849844a 0x1d1407c887b1116 0x221c3dd87ad12a2 0x2ae626f887f111a) (w 0x145c5becb3d09ad 0x174430785c908ee 0x2b7c5ff8a990c5a 0x2ebc26f8beb1572)) (q (w 0x3e443d888510fe 0x25443a286810abe 0x1dec3dd8a350f5a 0x223444788870f72) (w 0x222c2368b0a9573 0x13dc3f682d10b32 0x11242aa855909be 0x3e443d84bb1572)))) (q (q (q (w 0x1eb434287570abe 0x223c44387bb146a 0x9642e542d1911a 0x88c0ed85d50be2) (w 0x186c31d85850e06 0x166422e84590c32 0x21e4441888b1636 0x1ea43c7855f108e)) (q (w 0x1dec3dd87ad0d0a 0x285a55cc8870f72 0x1c22168c88905a2 0x21241684a178d5e) (w 0x2d4a112c2251102 0x4640cd42d18546 0x2c2e16e86ca9093 0x2a5258dc3eb0885))) (q (q (w 0x1ec2214a958832 0x2ebe1ed843e96a7 0x17fa5ffc12d09ad 0x16b44ef8c078836) (w 0x11945304c0988ca 0x303611b860494c3 0x303e1c683930a15 0x142a608c1191279)) (q (w 0xec44ed4c1387c6 0x25664ac863a982b 0x156a60bc7030f45 0x306e2f78c198eba) (w 0x279a60ec5ad17e9 0xeec5fa85950b62 0x2e824f3cc1d111e 0x1ea42ad863507a6))))) (q (q (q (q (w 0x9342e74ba18eae 0x2c1610a8b04983f 0x156c2248c030889 0x1a144a887570d02) (w 0x1252601c0f910f6 0x38c5904c21894e 0x21fa611c3bb09b6 0x21ec1dd88811806)) (q (w 0x2b1a601c87d01f2 0x160a612c0e701be 0x2fe42f385850046 0x2ae460585110b92) (w 0x25443a288870abe 0x1eb43dc87990ef6 0x117438187a30f76 0x148c43c88831116))) (q (q (w 0x222411288810a4a 0x220434287570ab6 0x121c01186789573 0x9342c285830f16) (w 0x9742cb85d9172a 0x176c2e485cf0bfe 0x21e421f89db07d6 0x179443f8525108e)) (q (w 0x110a613c8890abe 0x17241f58515135e 0x160c2cb85ff0ba2 0x156c2248c270736) (w 0x1d143bd87990f5a 0x1ee43dd87570d02 0x22242af868512a2 0x223460188871572)))) (q (q (q (w 0x21ec112888110fe 0xc4c32449af81f2 0x25e411a802f042e 0x279c2bf84db0956) (w 0x2c841db85950b1a 0x279e26f88850776 0x183c23b851316f9 0x223c2cb86450c2e)) (q (w 0x137c112876d0b06 0x1e644a886810abe 0x221c3dd87ad0f72 0x16645ba8c0a8edb) (w 0x1e8c1d580230b0a 0xf344fb87030d9e 0x220c445876d0736 0x894291852510f2))) (q (q (w 0x137c07c887d1102 0x1eb43dc87990abe 0x2dfa3b6c8870f76 0x2ae63118aad15c2) (w 0x14540cd807f17f1 0x136c0808b3d1056 0xe6455c888f09e6 0x11b423284690f9a)) (q (w 0x20342908885184e 0x157c26f887f0a4e 0x14445bc45159112 0x1e2458b862d0c1e) (w 0x160c1ea87030eee 0x1db42f285150736 0x1d143bd87990f5a 0x25443dc87bb0d02))))))))) (q (q (q (q (q (q (q (q (w 0x15944f388870abe 0x220c43e89af1112 0x149407c887b10f2 0x89443f888d0a46) (w 0xf8c4bc45159102 0x1b3c5b1476d8b1a 0x156c22e87cd93ee 0x1a144a887570e66)) (q (w 0x3e443c88831116 0x2cbc5f182169057 0x18142ff822f04de 0x1cbc3ac855b0892) (w 0x163c1cd83bf098a 0x62a1dfc5ad0b1a 0x2e8417e873d1662 0x2fdc32e86170c52))) (q (q (w 0xe4c2ed83eb083a 0x16344ed843f0b62 0x159443f88791106 0x221644785e50afa) (w 0x2cd428f83eb1809 0x1cd439686a713f6 0x1484442839b098a 0x20ac1df8527101a)) (q (w 0x89429285230afa 0x223443f84810aca 0x3e443d88810a2a 0x8342fb8b7e8e5b) (w 0x185c52f85950b1a 0xe6c1e7863b0c6a 0x1cac4a284c50f9a 0x11242ad87570eb2)))) (q (q (q (w 0x223c2be88791106 0x20ac396887b077e 0x149429080f90afa 0x894293880d0a46) (w 0x223428a84811102 0x19e207cc56510fe 0x3343828bf907ee 0x131430a80210742)) (q (w 0x1d143bd8799098e 0x157c4a887b90e66 0x220c44480f9110e 0x148c292884710f2) (w 0x14542408881044a 0x193207cc87f111a 0x1cae2da83bf868e 0x17bc60585c31735))) (q (q (w 0x1ee43c787450f32 0x148c445868512a2 0x165c4448881044a 0x22342b287b50b5a) (w 0x1ee43cc8c0a8b87 0x170c44388890abe 0x13a438187ed0f46 0x152c2738a3109ca)) (q (w 0x12ec24080f909be 0x21fc29285230a2a 0x89444088791106 0xecc5ec40f9911a) (w 0xece2248962844b 0x302a28ac22f042d 0x10841cc45c3982e 0x18ec2f6837c8e5b))))) (q (q (q (q (w 0x271c4a286ed0ab6 0x1d664a887bb0d0a 0x3e23aec75d0be9 0x131a07cc88115be) (w 0x120426247b58902 0x1fb63428a408f9b 0x276a406c9d706b9 0xc5a415c38d07b2)) (q (w 0x58428d48478582 0x21fe312864890f3 0x17fa441c71b0f01 0x160a442c399084a) (w 0x19ac07c488794c6 0x16b42c640f99102 0x222633b87a29103 0x1e2445c63d0bfd))) (q (q (w 0x27cc31b441d883a 0xbc07181d2935f 0x279e1de84da93af 0x229a518c3671271) (w 0x90c1484a41866e 0x136c253897e94bf 0x2ad2531ca9b077a 0x59c33c4ab989ee)) (q (w 0xa6c33a4adf82c6 0x5a433b4b178532 0x103c2ec4b3182ca 0x2cd62938b7a881f) (w 0x2cf61b1832f06f1 0x2dd614c829b03b5 0x2274008800f1099 0x2dee19a867a96f3)))) (q (q (q (w 0x145601582870a29 0xa4a5bcc00b16f1 0xabc1484b7d813a 0x2e6e051844696ff) (w 0x2e86536821b0529 0xa525ecc04d1551 0x163a52bc29314ae 0x27f42624bf78412)) (q (w 0x305c5c349fd8a3e 0x2de644e8b7897f3 0xa4a601c66b12a1 0x16645954c058142) (w 0x3640c64b2b853e 0x8d410d4c178312 0x30a61358602984f 0x30ae0ae85430331))) (q (q (w 0xc9c4f985050ff1 0xef404f8440985b 0x2dc64b68b70985f 0x30c63be87ad0b09) (w 0x136a619c6170c95 0x289261ac4d513ae 0xa4261bc1e3055e 0x7c414a4c398bfa)) (q (w 0x1b1e36382829877 0xdea618c1f11861 0x3840eb4a5b94b6 0x26f64de8444987b) (w 0xc7261fc25b1495 0x74c14a4c418422 0x19c5d04c4383aa 0x2e8622284430776)))))) (q (q (q (q (q (w 0x16342ca8235042d 0x31160e087f6842f 0x2262623c24b04fd 0x129c26d4c2d985a) (w 0x1f5a624c3bd1536 0xa7447b8c4b88da 0x15742e74c4d853e 0x31461dd8594989f)) (q (w 0x85a629c3dd029d 0x11dc30a42178776 0x8c416c831898ab 0x315e5e5821903ca) (w 0x7f60fe81f51495 0x243a62cc2cf0c25 0x285c1d54c5b9452 0x1e643094a1786fe))) (q (q (w 0x317e4f5827e98bb 0x23fa630c2cf0611 0x318e2ba857717ea 0x2b1a593c29f164d) (w 0x26f61dd8a8f137a 0x2a3e25384cd12fd 0x2b1e1f183db09b5 0x319662b802b1795)) (q (w 0x16525a5c4df1695 0x3052633c02b005a 0x257260ac38d136a 0x7c4423495d89da) (w 0x27ac341827f06b2 0x29d61da8a74908f 0x9fa634c5ad0b1d 0x12c43234c6b83e2)))) (q (q (q (w 0x92c2af85ca98db 0x31c60f88a9c98df 0x1912639c4190801 0xf6c1e34c75950a) (w 0x31e61ec83c698ef 0x3b60af80ed02f5 0x17fa0afc55f0c21 0xa7c4c34c7b8b6e)) (q (w 0x24c3e349878cd2 0x2043e84c7d810a 0x10e263ecc7d1062 0x115c2fa4c7f8746) (w 0x320e36182849903 0x306e33384531835 0x131a642c09312ad 0x26345334c878232))) (q (q (w 0x299e11b8646931b 0x32260cf80c51349 0x2b42645c453086d 0x29f432f4ad18cce) (w 0x3c005875494fb 0x74c1464c8d9216 0x323e007800b03aa 0xa44146805d16a9)) (q (w 0x323e0088c8e96ab 0x1baa648c4a90929 0x4441d800b001e 0x49c18f4c939076) (w 0x2ecc1e14c95841e 0x8dc118828c992f 0x30de2ee8c369933 0x326e22a8461118d))))) (q (q (q (q (w 0x327647684f70fed 0x10d264fcac70b7d 0xfc421b4ca187e2 0x3296107831e9947) (w 0x2c0a653c55f113d 0x1baa654c3910aee 0x163a655c09d0132 0xbc1494cad8aca)) (q (w 0xabc6494caf8052 0xf8c5874cb18566 0x11ca659c6470c92 0x27c3754cb58726) (w 0x114c2ac4cb78136 0xa4c02f82549973 0x8dc11881e31932 0x32ee2cc85f09933))) (q (q (w 0xae46494cbd853e 0xfc0a74cbf856e 0x13144f684349983 0x331636786749987) (w 0x1c62663c5ad0c01 0xa4238cc54107e2 0x28d430a4cc980f6 0x2e263358b889997)) (q (w 0x267c571c66b15c5 0x30362dc8c0c999b 0x258a667c83b125e 0x2d043084cd18cd6) (w 0x20b441e82cf1436 0x159411883410b1e 0x210c30b85b90c9a 0x2d06556899f0cd6)))) (q (q (q (w 0x20da669c6231559 0x18943224b419682 0xb3c62a84b899ab 0x210c50d8399146a) (w 0x20ec32e85db0f76 0xf442748a8298ab 0x155c167841101e2 0x3b40be817b0ab2)) (q (w 0x1a6c4e3835b10f2 0x1bbc37a86e10e7a 0xd9c0b083790dda 0x14845c688351012) (w 0x20dc33581c118aa 0xcf43f3882d133e 0xc8417a82f7068a 0x20f441c882f1076))) (q (q (w 0x19242db8625160e 0x2d04649862519aa 0x19ac0dd8ab481db 0x20d4404852701e3) (w 0x2e220bdc65d06d2 0xbfc41a82c10902 0x12cc32c88431436 0x176c5eb83991066)) (q (w 0x190c26f883b02f6 0x18f42db8837133e 0x20220bdc5ad107a 0x5ec2908b8d01e2) (w 0x16dc649899f106e 0x3b426f883b0b72 0x5ee17a864681e3 0x148426f8ccd106d))))))) (q (q (q (q (q (q (w 0x189432383450fce 0x333c329864682fb 0x3c4076817d1926 0x18143288a6682fb) (w 0x70c66844118bfe 0x32fc3e3899f106e 0x1a6e208844909be 0x20dc33581c112c5)) (q (w 0x176c5ee87e7133e 0x137c41d869b0c02 0x3b464984110892 0x5ec32e441181e2) (w 0xb3c4c6417b8c4a 0x20b41908481021a 0x2f8c3238843106a 0x1f9c41b899f0c4a))) (q (q (w 0x176c5eb8bdd1066 0x3c40be841102f6 0x20d2076c83b01da 0xfc428e40f187e2) (w 0x1046238839882fb 0x160a34dc2971281 0x241e246ef8daa 0x170239ec4950afe)) (q (w 0x2506321823d07c6 0x163a4c6c24b0b95 0xc646134a678b6a 0x5da5a0c00901c6) (w 0x19344224b8980ca 0xf1c20c89da98ab 0xdac32e4ccf95da 0xc9c5654cd1971a)))) (q (q (q (w 0x1ef266ac1c10cd6 0x1fe24b7c55f12de 0x23ea276c4e709da 0x13b6276880709d2) (w 0x335e46784f70fe9 0xb6266cc4f70fcd 0x16f266dc2f301d2 0x237261cc3e11872)) (q (w 0xc5a276c4ed19ae 0x4b43754cd785e6 0x13541ed8aea99bb 0x201427488f899bf) (w 0x338e02f828c99c3 0xc7418b80e105b1 0x339e095883299cb 0xa4a5d0c0a31741))) (q (q (w 0x30e42224ce399c6 0x10044984c3998ee 0x14343224ce9871a 0xe442bd83970aee) (w 0x1f1c0e1883699d7 0x114c44949a5934a 0x3d42874ced9146 0x6ec4e5450f8966)) (q (w 0xf9c0ab49cb86ce 0x1e32677c5bf07c6 0x39c648478d84de 0x107602d841c9923) (w 0x2c42587c577161d 0x11a463d4b118a86 0x321e2a38c8699e3 0x30da3dac53f0f69))))) (q (q (q (q (w 0x4bc6524c3783d6 0x1f2e2a087ca994b 0x2efa592c5491649 0x150c4cd4bbf87be) (w 0x2ef62a08bbc9337 0x2cca5e9c54717a5 0xf7c4154b338342 0x151e2a388489057)) (q (w 0x306a424c53d1805 0x199c65c4c038a76 0x32e63308cbc9837 0x2a0a5b4c66b16d1) (w 0xe5c4bd4a838706 0x30061c08c0092f7 0x2e822c8c5410b21 0x28a46594ba1800e))) (q (q (w 0x32f60f58cd09967 0x1d0a4bac66112e9 0x7ac3bf47438a82 0x27f629f89fc8eff) (w 0x21920fec1cb03f9 0x151466148658ade 0x1f062a487c09987 0x2aca596c6651659)) (q (w 0x15243884ab38cca 0x14fe29f87cc8e23 0x322a3e6c50117d5 0x14ec60d4c8b8a76) (w 0x2cd629b8b349837 0x2dca593c669164d 0x15145b04b738a82 0x2cae3348b2a96c3)))) (q (q (q (w 0x2c52536ca6d1871 0x1a2c04b4b158cc2 0x83c5e54c398ce6 0x33ce131896899a3) (w 0x309a67ac55f0b09 0x80267bc0330b16 0x9a412a4cf98046 0x9a267dc06704d3)) (q (w 0x161a134c28d19c6 0x7c41494cfd8746 0x11dc5454cff80f6 0xb6400482189a03) (w 0x15dc2bc86009a07 0x341e1e284da9a0b 0x342610882071449 0x19ba674cce9078d))) (q (q (w 0x18c5aa4d0b80ce 0x163c5d985c09a1b 0x343e35b82008b83 0x11e22d4cbad0b51) (w 0xbec3234bad8742 0x1f5c22b88bc85f7 0x29405186ea9a23 0x345661e83169a27)) (q (w 0x248a68bc0f50319 0x310a68cc9150b32 0x443b14d1b8022 0x3476487800b001e) (w 0x233a64bcc970b29 0x347e47c88df0f6a 0x2a2690c3f10b9d 0x348e1498ce30052)))))) (q (q (q (q (q (w 0x2fa1f3c3e70089 0x4ac18c4d258142 0x339e67387e69a4f 0x762694c4810c1d) (w 0x15d4005800f0022 0x34b600881d29a57 0x2ebe2de83e1175d 0x19e2697c5990c6d)) (q (w 0xad41484d31820e 0x34d6018831c9a67 0x1c121a6c1370699 0x329466e4d3785a2) (w 0xac014831c99bb 0xf841ef864c9a73 0x34ee09587e687c3 0x343a150c2a10f8d))) (q (q (w 0x8ec2e04d0f8d52 0x34fe09683189a7b 0x20c26a0c211062d 0xb3c1854d438746) (w 0x3c00887ea9a8b 0x351e3fe800b0ffa 0x44007800b0ee9 0x2c0ea4d499206)) (q (w 0x2c4284d4b8022 0x35364608011001e 0x353e46181fb1125 0x205a6a8c2d7062d) (w 0x6644cd8d5382b6 0x26343cd86109aab 0x2f223cdc2cf0abe 0xfc446f4d578b5a)))) (q (q (q (w 0x5ac6a94d59917a 0x263453983089aa7 0x29ce167855f03f6 0x16ac205849f16b5) (w 0x185430883cf0456 0x9fc2c285890b9e 0x27842af824b14e6 0x1e6436b8a6912da)) (q (w 0x7ec16783090da6 0x77c10d8ce28da7 0x46408487f48daf 0x2d6e12588a094e7) (w 0x2ae26adc6630ed5 0x267c47c88050cc6 0x44005885c9573 0x15c03c4d5d801e))) (q (q (w 0x258a03cc18d030e 0x9541484d5f8cc6 0x20226b0c0070056 0x22526b1c16102d6) (w 0x29ce53987ef0216 0x328e4508ca31125 0x35960d481ad0fad 0x359e140898f1335)) (q (w 0x1d426aec8f11ab9 0x23fc00780110016 0x9fc3608c6091ff 0x23d4479824b03f6) (w 0x35a647c86c19132 0x10da646c0111919 0x359a4e9c28113a6 0x317c32f4d6b8102))))) (q (q (q (q (w 0x35b6069861498bf 0x257a6b7c46d0c09 0x12c61f495f8a92 0x17c26b8c28304fe) (w 0xa7c1bd4d73924a 0x35de166830e9aeb 0x15cc11182e503b5 0x35e63128a0285cb)) (q (w 0x347a6bdc0931179 0x120462c4d7d8e66 0x2f3630b8bcc98b3 0x35fe2bd85770c89) (w 0x268445081fb1221 0x8e415e4d818506 0x2b2a11cc0c1017a 0x7a454f4acb8652))) (q (q (w 0x360e2908188953f 0x19ac518876b102a 0x20526c2c449133e 0x234c29089cb171a) (w 0x2040cc49cb8cd6 0x92c6b54d8782d6 0x362619b8b689ad7 0x17d42f8845919e5)) (q (w 0x13bc27987029b17 0x363e16887a49b1b 0x18dc27782e90c3e 0x36326c8c3790c76) (w 0x28bc2f78d5f0ba6 0xac442a4d8d8f7a 0x13cc56a4d93855a 0x3656093831c95ab)))) (q (q (q (w 0x84469e4d97842a 0x6c1024d3d937e 0x80a6ccc27f0502 0x186431a4d9b803e) (w 0x2dea6c5cd8b09de 0xdec4c4836506c6 0x81c42a4b7b853e 0x367e03581829b3b)) (q (w 0x368633a86b51b31 0x2ad46cc84a51299 0x19d44f584ef0d6a 0x2dec1b2865f0e0a) (w 0xcd4198837b0496 0x1ec222494d9312 0x2c6e03d8b1a96f7 0x166457c8cf90b09))) (q (q (w 0x19d435a820299f3 0x175e20985d69b47 0x36961a785e90b95 0xa426d3ca690b95) (w 0x319c64b4da98146 0x36b60b3866c9b57 0x299a6d7c5ad0c8d 0xabc42a42098412)) (q (w 0x6cc5a24a678566 0x6cc467453d8a7a 0x32061548c809b63 0x357a6d9c1f10515) (w 0x233c4cf88dd09da 0x36de08a866c9b6b 0x2152147c243051d 0x4d26dcc36906d6)))))))) (q (q (q (q (q (q (q (w 0x116469b4dbb81e6 0x36fe0158c269b7b 0x21e26e0c1f10519 0x19ac49c4dc38a4e) (w 0xa5c4cf88cf1b8b 0x372624f86209b8f 0x19b26e5c6b50ce9 0x2b6c08781150096)) (q (w 0x23340b5893d1336 0x1bdc1be83250cea 0x19ac424865f0d02 0x2344454899f119e) (w 0x225446d82cf10a6 0x20cc1b18365052e 0x373e33588ce9b9b 0x193a6e3cdcd1b8d))) (q (q (w 0x266a6e6c3470b72 0x2b6c34082431992 0x373c664c16b12a2 0x225446d82cf119a) (w 0x371e419899f1b8e 0x15826e8c5dd10a9 0x267c3dc4dd38ece 0x375e1ad89d91bab)) (q (w 0x371e4198db11b8d 0x1b8a6ecc16f15b5 0x1b845374ddb859e 0x195c2ff46e18dda) (w 0x374664c8dd09bbb 0x1daa697c6611a5d 0x92c2b14ddf8a4e 0x6401082850b12)))) (q (q (q (w 0x2c5c358868f023e 0xc3463082c3059a 0x16aa161c1fb0612 0xb362c28589079e) (w 0x180c51684250731 0xcac0f983089bc3 0x378e12588d68657 0x19d46d6c1631b59)) (q (w 0x36de0878db69bcb 0x235c53ec24b14f9 0x19ac4cf88db059e 0x371c43e8895119e) (w 0x37a60b788cc9bcf 0x29826f5c1b31065 0x372430a4ded8c46 0x1e942b08dc98c22))) (q (q (w 0x37be33a867b0d62 0x187a6f8c3250646 0x13dc3748ae3094a 0x19ec04387a50586) (w 0x9fc00c829b13ca 0xc34630834f050a 0x1b6c4a287ad135a 0x7ec32f87bb13d6)) (q (w 0xb0e1b183650cd6 0x122433b82491bb1 0x184430a8619019e 0x1ba639387b90f32) (w 0x36d4593840f0b99 0x19dc09b81c100a2 0x2b6c6d680cb023e 0x1e2c37485610496))))) (q (q (q (q (w 0x19d433d86950d62 0x318419581f903b6 0x1e543bd86f70db6 0x236c16787b90cbe) (w 0x214c46888a90586 0x267c6e3887d112a 0xd8c1b288cf0cd6 0xb0e4f788dd1bce)) (q (w 0x233425184a51591 0x19dc06786130c42 0x1e9412483530032 0x76c33d827f0506) (w 0xc3c192836f06da 0x1b6c46d82cf18c2 0x1ee432f879913d6 0x214c46888a903f6))) (q (q (w 0xd94467866b133e 0x37c2195c62b06c6 0xd94184836d188e 0x5b4466440f859e) (w 0x92c56d8de90cee 0x1ac43d28dc90ac2 0x7cc0ed86750cf6 0x27ac36d840f03f2)) (q (w 0xb3c3dc865f0f32 0x2344454832b11b6 0x233c335899f10a6 0xb0c315836306ca) (w 0x371c43e88951bce 0x158430d86108587 0x19da195c76503b6 0x9fa207c08d010e)))) (q (q (q (w 0x29cc4194695848a 0x22562578de08dd3 0x27be4ec8de306bd 0x14f2571c98f0501) (w 0xd0442a4c478cd6 0x1ce427d4db5867a 0x177c5ea47398d5e 0x10425eac6030c0a)) (q (w 0x371e5ea841188de 0x2c2a6ecc24b06b1 0x3461ae835901a2 0x30f2585c597137d) (w 0x310418b8ce3195e 0xecc5594de18422 0x23743fa84ed0767 0x19ac34287a90dda))) (q (q (w 0x32f26f1c99f119e 0x18045a785971546 0x378c19d88551ba2 0xd9c1be8815052e) (w 0x1a1429e86ed0f52 0x19ac4cf83211932 0x20cc46e82c3119e 0x2a8e2af86148a7b)) (q (w 0x19b416088d5019e 0x1f403f83191882 0x233449e899b0202 0xb6c1b283350cea) (w 0x299c49c837d0fa6 0x23444548297056a 0x1a1437682c310a6 0x1ee43cc865f0d4e)))))) (q (q (q (q (q (w 0x6640108dac9bcf 0x168403d86750336 0x91c4b785850522 0x9a42e581f10486) (w 0x79416d8a250ba2 0x1ee43bd865f0d4e 0x16862af87bb0f5a 0x30dc2d08d9d19c9)) (q (w 0x236c6f38de111aa 0x2344454853d11ae 0x19ac4cf885311a6 0x20cc46e82c3119e) (w 0x338c12a828c8a7b 0x14f629e88d88b43 0x271c2ac85271199 0x20541b383790dea))) (q (q (w 0x2d3c31f8449197a 0x299c6e886010c06 0x19ac190833d1b6a 0xd8432e4d9d8586) (w 0x2ad449c8dd18a42 0x18942fc864909be 0x19ac14b8a6717c6 0x2b32533c2c311b2)) (q (w 0x23340b58cc916ae 0x3674161866b14ce 0x267c29e883311b2 0x36441be453d919e) (w 0x299e33586ed0f52 0x1702664c1231385 0xb0c64c82110aca 0xd8c6e58cf89b23)))) (q (q (q (w 0xde42af82a70546 0x1bb453387ad06fa 0x23542cc86850f76 0xb0c180885311a2) (w 0x3644533c8dd0cd6 0x233c4cf832111ae 0x364643e853d0bca 0x26a422e8d8b11b5)) (q (w 0x22a414b8d8b9272 0x1ea43c7885311a2 0x3426cec66b0d0a 0x22e42af80a114be) (w 0x363435b845319f2 0xdb40ed86a90fa6 0x234445482a30552 0xb0c43e830110a6))) (q (q (w 0x1a0c19883350b32 0x267c3dd87ad0cbe 0x36746c588cf0cd6 0xcd4198878f0f52) (w 0x235453385990d0a 0x267c42988d11152 0x34646e88cf0cd6 0x17946f085651a79)) (q (w 0x364446b80d10586 0x19da068c87d0a7a 0xfdc2c285830046 0xd3c2e585cf0bd2) (w 0x76c3d28dc905a6 0xde459e82a705a2 0x1dec3cc87ad06fa 0x1a143dc87bb0dda))))) (q (q (q (q (w 0x235446d88cd0abe 0x19ac42988d11152 0x1fd419088d70c56 0xb0c6da82570686) (w 0x28bc58585f48feb 0x1f4c37984610aca 0x19ac14b8d9306fa 0x11844e546f38586)) (q (w 0x197405087d30552 0x2ecc633863f192e 0x9a41338565137e 0x8443798293051a) (w 0xc8419e8db50fea 0xf8c32446f38586 0x1fd65f186250b7a 0x258c55a845917c9))) (q (q (w 0x193416484df0cf6 0x167412b8611174e 0x215430b85970b36 0x7c41038cb30b0a) (w 0x214c46888a919ca 0x1e6446d82c30bca 0x23543dd87ad0f72 0x272c0f287f49397)) (q (w 0xb0c46a88db0abe 0x272e2f288cf133e 0x1643d380b91b09 0x30f40508a0700c6) (w 0xbbc01883c3057e 0x2c045d9859503d2 0xc5c14b856519ca 0x272c1088c411bc2)))) (q (q (q (w 0x179406888d70de6 0x267c161887d0a7a 0x2bfa068c8cf0cd6 0x7c418d42bf847a) (w 0x1bce2388a7e8a7b 0x18dc31d84a30c3d 0x187e5c885d88947 0xdf41b28363066a)) (q (w 0x21f634286ed1272 0x22e424c839f0dfd 0x11bc1cc87870b06 0x1f4c2ec859708da) (w 0xa643008603169e 0x102c43e8297053a 0x157c4c685cf0ba2 0x234445485e511b6))) (q (q (w 0x92c46e885311a6 0x1eb43dc877b11aa 0x233c335899f0f76 0x116422e894c90fb) (w 0x236414f894d9352 0x1a1437687a910fa 0xc0442988d11152 0x233c335899f0586)) (q (w 0x176243ec8d711ba 0x26342e789cb8816 0xcd46d04a5f8ef6 0x27ac1b2836306fa) (w 0x1a1432f89390dda 0xb0c180885311a2 0x2374467866b133e 0x2f0a533c57d0496))))))) (q (q (q (q (q (q (w 0xe43c182410dee 0x2af41e1855d131a 0x35bc2c785930ba2 0x16c410686010c0a) (w 0x16bc23886048073 0x20540ad88328787 0x71407a81868b27 0x5642c98db9171a)) (q (w 0x234c01c835d10aa 0x16be1e1824b0586 0xe64160862705fd 0x6340ac807313de) (w 0xb0c19d80f5030e 0x27be0e288d3171a 0xd846dc859306b9 0x2e340e2818894ff))) (q (q (w 0x16bc0ac859300e2 0xf0c12588d306ba 0x63425b86288b27 0x17740388cbd0b5f) (w 0x2e340e289ef10aa 0x29fc2c98367102a 0x1ee46f1868315a6 0x1f4c1e185650cbe)) (q (w 0x234c5338297053a 0x233c335899f0586 0xf0e43e88d70496 0x25322c9c29f1271) (w 0x19ac34286ed0f52 0x235c1e188d9053e 0x214c46888a911ba 0x233c4cf82c30602)))) (q (q (q (w 0x7d430f43c381a2 0x26342e7827f0816 0x1ee43de877b13c2 0xd941b188db0abe) (w 0x179442988d11272 0x1e2c2ec487d8496 0x26342e7867b0816 0x1ee453e877b0592)) (q (w 0x214c46888db0abe 0xa6414d824b0bca 0x297c3dc494d90fa 0x19ec3c588db0abe) (w 0xa6c14c894d06c6 0x235446b824b10fa 0x1794335885311a2 0x177401c885490fb))) (q (q (w 0xa5c14e8cc70fa6 0xb0c2d68be31272 0x37b465e403991ae 0x17745918af51606) (w 0x1594580858d10aa 0x2f8c01c8367102a 0x267c469887d0b5a 0xe616188cf0cd6)) (q (w 0x21f614f866b1699 0xb4c4a6c7a51b91 0x1340fe867b13df 0x173c4d0827f0446) (w 0x1dec3cc89e106fa 0x1a143dc87bd0dda 0x234445488db0abe 0xd941b1824b10a6))))) (q (q (q (q (w 0xa7c31588d51272 0x3712429c8d711b2 0x110c45c48d5853e 0x300c210841b00f6) (w 0x19742e885e3130e 0x16cc3248b8d09be 0x21545f186250b2e 0xd9c40a85651602)) (q (w 0x92c4698db511aa 0x236443e885311ae 0x233c33582c30072 0x305c4e145e3933e) (w 0x112421481c507fe 0x156c5c680750fa6 0x2f6c286839914ee 0x193431184df07b2))) (q (q (w 0x1bb41be83210c8e 0x9fc36286bf138e 0x163c2c681f1042a 0x233c335899f11a6) (w 0xe446c829f0586 0x1ec6b388328d8b 0x112422988b9088a 0x9fc35f878f0bea)) (q (w 0x339446681f10b16 0x165c2d98cbd0c7e 0xb0c467866b0d8a 0x7a401c88d9053e) (w 0x1b0e33586c28d8b 0x17c43cb8bd119c9 0x9fc0f8858f0b2e 0x159436285d10d86)))) (q (q (q (w 0x7a446a8367102a 0x92c43e88530bc6 0xe446c829f11ae 0x267c16180d10786) (w 0x193201cc8cf0cd6 0x3461a185b30a12 0x157c3dc877b0b9d 0x233c6f580388787)) (q (w 0xbbc17a83168073 0x178e049899a8a13 0x29c2361c40f16e9 0x81c67246c587e2) (w 0x92c635858e8fa7 0x214e6d88832902b 0x247a43ec329101d 0x19dc5ba48cf855e))) (q (q (w 0x2de42dc88a291ab 0x9ec14980f8930f 0x9ee14b807b03e2 0xc944e1c2a506f9) (w 0x464567879e94bf 0x29c6191867494cf 0x29fe138826b198d 0x326c3e884530fbd)) (q (w 0x1a143768a32957b 0x16e415c8604959f 0x29043f74aff88da 0x4343f34a4194b2) (w 0xa4a52cc4bb14e6 0x352a585c2b1040e 0xd143244b4d801e 0x12fc28d4b918c4a)))))) (q (q (q (q (q (w 0x10245544bc38e8a 0x27a60fd89e897a3 0x14fa5f2c22f1791 0x11844514c038736) (w 0x2f0c5664c6b8f9e 0x32325e1cab512a2 0x114c4b14c8d9216 0x2e5e2cb8b969937)) (q (w 0xc5a577c29f15dd 0x19b43c24cb383a6 0x14ac294870499f3 0x14ae190864c8a53) (w 0x339269ec16b1785 0x15bc31a4d4b841a 0xd940ed4d678ae6 0x35be3818331066a))) (q (q (w 0x225a6c2c5ad0c99 0x1bea6c5c8cd0232 0x11744b14d8d82ca 0x101c28e4d9189ca) (w 0x1ee43b589fb080f 0x1c40c44d938a4a 0x36c603981849b3b 0x36726dac6230c91)) (q (w 0x305c5c44d9d86d6 0x3dc0c24db98852 0x378e07a814c9b8b 0x32ca6f3c29d1ad5) (w 0x14944b441d783ae 0x37a652e891c9967 0x23526f8c1111599 0x235614f89051166)))) (q (q (q (w 0x4825f8c33f17e1 0x3d40a846918d22 0xdfc1c0895e9be7 0x199414f8aca9beb) (w 0x103c5988df09bef 0xf945c64b31811a 0x2f21f2c151029a 0x19a42c94df180d6)) (q (w 0x36e66dc81888b27 0x37e60dd81c30f89 0x2cfe28e8b3f0a35 0x18ea6fdc1fb19f9) (w 0x37f6335832909ce 0x19326ffc3a30b11 0x21f44124a85950a 0x224c19488ca90fb))) (q (q (w 0x2de41948d1c9c03 0x28c60dd8a309c07 0x3816272844f12c5 0x3c00580110ebd) (w 0xb3c24086149c0f 0x28c63358a309c13 0x238442b88ab12d1 0xa5c03d80c09c17)) (q (w 0x383e29187049c1b 0x38460b6816f0ced 0x2fa61cd8be915a1 0x1bea3dfc7bf0f69) (w 0x364c3824e1388f6 0x2340c981950cf2 0x2eb42644e15810e 0x167c5c34bad898e))))) (q (q (q (q (w 0x19e429187a30e0a 0x64c0888ab51662 0x139c0468087175a 0x1eec39786850f52) (w 0x15540c884069663 0x27ec5988525156a 0x139c34287b90eae 0x2c261258b08880f)) (q (w 0x147a598c5db1645 0x2eb60b48b8787ee 0x33d270bc2651699 0x2ef44884e1983f6) (w 0x361c3ee4e1b918a 0xa844204e1d907e 0x387e12589188543 0x239a710c1a31031))) (q (q (w 0x7043f34e1d9c3a 0x2c42c4e238366 0x381a712c011001e 0x238c7124e07920e) (w 0x389e19e887e9c4b 0x6fe0d881bf0fcd 0x6fc3e381ad0f85 0x6fe2848ce4835b)) (q (w 0x38a60cc873f02f9 0x1eec4ab872f16c9 0x2fe25b2c9630892 0x5ac3ea4bf9894a) (w 0x38ae0cd81970102 0x38b646484550fc1 0x25e2717c99b11d1 0xeec631876d076e)))) (q (q (q (w 0xcc62b476d8afa 0x352a4bcc8691796 0x12ac2bf4d4b83ca 0x136a718c3bb1642) (w 0x2c6964e338776 0x5ac45d4d2d801e 0x66c0cb80931c6b 0x38e61dd897e9c6f)) (q (w 0x277c301841b13b5 0x11745fc4e3b8776 0x2ad44ba87a908b2 0x2fe62cc86851abe) (w 0x292601884d11491 0x2ac271ec4530fe5 0xcc10c4ab18246 0x2bc46818ce49c7f))) (q (q (w 0x4ac5f089c09a07 0x39060fe8c5e97c3 0x390e561893d102d 0x163a722c55f1001) (w 0xa02723c20d0476 0x13a446c49b99372 0x8fc1f34e499006 0xb960e582e4847f)) (q (w 0x31fa1f3c30114b1 0x150465045458a8a 0x31fe3348c8094b3 0x2eb229bc5371b85) (w 0x19a44c44bad8a86 0x14ee29d8ad49313 0x289256ac6611975 0x15bc2d44a259a0a)))))))))) (q (q (w 0x175e2b885d68b53 0x26da30fc5710c3d 0x198c3d549b79a0a 0x27960e789e48f57) (w 0x371a5eac1eb17a9 0x15246424c8183d6 0x1b5e0f186d68a93 0x14ea3c9c5410f25)) (q (w 0x15040be453b8cc6 0x2d060748b4082fb 0x2bba2a1c5431b0d 0x19945654aef8cd2) (w 0x1597 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(19,109412682498185),(28,1753174),(32,954875282531164297),(60,544755279439118145865691332752),(104,1121523314298642585),(106,916177787583101432530488442964),(118,136905372303390),(120,58829174300702),(124,11677712430),(126,544757697290793403921059741836),(175,13651113095330943262770),(185,1278107),(186,7822338331537795268742),(189,1121526065158389941),(190,12765628834750780792858),(214,83572548182049),(223,103916198355110),(233,91819019944070),(234,94018043199622),(235,828762946549137542),(236,124804368777350),(237,14905419600110310195234),(238,92918531571846),(239,95117554827398),(240,99515601338502),(247,194621209362531),(254,2089335797133173826439968242941962),(256,10846928735012546469894),(257,10847144907794660253702),(258,10847144912192706764806),(260,1121523315976298665),(267,69823804979453883109982342),(268,1035923583082487942),(269,1035927981128999046),(270,1035927981531652230),(274,1121523315976560841),(281,109962371203209),(284,594274089419844137426158207116),(287,128103306305670),(295,10994736874783114616842),(297,11678351531),(298,11544125578),(308,130303940485286),(317,51680335159311),(327,792729752825872427),(336,1080943078694838302),(341,2271877479334687806636249575604240),(351,1040455771153162409),(353,14362787926),(358,891425031574052344718489354278),(360,15089945614031377539106),(362,11289920813158069854226),(364,12081062034),(370,1819518574713471015),(373,126034796609696959604080660),(381,1121523863249158325),(405,549957784193497929607120731413282958934050),(422,1116994424494424089),(453,14794739153262386675778),(469,12027664488512367419398),(470,12027736546106405347334),(471,1121523315976626377),(473,62480206769690003587344522273074970649),(475,127008090284233),(479,1121523865060974745),(481,38689869460746878073782314),(496,136903225057464),(498,564567457854789595003329101972),(499,83568722632727),(508,12175256455500821782538),(509,12175328513094859710474),(510,12175328519691929477130),(515,95792025181533057869450124081160874152893710782947343),(519,122406174417886809864421391),(520,1085492868750647441),(526,111611974123661),(570,131955691233424),(572,2028466291749516060052333485178886),(580,12470404365078758055954),(581,12470512451469814947858),(582,6937420966373282454330931436748870),(593,931043344366741608341088698420),(620,972895731106103367),(630,136353804386393),(644,103916131229862),(647,9150562451642387767445),(650,100067437764751),(660,123314123386407213708361757),(661,136904768684089),(666,100954456603859264345817158),(667,1558298803491717149),(668,10551974509359336448031),(669,12987052816778052313120),(670,828762948696719399),(671,12618090910408166268998),(673,10551947463568625229841),(674,12322888959833724805134),(675,10551929453568162258958),(676,4722722293080878473238),(688,194620672491619),(689,194621209395299),(690,227),(691,1884387),(692,136355079839911),(703,118761685942470),(712,38689869442725882091987023),(713,508958438966288416),(720,96768768704678),(723,13282160193960348811304),(724,297137347494716228791800496162),(725,13282196226605859799080),(727,614092314309414180515849937036),(734,1080992019110232232),(735,1117020816129196200),(736,9150666051479267508390),(737,61479228978961233119319965065135325250),(747,32947139713123221101887532),(748,1639371844329504812),(753,10551947481161817915423),(772,1085494518957547718),(783,33853944681719847509622818),(784,1675405039931916340),(788,136355885252788),(815,28992077918),(822,14351864145614343323654),(823,8486466158039661658246),(824,14499438098204019736582),(825,14647012050793696149510),(826,14315123789751604543522),(827,14942159955973048975366),(828,15089733908562725388294),(829,15089887040847405711394),(830,3449143),(831,38689795660247137419395104),(832,3514655),(833,3547451),(834,27717009502),(835,3186959),(838,3514641),(839,3186967),(840,118477903405421912725274630),(842,1360113478899441702),(843,3514649),(844,3186971),(845,1950155954020876320),(846,3383583),(850,1121530462063755417),(851,3547423),(852,14499591230488700059682),(853,14647165183078376472610),(854,14794739135668052885538),(855,14499591248083033849922),(856,3187043),(857,29319919527920163138961440),(858,3186983),(861,2150183021712667094620374800023562),(863,3383599),(864,69519949760650745286623279),(865,2028404384168196360188290884845583),(866,13355929156955451023407),(867,316946806048744545341571121166),(868,972895730972352647),(869,282280554095039643588122443794),(871,3187015),(872,3383607),(873,19940752691209069401735408180477222959),(874,2941263),(875,69519950035413761118060678),(877,3547447),(878,2434136757675242939008448914014232),(880,1445718706331508762),(881,576512433376870426),(884,963870386016665623),(885,80273610948638),(887,1508763056686776390),(888,3088705),(889,1085497268072161425),(891,3547457),(892,118761685926023),(893,2028448957264014187361744988487686),(894,3219805),(895,14647165200672710262850),(896,3252597),(897,14942313105852063088706),(898,15052993570294320398402),(899,3285353),(901,16616688715104353167133541411229655046),(902,3187019),(903,3318091),(904,31243321878943707634555287773012210295862385197087),(905,3383631),(908,4722848418062922276878),(909,3514703),(913,3187027),(915,3318099),(917,1121523315305160857),(918,1067478470241165512),(919,3449175),(921,3514711),(924,2434136767347830231678982132613144),(926,69521204589671502350762184),(927,2842911),(929,32342381650910976496230442),(930,3514715),(933,3318109),(934,247616118703174372530829410332),(936,1035908187906162790),(938,80273610948722),(940,316949224232501754411876810784),(942,13023977838920633810992),(943,1080944184179867760),(945,1116972981198831736),(949,4722803383716721328160),(950,9150666051479267893455),(954,80273610948714),(957,3416427),(959,8892375597952793968813),(966,15906513073),(968,111830102944390724457275474),(969,4722776353871411855374),(970,4722789852024635015190),(972,3416435),(973,35063092006408789804113967),(975,10551929453568162258970),(979,64685206127272410331078795),(981,299616551934922587820161171488),(982,3449191),(983,3210003707894929006617),(984,4722762847470307696671),(985,114363101438023),(986,12618090910408166268950),(987,2892111),(988,27918336094),(989,28186771550),(990,28455207006),(991,38689869402193485445652502),(992,316940156329556390618482655263),(997,100949254004974105169363023),(998,136903627759817),(1001,828762948831142057),(1013,684627416971264024),(1014,38690090848697360352739384),(1018,75264487744095128357609640),(1030,190769294295066),(1034,91282459710610469839831087),(1044,1441222253261094941),(1045,14564319433),(1059,130873009199294453656182826),(1060,28723388447),(1062,819735405792378934),(1064,927821796849270862),(1065,14362001441),(1066,963869287847886934),(1068,80273610948698),(1070,80273610948704),(1072,2810167),(1074,2454431560583041301546289728946210),(1076,1035943925054292115),(1078,21542994014),(1080,86441553801710807428620317),(1082,74962293182703809416765640),(1084,12765570287955625000989),(1086,1116992773615460380),(1087,136903694680245),(1088,1121528813870399686),(1089,2974031),(1090,72846340947973834312122568),(1091,1400676665629884486),(1092,13761568335255637671942),(1093,9187582063123053093072),(1098,8892357585753643548848),(1127,797233352922775664),(1130,594226936700630129229778993158),(1151,1035926881885814886),(1170,1639370194860736556),(1171,15571148998),(1172,12322934001327489499206),(1173,196819561537603),(1174,196819561537571),(1175,125359158403281),(1176,113813011112078),(1177,2629919),(1178,1117019159009239136),(1179,1117019161626460249),(1180,576512433376854048),(1181,1117024659184681049),(1182,1288079523354763286),(1183,1288165840923664406),(1184,131957033476281),(1185,316941061880069820791631560718),(1186,3449209),(1187,38690090862208706440200224),(1188,1026940026482163865),(1189,1585320401054597151),(1190,123324084731801904668377138),(1191,126450682552347),(1192,28723642462),(1193,23287824478),(1194,4722789871264544841750),(1195,4722789838828884639758),(1196,4722911475605470642232),(1197,3088695),(1198,13872528070710125060121),(1199,23879015370781403396653070),(1200,4722789871818260496410),(1201,4722803383716452892704),(1202,8855473062466563088465),(1203,1080943081916342302),(1204,2028448957264014187371642338213922),(1205,4722911482202540408888),(1206,3481959),(1207,38689869460746878073749542),(1208,8486326530506415587462),(1209,8486150848330982481935),(1210,4464634545523806421080),(1211,100617260548153),(1212,8486452642841458229398),(1213,1121528264047395029),(1214,1026940026280878283),(1215,8412692695292820635790),(1216,38690090848697360352673840),(1217,1026937277300465809),(1218,11142297321521979711530),(1219,75264229273503114548084790),(1220,1441214006924009504),(1221,1080949679992873053),(1222,1630362445917470767),(1223,2482463),(1224,131951865233469),(1225,114363101986887),(1226,11806618839090767265824),(1227,101167352135703),(1228,8412683683694915035271),(1229,1288079523354763278),(1230,1288082825849069582),(1231,95),(1232,1360145914559586318),(1233,11142617105682825199630),(1234,1179681),(1235,911162559004888571988586995760),(1236,1020099166546597750554042433568),(1237,932354531118497878),(1238,1396182408629731366),(1239,931005869658613443843792371808),(1240,132506722082992),(1241,16443138194),(1242,118211527385238),(1243,72846340956976084891861126),(1244,232747236229669978938445873166),(1245,2629947),(1246,8523422700980246069390),(1247,1044962122311065775),(1248,1121523864993988761),(1249,11806492698715493761041),(1250,55314591967526261657600136),(1251,3514721),(1252,2892097),(1253,1639371844329496620),(1254,3481935),(1255,1056798),(1256,10201604120),(1257,232756908816962640674497576974),(1258,2892123),(1259,116009685147786),(1260,3416379),(1261,114363102494918),(1262,1056858),(1263,1040449725382910154),(1264,3481903),(1265,2547999),(1266,247607957162471252242194317318),(1267,972895730904776839),(1268,38689426680315922522431502),(1269,3547439),(1270,2810191),(1271,123324084731801904668377107),(1272,1040432131183337622),(1273,136351656443961),(1274,1121496924475826326),(1275,14315123807345938333762),(1276,824241204979908742),(1277,3416411),(1278,27506309415048039130251290),(1279,2744607),(1280,16644964481),(1281,2031745),(1282,936862535235526795),(1283,1040432130981970062),(1284,1012661248707141040212998701062),(1285,1035891143059628115),(1286,126450683011155),(1287,126454307012669),(1288,10469916733),(1289,13208413754460270542886),(1290,614054529363309102598229131288),(1291,247614002861602096447494873094),(1292,63228831621150),(1293,6913024030),(1294,63228831621216),(1295,85768349671451),(1296,923333041904107668),(1297,118211795427475),(1298,9150670557827942449320),(1299,136355885293748),(1300,16711983288),(1301,136354811551958),(1302,132505715417264),(1303,3481969),(1304,53332622573597),(1305,11806492698715896414225),(1306,3449203),(1307,113812742193290),(1308,833263249520951440),(1309,64987400504012844940984455),(1310,1035927975893524519),(1311,65289669010057027776749704),(1312,136351656902713),(1313,113812742193233),(1314,1855553419247812640),(1315,4722636729636968726554),(1316,119310837670039),(1317,2028404384168011861222355525255174),(1318,113643749955256794804297784),(1319,13208332681418425950255),(1320,1360145914492403726),(1321,136346555850807),(1322,936862532081139847),(1323,96218408665226),(1324,12322906976431257542726),(1325,4722636725238385344538),(1326,1116988373153439787),(1327,11806492698165737947153),(1328,1085492868750647503),(1329,8412683685340961161351),(1330,11806492734450561318944),(1331,26296202859679909463449626),(1332,3481963),(1333,103915594293390),(1334,576949579437753854169768378502),(1335,1414193508939915290),(1336,117269494108169190139822114),(1337,963870386016215063),(1338,1085481323139809415),(1339,106389641527148872540094481),(1340,13355960682153647882282),(1341,35063092006408789468790858),(1342,4722848419710847303727),(1343,1121528813870096557),(1344,132506722107441),(1345,282280555275775397087943393298),(1346,108208048306936699987705926),(1347,131953073455153),(1348,101167351906355),(1349,8486470663288824971398),(1350,936862535235461255),(1351,8412692696942356586638),(1352,114363102093451),(1353,118211594215559),(1354,1026942225639629000),(1355,8412710711340798976150),(1356,74962293209726508034818248),(1357,968389382498336903),(1358,100616455241779),(1359,136351858401432),(1360,75264635363109006095352008),(1361,13651108587333000773682),(1362,1914089222441615402),(1363,1914056233065988110),(1364,262466865186225991416331452422),(1365,932353984919879819),(1366,136905573990569),(1367,10551929440923711389721),(1368,828762948898070675),(1369,931027632500442595834974175257),(1370,4722803383716721393696),(1371,16617114724944771795730637837180223498),(1372,684613671464960032),(1373,2028466290842674116885172300431366),(1374,1080977169931051089),(1375,916185041101089603360561643547),(1376,1121528813870252208),(1377,10551960966121103007766),(1378,5756068777307792465944),(1379,128107534688406),(1380,316941969902793790644325449754),(1381,544987235649716256),(1382,4722789838828884672534),(1383,4722789852024097996817),(1384,13577312604388730871887),(1385,1085494518957400233),(1386,13577348635934797389872),(1387,1035925232752582790),(1388,1040449725516931207),(1389,576512432705716250),(1390,576512433376804890),(1391,15089733908563597942790),(1392,9187577559523492823249),(1393,1292559484488859662),(1394,114363102478471),(1395,932356186828890247),(1396,1950088878576943126),(1397,8486475169637500305608),(1398,8486466158589753508040),(1399,13577312604388260962351),(1400,8486331036855090659496),(1401,1896072624640639046),(1402,132506990485703),(1403,262474119589653374185372729350),(1404,13208413754460270772294),(1405,950360688727310483),(1406,1121523315976634537),(1407,1121528812259319953),(1408,1121523315976364201),(1409,8560329705974331457736),(1410,1040455772629557383),(1411,1121530463808970968),(1412,11585037213480861949983),(1413,824254950418817166),(1414,62870046267194771252543623),(1415,1080992019110232231),(1416,1558296054712582175),(1417,74961333870937287085834423),(1418,500915750973232424705161973518060919259202),(1419,14315123789751940145186),(1420,11437373169657520209951),(1421,114363101437967),(1422,73752592536779443454320793),(1423,100949475365906288218857546),(1424,1040450275608510671),(1425,1121528814205984976),(1426,10551893412126692425745),(1427,11806425144171730042905),(1428,123616539322239865447612450),(1429,36574175471422334782791712),(1430,72846488431799447536992288),(1431,810743601982406702),(1432,1121528813870252237),(1433,10551947485558790660121),(1434,436899197539975197),(1435,100615380738099),(1436,1878060425422848074),(1437,828762948696940713),(1438,1441222253059768345),(1439,470969905499491962500187657180306317983750),(1440,8597218682273772396691),(1441,2941275),(1442,576512433376919584),(1443,69521130771167260804972683),(1444,8486466158589753524424),(1445,118207567044679),(1446,1026919682631098536),(1447,132506990485680),(1448,118761685827607),(1449,114363102478351),(1450,792729753094414482),(1451,101167351095319),(1452,1666466560019808338),(1453,100059182391339),(1454,136128068501605072126751667825461470355462),(1455,2271889873848535090615370251567138),(1456,284758853980834210783664201807),(1457,6937391252185562137352696987500616),(1458,4198775729925872345012668186484758),(1459,4722911482202540408857),(1460,1441205211099496473),(1461,2068998919981883390543564107759622),(1462,118761685434451),(1463,3039579),(1464,128457260727661745998151750),(1465,4722848418613416312911),(1466,14905419600110645796898),(1467,901329760518984575619112189995),(1468,819754099772031030),(1469,114363102445583),(1470,792729752825897095),(1471,1085463729074946190),(1472,34458149440711615975153682),(1473,7627077366491404415415201427030088),(1474,1085497817626738888),(1475,104576031423285595711160331),(1476,13624369298),(1477,122105197364106410166902818),(1478,125359158263965),(1479,972895730301067417),(1480,136903694655641),(1481,8892393620597372199057),(1482,61484137894018148777336252482378678346),(1483,132502963167313),(1484,12322848430735546228806),(1485,932356186829086859),(1486,67963555842068352477073370509482319890),(1487,1002761658545695085601533558850),(1488,7933036814229268979851),(1489,222108463186019),(1490,968389381894381703),(1491,4722888963654916227154),(1492,62871706699349633019265160),(1493,1630361895557636173),(1494,12765628834200420605963),(1495,8855486620551492485288),(1496,70124486732194071539032209),(1497,127008761258150),(1498,1040450275608289415),(1499,1855553418979311648),(1500,63475173277808086433841299),(1501,136128068501605072126751667825461470355474),(1502,103367400792108542938767439),(1503,14430118089),(1504,118761684885527),(1505,2596388618048186549767323752063002),(1506,1666395641519685651),(1507,53199119357155448965939336),(1508,8560329705972183711912),(1509,100616455241874),(1510,136901546647641),(1511,136905572950073),(1512,262471398731836522570574807046),(1513,12618090908207934595091),(1514,9187564032779745624237),(1515,1121521666105204940),(1516,262466865186225991416331493382),(1517,8560329705974532849870),(1518,1121521666105114777),(1519,56825896802486888877424785),(1520,75264155639668449299849369),(1521,136904768413877),(1522,70126220951324129169359015),(1523,7674638247921580048399),(1524,911193692718559914615343013959),(1525,118761685901513),(1526,1121523865061089449),(1527,1121523315305275561),(1528,65288746528717261354746001),(1529,12766061181414520012826),(1530,1044962122311327951),(1531,1044962122311000233),(1532,174244678749431240544524034151255879729184),(1533,936862535503929483),(1534,8486479672687237652682),(1535,972895731106373779),(1536,262473514573395310948597170186),(1537,12618469225971206258775),(1538,932341891634348177),(1539,1085495067505434827),(1540,9187564043225576104141),(1541,112443752355270242096283730),(1542,1121528812326559913),(1543,136354006221005),(1544,10551947485560401297439),(1545,1117020815256895700),(1546,118211393167510),(1547,8117414157133615882380),(1548,111528129662833257819537440),(1549,12987016787981905813536),(1550,9187564043226314367183),(1551,1630361895557480459),(1552,14564352146),(1553,1040450275608486035),(1554,1040449725315375251),(1555,1049465169229701254),(1556,1085497266528559277),(1557,10551947455322220896270),(1558,977399328853983289),(1559,7933036814230610911367),(1560,1634898480936575074),(1561,1121523865061097589),(1562,972895730300936330),(1563,1117025214175502509),(1564,1582191371073917348503010435743750),(1565,96218677100583),(1566,98416425255046),(1567,16616688737389691836617105506075492358),(1568,1040432681274695830),(1569,788210208669253766),(1570,83569394008097),(1571,53330340937759),(1572,968391031765778567),(1573,1085482423053713424),(1574,941366128016760879),(1575,1630427866859126826),(1576,1040455773166624934),(1577,65289410746611903719719060),(1578,1044953873154768926),(1579,8486326528305781686406),(1580,13651113095329869389879),(1581,15369437304),(1582,1878064824006098994),(1583,4722789847626051567654),(1584,1396179110161997862),(1585,125908511481958),(1586,8486326528305781686415),(1587,127008760782983),(1588,1121528813870399654),(1589,8855256889684113629238),(1590,1121523865128444088),(1591,13355960682703672369199),(1592,100615380688935),(1593,14832722058),(1594,108208048433055081740124230),(1595,1049465171377447046),(1596,1035947225669755014),(1597,1121528814205796553),(1598,113259361722383),(1599,1657386792259280913),(1600,9187564032777598115985),(1601,4722789847075960176654),(1603,12617969311018801094687),(1604,7674638245172531699743),(1605,12322934001327489499150),(1606,98967590600818),(1607,8412526042313250930856),(1608,14832787611),(1609,98967590600734),(1610,824256600088977543),(1611,8523413693231168536710),(1612,12416573609),(1613,38689795628729638756933664),(1614,1116976276981891161),(1615,9150634525731381903510),(1617,827006212637382408263510179854),(1618,968374537145409671),(1619,8486321992267675230262),(1620,1040457423172321486),(1621,788210208870621214),(1622,15571148966),(1623,96768768532615),(1624,1085466478122491934),(1625,136129065544313701107162930590431700123682),(1626,959381633421082768),(1627,932325396946477086),(1628,13577348635934797389871),(1630,1099008064873668765),(1631,1085466478122246174),(1632,65289410570967669760229521),(1633,26599578134329822517215302),(1634,12064621012759039246370),(1635,1121528814205984944),(1636,64684283546847403920375894),(1637,1896078671618916402),(1638,53332488683545),(1639,69521389052606440527167622),(1640,824254949143756935),(1641,136903694917801),(1642,436900844592824345),(1643,1103483076057931942),(1644,684613670324084766),(1645,16443400371),(1646,64986515114354246910296094),(1647,8597218685024632193230),(1648,83570534850647),(1649,96768768655499),(1650,101167352152230),(1651,824241750708305944),(1652,69521130766659259036942470),(1653,136904567341208),(1654,8855364996965891448886),(1655,614088687900872197106937569428),(1656,1121528814205788361),(1657,18112759891526742782501747786997104674),(1658,13208386729564038815782),(1659,128106460790951),(1660,13466420430076284846086),(1661,15906463915),(1662,13208337187767973437478),(1663,96768767614991),(1664,8486470661086043488339),(1665,8486331036855224877224),(1666,16175112368),(1667,69521204589668203077222534),(1668,614091105974070521880817033383),(1669,69521130766643865874161798),(1670,792729752087707787),(1671,2028374673607142817089751238328326),(1672,927820695659610193),(1673,932341339932188702),(1674,6789226069126523469958),(1675,66497856869815823421874316),(1676,1117019159076413545),(1677,564555066033151200969620537478),(1678,1116991675178483832),(1679,1540348726748053526),(1680,13355924648408021327914),(1681,7600851288121161212048),(1682,62871780364736984255660168),(1683,968375087236792473),(1684,13651113095330339184727),(1685,124806650757288),(1686,1026919682631073959),(1687,13872496542763753201720),(1688,1012654900665982928595003260938),(1689,1085463728873414798),(1690,896317493198766215),(1691,2292159898610742275262896285294626),(1692,101167351849095),(1693,968374535332282392),(1694,316941969976585272188394012703),(1695,968375087236792467),(1696,1040432681274720431),(1697,927798153926205470),(1698,1396179110161997846),(1699,810742502202212376),(1700,98967590600810),(1701,127005942538409),(1702,927840490828922958),(1703,8486430115490425069607),(1704,828762948898177171),(1705,10469236763),(1706,10552240223382927564814),(1707,75264524642109965081100456),(1708,113256879095883),(1709,4464548966684787605536),(1710,98967590600800),(1711,4464548966684519170080),(1712,792729753228730503),(1713,10469728283),(1714,79167052046361),(1715,1693423836756484184),(1716,8486321981818891796527),(1717,32342123198311368346558481),(1718,13651108582381641228307),(1719,2454419175439955638654474899628066),(1720,3367548648892260790728930442054176270729756678),(1721,7464827993182210142120247191535660),(1722,11806492730052850343968),(1723,1396146123604934675),(1724,16443154561),(1725,927794302950825999),(1726,1932161894329286678),(1727,16711983320),(1728,11142869348493644128270),(1729,6936696433977169379421),(1730,1121528813870317752),(1732,1441218407722090521),(1733,963870381855465495),(1734,136128068440738034159215693611858126782470),(1735,13761780040724289822754),(1736,38689795628729638689775648),(1737,38689205319406831163146266),(1738,828762947891437703),(1739,1040432681274515591),(1740,747804643539490373091471999016),(1741,10847144907794660253719),(1742,8117346603139205382289),(1743,56825417187140972093513867),(1744,411078048925814595148352666896638757109794),(1745,2069053383298060412922936460328966),(1746,896302744545095595916033155121),(1747,1914089222441812010),(1748,932341891634380939),(1749,8523413693231168536719),(1750,14351864145615215878150),(1751,1121530463808970936),(1752,66498483964537087903039633),(1753,792729753094307879),(1754,136903694917816),(1755,117570471175457090184601610),(1756,584374197137547170308611612812),(1757,64684246671374755394920582),(1758,18777373921608059924081185396179214370),(1759,1049465169229701263),(1760,96768768688167),(1762,66498779112442267255906444),(1764,112443752355270242096021554),(1765,10884029392041627942946),(1766,9187577559522083152025),(1767,14362353750),(1768,134156257042493),(1769,224307486441571),(1770,3408000),(1771,70372771119130),(1772,1414189110893363247),(1773,4722884448507866308634),(1774,132506722214096),(1775,38689205319406831364472861),(1776,1040432681274704047),(1777,55617266144289887205113992),(1778,2028404384168011861222356397809670),(1779,3948013085180605751313),(1780,136351119769643),(1781,117654254436385),(1782,9187582063122516156623),(1783,503637843795665278203456558679590902759458),(1784,62870046285209169762017416),(1785,65288783476248604570755222),(1786,2914887322415409610766),(1787,4464621024276342235168),(1788,85771571437601),(1789,108202698242195238399959087),(1790,13872496536165609562167),(1791,13208332681419566997542),(1792,1117005969499996217),(1793,9150404814659709632569),(1794,38689205319404632274444320),(1795,1080962878159519856),(1796,13651108582384393183287),(1797,27203930336646697224339496),(1798,7674566190327541407759),(1799,1010189298781447905144931418178),(1800,14942272563556993163270),(1801,156546505898354161178027518096747805097990),(1802,95790106771065475211005310197282827682784129258242063),(1803,1026919682966642856),(1804,108203104088588605979025455),(1805,846820507706404479814253346903),(1806,10552186186788629766176),(1807,131948911910955),(1808,702614320642777105),(1809,10201341985),(1810,98967590600794),(1811,136903694672053),(1812,2170450588126765901213887908495374),(1813,86443509188103419986173974),(1814,927820695726727249),(1815,10552618535647231336462),(1816,1103508916796055759),(1817,1040450275608486038),(1818,113254932406299),(1819,86445796584368559970574358),(1820,69823878775441777262977166),(1821,8892371093253386789040),(1822,7600743167640612773912),(1823,1035937327380496551),(1824,1427387905658387964943227540529507236644536330),(1825,10552240223382927564822),(1826,684610372191936536),(1827,1040455771018895529),(1828,8855401009271242760281)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2387273,get4 s2387273 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2387273 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x320244acd051129 0x150459f4c81856e 0x2cfe1c78cb48a83 0xdfc45a853f1151) (w 0x321656a88e89153 0x20f2650c5dd0c05 0x6a43e24cb59a86 0x2040d18c2a8353)) (q (w 0x210c3f088eb1046 0x1f1656287e68347 0x6a2562c1a11585 0x23920d0c7c50342) (w 0x6a626487b50746 0x30ae4a886811aa9 0x32ee40e816111c9 0x20da6a1c2110b81))) (q (q (w 0x361e6fc87d71c42 0x285a11ac2350b41 0x2d426e1c5850046 0x166c4b44b518736) (w 0x7943e94dc78b3a 0x37e603d899a8fa7 0x2db2710c15b06b5 0x32144764b6d89be)) (q (w 0x25d441e4c8591ca 0x20fa725c841108a 0x2cec57849a39346 0x39361608b089677) (w 0x1f1a037c06f0851 0x6843e28809036a 0x236427388f68343 0x7c450941b59242)))) (q (q (q (w 0x31c42c447c58736 0x136c23b839b0c2a 0x354c41a4c7189ae 0x4046384e4f9ac6) (w 0x394e1038ce29ca3 0x71a72ac4530a89 0x395e06180bf00d6 0x111272cc29f04fd)) (q (w 0x210272dc0a119d2 0x4ac4fc4e5d8366 0xc7c0748bca9cbf 0x398e4c0883c9cc3) (w 0x399614f85530366 0x149422e808d1b19 0x357c4ab8acd0c32 0x66a6c6c975156a))) (q (q (w 0x114c04989a90d3a 0x36344024e67853e 0x1fdc3f887e90ff6 0x20cc3df88349b1b) (w 0x4ac66447bf9086 0xcdc6c687e69993 0x25544724b2b9656 0x25543f34d8d907a)) (q (w 0x363459584f7193a 0x2cae080804701f2 0x2d94734c9551175 0xe427387bf1cce) (w 0x3e40808b2b0256 0x383e22e8e0e9657 0x40c2ad85570cf2 0x30642fa4e6789ee))))) (q (q (q (q (w 0xcc42b88cf29833 0x1164495892d066a 0x26a43d689891972 0x1eec2c986ed0f1e) (w 0x33ce2cc829f0d0a 0xfc735cb8d1b39 0x315a736c0bd0472 0xe62595c00d1656)) (q (w 0x11ac2338b8d1b8a 0x3716035809b1cda 0x371441884531cc5 0x388c4d288091076) (w 0x3e414f81bb0366 0x156a731cb2b033e 0x4842738d3d1c1e 0x399c33c80050d26))) (q (q (w 0x1a044cd808d010e 0x1a144a88d930eae 0x25d2707c16b12aa 0x15c42778bf90c32) (w 0x117465c892b19e6 0x1eec4c0878f0f5a 0x33ce2cc829f0d0a 0x399e07981c50299)) (q (w 0x20f2679ccf301f1 0x22c443183011c1e 0x1d4447280c711fa 0x3e47318cf399e6) (w 0x61c1b480109c1f 0xfc736cb8d1b3a 0x48c73380f3007a 0x388c4d2883b1012)))) (q (q (q (w 0x67c4ac83210dd6 0x20f44c085530b32 0xa7c70781bb0366 0xe2707c0f91cc6) (w 0x398e26f84e709ae 0x2cae5958cf301f1 0x33ce06f8cc90fd5 0x3002732ce6501f1)) (q (w 0x20d428e851b093e 0x1d1456e82490496 0x1544229845908ba 0x1fb44c0895106de) (w 0x399441e88391c96 0x6cc07c829f02b2 0x3902595ce0f1656 0xb7c066836511aa))) (q (q (w 0x246470f8b0906ba 0x1a0c48288b310d6 0x371246ac16b0cbe 0x40462b4dc5838a) (w 0x2ad423b8e629c1f 0x2086410898b0a6e 0x2674046808711a9 0x1a04474884112aa)) (q (w 0x2cac48980f912a2 0x27da46acb2b1cba 0x11742918b2b8d0e 0x357c55a8a77012e) (w 0x390634287571936 0x19ec49c826315a9 0xcc4252870505a2 0x24b43f68975066a)))))) (q (q (q (q (q (w 0x1eb43c785991256 0x1a143d48d670f76 0x390400c8d8c95ab 0x22c441e88e51336) (w 0x359c22c845d15aa 0x1a143d48d5f156a 0x3272720c9510d02 0x40409587e7127a)) (q (w 0x363e6c784a29c97 0x399650981f11795 0x334168836306b5 0x1c142a5866d1352) (w 0x646c9851b13ee 0x23946c6899b02d6 0x218c45888fd107a 0x136c23b839b1cca))) (q (q (w 0x13cc01c8e4b1cc6 0x137c27384f709de 0x1a14023800d1c82 0x1a0c4a887450d02) (w 0x39963dd87ad0cbe 0x2cae22e8b2b012d 0x399646a82771cc9 0x2ad422c845d15a9)) (q (w 0x2b346734ad59abe 0x1f147304ce78202 0x1f160968e6309b6 0x1f1472fce5f0fd5) (w 0x137c27384f70072 0x1f163dd87ad15aa 0xd741608bb9141d 0x19e40cc804b15b6)))) (q (q (q (w 0x42c08b87ff1b5a 0x12744fb8705107a 0x1324262810108ee 0x230c05084450736) (w 0x112422c845d12ca 0x326c34087330d06 0x254432f8d5f156a 0x23f445888630072)) (q (w 0x182c5b34bb9818e 0x2a0c3478adb0242 0x267428f89f70096 0x3634000816f0a46) (w 0x23f44588e4111ca 0x25443a28681156a 0x20f46af845d08b2 0x230c050844307d6))) (q (q (w 0x357c64d844912ca 0x2ee425d80c704ee 0x2f7c3ed41218602 0x23fc40e82a906c2) (w 0xcec29b837d06f2 0x239437687450642 0x1a144a882071a7e 0x398423b80dd01d2)) (q (w 0x24dc01c812b1cc6 0x1f143a8812109ce 0xd32090ce6511aa 0x397c0eb81dd03c2) (w 0x13dc67989f883bb 0xd363a88ad509ce 0x11244b28e5b1185 0x37c7318d5f1936))))) (q (q (q (q (w 0x1f14090834d01ce 0x1d62305c8d51cca 0x398c3058d3f0642 0xd3407280df01ce) (w 0x2022090c1211cca 0x367c1a6c1bb0366 0xb6417782f1033e 0x139c0d987be8c17)) (q (w 0x1f6e0d988308f8b 0xc8430589970f89 0x269401c84e70fda 0x161c5a587ec926f) (w 0x2f2c18c81f10642 0x1eec3d685990c16 0x20ec7358c928c17 0xe6c26d85030366))) (q (q (w 0x67c0f882070b0e 0x388c095834d134a 0x24dc095860a92cb 0x20f2305c9a51c46) (w 0x182e30589378366 0x182c4cbc1b30dd5 0xfc5158e6c8c17 0xc847338151007a)) (q (w 0x3cc01c84e70fda 0x2ac44b2831c9457 0x398a541ce230246 0x1fb44b28ad59cc2) (w 0x28ac54183210676 0x26942cc87bb0f5a 0x67c7118123069a 0x48446a860b126e)))) (q (q (q (w 0xe408087c48c17 0xbc41f2818c8f8b 0xc6416c81ed05de 0xd34711800d033e) (w 0x139c3f683210f8a 0xdbc37143e58072 0x388c1908d270582 0xa5c6d985868f8b)) (q (w 0x154c26d85f50736 0x4ac3e287ed09be 0x1eec3c787ad07ca 0x24dc71185990d0a) (w 0x56402b805d00c6 0x24dc4bb87ec87cb 0x39406f80e71cc6 0x235430583e5132e))) (q (q (w 0x24f447441218242 0x254434088410202 0x25443a2882087cb 0x117c04b460b91d2) (w 0x19cc382868b1c0a 0x1f1600c81110cf2 0x2cf44ac836510c9 0x1a1437683371b12)) (q (w 0x24e46b7837c9043 0x1a1437680af08be 0x3d41588e06815f 0x7140c28d9d0182) (w 0x200c05787df00d6 0x148429184491042 0x22cc4358ab51abe 0x160a4b2c07b120a))))))) (q (q (q (q (q (q (w 0xd8c12788650b8e 0xe6c371835f06ca 0x19e426d851f019a 0x1c0c38284770d7a) (w 0x13bc27981b51cc6 0x182c4b2897789be 0x5ac4ce8d930032 0x21ac13b88e912aa)) (q (w 0x1a0402389051166 0x197c34189510e8a 0x2f2305c7bb0f5a 0xf943054965807e) (w 0x399a1f2c8411226 0x311c7038321007a 0x36740c3836106d2 0x200c3ef80f3038a))) (q (q (w 0x148c0808821015e 0x23a44c58955133a 0x1a0448288b310d6 0x357c206852112a2) (w 0x134600460b956a 0x364c28f80191576 0x23a44aa816b133a 0x398c63884770abe)) (q (w 0x24ec0da8cc9123e 0x137c27384ef09e6 0x1d143cc87ad0c16 0x25443dc87bb0d02) (w 0x1d7c063890510d6 0x25245f583988c17 0xf94305493b9446 0x484420891311aa)))) (q (q (q (w 0x3c1b08d1687cb 0xf414b82ad1272 0x1f7c0e280bd0182 0x112441080af1006) (w 0x2ad46af85210a46 0x241c48288b310d6 0x4044ce801912ee 0x1a043a286830f5a)) (q (w 0x197c3dd8acd1b26 0x22cc435827712a2 0x23a40b98047120a 0x17402b81591082) (w 0xf94090891311aa 0x137c26b81b48c17 0x147c240891e836b 0x9dc46c87c5009a))) (q (q (w 0x2b3448288b310d6 0x6643a288e91b26 0x2ea24bbc9510d02 0x135c221893b0296) (w 0x7144bb8d271516 0x1ec05788030fbe 0x148c22481991042 0x364c55a8d5f0d02)) (q (w 0x21ac474817312a2 0x210448389051166 0x39c0da80e502b2 0xf94305875f01be) (w 0x397409088d51226 0x166c65941218242 0x17d43b584a10b3a 0x1e3c3ab846114ee))))) (q (q (q (q (w 0x7f46b8414b8d0a 0x371440381030666 0x266c049808d1196 0x22dc4398845127e) (w 0x223c14f890f121a 0xd8c1b280471242 0x23b40a587e311da 0x1a0448688b710e6)) (q (w 0xd9432f89eb12a2 0x28c4412859306c6 0x1a143768989053e 0x48448b888f1242) (w 0x167452e8d728297 0x7f43c481db04fe 0x266c6c98087081e 0x22dc439884502d6))) (q (q (w 0x1a143c780c7121a 0x197c4f589510d02 0xa7c2c9836306ca 0x52c3b188ed111e) (w 0x52e09089171242 0x117424d82dd1a6d 0xde455a8d930dc6 0x28c40b08ddf0a6e)) (q (w 0x1a1437683670a4e 0x28520dac9510e8a 0x29dc2fa81390b3a 0xb763c7875708c2) (w 0x19cc1f580cf0a3d 0x25c035868b00d2 0x2b6c12182dd0fc6 0x40400c83190582)))) (q (q (q (w 0x211449f816b1336 0x9dc180842b0146 0x1d1434080470296 0x23b40da882512a2) (w 0xd9443988b7121a 0xdf4190893906c6 0x248448b86850dda 0x148c6e342dd8242)) (q (w 0x114c60d85f50a4a 0xd941b182dd1196 0x243445b88731272 0x245c342878f0eae) (w 0xb7609088ed1242 0x94435582db1a39 0x25c58582910d16 0x9dc48688730856))) (q (q (w 0xf963f18099008e 0x1c6c7028b5d163d 0x1d5c60d852312a2 0xf7405f460b8d0a) (w 0xe426d83c5136a 0x232c64d84df0c16 0x266c080801907ca 0x2640358845127e)) (q (w 0xaa415182a70fc6 0x6d441282dd052e 0x243445b887311da 0x245c4a886810296) (w 0x2caa16ec1211242 0xd9433d43e588c2 0x147c24089228c17 0x266c03d866f07d6)))))) (q (q (q (q (q (w 0x1a0446e884502d6 0x48447689510e8a 0x2aec00c84ca8ce7 0x2c7c60d84e10a22) (w 0x326c70283a30a8a 0x23b433988cb08a6 0x1d8c063890d10e6 0x1a143ab88dd05ba)) (q (w 0x245c4a887330e36 0x146a339c1211242 0x25443a28ab516da 0x19ec2ce85828d17) (w 0x122c1b283630c1a 0x1c8c28f8add15b6 0x27dc50b804d0096 0x1d1422e83e50e0a))) (q (q (w 0xf963dd87ad12a2 0x31c428f855f17b1 0x137c26b892308ee 0x1a2c29183e512c6) (w 0x1e643d6899b0032 0x25546c986810e8a 0x21cc4a887b90f76 0x12ec063890d116e)) (q (w 0x23b41f2c16b025a 0x248413b842b108a 0x201e0478aba8917 0x211421c85350792) (w 0x23b42bf839b078a 0x306c24784df0942 0x232c54584531936 0x25443ab871b0916)))) (q (q (q (w 0x31c339812d0d0a 0x21cc0a582dd0ec6 0x4844908917121a 0x2b34080868a8297) (w 0x44429186fa85bb 0x211449f8d3d022e 0x22dc43988ed1b26 0x1a040238159121a)) (q (w 0x122e46e8d9112a2 0x122c0ac82dd1089 0x48447689210296 0x258c1e58a168a6b) (w 0x7c426f85891936 0x24742af8bcb18e2 0x1e6449184bb121a 0x4043dd87ad0f72))) (q (q (w 0x2544340899b0032 0x122c006891712aa 0x211429285231242 0x4840a588ed0a6a) (w 0x1b8c0808b368917 0x237229acacd188e 0xd8c16a46739786 0x147c56e8adb0902)) (q (w 0x1b3433c804d0096 0x45c29187030e0a 0x211449f86731336 0x364c6c886810e8a) (w 0x22dc43988dd12a2 0x23b40638159121a 0x117470a899a85ab 0x258c4aa86810a46))))) (q (q (q (q (w 0x21cc447895105ba 0x31c0ac890d116e 0x39c26b84df108a 0xc0449082d501be) (w 0x484245876311da 0x9dc1f242dd8296 0x2a2c215884505ba 0x248418088ed05aa)) (q (w 0x1d8c07380df122e 0x52e090814b0916 0x52c16ac1b31089 0x129c68341218242) (w 0x18520a5c495071e 0x19e416ec1cf03a2 0x45c08883a10e0a 0xf9624087b50a7e))) (q (q (w 0x34ca245c06717f5 0x120455144a78132 0xdf414b89b68ce7 0x383c3da46cd90da) (w 0x101c4cd46e3801a 0x2454203c86f1086 0x1ccc45486810dc6 0x1eec4a28d6712a2)) (q (w 0x1b8e07c803909ce 0x21b65de83e51061 0x22de46185e31079 0x2acc673816b0fcd) (w 0x1bb43dd89450256 0x357c22484bb0d0a 0x4046c648d598ae 0x3446a812092ef)))) (q (q (q (w 0x13dc7258c5691ab 0x254434086e311aa 0xf2c23c46e3801a 0x1324263886f0752) (w 0x11e63da89150f6a 0x28120a5c14b1515 0x210c4b7886d0736 0x266a46ac047107e)) (q (w 0xf9443789b58f8a 0x28d44a887330d02 0x2ad429285230f76 0x28c245829487cb) (w 0x210c46a886d03e2 0x1ccc13b804707ca 0x148c3dd8a3512a2 0x23562248ab50a4a))) (q (q (w 0x235441e88631369 0x14944548d6708f2 0x1a0439989450a46 0x25443dd8ab51abe) (w 0xe42738277008e 0x20bc41087e691ab 0x4ac4bb8955104e 0x2ad429285230202)) (q (w 0x208c4b7881c92ef 0xb64178818b103e 0xdf41b083210632 0x16c1cd82971272) (w 0x7c422184450522 0x52c5e580a30916 0x1484293844912ee 0x23540068ab51abe)))))))) (q (q (q (q (q (q (q (w 0x219240ec6850dda 0x112416d8d5b0a4a 0xa44128848b169a 0x311c1be829704be) (w 0x7441c28a1b0c66 0x1eec3d685890b0e 0x28c27786850dda 0x26d619a89c28c67)) (q (w 0xd8c343867b012e 0x644fb870506ca 0x5ac4cd8d930a6a 0x22c447e883d1b1a) (w 0x81c1cb863310c6 0x12541cd842b03e2 0x135c26d814b1796 0x13dc27784f31c96))) (q (q (w 0x1a04376881d09be 0x11c00689510d0a 0x25e37188d504ee 0x18ce0e681cf15b5) (w 0x3054343c8750731 0x20761598e528dc7 0x47243ac4df18e1 0xf2c4fb868f1566)) (q (w 0x359c3da853f0042 0x1efa46ac8a90892 0x2eb441847bf92aa 0x12045de8e1b10da) (w 0x210c2f188c8936f 0x2dec4cd49c3936e 0x112429f88d50736 0x315c06389c3080e)))) (q (q (q (w 0x1bb418087bf0202 0x1eec51a87450d02 0x148c3d48d670ab6 0x1a143ab85570a4a) (w 0x254439988a90072 0x266c421440781f2 0x19bc1cd807b0a7e 0x101c09048d593b6)) (q (w 0x5bc1fa851e880f 0x27dc367866d16c6 0x1ed429f80210796 0x24545068911018e) (w 0x22a420388630ea2 0x25443a287330072 0x1ea46b3855b012e 0x1d5c2ab85250a46))) (q (q (w 0x288c34344078d0a 0x285641d87e7140b 0x2c244818a051001 0xb044158ab3142a) (w 0x21a44b884d71516 0x1bb420381dd025a 0x25c32f86830f52 0x1d5c2ad84490242)) (q (w 0x22da203c0f90d0a 0x22a446a88b79386 0x25e473149c38072 0x13dc01c8e4b09b6) (w 0x1a0420384df09ce 0x37e4375440792a2 0x14fc428839b088a 0x1a043a887550b22))))) (q (q (q (q (w 0x258c22489510e66 0x106c54c485189ce 0x276c21f838d072a 0x26de6b389b6872b) (w 0x19b45598bad0239 0xe5470d89b710c6 0x841e589f70d1e 0x12043da853f0736)) (q (w 0x31c6b384490602 0x2bc69987e0936f 0x21bc421899b00f6 0x359c4548851136e) (w 0x1d1451a85230a4a 0x1bb43d486810e66 0x25443dd8ab512c6 0x48461b82550d0a))) (q (q (w 0x25c203803909ce 0x15a46038400815f 0x266c03d8a570886 0x4b41ca8c15142a) (w 0x26de540837c90a3 0x34fc1038321193e 0x214454580e91cc2 0x1a04224812d1566)) (q (w 0x25444b186ed0f52 0x2bc09081dd0d0a 0x1a1a203c097080e 0x1b32428c39308ca) (w 0x398469f85690642 0x398c26d848f01d2 0x774096840709be 0x25e0908097015e)))) (q (q (q (w 0xb6417982ef0cb9 0x10fc1d188ba815f 0x17fc2cb8c770b06 0x172c1f585d111ca) (w 0x1124125855f0786 0x258c47387ad0ef6 0x23ac47287bb0f72 0x1c0c17241dd89ce)) (q (w 0x1f544ac858508be 0x90c12384a710ca 0x18442e8847b0b96 0x22ac16080af0c2a) (w 0x1eb4273885711c2 0x1ee43bd87bb146a 0x22ea179c8eb0abe 0x4040d4883516ca))) (q (q (w 0x22ea0d4c9510e66 0x25bc1cd83a3072a 0xbcc0d4831503e2 0x239c3fb82db0676) (w 0x112461b8ab31c4a 0x1bb43d48521081a 0x23943428ab512c6 0x216440e84e711d6)) (q (w 0x48401c81dd01f2 0xacc103828c8353 0xb5c19d831885e7 0x1fdc09182f30022) (w 0x112461b8ab304aa 0x1a144b186ed0f52 0x3401c84e711c6 0xe40ee80f90352)))))) (q (q (q (q (q (w 0x1fda203c0970242 0x112462b812b1566 0x1a143d486ed12c6 0x10ac1fc46cd8242) (w 0x392c4fb814b0e1a 0x1b3427b84ef09e6 0x25443408859008e 0x1dec2e785cb0816)) (q (w 0x239c125855f0f72 0x22ac47088e511d6 0x20ac54c43f981f2 0x4b44348c711516) (w 0x28d43d689630892 0x4b443a81210f76 0x157c2e585d107f2 0x28d43bd88e70496))) (q (q (w 0x3e43dd87b90f5a 0xfe647588e511c6 0x31c460a88511291 0xeca366c12b0296) (w 0x157c36687f7193a 0x1ea43d68a3511ce 0x48434287bb0dda 0xece47588e511c6)) (q (w 0x2eac52688210fed 0xc6455a83210676 0x389463882d709be 0x95447382f30abe) (w 0x1eb451a877b186e 0x1a143dd87b90f52 0x3447288571156 0x101c1fc83b3025a)))) (q (q (q (w 0x25e04b812111d6 0xfa21fcc0e915f5 0x10fa020c5bb0082 0xfc446143e994c2) (w 0x120470d886d0a3e 0x210c45b83e4880f 0x22a43378407122a 0xe40d484790a46)) (q (w 0x1740238b8902b2 0x1ccc340809702ee 0x1eec51a89510e8a 0x359c55a8963081a) (w 0x52a0d4c6850f52 0x1745c4844312ee 0x258c224809702ee 0x19720d4c1a90766))) (q (q (w 0x2d54007878d06d2 0x2f2c62b8207186e 0x2a441cb84ab00c6 0x398c0a58c91092a) (w 0xe427b815919ce 0x6a40bb817309ce 0x1d320d4c121012e 0xe0c24e84011386)) (q (w 0xf1c262838d0792 0x1ccc34080390736 0x1eec51a89510e8a 0x22da1d9c40d0892) (w 0x1a0401c85231152 0x28d44a887450e66 0xecc1ca840d0f76 0x1a143d48d6701f2))))) (q (q (q (q (w 0x340b98179156a 0x39c73189630892 0x48404b81a901be 0xe409080f903ba) (w 0xe3420088d483bb 0x101a1d9c395078e 0xf962408e1b170e 0x23244cd80890f89)) (q (w 0x1efc1d983e51086 0x1a0431985231152 0x28d44a887450e66 0x258c20684490f76) (w 0x1a143d48d67156a 0x16242618ba68767 0xa5417f81f10c2e 0xda43fb807b0676))) (q (q (w 0x2acc56681990abe 0x23ac41a88e71c4a 0x95417983b311ca 0x11240ee8277186e) (w 0x1bb43d486810f5a 0x1a144a887bb12c6 0x398c06c800d02b2 0x39406f817301ce)) (q (w 0xe409080970352 0xc842b489b681b3 0x1bb42248d3f063e 0x394090868512c6) (w 0x36406f84dd1cc6 0x25e04b81a901ce 0x1d8203cc1c900f1 0x139c6f540d98d36)))) (q (q (q (w 0x2f41ee83c68353 0x776236809b072a 0x20f442185911061 0x7741d9c1b3106a) (w 0x67c4d2834d00d6 0xe427380970242 0x314a0eec097132e 0x11b41ca83c707b2)) (q (w 0x48c07984e70766 0x388c4d2834d1bd6 0x25c0cf812103ba 0x30542368a9883bb) (w 0x17442e783f11062 0x286c41f898d0496 0x1ee43bd88351076 0x24dc0ee812b0366))) (q (q (w 0x48407c8e23134a 0x11b437141dd812e 0xf962af8d2087bb 0x20fc50d8d211061) (w 0x1ee43bd81b3106a 0x26412180c108da 0xd340cf84a700d6 0x101e4d282b5126e)) (q (w 0x14fc050846d1325 0x269401c81a90766 0xfc423b8b948353 0x20fc50d88311516) (w 0x1dec0d48a2307ba 0x1ee43978a3513f6 0x265c09189a50f76 0x210c41d88351c46))))))) (q (q (q (q (q (q (w 0x77449b84070366 0x20ea04bc121012e 0x121470941a98366 0x37a41f58a788767) (w 0x232c2368443123a 0x150c2f1807b0fc6 0x1ee4340877b133a 0x6cc09088ed12a2)) (q (w 0x248c48b888f108a 0x12045f943dd812e 0x25ba203c8dd0cde 0x2a3c0f884dd0736) (w 0x28d42038c711796 0x1eec08087450f5a 0x24742af895512a2 0x1d8c48b890f0146))) (q (q (w 0x247223cc16b1246 0x1f8c253824307ca 0x1ee4340877b164a 0x5ac23c88cb12a2) (w 0x21140d9891711da 0x248c09083dd0ec6 0x1ec2034479812e 0x5ac3408745133a)) (q (w 0x23b449188451092 0x143c03c4407812e 0x214468e8c711276 0x30541798d330abe) (w 0x30dc03d8255123a 0xd9c290899d104a 0x1a043d68a3506c2 0x25443dd85350d16)))) (q (q (q (w 0x4b400681b3121e 0x484491840702d6 0x23b448b847907ba 0x132a179c097108a) (w 0xe8c27087c11776 0x1ccc24085911c0a 0xfc448e43dd92a2 0x2a2c23b816b0a3e)) (q (w 0x1d141ee88dd025a 0x248c17988cb12a2 0x6cc48b890d10e6 0x23b423c80c7108a) (w 0x29452b42f3812e 0x125454d40a5841e 0x53a1eecc490012 0x15e42ff4407895a))) (q (q (w 0xf6c1e244798aee 0x30d40ec8c50894f 0x352a0ecc3bb1846 0x42440442bf857e) (w 0xf9e1f386e88a1f 0x228a29ac0070801 0x150e44987cf18fe 0x31822b4c5ad17b5)) (q (w 0x19722c4c58f03e2 0xbdc07f463395c2 0x2bda07fc14f02aa 0x267c3424385870a) (w 0x1a2e13486028d0b 0x1a6e016802909b5 0x25544ab80830fa9 0x4243fe46cd933e))))) (q (q (q (q (w 0x1b3473446e3913a 0x5ac28d46cd933e 0x359441b46e9933e 0x22f20d6c1ad0ff2) (w 0x6cc47a47638fb6 0x22f40e187d08f1b 0x1efe06686ca8f73 0x20fa3e0c1b31069)) (q (w 0x267c4a9478d8f1a 0x69440b47c582fa 0x6ac3f247db906a 0x1ff64cf8ab48fc7) (w 0x20764cf81fb1905 0x2fb23e0c7c111bd 0xd0c69348218b72 0x21d66bf8aa090db))) (q (q (w 0x1f8a34dc69b1619 0x114c47447e3834a 0x178c41b488f9176 0xee44cc48b791be) (w 0x23761b38a4491ab 0xd3440c81a5106d 0x24ee15a8292869b 0x254e0798125029d)) (q (w 0x25de41884531081 0x24e24c9c29f06ed 0x267c5a24939933e 0x1f9c0db8808936f) (w 0x84c5be47e38fc6 0x270e4cf8e288427 0x2baa26cc47709b1 0x2c92502c4a9095e)))) (q (q (q (w 0x7ec4514a15835e 0x267c3dd4a179226 0x28ae4cf8aca8f77 0x20b216ac2d511f5) (w 0x2582522c8990366 0x3c441f4961933e 0x2bac502873c81e3 0x329409681d4949b)) (q (w 0xb045234a5d863e 0x844620831f0642 0x65e4cf8196948f 0x13120cdc99f0335) (w 0x267c2ad44c5933e 0x155e4cf85568ab7 0x6720ccc99f0331 0x267c28e419d933e))) (q (q (w 0x146e4cf851a8a3b 0x156228cc99f0a31 0x267c2aa4559933e 0x13264cf84c88aab) (w 0x131a265c99f0995 0x267c28f44c7933e 0x26a64cf89a88a3f 0x10e221bc99f086d)) (q (w 0x267c21a4439933e 0x10ee4cf843a886b 0x250a4abc99f12ad 0x267c3594943933e) (w 0x29de4cf8a768d67 0x1e5253cc99f1585 0x267c4b54795933e 0x197e4cf865e92d7)))))) (q (q (q (q (q (w 0x1ef24a8c99f12a1 0x267c5ce47bd933e 0x2a6e4cf8ada9507 0x2b32246c99f0919) (w 0x267c5cc4aa1933e 0x3e64cf80f89547 0x258a55ac99f16c5 0x267c43c4963933e)) (q (w 0x25be4cf896e90f3 0x1eaa561c99f174d 0x267c66a47ab933e 0x1dae4cf876a9597) (w 0x328a4bac99f12e9 0x267c4e94acd933e 0x2b6e4cf8d5493a7 0x356a57bc99f1abd))) (q (q (w 0x267c53e4afb933e 0xf0e4cf83c294fb 0x34f2585c99f18bd 0x267c4f44b0d933e) (w 0x9ee4cf827a93d3 0x2b72595c99f1b25 0x267c5184add933e 0x2cde4cf8df69463)) (q (w 0x376a2c9c99f0b25 0x267c5fc4b45933e 0x2d764cf8e1c96ab 0x1fb24dcc99f1371) (w 0x267c61547ed933e 0x2d964cf8e4296c7 0x2b125b3c99f1c55 0x267c4ac4ac5933e)))) (q (q (q (w 0x2db64cf8e3692b3 0x7725bdc99f1831 0x267c04b41dd933e 0x2b3e4cf8ace812f) (w 0x326a090c99f0241 0x267c3ac4b7d933e 0x26064cf89808eb3 0x25525c3c99f1cd1)) (q (w 0x267c0da4955933e 0xbce4cf82f2836b 0x22924cfc5dd198d 0x1ccc2644b898632) (w 0x29cc1f3882c972b 0x11140198d3487cf 0x2e66125898494e7 0x1bbe1d186ef0875))) (q (q (w 0x31ca5cec29301f1 0x2e9e6678aed000e 0x23fa5dcc24b11cd 0xac10d4bbb8746) (w 0xa346df82909787 0x23346fd889697bf 0x20c0cd4beb91ca 0x2d465a8843897e7)) (q (w 0x1c125fcc06b0309 0xd225fdc4f109ea 0x92c4e94c0185f2 0x27242ad49d387e2) (w 0x30566f080f8980f 0xde460cc321052e 0x1922611c37b1aea 0x325a615c33d19ae))))) (q (q (q (q (w 0xab41098c538aca 0x315e04d84448427 0x71a62fc2d71a7d 0x17ca0e3c0bf00e2) (w 0x1d5c3c785590826 0x4bc4f34c7188b2 0x31ce049843893cf 0x1562037c5df00dd)) (q (w 0x16f263fc44b0a4a 0x56c0cc4ac7958e 0x324608186789907 0x66a64dc2370fa5) (w 0x340994ae395c6 0x11044644c9f800e 0x1a743ab855a9947 0x127406986fa994b))) (q (q (w 0x32ce111827e81a7 0x13c00f8223187d 0x66414182810196 0xb8c35389eb0336) (w 0x33262ee8c8c987f 0x30a614c5dd1851 0xcfc5d841c7838e 0x2c1a106c20d0b62)) (q (w 0x9bc5604bb18c46 0x301c5194ccf9646 0x335615b8c8c980f 0x16a2492c24b1249) (w 0x32cc6d045a9845a 0xdf461f837a99af 0x3240cb4c3f8dee 0xc72064c103027a)))) (q (q (q (w 0x136c32683db161e 0xdda1edc5050686 0x19dc0ed832306c6 0x7cc0fc82450492) (w 0x1bdc4f582830502 0x33ce342875699cf 0x2322683c1b31085 0x2dc0c6443f887e)) (q (w 0x345e353865e816f 0x26c6f84d1d833a 0x341e68388f89a6b 0xddc69bc6850dd9) (w 0x34360068d0c9a7b 0x34fe0c281490189 0x92c54d4d4b80e6 0x8c463683989aab))) (q (q (w 0x31b62da858f044a 0x6d633381bb0369 0x2dbe30a8b6f0a3d 0x2ef2144c289146d) (w 0x16524f6c54513da 0x12044b04d5b8422 0xb3c0ad8a669abf 0x359e1678a669acb)) (q (w 0x147a6b7c7330a7d 0x3b44224d738902 0x1cfe39f851e9b13 0x17625edc56517b5) (w 0x1a9c0cc4cf999f2 0x2c68d4d8d8e3a 0x19ac6ae4d1b801e 0x23d46b588369b23))))))))) (q (q (q (q (q (q (q (q (w 0x194c2144d6b8fae 0x19ac6b54d9387fe 0x36764d289dd1ad7 0x364415780f9052e) (w 0x193432485b91af2 0x19146bc8d909b3f 0x33c42db8db38bba 0xdd41b388189b7f)) (q (w 0x2b6c34e86ed0cd6 0x14cc03d834d1b12 0x86c5d0865d14ae 0x28e46c8833d05ea) (w 0xc8414b86c90c56 0x176c2ff863f1812 0x298411b8dbf0732 0xdd65018d9f1afe))) (q (q (w 0x3e26b5c9a51ad5 0xa5c1ba82af1b3a 0x180c2db8b8486eb 0x35fc53083750c0a) (w 0x19a447b43759406 0xdd61ba8b858cd6 0x12e40a180d701f5 0x31346b440fb89ae)) (q (w 0x134c4bc81438cd6 0x35a621e829101f2 0x4a436b814301f1 0x50e6c883210692) (w 0x3e46b5866b1899 0x136c0a18313051a 0x196c07d848f1ad2 0x30a4135826713ba)))) (q (q (q (w 0xbd46c885dd197a 0x19241908aad071e 0x2e145018bb10c46 0x1b4c44c40fb86ea) (w 0x22b447988f511f2 0x3e40a1c66b11de 0xcf40f0821b19c6 0x17e42fb8d910d92)) (q (w 0x123c254865d0bba 0x2ab4322862b0bca 0x2ec431186490642 0x351232dcb851406) (w 0x23e444c855f110e 0x165c33588f311ea 0x40432483210c8a 0x2b1457986a08da7))) (q (q (w 0x20643fc88370abe 0x19ac47988f511f2 0xcf46c885dd197a 0x4041cd86d30686) (w 0x3ec32d84d709aa 0x191455686490b2e 0x2e1450186231762 0x217207dc375071e)) (q (w 0x4b44bf83e900c2 0xdd647884d1025e 0x197424a8b41037d 0x17fc1f484dd152a) (w 0x317c6c846d394c2 0x1b5e5c2865d1852 0x14cc20c8b5315b5 0x1b5c05783188833))))) (q (q (q (q (w 0x160c3b886a70832 0x23e42af86d30736 0x2f5c60488f30a02 0x16e4321863d0b2e) (w 0xdd44788a610bfe 0x3512057c4fd170a 0x277447c893d13c6 0x2bc61688990212)) (q (w 0x19ac47a87f9106e 0x2be07d89a50a0a 0x364215dcc290575 0xdd60f681e703d6) (w 0x2ba20cc66b11e9 0xdd45c28bd70bb6 0x1912057ca0301f6 0x3ee2fe8a610c46))) (q (q (w 0x996132848b04a9 0x9945c2837501f5 0x203443c40fb9406 0x2064240836702c2) (w 0x90c369c66b11f2 0x28c68546d78a42 0x1dc61298255000e 0x373c2348b8d0dad)) (q (w 0x3ec68289dd015e 0x19ac47946d7970a 0x1774133865c901b 0x2ec436b8771110f) (w 0x2e146828a610c46 0x1b5e07d8a03015e 0x176c2db840115d9 0x2b0430186050916)))) (q (q (q (w 0x2bc07d86d7170a 0x17f432240fb9406 0x23e46b388988daf 0x37042c24ac58cd6) (w 0x1a8412587ad01f2 0x1fe42af8b330f5e 0x19ac3d7c8f91032 0x358c4e78ac50686)) (q (w 0x3e2562c321134a 0x32f45624af3851a 0x16e432482f51b22 0x373c07d86010b2e) (w 0x2ec440689dd015e 0x11941cc86230dae 0x1064501837508d2 0xe643118ae106c2))) (q (q (w 0x280c1ba846908ca 0x2e3412586d2958b 0x188c570865d0a42 0xdd423484650732) (w 0x3ac0e946d38832 0xc4c18880a302e6 0xa341488bdf0056 0x3ac36980f881d7)) (q (w 0x19745c684a9096a 0x2b143248ae10c8a 0x2bc6e780fb0dae 0xe645d8862313ba) (w 0x280c1ba846908ca 0x176c2db8b4881d7 0x3ee3018ac10c0a 0x74e61482f51b21)))))) (q (q (q (q (q (w 0x17e431f8ba70cb9 0xc4607d85b70b5a 0x17fa25acd790c89 0x2bc0e983111b66) (w 0x1b4e50180eb181a 0x157c36bc66b11f1 0x1064125880d0b96 0x2b863358898958b)) (q (w 0x1e6a599c5f90c99 0x226419283230c3e 0x50c335885b11f2 0x95c15780f91a06) (w 0x192430b86251b22 0x10042028419101a 0x17fc57685b9168e 0x1b4c5998cf11646))) (q (q (w 0x2bc2f280eb01f6 0x3ae5c28a030c56 0x1b4e0ae873f10e1 0x193e6bc83450c9d) (w 0x74e5018c0d03a5 0x32b23cdc82b01d5 0x12c46d78a39050e 0x2c8c66785db0732)) (q (w 0x2bb422180fb0b5a 0x3ac3cd83751406 0x16b44934871815e 0xcf46308ae0924f) (w 0x29fc32e4b338642 0x1b6c5998d910bba 0x163c29f81f10e6a 0xe6c2b286d718da)))) (q (q (q (w 0x137c2d68daf124e 0x24bc4ee80af1b9e 0xdd453084b108ca 0x1ebc41b473581d6) (w 0x18042cb87af8cd6 0x197465e836104d6 0x373c3cd85dd110e 0x3ac25889dd015e)) (q (w 0x2222493c80d0832 0x1dc43d74b338042 0x364432e836106d2 0x165c2dc85f70bfa) (w 0x203420c8dcf0c8e 0x8dc32c86008f5f 0x86a5a0c2f51b22 0xa446c8802b067a))) (q (q (w 0x36425a4cc9904d2 0x3e40a18341067a 0x19742fd87711692 0x1ebc19086431682) (w 0x277431585e5124e 0x12c42328bdd125e 0xdd4438873514c2 0x2e1450180af01d6)) (q (w 0x16e415d865c8bf7 0x176c07d85ff0c7a 0xaee07580af08ca 0x14fc60581051665) (w 0x12043978a350f6a 0x1ebc3218b40820b 0x1df42e485d10cba 0x1b5c493855f020a))))) (q (q (q (q (w 0x141c20087f9008e 0x25f423284990962 0x280c33283eb09be 0x27740578dcf170a) (w 0x2a5442d88ad101a 0x23d43cd80eb0bf6 0x75a082c66b06ea 0x1b4c44c8ab1192a)) (q (w 0xbbc40c89a5139e 0x3644240865d06d2 0xacc36b863d0c86 0xaec28685ff055e) (w 0x3ec20083930836 0x277454a8105168e 0x280c5c283751b9e 0x1e6c07580af0cd6))) (q (q (w 0x27f2082c5fb07d6 0x62c36b84811ac6 0x12cc1cd8daf03a6 0xe644ed80650962) (w 0x2a542ed841d0802 0x277439a8b23199e 0x280c5c283751b9e 0x1e6c07584df015e)) (q (w 0x2be08285fb07d6 0x3ae057846d1709 0x192419e83210285 0x280c6c8862b1646) (w 0x8ec15b82b501f2 0x195c32986030bfe 0x2e142f280eb015e 0x19240e9865c820b)))) (q (q (q (w 0x180c15b8d911af2 0x3ac0828a0315fe 0x12e20a1cb85015e 0x192418882f70cb6) (w 0x19446c883990c8a 0x50c2ee85db0cb2 0x4145018aff1b7e 0x2e141ba80eb015e)) (q (w 0x2f245348ac4820b 0x17e439880f917c6 0x373c07d853f056a 0x36444ed8bd70736) (w 0x3ac2e885dd0bb6 0x41426f83750aca 0x280c57f86d713ba 0x2ff20a1cb85015e))) (q (q (w 0x276c5eb8c790a6a 0x1ec1cd897e83a7 0x27ac3d68d810b06 0x110a15dc7830efa) (w 0x173c1f584290166 0x2bc40e983930576 0x19742af824b05de 0x190c4068d9101f2)) (q (w 0xadc15a85970c7a 0x180c2ff8b23052e 0x106436b8aff0286 0xdd407580af1406) (w 0x26e2059c105170a 0x358c12585050fc6 0x3e463b807b01da 0x280c20c89dd0b5a))))))) (q (q (q (q (q (q (w 0xad41f48ae50886 0x2e342ff8297056e 0x195c2578895152a 0xdd4082882b0166) (w 0x2be05780eb170a 0x2ce057866b1179 0x2ef42e88b710e61 0x3ae2af83a316c2)) (q (w 0xe0c37f84510fad 0x5f428f849d0a9e 0x364416d8dc906aa 0x1e1c15a82af0e02) (w 0x91c12585d901f2 0x1dec3cc8a591a42 0x1dbc3b4871b0e8a 0x1794501862b0b06))) (q (q (w 0x157c05983f1170a 0x121c28f41058ae2 0x1e143c4866d1c22 0x73412682470bb2) (w 0x1da43a2877b1a42 0x2dba0a1c3f10ede 0x33e215dc48705a6 0x5f2177c24d048e)) (q (w 0x1d140bec35d1ba2 0x34843c187810d06 0xfa61f882bb05de 0x1d0c51a84a50c1d) (w 0x27dc690847d0efa 0x5bc0b6866d05de 0xe9c0a1892d07d2 0x15c4082837f073e)))) (q (q (q (w 0x157c0598b850bca 0x302c2528a7a820b 0x17243be8a350a26 0xdfe33588ee8287) (w 0x5f60b7824d02f9 0x146215dc16d0575 0x1c1423e851f0286 0x5f415d86790f4a)) (q (w 0x16142c18023073e 0x1eb43a2892b125a 0x1e0c3be87810d06 0x18f42dc81050b92) (w 0x176c30185ff0b2e 0x3ac6e78bd7080a 0xdd45c284df0abe 0xfc41bf8a030c56))) (q (q (w 0x10644ee86d70166 0x2f5c5ed40eb901a 0x3ac2d68b230bb6 0xdd45c28a03015e) (w 0x41633587d681d7 0x27720a1c0b3010a 0x1124059841913a6 0x27720bec0eb052e)) (q (w 0x331c40686d713da 0x11240598b851406 0x1c543bd86c486ff 0x2cc4ee83f1086e) (w 0xdfc2e884190892 0x280c20884fd1b9e 0x2e1426f837502fa 0x18f44d8437f81d6))))) (q (q (q (q (w 0x220c2e743e98cba 0x157c1f8824b086e 0x20344ee80b30832 0x11cc21086d7198e) (w 0x280c057817d06fe 0x3ac1ef8449170a 0xe8c440880c82fb 0x1b5c2408cc30736)) (q (w 0x13f46e7844909be 0x10444ee83f11406 0x2e141ba80eb0832 0x50c1bfc5650166) (w 0xabc6c8414382fa 0x16b4663820902f6 0x36420becb851406 0x17f415782b302f6))) (q (q (w 0x161220ecb851406 0x1ec0f884370daa 0x221c5358451851a 0x114622882908967) (w 0x9546908c3119c5 0xfc425984510486 0x18f420c855f13ba 0x10741f486010b2e)) (q (w 0x1b5c2b2817d101a 0x3e41bf84730842 0x112449783df0286 0x2e141ba80b301d6) (w 0x10da075c0af1406 0x1eb438d858519fe 0x157c690877d0f02 0x90c228414387e2)))) (q (q (q (w 0x50e1f8855f0286 0x15fa0bec6510c89 0x337c322437f8736 0x1242239cb0708a3) (w 0x12ce31184918e7a 0x24ac28f83a71c21 0x1d143d18583125a 0x1df43c086210f5a)) (q (w 0x1b5c2af85c914f6 0x3644406849905b6 0x16dc2dc85ad0732 0x18ac1ba8b850b2e) (w 0x141e20c83f11406 0x144e2c18b430a3d 0x14d621b89ff1649 0x132a2a7cd8d086d))) (q (q (w 0x27ec397851f032a 0xe8c3e587150e2e 0x157c28945fb87e2 0xfc40b586d70902) (w 0x20342cb84190746 0x280c5c28ac10c0a 0x120436b4513939e 0x2ec440684190bf6)) (q (w 0xad428984490822 0x24c04180f9020a 0x3ac1ba89cf13ba 0x1b5a289ca03170a) (w 0x203420c85970286 0x10443118bb10c8a 0x280c1ba80eb0892 0x141a0a1cb85056a)))))) (q (q (q (q (q (w 0x17442ee85db08ee 0x2b04302860319be 0x280c5c280eb015e 0x3e408282b50286) (w 0x27746e780930106 0x4162898b85139e 0x184a0a1c5b70c09 0x6ac4e845079782)) (q (w 0xbc6dd4513939e 0x2704120815702aa 0x208415c8347007a 0x151c57041578b72) (w 0x3b40758821020a 0x17ee5018b8503c6 0x2774328c3f10831 0x17ec35189cd0876))) (q (q (w 0x2bf22fdc1050746 0x17ec40646598aca 0x3ac50186590072 0x66c4ff843a8bf7) (w 0x2b8420c810907e2 0x15fc4e8839b13ba 0x2ab43268623068e 0x3b441081050bf6)) (q (w 0x3ac5c285b903c6 0x55c28943479406 0x2e1407589a5069a 0xd1e1a3819f1406) (w 0x36442ee82b70c01 0x2e14075864f0bf7 0x144c4d283471406 0x32f43118c808c9f)))) (q (q (q (w 0x2e446c8465b8bba 0x144c32785b70cb6 0x2e1407589a5069a 0x2ce2289c3471406) (w 0x1b5c2e8869f0abe 0x106432e83f11336 0x193e6c88d7906d2 0x16dc2d6865b101a)) (q (w 0xd1c0828a03170a 0x1b4e4ee89cf0a26 0x17ec25ac0eb0969 0xd1c5018b850da6) (w 0x10746b580f88bf7 0x17742ff8601052e 0x280c5c284b51b22 0x10762fd89dd068e))) (q (q (w 0x157c66f86ef1b9d 0x106425986d707e2 0x3ac05785dd197a 0x16dc2cb89dd020a) (w 0x2e1420e85ad101a 0x16b4406864f1406 0x4145018b85083a 0x27744e78513068e)) (q (w 0x2eac49682ee815f 0xe9c15d85c90b9e 0x257c2af877b0f5a 0x1a7c3508df51386) (w 0xfc456d816b0dae 0x144c08285e50832 0x165c05789dd139e 0x280c5c285ad101a))))) (q (q (q (q (w 0xd1e3358a1e8577 0x147c240857f1b9d 0x1b5c4ee895f0736 0x66434f89fb01d6) (w 0x144c08280af068e 0x19143118651139e 0xaec4ee8a0301d6 0x280c0758644815f)) (q (w 0xd1c4e1841881d7 0x2e1407585b7171a 0xdd428981051406 0x2bc29089dd139e) (w 0x3ac32980ae81d7 0x205446240af8166 0x28cc37686bf0aca 0x1ee414b82af10f6))) (q (q (w 0x17746408cc70fa2 0x16b45d880af1a9a 0xc8458386250cb2 0x8940ba40b39b0a) (w 0x44007800b0bb6 0x29846678b231a56 0x19642bd86250166 0x2eda059cb071762)) (q (w 0x5f42ff40eb8d0a 0x160c3d985c8820b 0x1eec6ea87ad0ef6 0x352447f8c8d0abe) (w 0x165c05785d10bba 0x35720bac1050b72 0xd0c1be8d470382 0x7ec4c381d70642)))) (q (q (q (w 0x1eec37687ad0b0a 0x165c0578b2f0d0a 0x157c005800f0022 0x6bc076417d991a) (w 0x1614308830306fa 0x1eec37687ad146a 0x185c0eb89870d0a 0x157c2cb80af0c92)) (q (w 0x440058775191a 0x179423c85b9001e 0x3ac0e18d5c8577 0xad400982bb0642) (w 0x2c47f877502fa 0x17940578011001e 0xa5c08285b908f2 0x3aa009c1750c06))) (q (q (w 0x5f60578321134a 0xaee3118d930731 0xa5c15d817d0c91 0x77c301826d056e) (w 0x4142db81750026 0x2ffc188417d88f2 0x180c56b8ce510d2 0x53c0cf80ea8577)) (q (w 0xc4409284d701ba 0xa5c2dc83210692 0x227a1a3c0af0c06 0x183c309855f059e) (w 0x54c0d081a316ba 0x11dc07380dd1442 0x28c441b40dd89ae 0x26945108b671012)))))))) (q (q (q (q (q (w 0x37408080df01ae 0x188c1cc844518ee 0x11e41a386490c2e 0x28d42db85b90086) (w 0x1ec4a886810f76 0x3e43de89e11b02 0xadc157817d0576 0xa5c0098c29020a)) (q (w 0x10e05781750c06 0x160c0fd855f1149 0x25cc41e40d78b0e 0x3764d28b5d01ae) (w 0x360403d84450736 0x1ef43d6868113c2 0x2bc07c87bb12a2 0xadc14b81050b2e))) (q (q (w 0x5d40098603055e 0x30a41888b3a81bf 0xb6430186c9055e 0x4c021800901be) (w 0x2d8a009c10502ea 0x1ec04d81ad00f2 0x3745b14043815e 0x10c72b81ad00f2)) (q (w 0x25443d6868101da 0xe6c24781e10f76 0x3ec4ed84b901f2 0x165c05786570d16) (w 0x17e417a82f703d2 0x11e42db85db0732 0x192419e85b90436 0x4c5c8823f0c4a)))) (q (q (q (w 0x2bc0754043820a 0xa5c5c687e300f3 0x1b2402186030cba 0xbd41908b910622) (w 0x16dc00986250c92 0x255a009c479020a 0x37603d8043815e 0x26da009c0b30025)) (q (w 0xd844d280df815e 0x416009846d01f7 0x11b44d284490ed5 0x36d45304175815e) (w 0x414190817511e2 0x20a440c41058026 0x2bc3424175815e 0xc843b5817482fb))) (q (q (w 0x298431186491a6e 0x269422480af03d6 0x1dac6ae41a188da 0x269422480af0342) (w 0x188c31941a188da 0x68e2348a61171a 0x4c08281a11afe 0x79c6698a60820b)) (q (w 0x2a82082c013020a 0xbd432441a1943e 0x1a9c5b242bb8c4a 0xc4622485590ec2) (w 0xd1e0808a9707cd 0xcf41a383110341 0x18cc32484a9068a 0x3b453082bb0346))))) (q (q (q (q (w 0x4140f481ed0c4a 0x4c23689a5015e 0x6862bd8dec820b 0x1924236832101f5) (w 0x3ee29081a10c66 0x20d20d1c0af06f1 0x3ec08242bb8a4e 0x2bc3b540138026)) (q (w 0x6dc34288dc81f7 0xd0c65e87f31026 0x191432485b70642 0x20847138d4d0bba) (w 0x22e47288b86820b 0x1eb451a84811062 0x1ee42af87bb1586 0x232464088c51176))) (q (q (w 0x353408286170c46 0x230c05788211c4e 0x22e2082c0b30026 0x382430b847708e6) (w 0x1eec51a86110c2a 0x22ec46482cf0abe 0x41444988c3118a 0x2ce05780b30026)) (q (w 0x6de2fa86850f1d 0x1632188c29f0cfd 0x160a1a3cb0307ae 0x28bc4d343498742) (w 0x2a6a1bac7bd01d6 0x2bc6ea43d7815e 0xf9a20cc9fb07cf 0x2bc4a8441d8f32)))) (q (q (w 0x12d60578794891f 0x6ac55744b9859e 0xea41548c388a27 0x26241be816902ca) (w 0x6ac28984cb0336 0x1ccc26543a98216 0x193e0578ac28bf7 0x3aa328c733091d)) (q (w 0x31746ea46d3853e 0x7340e885ce8dab 0x1bbe049819c8daf 0x147c0ce84330995) (w 0x1c0605789388867 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,1121528812863610958),(19,109412682498185),(28,1753174),(32,4888595568657767060404891605606545),(33,17594266599438),(55,72845898136035275971076235),(60,3758489632),(75,74961887142613322904313953),(82,932345739924816007),(87,129),(89,136905372663886),(91,544756790596415182150296567953),(100,708186330525489717430808944659),(104,1121523314298642585),(105,16617236416925606785221221818539524102),(106,916177787583101432530488442964),(107,108205575952294483059064879),(108,1589867983831236640),(110,78617229123606),(111,4026990624),(117,70372502667296),(118,136905372303390),(120,5302214686),(124,1425454),(125,53332488618016),(126,544757697290793403921059741836),(127,534854175943384603354314457224),(130,1121528812863414350),(144,74962256289190918019350625),(161,1121528812326690992),(165,8486470661086043586694),(171,616566985314505794458559389841),(175,13651113095330943262770),(185,1278107),(186,1441237649108434976),(189,1121526065158389941),(190,413),(203,1288047087694594070),(204,1288047087694594062),(205,1288047087694561294),(206,1288046537603203086),(208,1121531013564604623),(209,175925887434784),(212,15368724513),(214,10201727009),(218,34155844189827212159238173),(219,576522881690370096),(223,103916198355110),(227,62870636653080970997645448),(233,75264118800224598531629260),(234,94018043199622),(235,828762946549137542),(236,8523368657784717525126),(237,14905419600110310195234),(238,614087779472468488516239564897),(239,95117554827398),(240,99515601338502),(247,194621209362531),(254,2089335797133173826439968242941962),(256,10846928735012546469894),(257,10847144907794660253702),(258,10847144912192706764806),(260,1121523315976298665),(262,72846303851798961763590289),(265,69823362217046124644319377),(267,69823804979453883109982342),(268,1035923583082487942),(269,1035927981128999046),(270,1035927981531652230),(274,1121523315976560841),(281,109962371203209),(282,1049435481946030249),(284,594274089419844137426158207116),(287,128103306305670),(295,10994736874783114616842),(297,11678351531),(298,11544125578),(306,114363102273707),(308,130303940485286),(317,3288653839),(324,7637843855460718141578),(327,792729752825872427),(336,1080943078694838302),(341,2271877479334687806636249575604240),(349,53332555317277),(351,127008761110697),(353,14362787926),(358,891425031574052344718489354278),(360,15089945614031377539106),(362,16643981345),(364,12081062034),(366,203417369329699),(370,1819518574713471015),(373,126034796609696959604080660),(375,2271899778879121177433771616649222),(377,9150620989088540393569),(381,1121523863249158325),(392,38689795660247137419386912),(405,549957784193497929607120731413282958934050),(419,8560329705974331482318),(420,13208337187768711700553),(422,1277985),(442,38690090848689662831493152),(447,118761685942343),(450,32040297801453765893636102),(453,14794739153262386675778),(458,9150670554527931424966),(468,2096693378458565422175678352261156432077299284474627088409),(469,12027664488512367419398),(470,12027736546106405347334),(471,1121523315976626377),(473,19109680895795185690677187267669344262),(475,127008090284233),(479,1121523865060974745),(481,4722884455657577725994),(491,3355787290),(493,75264487744112170787610774),(494,118211392749703),(496,136903225057464),(498,109412029908202684592807978),(499,416),(500,616566986052605272327240253616),(508,116010826260627),(509,12175328513094859710474),(510,12175328519691929477130),(515,65289853522512868277403784),(519,122406174417886809864421391),(520,1085492868750647441),(524,347),(526,371),(537,57496048109911269118111202800784588822),(538,1504246261309063238),(539,1504246261309063182),(540,1504246261309030414),(541,1504245711217672206),(543,936859786455957582),(552,75264635318065312367788238),(569,75264635367604908268863694),(570,131955691233424),(572,16175112400),(580,12470404365078758055954),(581,114363102224523),(582,846853145309220565352855535686),(583,428),(584,8486475167988299972808),(593,931043344366741608341088698420),(595,1049465170840576134),(601,75264672211553459518423240),(602,30790016974870),(604,63225677144086),(610,1540279456911474758),(611,1540279456911474710),(612,1540279456911376406),(613,1540278906820018198),(620,972895727079022663),(630,136353804386393),(643,111833608276130740463616023),(644,103916131229862),(647,702591780318814231),(649,1288077324264357913),(650,100067437764751),(652,1558296054712647754),(653,1558296054712647706),(654,1558296054712582170),(655,1558295504352788506),(660,123314123386407213708361757),(661,136904768684089),(666,198094285300860488051325018126),(667,1558298803491717149),(668,10551974509359336448031),(669,12987052816778052313120),(670,828762948696719399),(671,12618090910408166268998),(672,57491443542417847953778846112267059206),(673,111230030769542853118722102),(674,12322888959833724805134),(675,10551929453568162258958),(676,4722722293080878473238),(679,24181431311140196295327758),(682,12987084341976316444752),(683,12987084341976316444704),(684,12987084341976316379168),(685,12987084341976047943712),(688,194620672491619),(689,194621209395299),(690,227),(691,1884387),(692,75264524642109967430238414),(703,118761685942470),(708,93700311349839728726179895),(712,38689869442725882091987023),(713,62126433886240),(720,96768768704678),(723,13282160193960348811304),(724,297137347494716231541116469282),(725,13282196226605859799080),(727,614092314309414180515849937036),(734,1080992019110232232),(735,1117020816129196200),(736,9150666051479267508390),(737,61479228978961233119319965065135325250),(747,32947139713123221101887532),(748,1639371844329504812),(753,10551947481161817915423),(765,1932092074401251350),(772,1085494518957547718),(773,15089887045795744907298),(783,33853944681719847509622818),(784,1675405039931916340),(788,136355885252788),(793,75264635367607107359219900),(807,63779392733266),(808,343),(812,136904701575337),(813,9187564026180326891665),(815,3539072),(822,14351864145614343323654),(823,8486466158039661658246),(824,14499438098204019736582),(825,111829881547431942942285874),(826,14315123789751604543522),(827,14942159955973048975366),(828,15089733908562725388294),(829,15089887040847405711394),(830,3449143),(831,38689795660247137419395104),(832,3514655),(833,3547451),(834,3383424),(835,74962293182703809685225672),(837,1085481871218172070),(838,3514641),(839,3186967),(840,118477903405421912725274630),(842,1360113478899441702),(843,3514649),(844,3186971),(845,534855084408654759800486330503),(846,3383583),(850,1121530462063755417),(851,3547423),(852,14499591230488700059682),(853,14647165183078376472610),(854,14794739135668052885538),(855,14499591248083033849922),(856,3187043),(857,3579082729847909646368),(858,3186983),(861,2150183021712667094620374800023562),(863,3383599),(864,69519949760650745286623279),(865,2028404384168196360188290884845583),(866,13355929156955451023407),(867,316946806048744545341571121166),(868,972895730972352647),(869,282280554095039643588122443794),(870,7600707147085568532502),(871,3187015),(872,3383607),(873,576522878468874272),(874,576524531696025650),(875,199018785882147),(877,3547447),(878,2434136757675242939008448914014232),(880,1445718706331508762),(881,1031424380426772503),(884,1558296054712647711),(885,80273610948638),(887,10551893420373029634070),(888,3088705),(889,1085497268072161425),(891,3547457),(892,118761685926023),(893,2028448957264014187361744988487686),(894,3219805),(895,14647165200672710262850),(896,4026925088),(897,14942313105852063088706),(898,15052993570294320398402),(899,3285353),(901,16616688715104353167133541411229655046),(902,3187019),(903,3318091),(904,31243321878943707634555287773012210295862385197087),(905,3383631),(908,4722848418062922276878),(909,3514703),(913,3187027),(915,3318099),(917,1121523315305160857),(918,1067478470241165512),(919,3449175),(921,3514711),(924,2434136767347830231678982132613144),(927,1292583126337929242),(930,3514715),(933,3318109),(934,247616118703174372530829410332),(936,1035908187906162790),(938,80273610948722),(940,38690090848694061414940704),(942,13023977838920633810992),(943,1080944184179867760),(945,13825064993),(949,576514084792041504),(950,9150666051479267893455),(954,80273610948714),(957,3416427),(959,8892375597952793968813),(966,868385),(968,111830102944390724457275474),(969,4722776353871411855374),(970,576491542320398358),(972,3416435),(975,10551929453568162258970),(979,64685206127272410331078795),(981,36574286124865180886564896),(982,3449191),(984,4722762847470307696671),(986,12618090910408166268950),(987,2892111),(989,3440768),(990,3473536),(991,282280554095039643588122443799),(992,737313),(994,4722848418613416288282),(997,100949254004974105169363023),(998,136903627759817),(1001,101167352111273),(1005,10469720097),(1009,10470228001),(1013,684627416971264024),(1014,4722911480553876947000),(1018,75264487744095128357609640),(1022,576514084792107040),(1027,16617195854583186365523331486006263823),(1038,4722830383870988599310),(1040,1121528812863414441),(1044,1441222253261094941),(1045,14564319433),(1059,130873009199294453656182826),(1060,28723388447),(1062,819735405792378934),(1064,74962293182703809349656776),(1065,14362001441),(1066,963869287847886934),(1068,80273610948698),(1070,80273610948704),(1072,2810167),(1074,2454431560583041301546289728946210),(1078,1121514516997619865),(1082,9187577558973267247304),(1084,1558296054712647709),(1086,1116992773615460380),(1087,136903694680245),(1090,72846340947973834312122568),(1092,13761568335255637671942),(1093,9187582063123053093072),(1095,1080977166776877137),(1108,1540348726412509251),(1115,1288082275288080416),(1127,797233352922775664),(1130,8412683683695116361863),(1151,1035926881885814886),(1170,13429720619804533293099),(1172,12322934001327489499206),(1175,125359158403281),(1176,113813011112078),(1177,2629919),(1178,1117019159009239136),(1179,126450683093025),(1180,70372771102752),(1181,1085463728604979342),(1182,1288079523354763286),(1183,1288165840923664406),(1184,131957033476281),(1185,38687692479194765440761870),(1186,3449209),(1187,38690090862208706440200224),(1188,1026940026482163865),(1189,1585320401054597151),(1190,123324084731801904668377138),(1191,126450682552347),(1192,3506304),(1193,65289927079803932852248712),(1194,576510782230224918),(1195,576478346570022926),(1196,576527279736946744),(1197,3088695),(1198,13872528070710125060121),(1200,576511335945879578),(1201,576514084523606048),(1202,62871558931738411075223692),(1203,1080943081916342302),(1204,2028448957264014187371642338213922),(1205,576527280542253112),(1206,3481959),(1207,4722884455657577693222),(1208,8486326530506415587462),(1210,544999334170386520),(1211,1080977166776803358),(1212,8486452642841458229398),(1213,1121528264047395029),(1215,8412692695292820635790),(1216,4722911480553876881456),(1217,1026937277300465809),(1218,11142297321521979711530),(1220,1441214006924009504),(1221,1080949679992873053),(1222,1630362445917470767),(1223,2482463),(1224,131951865233469),(1225,11806492730052850417711),(1226,11806618839090767265824),(1227,657601420891791393),(1228,8412683683694915035271),(1229,1288079523354763278),(1230,1288082825849069582),(1231,1121528813869990061),(1232,1360145914559586318),(1233,1360182748198977550),(1234,1179681),(1236,124523824041332732282142752),(1237,932354531118497878),(1238,1396182408629731366),(1239,931005869658613443843792371808),(1241,16443138194),(1242,11806492734449621663761),(1243,70372771168288),(1244,14508844018487257410519054),(1245,2629947),(1246,8523422700980246069390),(1247,1044962122311065775),(1248,1121523864993988761),(1250,55314591967526261657600136),(1251,3514721),(1252,2892097),(1253,1639371844329496620),(1254,3481935),(1257,32342123342444149682331662),(1258,2892123),(1259,116009685147786),(1260,3416379),(1261,114363102494918),(1263,1040449725382910154),(1264,3481903),(1265,2547999),(1266,247607957162471252242194317318),(1267,972895730905047175),(1268,4722830383871055749134),(1269,3547439),(1271,123324084731801904668377107),(1272,1040432131183337622),(1273,136351656443961),(1274,1121496924475826326),(1275,14315123807345938333762),(1276,824241204979908742),(1277,3416411),(1280,16644964481),(1282,8486497687635838484680),(1283,1040432130981970062),(1284,1012661248707141040212998701062),(1285,1035891143059628115),(1286,126450683011155),(1287,126454307012669),(1288,10469916733),(1289,13208413754460270542886),(1290,1288072926217846801),(1291,8855473083357954695207),(1292,63228831621150),(1293,6913024030),(1294,63228831621216),(1296,923333041904107668),(1297,118211795427475),(1298,9150670557827942449320),(1299,136355885293748),(1300,16711983288),(1301,66524144861216),(1302,132505715417264),(1303,3481969),(1306,3449203),(1307,113812742193290),(1308,833263249520951440),(1309,64987400504012844940984455),(1310,1035927975893524519),(1311,65289669010057027776749704),(1312,136351656902713),(1313,113812742193233),(1314,12214255649),(1315,571983612963129092403357810714),(1316,119310837670039),(1317,2028404384168011861222355525255174),(1318,8486497688185728516296),(1319,13208332681418425950255),(1320,1360145914492403726),(1321,136346555850807),(1322,936862532081139847),(1323,96218408665226),(1324,12322906976431257542726),(1325,4722636725238385344538),(1326,64986515114354248252702858),(1327,11806492698165737947153),(1328,1085492868750647503),(1329,8412683685340961161351),(1330,11806492734450561318944),(1331,26296202859679909463449626),(1332,3481963),(1333,103915594293390),(1334,576949579437753854169768378502),(1335,1414193508939915290),(1336,117269494108169190139822114),(1337,7674777880953391005831),(1338,1085481323139809415),(1339,12987016787981636993041),(1340,1288047087694618646),(1342,576519580202450991),(1343,1121528813870096557),(1344,132506722107441),(1345,8296332496021207130562548075782162),(1346,108208048306936699987705926),(1347,131953073455153),(1348,101167351906355),(1349,8486470663288824971398),(1350,936862535235461255),(1351,8412692696942356586638),(1352,114363102093451),(1353,118211594215559),(1354,1026942225639629000),(1356,74962293209726508034818248),(1357,70372099964954),(1358,100616455241779),(1359,136351858401432),(1360,576478346570055702),(1361,1504253408134668358),(1362,1914089222441615402),(1363,1914056233065988110),(1364,262466865186225991416331452422),(1365,932353984919879819),(1367,10551929440923711389721),(1368,828762948898070675),(1369,931027632500442595834974175257),(1370,846849518089030855946956030024),(1371,16617114724944771795730637837180223498),(1372,684613671464960032),(1373,2028466290842674116885172300431366),(1374,1080977169931051089),(1375,916185041101089603360561643547),(1376,1121528813870252208),(1379,8855486620552029077654),(1380,316941969902793790644325449754),(1381,53330005327897),(1382,100952906816085069752877070),(1383,576491541783379985),(1384,13577312604388730871887),(1385,1085494518957400233),(1386,6752256010987332444249),(1387,1035925232752582790),(1388,1040449725516931207),(1389,1288115257482665998),(1390,70372771053594),(1391,15089733908563597942790),(1393,14508844018487257410486286),(1394,114363102478471),(1395,932356186828890247),(1396,1950088878576943126),(1397,8486475169637500305608),(1398,8486466158589753508040),(1399,13577312604388260962351),(1401,96768433111086),(1402,132506990485703),(1403,544988887132012576),(1404,13208413754460270772294),(1405,544988887400448032),(1407,1121528812259319953),(1408,1121523315976364201),(1410,1040455772629557383),(1411,1121530463808970968),(1412,11585037213480861949983),(1413,576487143736950822),(1414,38689205310399632579493919),(1415,1080992019110232231),(1416,1558296054712582175),(1417,74961333870937287085834423),(1418,500915750973232424705161973518060919259202),(1419,14315123789751940145186),(1420,11437373169657520209951),(1421,114363101437967),(1422,73752592536779443454320793),(1423,100949475365906288218857546),(1424,1040450275608510671),(1425,1121528814205984976),(1426,10551893412126692425745),(1427,11806425144171730042905),(1428,123616539322239865447612450),(1429,4722803382066446860314),(1430,72846488431799447536992288),(1432,1121528813870252237),(1434,436899197539975197),(1435,544997681010171936),(1438,1441222253059768345),(1439,117112015798416),(1442,576523978249003034),(1445,118207567044679),(1446,1026919682631098536),(1447,132506990485680),(1448,100953275899579284265820174),(1450,21270102386405180730532719012201644064),(1451,101167351095319),(1452,1666466560019808338),(1453,100059182391339),(1454,1288108665379086368),(1455,2271889873848535090615370251567138),(1458,1288115257482666006),(1459,10552186154348875866134),(1460,1441205211099496473),(1461,2068998919981883390543564107759622),(1462,10552465377525772836886),(1465,4722848418613416312911),(1466,14905419600110645796898),(1467,901329760518984575619112189995),(1468,819754099772031030),(1469,316946806048821128527683649568),(1470,4722875442959758254112),(1471,1085463729074946190),(1472,34458149440711615975153682),(1473,7627077366491404415415201427030088),(1476,828760198038306870),(1477,122105197364106410166902818),(1478,125359158263965),(1479,972895730301067417),(1481,8892393620597372199057),(1482,1932092624492609558),(1483,132502963167313),(1484,11142315362309238030383),(1485,932356186829086859),(1486,96768164479022),(1487,1002761658545695085601533558850),(1488,7933036814229268979851),(1489,222108463186019),(1490,968389381894381703),(1492,62871706699349633019265160),(1493,1630361895557636173),(1494,12765628834200420605963),(1495,8855486620551492485288),(1496,1121528813870317781),(1497,127008761258150),(1498,1040450275608289415),(1500,6040182827),(1501,69519876230419213707763783),(1502,103367400792108542938767439),(1503,14430118089),(1504,118761684885527),(1505,1035927981128999055),(1506,1666395641519685651),(1507,53199119357155448965939336),(1508,8560329705972183711912),(1509,100616455241874),(1510,136901546647641),(1511,136905572950073),(1512,262471398731836522570574807046),(1513,12618090908207934595091),(1514,9187564032779745624237),(1515,1121521666105204940),(1516,262466865186225991416331493382),(1518,1121521666105114777),(1519,8597218666330316988586),(1520,75264155639668449299849369),(1521,136904768413877),(1522,70126220951324129169359015),(1523,7674638247921580048399),(1524,911193692718559914615343013959),(1525,886434589258986293865833160751),(1526,1121523865061089449),(1527,1121523315305275561),(1528,65288746528717261354746001),(1529,10551893412126692392977),(1530,1044962122311327951),(1531,1044962122311000233),(1532,66496823744058005491163275),(1533,123314123386405014953541657),(1536,1103483625746530456),(1537,12618469225971206258775),(1538,932341891634348177),(1539,316941969755170280864213106705),(1541,112443752355270242096283730),(1543,136354006221005),(1544,10551947485560401297439),(1545,1117020815256895700),(1546,1040432681274703918),(1547,8117414157133615882380),(1548,1040432123062132782),(1549,12987016787981905813536),(1550,9187564043226314367183),(1551,1630361895557480459),(1552,14564352146),(1553,96722588789161495926112288),(1554,1040449725315375251),(1555,1049465169229701254),(1557,1121515066753458342),(1558,977399328853983289),(1559,7933036814230610911367),(1561,1121523865061097589),(1562,972895730300936330),(1563,1117025214175502509),(1564,1582191371073917348503010435743750),(1565,96218677100583),(1566,98416425255046),(1567,71947061667895795938931637699494535182),(1568,1040432681274695830),(1569,788210208669253766),(1570,83569394008097),(1571,53330340937759),(1572,968391031765778567),(1573,1085482423053713424),(1574,941366128016760879),(1575,1630427866859126826),(1576,1040455773166624934),(1577,1040449175492542598),(1578,1044953873154768926),(1579,936862535235281035),(1580,13651113095329869389879),(1581,15369437304),(1583,968375087236817043),(1584,1396179110161997862),(1585,125908511481958),(1586,8486326528305781686415),(1587,127008760782983),(1588,1121528813870399654),(1589,8855256889684113629238),(1591,13355960682703672369199),(1592,124524082295749764014538784),(1593,12322785372643577421855),(1594,108208048433055081740124230),(1596,1035947225669755014),(1597,1121528814205796553),(1598,113259361722383),(1599,106390194929469433955590176),(1601,1288047087694618638),(1602,111230326070596805665177648),(1603,12617969311018801094687),(1604,7674638245172531699743),(1605,12322934001327489499150),(1606,98967590600818),(1607,8412526042313250930856),(1608,1012654900665982928595003195398),(1609,98967590600734),(1611,8523413693231168536710),(1612,12416573609),(1613,100617193644201),(1614,1116976276981891161),(1615,117657945956491),(1616,132505111232685),(1617,7674755370649083854926),(1618,10589007612393806233632),(1619,8486321992267675230262),(1620,1040457423172321486),(1621,788210208870621214),(1623,96768768532615),(1624,1085466478122491934),(1625,11142090152090762821673),(1626,1035941169831927838),(1627,932325396946477086),(1628,13577348635934797389871),(1629,126454307012635),(1630,1099008064873668765),(1631,1085466478122246174),(1632,65289410570967669760229521),(1634,12064621012759039246370),(1635,1121528814205984944),(1636,1085497814405152882),(1637,1896078671618916402),(1638,53332488683545),(1639,1121528813870252205),(1640,824254949143756935),(1642,8892141388778985103474),(1643,411078048925822023393198867443441444667426),(1644,684613670324084766),(1645,16443400371),(1646,64986515114354246910296094),(1647,8597218685024632193230),(1648,83570534850647),(1649,96768768655499),(1650,101167352152230),(1651,71947061667895796197190565478015320078),(1652,69521130766659259036942470),(1653,136904567341208),(1654,8855364996965891448886),(1655,614088687900872197106937569428),(1656,1121528814205788361),(1657,2891904),(1658,13208386729564038815782),(1659,128106460790951),(1661,15906463915),(1662,13208337187767973437478),(1664,8486470661086043488339),(1665,8486331036855224877224),(1666,16175112368),(1667,933921),(1668,614091105974070521880817033383),(1670,96768768565387),(1671,2028374673607142817089751238328326),(1672,927820695659610193),(1673,932341339932188702),(1674,6789226069126523469958),(1675,2351232),(1676,1117019159076413545),(1677,8412526041763293757582),(1678,576477796478664718),(1679,1540348726748053526),(1680,13355924648408021327914),(1681,7600851288121161212048),(1682,62871780364736984255660168),(1683,968375087236792473),(1684,13651113095330339184727),(1685,124806650757288),(1686,1026919682631073959),(1687,13872496542763753201720),(1688,1012654900665982928595003260938),(1689,1085463728873414798),(1690,62871780292669494613074056),(1692,101167351849095),(1693,968374535332282392),(1694,70372771168304),(1695,36558171682005433899783182154179158156),(1696,1040432681274720431),(1697,74962256293718160435437736),(1698,1396179110161997846),(1699,810742502202212376),(1700,98967590600810),(1701,36558171682014199202284711022618157201),(1702,927840490828922958),(1703,8486430115490425069607),(1704,828762948898177171),(1705,10469236763),(1706,576519579531337754),(1707,75264524642109965081100456),(1708,113256879095883),(1709,1040455772025577647),(1710,98967590600800),(1711,4722884447410435317786),(1712,792729753228730503),(1714,34759827299621232085032989),(1718,13651108582381641228307),(1719,15827824379233628250182),(1720,3367548648892260790728930442054176270729756678),(1721,12765664862997775466522),(1722,11806492730052850343968),(1723,1396146123604934675),(1725,927794302950825999),(1726,1932161894329286678),(1727,16711983320),(1728,11142869348493644128270),(1729,6936696433977169379421),(1730,1121528813870317752),(1731,10470162465),(1732,132502694854686),(1733,963870381855465495),(1735,511805949951477854229682835761996606349346),(1738,828762947891437703),(1739,1040432681274515591),(1740,747804643539490373091471999016),(1741,10847144907794660253719),(1744,411078048925814595148352666896638757109794),(1745,2069053383298060412922936460328966),(1746,896302744545095595916033155121),(1747,1914089222441812010),(1748,932341891634380939),(1749,8523413693231168536719),(1750,14351864145615215878150),(1751,1121530463808970936),(1752,66498483964537087903039633),(1755,117570471175457090184601610),(1756,584374197137547170308611612812),(1758,18777373921608059924081185396179214370),(1761,487301631484064890391735115939970007236679),(1764,112443752355270242096021554),(1765,10884029392041627942946),(1766,9187577559522083152025),(1769,224307486441571),(1770,3408000),(1771,70372771119130),(1772,1414189110893363247),(1774,132506722214096),(1776,1040432681274704047),(1777,55617266144289887205113992),(1778,2028404384168011861222356397809670),(1779,3948013085180605751313),(1783,503637843795665278203456558679590902759458),(1785,65288783476248604570755222),(1790,13872496536165609562167),(1791,13208332681419566997542),(1792,1117005969499996217),(1793,9150404814659709632569),(1796,13651108582384393183287),(1797,27203930336646697224339496),(1798,7674566190327541407759),(1800,14942272563556993163270),(1803,1026919682966642856),(1804,108203104088588605979025455),(1807,131948911910955),(1808,1414163271698866205),(1809,10201341985),(1810,98967590600794),(1811,136903694672053),(1814,927820695726727249),(1815,10552618535647231336462),(1816,1103508916796055759),(1817,1040450275608486038),(1818,113254932406299),(1820,69823878775441777262977166),(1821,8892371093253386789040),(1822,7600743167640612773912),(1823,1035937327380496551),(1826,684610372191936536),(1827,1040455771018895529),(1828,8855401009271242760281),(1830,11585361481452877111327),(1831,1277979),(1834,100949475365906288218857486),(1836,1360149213027319846),(1838,131948912320545),(1840,116010759012502),(1841,945838393240854617)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2387273 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x180a38ac9cd0f79 0x2a943de471788da 0xec09389c48e63 0x1cd6340848e8077) (w 0xa40a7473d832e 0x1da637689888e87 0x3122d8c5b10c09 0x6123b7c07308de)) (q (w 0x2bc3fe477181e6 0xbee17a82fa8efb 0x1e060f281e90579 0x1e0e3228c010c99) (w 0x26da3c4ca690f79 0x2f0c146479b86c2 0x25b43de47af8522 0x2bc4f447b38b0a))) (q (q (w 0x203623085588f73 0x156a40ac6690da5 0x8ac5af486988a6 0xc0e18182cc90e3) (w 0x17fc14b8597128d 0x1454222487b8c06 0x1cc61f887308a2b 0x197a440cd170331)) (q (w 0xfc428f4883815e 0x224c4508481110f 0x18c462c4895912e 0x1b6c08c8c871a8a) (w 0x1d0451a872f0e8e 0x2bc4ca46318902 0x126c02686fa8e83 0x2cac43c8b11019e)))) (q (q (q (w 0x1a040cc80190e8a 0xf440ad8aa112a2 0x292a24dc76b0ffa 0xd740258019048e) (w 0x25443408aa10332 0x1c123a3cdd513b2 0x14d243cc4e109ca 0x2bc4b145358106)) (q (w 0x249e1b3870091bb 0x2e544a841b98372 0x2bc3dd492b8746 0x97c1738a4a925b) (w 0x32409e8229002e 0x5e0cd813f06fa 0x32622d845f13ed 0x110c22283d91529))) (q (q (w 0x4fe0d988f6827b 0x231c55e83f10a69 0x20a2114c7df1232 0xa5c07542e7834a) (w 0x5e00b83788fbf 0x1d7a4a3c4df1509 0x18423afc12d025e 0x1e242e7441d883a)) (q (w 0x13246c588348b9f 0x1f6c3a047898a7e 0x210c68385468e83 0x5ac47447db914a) (w 0x25ce574865e92bf 0x29f24bec0af0b9d 0x1343364987815e 0x78c2ee8a24932b))))) (q (q (q (q (w 0x26c61678a9a934f 0x43426488611a89 0x270e0578b0a90c3 0x2c2a4e2cacf0fc1) (w 0x236a4e7c91b0496 0x345c4cd49d1937a 0xd946f2819893bb 0x1a9c08a8323064a)) (q (w 0x197c4ab80eb1272 0xd8c33a49e9815e 0x27b60ca8db706b6 0x2a843ca8dad14e1) (w 0x197c34189e513da 0x22404789e5815e 0xdf44f48365064a 0x2bc34286ed06f6))) (q (q (w 0xc241a7837893db 0x27f60578221044e 0x25524ffc4171751 0x7146604a038212) (w 0x2de05c80b6943f 0x22e205cc0930875 0x232446288c30ce6 0x6ac41b48b99176)) (q (w 0x24aa512ce230ff2 0x2bc2a4492b815e 0x287650e88f29463 0x28ce5eb8bdd0265) (w 0x23ac0afc15f11cd 0x29c672488f69497 0x292a53dcb95091d 0x1daa525c6130902)))) (q (q (q (w 0x12ac24a4a7d8a4e 0x2a566108649150b 0x23c254bc1011541 0x344447b41a98352) (w 0x2ec4d24aa5957a 0x15946284aad833e 0x2b1655088369587 0x210c41e8a1b0839)) (q (w 0xf1e26883c6883b 0xf1c03484230881 0x1c519838d07fe 0x28a41a18cea878f) (w 0x23d41f8854e9437 0x2bc14f85f49467 0x2ba61e985a895c3 0x36142588a2d0a19))) (q (q (w 0x134463c44b19b5e 0x323c10385a0945b 0x111c20b8444840f 0x2bc60ac8184882f) (w 0x2a321e3c09b078d 0x375a546c2191c7e 0x111257ecaa116ae 0x2b3c3eb4b038142)) (q (w 0x2cce0578d3c965f 0x155a59cc4e711f1 0x16e43024b3b89ce 0x82c19f83149683) (w 0x2f5c0094315824e 0x82c5464b438856 0x2ac619d8ab0968f 0x8325a4c6691ae9)))))) (q (q (q (q (q (w 0x199c406420d8572 0x21a63338868901b 0x235204bc663012d 0x199c63848d5871a) (w 0x26d633289b496a7 0x2dea23cc4791531 0x198c0ee4a998cce 0x28161c78a0483bb)) (q (w 0x135a35dc1cd0d75 0x15bc43840e981d2 0x19fe334867e90e3 0x1024c0c6611301) (w 0x7140ab4041871e 0xfa62ed83e882af 0x34a5abc6691845 0x7146a540d38706))) (q (q (w 0x1e2625d878896bf 0x1d621d9c3830765 0x73417747598cd6 0x97612e892485df) (w 0x12ca188c6690621 0x341e344b38c7a 0x1996332887a878f 0x28b21bdc0af06f5)) (q (w 0x18ac04b46698062 0xe461c888d4812f 0x7723f6c6610fd9 0x38407441dd8c56) (w 0x3a619e87f481c3 0x102333c66716f9 0x4ac1ed404188e2 0x1fd6194882c87b7)))) (q (q (q (w 0xeec0038e391869 0x21ee10b8c5118ce 0x1cb6498872d0885 0x360a46ac10b0fed) (w 0x249628f851902b2 0x237c6ac816b0a69 0x28743d945358856 0x1f5a3d9c8f311f2)) (q (w 0x292c50645358a6a 0x22f2498c6d50f32 0x4b40ef4a0d916e 0x24dc479412d825e) (w 0x1fdc0848896945b 0x5cc02b818c9497 0x38d4418405782ee 0x221e0b5888682e7))) (q (q (w 0x237c44c8a030ff1 0x2f5c5f64b61906e 0x2dbe02e817696c7 0x20dc45e853511e9) (w 0x2dc603084028a6b 0x2a6004800d0151 0x6c60d884550ed5 0xd3209fc13f1081)) (q (w 0x26ba5bdc19f0312 0x280447b88fb126a 0x1fd63fa8844935f 0x280645183291241) (w 0x20dc46f8a331179 0x210415487c69467 0x2e16652819896fb 0x20da5c3c94912a5))))) (q (q (q (q (w 0x24c4634b919af6 0x2bc6794b959082 0x1545b7818a974f 0x15e02b81869753) (w 0x1312432c86510e1 0xa743ea4bb78746 0xb44199837c9787 0x1ce4381870503b6)) (q (w 0x2fb605789b097b7 0x159c30a82c113e1 0x46441e45678aba 0x24bc4424bfd913e) (w 0x4343ff4885895e 0x2ffe5db84c7113e 0x26925a0c2b31681 0x96435d4c01855a))) (q (q (w 0x30261ad8359009e 0x30363f383371089 0xa641228365108d 0xab41588c929847) (w 0x27401b8bc69853 0x317632887b49863 0x20d2445c88b0cb9 0x2472633c83f13a6)) (q (w 0x2dca532c8a114ca 0x2bc6af4b73815e 0x31c605787bc98db 0x2be263bc3f1086d) (w 0xbdc0a74c818abe 0xd9c4094c8f82aa 0x32961258adc992b 0x1fda1c5c4050715)))) (q (q (q (w 0x5ac44b4cad864e 0x23b44ae87f69983 0x2802466c0af119a 0x257605783791692) (w 0x23a448c86731225 0x17ca46cc8d9123e 0x1ec4f44cc3853e 0x7c41468295052e)) (q (w 0x2c24187824301f2 0x1a844ec867d06be 0x206c4088b650d3e 0x20246a988171016) (w 0x1a7e41182cf103e 0x277c222806103b1 0x370c2c141d98d92 0x1b261a18d968d43))) (q (q (w 0x126e29380af0935 0x1c12669c1bb11f5 0x1a5433a4cf3879a 0x1a561918325162e) (w 0x161267cc1131aed 0x2b0267fc22d0446 0x50a210ccc70842 0x22820a1c39914c2)) (q (w 0x139c4b14ca7994e 0x226453388369a17 0x10ee38d843a9a23 0x355a38ac0af0e29) (w 0x345e6348cc7045e 0x342a69bc3431b29 0x34241494d0b815e 0x34f60b5851e9a13))))))) (q (q (q (q (q (q (w 0x357e1f58d4b8902 0x358e265839b088d 0x28226b3c081187d 0xa746b34a09810e) (w 0x236c28988049acf 0x34a44684d699086 0x15cc2b688e11212 0x24c64988dd491a3)) (q (w 0x20f441a8673107d 0x25444b18d7c9a53 0x260449b89349ad7 0xb54057829f036e) (w 0x1c0524937827e 0x359e6b3865e814b 0xf8432484b70731 0x105c50d8bdd02a6))) (q (q (w 0x2941a18127151a 0xcc10582150056 0x144a012cd37004a 0x2cf458b88411b5a) (w 0x200c459890510d6 0x1a0437b829f02a7 0x2bc247865f01d6 0x2aba1f0c0f9002a)) (q (w 0xd9433a88371b5a 0x23dc59e83330b26 0x22b4477885b0ff2 0x30fa289c015015e) (w 0x1f9c3828aa11412 0x2d4c3fd87e90fe2 0x13842728a7109d2 0x29ca456c6850cbe)))) (q (q (q (w 0x22ce05789630892 0x1fc43f38adf10f1 0x22b45a987fb0fd2 0x1fa63428a7109d2) (w 0xdb43f48d391165 0x3e401c8015015e 0x24e23f4c025014a 0x197c37b859302a6)) (q (w 0x541f085130fd2 0x123c34080250072 0x197c37b80a501f2 0xc841f04153815e) (w 0x294012803902a6 0xf862b28b0482a7 0x2952289c00919a1 0x2a345e547e98052))) (q (q (w 0x29400483e10682 0x2d1c18e47f18fd2 0x2941f087e90fe2 0x156c19080d887c3) (w 0x23c45148d05144a 0x279c26f8bd70a0a 0xf842328449015e 0x13a456787c281b3)) (q (w 0x2bc5978ba70ab6 0xe41f0846d0892 0x9451280a501f2 0x137c08247e981b2) (w 0x17dc32347f18856 0xd845c681a10cba 0x31340dc89391032 0x258c234846d0fae))))) (q (q (q (q (w 0x28943f483210fe2 0x2940128ceb01f2 0x2bc1f0844901b2 0x6e609783dc81b3) (w 0x279a06cc0d902a6 0x36451280250a0a 0x260c4ff8c2e804b 0xdc04f83bd1332)) (q (w 0x49c624819f0352 0x54e19d8de281b3 0x3dc0a784af016d 0x1c413580bd1306) (w 0xed428540b7978e 0x2fc401a80f7076b 0x2dc005820b0076 0x3641a681a902a6))) (q (q (w 0x67c4d2809f006e 0xe5205bc127004a 0x10940c440d994c2 0x2a62105c07504ea) (w 0x2dc5124395853e 0x1b42458068816f 0x1a604d8a9107fe 0x2bda036c2a901d5)) (q (w 0x17021eec29f06ea 0x1fb211ec58f047a 0x49c28943e189ce 0x142e15487dc884b) (w 0x17de6968d2b18d1 0x2fd462885fd0a29 0x105c1cc45158776 0x1fa6631887a8fbb)))) (q (q (q (w 0x1f761dd8c630fb9 0x207a3f8c9d50a31 0x29fc5ef45378a6e 0x348443347fb84ce) (w 0xa22456c1cd03a2 0x22f2144cc510776 0xa423e2c8f50f8a 0x34345d4818b00b2)) (q (w 0x1d742ac48b3801a 0x65c03f8dac8ebb 0x6bc03649d58336 0x2cf46f2406d815e) (w 0xf4c2258864835f 0x258c174825f094a 0x2ae4075896b12b2 0x2bc45a886f136e))) (q (q (w 0x201427b83370382 0x2bfc664871690cb 0x2bc501884293ff 0x282640288eb0382) (w 0x16b46678be31919 0x1eec4a28ab31246 0x159432f8ad30dee 0x27fa52ac1c1015e)) (q (w 0xf1a4ffcaff19aa 0xc743aa8a9104a6 0x27fc0f4833d1aa2 0x2bfc01281050432) (w 0x25143768ab31246 0x11b452a87bb0d0a 0x10ac0e080af1216 0x117430587048433)))))) (q (q (q (q (q (w 0xccc19785230a4a 0x1b4c2c987fd12c6 0x22d44378219123e 0x704057888d1212) (w 0xd945ed421991d6 0x1a1419786ed16a6 0x21bc14f86d30b26 0x2bc4468909116a)) (q (w 0x13dc27a84f10382 0xf1e37b888284a7 0x248c1298105123d 0x86426f8ce109ee) (w 0x282445288050856 0x148426f8632820b 0x10443b589630c46 0xa5c1b08ca10892))) (q (q (w 0xd041be8b69191a 0x7044858321067a 0x86605786850dda 0x864646899f1a05) (w 0x23242f288651246 0x201450488a5020a 0x16ac13c8cfc8c67 0x2d8c3b9873111b6)) (q (w 0x181c1f486af0ba2 0x1484291844f122a 0x1ff44b18ad30822 0x137c2b2891b0c46) (w 0x22d42dc88210c8e 0x1eec3d6890b1212 0x2bc4a889c718fe 0xa6c14b89230bca)))) (q (q (q (w 0x1b1448d43e9911a 0xfa431982db0c3e 0x1ef4534886f06c2 0x179443289230432) (w 0x7044a889c718fe 0x229408288c9015e 0xa5c40288eb1412 0x866446829b0532)) (q (w 0x1ff44b18523173d 0xcbc5ba867b17f6 0xa6414d821906f2 0x1bb448488b510de) (w 0x25444e38c7f0d0a 0x23ac40281c1111a 0x86605781051192 0x258c291844f0e09))) (q (q (w 0x271c63f8bfb0ffa 0xd9449c43e992a2 0x16ae057888d0532 0x19ec197821906f9) (w 0xfa434286ed10de 0x2bc2d588b51212 0x70408288c911d6 0xccc0754219900a)) (q (w 0x338412945b98536 0x16e410c891f0cce 0x2bc44681051192 0x2c2082c8050382) (w 0x258c09d8bfb082a 0x2c64a8868d0ed6 0x1c0c3fe852311d5 0x2c422d845f17f6))))) (q (q (q (q (w 0xcbc2d5867b03b6 0x242445a886f159e 0x1f8414e81c1015e 0x13dc60340b1911a) (w 0x201209dc1c1066e 0x2712058c1050162 0x41405883330382 0x2c6057888d100a)) (q (w 0x6f4082c0af159d 0x2c605888f8837b 0x2c2411183070f7d 0x2234484891b139e) (w 0x8660578d0712aa 0xb8c6ea89d906ca 0x341c14f86d30b26 0x147a129c88d015e))) (q (q (w 0x23aa20acaa1019e 0x59420a425384a6 0x23ac20ac9510e8a 0x11b422183eb0c67) (w 0x2bc6838253123e 0x27dc29288ea8d1b 0x1b4e47c8909116a 0x13cc3dfc0131245)) (q (w 0x1284346866d0da6 0x23e42ac896309be 0x247c2158951138e 0x30fc046808704a6) (w 0x21bc683865f116a 0x1a3644680af1212 0xef419480971149 0x4dc46d84fb0776)))) (q (q (q (w 0x1efa27dc0b111f2 0x118c1c484fb1676 0x23e426f83d10a96 0x25444e3891f1a0e) (w 0x8621c4c42b015e 0x2764399848d0b56 0x3ac49c82e31baa 0x86668380af12a2)) (q (w 0x7f42b182630b99 0x24542c3858304fa 0xf4c10c88db0776 0x155c2068463070e) (w 0x1c7c39b87250712 0x103c33680050eca 0x25444e380ad11f2 0x1ef453487bb0f5a))) (q (q (w 0xe6c22183eb0856 0x94c48f846d088a 0x21c075893905c6 0x197c45a8c3f011a) (w 0x2bc484886f1a0e 0x341c319868d111a 0x11b422183eb015e 0x100210cc253123e)) (q (w 0x7142ed80c100d6 0x23e429388230c06 0x2c44058846d0886 0xfac10c829711d6) (w 0x2bc4a887450886 0x866129891f08da 0x2544340899d11f1 0x23ac057821900f6)))))))) (q (q (q (q (q (q (q (w 0x90407b8c128433 0x1c4646803b067e 0xdc01580c502a6 0x34fa015c0b1038a) (w 0xac061403b838a 0x71407981490eaa 0x12641cc402b8162 0x5345ba803f0e06)) (q (w 0xd8462383210662 0xec035802b030e 0x2f7446d89230fb6 0x4044858b5f1292) (w 0x22d461f82970a92 0x564484886f0cbe 0x1a0444680930332 0x112c22480b1038a))) (q (q (w 0x8644648963089e 0x271c47c85570a42 0xae68380af12a2 0x5440c383210f35) (w 0x1c40208c8c8077 0x30c0628399005a 0x71448580370ede 0x32342ef84288083)) (q (w 0x18401f803d0732 0x1d5403580c1018a 0x3cc07b80f50082 0x1124290802b0076) (w 0x23e448589630aae 0x4044e38253123e 0x22d461f82970a92 0x564484886f0cbe)))) (q (q (q (w 0x86446480930332 0x25443408d07111a 0xae05881c5015e 0x3234105818100dd) (w 0x18401f803d0732 0x1ac06080c500be 0x3d420880410eaa 0x71448580f301ee)) (q (w 0x287c5c6803a8083 0x71401584df0082 0x94c48f80b11216 0x30fc14b85490202) (w 0x2424437865f116a 0x2324049819902b2 0x1a04683888d0432 0x23aa015c0af12a2))) (q (q (w 0x664015882302ba 0x1a0410c88c90126 0x341c057888d12a2 0x22d44378d668057) (w 0x1f8468380af1212 0xae421888d0056 0x28aa01dc4f70eb1 0x21bc2cc83291b1e)) (q (w 0x2bc34287a91212 0x21bc1b68d8e8083 0x255c421405f9212 0x2294093880480df) (w 0x128a058c329066e 0x97c1b186750456 0x1eec51589b7128a 0x1e74057890910de))))) (q (q (q (q (w 0x5761a282fe829b 0x60603d81991085 0x29845c686270cb9 0x65c421418788d2) (w 0x26d436580cd0417 0x24244528be31246 0x3d40ae42198fc2 0xc9c49188050c4a)) (q (w 0x17e410c415d8652 0xabc646815d056a 0x866160802b0566 0x18944918b390c69) (w 0x349c17f88db0c2e 0x1972120c59701ea 0x248c31285b7171a 0x242c1208805066e))) (q (q (w 0x5760ae88a50642 0x61c4648b251085 0x3ac10c815d0bfe 0x1f8464683651422) (w 0xa5c15a82af0566 0x2544340802b1216 0x25141b0865f0dee 0x57616f82c10f76)) (q (w 0xb0408083051711 0x82e10581878642 0x236a10cc9510d02 0x2cc48a8cdf0f96) (w 0x16b40d0863d0966 0x23ac10c86371246 0x112448d865d0c2e 0x2d3c3018597171a)))) (q (q (q (w 0x254438d890b0c02 0x201210cc7bb128a 0xa9407b867b17f6 0x23e43f0818b0ab6) (w 0x11242368d0d00b2 0x1cb4148844304aa 0x1cc41f788c90302 0x22d4437865711d6)) (q (w 0x1744015890b1212 0x1a041f5891b0bba 0x246c2e68951138e 0xd9450882190ba2) (w 0x2b741b082df02ba 0x1663de8a691536 0x1a0402c820b01d5 0x7ba02cca9b12a2))) (q (q (w 0x172c6b0821b0afa 0xac2e885dd04d2 0x78c11a415d9236 0x166057805883df) (w 0x2a6c07581871541 0xa5c4218187815e 0x86668c85f48417 0x242445a84f716a9)) (q (w 0x95411981c6846b 0x11142458d690762 0x29dc4b187e10892 0xa4c342875711f2) (w 0x254434081810522 0x2cac47542338056 0x338427884f517b6 0x242445a886f0466)))))) (q (q (q (q (q (w 0x247c34286ed11f2 0x245447c8235026e 0xefc10d4233923e 0x236c2828a63184e) (w 0x4044fa88a50f3e 0x8d60c0890b032e 0x17c365833501d5 0x8d44918d190082)) (q (w 0x20144218197019a 0x1a040c082930466 0xd941b189450582 0x2b743dd8a9b12a2) (w 0x247c48a820b1212 0x106057802b00b2 0xa9c08a808913c9 0x210c4f68aa10332))) (q (q (w 0x22d443780af06ca 0x232402c891f1212 0x2a5c42141818082 0x1b2a119c0af13ea) (w 0x2a840c38103054e 0x2bc02c891f1212 0xd9411988051086 0xb0416f8181114a)) (q (w 0x2bc56e41818e6a 0x6061eb8181030f 0x60449186611535 0x23e2119c059123e) (w 0x1e3c02f821908a6 0x1eec34282df128a 0x23244918d1915ba 0x1040c08233123e)))) (q (q (q (w 0x10ca02cc0af00b2 0x1620c0c4830222 0x1ec45282930422 0x82c01581990f3e) (w 0x82e1a3860480b3 0x86666785ad068d 0x29f2119c2ed13e1 0x105433c42358376)) (q (w 0xfc463b8089011e 0x296467987bd139a 0x28da120c7bd139a 0x210a129c44700ce) (w 0xac148807b13ba 0x2742152c0af1a0e 0x1ec02c80410202 0x27740b589550486))) (q (q (w 0x2544340890b054a 0x90446480af1a0e 0x128448488b510de 0x341c3b5852512c6) (w 0x106421891b015e 0x23aa02ccc9117f5 0xd3c4d640418082 0x236c260806e8483)) (q (w 0x7c42c3839b186a 0x2bc3dd87ad1a0e 0xcc04b406f89be 0x4ac26d8c41063a) (w 0x28ac07588a50642 0x10414b84df0056 0x13dc40284e711b6 0x248c68380af12c6))))) (q (q (q (q (w 0x17d44678c8c8067 0x21fc32685970476 0x3ac19082970056 0x137c02082970066) (w 0x1a143c78d0712c6 0x50c48f4033815e 0x1f84716862314ee 0x9b413980710cba)) (q (w 0x39406d8a210316 0x341c48581e905b2 0x17e445981d68083 0x3a417882d70cba) (w 0x104646862517c6 0x1f4c62085130632 0x255442140418056 0x404683814391d6))) (q (q (w 0xcc34287570082 0x1484075832106c2 0x2bc49c8a110ffa 0x33dc52b40419a0e) (w 0x1ec446d89c11742 0x1ec46484450736 0x201442189e913da 0x21bc02088a51596)) (q (w 0x11240158909116a 0x2bc07583210066 0x127426340419a0e 0x4ac4aa88db0a5a) (w 0x109404b8c410202 0x20140ed874b1086 0x28ac19b8335114a 0xd9c1b280411246)))) (q (q (q (w 0x242443787fd081a 0xcc3dd872f0056 0x3ac190893905c6 0x236a020cd07015e) (w 0x341c55c84e70256 0x50a0c5c0330a96 0x50e68380af0202 0x1ec21884011945)) (q (w 0x36c1cd806f1442 0x26cc2c3800d01ca 0xc642cb8c8d03e2 0x193432487d319ca) (w 0x2bc3dd87ad1c4e 0x245426f80330892 0x25a037c02b1882 0x1bc4918ab9084a))) (q (q (w 0xc8401581431882 0xcc020854b01d6 0x341c05789391422 0xfac58888ea80df) (w 0x27b403d88c90886 0x1bc452884313d2 0x27ec48488b510de 0x341c05784491baa)) (q (w 0x10601980410a96 0x378418e820f012d 0x1d641e9887080df 0x8447308e630c76) (w 0x3ae28980970afa 0x165c0a1c605123d 0x3ac0c5863b0eb2 0x21bc1bc825f06c6))))))) (q (q (q (q (q (q (w 0x1eec4a28d070056 0x112405786850dda 0x3ae02082970066 0x378403780b1012d) (w 0xa5c01580eb0642 0x17a037c9230082 0x9040ae405f8bda 0x181434581ef03e2)) (q (w 0x1ac402f891f0c06 0x2514015814d06c6 0x1ef453487bb0cfa 0xca41bc82970892) (w 0x1a143768d07114a 0x10401980af00de 0x10b421f405f9246 0x1be1f584490736))) (q (q (w 0xf4427782e912d1 0xde44ac863704be 0x1a1437687bb128a 0x232460287e08163) (w 0x1a2c48f845308c2 0x1f82075c4490056 0x114c23088c91606 0x236a0a6c4490056)) (q (w 0x389c4648bd70746 0x17742ed820713b6 0xe6c0a6891f0c06 0x7c410889150b0e) (w 0x1eb4015890b01d6 0xcc22480af0f76 0x161c0f8868a81d7 0x1ebc12185cd00de)))) (q (q (q (w 0x2b042e8891b122a 0x1eb40158b410c06 0x2bc3de8a690f76 0xa5c07580330892) (w 0xfac2e6891a80df 0x28414884430486 0x11842f588c90fc2 0xac037891f08a6)) (q (w 0x112405787bd14d2 0x50a015c2970066 0x17c01585970bda 0x10414b80330892) (w 0x83c10880968057 0x10638a8a588067 0x17e6d480671735 0x2a844db83510f29))) (q (q (w 0xac47c406f815e 0xe342ed84788057 0x2bc31789b681d7 0x53605789588287) (w 0x9540ef8123153d 0xb2c23f861482bb 0x1e143c3866d0dfe 0x8ac2f485d90c3e)) (q (w 0xf3c026801d04c2 0x27ac67a82851616 0x1e643de896d0cbe 0x157c2e7840b1baa) (w 0x18dc1b985f48317 0x20c5a88bf283bf 0x153425f851a840f 0x10d42a8851c8483))))) (q (q (q (q (w 0x2441d2843884e7 0x13842a685191576 0x27da152c4e50aa6 0x2b72165c5230a4a) (w 0x9240b78ce706e2 0x10b42aa42ed8116 0xe7433682cb0a32 0xa9426384c50042)) (q (w 0x1d5c38d87330e8a 0x197c342895105da 0xa7c5cc42a58cd6 0xbfe71187f885db) (w 0xc664228af7106d 0x347a19fc6630ab5 0x135a1bcc7f9021a 0x2f942c7438799b6))) (q (q (w 0x1f94287869e8713 0xe9632a8646873b 0x1e21d8c6db1105 0x24c44043bf96fa) (w 0x43417f43cf815e 0xbfe0578992821b 0x147a0dbc0af036d 0x6021e8c16907e6)) (q (w 0xc8c604418182ca 0x25ca1f9c227059e 0x2bc4d882cf04fa 0x10b666c884484fb) (w 0xdf2219c5651791 0x2bc1bb437d815e 0x10d6057855a86ef 0x18e221fc0af0aad)))) (q (q (q (w 0x2bc31d4469815e 0x120e057863488ff 0x17ca246c0af0c6d 0x2bc2f744a3815e) (w 0x13ee05785f08967 0x17d2287c0af0ab1 0x2bc4a1451b815e 0x15460578ac88a93)) (q (w 0x2e0a2aac0af12d5 0x2bc2c84557815e 0x156e0578b3c8ab3 0x25ba2b1c0af0e31) (w 0x2bc6eb4591815e 0x173e05787928b57 0x2c321e1c0af0785 0x2bc59545d9815e))) (q (q (w 0x17a60578a5e8bbf 0x4822f5c0af1689 0x2bc4aa4121815e 0xbce05782f28bdf) (w 0x20722f8c0af148d 0x2bc4b045f3815e 0x189e05786cc8beb 0x31fa319c0af0d8d)) (q (w 0x2bc61f4635815e 0x18e60578ce68c6f 0x1d1a173c0af05cd 0x2bc501463b815e) (w 0x197e05788288cab 0xdd200bc0af002d 0x2bc1d44375815e 0x19860578d1c8753)))))) (q (q (q (q (q (w 0x2bf2331c0af1589 0x2bc3d9466b815e 0x1a3605786d48d0b 0x355234fc0af1709) (w 0x2bc4ee46b1815e 0x1b2e0578b608d8f 0x1f7a366c0af14c9 0x2bc2dc46d3815e)) (q (w 0x1b560578d668b73 0x4ea38ac0af1949 0x2bc3e2413b815e 0x1c7e057875c8e33) (w 0xf720d8c0af0361 0x2bc49843dd815e 0xfa605783e88e5b 0x6ba398c0af1985))) (q (q (w 0x2bc6b541af815e 0x105605784148e6f 0x8d23a3c0af14b5 0x2bc0584235815e) (w 0x62e057818a8163 0xdea057c0af03bd 0x19d41b2835704b2 0x1bdc1928323060a)) (q (w 0x6d441a41df8d06 0x209c40488371082 0x123c340834d16ca 0x239c1258e5886af) (w 0x25fc462474b91d2 0x6dc2e2807b0862 0xa7c72c828309f6 0xe6c63889e1145e)))) (q (q (q (w 0x4ac28283868eab 0xe1e1a186a510da 0x192a3aec36701bd 0xab4007476589be) (w 0xec463042b18562 0x31c42af8da68763 0x237c27388ec8ed7 0x1e562488aea8f27)) (q (w 0x163a3cdc9eb1105 0x31822fcc2690bf2 0x225c36d87b18652 0x270a3d9c88311da) (w 0x136c01c47bb83e2 0x1efe23b88868f7b 0x1f1608089f11b15 0x20f441f8a191319))) (q (q (w 0x1f7e0be878e8fb7 0x5de60b81770311 0x62616783290969 0x1f8601588ed112e) (w 0x137c25e84d50071 0x11dc705833508fe 0xb040af86150c32 0x157c672831705b6)) (q (w 0xb6e1cd88e70056 0x11fc03c855311bd 0xf2c0f882db0642 0x174c57c8cf50a36) (w 0x32142af85990baa 0xa5c64d8d4311ca 0x28bc47488e70aca 0xf9c3cc8c7112da))))) (q (q (q (q (w 0xac476892d128a 0x338c0ae828c85b7 0x34520aeccaf0626 0x166467a81f119c6) (w 0x32bc0ae8de111ca 0x25b447488e705b6 0x1f8401588ed18e2 0x35b40fe415d8202)) (q (w 0x1ac447280490abe 0xd8c0f282c10b82 0x308c4238ce5062e 0x1e6447088ab0aca) (w 0xa043a581f107ce 0x23a408087e1053e 0x239c0ae80f90496 0xb6e015888313d6))) (q (q (w 0x2be41e586191c15 0x26040fa8d2f0ba6 0x32141b283630abe 0xc8411e82ff11ca) (w 0x1d2c14f81f105b6 0x239c2b2815d01f2 0x220c4f586f711d2 0x2514638896d145e)) (q (w 0x57601588ed125a 0x130430a8a9d0fc1 0xe6c26d8039097a 0x157c3f68af909be) (w 0x239c2b2823d11ca 0x1e64638896d11d2 0x57401588ed07ce 0x166467a423d8642)))) (q (q (q (w 0x3e46a188e505b7 0x8c463088970e96 0x1594190823d03e2 0x1b6c4f588e911ce) (w 0x23b4638896d1106 0x1d2c07c423d8056 0x225a25ec1f10422 0xb6c47284bd0f62)) (q (w 0x27ac47488e703e2 0x31c44b688830db6 0x1eca3d8c02b11da 0x8f40ae87b1063a) (w 0xe6c3de47b38056 0x2be430a84df097e 0x1ef6015855f0fda 0xd9414f870b0c71))) (q (q (w 0x186c3588dd90196 0x8ec0f7848d01f2 0x17042c7821f0b2e 0x7c18387bd11ca) (w 0x225c3f082cf0f66 0x57411e87b1063a 0x1a0c4b68799128a 0x220c63883e7125a)) (q (w 0x22ac015856511da 0x23a447388e110ae 0xa040c8883482bb 0x27ac37b829f1312) (w 0x8f60ca8834843f 0x220c125821f0d61 0xd641b186a8843f 0x80c12b82430d6e))))))))) (q (q (q (q (q (q (q (q (w 0xa5c11085a1051a 0x1a0c16788e110ae 0x7c42be802b1106 0x223c46f463981f2) (w 0x20d40c785471356 0x146c44186a7047a 0x63e4748c71145e 0xba406788890c41)) (q (w 0x9343088615093e 0x63c5f685eb0b8a 0x165c10f863909f6 0x7c400f858f0b2a) (w 0x22ac2b28c610616 0x18ac47488e710ae 0x220c36d82cf02ba 0xf9c3cc8c71145e))) (q (q (w 0x22220c7c57d0056 0x87e30a8dc9019e 0x128e2518ae909f5 0x1e7408d87230911) (w 0x87c24f80cf0c73 0x171430886151b92 0x93412382e30946 0x28bc1678bed0bd6)) (q (w 0x1c2e1f3879918e2 0x372410f849f0c71 0x128c2e286110c2a 0x28bc167824d048e) (w 0x32c1f3879918e2 0x27a441a421f8e16 0x238442b88ab06de 0x1c2c11e821f06b2)))) (q (q (q (w 0x18ac47388571156 0x15f44418683059e 0x20d210fc02b0646 0x19d41ac824d1b6e) (w 0x87c11382a306da 0x238442b88ab0646 0x220c34182cf11ce 0x36b441a421f8056)) (q (w 0x9ec27d85d50cea 0x28bc47088571156 0xa7c4d0423d98e2 0x1ac46ec82e3047a) (w 0x88c34189eb03f2 0x8f644186db061e 0xa34121836d06b1 0x5c45f64639852e))) (q (q (w 0xd9c1b7801b13d2 0xc00085c506b2 0x1ad43d282031b92 0x175433a867b0d32) (w 0x3e4191863909f6 0x88c2c78597047a 0x63c10f830f03e2 0x215c45585650afa)) (q (w 0x18ac47488e711c2 0x1a0c36d82cf02ba 0x1e646388a2f1106 0x7ba000c02b07ce) (w 0x16f407c80038476 0x19242cb83e31c32 0x25b40ae88e70c8e 0x23940af861718e2))))) (q (q (q (q (w 0xf9c3cc82cf0002 0x130c01c41718056 0x4042cb8ac70b06 0x130c26e8038831f) (w 0x7be08084770736 0x12245eb838b0e49 0x160c2cd87890072 0x63c32284df03de)) (q (w 0x28f406780f91932 0x5c41908c610616 0x57c30a8617093e 0x1e6400088e50abe) (w 0xf9c36d873312da 0xb3c441848f18e2 0x22ac471802b0602 0x57447488e711c2))) (q (q (w 0x156c168894c8003 0x311446f417186fa 0xd0c3fb8171031f 0x57c30b86470642) (w 0x157c31588e110ae 0x37a0f7c8e70056 0x31c4534837d1b4a 0xd343298056843f)) (q (w 0x191c1d28123028a 0x63c1a189f50c9a 0x14a43a64123833e 0x333446e840d093a) (w 0x19ec36f833911be 0x1f4c71282570d5a 0x7c4327874b01f2 0x191c67284df0c2e)))) (q (q (q (w 0x48c10f83210c9a 0x2f8c0f782c10592 0x22ac2cb859d0b36 0x18ac47488e110ae) (w 0x157c000889702ba 0x27ac0be86ed11ce 0xac1f387991106 0x7be0f280e88247)) (q (w 0xdf440a82211a1d 0x1fdc0c782570ab6 0xc841a083431c4a 0x7c401181ef19ca) (w 0x25b40918cf50b06 0x5f42af8c710dda 0x238442b802b0afa 0x225c0ae88e911ce))) (q (q (w 0x32f440b41238002 0xa5c1b380f904d2 0x18fc03c80df102a 0xc84474858f1766) (w 0x239415f833d1c4a 0xd0c0c785650246 0x87e0ae8001112e 0x84435f876901f1)) (q (w 0xd0c0c7821f097a 0x225c0ae88e90642 0x63e09188e50002 0x444b879b0979) (w 0xe210fc12311ca 0x30ac26f84d114f6 0xc74672839b0202 0x23940c7821f0b2a)))))) (q (q (q (q (q (w 0x57400088970246 0x24bc32e40018aca 0xe6c328853e8247 0xac26f85650b2a) (w 0x16f20c7c0010072 0x329a001c3e30006 0x3394327872d059e 0xac24086170c4a)) (q (w 0x28741528868843f 0x74446888a9138e 0x1ccc24084c70226 0x24b451a84df091e) (w 0x1ec521423b994e 0xa7c11ecd81036e 0xb3c46c823b1172 0x27ac4968a35194e))) (q (q (w 0x1ccc29f839b1106 0x137c0158001091e 0xfdc0fe423b8072 0x33d44c683c30baa) (w 0x227c5ad82d30592 0x382430a88a11146 0x29a43d684810476 0x123c39988a918e2)) (q (w 0x28d446884df0002 0x33940158039125a 0xc2de80f903ca 0x87c323859707c6) (w 0x63e01c8001031e 0x28d41678c871a51 0x12042478733125a 0x87e01c84df0056)))) (q (q (q (w 0x2eb45d584a50df5 0x193c169882d0dd2 0x227c65386730742 0x28d43a288a11096) (w 0x846388a69125a 0x1ccc24084c70a7e 0x22a410f802b091e 0x137c000848f0e66)) (q (w 0xe44968a3511a2 0x1ffc0858d28843f 0xac080831f0582 0x20041d48d288477) (w 0x74411d855f0ab2 0x40418f82c10c2a 0x23640158481098e 0x87c1a1831f0582))) (q (q (w 0x1bdc45484c70202 0x220c3408733146a 0x120426f848f125a 0x163c19080010072) (w 0xac2b2818f1282 0x87e22e8dbc831f 0x23742ad823b8a46 0x1bdc0e08ccd1596)) (q (w 0xc7e44f82a59106 0x220c37b87e302e9 0xe2e2f08cbc8673 0xd0407c82ed1131) (w 0x5c2176c8f51932 0x109c167818d033e 0xbd417b817b1132 0xe2c1768d5d01d2))))) (q (q (q (q (w 0x1fe41cc8339171a 0x23dc42d88ef143a 0xc84315802b11e2 0x27ac37b892d146a) (w 0x31bc48c40e99106 0x174413480f9102a 0xa5c1b085210cba 0x1e406f877d14d2)) (q (w 0x137c01580e918e2 0x250419084fd0a02 0x63c2828a250c82 0x1df41b1823a81d3) (w 0x5c603c80df11ba 0x23f4458891311e6 0x451280e910c6 0x63c190850509be))) (q (q (w 0x2de41c5880e81d3 0x4241c58d468477 0x1b8c1cc823b073a 0x1414512423b8bde) (w 0x14443be86ca85db 0x185c312864f19ca 0xc7c48942f78056 0x218c47e88b10ffe)) (q (w 0x206c40882a4863f 0x262c3f2880b101e 0x7bc67242a58a4e 0x184432a8e448673) (w 0x1a821cec2cf083a 0x1724333845d0bce 0x226c65388a305ee 0x148c18f839d1142)))) (q (q (q (w 0x1b2c46e877d081a 0x12ec26f80010c2e 0x1eb40c782ed0a0a 0x31c4534892d146a) (w 0xbde01580e90672 0x24642c287550b0d 0x1eb40158e1903f6 0xc7c479439d925a)) (q (w 0xe6c11e8d4e863f 0x35c67a8667053e 0xe7445088a31132 0x165c00180f9063e) (w 0x1eb44f582f70c8e 0x137c000892d1106 0x18ac62d84fd0a0a 0x3a419c818f05da))) (q (q (w 0x199c44940038056 0x195441b40d79146 0x289400087f91132 0xa543c080be81d3) (w 0x8ec5f6807b0486 0x1cc4bb816b0d8e 0x112455e8527054a 0x401588dd0efa)) (q (w 0xc7451280e901ae 0x18f40138a490732 0x31442bb85b51282 0x13f4001858f0b2a) (w 0x137c0c785010a0a 0xb3c35840038aca 0x1df42938896804f 0x226440781bb09be))))))) (q (q (q (q (q (q (w 0x35e33388a2817f 0x35ca074c55b05a1 0x5a40cc818f809a 0x1df41e582cb0cda) (w 0x3174088811715ee 0x6ee24787450d02 0xe20a4c1490179 0x193c55a855d0eda)) (q (w 0x19ec3848705093a 0x224c1bd83650d52 0x25d443485ed113e 0x2244425889b1146) (w 0x1ccc0be87570dda 0x22643be840d091e 0xcd419883d309be 0xdea11dc8a70c5e))) (q (q (w 0x117410f87050c16 0xd946608186847b 0x3ac4a442a5848e 0x1ec0808039137a) (w 0x26742f788930f12 0x1c14296844f0796 0xa94356867b0e9e 0x186411e88a31142)) (q (w 0x120c5208331066a 0x2244425889b08fe 0x229c05f8179113a 0x1ccc34087a90dda) (w 0x1df42068449091e 0x5f43ab84df1296 0x3ae44c882d0366 0x1c141b28b2900f1)))) (q (q (q (w 0x186430d81430c5e 0x15f4653864e8287 0x1dcc3828557093a 0x212c44d86a90cf6) (w 0x5f43d484df1122 0x2a041bd423d8bca 0xcd411d823d06ca 0xf4c0a185550662)) (q (w 0x112420680eb0b2e 0x1d5c0d9894b0efa 0x226c453817d0dda 0x226426f88911096) (w 0x180c45140eb905a 0x226446e84490cce 0xbd41a5414389be 0x8f61bf82c28477))) (q (q (w 0xa9634e8713040d 0xbb62cb85ad0a85 0x1774303852b0da5 0x11c45c942f58b6e) (w 0x54408084b885ef 0x78c18081e90696 0x1ea43da88cc863f 0x351436c86d10e66)) (q (w 0x67c18f84ed021a 0x2692086c3010586 0x177418fcb4f056e 0x11bc15b86028673) (w 0x18a41cc8cbd1b0e 0xd2e2ee81eb03d2 0x1a321bfccd31049 0x12e425f839d859e))))) (q (q (q (q (w 0x12dc65e837f0aaa 0x177408683390696 0xd32086c3010586 0x43430b85dd197a) (w 0x1972086c5dd063e 0xdac1f183df1bba 0x7a451385dd197a 0xce61f18ddc863f)) (q (w 0x12bc60783a58732 0x5321d4c1eb125e 0x197413586010b2e 0x289c18f837f0752) (w 0x17740f4810d09be 0xdac1a6410d8056 0xdfe57a857e84d7 0x19721d4c531171a))) (q (q (w 0x361c18f83a90b5e 0x7ac0f482b704da 0x15a136c5dd033e 0x2cfc1a68071182e) (w 0x197451384b71c62 0xd321d4c19f03d2 0x269c1a583a90a62 0x17741368ca1169e)) (q (w 0x1fd2086c10d04d6 0xc0408689f30366 0x196c2db82f6821b 0xd344d2826b8bba) (w 0x2e64479410d821a 0x220c46e89eb11ea 0xa5c15780f90866 0x18f4445877f0892)))) (q (q (q (w 0x4340f1830109be 0x9b62ee865d0c46 0x1cb217bcbbf0f29 0xc0417b82c3059e) (w 0xabc6ab42f78856 0x2faa1a5c1e3198e 0x165c16180f918b2 0x1eb451a8795055e)) (q (w 0x24b463d86030bfe 0x2cc215834b05ee 0x185c311856504da 0x177401583010cba) (w 0xbd45c6426d86d6 0xbd6136810d03d6 0x23cc02087cb0479 0x3ec4e688df11ea))) (q (q (w 0x2cc298852118e2 0x8f43298b06847b 0x43418082f50892 0x1cbc1bc423d84da) (w 0x2f74161892d0efa 0x14cc11e84df17ae 0x7ac180826d0a42 0x9b618f823d821a)) (q (w 0x2e3217acaf50c11 0x17742b282f503d6 0x135c080818885ef 0x185c240839c8313) (w 0x17741b582f70cba 0x237c27387aa863f 0xc7c19486650892 0xbdc32e8617021a)))))) (q (q (q (q (q (w 0xb0a18fc5dd06d6 0x9b4180831f0312 0x8f40f486290956 0x17741b582f70cba) (w 0x4042f788448313 0x1204346431f89ae 0x23b4167831f0586 0x185c31484ab0312)) (q (w 0x7a418082f70cba 0x8f41b585dd021a 0x2e6448b418984da 0x1bdc4f586cd1456) (w 0x269c07c82971106 0x4341808189186e 0x20920c4c02b047a 0x154211ec8451aca))) (q (q (w 0x299c27388350902 0xc041678e4f1a22 0x299c15d880884db 0xb3c727826d1a22) (w 0x8f618082c3047a 0x1cf2136ce4f004d 0x204a15dce4f0232 0xd9c37042f78eba)) (q (w 0x239c40f81610cbe 0x205c13d8562863f 0xbdc36d836718c2 0x9ee44180df00f2) (w 0x21f4476823511f5 0x434180827b0652 0x3e211ac02b0312 0x1fd2136c2af04da)))) (q (q (q (w 0xa24161823d0576 0x1594180807704ea 0x8f61288da880ef 0x19f46308adb0fe9) (w 0x1b9c37281f10d02 0x29ac537828d00f6 0x8f403b836104ce 0x1194727802701f2)) (q (w 0x180c22482350e2e 0x1774180826d134e 0x1de0158189021a 0x43403b8a53063d) (w 0x17aa03bc02b0312 0x239c40f816106ce 0x205a086c02b0312 0xd642af83671a42))) (q (q (w 0x2fb43418a691976 0x586167888318e2 0x584059863d0245 0x78c3d787fb0486) (w 0x1dc1a5818903d6 0x434180802b0aca 0x48e2ee86010c06 0x24b465d87ad1c31)) (q (w 0x165c09180f9004e 0x1dc1a581890c02 0xc042ee802b0aca 0x7ec4e14123821a) (w 0x3e4013824b1976 0x6240918297055e 0xac2b280770696 0x1de08683010bba))))) (q (q (q (q (w 0x1e843bc83031b91 0xc8c19286ad0cf6 0x48e4f98174821b 0xca424686f10345) (w 0xc2c6cd830882c3 0x176c232860282eb 0x225c363882c8313 0x534273803883c7)) (q (w 0xcec07c84d50d82 0x165c1f182d50642 0x31ec6778297056a 0xbd457a8b4f0bfe) (w 0x79424a8b8d0822 0xac2b2865703da 0xd3451280f50a62 0x1b0211ac9a5033e))) (q (q (w 0x5f407c87a91bfa 0xad4055423d9a66 0x15fc01c823d01b2 0x165c1f182d50642) (w 0x17fc63d8cef052e 0x291417a8af5169e 0x2ac45c6841104aa 0x3d411a8009001a)) (q (w 0x15941a68a250a62 0x67c0158657134a 0x3660f681e903ca 0x79615b80710189) (w 0x4415c85bb0c09 0x104401f80d903ca 0x26940d48a25171a 0x7a61a68531033e)))) (q (q (q (w 0x79415c80d91ab9 0x8d60cf834d007e 0x1ac0a7802910b9 0x8d464480c302fe) (w 0x6cc512803f033e 0x7a41cc89a50822 0xce41a685310a66 0x14c44d283990822)) (q (w 0xe9211ac34d0a66 0x269429884110a66 0x1d0c055423d869a 0x5fc0358cb71956) (w 0x32fa0bfc0c50186 0xfc11e817f01b2 0x67c4d28a250822 0x14cc11a839903d2))) (q (q (w 0x3660d4834d0a62 0x60a0bfc27d0cc1 0x112446e41e982b2 0x8d644c84df148a) (w 0x2ffc5de847b0e99 0x15a4448889b113e 0x114c22788a30aca 0x2fc0bc84df0856)) (q (w 0xb0c5ee840d1132 0x36ba11ec89d17ae 0xdf45bc83210c4a 0x159414b838917ee) (w 0x8d45608ccf0b5a 0x946522817d0dda 0x9440008c0313b5 0x22745eb82c3046a)))))))) (q (q (q (q (q (q (w 0x24b4397823d1126 0x137c44c877d11ba 0x22740e94251948a 0x11ec252864e84db) (w 0x9ee1e9834884eb 0x8f4449825104d9 0x291446e877d046a 0x24b4397889909be)) (q (w 0x8f62408ab4846b 0x169c115822d00f1 0x8b62be8a4508a6 0xa1c050860318d5) (w 0x31443ee841b10f6 0x224c11e82c313be 0xe34224857d113a 0x2d6c6cc42518726))) (q (q (w 0x229c43b814d066a 0x180c5918297056a 0x8b445187cf0bb6 0x1ddc128845308aa) (w 0xb2c38186cf0d6a 0x1594448889b0a46 0x1124496872f0afa 0x22643be88dd081a)) (q (w 0x220c4f58a4509be 0x8d611a80ea845b 0x184c2d582e90c41 0x266a0b6c2d302da) (w 0x5b408e866d010e 0x1c0c4fb87a30d1e 0x14fc29180210796 0x23743be8c5d0902)))) (q (q (q (w 0x1a044968a350e5e 0x18ac09b8897091e 0x137c1618c0f0a1a 0x2914448884b1136) (w 0x10141c9838d1132 0x170a0b6c23510ee 0x117c2918a350a22 0x23743be892d12fa)) (q (w 0x2914448889b194e 0x1edc56642519142 0x224c22a8085086a 0x2d6c128857d0fd2) (w 0xe4c43b8a450aca 0x50a042c62b080a 0x222c1b48b790572 0x114c451865b0bb6))) (q (q (w 0x14cc1c68899148a 0x50e2248235017e 0x222c57f836916f1 0x14cc1c6865b0bb6) (w 0x8b4653897c84a3 0x8d41f588a116b6 0x2d6c3b5422d90ee 0x10a444f85d11142)) (q (w 0x228c22e822d13be 0x11240a1889304a2 0x137c04287cf00e6 0x14cc0b6889701d6) (w 0x226411a8877017e 0x226452284df11ba 0x27dc4ca8d72810b 0x5ac1e580210222))))) (q (q (q (q (w 0x1e2462e86c70a46 0x237439789fb112e 0xb0c3be892d07ce 0x2244425889b09be) (w 0x8d42028899148a 0x25f445040bf905a 0x1341af851f0c1a 0x27ec4ec816b0096)) (q (w 0x50e52286c707ce 0x19b41f480c91871 0x41c08181430cf2 0x237436385ef0a46) (w 0x2244425889b0efa 0x9dc44c84df148a 0x14143f7882d010a 0x2160758897017e))) (q (q (w 0x291444980d71131 0x237c62c8898817f 0x35e2ba8ca88193 0x361458382f90bed) (w 0x23da075c2b3055e 0xca40d14143902a 0x8b62fd848e82db 0x19aa11acbbb0081)) (q (w 0x27241be42518642 0xa26052809684db 0xa5c159c1a90e01 0x6a407d42b79a0a) (w 0x19742908ddd0892 0x15dc2bd82b706c2 0x1d6215bc8f10af2 0x144a15dc32909ce)))) (q (q (q (w 0x26fc09082e9825e 0xadc47885770aea 0x87e10f80fa85eb 0x318c487839b1901) (w 0x137c4608d7f0afe 0xe5c0d4877d1836 0x241c49687ad11e2 0x5ac41d42f9856e)) (q (w 0x148417c885518da 0x7b40f3817d0eae 0x29409042f983d6 0x15dc2ba89bf1436) (w 0x20ea181c2b711e2 0x1a9c181889d0a72 0x425d88f11106 0x114c11a4303856e))) (q (q (w 0x12ec18188c101ae 0x23c40f581e703da 0x240c15b8001120e 0x28a417a8e0281af) (w 0x234c0d481a30642 0xbe432e836101ae 0x15e42bd817d0dda 0xac0f581ed03ce)) (q (w 0x35e15b89030002 0x19b470884870be9 0x25f433a81db07ee 0x6c47f855f03ea) (w 0x19744d0858f0a42 0xd8c1b289eb03e2 0xacc44189c306c2 0x35c07c829f0496)))))) (q (q (q (w 0x15d401580011206 0x15e42bb856b0af6 0x7b40f388af10be 0x35e15b890703d6) (w 0x2a9a0d1c3431381 0x32dc3e38c71053a 0x265c42e41a980f6 0x7ae4d2809b03cf)) (q (w 0x1f1c0de83211529 0x77442280f91a76 0x6f601480e31a26 0xb8c14181f50db9) (w 0x414380825b13c2 0x4cc0d4813718e2 0x1ec41e81dd037a 0xa441388390602))) (q (q (w 0x38c68980f9053a 0x3312099c7c70386 0x8c1d6825b0446 0x132c140828309ca) (w 0x1cbc4f082e3098e 0x24b463881050e02 0x20e423b81c3053a 0x20cc2be87c7104e)) (w 0x6a607c807b0202 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1966170),(1,136905305563302),(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,1121528812863610958),(11,29233222134314316329596796922178171858345584148490),(18,136903090692231),(19,517972784711065626),(21,114),(25,824254950284402785),(28,1753174),(29,4464621025925676662809),(32,481935193277063238),(33,17594266599438),(43,8117414157133615890578),(44,136129065463146919049809389030130734678022),(47,932353986329436299),(52,936862535705043083),(54,62126165319697),(55,252231817850249238),(59,16174653495),(60,3758489632),(66,119309226369078),(75,1035928528602734689),(82,113811735830663),(84,113259563843727),(87,931042135182645058132087799841),(88,1349336658593059352075972732687357361057447968),(89,136905372663886),(91,113811735502881),(92,12322780866295170981919),(95,1080977172481114166),(100,13651410333456642342999),(104,1121523314298642585),(105,2028471242300489109506482273075206),(106,916177787583101432530488442964),(107,229),(108,16175046689),(110,78617229123606),(111,4026990624),(112,118761685672083),(116,1012731670370424782762872668185),(117,75264524642111066874454191),(118,136905372303390),(120,5302214686),(124,1425454),(125,53332488618016),(126,544757697290793403921059741836),(127,534854175943384603354314457224),(130,30789479956497),(134,4126125166018348756271647798104106132606124066),(144,9150666050926625734753),(145,11807033199947728814112),(150,968374536809668746),(153,4665476682105125981494630880649246),(157,4464548958985185861649),(158,8412710712440176369806),(159,16107044897),(161,1080916690885533728),(164,537328847096122236276697055372),(165,8486470661086043586694),(166,66527433523256),(169,55315034689386229911437448),(171,75264524574524632911257745),(174,16644964442),(175,13651113095330674720818),(176,4464634540573118095392),(182,1441218405239021600),(184,2292159902540304663390246695878688),(185,13825064987),(186,767611684168065468537604784168),(187,8117414157133615825034),(189,1121526065158389941),(190,413),(191,4242998860773306089494),(192,856757880895007686586643243027),(195,4026875930),(196,132505044361392),(197,156548001685547136136507382776407676731426),(199,104576326557677773400432651),(203,1288047087694594070),(204,1288047087694594062),(205,1288047087694561294),(206,1288046537603203086),(208,1121531013564604623),(209,1121523864993980569),(212,38385799336407917710717173182117822494),(214,10201727009),(215,435578046347496529336510875421162837581830),(216,436899746691670033),(218,34155844189827212159238173),(219,62129386946608),(220,118211393020039),(221,1349351631017203898130793459167348180023246879),(223,103916198355110),(227,62870636653080970997645448),(233,75264118800224598531629260),(234,94018043199622),(235,828762946549137542),(236,8523368657784785199302),(237,14905419600110310195234),(239,8783244030076907415569287134527511),(240,99515601338502),(241,100059182268430),(242,72845455256526777952116872),(243,80273610948641),(244,6936696433976766726171),(245,932325396812185633),(247,1121528264047124661),(254,2089335797133173826439968242941962),(256,10846928735012546469894),(257,10847144907794660253702),(258,10847144912192706764806),(259,6775032974612055878588697816588305),(260,1121523315976298665),(261,72846340961487382107504816),(262,8892371075658583056529),(265,69823362217046124644319377),(267,69823804979453883109982342),(268,75264524642109967228846253),(269,1035927981128999046),(270,1035927981531652230),(271,18777373921610477886373849802238869536),(274,1121523315976560841),(276,4868288379698048492118953758547994),(278,47834259308566),(281,8523229028602338467990),(284,594274089419844137426158207116),(285,1116996623853338792),(286,6937391256114866212516770131591240),(287,128103306305670),(288,856683826994317094600625569815),(295,10994736874783114616842),(296,6751778578293567250458),(297,113812742430862),(298,11544125578),(302,1639370192847233067),(306,114363102273707),(308,130303940485286),(309,1121528809977520273),(310,194067560792096),(313,7018540696129529389610611375349786),(314,517967839459205205),(317,13208332681419567013961),(318,4242998860772970512399),(324,8486434619646318420065),(327,792729752825872427),(336,1080943078694838302),(338,1022603762376443580140264611857),(341,2271877479334687806636249575604240),(344,8412526042863006523531),(349,4464621025927757226016),(351,127008761110697),(353,14362787926),(357,117269494288334069109948482),(358,891425031574052344718489354278),(360,15089945614031377539106),(362,16643981345),(364,12081062034),(365,108203325485551235583762470),(366,203417369329699),(370,1819518574713471015),(371,175925618794525),(372,118209782341767),(373,126034796609696959604080660),(374,911199133143534076116367179830),(375,277331515976455221854708318214),(377,1117019163707097185),(379,927827290380238880),(381,136904768463029),(383,1441214007192518703),(392,4169432579003828789280),(394,824256599686324359),(396,1116941091468476446),(405,549957784193497929607120731413282958934050),(415,12987052816778656350240),(419,8560329705974331482318),(421,75264524664630714949877933),(422,1277985),(427,1080949679187312662),(442,4464621021529240895520),(443,175925887434800),(445,175925887369248),(446,175925618933792),(447,8892393611801749258441),(450,32040297801453765893636102),(451,136903627563161),(452,8560329705972183736494),(453,1098991022443438237),(456,118210990121095),(458,34155991763778153507840032),(469,12027664488512367419398),(470,12027736546106405347334),(471,1121523315976626377),(472,63225677144102),(473,2332724718724998253256490438705158),(474,74961407666921881160179847),(475,127008090284233),(479,1080943079164477470),(481,517972787932512298),(483,321),(487,355810211233259546),(488,12765556771658379026443),(491,3355787290),(493,9187559539076192723097),(494,4464621025927287398432),(496,4464621029226963460152),(498,109412029908202684592807978),(499,416),(500,1010189298781438891347935494169),(505,6368961373795883989432396157427758),(508,116010826260627),(509,12175328513094859710474),(510,12175328519691929477130),(515,65289853522512868277403784),(519,122406174417886809864421391),(520,1085492868750647441),(522,409868250168680467),(523,113813212414094),(524,347),(526,126451622232094),(528,1121528813870227632),(530,100617059246215),(534,1116976276981882910),(539,1504246261309063182),(540,1504246261309030414),(541,1932087675817869326),(543,1585320401323098144),(552,75264635318065312367788238),(564,1693419988130136120),(569,75264635367604908268863694),(570,131955691233424),(572,9150670557827942711496),(575,1693419987324829752),(580,12470404365078758055954),(581,114363102224523),(582,1693419988130267192),(583,428),(584,8486475167988299972808),(589,247617327665806387421701726237),(593,61146921975065661993044060364001869858),(595,1049465170840576134),(600,75264524642103368145567896),(601,1657386792527921232),(602,30790016974870),(604,63225677144086),(610,1540279456911474758),(611,1540279456911474710),(612,1540279456911376406),(620,972895727079022663),(630,136353804386393),(637,1657386792527921200),(643,111833608276130740463616023),(644,103916131229862),(645,79172421369905),(647,1585320401323032608),(649,100617059221639),(650,72846304045475188767637681),(652,1558296054712647754),(653,1657386792259289136),(654,1558296054712582170),(655,1558295504352788506),(660,123314123386407213708361757),(666,927820694518628384),(667,12765849518829506093138),(669,12987052816778052313120),(670,828762948696719399),(671,12618090910408166268998),(672,57491443542417847953778846112267059206),(674,12322888959833724805134),(675,10551929453568162258958),(676,2066251526631850164238),(679,24181431311140196295327758),(680,29319845736440270149648410),(682,66528238829624),(685,175925417476121),(688,194620672491619),(690,227),(691,111834013960417611940257874),(692,75264524642109967430238414),(703,118761685942470),(708,93700311349839728726179895),(712,517972787932479526),(713,62126433886240),(720,96768768704678),(723,13282160193960348811304),(724,297137347494716231541116469282),(725,4026941466),(728,1085494517749383337),(732,25841274978329),(735,1117020816129196200),(736,9150666051479267508390),(743,409871001766641678),(747,32947139713123221101887532),(748,3579082731498988896287),(751,436899196801646618),(753,10551947481161817915423),(756,1441182120080048145),(757,63225945579546),(759,50029926801430),(760,69822218379288214723887130),(761,463901001343385614),(762,50583642456090),(763,75264524642111064458494120),(764,8892398123648451731622),(773,15089887045795744907298),(783,33853944681719847509622818),(787,927820690223259670),(788,136355885252788),(792,104878779481598909382844447),(793,34155991687194967395319822),(794,12986944727088460570656),(795,8782530966338077492384473463119886),(797,145657469730896576173971670838614411132946),(810,409857804808216601),(812,136904701575337),(817,52778705829910),(819,508960090113040416),(820,126458401448087),(822,14351864145614343323654),(823,8486466158039661658246),(824,14499438098204019736582),(825,111829881547431942942285874),(826,14315123789751604543522),(827,14942159955973048975366),(828,15089733908562725388294),(829,15089887040847405711394),(830,3449143),(831,4169432579003828797472),(832,3514655),(833,3547451),(834,126450817302566),(835,74962293182703809685225672),(837,1085481871218172070),(838,63779392602162),(839,3186967),(840,118477903405421912725274630),(842,960732748074441547984805347362),(843,3514649),(845,534855084408654759800486330503),(846,3383583),(847,29319698112917294823981070),(850,1121530462063755417),(851,3547423),(852,14499591230488700059682),(853,14647165183078376472610),(855,14499591248083033849922),(856,58827227914266),(857,3579082729847909646368),(858,3186983),(861,262473513392659557448776220682),(865,2028404384168196360188290884845583),(866,13355929156955451023407),(867,50029926801422),(868,1121523313090437255),(869,100065759461408),(870,11807033199944372977696),(871,3187015),(872,3383607),(873,11878727712),(874,30225580672271335360290833),(875,199018785882147),(877,3547447),(885,80273610948638),(887,10551893420373029634070),(889,1085497268072161425),(891,3547457),(892,118761685926023),(893,2028448957264014187361744988487686),(894,3219805),(895,14647165200672710262850),(896,4026925088),(897,14942313105852063088706),(898,15052993570294320398402),(899,3285353),(902,3187019),(903,3318091),(904,31243321878943707634555287773012210295862385197087),(906,58827899002906),(908,927794305971216410),(909,3514703),(911,34155991763780352531103776),(915,3318099),(917,1121523315305160857),(919,3449175),(920,1657386792527724591),(921,3514711),(922,287),(923,963818704137879574),(924,2434136767347830231678982132613144),(926,17594266632214),(927,1292583126337929242),(928,175932330164280),(930,3514715),(931,270242368740130842),(934,247616118703174372530829410332),(936,1035908187906162790),(940,4464621025927824343072),(943,8855405529915917942896),(945,13825064993),(946,1121530463204606041),(949,517973337956999210),(950,9150666051479267893455),(951,72845344589573134576918664),(952,66496823744058005826723980),(954,80273610948714),(957,3416427),(958,53332488683552),(961,9187523502580377649304),(964,12618392664777339625542),(966,868385),(968,111830102944390724457275474),(969,136345482371159),(972,3416435),(973,303),(975,10551929453568162258970),(979,64685206127272410331078795),(982,3449191),(988,463901001410535438),(989,91812442529834),(991,12766097217358364532767),(992,737313),(994,69823362090945329506803735),(998,136903627759817),(1001,101167352111273),(1005,13356478600509177323550),(1006,69823399137573463825432678),(1007,369),(1009,10470228001),(1013,684627416971264024),(1014,544997684231733304),(1016,1589821252104241226),(1018,136351656124446),(1027,16617195854583186365523331486006263823),(1030,12987016787981905428497),(1034,62126165450784),(1040,1121528812863414441),(1045,14564319433),(1060,28723388447),(1062,819735405792378934),(1064,74962293182703809349656776),(1065,14362001441),(1068,80273610948698),(1072,34759864332729215900639257),(1076,12987016787981637378080),(1080,277330306866150144393750085666),(1082,9187577558973267247304),(1084,123314123386405015691821122),(1089,432),(1090,8892375604000712237256),(1091,12765628834200420999199),(1095,1080977166776877137),(1098,104579684274942151886290970),(1110,199017712181283),(1115,1288082275288080416),(1128,24832032869),(1130,684596627222290455),(1134,53332220182560),(1170,856711332602670283501880361034),(1171,3221487645),(1172,12322934001327489499206),(1173,463919145969901590),(1174,420),(1175,125359158403281),(1177,2629919),(1178,1117019159009239136),(1179,9150666050919712808993),(1181,1085463728604979342),(1182,1288079523354763286),(1183,1288165840923664406),(1187,108208048162776981355307078),(1188,1026940026482163865),(1189,1585320401054597151),(1191,126450682552347),(1193,65289927079803932852248712),(1197,3088695),(1198,96723216235194864068059168),(1199,131948911779867),(1202,62871558931738411075223692),(1203,1080943081916342302),(1206,3481959),(1208,8486326530506415587462),(1210,544999334170386520),(1211,1080977166776803358),(1212,8486452642841458229398),(1213,1121528264047395029),(1214,58830449360938),(1216,544997684231667760),(1217,1026937277300465809),(1218,11142297321521979711530),(1219,58827899027503),(1220,1441214006924009504),(1222,1630362445917470767),(1223,2482463),(1224,131951865233469),(1228,8412683683694915035271),(1229,1288079523354763278),(1230,1288082825849069582),(1232,1360145914559586318),(1233,1360182748198977550),(1234,1179681),(1235,1117025214175510701),(1236,124523824041332732282142752),(1238,1396182408629731366),(1239,113648177709826068980858976),(1241,16443138194),(1242,1441218403963764753),(1244,14508844018487257410519054),(1245,2629947),(1246,8523422700980246069390),(1247,1044962122311065775),(1248,1121523864993988761),(1249,26391433527334),(1251,3514721),(1253,1639371844329496620),(1254,3481935),(1257,32342123342444149682331662),(1258,963203791195251657568768147473),(1259,116009685147786),(1260,3416379),(1261,114363102494918),(1263,1040449725382910154),(1264,3481903),(1265,2547999),(1266,136123914014982089956113005037780050460678),(1267,972895730905047175),(1269,3547439),(1270,247611886577231386005752512543),(1271,123324084731801904668377107),(1272,1040432131183337622),(1273,136351656443961),(1275,14315123807345938333762),(1276,824241204979908742),(1277,3416411),(1278,96725502798220954324770848),(1280,1117024661197946937),(1282,1035949424760234190),(1283,1040432130981970062),(1285,1035891143059628115),(1286,1288142749568458784),(1287,126454307012669),(1289,13208413754460270542886),(1290,1288072926217846801),(1291,8855473083357954695207),(1292,63228831621150),(1294,126451555524704),(1295,65289410557456870878118033),(1297,118211795427475),(1298,1245217),(1301,66524144861216),(1302,15435874337),(1303,3481969),(1304,355810211233259542),(1305,7600490947915175641102),(1306,3449203),(1307,113812742193290),(1308,833263249520951440),(1309,64987400504012844940984455),(1311,65289669010057027776749704),(1314,12214255649),(1317,819738701105192983),(1318,8486497688185728516296),(1319,13208332681418425950255),(1320,1360145914492403726),(1323,96218408665226),(1324,12322906976431257542726),(1326,64986515114354248252702858),(1328,1085492868750647503),(1329,8412683685340961161351),(1331,26296202859679909463449626),(1333,103915594293390),(1334,576949579437753854169768378502),(1335,1414193508939915290),(1338,1085481323139809415),(1339,12987016787981636993041),(1340,1288047087694618646),(1341,48384350666774),(1343,1121528813870096557),(1345,8296332496021207130562548075782162),(1346,16443400338),(1347,131953073455153),(1348,101167351906355),(1349,8486470663288824971398),(1351,8412692696942356586638),(1353,118211594215559),(1354,136903359135890),(1361,1504253408134668358),(1362,131955220938833),(1364,262466865186225991416331452422),(1365,932353984919879819),(1366,792711609139134497),(1368,100617461899411),(1371,16617114724944771795730637837180223498),(1373,2028466290842674116885172300431366),(1375,916185041101089603360561643547),(1376,1121528813870252208),(1377,127008023109798),(1381,53330005327897),(1384,13577312604388730871887),(1385,1085494518957400233),(1386,6752256010987332444249),(1387,1035925232752582790),(1388,1040449725516931207),(1389,1288115257482665998),(1391,15089733908563597942790),(1392,1657386792259289135),(1393,14508844018487257410486286),(1394,114363102478471),(1395,932356186828890247),(1397,8486475169637500305608),(1398,8486466158589753508040),(1399,13577312604388260962351),(1400,8117288054694178029595),(1401,96768433111086),(1403,544988887132012576),(1404,13208413754460270772294),(1405,544988887400448032),(1407,1121528812259319953),(1408,1121523315976364201),(1411,1121530463808970968),(1412,11585037213480861949983),(1415,1080992019110232231),(1416,1558296054712582175),(1417,74961333870937287085834423),(1418,500915750973232424705161973518060919259202),(1419,14315123789751940145186),(1420,11437373169657520209951),(1421,114363101437967),(1422,73752592536779443454320793),(1423,100949475365906288218857546),(1424,1040450275608510671),(1426,10551893412126692425745),(1427,11806425144171730042905),(1430,72846488431799447536992288),(1432,1121528813870252237),(1433,4026990640),(1434,436899197539975197),(1435,544997681010171936),(1441,9187564041576308662476),(1444,1441214007192444960),(1445,118207567044679),(1446,1026919682631098536),(1451,11806956639300933353504),(1452,1666466560019808338),(1453,100059182391339),(1454,1288108665379086368),(1458,1288115257482666006),(1459,10552186154348875866134),(1461,2068998919981883390543564107759622),(1462,10552465377525772836886),(1463,10403070095),(1464,13826089103),(1465,481935743771099215),(1466,14905419600110645796898),(1467,901329760518984575619112189995),(1468,819754099772031030),(1469,990895282450432033),(1470,131951059410974),(1471,1085463729074946190),(1472,34458149440711615975153682),(1475,564565645203929936007949082760),(1477,122105197364106410166902818),(1478,125359158263965),(1479,972895730301067417),(1480,113256140496911),(1482,1080977167783157775),(1483,132502963167313),(1484,11142315362309238030383),(1485,932356186829086859),(1486,96768164479022),(1489,222108463186019),(1490,968389381894381703),(1493,1630361895557636173),(1494,12765628834200420605963),(1495,8855486620551492485288),(1496,1121528813870317781),(1497,127008761258150),(1498,1040450275608289415),(1499,12618036865563303231567),(1500,6040182827),(1504,118761684885527),(1505,79170877399087),(1506,1666395641519685651),(1507,53199119357155448965939336),(1509,100616455241874),(1510,136901546647641),(1511,136905572950073),(1512,262471398731836522570574807046),(1513,12618090908207934595091),(1514,9187564032779745624237),(1515,1121521666105204940),(1516,262466865186225991416331493382),(1518,1121521666105114777),(1520,75264155639668449299849369),(1521,136904768413877),(1523,7674638247921580048399),(1524,911193692718559914615343013959),(1526,63225609928730),(1527,1121523315305275561),(1530,1044962122311327951),(1531,1044962122311000233),(1532,66496823744058005491163275),(1534,1035927976699158551),(1536,97318524526625),(1541,112443752355270242096283730),(1542,136349642858526),(1544,10551947485560401297439),(1546,1040432681274703918),(1548,1040432123062132782),(1549,12987016787981905813536),(1550,9187564043226314367183),(1551,1630361895557480459),(1552,14564352146),(1554,1040449725315375251),(1556,810745251450986526),(1558,977399328853983289),(1560,435807790716356108556700885127),(1561,1121523865061097589),(1562,972895730300936330),(1564,1582191371073917348503010435743750),(1565,96218677100583),(1566,98416425255046),(1568,1040432681274695830),(1569,788210208669253766),(1571,53330340937759),(1573,1085482423053713424),(1575,1630427866859126826),(1576,1040455773166624934),(1577,1040449175492542598),(1578,1044953873154768926),(1579,936862535235281035),(1580,13651113095329869389879),(1582,517963990832963606),(1583,968375087236817043),(1584,1396179110161997862),(1586,8486326528305781686415),(1587,2951834862555523956750),(1588,1121528813870399654),(1590,517964540790104090),(1592,424),(1593,12322785372643577421855),(1594,108208048433055081740124230),(1595,12322906976431257542670),(1596,1035947225669755014),(1598,113259361722383),(1601,1288047087694618638),(1605,12322934001327489499150),(1607,7969808679346279465096),(1609,98967590600734),(1610,113260167282749),(1611,8523413693231168536710),(1613,100617193644201),(1614,1116976276981891161),(1615,117657945956491),(1619,1035927977571672118),(1621,788210208870621214),(1622,83568923975735),(1624,1085466478122491934),(1625,11142090152090762821673),(1626,1035941169831927838),(1628,13577348635934797389871),(1630,1099008064873668765),(1631,1085466478122246174),(1632,100059182260251),(1635,1121528814205984944),(1637,1896078671618916402),(1639,1121528813870252205),(1643,411078048925822023393198867443441444667426),(1646,64986515114354246910296094),(1647,8597218685024632193230),(1649,96768768655499),(1650,101167352152230),(1652,69521130766659259036942470),(1654,8855364996965891448886),(1656,1121528814205788361),(1658,13208386729564038815782),(1660,1396163716931960851),(1661,15906463915),(1663,1612345298024603689),(1664,8486470661086043488339),(1668,614091105974070521880817033358),(1669,544988887064903712),(1673,932341339932188702),(1675,75264524664630714949877934),(1677,8412526041763293757582),(1680,13355924648408021327914),(1681,7600851288121161212048),(1682,62871780364736984255660168),(1684,13651626505687120887838),(1686,1026919682631073959),(1687,13872496542763753201720),(1688,1012654900665982928595003260938),(1689,1085463728873414798),(1690,62871780292669494613074056),(1693,968374535332282392),(1694,1558295504352788511),(1696,1040432681274720431),(1697,74962256293718160435437736),(1698,1396179110161997846),(1700,98967590600810),(1701,12765664862997775466527),(1702,927840490828922958),(1704,828762948898177171),(1705,10469236763),(1707,75264524642109965081100456),(1708,113256879095883),(1709,1040455772025577647),(1710,98967590600800),(1711,12766061192959392145439),(1712,792729753228730503),(1713,103370795438902506085302294),(1719,15827824379233628250182),(1720,3367548648892260790728930442054176270729756678),(1721,12765664862997775466522),(1730,1121528813870317752),(1731,10470162465),(1732,132502694854686),(1733,963870381855465495),(1744,411078048925814595148352666896638757109794),(1745,2069053383298060412922936460328966),(1748,932341891634380939),(1749,8523413693231168536719),(1750,14351864145615215878150),(1751,1121530463808970936),(1752,66498483964537087903039633),(1755,117570471175457090184601610),(1756,584374197137547170308611612812),(1764,112443752355270242096021554),(1765,10884029392041627942946),(1766,9187577559522083152025),(1769,224307486441571),(1772,1414189110893363247),(1776,1040432681274704047),(1779,3948013085180605751313),(1783,503637843795665278203456558679590902759458),(1785,65288783476248604570755222),(1790,13872496536165609562167),(1791,13208332681419566997542),(1792,1117005969499996217),(1796,13651108582384393183287),(1798,7674566190327541407759),(1800,14942272563556993163270),(1803,1026919682966642856),(1807,131948911910955),(1808,1414163271698866205),(1810,98967590600794),(1811,136903694672053),(1815,10552618535647231336462),(1817,1040450275608486038),(1821,8892371093253386789040),(1822,7600743167640612773912),(1827,1040455771018895529),(1830,11585361481452877111327),(1834,100949475365906288218857486),(1836,1360149213027319846),(1838,131948912320545),(1840,116010759012502)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2387273 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7c442085970c65 0x15946288c1d17ea 0x112469d813b108a 0x6a4375806113be) (w 0x1f1c14e81330052 0x10ac0718d1301f2 0x38c24b413380f6 0x19241898ac28277)) (q (w 0x303401d41a990ea 0x34ec42081a9108a 0x12ac0958a25106e 0xee09d84cf071e) (w 0x202429387f10a1d 0x16c0328449030a 0x724223844507d6 0x1bac26984770266))) (q (q (w 0x20dc07184cf13ce 0x12a4256812b144a 0x315a099c13b106a 0x1bac269813308da) (w 0x38c09d84cf13ce 0xee07184950076 0x4ce04d89830881 0x4ac0808a2501b9)) (q (w 0xa5c2a4413b8076 0x6f60eb828d0642 0x111a0eec0810085 0x5ac39f413b8276) (w 0xfac3ea8b6703db 0x4ec0d6847703ba 0x776080803b0256 0x1f540f6c1ed1279)))) (q (q (q (w 0x354c0e48924846b 0xace20c84770a3e 0x65c199807f035d 0x1bdc353837d0336) (w 0x23843fb83651106 0xd8415988ab10ae 0x6b4380407f835a 0xa5c11a805b00fe)) (q (w 0x279c62180670522 0x77407c80e3099e 0x4ec1f5812b035a 0x1fe08084770076) (w 0x275c0ea81bd014d 0x6b403f807b00c2 0x279c01d80e30202 0x1fe09d812b099e))) (q (q (w 0x11b407c88150ebd 0x279c19084451886 0x6ac06e80e3099e 0xec07181010fd6) (w 0x1fc09584cf13ce 0x21d41798142814f 0x2b0c07c8a250956 0xa544c1846d08d6)) (q (w 0x4ac26789e7088a 0x1fc04d83130642 0x29c03380d7014e 0x165c57040a78276) (w 0x2874090864b12be 0x1cf43c78a350c2a 0x3e4160817d125a 0x40414a8ac3062e))))) (q (q (q (q (w 0x112426789e708ee 0x1a1206ec4ab0056 0x23ec47b88f30b32 0x7c4587864b05e6) (w 0x50c0d4876c8287 0x12ac26789e701ba 0x11b42358a250aca 0x4ac01d84451306)) (q (w 0x19c03f809b014e 0x1cf201dc0d70276 0xec0eb407f9aa6 0x38c26789e7014e) (w 0x16c03281848077 0x38c01d8496814f 0x37606b81328077 0xe41cd84770459))) (q (q (w 0xee01d84d30202 0x111a099c1c517f1 0xa401880070802 0x124c1c9803b026a) (w 0xb3c30a402981c6 0x28d423b802b1432 0xec416883d125a 0x11d409983568063)) (q (w 0x36a209ac82f1072 0x94c03281350a2a 0x4c410b8d131736 0x12a46288c35005e) (w 0x7642bf8565095a 0xec07181010062 0xc601484d3099e 0x17a09ac1ed112d)))) (q (q (q (w 0x17e2b282170a2a 0x7b4476832900dd 0x37341f589a5026a 0x17c10e821b1736) (w 0xe4c4ed8c3508da 0xd3403f405f8afe 0x26c22380650266 0x4c44ed805f08ea)) (q (w 0x11dc0808c35005e 0x38c54280310076 0x15fc25484ad0726 0xbe01484cf09a6) (w 0x28c02fc2530529 0x2d9c0998b6480ff 0x29c02a8446826b 0x9f40ce4055830a))) (q (q (w 0x67c52280551aa6 0x1745554055826a 0x3e4247868100aa 0x404003813100fe) (w 0x12a425680e30062 0xbc26784d30afe 0x332a018c03b0052 0x1d442af892d059e)) (q (w 0x1004573884d0eea 0xe4c07184770062 0x314426784d30afe 0xec2b28029005e) (w 0x25941cc40298056 0x26c06e83ff00b6 0x2052017c0d71306 0x17ca018c8410fea)))))) (q (q (q (q (q (w 0xe4c24a403b8496 0x16e06b839880ab 0x266202ec0d71291 0x35c008407f81ae) (w 0x3e06b800e8023 0x2f5a005c0d70015 0x35c497409b81ae 0x37606b8bdc814f)) (q (w 0x298a071c0d71719 0x35c4de413181ae 0x4ee06b8a8e826b 0x2d320a1c0d714c1) (w 0x35c34341a981ae 0x6b606b88508357 0x346a0dec0d70821 0x35c0e941d581ae))) (q (q (w 0x4f606b813c83a7 0x260a0ecc0d71c2d 0x35c69641dd81ae 0x85e06b8b4283db) (w 0x17da10dc0d71109 0x35c684421d81ae 0x94e06b82b0846b 0x3aa13ec0d7170d)) (q (w 0x3d40c140d781ae 0xa462668c7881d7 0x38ca158c30700f1 0x34f2159cb210052) (w 0x20bc20c83830702 0xd9c71042b79156 0xbe603d854885eb 0x5a604481690331)))) (q (q (q (w 0xc0e15b81031a61 0x12d462e8617179d 0x42439e43078d1a 0x6a2189c7f9106e) (w 0x136430a431f8676 0x24cc1be43398b06 0x186c43843498332 0x131a1abc47f08d2)) (q (w 0x9b4406435f81a6 0xdc410f41c38386 0x1bb44ae421f856e 0x380440a426d82fa) (w 0x226c31b4379918e 0x24c14181cb0562 0x31c44f088831462 0xa7c3fa82b1856e))) (q (q (w 0x19b21c0c379102a 0x24615b80910116 0xadc1e7804f1b6d 0x2c5c04882851082) (w 0xc2451580cd05be 0x285c4908a01061a 0xe04482886b1146 0x2784496867d06f2)) (q (w 0x4d2048c26d18e2 0x745b5426d8202 0x8b4272804902ca 0x120462e80430e7a) (w 0x2a8c37d4165856e 0x173c28c851f0092 0x120427584e31576 0x37fc4314309856e))))) (q (q (q (q (w 0xcfa0e8c1cb03a2 0x342c422433f89ce 0x94612880de86f3 0x113c0b48db70595) (w 0x123c46e877d0d02 0xf340204381856e 0xe0e15b854b0596 0x33921cbc2b7156d)) (q (w 0x278c0cb43999aa2 0x14143b6439d8616 0x10c446e43a58566 0x7fc33b43a994f6) (w 0x46458c830f05ca 0x1e6c4d041ff856e 0xf8e07c891907bf 0x278452886c31385))) (q (q (w 0x2462208c2b718e2 0x31dc48c44198abe 0xb3c1ce441b918e 0x2ddc690442792be) (w 0x1f4231443187e2 0x1bfc6db872102d2 0x10ce15b85230596 0x19da002c2b70009)) (q (w 0xadc33c4435856e 0x117e15b8b148883 0x1c0a231c2b70e99 0xadc4fb4469856e) (w 0x11c615b870488df 0x19b223ac2b70d5d 0xadc3384483856e 0x124e15b8a82890f)))) (q (q (q (w 0x2b7a24bc2b70e21 0xadc0fe44ab856e 0x12be15b8d7083fb 0x36da207c2b7081d) (w 0xadc6d644b7856e 0x130e15b85d6897b 0x3842265c2b70a51 0xadc0da44cd856e)) (q (w 0x133e15b8636836b 0x18ea177c2b705dd 0xadc4f244d1856e 0x5e15b801689b3) (w 0x1ce2275c2b713d9 0xadc43c4501856e 0x126e15b849a8a1b 0x1b52294c2b71871))) (q (q (w 0xadc1f4452b856e 0x6be15b81ae87d3 0x2c2298c2b713a9 0xadc0c540b1856e) (w 0xb2e15b82ca8317 0x6ea02cc2b700b1 0xadc0b841bb856e 0xade0bc8d5282e3)) (q (w 0x126a299cd610b41 0xd4c14041a7834e 0x66429cc37b0937 0x220c34086f713d6) (w 0xa744d14543891e 0x284a2abc0f90f8e 0x31c22acc7ed1696 0x220a2b1ccf512da))))))) (q (q (q (q (q (q (w 0x1034069456b899e 0xea402140d38796 0x844050893a8753 0x84415a868a8aeb) (w 0x15e604e893a8aef 0x307a097c12f0261 0xb1c175413187ea 0xd8c198861d01de)) (q (w 0x1adc24384750d52 0x13c1ad40ef8402 0xc1439e404f86b2 0x28d408642c78b56) (w 0x1e42af836512da 0x28ac3808c71125a 0xbae43589051232 0xc161938109084d))) (q (q (w 0x1b1c1b2804b0d75 0xc9416785ab17da 0x27f426c435b8646 0x1b1c37686db049a) (w 0x15ee0be888317da 0x21ac482891305d6 0x15ec27545859232 0x24142c283a5118e)) (q (w 0x15ee2b2891910d6 0x23a42bd836501bd 0x109c08a83051006 0xb3c4af8a670072) (w 0x15ee2418674860b 0x166e038836b0319 0xd622d7c5eb1489 0x19f43418d4506de)))) (q (q (q (w 0x16de167892d1106 0x123a2ddc1f10b21 0x315221dc3a30876 0x26a419084df0b2e) (w 0x5f403c8667036e 0xb8c1ea85a88b7b 0x1d5c1bd837d10d2 0x4241ce45a98dda)) (q (w 0x65e34e81968213 0x3102084c32d0211 0x12c29442338466 0x281c03d8348865b) (w 0xa5c67281d90642 0x4222e1c2111936 0x26ec0b64109859e 0x12dc16545d794de))) (q (q (w 0xa7c56088c68bc3 0x102407d45e7852e 0x123c38d844b086e 0x16c615c85b0886f) (w 0x15060cc808f0a81 0x2bbc27884f50985 0x1d843cb88690a1e 0x114c049829f099e)) (q (w 0x66421985408a1f 0x120c16544338e7a 0x17ce24386908a83 0x5a44cd893d011e) (w 0xe04277846e8bef 0x123c3408169096e 0x113c22984328bf7 0x123c3a286810896))))) (q (q (q (q (w 0xd9411082aa8867 0x5b451589ad06c6 0x181e1e780f88c07 0x18260948037191d) (w 0x166e079859b0021 0x3fe07f840709ad 0x7ec2ac81010619 0x101e1ef88f4861b)) (q (w 0x2ee06184230175 0x28fa306ca5701f1 0x1c402d800b0772 0x67c34d43b980e6) (w 0xee2309ca25134a 0x18240aa814f01ee 0x289409489a5006e 0x3fa1dcc19f0c26))) (q (q (w 0x1f8c6c38129006e 0x3fe004819f0772 0xa5c03d83df0f19 0x2f404e80f9018a) (w 0x174039819f006e 0x289407f89a5069a 0x269401b8a24813b 0xa5411b81d881ff)) (q (w 0x15402d41d98526 0x3dc00483910df2 0x3fc0cf8129029e 0x260202ac34d144a) (w 0xf0405d8a2d052e 0x3fc224819f005a 0x4fc02e850505aa 0x289402a84ff037a)))) (q (q (q (w 0x289204ec09d134a 0x2404e8c21174a 0x774221405580aa 0x2ee26f82b2813b) (w 0x5440a7803d0475 0x17ac1b784b881ff 0x108c3b884948253 0x3a0a7c393083e)) (q (w 0x4ca11dc36b06d2 0x39c24a413381ee 0x1043c6414f829e 0x1d8c3e084490736) (w 0x67c0a784dc8723 0x289402e84ff069a 0x2ccc14b8aac829f 0x614194836116de))) (q (q (w 0x4940a28a4500ae 0x67c0a781470256 0x141416a8391069a 0x289402e8423014e) (w 0x12a45788128814f 0x67c26d84d50202 0x3e20a2c0f70056 0x29c2bf41478516)) (q (w 0x79c03581450722 0x29144d2834d00aa 0x28941c880a7171e 0x51409284da828b) (w 0x29e5128391014e 0x197458e802901fd 0x34bc2e8861701c6 0x5f43c787a90966)))))) (q (q (q (q (q (w 0xb5409087f50b32 0x289407b89a5033e 0x28b472e81b3069a 0xa6159805512f6) (w 0x284a07fc2b312f5 0x1cec0f884f9079a 0xb8412182d10516 0xdcc2d58187029a)) (q (w 0x2bc050829706e2 0x24dc49a80f90a36 0x1ea43d680ff05aa 0x5ac0be892d0f1e) (w 0x216c477883711ee 0x12641598a2d0052 0x11b423581dd00ba 0x26943e0813708ce))) (q (q (w 0x29c22484bb144a 0x29e05080f88053 0x28423c8cfb1a65 0xa4c1328294815f) (w 0x7c401489a50142 0xe6c057813f1426 0x1eb40508443088a 0xb5401489a5125a)) (q (w 0x3844b840af945a 0x3841868a4481c3 0xc842df8605027e 0x254c0a8803d016a) (w 0x67c0f5812501e6 0x220c36d834d00aa 0xb544d2892d0f5a 0xaa05ac0f9145a)))) (q (q (q (w 0x291419081fb18c2 0x49407980e102a2 0x38607c8055033e 0x25c4b88e4d106d) (w 0xa5c5cc8a450256 0x79c03580c10f1a 0x2bc07c80b501c2 0x220c4ec89eb0db6)) (q (w 0x269402a819f07ce 0xb543e0834d0052 0x9f40f340af945a 0x2bc1c6803f1a6a) (w 0x269402a819f069a 0x2be430f40af8052 0x1dac16f81f506ca 0x2c242c887150abe))) (q (q (w 0x27643c6802b0496 0x5ac49687ad07ce 0x2c4c42d88370736 0x16c20287c1012e) (w 0x3e402a850309fe 0x2d60578a2d05aa 0x1e345cc8e0d14a1 0x27ac05a8a4503f6)) (q (w 0x28b40cf80f91106 0x140c27f805b00e6 0x2bc1a68029134a 0x5dc1b48010816b) (w 0x30409e803d1802 0x79c05a80a1017a 0x1cc02a819f00d2 0x269428184ff00b6))))) (q (q (q (q (w 0x2d6057834d0052 0x3cc07380e30309 0x2d4148802f03ce 0x140c1a6805b00e6) (w 0x1540cf80af09fe 0xdfa017ca25134a 0x30ea057c479071e 0x4fc21482db16e2)) (q (w 0x1740d580e300e6 0x79a05ac4ff0a06 0xa5426d8099024a 0xb6c57c81f10736) (w 0x3e405a80af027e 0x1724121824b0ba2 0x1e342af83f107ca 0x1f044d2834d00aa))) (q (q (w 0x1eb41f3877b05aa 0x2be3b18a2d125a 0x2ba05ac67b08e1 0xac512802f0052) (w 0x2f401e823a805f 0x6140c68b6f015f 0xd343e680e281c3 0xc8425c8a4481ff)) (q (w 0x52c32681010256 0xfc2bf827d094e 0x3fc5268a05071a 0x26941a680550056) (w 0x3fe0cf8a250a0a 0xc8454a8cdf1381 0x4040958a450972 0x4f628280550296)))) (q (q (q (w 0x288c5458a1f0921 0x15409e812501e6 0x289428289a5069a 0x16c0738db0827b) (w 0x4940798a2309ae 0x2a141cd8c74828b 0x15a0a7c4d709b6 0x1eb40a781410476)) (q (w 0x1e3401e855f125a 0x1f340a281e71a6a 0x26941a68055027a 0x3fc5128505145a) (w 0xac014802f033e 0x3fe2818a1e805f 0x147c2e4849d1701 0xf9c3a2877b0a3a))) (q (q (w 0xfc421485d1091e 0x342be878d0806 0x1d8c3e08159018e 0x2ac2ed8238827b) (w 0x9c42f58a4513e2 0x2ae1b08055033e 0x1c6c3a282731721 0x16ba0a7c48f0b9e)) (q (w 0xfac0a780f913e2 0xe6c09e80ab0852 0xd843e084dd0ec6 0x56407380e5184a) (w 0x38c0398185031a 0x67c25d80ff00b6 0x288c092800d0052 0xd344d280f3005e)))))))) (q (q (q (q (q (q (q (w 0xbc1db80e2801b 0xd0c5f040ab869a 0x3ce15a80f881cf 0x1ac014819f01c1) (w 0xd3402a800d03ce 0x274a070c0ab134a 0x1e341f1840708a6 0x1ec11d80f90572)) (q (w 0x31405e829704a6 0x1f04014819f0282 0x1ac01782b30ec6 0x269402a800d03ce) (w 0xbe1a680e101ea 0xf4062823702a9 0xa40cf802f0476 0x15400681e700d6))) (q (q (w 0x36e2017c34d134a 0xfc007805b04de 0x2dbc05e80c1007a 0x3d407b802f16f6) (w 0x79c03580ab01c2 0x1540cf834d134a 0x522007c00d0052 0x67c5bd818d16de)) (q (w 0xa407189a5069a 0x340f3806b0a06 0x3c4d2834d00aa 0xfe071834c805f) (w 0x10a42e886c50f19 0x1ac1f3877b007e 0x1d8c07c89a5069a 0xa40f580610132)))) (q (q (q (w 0x13fc281805b0f82 0x269402a800d03ce 0x1ac01780af001e 0x341a689a503ce) (w 0x28940148055033e 0x1fcc3338802801b 0x19344e084df185a 0x28ca007c321001a)) (q (w 0xa7c2b540299722 0x136c09d84dc805f 0x1cf45e085f4807f 0x17bc31a85fa80ab) (w 0xeb2030c17d0eae 0x12aa055c46f0d9e 0x2e5c0a640af811e 0x11a45c540bd91ba))) (q (q (w 0x186c473852518c2 0x220c36d890110ce 0x1582060c4ef09e6 0x149406a8c610b02) (w 0x19ec39384690ece 0x141c18540c583b6 0x123411580c5058a 0x1ea448088670182)) (q (w 0x1b6c1f3879902fa 0x13bc27984df1106 0x30612f84e711ae 0x165c2f686051231) (w 0x3162248297091a 0x23140fd82b31221 0x2c422d844b0556 0x186c10f83b10442))))) (q (q (q (q (w 0x30407d80c50c5a 0x1b3446b80df04be 0x240443384e709de 0x5f43d486ed0602) (w 0x1642058c4df0c56 0xc3a060c01b003a 0x89c65940c5859e 0x444260849281ab)) (q (w 0x3fe15780f881c3 0x335a00bc049002d 0xd941bd412586ca 0x4f614b85a08277) (w 0x50642481bb1add 0x74024840d06bd 0x10c3be87330796 0x237c2478a7b0e7a))) (q (q (w 0x317442b88e10e6e 0x22fc42780d28293 0x741d4877d11ba 0x131c39e80430092) (w 0x5a069c48f0e66 0x32b434b86810dda 0x123c0be873d0086 0x5e42b88e1112e)) (q (w 0x1ccc45e80d30991 0x23ca069c48f1256 0x34e06988c30752 0xf2c11e86cf0595) (w 0x1df446e87330a7e 0x32d453d414f891e 0x2dfc07c40d381a6 0x5665d6848282a3)))) (q (q (q (w 0x2240cc80510875 0x2a8c2278bb70766 0x45c353872f139a 0x24b4638877d11ba) (w 0x6161d1892b1106 0x6ae10184350d71 0x6620ddc16b11bd 0x1a042ef8d7317b2)) (q (w 0x14620f3c48f0e8a 0xdb41f941eb87de 0x37ca11bcd45043f 0x7ac2864239868a) (w 0xafc6a141eb8a9a 0x11fc4ad8c60847b 0x46406242658b2e 0xe8c5518496818b))) (q (q (w 0x13aa138cc1b08a6 0x22f444c8119046e 0xf9c4ec885b11de 0x2f211bc8830db6) (w 0x1d644204273852e 0x110213ec8450fea 0x177c2868111022e 0x2eb2145c14f02ca)) (q (w 0xa46247828b0e8a 0x2394505891102d6 0x199c489429590c6 0x7440c242b99186) (w 0x20f215fc92d0f5a 0x45c0ac4295852a 0x12042ec82cb0222 0x24fc422891d10e6)))))) (q (q (q (q (q (w 0xe427284e70f26 0x239c433814082b3 0x21ac0a088e8858b 0x25d417282da85bf) (w 0x9ec23482df07c2 0x1eb4162855f04ea 0x1df446e840d125a 0x120c2b7846e84f7)) (q (w 0x15142af808f0b06 0x9c45518bd307ea 0x306c1d18b1f08a6 0x117446e41d183a2) (w 0x7340e5828484e3 0xa2c0c786c685c3 0x123c3a288991982 0x12041f3879905ba))) (q (q (w 0x1e7c0b281ba831f 0x234416e818f0232 0x123c1f386810f32 0x22520b2c2c30902) (w 0x4040cb418f8f3e 0xd9c5ab85f10dda 0x31020cbc81911ee 0x372c0ba42e583b2)) (q (w 0x84411982e482eb 0x203c0d388968467 0x1472172c89b1096 0x2092186c0fb085e) (w 0xb3c405881b0c06 0x1b6c37b830d0a4e 0xd9c2eb435f9106 0xb941af88ed102e)))) (q (q (q (w 0x2c9403d82330246 0x27ec34086f70332 0x123c44180f90202 0x17941e7873d07ce) (w 0x48e0158d53069a 0x664080807b0465 0xb9624786810e7a 0x15dc3ea435f82d6)) (q (w 0x118a1b4c44908aa 0x2bdc57d84ef1546 0x15946ad839b06d2 0x271c29d88e10e36) (w 0x6ec1af88ed091e 0x12dc1c1436985ca 0x2434453891d0702 0xdee247868102d2))) (q (q (w 0x21445087bf09ad 0x15b4218890086ff 0xe3625b85fb0f0a 0xc341bd853b06fe) (w 0x6640b489c70c6a 0x1cf4080848f0d02 0xb3c301438f915a 0xe3c47788fb1132)) (q (w 0x2c940c788ad0072 0x27ec21585e502d6 0x123c34083e70ef6 0x9dc44186db0dee) (w 0xe3e091817906d2 0x362c22a84df040d 0x97c25c860306ae 0xca429d82cf02da))))) (q (q (q (q (w 0x237c476889709d6 0xda41c7885711c2 0x48c0bc85e50afa 0x123c4e3871b0d02) (w 0x1ea444186db0dee 0x1e32091c27702fa 0x1f04103c481110e 0x27ec091800d10a6)) (q (w 0x13bc238412387ce 0xe3e04986c686d3 0x214a1c8c12301f2 0x27ec1c8800d040e) (w 0x584102420787ce 0x1adc2d3861906c6 0x121c3bc8471162e 0xa6c00f84410906))) (q (q (w 0xff401080b882c3 0xd54195870f086a 0xa640b08a51050a 0x14e40b381630536) (w 0x14ec21b83cf16da 0x238446f87c111da 0x3e404982e1040e 0x271c37b89eb0246)) (q (w 0x220c3cc86810e36 0x17942be83e7091e 0x105424140218856 0x226c450846f07e2) (w 0xe34247868102d2 0xc341bd85230a76 0x5a445689c70c6a 0x1a040cc808f0e7a)))) (q (q (q (w 0x8401540b9891e 0x2a60548bca8043 0x37841468213063d 0x48e15a8211041a) (w 0x2f420b0c07b04d9 0x31b40888d7305ba 0x23409a80390902 0x1e64080807b010e)) (q (w 0xf9c2f786c70e8a 0x1e2103c16b091e 0x103c0ed8b75066a 0x1c5416982c906ca) (w 0x1b1c07c86831612 0x232c46282e51106 0x8445f884f02e6 0xa2c62584428427))) (q (q (w 0x12046b982dd07d6 0x20409a803911a2 0x1e64080807b010e 0xf9c2f786c713f6) (w 0x3e4010816b0afa 0x1362040c21306be 0x4541b28221049a 0x175c5158bed18c2)) (q (w 0x224c70085ef0d8e 0x213c0b988cb118a 0x84e44186db117e 0x23740dd805d0625) (w 0x21471d844908ca 0x594159851509be 0x20410985650afa 0x2ec01c405d8042))))))) (q (q (q (q (q (q (w 0x17bc0b086c68103 0x295c2fe848a8177 0x5861088a07046a 0x295a02ec05d0055) (w 0x1a2c3d3829705f2 0x11b414b8e3a846b 0x92c4f587d504fe 0x7c407c88830a56)) (q (w 0x15944738c511ab6 0x9b647088570776 0xc8416b87c50469 0x216415783990022) (w 0x58421e80a30d16 0x356c4df85f91766 0x844052856515a6 0x1ec528401184da))) (q (q (w 0x5862ca844503e2 0xb0437e82f50a59 0x7c4102831b0d6e 0xc8419883350822) (w 0x2f2102c24b0602 0x131423d82050da6 0x44408b81610736 0x342c0a4840d0202)) (q (w 0x11b446f81590efa 0x1a0c3ea87330e8a 0x14ac24789eb0d4e 0x3e42b288e71106) (w 0x15f413680390022 0x22ec47688e110ae 0x46015802100ba 0x2fd426f81f104c9)))) (q (q (q (w 0xd5a102c2b318a2 0x1e4c6fe833f07a6 0x23b4194885711be 0x1ea40b6837d06ca) (w 0x1b6436889c70dda 0x159410280391632 0x8445d85e50afa 0x225c16788ed0652)) (q (w 0x46015805d0022 0xdc428f8b1b1341 0x220c38a874513d6 0x11b40dd878d091e) (w 0x843b1857501f2 0x214c3e08481134a 0xac00881b3001a 0x4640dd81288043))) (q (q (w 0x344298021148a 0x4601580110366 0x860b5835f0c0d 0x105202ec2e501f1) (w 0x17cc386824b07f6 0x27ac145867519ae 0xcdc198833506ca 0x220c2ef8087011a)) (q (w 0xbc40a85930bde 0x232c1af80f9053e 0x8446388bf109e 0x860b583010afa) (w 0x22f402ec3cf00b9 0x2b52010c16b0042 0x3e401c812b0422 0x199c1ee8d0b193a))))) (q (q (q (q (w 0x23b447488df08a6 0x8600880211176 0x12c15384b70ce9 0x1b1c2f7836506c6) (w 0xb3c2d583d709d6 0x243443988a71242 0x13cc1c0420582d6 0x12b402b406180c2)) (q (w 0x135c1db8145092a 0x1842134145838a 0x228c43589051402 0x2aea030c011040a) (w 0x2b442b7862d178a 0x10449482dd0986 0x136c26b839b08ee 0x23c08080390546))) (q (q (w 0xdd438d878f0f32 0x342c26f84f309de 0xf9c36385ef01f6 0x114c333848f02fa) (w 0x186008820500c2 0xd240e1807d0bc1 0x38c0a287d10552 0x137c2798101076e)) (q (w 0x1fcc1b08c950072 0x175c15d8759073a 0x224c70082cf0212 0x231c45f884f1196) (w 0x44010816b00c2 0x22415384d880c3 0xd9408a86c71456 0x23dc16785d7073a)))) (q (q (q (w 0x27cc42d88ef11f6 0x5ac03088bd1132 0x512030c0210022 0x1484080810986c2) (w 0x37c3a080390faa 0x3ec26f8c9d096a 0xca415d86f70552 0x28ac2298667059e)) (q (w 0x23a446f88971106 0x8403088bb11da 0x280418240218022 0x11844d440619146) (w 0xa2c01c41c38552 0x40403d8087026a 0x1b1c2f782e501f2 0x8d60b5842b0afa))) (q (q (w 0x996486887311f6 0x23dc43589050469 0x92c0e78cd684db 0xcc41b288d10d62) (w 0x2d2409a829f040e 0x1ec08080f91312 0xb9437b89eb0f32 0x220c1f386c70bde)) (q (w 0x5ac180842b0afa 0x139c1598038839f 0x73c136420789be 0x73e010801104ca) (w 0x5760e7801102b9 0x10ac2be80bb02c9 0x1d6205dc15d0042 0x225c15d83290102)))))) (q (q (q (q (q (w 0x2ec47688e911be 0x860ae80210022 0x2060108011027d 0x1bbc14181010a79) (w 0xb046a080f91722 0xc841b783730b56 0x220c35389eb0366 0x4041cb822c8177)) (q (w 0x8f42ae856704ea 0x18520aec00d10a6 0x45c1a784411ba6 0xa7c37782ff0502) (w 0x2ec0ae80f91722 0x23bc42d88530afa 0x1a9c4f586f70366 0x4a205dc00d1106))) (q (q (w 0xfb405d8a450232 0x60428f888707a2 0x1a9c39987450f32 0x220c24783e718da) (w 0x1d8c3e081bb0902 0x340d988530022 0x120a040c0810042 0x6743a4801d009a)) (q (w 0x40429782d3045a 0x15742b382750c2a 0xb7444186a7047a 0x123c3a2851f0812) (w 0x2ee0b58c6d0902 0xf3400e84e30155 0x1bbc1168c5d033a 0x147c20488830d4e)))) (q (q (q (w 0x31b4240848f0e8a 0x6fc1788056803b 0x2ae1cc831719ca 0x268414080531551) (w 0x740c981170222 0x2ec20480f9053e 0x27ac3a287990a3e 0x220c24783e718da)) (q (w 0x12040d281b30afa 0xb54215800d10a6 0x6cc47b88ef10b6 0x1ccc0508d62803b) (w 0x147c36c80f907d6 0x4643188d4502fe 0x120400e8a4513e6 0xb543e089a50376))) (q (q (w 0x340d988530022 0x146a008c0810042 0x11a200ec4530b52 0xaa010c1db0a46) (w 0x15c427d40118022 0x92c66b40818ade 0x11c430584d08177 0x177c291845d0222)) (q (w 0x22842ec8d0b0bde 0xcc419a889b1096 0x5760b5832913e6 0x1ac64f850901d5) (w 0x281c119825300c6 0x18e108829314ae 0x2a411940a18142 0x10d435e40a98422))))) (q (q (q (q (w 0x1e3c00e40eb849e 0x33c30c8bc4803b 0x12f424184710e7a 0xd943cc86750cf6) (w 0x116422e808d010e 0x164c1f38331066a 0x5fe40a83dd005e 0x3e20c9c45307b9)) (q (w 0x23c26c41cf847a 0x10c15182a70112 0x4ec00e422d89d6 0x24c017401d8dda) (w 0x8ce6ad80f88277 0x231a11ec4d31cc1 0x5fe45f884f02fe 0x23bc47b8b91005d))) (q (q (w 0x2fa4551402f90b6 0x15c456842538826 0x22425b42658ade 0x118c2378c8314f2) (w 0x9fe123835884db 0x8440ebc39903ad 0xa2e1b08714850b 0x56c1b382c705cd)) (q (w 0x66a0adc17d0dda 0x3964435428d822a 0x2bc39e42bb8396 0x43c22040438086) (w 0x2482057c043022a 0x243443988cb0276 0xb5e38c88de858f 0xb96473853711e9)))) (q (q (q (w 0x1bb43a0888705ed 0xb9e247874502fa 0xbc61e78c950e29 0x3e428983f90295) (w 0xb94173832105e2 0x4046a984d708ee 0x123c3a2868116ca 0x237c6ac8d7285cb)) (q (w 0x219c0d3881e85cf 0x3e20d3c8e711ea 0x25c2f181010a26 0x23d4462891d0bde) (w 0xbc6247868111ce 0x3e417ac2e9012d 0x2db447688df05ef 0x144c4bc42f9927a))) (q (q (w 0xc7e26d84d705e6 0xc7c46f88871179 0x123c3a284d708ee 0x30845498bca863f) (w 0xbba195c2f30012 0x348420a85c9011e 0x22f416b8bab0d8e 0x287446f81bb1ab2)) (q (w 0xbe4080831f0656 0x123c34085e505e2 0x34c49e879285f3 0x1502069c48f0d02) (w 0x120404383cb05ba 0x123c39986c70a7e 0x23743be892d146a 0x23940c288ba863f))))))))) (q (q (q (q (q (q (q (q (w 0x144c07c831f10ae 0x1d14340815905e6 0x24b451a88d1091e 0x34c08881170202) (w 0xb9a069c0110072 0x1d1417880d30376 0x34e01c8011091e 0x34a0c2c2c51239)) (q (w 0x441f3877b05f2 0x224c66080b881a7 0x1dec06988971132 0x179424783e70e8a) (w 0x1d140b580b881a7 0x10dc13640b9891e 0x14ec30c80830362 0x23b4472815f0c06))) (q (q (w 0xc0405c885711c2 0x1a040be87570dda 0x24b451a867d091e 0x84c45d41b1859e) (w 0x239c049803a8427 0xc0405c81b111ca 0x22dc59286028077 0x6ec42d88ef11f6)) (q (w 0xc0416782130076 0x123c340817d0dda 0xf9c3bd892d0cfa 0x1794069803b8022) (w 0x172420a82ee8173 0x17bc363801912fa 0xf5425d850081a7 0x12642c1815900b2)))) (q (q (q (w 0x11240a1839b11ba 0xfac1fb8443088e 0x1d143d6877b01a6 0x177c03d80190d02) (w 0x123c2af892d07ce 0x24740b586c70bde 0x243443988ed122e 0xe20d8c5e50022)) (q (w 0x11241de826d9a16 0x6b42008443088e 0x150a0d6c00714ea 0x1ec04f899b1786) (w 0x3e42478681035a 0x440d88097014a 0x104c06941ad8172 0x11ba162c5c91622))) (q (q (w 0x26d42cf82010d6a 0x12642c885831bce 0x11b40a1839b0fae 0xfac1f78443088e) (w 0x643d6877b058a 0xf9c3a286f700f6 0x220c36385ef125a 0x23bc47d88f3091e)) (q (w 0x179450e88df11ea 0x160c28887908287 0x11241cd8afb15ee 0x34c1f58443088e) (w 0x177c3d68a350ef6 0x78c03d892d07ce 0x225c66088a1194e 0x50c0d881ad113e))))) (q (q (q (q (w 0x34e05c85e50022 0x2fb403d828f01f1 0xb3c0b586c71612 0xce20a1c8830d06) (w 0x23940af855f0c5a 0x7c426f80b10286 0x4644d680bd0072 0x1eb451a82970202)) (q (w 0x24b4515806f0cfa 0x440d88329059e 0x14a20a1c0d30172 0x93437684d9136a) (w 0x5f4060810f048e 0x1b1c2f78bed004e 0x216c47788fb11e6 0x50c46f81bb11ea))) (q (q (w 0x2e4215801101a6 0x34e09780968173 0x482097c2d30be5 0x229c07c81010a26) (w 0x123c34082c7127e 0x5cc0c9895e8287 0x64c1e7817e8327 0x199c427814082ff)) (q (w 0x342c273888f05be 0x24b451a803911a2 0x13bc229845e8283 0x2fc4518c1b0a76) (w 0xbd444f88931136 0x50c0bf80f90282 0x5f43c787570172 0x81446540bf8022)))) (q (q (q (w 0x99433a419391da 0x6b60b9895f097a 0x6645f6807b051d 0x72c00f8221035a) (w 0x1bc1b1836503e2 0xca40b689ad052e 0x24407c81931456 0x2e405f8301059e)) (q (w 0x1a040be878f0dda 0x44496867d091e 0x7c41908558817f 0x2a2c0a58e6107f2) (w 0xe8c18441ad85d2 0x6c60888481176e 0x186c12c89fd0d75 0x22644d78bed1456))) (q (q (w 0x4040d88039035a 0x17bc0b480f9011e 0x22f445b88f70d8e 0x216c47788fb11e6) (w 0x2e405f88df0376 0x1a040be87a90dda 0x123c3a287330e36 0x4449687ad0cfa)) (q (w 0x12f44708674817f 0x10245ec41ad82d6 0x646368d4b0222 0x80629284708363) (w 0xa9c08a83631b45 0x8b40b689ad0546 0x218c44f82cf1456 0x5f437688c311fa)))))) (q (q (q (q (q (w 0x3e2102c92d0cfa 0x50c0a082f502fe 0x50605c80110602 0xee05c803b1145) (w 0x11c407784b70085 0x160c5d583a708de 0x72c15182a70262 0xdd427785990abe)) (q (w 0x199c60d820505b6 0x2fc01d826508a6 0x24410981930a76 0x5f43c787570282) (w 0xf9c3bd892d0f5a 0x9ea01dc0110172 0x263447688e90baa 0x614088855f063e))) (q (q (w 0x234414a81590292 0x2940dc80f90072 0x1d143408121002a 0x1dec4968a35091e) (w 0x10ac00880b907ce 0x17a426c40438076 0x2fb4123824d0a52 0x1b1c08a810f004e)) (q (w 0x247449f88a702d6 0x1bb4486887311da 0x246247868102fa 0x11c1f584150a51) (w 0x10ac13b8a37088e 0xcdc097404780f6 0x2054584808702ba 0x3041cd804701f2)))) (q (q (q (w 0x329c0f185ef15f2 0x228444f884b112e 0x220c341892d0f5a 0x10c04880610386) (w 0x440be803b0856 0x93429440478172 0x2c40d68bed0332 0xd8c0e58115021e)) (q (w 0xc2c15182a70eb2 0xca459b816d135a 0x70c02382cf1456 0x10ac021809100c2) (w 0x1a040be86ed0076 0x2e4496867d091e 0x120c23e846e8077 0x221c1cf8bab082a))) (q (q (w 0x22f416b8d590262 0x23d446f848f0e8a 0x7f2021c8ef10b6 0x21c2ea836305a6) (w 0x11e65c85931612 0x11c02fc05f01f1 0x8c03d81f10086 0x2be436382db0736)) (q (w 0x23bc47d88f311ee 0x287446f81bb11ea 0x1eb40be878f0076 0x1dec4418683125a) (w 0x8e00880b907ce 0x244447e88630175 0x10e25e86748077 0x25f2023c28901f1))))) (q (q (q (q (w 0x37241a785cb1396 0xd9433d878b0f4a 0x1864968a3506c6 0x24612382610b95) (w 0x18411582210ac5 0x2c62af80df00f2 0x25f400c804d0869 0xd441a7873d0332)) (q (w 0x76c3d28dc905a6 0x1a041b183650cf6 0x2e64968a35091e 0x6bc21a807d0331) (w 0xaac29881070206 0x89c19781db0cea 0x33416484d08177 0xaa05fc73d0b56))) (q (q (w 0xaa433f40238046 0xa8c26c40cd88c2 0x3be2758089054e 0x1b403e84b703bd) (w 0x3e203ec73d1106 0x45c0ce40a5814a 0x14bc3a484830182 0x19cc5d6827505a6)) (q (w 0x35cc20488f5143a 0x31b43408745146a 0x28b40d2848f125a 0x12040d9885b0022) (w 0x6ec011800d10a6 0xac01181b30f82 0x26c5d8805a8047 0xa0c4c78ada820f)))) (q (q (q (w 0x3e40e48c7d01fa 0xd2c53f82af0346 0xa5c117817b03da 0x2cc42ed841f0846) (w 0xebc08383930842 0x8c63481f10b5a 0x361406b8a38820f 0xd1c10c85691582)) (q (w 0x8c2b281070b5a 0xad45f18d56820f 0x333c56085b1043a 0x13f45d8412f8b5a) (w 0x16b409781bd068e 0x8c2b28107025f 0x506311805a820f 0x1f3c44982a50f1d))) (q (q (w 0x8a4474414385da 0x1043e8415992be 0x146c154850b0faa 0xe6c020c17d0f1e) (w 0x189a0aec5970afe 0x10646e80410982 0x8c324862302b9 0x389c10881d882bb)) (q (w 0x5fc26c814282ff 0x153c03d8089011e 0x1f643e483f102d6 0xa8c28587d50fa2) (w 0x19fc0668a87054e 0x10401c815d0642 0x3360ac80230b2e 0x142c3ea8a590fa1))))))) (q (q (q (q (q (q (w 0x123c03c806d0e36 0x50e190857f0736 0x18d449e80e108e1 0x13943ea87d10f92) (w 0x1d5c340871b09c2 0x123c46e806d0ade 0x50c01c804102fa 0x193432283210c46)) (q (w 0x2a9429a8159019a 0xc4a020c023020e 0x33646e806d8376 0x3864f582e1099d) (w 0x1f5a066c0cd0109 0x1a0445e81bb142a 0x10426f848f11ba 0x26fa020c107154a))) (q (q (w 0x114c6a641438aca 0x26426b875f025a 0x33946ad817f047a 0x56671382110aca) (w 0x231c43589050865 0x4220aec88f12be 0x40440987f30a42 0x195402a85eb0213)) (q (w 0x114c0b985ef02b6 0x231a02ac88f02ba 0x33920c2c95f00ba 0x188c31f857f0b16) (w 0x32540e3826f197a 0x92c4dc874700f6 0xa7c0b98d4d118a 0x3e42d9844908a6)))) (q (q (q (w 0x16d40ac8bb5047e 0x1546768e2701ce 0x61401181070082 0x104083805519da) (w 0x9a431f8cbc8327 0x8440cb85c319ca 0x65e2da8d5d0b66 0x676355878704b9)) (q (w 0x1e5c199832f09f6 0xa7c4dc84cf0692 0x95c0cb80f91722 0x389c0738d5d0ff2) (w 0x23bc42d85b50b2e 0x3ba0cbc8f70376 0x226411686c70032 0x23dc22681970347))) (q (q (w 0x216c47788bd11be 0x64e08380230326 0x15946d581d919c9 0x152c0a741978422) (w 0x123c34085d90bc6 0x65e7138196834b 0x594676845302b9 0x223c0d280f9032e)) (q (w 0x24b451a88d10afa 0x17411b41a58072 0x237c0dd82e70bc6 0x1a043a281a5117a) (w 0x8c0c98039091e 0x8440014193820e 0x114c4af805c835b 0x8fc5f389b880bb))))) (q (q (q (q (w 0x30844628ad90496 0x1cc15e8d4d18be 0x26c59a88130716 0x223c02e81730bce) (w 0x137c2da85b30892 0x3e428286430c7a 0x128a02ec023035a 0x914199832f033a)) (q (w 0x1a8c4dc8349145e 0x1fe44cd844d053e 0x22f446f81bb11ee 0x6765c8885b11de) (w 0x18ac0d680f900ba 0x141402081070afa 0x38f202ec1930046 0x1b4447815d0caa))) (q (q (w 0x141402e806d810a 0x1760c981070046 0xbc0aec31f111d 0x23440428c4101f2) (w 0x40408c81170222 0xe44968149146a 0x64c26f864300ba 0x10fa02ec1070046)) (q (w 0x40c02c84830596 0x23434e89c7127a 0xd2437686f5010e 0x22fc42781730fe6) (w 0x114c22e829f1312 0x56407c81850327 0x8c5f780e7111e 0x2e4414f834882b3)))) (q (q (q (w 0x6ec47b814301f2 0xc84020810702b2 0xedc02d84050c9a 0x8c02e86450c46) (w 0x15602a8cec82b3 0x22f446f81a311ed 0x1540d7c85b11de 0x156020810702b2)) (q (w 0x1d1c35982450041 0x11f429185508043 0x841b2867b08e2 0x1fcc0c98333065e) (w 0xa7c45f884f02e6 0x614229845908ba 0x3e40ce84df111e 0x41c2be862b035a))) (q (q (w 0x1b401180550a0a 0x41c01180550a0a 0x6941a187f88043 0x3e45b6810b0c9a) (w 0xe424786810286 0x137c0ae8a0c80ab 0x2db408b811100aa 0x123c340814301f2)) (q (w 0xe44968a3511a2 0x69430b80c880ab 0xe44968a350c8a 0x4640a4406d80aa) (w 0x15403684df010a 0x8c02e80210072 0x4f42a44021820e 0x26426b8101025a)))))) (q (q (q (q (q (w 0x165411e832100f6 0x8442b28ce503b2 0xc84188841a80ab 0xe6c2bf86230c92) (w 0x178c35189cd0872 0x92c571405d8126 0xc4414f850f0272 0x1fdc4748257072a)) (q (w 0x17442b88e11c4a 0x39c7138bef0126 0x1c7c33d820080bb 0x13d42788333065e) (w 0xe54188829f04ae 0x231c42787f31a9a 0x2fbc02e88bb117e 0x38ba02ec0e71c4e))) (q (q (w 0x1c7437b86a71312 0x252a036c09318e6 0x1a744e38b6d00b2 0x1bb437a8087011a) (w 0x1fcc14f89890692 0x1b4463884f02e6 0x15fc02d839b080a 0x193432283210c46)) (q (w 0xedc02e856f0b2e 0x6ec014405d81ce 0x15407c805d0053 0x2e5434f40559c4e) (w 0x1e2c12e405d92be 0x213c3f9830319ae 0x98c0708093010e 0x2d24398856f05c6)))) (q (q (q (w 0x17414f83951312 0x28bc5b6809b080a 0x1d6c37b89eb0d4e 0x141426f894b0ec2) (w 0x1540d680f90052 0x79a014c3010afa 0xb7445d81730522 0x237426084bf18e6)) (q (w 0x24b451a88d10e36 0x1a045b68111022e 0xbe0178039091e 0xbc07c81ad032d) (w 0xc12014c57d0052 0x228c2f584eb06da 0x257c463886b120a 0x1d4c21b852c805f))) (q (q (w 0x8b405784a1032a 0x215c47088dd01f6 0xadc660816702d6 0x136c2c5829280ab) (w 0x6dc03d8101052e 0x1762cb86c70bde 0x292a036c7df04c9 0xd842908101028a)) (q (w 0x17ac07d822d102e 0x17442b889702b6 0x176014805500da 0x17cc26b80c71509) (w 0x3bc02c84bb0202 0x224047847705ba 0x28d4080819909ae 0x24b446e873d0d02))))) (q (q (q (q (w 0x101402a806d091e 0x174322862300b6 0x84014802f076e 0x16608380230082) (w 0x17ac07d81090e79 0x5cc449815b0caa 0x8401480591176 0x16601181070082)) (q (w 0x23bc45e81a311bd 0x9c462405d90b6 0xa7c15881731126 0xbc02e805901f2) (w 0x41c02080210052 0x1414066402f8046 0x84014802f09be 0xbe01181070082))) (q (q (w 0x6046a588070d8d 0x1ccc34088971096 0x257a02cc48f0e8a 0x1a0402c879f00aa) (w 0x237427284e1091e 0x1760b288ba80b3 0x234402e8059035d 0xbc01c892d146a)) (q (w 0x15f401180210052 0xdf2010c041020e 0xa32014c325054e 0x84015402f811e) (w 0x144c68080388083 0x3e46a5851f00b3 0xf3c3a28101085e 0x5ac24785ef0d8e)))) (q (q (q (w 0x33fc03080be80bb 0x157c3d6877b0162 0x213c462892d07ce 0x8c31588c3117e) (w 0x18fc54483d6811f 0x2dfc32e86010486 0x7541b082af0bba 0x1484713882104a2)) (q (w 0x40403d80f909be 0x1b1c1e788dd01f6 0x5ac047805d0bde 0x317a02ec0230bca) (w 0x1740154099867a 0xe1c3fb405d8082 0x215c2f282770176 0x10dc30f40bb91c2))) (q (q (w 0x24c6ec898d0592 0x251a049c8830d06 0x2ec01c82bf0746 0x1c04048809301f2) (w 0x2c467f832100c2 0x179431588e70abe 0x1bb445d88e110ae 0x1eb4247868102fa)) (q (w 0xf9c3bd88e5125a 0xac02e80410046 0xf144bd857e80bb 0x24041f440938792) (w 0x11dc2fb8441110e 0x22b40a58a8b018e 0x1dec08080190112 0x17bc36386810e8a)))))))) (q (q (q (q (q (w 0xc0425d848f07ce 0xa9c67f80788113 0x9442af87ad0172 0x231c42788c5125a) (w 0xba404488c3117e 0x226011816b0c56 0x164c05dc55f0171 0x231c42788c50b72)) (q (w 0xe3c3f988c3117e 0x18ac04480f907b6 0x22602e80230082 0x143415c83a10a7d) (w 0x64088844108e2 0x1b1c2ef8523009a 0x5ac2ec8d4b0bde 0x1d1451a88d105ba))) (q (q (w 0x1204247892d0e66 0x17402080890072 0x238404984628113 0x8c17482e502f2) (w 0xe427281d08127 0x239c2af8bab0126 0x1eb43bd813b01f2 0x137c250871b0e66)) (q (w 0x123c49683e70eae 0x23a40be88dd01f6 0x215c470888f1176 0x174020808911ca) (w 0x164443405d8056 0x1d1408080f905ce 0x22f42478663079e 0xac47a81bb11be)))) (q (q (q (w 0x66202cc04100ba 0x23a401780ef00aa 0x238444788bb112e 0xbe247868110ae) (w 0x93c2b683830701 0xd943d286bd1b92 0x2bc25b843506c6 0xb3c5f68a6f021e)) (q (w 0x178c0b488ad061a 0x6401c808f06fe 0x17bc363818f0202 0x1d14340862b02d6) (w 0x1a0c4968a35091e 0x8c1f3877b1106 0x5c3fb40558bca 0x122426f8505021e))) (q (q (w 0x11dc44b84bb08e6 0xe424281fe802f 0x185c24f8729002e 0x2440af8615015e) (w 0x13ac167855f0262 0x238445d889711ce 0x19f402a88e510ae 0xf9c3bd892d146a)) (q (w 0x1b407740178046 0x22b453783650b0a 0x1a0c247874506fe 0x64080816b1106) (w 0x29ba02ac6c70bde 0x224c46280290176 0x230c45f88c7109e 0x5ac0c7803900aa))))) (q (q (w 0x1a040be86ed0c56 0x220c341848f0e8a 0xf9c3bd8017005e 0xac02c80410046) (w 0x8e403b8d5c802f 0x141447b81c502ae 0x206401c80ef0fae 0x40408c81150106)) (w 0x1b2c2f786c702b6 0x23bc45e88df1132 0x8c02c801710b6 0x2f)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1966170),(1,136905305563302),(2,1805962143481282566),(5,98967590600839),(6,1761313),(7,616566683673553892033274781720),(8,16644890655),(9,1121528812863610958),(11,13824688159),(14,8356649896469834682729152039370784),(16,1040444771338027039),(17,2031647),(18,136903090692231),(19,517972784711065626),(20,1441214006856851488),(21,114),(24,9150666024529219026974),(25,824254950284402785),(28,1753174),(29,6125857183550587315178940731351084),(31,968387732626915470),(33,247603725516224686324409655302),(35,8486434619642694344750),(39,172627352502283),(43,8117414157133615890578),(45,14228750536),(47,932353985658077230),(48,60150000983179944355988461608275083298),(49,571992982433491618548195401870),(52,936862535705043083),(55,252231817850249238),(59,16174653495),(60,3758489632),(62,2292159889844480376391414872940559),(63,968386083359498375),(64,202317723639856),(66,119309226369078),(75,1035928528602734689),(76,1121514516997644435),(77,136903762043084),(78,954876934013198478),(80,571992983318971371129811476625),(82,113811735502894),(83,113809185431598),(84,8523323604194110390416),(85,8117396155380094206109),(88,60150000983179944356001973506333229088),(89,136905372663886),(90,247613398103517349159771635746),(91,113811735502881),(92,19940752678827553204054184412739534879),(94,72844274430684240670031904),(95,2332742053813708449950015764553754),(96,517972787932028935),(98,11437499287489516716063),(104,1121523314298642585),(105,69521167660138610362884193),(106,1360118426701742121),(107,9187564043225642967215),(108,16175046689),(110,136903761952921),(111,4026990624),(113,14832697501),(116,1012731670370424782762872668185),(117,262457192598933338477446643718),(118,136905372303390),(120,5302214686),(121,132503030603822),(124,1425454),(125,53332488618016),(126,544757697290793403921059741836),(127,132503030833198),(130,30789479956497),(134,4126125166018348756271647798104106132606124066),(144,9150666050926625734753),(145,596756922297770343024202817681),(146,411078048925831927820281320187855823519778),(148,517944195932176406),(151,9187564043226314293393),(152,1630361895557521419),(153,66498779098929819039178891),(154,1040449725315334286),(159,16107044897),(160,136905641001160),(161,127558852468911),(163,792727004046802990),(166,66527433523256),(167,2332729674414680884921992781348896),(168,1085462629361762350),(169,55315034689386229911437448),(176,747785607533317614725862613039),(178,529893347182145777432476778527),(182,1441218405239021600),(184,279804675603064534104583454752),(186,421967084667289578646179748031015021772834),(187,8117414157133615825034),(189,1121526065158389941),(190,413),(191,75264155639651956558258318),(195,4026875930),(196,132505044361392),(197,19109863487005265641663488428377161762),(203,75264155639667901020430511),(204,1288047087694594062),(205,1288047087694561294),(208,1121531013564604623),(211,85769021325343),(212,98967590625448),(213,252553672137058329290067755014),(216,470969905621178990970224874893613757292559),(218,4169414573953516847133),(219,62129386946608),(221,6442704923),(223,103916198355110),(231,9150666051479267631150),(233,9187514495932623872204),(234,810744151738220686),(235,828762947891314822),(237,14905419600110310195234),(238,116562259992721),(240,99515601338502),(241,100059182268430),(242,72845455256526777952116872),(243,1282437144757820672137991676139454007936696326),(244,6936696433976766726171),(245,67797645763702968127700817180873080865),(246,98967590600871),(247,1121528264047124661),(254,255045873156951779398740230154),(257,10847144907794660253702),(259,1040445321497026649),(260,1121523315976298665),(261,72846340961487382107504816),(262,8892371075658583056529),(267,1121528812796502220),(269,1085495068377948360),(270,9187564043223227007144),(271,777461105199692868154357588014),(274,1121523315976560841),(281,1040455772025577518),(282,38385657290198216411424001084289712159),(285,103915124400267),(286,968389931717550246),(288,856683826994317094600625569815),(296,824191719305371674),(297,7464753747913861870062463093432397),(298,11544125578),(309,1121528809977520273),(310,963836847220981792),(312,508960090112991264),(313,72842245180744791612596256),(318,74962256072970853817778206),(319,1414189110893363245),(322,8523224525002308141190),(325,103911029858330),(336,1080943078694838302),(345,127008090284239),(349,1360219032015683619),(353,14362787926),(358,891425031574052344718489354278),(360,15089945614031377539106),(362,16643981345),(364,12081062034),(366,203417369329699),(372,118209782341767),(373,72539792432474490484949024),(379,8486470648439713308718),(381,136904768463029),(383,1441214007192518703),(387,616528899539132577154924429334),(394,824256599686324359),(396,1116941091468476446),(406,193132550362018013742803050502),(412,61484056442545548688442607980019204146),(422,1277985),(429,19109802622441665772706000367025119258),(436,123314898163171308555829320),(443,175925887434800),(444,9150021957557917319198),(446,175925618933792),(450,32040297801453765893636102),(451,136903627563161),(452,8560329705972183736494),(459,2028456387322359838346022978994186),(460,101167352037523),(466,8855477611153751400601),(469,12027664488512367419398),(471,1121523315976626377),(473,2332724718724998253256490438705158),(474,74961407666921881160179847),(479,1080943079164477470),(481,517972787932512298),(483,321),(493,9187559539076192723097),(499,416),(500,123314123386406114666217497),(519,14942074387581001416719),(523,113813212414094),(524,1080927140004552803),(526,126451622232094),(530,100617059246215),(534,1116976276981882910),(539,436892599731879950),(541,463918595677175822),(544,1841990940500246534),(552,75264635318065312367788238),(568,1837523629186318408),(570,1769969634775760968),(572,9150670557827942711496),(577,1751918947952836614),(579,1769933346462318598),(583,428),(589,11142108166489272180750),(599,411077715827796721407849408258558233034758),(600,75264524642103368145567896),(602,30790016974870),(606,1751918948825391110),(613,15052993577442286829597),(614,1824007879146037254),(629,30226060323653745543217183),(630,136353804386393),(637,1657386792527921200),(640,297135835857889432578000748568),(646,15052993577442018517068),(665,96768768704647),(669,12987052816778052313120),(671,12618090910408166268998),(673,216198622784774158),(675,10551929453568162258958),(682,66528238829624),(683,1360182754641428494),(685,175925417476121),(690,227),(700,1085463728604979335),(701,247603725516224686323537100806),(708,93700311349839728726179895),(712,517972787932479526),(713,62126433886240),(717,544748025146276650297196699793),(720,96768768704678),(731,517944196536213526),(733,752164366870962246),(734,34155733432794977958887454),(736,9150666051479267508390),(748,3579082731498988896287),(757,63225945579546),(759,50029926801430),(764,8892398123648451731622),(774,91268995694638),(788,136355885252788),(812,136904701575337),(819,508960090113040416),(820,126458401448087),(823,8486466158039661658246),(826,14315123789751604543522),(829,15089887040847405711394),(832,3514655),(833,3547451),(834,126450817302566),(837,1085481871218172070),(838,63779392602162),(839,3186967),(842,960732748074441547984805347362),(850,1121530462063755417),(851,3547423),(852,14499591230488700059682),(856,58827227914266),(866,13355929156955451023407),(867,50029926801422),(868,1121523313090437255),(875,199018785882147),(877,3547447),(885,80273610948638),(889,1085497268072161425),(896,4026925088),(899,3285353),(906,58827899002906),(909,3514703),(917,1121523315305160857),(921,3514711),(922,287),(926,17594266632214),(930,3514715),(945,13825064993),(946,1121530463204606041),(949,517973337956999210),(951,72845344589573134576918664),(957,3416427),(958,53332488683552),(961,9187523502580377649304),(964,12618392664777339625542),(966,868385),(972,3416435),(975,10551929453568162258970),(979,64685206127272410331078795),(982,3449191),(988,463901001410535438),(989,91812442529834),(992,737313),(998,136903627759817),(1001,101167352111273),(1005,13356478600509177323550),(1006,69823399137573463825432678),(1018,136351656124446),(1034,62126165450784),(1045,14564319433),(1065,14362001441),(1072,34759864332729215900639257),(1076,12987016787981637378080),(1082,9187577558973267247304),(1089,432),(1091,12765628834200420999199),(1110,199017712181283),(1130,684596627222290455),(1134,53332220182560),(1171,3221487645),(1172,12322934001327489499206),(1173,463919145969901590),(1174,420),(1179,9150666050919712808993),(1182,1288079523354763286),(1191,126450682552347),(1199,131948911779867),(1203,1080943081916342302),(1206,3481959),(1211,1080977166776803358),(1213,1121528264047395029),(1214,58830449360938),(1216,544997684231667760),(1218,11142297321521979711530),(1219,58827899027503),(1220,1441214006924009504),(1222,1630362445917470767),(1224,131951865233469),(1229,1288079523354763278),(1230,1288082825849069582),(1232,1360145914559586318),(1233,1360182748198977550),(1234,1179681),(1235,1117025214175510701),(1238,1396182408629731366),(1241,16443138194),(1247,1044962122311065775),(1249,26391433527334),(1251,3514721),(1254,3481935),(1260,3416379),(1263,1040449725382910154),(1264,3481903),(1269,3547439),(1271,123324084731801904668377107),(1276,824241204979908742),(1277,3416411),(1287,126454307012669),(1292,63228831621150),(1298,1245217),(1301,66524144861216),(1302,15435874337),(1303,3481969),(1306,3449203),(1307,113812742193290),(1309,64987400504012844940984455),(1314,12214255649),(1317,819738701105192983),(1319,13208332681418425950255),(1326,64986515114354248252702858),(1333,103915594293390),(1334,576949579437753854169768378502),(1338,1085481323139809415),(1339,12987016787981636993041),(1343,1121528813870096557),(1368,100617461899411),(1375,916185041101089603360561643547),(1381,53330005327897),(1384,13577312604388730871887),(1387,1035925232752582790),(1394,114363102478471),(1397,8486475169637500305608),(1398,8486466158589753508040),(1399,13577312604388260962351),(1401,96768433111086),(1403,544988887132012576),(1405,544988887400448032),(1407,1121528812259319953),(1408,1121523315976364201),(1411,1121530463808970968),(1412,11585037213480861949983),(1420,11437373169657520209951),(1427,11806425144171730042905),(1430,72846488431799447536992288),(1433,4026990640),(1435,544997681010171936),(1452,1666466560019808338),(1453,100059182391339),(1454,1288108665379086368),(1465,481935743771099215),(1466,14905419600110645796898),(1468,819754099772031030),(1470,131951059410974),(1484,11142315362309238030383),(1486,96768164479022),(1489,222108463186019),(1493,1630361895557636173),(1494,12765628834200420605963),(1495,8855486620551492485288),(1497,127008761258150),(1499,12618036865563303231567),(1500,6040182827),(1507,53199119357155448965939336),(1510,136901546647641),(1514,9187564032779745624237),(1521,136904768413877),(1526,63225609928730),(1531,1044962122311000233),(1534,1035927976699158551),(1541,112443752355270242096283730),(1542,136349642858526),(1544,10551947485560401297439),(1546,1040432681274703918),(1548,1040432123062132782),(1549,12987016787981905813536),(1556,810745251450986526),(1558,977399328853983289),(1560,435807790716356108556700885127),(1561,1121523865061097589),(1566,98416425255046),(1571,53330340937759),(1575,1630427866859126826),(1576,1040455773166624934),(1577,1040449175492542598),(1580,13651113095329869389879),(1583,968375087236817043),(1584,1396179110161997862),(1586,8486326528305781686415),(1587,2951834862555523956750),(1588,1121528813870399654),(1592,424),(1596,1035947225669755014),(1598,113259361722383),(1605,12322934001327489499150),(1609,98967590600734),(1611,8523413693231168536710),(1619,1035927977571672118),(1621,788210208870621214),(1622,83568923975735),(1624,1085466478122491934),(1626,1035941169831927838),(1631,1085466478122246174),(1635,1121528814205984944),(1639,1121528813870252205),(1646,64986515114354246910296094),(1649,96768768655499),(1650,101167352152230),(1652,69521130766659259036942470),(1656,1121528814205788361),(1660,1396163716931960851),(1663,1612345298024603689),(1669,544988887064903712),(1675,75264524664630714949877934),(1681,7600851288121161212048),(1682,62871780364736984255660168),(1684,13651626505687120887838),(1698,1396179110161997846),(1700,98967590600810),(1707,75264524642109965081100456),(1711,12766061192959392145439),(1719,15827824379233628250182),(1721,12765664862997775466522),(1730,1121528813870317752),(1732,132502694854686),(1744,411078048925814595148352666896638757109794),(1751,1121530463808970936),(1764,112443752355270242096021554),(1783,503637843795665278203456558679590902759458),(1790,13872496536165609562167),(1796,13651108582384393183287),(1807,131948911910955),(1811,136903694672053),(1827,1040455771018895529),(1834,100949475365906288218857486),(1836,1360149213027319846)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2387273 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1f4a017c23d0b29 0x167405c40418682 0x159409740558b06 0x331c2ee8b7880b3) (w 0x361406b8783068a 0x1762d680850cb2 0x1b643a847716b1 0x72c0d5408395d6)) (q (w 0x35140b1830f0446 0x266c5254089859e 0xacc09a850500f6 0x23e08081190072) (w 0x15f415984fd0fb9 0x24e0c8849a8123 0x734025825b01d5 0x642f58bed021e))) (q (q (w 0x2be27982708097 0x2ee08d83851c11 0x157c0fd818b149d 0x24b43d6883d0fb6) (w 0x209c41c83e70ef6 0x13345d140c78496 0x25dc1bc40c99c12 0x139406083b2819b)) (q (w 0x11dc22880391caa 0x2eac30886150c2e 0x306c50c84df0262 0x20f442082cf0cce) (w 0x1c6c41c88271062 0x24b451a848f138e 0x184206bc3e70ef6 0x21d441e86171432)))) (q (q (q (w 0x24b451a87cd0566 0x3514080833881c3 0x220c36d8a19059e 0x39e4968a350f5a) (w 0x3e41508c7d1345 0x3be10780f881d7 0x3e2083c21101f1 0x28c07c4109850e)) (q (w 0x42e15680f88147 0x3e208bc7a701f1 0x9dc632412d94d6 0x4c665880f8825f) (w 0x3e209acce301f1 0x29b407c41399a4a 0x4f64df80f88277 0x355a0a2c53301f1))) (q (q (w 0x337407c414984ee 0x55e13b89a28297 0x3e20acc27715ad 0x82407c415b8d16) (w 0x57e52e80f882bb 0x3e20b4c1d501f1 0x32ac07c417397ee 0x60661880f882f3)) (q (w 0x345a0c2cc2901f1 0x109407c418b84ee 0x64613b8388831f 0x3e2019c03301f1) (w 0x168407c41938bf2 0x67613b8556832b 0x3e20d1c57901f1 0x2a407c41438286))))) (q (q (q (q (w 0x10602080f88153 0x3e20cbc19701f1 0x348c07c417f82fe 0x6ae14280f8834b) (w 0x3e2091c12301f1 0x17407c41ad85d2 0x28605080f880bb 0x3aa031c06301f1)) (q (w 0x3442940eb84ee 0x6be240830681f3 0x5062d981410c91 0x12ba025c04b0331) (w 0xc3c67c81cd0236 0xd3c0ccc1fb130a 0x26c4bd805a8367 0x218c6f7405b8f9a))) (q (q (w 0xb8c16783650332 0xa7c2c98029102a 0x1b6c4f5817d0dda 0x6664968a351106) (w 0x6e62b9856d0c21 0x37ba0dec1fb18c1 0xd94630836303e6 0xbfc0de8863059e)) (q (w 0x6c0e580428387 0x10e2a380c50f3e 0x33e418780190905 0x37bc33a81fb0f72) (w 0x13c1ac81cd048a 0x70c1b783250646 0xb3c0dc80f9053e 0x1a342cb8c328033)))) (q (q (q (w 0x135c1cd84770b0e 0x1b6c187810109b6 0x71e49687ad1106 0x45433a84bd0095) (w 0x1e4037825f06c6 0x6e444186a7188e 0x12e167892d146a 0xb0c037c505038d)) (q (w 0xb8c19281b2838f 0x27ac3808079130a 0x9f20d9c8830db6 0x746422883709ce) (w 0x5d20eac27d106d 0xd941b182210396 0x1b6c06f807918c2 0x24b451a81b91106))) (q (q (w 0xd940274175859e 0x80c35b84870d52 0x44c2d2861b18c2 0x15544ec86db0236) (w 0xf9c44184b5029a 0xc3a0ecc4e7059e 0x19320efc11b03f2 0x13ea0a0c0dd0282)) (q (w 0xb4428641ff853e 0x1cac1a2821c8403 0x39a101c0dd1b0a 0x210416184df0b32) (w 0x20f43fa81d103aa 0x39e1808023108a 0x39c41b80d7107d 0x1e742af8dc881af)))))) (q (q (q (q (q (w 0x12f40b380890646 0x1a9c08c879f1632 0x28d416788830db6 0x5ac1ad41d1925a) (w 0x6e4433804b11ce 0x7564968a35059e 0x21d40b585051959 0x2e430b80bf01be)) (q (w 0x6e4315855f0c22 0xa44968a35059e 0xcb205fc17d0dda 0x2fb403e810f022a) (w 0x23944a7893d133a 0x6e444186a7017e 0x7544968a35059e 0x1f60be86ed0052))) (q (q (w 0x1b5c42b851717d9 0x75403e81cd05ba 0x28d40be86ed0052 0x1f61f3877b125a) (w 0x257c058836d0bd5 0x21ac489891905d6 0xb3c0dc83e70ef6 0x23d2087c92d146a)) (q (w 0x1f442d88f3017e 0x18ac087842b0f9a 0x72c0e888e680fb 0x151c0628c110036) (w 0x1a9c180807d0586 0x1f631588830db6 0x14140b883270fcd 0x34a416180e109be)))) (q (q (q (w 0x20dc4208835104e 0x6e4073830100fa 0x1f64968a35059e 0x1f603e801701ad) (w 0x28b42af8e090f81 0x28d403e80f90f1a 0x1064489407d925a 0x10e02182c2817f)) (q (w 0x5f4376816d1089 0x7ec19081c681af 0x24440e188010332 0x5f437683011232) (w 0x28d416781b90db6 0x18ac441892d00fa 0x246459b8b27123a 0x38603e817d0dda))) (q (q (w 0x7ec5cc836d18c1 0x2073c2cf130e 0x39640ed81f9099a 0xd9407389130052) (w 0x9c4c382bb06c6 0xb3c0dc80e10496 0x1b6c4f5817d0dda 0x1f44968a351106)) (q (w 0x6419481bc8053 0x5f437689191222 0x28d444186830db6 0x66014807d125a) (w 0x92c0738bfd0b6d 0xc0401480f90032 0x1f444186db13d6 0x59c00d80888033))))) (q (q (q (q (w 0x31408c85470f3e 0xc0400887f48053 0x1f0a03ec57d02ea 0x30b440180a714ee) (w 0xacc1d2809109be 0x17141ac4089875e 0x1e3c568801d06da 0x1a9430b86111082)) (q (w 0x20c441f88370fce 0x3c2cb8021104e 0x5f43ab83010112 0x24b451a88830d06) (w 0xc9c1948321059e 0x1f42b2857d02ea 0x2f340a7400f8032 0x6e4215883518b2))) (q (q (w 0xb0c4968a35059e 0x80400e40218602 0x1014010883110d2 0x20dc42087e70282) (w 0x3c1618029104e 0x1a9c0be87570602 0xb3c0dc88830db6 0xca4190892d146a)) (q (w 0x15f40ba83270646 0x2102007c01900fa 0x1fd441b882703b2 0x15f4180801105aa) (w 0xb3c0dc80f90032 0x2264968a35001e 0x7ac120816f0881 0x4cc0ee409181f2)))) (q (q (q (w 0x111c2228a3700ca 0x20dc04887890736 0xb7408c811b0226 0x38c3e08481035e) (w 0x28940538089044a 0xc043c689a5069a 0x1ccc07c80190aca 0xb3c0dc848f0e8a)) (q (w 0x1964968a35001e 0x5bc4948253072d 0x44c6b984a5106e 0x22b41f88b73110e) (w 0x42408c59035e 0x1e340448763027e 0x1e3c07c80190aca 0x123c3a2871b02fa))) (q (q (w 0xb3c0dc83e70ef6 0x1944968a35001e 0x44c2e380ba801f 0x2fb40948d7300a6) (w 0xb74704848f0e8a 0x24b451a80f90902 0x46008803080a7 0xc6180808f0bdd)) (q (w 0x20dc3f383a50041 0x15f42b280010062 0x6400888830d4e 0x26241908b270602) (w 0x86007817d0dda 0x209c41b801d1061 0x15f414f8021002e 0x3c008862b02fa))))))) (q (q (q (q (q (q (w 0x2008c3010032 0x4448c88411612 0x3c4418683059e 0x760e682ba8023) (w 0xd9408981f30af5 0x1242db8e5906c6 0x239c06480528043 0xc607c892d146a)) (q (w 0x9c4c380211341 0x27ac14f80310496 0x77c4968a350372 0x3e444186db059e) (w 0xdc404988408043 0x8448c8027130e 0x642be801d059e 0x44007888313d6))) (q (q (w 0x3c4645400f8056 0x139c08f401180f6 0xa5c33a80bd0d1e 0x8c06b8a2b06ca) (w 0x220c36d89ad003e 0x6600782cf096a 0x33c00c8d2901f1 0x186c2af81f70c2a)) (q (w 0x20fc41b841d107a 0x1fd425a8839104e 0x26b44968a350602 0x8c42288830db6) (w 0x3cc0ca401f859e 0x26b40f8807d134a 0x211400788830db6 0x9ca010c2cf0046)))) (q (q (q (w 0x7c0e08acb09ee 0x20dc00780770042 0x8c42283010fea 0x13dc00c401f8056) (w 0x9c6a280cb017a 0x1b6c41c8827108a 0xa5c06f83631106 0xc043fa80790536)) (q (w 0x7c011800f107e 0x162406340198056 0x20fc44186db0aca 0x3e46fe85970056) (w 0xc043fa88370032 0x7c0be87a9108a 0x26c25840198046 0x176c32c82310282))) (q (q (w 0x163c0c581490322 0x862b2801f8b5a 0x7dc058804b11e9 0x1b6c63081750396) (w 0x6e41f3877b1106 0x9e4968a35059e 0x4c1b285050085 0x200400b84eb0e02)) (q (w 0x1a9c1808867043e 0x6e444186830db6 0xc8c4968a35059e 0x36240138325064e) (w 0x179400c862b00ee 0x9fc0864031801e 0x1a0c2af80b90087 0xb3c0dc87ad1106))))) (q (q (q (q (w 0x126192892d146a 0x5c282842b0025 0xc043ff80290586 0xc9c44186db0d4e) (w 0x18ac03b8d89004e 0xa600785e50032 0x72c3d087070599 0xa42af80491b92)) (q (w 0x9c19183250062 0x18ac03b85e51b12 0x3c4968a350f5a 0x10a013c2cf0032) (w 0x220c341855f00c2 0x6e41f3877b0f5a 0xc944968a35059e 0x9e013802a8053))) (q (q (w 0x189463083211b5d 0x5742c7821d03e2 0xc62d680770aca 0x220c36d80270056) (w 0x2392013c019001e 0x2dd45f68043899a 0x7ec0fc836304f2 0x318406f80790396)) (q (w 0xb3c0dc88830db6 0x126013892d146a 0x6cc241836d009d 0x1bc161811b19f2) (w 0xc3c43388010d2a 0x27ac18081fb01ce 0x6e444186830db6 0xc844968a35059e)))) (q (q (q (w 0x6c021404b864e 0xdb40ed89a11386 0x92c358898706ca 0xc94025891110c6) (w 0xb3c0dc80490646 0x24b451a888313d6 0x8401580270032 0x640078301004e)) (q (w 0x1b646b787f68043 0x26c161803110c2 0xd1410d817b0bb6 0x36bc26f83d90642) (w 0xe6c10e8625160e 0x159400f858d02e6 0x642d680770602 0x2c64076401f801e))) (q (q (w 0x220c36d800f00ee 0xb3c01080f90032 0x7340148a2c804f 0xb3c013836f06b2) (w 0x3c2f288830d06 0x843c680190c56 0x3e015801f0056 0x20da00cc0ff17a9)) (q (w 0x3c4168845008e 0x73c416401f8046 0x7c011800f0aca 0x302c22087a48043) (w 0x12040888523175a 0x17bc4968a350bb2 0x1f3403684d6804f 0x17bc08080270586)))))) (q (q (q (q (q (w 0x18ac0f188970182 0x228404288991096 0x227c2478745194e 0x20b4010892d146a) (w 0x42c09c4027801e 0x1d407e81c903ba 0x152014c39301c6 0x157c4c8881b1016)) (q (w 0xe6c014881f141e 0x16c1c3803f008a 0x1eb4012862b0f9a 0x4b42f78101125a) (w 0x7bc363807b02d2 0x5ac12883670082 0xc601080270002 0xc401c8d5f0cdd))) (q (q (w 0x401286c700f6 0x842478745004e 0xe1c02280288063 0x10401287cd00b6) (w 0x35ca014c36b03de 0x28d42478745157e 0x12041f3877b125a 0x191c19083be807f)) (q (w 0xfac3378baf014e 0x12043078617007e 0x6d440480290072 0x20dc41f8c931432) (w 0x210441e88271072 0x944968a350062 0x8400081ef0082 0x225a013c02b004e)))) (q (q (q (w 0x21441682b302ca 0x9c2be842b001e 0x29c36383be8053 0x3394190817f00f6) (w 0x8400080031c4e 0xac0138029020e 0xfac01f87c08003 0x28b4053855f0cde)) (q (w 0x3e405b800d134a 0x29143c6802b0007 0xd32010c00f0002 0x340cf89a50142) (w 0x84013c00f148a 0x33a451b40018002 0x66c4cd88d48043 0xc604280b28053))) (q (q (w 0x10ac0158023001e 0x10e007882d0002 0x54409d8be303d9 0x8463c806700be) (w 0x8600080a50cde 0x5a41ff809913f1 0x105c00c84430cd2 0x8410b84fd08ca)) (q (w 0x20da00cc0a50002 0x112439a802911ba 0x85c0e980dd0072 0x4c00c807b09be) (w 0x7c020842b0002 0x190c0eb40218086 0x62423285ff0212 0x6405180210bb6))))) (q (q (q (q (w 0x4c0218041014a 0x66215801f0002 0x4c45968ab109d9 0x3144000815b0326) (w 0x10f40118845020e 0xc8400c80430466 0x29430681ab0dd6 0x6402181070aca)) (q (w 0x17f408b40218046 0x31445d98021026a 0x41c0008565027a 0x31a2010c0430032) (w 0x401080298aca 0x660218019020e 0x2dc010c097106d 0x64013801e8083))) (q (q (w 0x2914001878c803f 0xa2001c00f0032 0x400f8003020e 0xac0078019148a) (w 0x8c007882c8003 0x55424c83b48007 0x28ec0e28471006a 0x259c0578037024e)) (q (w 0x174c03d88370242 0x202433d81f11342 0x270c3c789eb03fe 0xd941908c0d066a) (w 0x16644c0892706c6 0x2054125817d1106 0x20fc41e829f0b26 0x210442288271072)))) (q (q (q (w 0x6600180010046 0x6400fc0411089 0x11e2001c0230006 0x2b941f585cd0ba2) (w 0x29d401c8d0b0892 0x25c1f3877b01a6 0x20b44228003106e 0x441f824b001e)) (q (w 0x27c0ce40038046 0x20dc04b800300f6 0x20b4422888313d6 0xe0118001001e) (w 0xc5228023003d 0xd8c0924003801e 0x220c2c9881513d6 0xfac6274019853e))) (q (q (w 0x92c1dd89df02c2 0x10ac0a78834803f 0xe401588390afa 0x27ac3bd8449003e) (w 0x20fc44183e715ee 0x211400182070002 0x7e01188370046 0x165c0618449036d)) (q (w 0x17042c78e47007a 0x6dc2d18474804f 0x25422484990d12 0x1342058443013a) (w 0x15744be898d07d6 0x28944d280ad004e 0x67c41c88450856 0x7c414f83e70ef6)))))))) (q (q (q (q (q (q (q (w 0x210472c801b00f6 0x55c44189eb0496 0x27ac0018841053e 0x7c000883f1106) (w 0x6e011800f105a 0x159429f839b02c1 0x3e441a802b004f 0x220c4f5848f0e66)) (q (w 0x81c4d2846d107e 0x44228003106e 0xe00d8023003e 0x23dc00dc24b0031) (w 0x3c477885b11ea 0x2e44f580d4803f 0x329c4418593102a 0x2284522889b1096))) (q (q (w 0x228c001862b0056 0xa6007800116b6 0x2d6c014857d0031 0x20b4522889b1096) (w 0xa6000800f1146 0xc015842b0061 0x502014c029001e 0x8d447440318686)) (q (w 0x79c1e583aa806b 0x1a142c381b711ce 0x270c2ce824b06a6 0x24b43d681fd03b6) (w 0x23420784870e12 0x5f43c78081010e 0xe41ed8800807b 0x1ac439e81110206)))) (q (q (q (w 0x400182d302c6 0xd9401e803a8083 0x164c40a854305c6 0x4215800f053e) (w 0xd7201dc88313d6 0x257c05880d50172 0x244c70f8919017e 0x74020803b120a)) (q (w 0x220c4ec877b13d6 0xa4001862b07ce 0x27bc0fe403b8002 0x7d43cc83f70cf6) (w 0xf9c4be82e306ca 0x92c03c87011386 0x286441a883f053e 0x209c41c8841107a))) (q (q (w 0x4001862b0076 0x2ee400c403b8056 0x3c14f8081046a 0x5f43c7857d0002) (w 0x6448280348033 0x27ac00e857d003e 0xec01580011106 0x6c41f40198052)) (q (w 0x6441388391082 0x4007803b0afa 0x157c06a80b88033 0x6e44189eb0496) (w 0x396400ec1f119c9 0xa4512834303de 0x220c4f5878d0496 0x64001813f0002))))) (q (q (q (q (w 0x5ac1458176803f 0x119c03987c100d2 0x7c112803101c6 0xd340cf80010006) (w 0x1e344d28a250052 0x1f02018c0190aca 0x6dc2248553004e 0x7c400f858f0b2e)) (q (w 0x220c4e1873313d6 0x6407c8565091e 0x20fc1258841053e 0xac01888370002) (w 0xcf462f81e08033 0x74c6a4803900d2 0x11b457f826b0362 0x69c0b585ef0d8e))) (q (q (w 0x240443388e716ba 0x10ac0098029004a 0x1a041f389fb0032 0x7e0008003091e) (w 0x190c31e81bf0cb9 0x6242ed81590bfe 0x2374290844903a6 0x401480250efa)) (q (w 0xc00c801309be 0x6c38a40258856 0x216c47981bb0162 0x1dec00f802511de) (w 0x42f2862b07ce 0x197200dc0030032 0x17746678a7f0342 0x15946348b0103da)))) (q (q (q (w 0x4c5f1882b0436 0x6c009c5ad0856 0xac00c80290006 0x6c01288368037) (w 0x6401480030026 0xfac6788aec8027 0xac3b583c30ba2 0x34516878d0496)) (q (w 0x63200dc9a508da 0x87417e807305f6 0x36146d7821b0406 0x6c2d68ccf01a2) (w 0x26941a1846d15fe 0x40148a25069a 0x4c0cf80030032 0x3c00b882c8003))) (q (q (w 0xa7c2de40038002 0x73c17b80388027 0x660008845019a 0xf2428080e908e1) (w 0x20f450c8bab0106 0x20fc4208839104e 0x5f437684bb0c56 0x52a00dc4a109be)) (q (w 0xbc09a84d7187a 0x137c14b801b020e 0x3ec2de877b0f32 0x20c422983e70cce) (w 0x159400c88410002 0x400b8837035a 0x742c8401b8006 0x1f9c41e8cb50686)))))) (q (q (q (q (q (w 0x137c2748e27032e 0x20c400d80390cce 0x20dc00c883f1082 0xc2b28001002e) (w 0x210441b84530026 0xe00080171062 0xaa009c001002d 0x9540a340038006)) (q (w 0x5e40c280330302 0xdc0a98009000e 0x67c0078a45024e 0x26944bb8121126e) (w 0x291441b8a25069a 0x21140008003001e 0x4403140078046 0x3c5228831033e))) (q (q (w 0x8c0068c71139a 0x2cca008c0030002 0x16946d0833106c6 0x2bbc12581b70baa) (w 0x28bc4f08011053e 0xd344bb878d18e2 0xc422800f106e 0x8c4188839104e)) (q (w 0x46003857d0002 0x27842cb80eb0285 0x1f1c22b8c71036e 0x20c4003801116fa) (w 0x3c0018a450002 0x1e01188410046 0x4044d987651255 0xc7418b83990b2e)))) (q (q (q (w 0x16442af81f10b06 0xe8c51283430f1a 0x28b4638896d0ec6 0x2914003800101f2) (w 0xc72008c00f0006 0xaa00bc12701de 0x269400140118022 0x41c00b8c528033)) (q (w 0xd0c008800d0002 0x3c0018a45144a 0x7a43584017800e 0x3d40f082c100d6) (w 0x6fc67283170732 0x1e341258e5903e2 0x64008819f0d92 0x29145128343069a))) (q (q (w 0x31c44f08017001e 0xe0038003027e 0xdc18d815305b1 0x67c0048215024e) (w 0x68a003c00f148a 0x4bc5e340118066 0xc65f83150016 0x49c0a9800905b2)) (q (w 0x44007882d006e 0x20dc007882d012e 0x2601188450006 0x1c407280db0305) (w 0x6a4133815f02f2 0x48c5ce81350676 0xcc0798c1515e6 0x20b410688450002))))) (q (q (q (q (w 0x2e001800f0046 0x197407a80f70c51 0x8c375823b00ae 0x5c558859a802f) (w 0x1b142e886f301c6 0x4418883f106a 0x2c007882d041a 0x1dec0018023106e)) (q (w 0x9b2005c00907ce 0x794016844900fe 0x32fc649876f178e 0x2c093803702a6) (w 0xc41b8009041a 0x8c007882d108a 0x20dc21680bc8013 0x30344228079052e))) (q (q (w 0x8c00180090017 0x240e2800a8013 0x25a004c0230006 0x3c4168837031e) (w 0x82005c023108a 0x1e414b89a7028a 0x2114001800b181a 0x5e011800f105a)) (q (w 0xd9427984ef0169 0xc6400cc331066a 0x211408284370e02 0x115414e8839104e) (w 0x1f1c63e8831106e 0x2400b80230002 0x409580a8802f 0x1154136800f105a)))) (q (q (q (w 0x44188845106e 0x5c01180090f8e 0xa5c0d280a88037 0x20b4083800106fa) (w 0x6c60683c7001e 0x5e01180170012 0x1e421b80190e01 0x20e441388450632)) (q (w 0x20c441b8455106e 0x5c14e800118fa 0x2601180090f8e 0x4641b8011012d) (w 0x8c06f800b1819 0x3064380400b86ce 0x2024005836701be 0x3c011882d0012))) (q (q (w 0x1df422583688017 0x20dc29d84cb15f6 0xcc419a82990cf6 0x123c06f8701138e) (w 0xd9c41c8827108a 0x202400080231062 0x26011800b0012 0x211400180111349)) (q (w 0x240078023105a 0xc00081228017 0x20b4512800b134a 0x24006800f0046) (w 0xdc402881868017 0x92404582810876 0x33c08e8693000a 0x24ac39989eb176e))))))) (q (q (q (q (w 0x3e4007848f1106 0x20dc04b84e7002a 0x209c007882d108a 0x2407c80011062) (w 0x4dc011883d0016 0x82a002c009144a 0xddc2cb8565052e 0x1bb40018001029a)) (q (w 0x8c42284e702fa 0x92c3dd8c968023 0x34000878d0aca 0xc841b98007002b) (w 0xd3400680f90022 0x1e01189a5106e 0x159400a82150b1d 0xdc41b7814d0b2e))) (q (q (w 0x139c007882d000e 0x8c42280f9106e 0x2894002800b0012 0x33fc33d40058012) (w 0x20fc50c82570162 0x179441a83e901da 0x25b441c88270c56 0x5f4376855b18e2)) (q (w 0x20c41f3877b0056 0xe1c3f3883d0002 0x14007882d0006 0x1e00988370026) (w 0x2864078803f1069 0xac0008831107e 0x4c0038039107a 0x3c0a1805c800f)))) (q (q (w 0x319a004c0030b5a 0x1f1c63e8449053a 0xc0768059199e 0x1c00480011062) (w 0x4c4218013000a 0x2ac2dd878c800f 0x29140cf800301b2 0x28b41d1834d001e)) (q (w 0x3c5228a250686 0x43b180f9000a 0x402c4009800e 0xac0018009000a) (w 0x7134a 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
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
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h29 h31 h32 h55 h59 h61 h79 h95 h96 h97 h112 h123 h125 h126
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u126 (R u125 Z3151 125) 126) 127)
  have u117 := (R u127 (R u126 (R u125 Z3152 125) 126) 127)
  have u109 := (R u127 (R u126 (R u125 Z3153 125) 126) 127)
  have good : Claims4 f s2387273 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3935 u117 117),(R u1 Z8 1),(R u1 Z8 1)⟩,Z938,(R (R (R Z1903 u97 97) u109 109) u117 117),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z308,(R Z4025 u112 112),Z308,Z308⟩,(R (R Z1153 u31 31) u55 55),Z2076,Z3337⟩,⟨⟨Z512,(R Z4143 u117 117),Z512,Z512⟩,Z1341,Z2257,Z3637⟩,⟨Z716,(R u34 (R u1 Z1666 1) 34),Z2598,Z3808⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3957,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z971 18),(R u98 Z1943 98),(R Z2991 u62 62)⟩,⟨⟨Z336,(R Z4045 u117 117),Z336,Z336⟩,Z1192,(R u34 Z2128 34),Z3463⟩,⟨⟨Z536,Z4163,Z536,Z536⟩,Z1394,Z2329,Z3691⟩,⟨Z778,Z1754,Z2656,Z3847⟩⟩,⟨⟨⟨Z186,(R Z3977 u79 79),Z186,Z186⟩,Z1021,(R Z2006 u111 111),Z3113⟩,⟨⟨Z403,Z4107,Z403,Z403⟩,Z1235,Z2179,Z3539⟩,⟨Z593,Z1429,(R u63 Z2396 63),Z3737⟩,⟨(R u32 Z796 32),Z1792,Z2699,Z3886⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4004,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1089 18),Z2031,(R u63 Z3269 63)⟩,⟨⟨(R u65 Z446 65),(R Z4125 u109 109),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1297 18),Z2224,Z3589⟩,⟨(R u29 Z628 29),Z1500,Z2511,Z3764⟩,⟨(R u82 Z903 82),(R u98 Z1837 98),(R u126 Z2799 126),(R Z3915 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3940 u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,Z950,(R u34 Z1910 34),Z2920⟩,⟨⟨Z315,(R Z4029 u117 117),Z315,Z315⟩,Z1167,Z2086,Z3384⟩,⟨⟨Z518,(R Z4147 u121 121),Z518,Z518⟩,(R (R Z1363 u31 31) u59 59),Z2269,Z3644⟩,⟨Z721,(R u34 Z1723 34),(R (R Z2620 u55 55) u59 59),Z3816⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3962 u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z982 18),Z1955,(R Z3015 u121 121)⟩,⟨⟨(R Z348 u79 79),Z4081,(R Z348 u79 79),(R Z348 u79 79)⟩,(R u32 Z1202 32),(R u98 Z2148 98),Z3488⟩,⟨Z547,(R u32 Z1401 32),Z2342,Z3706⟩,⟨Z782,Z1766,Z2671,Z3858⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3982,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u29 Z1037 29),Z2011,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u1 Z411 1),(R Z4111 u121 121),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u29 Z1242 29),(R Z2195 u59 59),Z3546⟩,⟨Z606,(R Z1441 u96 96),(R u63 Z2402 63),Z3742⟩,⟨(R (R (R Z828 u79 79) u96 96) u112 112),Z1799,(R (R Z2721 u55 55) u61 61),Z3898⟩⟩,⟨⟨⟨Z244,(R Z4008 u117 117),Z244,Z244⟩,(R u82 Z1109 82),Z2043,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨(R u65 Z452 65),(R Z4129 u109 109),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1306 18),Z2230,Z3596⟩,⟨Z633,(R u126 Z1545 126),(R (R (R Z2539 u97 97) u117 117) u121 121),Z3786⟩,⟨(R u82 Z910 82),Z1850,Z2872,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3947,(R u65 Z31 65),(R u65 Z31 65)⟩,Z961,(R u34 Z1918 34),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z319,Z4036,Z319,Z319⟩,(R (R Z1179 u95 95) u119 119),(R (R (R Z2111 u97 97) u109 109) u121 121),Z3424⟩,⟨⟨Z525,(R Z4153 u117 117),Z525,Z525⟩,Z1369,Z2281,Z3670⟩,⟨Z726,(R u98 Z1737 98),(R Z2644 u123 123),Z3829⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3969 u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z998 82),Z1965,Z3087⟩,⟨⟨Z379,Z4091,Z379,Z379⟩,Z1214,(R u98 Z2157 98),Z3495⟩,⟨(R Z559 u79 79),(R u32 Z1407 32),(R u126 Z2374 126),Z3721⟩,⟨Z786,Z1777,Z2680,Z3868⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3994,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1052,Z2018,(R u126 (R u125 Z3208 125) 126)⟩,⟨⟨(R u1 Z423 1),Z4116,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1251,Z2205,Z3572⟩,⟨Z614,(R u29 Z1453 29),Z2450,Z3747⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1810 34),Z2753,Z3906⟩⟩,⟨⟨⟨Z287,(R Z4012 u121 121),Z287,Z287⟩,(R u82 Z1120 82),Z2056,Z3319⟩,⟨⟨Z472,(R Z4134 u112 112),Z472,Z472⟩,(R u82 Z1322 82),Z2236,Z3616⟩,⟨Z640,(R u32 Z1620 32),(R u34 (R u18 Z2560 18) 34),Z3792⟩,⟨Z917,Z1866,(R Z2881 u55 55),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z3952 u112 112),(R u1 Z99 1),(R u1 Z99 1)⟩,Z966,(R u98 Z1936 98),Z2968⟩,⟨⟨Z329,(R Z4041 u112 112),Z329,Z329⟩,(R u32 Z1184 32),Z2117,Z3441⟩,⟨⟨Z531,(R Z4158 u117 117),Z531,Z531⟩,(R (R Z1390 u95 95) u123 123),(R Z2297 u61 61),Z3684⟩,⟨(R Z748 u31 31),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2652,Z3835⟩⟩,⟨⟨⟨Z173,(R Z3973 u79 79),Z173,Z173⟩,(R u82 Z1008 82),(R Z1983 u55 55),(R Z3094 u59 59)⟩,⟨⟨Z399,Z4103,Z399,Z399⟩,Z1227,Z2166,Z3505⟩,⟨Z575,Z1418,(R u63 Z2388 63),Z3726⟩,⟨(R u32 Z791 32),Z1781,Z2691,Z3882⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z3998 u109 109),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1077 18),Z2025,(R u126 (R u125 Z3212 125) 126)⟩,⟨⟨(R u65 Z437 65),Z4120,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1286 u93 93) u121 121),(R Z2220 u123 123),Z3578⟩,⟨Z618,(R (R (R u29 Z1469 29) u31 31) u61 61),Z2459,Z3760⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1827 98),(R Z2779 u62 62),Z3910⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4020,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1130,Z2065,Z3327⟩,⟨⟨Z504,(R (R Z4138 u112 112) u121 121),Z504,Z504⟩,(R u82 Z1329 82),Z2245,Z3620⟩,⟨Z671,(R u32 (R Z1629 u31 31) 32),(R u98 (R u82 Z2586 82) 98),Z3800⟩,⟨Z934,Z1874,Z2898,(R Z3931 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3936,(R u1 Z9 1),(R u1 Z9 1)⟩,Z940,(R (R (R Z1904 u97 97) u109 109) u117 117),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z309,Z4026,Z309,Z309⟩,(R (R Z1154 u31 31) u55 55),Z2077,Z3339⟩,⟨⟨Z513,(R Z4144 u117 117),Z513,Z513⟩,Z1343,Z2258,Z3639⟩,⟨Z718,(R u34 (R u1 Z1668 1) 34),(R (R Z2615 u55 55) u59 59),Z3809⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3958 u121 121),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z972 18),(R u98 Z1944 98),(R u126 Z3003 126)⟩,⟨⟨Z342,Z4046,Z342,Z342⟩,(R u32 Z1197 32),(R u34 Z2131 34),Z3464⟩,⟨⟨Z541,(R Z4165 u121 121),Z541,Z541⟩,(R u32 Z1395 32),Z2330,Z3697⟩,⟨Z779,Z1763,Z2664,Z3848⟩⟩,⟨⟨⟨(R Z190 u66 66),(R (R Z3978 u79 79) u121 121),(R Z190 u66 66),(R Z190 u66 66)⟩,Z1023,(R (R Z2008 u111 111) u119 119),Z3117⟩,⟨⟨Z404,Z4108,Z404,Z404⟩,(R u29 Z1236 29),Z2185,Z3540⟩,⟨Z594,Z1430,(R u63 Z2398 63),Z3738⟩,⟨(R u32 Z797 32),(R Z1794 u97 97),Z2706,Z3895⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4005,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1094 18),Z2034,(R u63 Z3270 63)⟩,⟨⟨(R u65 Z447 65),(R Z4126 u109 109),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1299 18),Z2226,Z3591⟩,⟨(R u29 Z630 29),(R u32 (R u29 Z1501 29) 32),Z2512,Z3765⟩,⟨(R u82 Z906 82),(R u98 Z1839 98),(R Z2802 u117 117),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3941,(R u65 Z26 65),(R u65 Z26 65)⟩,Z951,(R u34 Z1911 34),Z2922⟩,⟨⟨Z316,Z4030,Z316,Z316⟩,(R Z1176 u95 95),Z2088,Z3385⟩,⟨⟨Z519,(R Z4148 u121 121),Z519,Z519⟩,(R (R Z1364 u31 31) u59 59),(R Z2270 u112 112),Z3651⟩,⟨Z722,(R u34 (R Z1729 u2 2) 34),Z2630,Z3817⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3963 u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z983 18),Z1958,Z3071⟩,⟨⟨(R Z352 u79 79),(R Z4083 u109 109),(R Z352 u79 79),(R Z352 u79 79)⟩,Z1205,(R u98 Z2151 98),Z3489⟩,⟨Z548,Z1403,Z2344,Z3716⟩,⟨(R u32 Z783 32),Z1768,Z2673,Z3860⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3983,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u29 Z1038 29),Z2013,(R Z3121 u123 123)⟩,⟨⟨(R u1 Z417 1),Z4112,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1245,(R Z2196 u59 59),Z3553⟩,⟨Z611,(R Z1442 u96 96),Z2446,Z3743⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1800 34),(R (R Z2722 u55 55) u61 61),Z3899⟩⟩,⟨⟨⟨Z275,Z4009,Z275,Z275⟩,(R u82 Z1113 82),Z2044,(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨Z455,(R (R Z4130 u109 109) u121 121),Z455,Z455⟩,Z1311,Z2231,Z3613⟩,⟨(R u29 Z634 29),(R u126 Z1546 126),Z2541,Z3787⟩,⟨(R u82 Z912 82),Z1852,Z2875,Z3921⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3949,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z962,(R u34 Z1922 34),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z320,Z4038,Z320,Z320⟩,(R (R Z1180 u95 95) u119 119),(R (R Z2112 u97 97) u109 109),Z3427⟩,⟨⟨Z528,Z4154,Z528,Z528⟩,Z1375,Z2283,Z3680⟩,⟨Z729,(R u98 Z1739 98),(R (R Z2645 u119 119) u123 123),Z3830⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3970 u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z999 82),Z1971,Z3091⟩,⟨⟨Z382,Z4095,Z382,Z382⟩,Z1215,(R u98 Z2158 98),Z3496⟩,⟨(R Z560 u79 79),(R u32 Z1411 32),(R u126 Z2375 126),Z3722⟩,⟨(R u32 Z787 32),Z1778,Z2681,Z3875⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3995,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1071 u93 93) u117 117),Z2019,(R u126 (R u125 Z3209 125) 126)⟩,⟨⟨(R u1 Z424 1),Z4117,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u29 Z1254 29),Z2211,Z3574⟩,⟨Z615,(R u29 Z1455 29),Z2453,Z3749⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1811 34),Z2756,Z3907⟩⟩,⟨⟨⟨Z288,Z4013,Z288,Z288⟩,(R u82 Z1121 82),(R Z2059 u112 112),Z3321⟩,⟨⟨Z486,(R Z4135 u112 112),Z486,Z486⟩,(R u82 Z1323 82),Z2240,Z3617⟩,⟨(R (R (R Z667 u79 79) u93 93) u109 109),(R u32 Z1623 32),(R u34 (R u18 Z2561 18) 34),Z3794⟩,⟨Z922,Z1867,(R Z2883 u55 55),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3953,(R u1 Z100 1),(R u1 Z100 1)⟩,Z967,(R u98 Z1937 98),Z2969⟩,⟨⟨Z330,Z4042,Z330,Z330⟩,(R u32 Z1187 32),(R u34 Z2119 34),Z3452⟩,⟨⟨Z532,(R (R Z4159 u117 117) u121 121),Z532,Z532⟩,(R Z1391 u123 123),(R Z2299 u61 61),Z3686⟩,⟨(R Z749 u31 31),Z1746,Z2653,Z3837⟩⟩,⟨⟨⟨Z175,(R Z3974 u79 79),Z175,Z175⟩,(R u82 Z1009 82),(R Z1984 u55 55),(R Z3096 u59 59)⟩,⟨⟨Z400,(R Z4104 u109 109),Z400,Z400⟩,(R Z1229 u96 96),Z2170,Z3521⟩,⟨Z585,Z1423,(R u63 Z2390 63),Z3732⟩,⟨(R u32 Z793 32),Z1789,Z2692,Z3883⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z3999 u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1081 18),Z2026,(R u126 (R u125 Z3213 125) 126)⟩,⟨⟨(R u65 Z440 65),(R Z4121 u121 121),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1288,(R (R Z2221 u111 111) u123 123),Z3579⟩,⟨(R u29 Z621 29),(R (R (R u29 Z1470 29) u31 31) u61 61),Z2460,Z3761⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1828 98),(R u126 Z2793 126),Z3912⟩⟩,⟨⟨⟨Z300,Z4022,Z300,Z300⟩,Z1135,Z2067,Z3328⟩,⟨⟨(R Z506 u66 66),(R Z4139 u112 112),(R Z506 u66 66),(R Z506 u66 66)⟩,(R u82 Z1332 82),Z2247,Z3632⟩,⟨Z694,(R u32 (R Z1630 u31 31) 32),(R u98 (R u82 Z2587 82) 98),Z3803⟩,⟨Z935,Z1875,Z2901,Z3932⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3937 u121 121),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z941,Z1905,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z310,Z4027,Z310,Z310⟩,(R (R Z1155 u31 31) u55 55),Z2080,Z3341⟩,⟨⟨Z516,Z4145,Z516,Z516⟩,Z1344,Z2259,Z3641⟩,⟨Z719,(R u34 (R u1 Z1669 1) 34),(R (R Z2616 u55 55) u59 59),Z3810⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3959,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z974 18),(R u98 Z1948 98),(R u126 Z3004 126)⟩,⟨⟨Z345,(R Z4047 u121 121),Z345,Z345⟩,(R u32 Z1199 32),(R u34 Z2134 34),Z3465⟩,⟨Z542,(R u32 Z1399 32),Z2331,Z3703⟩,⟨(R u32 Z780 32),Z1764,Z2665,Z3849⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z3979 u79 79),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u29 Z1025 29),(R (R Z2009 u111 111) u119 119),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z405,(R Z4109 u117 117),Z405,Z405⟩,Z1239,(R Z2191 u59 59),Z3542⟩,⟨Z595,Z1436,(R u63 Z2399 63),Z3739⟩,⟨Z814,(R Z1795 u97 97),Z2707,Z3896⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4006,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1103 82),Z2040,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨(R u65 Z449 65),(R Z4127 u109 109),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1303 18),Z2228,Z3593⟩,⟨Z631,(R u32 (R u29 Z1502 29) 32),Z2513,Z3773⟩,⟨(R u82 Z907 82),(R u98 Z1840 98),Z2859,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3943,(R u65 Z28 65),(R u65 Z28 65)⟩,Z952,(R u34 Z1916 34),Z2932⟩,⟨⟨Z317,(R Z4031 u121 121),Z317,Z317⟩,(R (R Z1177 u95 95) u119 119),Z2089,Z3397⟩,⟨⟨Z522,Z4149,Z522,Z522⟩,(R (R Z1366 u31 31) u59 59),(R Z2271 u112 112),Z3661⟩,⟨Z723,(R u98 Z1735 98),(R (R Z2641 u119 119) u123 123),Z3823⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3964 u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z985 18),Z1959,Z3085⟩,⟨⟨Z353,(R Z4085 u112 112),Z353,Z353⟩,Z1211,(R u98 Z2152 98),Z3491⟩,⟨Z554,Z1404,(R Z2354 u62 62),Z3718⟩,⟨Z784,Z1769,Z2678,Z3861⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3984,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u29 Z1043 29),Z2014,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u1 Z420 1),(R Z4114 u109 109),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u29 Z1247 29),Z2198,Z3560⟩,⟨Z612,(R Z1446 u96 96),Z2448,Z3745⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1801 34),(R (R Z2724 u55 55) u61 61),Z3900⟩⟩,⟨⟨⟨Z277,Z4010,Z277,Z277⟩,(R u82 Z1114 82),Z2047,Z3317⟩,⟨⟨Z460,(R Z4131 u109 109),Z460,Z460⟩,(R u82 Z1316 82),Z2233,Z3614⟩,⟨(R u29 Z637 29),(R u32 Z1617 32),(R u34 (R u18 Z2551 18) 34),Z3789⟩,⟨(R u82 Z914 82),Z1854,Z2878,Z3922⟩⟩⟩,⟨⟨⟨⟨Z88,Z3950,Z88,Z88⟩,Z963,(R u34 Z1923 34),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z322,Z4039,Z322,Z322⟩,(R (R Z1181 u95 95) u119 119),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3428⟩,⟨⟨Z529,(R Z4155 u121 121),Z529,Z529⟩,(R Z1388 u95 95),Z2285,Z3682⟩,⟨Z735,(R u98 Z1740 98),(R (R Z2646 u119 119) u123 123),Z3831⟩⟩,⟨⟨⟨Z139,(R (R Z3971 u79 79) u109 109),Z139,Z139⟩,(R u82 Z1000 82),(R Z1979 u55 55),(R Z3092 u59 59)⟩,⟨⟨Z385,(R Z4097 u121 121),Z385,Z385⟩,Z1218,(R u98 Z2161 98),Z3498⟩,⟨(R Z564 u79 79),(R u32 Z1412 32),Z2384,Z3724⟩,⟨Z788,Z1779,Z2682,Z3880⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3996,(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R Z1074 u93 93) u117 117),Z2020,(R u126 (R u125 Z3210 125) 126)⟩,⟨⟨(R u1 Z426 1),Z4118,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1259,(R (R Z2217 u111 111) u123 123),Z3575⟩,⟨Z616,(R u29 Z1464 29),Z2456,Z3756⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1813 34),Z2757,(R Z3908 u109 109)⟩⟩,⟨⟨⟨Z293,Z4014,Z293,Z293⟩,Z1126,(R Z2063 u112 112),Z3323⟩,⟨⟨Z497,(R (R Z4136 u112 112) u117 117),Z497,Z497⟩,(R u82 Z1325 82),Z2241,Z3618⟩,⟨(R (R (R Z668 u79 79) u93 93) u109 109),(R u32 (R Z1627 u31 31) 32),(R u98 (R u82 Z2577 82) 98),Z3797⟩,⟨Z924,Z1868,(R Z2884 u55 55),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3955,(R u1 Z101 1),(R u1 Z101 1)⟩,Z969,(R u98 Z1938 98),Z2981⟩,⟨⟨Z332,Z4043,Z332,Z332⟩,(R u32 Z1190 32),(R u34 Z2122 34),Z3460⟩,⟨⟨Z533,(R Z4160 u117 117),Z533,Z533⟩,(R (R Z1392 u95 95) u123 123),(R Z2300 u61 61),Z3688⟩,⟨(R Z750 u31 31),Z1751,Z2654,Z3842⟩⟩,⟨⟨⟨Z184,(R Z3975 u79 79),Z184,Z184⟩,(R u82 Z1011 82),Z1991,Z3111⟩,⟨⟨Z401,(R Z4105 u112 112),Z401,Z401⟩,(R Z1230 u96 96),Z2172,Z3524⟩,⟨Z588,Z1424,(R u63 Z2392 63),Z3733⟩,⟨(R u32 Z794 32),Z1790,Z2696,Z3884⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4000 u112 112),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1083 18),Z2028,(R (R u126 Z3229 126) u128 128)⟩,⟨⟨(R u65 Z441 65),Z4122,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u18 Z1290 18),(R (R Z2222 u111 111) u123 123),Z3582⟩,⟨Z622,(R (R (R u29 Z1471 29) u31 31) u61 61),Z2488,Z3762⟩,⟨(R u82 Z901 82),(R u98 Z1829 98),(R u126 Z2794 126),(R Z3913 u117 117)⟩⟩,⟨⟨⟨Z302,Z4023,Z302,Z302⟩,Z1141,Z2070,Z3333⟩,⟨⟨(R Z509 u66 66),Z4141,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u82 Z1334 82),Z2252,Z3633⟩,⟨Z695,(R u32 (R Z1631 u31 31) 32),Z2594,Z3805⟩,⟨Z936,Z1877,Z2904,Z3933⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3938,(R u65 Z24 65),(R u65 Z24 65)⟩,Z948,(R u34 Z1906 34),(R Z2911 u128 128)⟩,⟨⟨Z314,Z4028,Z314,Z314⟩,Z1161,Z2083,Z3382⟩,⟨⟨Z517,Z4146,Z517,Z517⟩,Z1349,Z2265,Z3642⟩,⟨Z720,(R u34 Z1720 34),(R (R Z2619 u55 55) u59 59),Z3813⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3961 u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z981 18),(R u98 Z1950 98),(R u126 Z3010 126)⟩,⟨⟨(R Z347 u79 79),Z4048,(R Z347 u79 79),(R Z347 u79 79)⟩,(R u32 Z1200 32),(R u98 Z2145 98),Z3467⟩,⟨Z546,(R u32 Z1400 32),Z2333,Z3704⟩,⟨Z781,Z1765,Z2670,Z3854⟩⟩,⟨⟨⟨Z194,Z3981,Z194,Z194⟩,(R u29 Z1032 29),(R (R Z2010 u111 111) u119 119),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z406,Z4110,Z406,Z406⟩,(R u29 Z1241 29),(R Z2193 u59 59),Z3543⟩,⟨Z600,Z1440,(R u63 Z2401 63),Z3741⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),(R Z1796 u97 97),Z2719,(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4007 u117 117),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1107 82),Z2041,(R u63 Z3272 63)⟩,⟨⟨(R u65 Z450 65),(R (R Z4128 u109 109) u117 117),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1305 18),Z2229,Z3595⟩,⟨(R u29 Z632 29),(R u32 (R u29 Z1503 29) 32),(R (R Z2538 u97 97) u121 121),Z3774⟩,⟨(R u82 Z909 82),(R u98 Z1841 98),Z2871,(R Z3919 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3944,(R u65 Z29 65),(R u65 Z29 65)⟩,Z960,(R u34 Z1917 34),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z318,Z4032,Z318,Z318⟩,(R Z1178 u119 119),Z2094,Z3422⟩,⟨⟨Z524,Z4150,Z524,Z524⟩,(R (R Z1367 u31 31) u59 59),(R Z2275 u112 112),Z3668⟩,⟨Z725,(R u98 Z1736 98),(R (R Z2642 u119 119) u123 123),Z3826⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3967 u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z997 82),Z1962,Z3086⟩,⟨⟨Z363,Z4088,Z363,Z363⟩,Z1212,(R u98 Z2154 98),Z3493⟩,⟨Z558,(R u32 Z1406 32),(R Z2355 u62 62),Z3719⟩,⟨(R u32 Z785 32),Z1770,Z2679,Z3866⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3993,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1046,Z2016,(R Z3123 u128 128)⟩,⟨⟨(R u1 Z421 1),(R Z4115 u112 112),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u29 Z1248 29),Z2200,Z3564⟩,⟨Z613,(R u29 Z1452 29),Z2449,Z3746⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1802 34),(R (R Z2726 u55 55) u61 61),Z3901⟩⟩,⟨⟨⟨Z283,(R Z4011 u121 121),Z283,Z283⟩,(R u82 Z1115 82),Z2053,Z3318⟩,⟨⟨Z469,(R Z4133 u112 112),Z469,Z469⟩,(R u82 Z1319 82),Z2235,Z3615⟩,⟨(R u29 Z638 29),(R u32 Z1618 32),(R u34 (R u18 Z2557 18) 34),Z3791⟩,⟨(R u82 (R Z916 u66 66) 82),Z1860,(R Z2880 u55 55),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z3951 u109 109),(R u1 Z89 1),(R u1 Z89 1)⟩,Z964,(R u98 Z1932 98),Z2965⟩,⟨⟨Z323,(R Z4040 u109 109),Z323,Z323⟩,Z1182,(R (R (R Z2116 u97 97) u109 109) u121 121),Z3437⟩,⟨⟨Z530,Z4156,Z530,Z530⟩,(R (R Z1389 u95 95) u123 123),Z2294,Z3683⟩,⟨(R Z747 u31 31),(R u98 Z1742 98),Z2647,Z3832⟩⟩,⟨⟨⟨Z172,(R (R Z3972 u79 79) u112 112),Z172,Z172⟩,(R u82 Z1007 82),(R Z1982 u55 55),(R Z3093 u59 59)⟩,⟨⟨Z395,Z4099,Z395,Z395⟩,Z1224,(R u98 Z2163 98),Z3500⟩,⟨Z565,(R u32 Z1413 32),(R u63 Z2385 63),Z3725⟩,⟨(R u32 Z789 32),Z1780,Z2690,Z3881⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z3997 u109 109),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1076,Z2021,(R u126 (R u125 Z3211 125) 126)⟩,⟨⟨(R u65 Z434 65),(R Z4119 u117 117),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1264,(R (R Z2219 u111 111) u123 123),Z3577⟩,⟨Z617,(R (R u29 Z1468 29) u31 31),Z2458,Z3758⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1826 98),(R Z2778 u62 62),(R Z3909 u112 112)⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4017,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1129,Z2064,Z3325⟩,⟨⟨Z498,(R Z4137 u112 112),Z498,Z498⟩,(R u82 Z1328 82),Z2242,Z3619⟩,⟨(R (R (R Z670 u79 79) u93 93) u109 109),(R u32 (R Z1628 u31 31) 32),(R u98 (R u82 Z2583 82) 98),Z3799⟩,⟨Z926,Z1872,Z2897,(R Z3930 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z3956 u117 117),(R u1 Z102 1),(R u1 Z102 1)⟩,Z970,(R u98 Z1942 98),(R Z2990 u62 62)⟩,⟨⟨Z333,Z4044,Z333,Z333⟩,(R u32 Z1191 32),(R u34 Z2125 34),Z3462⟩,⟨⟨Z534,(R Z4162 u121 121),Z534,Z534⟩,(R (R Z1393 u95 95) u123 123),(R Z2302 u61 61),Z3689⟩,⟨Z777,Z1752,Z2655,Z3845⟩⟩,⟨⟨⟨Z185,(R (R Z3976 u79 79) u117 117),Z185,Z185⟩,(R u82 Z1012 82),(R (R Z2005 u111 111) u119 119),Z3112⟩,⟨⟨Z402,Z4106,Z402,Z402⟩,(R Z1234 u96 96),Z2174,Z3536⟩,⟨Z590,Z1428,(R u63 Z2394 63),Z3735⟩,⟨Z795,Z1791,Z2697,Z3885⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4002,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1087 18),Z2029,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u65 Z443 65),(R (R Z4124 u109 109) u112 112),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1293 18),Z2223,Z3585⟩,⟨Z625,(R (R (R u29 Z1473 29) u31 31) u61 61),Z2499,Z3763⟩,⟨(R u82 Z902 82),(R u98 Z1836 98),Z2795,Z3914⟩⟩,⟨⟨⟨Z305,(R Z4024 u109 109),Z305,Z305⟩,(R (R Z1151 u31 31) u55 55),Z2074,Z3335⟩,⟨⟨(R Z510 u66 66),Z4142,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1337,Z2253,Z3635⟩,⟨Z715,(R u34 (R u1 Z1663 1) 34),Z2597,Z3806⟩,⟨Z937,Z1882,(R (R Z2906 u119 119) u128 128),Z3934⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
