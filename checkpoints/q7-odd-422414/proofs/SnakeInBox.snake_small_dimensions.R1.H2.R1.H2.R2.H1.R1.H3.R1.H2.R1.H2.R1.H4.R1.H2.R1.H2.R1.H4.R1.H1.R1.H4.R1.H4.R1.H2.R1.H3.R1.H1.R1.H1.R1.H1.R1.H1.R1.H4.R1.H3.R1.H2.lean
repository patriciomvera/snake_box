import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2261234 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 10603487262) (lf 155659) (lf 155659)) (lf 127005875364007) (lf 15906513101) (lf 70926621122617)) (node (node (lf 43431850270731) (lf 15369420854) (lf 43431850270731) (lf 43431850270731)) (lf 96768768688294) (lf 6241820755) (lf 3375385)) (node (node (lf 46731190542357) (lf 1876074) (lf 46731190542357) (lf 46731190542357)) (lf 101717107859607) (lf 14832803997) (lf 3359055)) (node (lf 8117414155484147122316) (lf 1679561) (lf 136905372803241) (lf 3219847))) (node (node (node (lf 2617368583) (lf 136350046027806) (lf 2617368583) (lf 2617368583)) (lf 12416524455) (lf 114363102445710) (lf 136905574121656)) (node (node (lf 113810124972175) (lf 933946) (lf 113810124972175) (lf 113810124972175)) (lf 132503030849681) (lf 14564352199) (lf 3260709)) (node (node (lf 12282175639) (lf 16643981426) (lf 12282175639) (lf 12282175639)) (lf 12416639157) (lf 12987084341976450662480) (lf 3318163)) (node (lf 1302681) (lf 15503843527) (lf 16175177933) (lf 100065222246416))) (node (node (node (lf 900812294115631238) (lf 1335397) (lf 900812294115631238) (lf 900812294115631238)) (lf 96218878664843) (lf 62128917192721) (lf 8658034801)) (node (node (lf 10035244958226898321416) (lf 16107724912) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 63225610002451) (lf 66526426767385) (lf 3391797)) (node (lf 12416393367) (lf 1414163272303001626) (lf 1908965) (lf 3359083)) (node (lf 811043) (lf 14564270279) (lf 13577312604388730732592) (lf 95667712540696))) (node (node (node (lf 11476885643) (lf 11677679662) (lf 11476885643) (lf 11476885643)) (lf 12684992653) (lf 132505178546321) (lf 3547567)) (node (node (lf 5570256915) (lf 1876058) (lf 5570256915) (lf 5570256915)) (lf 12416622771) (lf 50033349713947) (lf 3244349)) (node (lf 50029859659787) (lf 1548473) (lf 66528037642343) (lf 3424627)) (node (lf 1026919682631073954) (lf 927853687049044106) (lf 1666395641519816754) (lf 10469269532)))) (node (node (node (node (lf 1335431) (lf 10603675678) (lf 1335431) (lf 1335431)) (lf 8486322024707362447522) (lf 1695823) (lf 70926621024313)) (node (node (lf 25840603766799) (lf 12214747190) (lf 25840603766799) (lf 25840603766799)) (lf 1450033) (lf 5973385237) (lf 3244315)) (node (node (lf 954862087519273109) (lf 1876082) (lf 954862087519273109) (lf 954862087519273109)) (lf 101167352037526) (lf 6510338127) (lf 3490127)) (node (lf 1288081172555055126) (lf 1876173) (lf 9150634525732254580904) (lf 3408255))) (node (node (node (lf 4765048839) (lf 12215148598) (lf 4765048839) (lf 4765048839)) (lf 12416524425) (lf 44535523155985) (lf 2007277)) (node (node (lf 113811198697611) (lf 737347) (lf 113811198697611) (lf 113811198697611)) (lf 11879653521) (lf 14497235142) (lf 3211559)) (node (lf 100615985488007) (lf 16711622839) (lf 123709823844560) (lf 3539297)) (node (lf 1286297) (lf 8486430125394151096454) (lf 1080994217999302828) (lf 9664413712))) (node (node (node (lf 1812062219) (lf 1335402) (lf 1812062219) (lf 1812062219)) (lf 1417261) (lf 114912858316945) (lf 3162371)) (node (node (lf 10035389090457605734408) (lf 16644595832) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 100617462112403) (lf 15101272265) (lf 3424567)) (node (lf 7969822186296669536392) (lf 33539064504349) (lf 1612345848116297798) (lf 3178861)) (node (lf 1859747) (lf 15638077641) (lf 132507057856689) (lf 13087473688))) (node (node (node (lf 15944059559947) (lf 126455514972206) (lf 15944059559947) (lf 15944059559947)) (lf 1433647) (lf 8855378520966094717072) (lf 3457291)) (node (node (lf 10403094675) (lf 933978) (lf 10403094675) (lf 10403094675)) (lf 12416622741) (lf 12765570287405265141786) (lf 3547567)) (node (lf 87421711769739) (lf 1597507) (lf 66527500754985) (lf 3178869)) (node (lf 56628540153895) (lf 5436448843) (lf 66528306159701) (lf 10469457948)))) (node (node (node (node (lf 1597579) (lf 10603937822) (lf 1597579) (lf 1597579)) (lf 1384489) (lf 12322848423588720623630) (lf 13872528070710125068344)) (node (node (lf 43432789794827) (lf 13825065018) (lf 43432789794827) (lf 43432789794827)) (lf 62125695688721) (lf 14564368595) (lf 3408159)) (node (node (lf 17044108140551) (lf 131956831289446) (lf 17044108140551) (lf 17044108140551)) (lf 66524279136309) (lf 6375989279) (lf 3162451)) (node (lf 10671579287) (lf 56630151028807) (lf 1630362445917470794) (lf 3539327))) (node (node (node (lf 13355835527) (lf 1597603) (lf 13355835527) (lf 13355835527)) (lf 58827026571307) (lf 53331750412305) (lf 1941693)) (node (node (lf 113811198828687) (lf 1876035) (lf 113811198828687) (lf 113811198828687)) (lf 8855234388183685070992) (lf 14094483606) (lf 3408175)) (node (lf 6715326495144419672198) (lf 136901614280857) (lf 106994141352965631956762658) (lf 3408231)) (node (lf 1253521) (lf 7047028807) (lf 62129722695729) (lf 9664544784))) (node (node (node (lf 5033385995) (lf 1335410) (lf 5033385995) (lf 5033385995)) (lf 7315267629) (lf 132506252353743) (lf 3260675)) (node (node (lf 7674638247921714299016) (lf 15369617486) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1482805) (lf 14564270233) (lf 3211577)) (node (lf 32437673631771) (lf 12685058205) (lf 128108608643239) (lf 3285391)) (node (lf 1417379) (lf 50033081294923) (lf 132506990739632) (lf 10201374744))) (node (node (node (lf 95118293049483) (lf 136351119769646) (lf 95118293049483) (lf 95118293049483)) (lf 1360113478899417126) (lf 63227623530515) (lf 3490065)) (node (node (lf 12013723795) (lf 126458870415456) (lf 12013723795) (lf 12013723795)) (lf 1499191) (lf 53332555816989) (lf 3260741)) (node (lf 1286173) (lf 811075) (lf 108807751456828358694338600) (lf 3252619)) (node (lf 56628540137479) (lf 6241787981) (lf 13724918087123332661300) (lf 123155772080156)))) (node (node (node (node (lf 1006706695) (lf 126454441230366) (lf 1006706695) (lf 1006706695)) (lf 7046766631) (lf 114912858267791) (lf 136905641238713)) (node (node (lf 81605370723237347941498886) (lf 1876026) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 11879702697) (lf 14832836821) (lf 3522847)) (node (node (lf 10268893331) (lf 933994) (lf 10268893331) (lf 10268893331)) (lf 66524279119897) (lf 106390194929471084095537232) (lf 3391835)) (node (lf 10671595673) (lf 12027736546106338197510) (lf 1941613) (lf 85771570872336))) (node (node (node (lf 13745036271623) (lf 1335386) (lf 13745036271623) (lf 13745036271623)) (lf 58827026554891) (lf 62127843418129) (lf 16443482301)) (node (node (lf 7600842271574514024582) (lf 15436636262) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 63225878454323) (lf 66526426865689) (lf 3522863)) (node (lf 48932092846089) (lf 9150418326558640242840) (lf 860261) (lf 3539303)) (node (lf 1008893188419813520) (lf 7047159881) (lf 70926084153393) (lf 85772107743256))) (node (node (node (lf 10403029131) (lf 11677417518) (lf 10403029131) (lf 10403029131)) (lf 15906218155) (lf 123709085556881) (lf 3416479)) (node (node (lf 1812127763) (lf 13825359950) (lf 1812127763) (lf 1812127763)) (lf 4094107701) (lf 9150593986187708924056) (lf 3473723)) (node (lf 50031738724379) (lf 1548445) (lf 1044962122311188646) (lf 3482023)) (node (lf 1876137) (lf 50033081278475) (lf 64329148555347) (lf 131951596797976))) (node (node (node (lf 918820095555379338) (lf 113261912113206) (lf 918820095555379338) (lf 918820095555379338)) (lf 97318524510375) (lf 14295916691) (lf 3490067)) (node (node (lf 14161436819) (lf 136354475212896) (lf 14161436819) (lf 14161436819)) (lf 1396146674501828646) (lf 53332555702301) (lf 3211591)) (node (lf 10478020865789331144716) (lf 1859779) (lf 132506789404841) (lf 3473785)) (node (lf 127005338443943) (lf 14832738507) (lf 16443416757) (lf 10469851164))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 10940039198) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 127005338427527) (lf 15906611405) (lf 66528306077785)) (node (node (lf 17043571204103) (lf 126456051843126) (lf 17043571204103) (lf 17043571204103)) (lf 96768768688270) (lf 7852433491) (lf 3424537)) (node (node (lf 10182981059645553156114) (lf 16107044965) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 100617327796375) (lf 14832738461) (lf 3408207)) (node (lf 1302559) (lf 1745097) (lf 132506789159081) (lf 3416479))) (node (node (node (lf 4764852231) (lf 11677319203) (lf 4764852231) (lf 4764852231)) (lf 15637749927) (lf 113813011087502) (lf 136905573990584)) (node (node (lf 113811198713999) (lf 16643981370) (lf 113811198713999) (lf 113811198713999)) (lf 11879686289) (lf 14564352151) (lf 3309861)) (node (lf 100615985488019) (lf 136901614297269) (lf 15101305049) (lf 3375457)) (node (lf 1302673) (lf 13893165191) (lf 16175177901) (lf 9664151568))) (node (node (node (lf 900812294652502150) (lf 15435874339) (lf 900812294652502150) (lf 900812294652502150)) (lf 95669055742114) (lf 101553901283135817486237712) (lf 8658034785)) (node (node (lf 10035389073414974177288) (lf 933955) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 63225878437907) (lf 15101272277) (lf 3506485)) (node (lf 14563877015) (lf 1414163272302936090) (lf 1941733) (lf 3391851)) (node (lf 1368227) (lf 15638012103) (lf 13577380161132188794928) (lf 100065759117336))) (node (node (node (lf 13624369291) (lf 123156980039726) (lf 13624369291) (lf 13624369291)) (lf 15906349229) (lf 132506252353681) (lf 3383707)) (node (node (lf 5570453523) (lf 15435874394) (lf 5570453523) (lf 5570453523)) (lf 12685058227) (lf 12765570287955625001034) (lf 3277117)) (node (lf 50031738740763) (lf 1548465) (lf 62129454243913) (lf 3473779)) (node (lf 1368103) (lf 112163810721930) (lf 1666395641519685682) (lf 10940022812)))) (node (node (node (node (lf 1597575) (lf 10603749406) (lf 1597575) (lf 1597575)) (lf 8486285992611741450374) (lf 44535523139599) (lf 66527500640313)) (node (node (lf 43432789811215) (lf 136351656640566) (lf 43432789811215) (lf 43432789811215)) (lf 26941189365777) (lf 7852499029) (lf 3391773)) (node (node (lf 1237015) (lf 16643981413) (lf 1237015) (lf 1237015)) (lf 100617260679318) (lf 6510338079) (lf 3539279)) (node (lf 1288081172555055118) (lf 1876181) (lf 9150666052578913616040) (lf 3441023))) (node (node (node (lf 13355786375) (lf 475171) (lf 13355786375) (lf 13355786375)) (lf 15637881001) (lf 53331750412361) (lf 2007261)) (node (node (lf 96217938911367) (lf 1597530) (lf 96217938911367) (lf 96217938911367)) (lf 16174686377) (lf 118761350283414) (lf 3309863)) (node (lf 10671546503) (lf 136901614297257) (lf 1859683) (lf 3162467)) (node (lf 15100780697) (lf 1646665) (lf 1974385) (lf 123154966773776))) (node (node (node (lf 2885804043) (lf 16107044899) (lf 2885804043) (lf 2885804043)) (lf 3288703019) (lf 123709085573321) (lf 3187075)) (node (node (lf 11879456911) (lf 13825163342) (lf 11879456911) (lf 11879456911)) (lf 100067639189666) (lf 16711950553) (lf 3473719)) (node (lf 1269787) (lf 33539064438813) (lf 1612345848116297766) (lf 3244397)) (node (lf 434217) (lf 15638143177) (lf 132507057660081) (lf 113259898847256))) (node (node (node (lf 24740957921293) (lf 11677810734) (lf 24740957921293) (lf 24740957921293)) (lf 26941189349415) (lf 8855446076609772716176) (lf 3244301)) (node (node (lf 12013707411) (lf 16643981402) (lf 12013707411) (lf 12013707411)) (lf 16443187381) (lf 1810525) (lf 3178821)) (node (lf 86871888846994) (lf 581699) (lf 66528037642313) (lf 3277173)) (node (lf 30239724199943) (lf 6241755211) (lf 66528306159669) (lf 13087506460)))) (node (node (node (node (lf 1335443) (lf 123155906297886) (lf 1335443) (lf 1335443)) (lf 3288670247) (lf 12322848423588720590862) (lf 13872496542763149099064)) (node (node (lf 25840603750407) (lf 737338) (lf 25840603750407) (lf 25840603750407)) (lf 11216124826914660876304) (lf 14832804051) (lf 3440927)) (node (node (lf 30238650343447) (lf 15435972710) (lf 30238650343447) (lf 30238650343447)) (lf 31339772715033) (lf 1843297) (lf 3277139)) (node (lf 10671579279) (lf 56630151012359) (lf 1630362445917470762) (lf 3277185))) (node (node (node (lf 11208417415) (lf 13825064995) (lf 11208417415) (lf 11208417415)) (lf 58827831877675) (lf 62127843434513) (lf 1810621)) (node (node (lf 6420178585566483398790) (lf 1597541) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 1466419) (lf 1777753) (lf 3440943)) (node (lf 1253401) (lf 12416524441) (lf 125359560868002) (lf 3424615)) (node (lf 15100747921) (lf 5973352521) (lf 70926084186193) (lf 131951059927056))) (node (node (node (lf 5033517067) (lf 16643981347) (lf 5033517067) (lf 5033517067)) (lf 7315365933) (lf 123709085573265) (lf 3293443)) (node (node (lf 1204243) (lf 126457662455886) (lf 1204243) (lf 1204243)) (lf 3825639475) (lf 16711884953) (lf 3359035)) (node (lf 50029859676187) (lf 1548469) (lf 128108608413863) (lf 3375473)) (node (lf 1482915) (lf 58829174317131) (lf 132506990543024) (lf 15369175064))) (node (node (node (lf 112710479126669) (lf 12214288438) (lf 112710479126669) (lf 112710479126669)) (lf 1360113478899417102) (lf 63228026183699) (lf 3522833)) (node (node (lf 14161207443) (lf 15033253984) (lf 14161207443) (lf 14161207443)) (lf 31339772796967) (lf 51133398294557) (lf 3293509)) (node (lf 51129237069845) (lf 1630403) (lf 108807751488355205353373736) (lf 3375481)) (node (lf 88858040197222780681601030) (lf 7315529805) (lf 16712114389) (lf 10469810204)))) (node (node (node (node (lf 2617319431) (lf 10604068894) (lf 2617319431) (lf 2617319431)) (lf 7046832169) (lf 113813078204559) (lf 136905641107641)) (node (node (lf 113809185431691) (lf 15435874362) (lf 113809185431691) (lf 113809185431691)) (lf 97318524493969) (lf 16443449557) (lf 3178789)) (node (node (lf 10671562903) (lf 16643981418) (lf 10671562903) (lf 10671562903)) (lf 66524279021593) (lf 12986944728738600517712) (lf 3440987)) (node (lf 10671595665) (lf 13893181639) (lf 62129722712141) (lf 86871082516496))) (node (node (node (lf 22541666230281) (lf 15033172003) (lf 22541666230281) (lf 22541666230281)) (lf 58827831861259) (lf 62128917192777) (lf 134156258083004)) (node (node (lf 1187857) (lf 868419) (lf 1187857) (lf 1187857)) (lf 63225475784723) (lf 66526963769417) (lf 3178801)) (node (lf 10330428896601853558792) (lf 33539064487963) (lf 893029) (lf 3211625)) (node (lf 319523) (lf 7047028745) (lf 70926083956785) (lf 86871619387416))) (node (node (node (lf 10403045515) (lf 11677491246) (lf 10403045515) (lf 10403045515)) (lf 12685025453) (lf 132505178579089) (lf 3449251)) (node (node (lf 3422740499) (lf 136353267253326) (lf 3422740499) (lf 3422740499)) (lf 7852204085) (lf 51133398278219) (lf 3506491)) (node (lf 32437673615379) (lf 12685058205) (lf 127558852591782) (lf 3539313)) (node (lf 1482925) (lf 58829979607051) (lf 64329148424243) (lf 10201481240))) (node (node (node (lf 1171471) (lf 12214550582) (lf 1171471) (lf 1171471)) (lf 97318524477583) (lf 116562394103954) (lf 3178773)) (node (node (lf 7748434236364146507923) (lf 15435874405) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1396146674501828630) (lf 15101305045) (lf 3342663)) (node (lf 10478164998020038606868) (lf 11953940565911115726914) (lf 136904835915977) (lf 3506553)) (node (lf 100616656707719) (lf 15906480331) (lf 1117027413064843444) (lf 131951865233436))))) (node (node (node (node (node (lf 1138823) (lf 95668115193886) (lf 1138823) (lf 1138823)) (lf 127005875298439) (lf 15906480269) (lf 66528306077753)) (node (node (lf 25839664226311) (lf 12214681654) (lf 25839664226311) (lf 25839664226311)) (lf 96768768655502) (lf 6241853525) (lf 3490073)) (node (node (lf 117108525670547) (lf 16108003440) (lf 117108525670547) (lf 117108525670547)) (lf 101167352135846) (lf 1008927826794610844) (lf 3440975)) (node (lf 17044242358287) (lf 1876169) (lf 136904835670185) (lf 3359103))) (node (node (node (lf 2617434119) (lf 11678277678) (lf 2617434119) (lf 2617434119)) (lf 12416589993) (lf 1712209) (lf 136904768684216)) (node (node (lf 96217938911371) (lf 13825065027) (lf 96217938911371) (lf 96217938911371)) (lf 16174686381) (lf 14564253847) (lf 3326245)) (node (lf 10671546515) (lf 12416639145) (lf 15101305041) (lf 3490145)) (node (lf 1843359) (lf 127007486173319) (lf 132507057627309) (lf 13087408144))) (node (node (node (lf 1138699) (lf 15436374118) (lf 1138699) (lf 1138699)) (lf 94569476931722) (lf 123709085573325) (lf 8657969249)) (node (node (lf 10035389090457605750796) (lf 1597554) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 92487031301390908245950482) (lf 16711885013) (lf 3359031)) (node (lf 14563877013) (lf 1414162721943142426) (lf 2007269) (lf 3457387)) (node (lf 1400995) (lf 13490512009) (lf 13577380161131920359472) (lf 10201022488))) (node (node (node (lf 13624500363) (lf 11677769774) (lf 13624500363) (lf 13624500363)) (lf 15906218125) (lf 8855446076609906966728) (lf 3227913)) (node (node (lf 82814444134824463330082835) (lf 868442) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16443154611) (lf 12765570287955625000986) (lf 3309885)) (node (lf 85232590957988797898440714) (lf 1515697) (lf 62129454243881) (lf 3506547)) (node (lf 30239724216359) (lf 113263322349706) (lf 1666395090623021106) (lf 95667980976156)))) (node (node (node (node (lf 1204363) (lf 13087522846) (lf 1204363) (lf 1204363)) (lf 8486322021408760414342) (lf 43435743043599) (lf 13872528070710125199448)) (node (node (lf 43433863553039) (lf 548922) (lf 43433863553039) (lf 43433863553039)) (lf 62125695688749) (lf 6241820693) (lf 3522845)) (node (node (lf 17044108140563) (lf 16644874360) (lf 17044108140563) (lf 17044108140563)) (lf 1515577) (lf 6376087631) (lf 3211601)) (node (lf 1288081172555022350) (lf 1026937276964864194) (lf 59930565173291) (lf 3473791))) (node (node (node (lf 10134610055) (lf 1335354) (lf 10134610055) (lf 10134610055)) (lf 1400875) (lf 44535523123217) (lf 2007229)) (node (node (lf 113810124955783) (lf 15033172035) (lf 113810124955783) (lf 113810124955783)) (lf 132503030800529) (lf 14497235094) (lf 3162411)) (node (lf 12282224791) (lf 12416622745) (lf 63229100089443) (lf 3309923)) (node (lf 1286289) (lf 5436416071) (lf 70926084186217) (lf 15369109520))) (node (node (node (lf 5033287691) (lf 16107462768) (lf 5033287691) (lf 5033287691)) (lf 4094009387) (lf 132505178595529) (lf 3195139)) (node (node (lf 14026940559) (lf 123159127523406) (lf 14026940559) (lf 14026940559)) (lf 98968060313746) (lf 15101272217) (lf 3506487)) (node (lf 17044376608787) (lf 1423171021246464044) (lf 1612345848116068390) (lf 3309933)) (node (lf 434221) (lf 14564270217) (lf 132506789224625) (lf 10201284632))) (node (node (node (lf 42333143965709) (lf 131953073193006) (lf 42333143965709) (lf 42333143965709)) (lf 26941189316623) (lf 1728595) (lf 3244303)) (node (node (lf 14161191059) (lf 15033213024) (lf 14161191059) (lf 14161191059)) (lf 16443220149) (lf 53332555817045) (lf 3195205)) (node (lf 86871888846986) (lf 614467) (lf 66528037642281) (lf 3309941)) (node (lf 56628540203047) (lf 7315497035) (lf 64329148440629) (lf 113260167282716)))) (node (node (node (node (lf 1597587) (lf 10604027934) (lf 1597587) (lf 1597587)) (lf 3825541159) (lf 12322848423038629232654) (lf 13872528070709319761976)) (node (node (lf 43432789794823) (lf 15033172026) (lf 43432789794823) (lf 43432789794823)) (lf 11879702701) (lf 16443416787) (lf 3473695)) (node (node (lf 30238650327059) (lf 136354877866086) (lf 30238650327059) (lf 30238650327059)) (lf 66524279136297) (lf 53332555800657) (lf 3342675)) (node (lf 10671546511) (lf 12027628456416746422278) (lf 1630362445917274154) (lf 3309953))) (node (node (node (lf 13355901063) (lf 13825761358) (lf 13355901063) (lf 13355901063)) (lf 32438747488267) (lf 62128917192781) (lf 16443613405)) (node (node (lf 7600770206283894702214) (lf 1876163) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 32439284441139) (lf 66526963769429) (lf 3457327)) (node (lf 31337759301641) (lf 16711622825) (lf 1876069) (lf 3457383)) (node (lf 1843353) (lf 7047094345) (lf 70926084186161) (lf 9664610320))) (node (node (node (lf 80396297311661228071944203) (lf 16644333688) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 11879686315) (lf 132505178595473) (lf 3326211)) (node (node (lf 1812111379) (lf 13825294414) (lf 1812111379) (lf 1812111379)) (lf 4094074931) (lf 136904298930389) (lf 3391803)) (node (lf 32437539397651) (lf 12684992669) (lf 127558852821190) (lf 3441009)) (node (lf 1417385) (lf 58829979623499) (lf 132506722107568) (lf 126454038577176))) (node (node (node (lf 112711552966797) (lf 12214362166) (lf 112711552966797) (lf 112711552966797)) (lf 1360113478899384334) (lf 12470404363979179180050) (lf 3391763)) (node (node (lf 12013756563) (lf 131956428636256) (lf 12013756563) (lf 12013756563)) (lf 31339772698647) (lf 51133398229021) (lf 3342661)) (node (lf 51131384569883) (lf 1663171) (lf 136905372803303) (lf 3424633)) (node (lf 88859811084653856798556166) (lf 7315628109) (lf 16712114357) (lf 15369207836)))) (node (node (node (node (lf 4764803079) (lf 131951999451166) (lf 4764803079) (lf 4764803079)) (lf 7046897705) (lf 114363102478534) (lf 136904835801273)) (node (node (lf 113809185431687) (lf 868410) (lf 113809185431687) (lf 113809185431687)) (lf 11879702673) (lf 14564368533) (lf 3195173)) (node (node (lf 100615582834823) (lf 16107061360) (lf 100615582834823) (lf 100615582834823)) (lf 11511308765289750364200) (lf 12987084341976450695256) (lf 3490139)) (node (lf 1302685) (lf 127007486189767) (lf 62129722712109) (lf 10939924496))) (node (node (node (lf 40133852274697) (lf 15033720928) (lf 40133852274697) (lf 40133852274697)) (lf 90067113590792198824411146) (lf 53331750363153) (lf 1056863)) (node (node (lf 44533509398543) (lf 1597546) (lf 44533509398543) (lf 44533509398543)) (lf 32439284424723) (lf 53332287234073) (lf 3162419)) (node (lf 10330573028832560988180) (lf 32439015923739) (lf 958565) (lf 3309929)) (node (lf 352291) (lf 99135754527527676485877768) (lf 13577380161132188991568) (lf 10200834072))) (node (node (node (lf 11476787339) (lf 13087653934) (lf 11476787339) (lf 11476787339)) (lf 11879686285) (lf 132506252353737) (lf 3482023)) (node (node (lf 5570224147) (lf 15033172058) (lf 5570224147) (lf 5570224147)) (lf 7852236853) (lf 51133398278171) (lf 3522875)) (node (lf 50029859659795) (lf 12684992669) (lf 127008761233574) (lf 3359091)) (node (lf 1876141) (lf 99740291179273090748661770) (lf 63228563054643) (lf 136349643374616))) (node (node (node (lf 17043571204107) (lf 123157516910646) (lf 17043571204107) (lf 17043571204107)) (lf 96218744414351) (lf 1744981) (lf 3227925)) (node (node (lf 15944596496403) (lf 15436914790) (lf 15944596496403) (lf 15944596496403)) (lf 1396146674501730326) (lf 15101305037) (lf 3424585)) (node (lf 10478164998020038606860) (lf 1646787) (lf 136904835915945) (lf 3539321)) (node (lf 127005875314855) (lf 13758980237) (lf 2039929) (lf 10469916700))))) (node (node (node (node (node (lf 1204359) (lf 100066161770526) (lf 1204359) (lf 1204359)) (lf 6715398561535624495238) (lf 8707854109071898132620) (lf 70926621024345)) (node (node (lf 43431850270727) (lf 131953610063926) (lf 43431850270727) (lf 43431850270727)) (lf 96218677297294) (lf 7852466261) (lf 3522841)) (node (node (lf 954848893111279762) (lf 933989) (lf 954848893111279762) (lf 954848893111279762)) (lf 101167352135830) (lf 6510338139) (lf 3457359)) (node (lf 10551960965571011592206) (lf 1745101) (lf 8855486620552901755048) (lf 3383707))) (node (node (node (lf 4764917767) (lf 12214255651) (lf 4764917767) (lf 4764917767)) (lf 15637815465) (lf 53331750412365) (lf 1121530463204868280)) (node (node (lf 113810124955787) (lf 13826023502) (lf 113810124955787) (lf 113810124955787)) (lf 132503030833297) (lf 14161600663) (lf 3162407)) (node (lf 12282159251) (lf 12416639129) (lf 15101272273) (lf 3514795)) (node (lf 10537345169) (lf 15503777927) (lf 15906480301) (lf 113259361976336))) (node (node (node (lf 5033271307) (lf 868387) (lf 5033271307) (lf 5033271307)) (lf 95668988559498) (lf 132505178595533) (lf 1729453183464243296)) (node (node (lf 10035389090457605750792) (lf 16643981379) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 92487031319405306755432466) (lf 14564368537) (lf 3408183)) (node (lf 14564139161) (lf 1548349) (lf 1892455) (lf 3506539)) (node (lf 1466531) (lf 14564335817) (lf 132507057856721) (lf 10201096216))) (node (node (node (lf 7453250302387237781643) (lf 15369355310) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 8707709976289488486540) (lf 8265082710607389065360) (lf 3391755)) (node (node (lf 10134659219) (lf 16107044954) (lf 10134659219) (lf 10134659219)) (lf 12685090997) (lf 12765570287955624935450) (lf 3350935)) (node (lf 87421711769747) (lf 12617973936) (lf 66527500755017) (lf 3539315)) (node (lf 56628003282983) (lf 1679437) (lf 2007157) (lf 100066027552796)))) (node (node (node (node (lf 1335435) (lf 113260301500446) (lf 1335435) (lf 1335435)) (lf 8486322024707295297670) (lf 12322848423588720623686) (lf 13872528070710125199416)) (node (node (lf 25840603750411) (lf 1597498) (lf 25840603750411) (lf 25840603750411)) (lf 26941189333009) (lf 7852433429) (lf 3359007)) (node (node (lf 30238247673875) (lf 15435907174) (lf 30238247673875) (lf 30238247673875)) (lf 31339772813337) (lf 6376087583) (lf 3244369)) (node (lf 10551960965571011592206) (lf 1630279) (lf 58830516477995) (lf 3506559))) (node (node (node (lf 11208351879) (lf 1335363) (lf 11208351879) (lf 11208351879)) (lf 32438747504683) (lf 62128917192783) (lf 1941725)) (node (node (lf 113811198697607) (lf 15033983072) (lf 113811198697607) (lf 113811198697607)) (lf 16174686353) (lf 14497136790) (lf 3309867)) (node (lf 12282159239) (lf 16711622837) (lf 106993846205060452603936802) (lf 3359079)) (node (lf 1843357) (lf 5973286983) (lf 62129722695761) (lf 126453501706256))) (node (node (node (lf 2885902347) (lf 933923) (lf 2885902347) (lf 2885902347)) (lf 7315234859) (lf 114912858284177) (lf 3227907)) (node (node (lf 14027202705) (lf 13825253454) (lf 14027202705) (lf 14027202705)) (lf 100067571941522) (lf 16711885001) (lf 3522871)) (node (lf 17044376608779) (lf 1423171020843745308) (lf 1612345298024710182) (lf 3342701)) (node (lf 10773348927599370633250) (lf 1663051) (lf 132506990739664) (lf 123155503644696))) (node (node (node (lf 9887797121271134789642) (lf 11677876270) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 25841409253391) (lf 63228026200147) (lf 3457297)) (node (node (lf 10403111059) (lf 15369764960) (lf 10403111059) (lf 10403111059)) (lf 9002857885867424759956) (lf 53332555817037) (lf 3227973)) (node (lf 85772310036618) (lf 680003) (lf 108807456308923179341512744) (lf 3342709)) (node (lf 56628003266567) (lf 5167996941) (lf 13724904574675183108148) (lf 10469720092)))) (node (node (node (node (lf 873787397950750854) (lf 15369224222) (lf 873787397950750854) (lf 873787397950750854)) (lf 2751782921) (lf 114912858300615) (lf 136905641238745)) (node (node (lf 43433863667727) (lf 827450) (lf 43433863667727) (lf 43433863667727)) (lf 132503030849709) (lf 14295916693) (lf 3490079)) (node (node (lf 30238650327047) (lf 16107044970) (lf 30238650327047) (lf 30238650327047)) (lf 66524279136281) (lf 70925010313297) (lf 3359067)) (node (lf 87421510402190) (lf 12027736542807803314182) (lf 1630361895557480490) (lf 83572547584016))) (node (node (node (lf 13356032135) (lf 737315) (lf 13356032135) (lf 13356032135)) (lf 58827831894059) (lf 53331750395921) (lf 16443613373)) (node (node (lf 7600842263877932630150) (lf 15435874371) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 63225610018867) (lf 53332287332377) (lf 3506479)) (node (lf 48932092846103) (lf 16711622809) (lf 827491) (lf 3506535)) (node (lf 1843345) (lf 5436416009) (lf 70926084153425) (lf 136349106503696))) (node (node (node (lf 9597722763) (lf 100067235512366) (lf 9597722763) (lf 9597722763)) (lf 12684992683) (lf 132506252353741) (lf 3350935)) (node (node (lf 3422724115) (lf 131955220676686) (lf 3422724115) (lf 3422724115)) (lf 7852171315) (lf 136904298930377) (lf 3440955)) (node (lf 32437539397643) (lf 1548461) (lf 127558852821158) (lf 3457393)) (node (lf 1482921) (lf 58829979639883) (lf 1085497268139327664) (lf 10201415704))) (node (node (node (lf 774704907479523466) (lf 13087719478) (lf 774704907479523466) (lf 774704907479523466)) (lf 1360112928808026126) (lf 12470512450370236071954) (lf 3424531)) (node (node (lf 14161240211) (lf 15033319520) (lf 14161240211) (lf 14161240211)) (lf 30239992635415) (lf 53332555767837) (lf 3162439)) (node (lf 51131384569869) (lf 1728707) (lf 132506789404873) (lf 3449251)) (node (lf 100617059377319) (lf 14027432139) (lf 136905641074869) (lf 126454307012636)))) (node (node (node (node (lf 1543626759) (lf 10604134430) (lf 1543626759) (lf 1543626759)) (lf 11879653543) (lf 114363102478478) (lf 136905574121688)) (node (node (lf 96217938927759) (lf 16107044922) (lf 96217938927759) (lf 96217938927759)) (lf 16174686383) (lf 9003002018649834406036) (lf 3227941)) (node (node (lf 10268893319) (lf 136355548954736) (lf 10268893319) (lf 10268893319)) (lf 11511308765289616048152) (lf 12987084341976450695248) (lf 3539291)) (node (lf 10671562897) (lf 15503794375) (lf 13429734148748914294828) (lf 95667175669776))) (node (node (node (lf 9740205152083120300038) (lf 1876003) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 90068884478223274941366282) (lf 62127843385361) (lf 25636634718)) (node (node (lf 44531361882121) (lf 16107044931) (lf 44531361882121) (lf 44531361882121)) (lf 63225878470707) (lf 66526963769369) (lf 3309875)) (node (lf 10330573028832560988168) (lf 1414163272303001642) (lf 1876195) (lf 3342697)) (node (lf 417827) (lf 14027399367) (lf 13577380161132188991536) (lf 10939990040))) (node (node (node (lf 13624270987) (lf 113261375242286) (lf 13624270987) (lf 13624270987)) (lf 15906250925) (lf 123709085524113) (lf 3514795)) (node (node (lf 3422773267) (lf 827482) (lf 3422773267) (lf 3422773267)) (lf 93091568025198314593337364) (lf 51133398212635) (lf 3178813)) (node (lf 32437673615371) (lf 12685090993) (lf 1908841) (lf 3391859)) (node (lf 1876149) (lf 113813212455051) (lf 1666395641519816786) (lf 86871887822876))) (node (node (node (lf 25839664226315) (lf 12214640694) (lf 25839664226315) (lf 25839664226315)) (lf 792729753094504590) (lf 5973385299) (lf 3277077)) (node (node (lf 29139004497941) (lf 868453) (lf 29139004497941) (lf 29139004497941)) (lf 1396146124410372118) (lf 15101304989) (lf 3162443)) (node (lf 14832345229) (lf 1679555) (lf 136905372803273) (lf 3187075)) (node (lf 100617059360903) (lf 14832771277) (lf 70926621122665) (lf 136349911810076))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x248e3d5829110c5 0x24962178509081d 0x249e1b583710a91 0x24a60dd81c10a95) (w 0x107a495c3c70719 0x224139492d884a 0x24c63c3872e925f 0x1aca347c7870d1d)) (q (w 0x24d639989338eee 0x158447c493784e2 0x12fc3ea493991e2 0x23d425f87d89277) (w 0x174059493d923e 0x245449d88f0927f 0x1dd63bb87749277 0xe324a0c1631129))) (q (q (w 0x158430644d189a2 0x251634787229287 0x1e1431f4947831a 0x1e1c3b949498cc6) (w 0x25363c387229297 0x1c8c4a7c7870f09 0x254e29089518c7e 0x15244aac9310ee5)) (q (w 0x1b4a4abc5611286 0x256639186d38f0e 0x256e48884410f5d 0x257640e84410f35) (w 0x73c37987210d45 0x197439a495f86f6 0xc1a4b1c54f12c3 0x2243d749658442)))) (q (q (q (w 0x253e4a7877292cf 0x252c36249698c7e 0x25ae18683069297 0x10824b6c2230b15) (w 0xfdc495496f805a 0x1d4a4b9c42112e3 0x25de3c289758f0e 0x1126224844f0719)) (q (w 0x19c2227c6610d31 0x7b413846718e4e 0x239c27887fa8d33 0x25ee3c7863e92f3) (w 0x1a524bec6970cbe 0xc2a4bfc6b50eb2 0x1104290498183c6 0x26160b1818a9307))) (q (q (w 0x221a4b9c9730845 0x20424c3c91103fa 0x204a4c4c5070a16 0x26264c488dd0a1e) (w 0x20244c5c23704e5 0xe843d7498d900a 0x26461d088e2931f 0x65a35ec77f0d79)) (q (w 0x154c2c44993825a 0xf7c20e49958786 0x12ba4ccc447132f 0x82a4cdc3bf078e) (w 0x1cba4cec037073e 0x111c1c6472f92ea 0x62a4cfc3bf0752 0x44c0c649a192fe))))) (q (q (q (q (w 0x26962ba85d09347 0x155a33ec7710cf9 0x134c31249a78402 0x215c05888789353) (w 0x1c9639387249357 0x1e344d6c7590e0d 0x26c63938708935f 0x196c36449b38d6e)) (q (w 0x26de4a2851e936b 0x1c8c38bc7870e2d 0x26ee3c186d49373 0x20e400b49bd8d22) (w 0x22bc00b48399156 0x20b400b483d907a 0xe8420e482d911e 0x1e2e3c5863e937f))) (q (q (w 0x13ec1c649c18cb6 0x206a4e2c4fd1387 0x131c26849c7846e 0x218405888ca898f) (w 0x20e405388ca89a3 0x272e32e86b49393 0x273641e80a71199 0x273e46680b110c5)) (q (w 0x5ae0b6800d02d5 0x23820b6c4450719 0x1b124e8c8ef0a0e 0x197c36649d38f0e) (w 0x1a4a4eac69705fa 0x20a400b49d7936a 0x1d643c6482990ee 0x276e31f86b513b3)))) (q (q (q (w 0x198435c49dd84ea 0x277e12082828d73 0x188a4f0c65f0d2d 0x1e0434e49e389a6) (w 0x7824f2c1cf0da2 0x2c414149e7852a 0x9d432f86b693d3 0x1bac1bd49eb8d2e)) (q (w 0x73c32b86a493db 0x1a9614c89e68caf 0x279e41e85071071 0x27be0e181c70615) (w 0x12c24f8c0a5032d 0x65a4f9c37306ee 0xa7c1b349f58162 0x27e64dd86c693ef))) (q (q (w 0x1c024fdc2ff0682 0x27fe39189fd8f0e 0x1082500c7830e31 0x23444e24a038742) (w 0x2816228845d114e 0x1a52503c413101d 0x282e2098a09935a 0x206432285751039)) (q (w 0x190c4104a0d9026 0x191447c4a0f9026 0x16842e94a118c82 0x21f4321888a9427) (w 0x24ce49986c8942b 0x207446b8a0b0319 0x1c240c68a06942f 0x1adc32e865f0d2a)))))) (q (q (q (q (q (w 0x17c059465f8d6a 0x201235ac421083a 0x1572384c85f0a22 0x23aa503c37306f2) (w 0x153250cc8210a1e 0x217400b4a1b8ac2 0x27bc00b4825904a 0x20d400b49ef93e6)) (q (w 0x14b440d4835914e 0x23ca50fc81f143b 0x190c48a4a218a5a 0x25fc0c64a2391e2) (w 0xd740c04a2584ea 0x70c1054a278a06 0x17441e485888417 0xb941664a298ba6))) (q (q (w 0x7dc14c82849457 0x20640a887f6945b 0x1c9c3c74a2f9136 0x25f40c646978d2e) (w 0x23d4321891e8f1f 0x15143104a319422 0xfdc2354a338a82 0x28d62108423078e)) (q (w 0x11aa3abc65d0ead 0x1d0251bc383070e 0x28ee3b98a398f0e 0xd0a1d2c3a50841) (w 0x76c19c4a3d846e 0x1ddc3b04a3f83aa 0x1d064ba87408ec3 0x17423aec7870eb9)))) (q (q (q (w 0x19843b34a418b32 0x291611082089487 0x291e1b983770955 0x292643d81ed11c5) (w 0x292e3af87830d8d 0x2372526c7730c29 0x1922527c8cd0a1a 0xc34d8a518efe)) (q (w 0x8c411c8a53839e 0x29562f486108473 0x1d7a52bc4bf0c21 0x8dc13b4a598f06) (w 0x68418b87ce94b7 0x178452582fe94bb 0x297652e88f89497 0x192632586490005))) (q (q (w 0x912325c9bb0e61 0x1e0c3584a5f84aa 0x822531c6d514c3 0x8dc43842098386) (w 0x14244654a659146 0x12aa527ca4f0a0e 0x11341c644ab871e 0x29a615f834494cf)) (q (w 0x1b72535c1ed04ed 0xc5c52b46618cc2 0x295e08581968dbb 0x1b2a536c1ed0a9d) (w 0xa442e24a6f8cba 0x158430a4a718882 0x1c064ba870094e7 0x17924bac9f905f1))))) (q (q (q (q (w 0x126c2fd4a75857e 0x1d7e530875e94ef 0x1b643a2c7590e89 0xa0a53dc59714f3) (w 0xa0a12bc25704b6 0x29bc39a4a7d843e 0x29fe2a782f914df 0x2a062a7864b14d1)) (q (w 0x1652541c2bf0681 0x1e0c3a14a85846e 0xd9a544c6c7150f 0x172c2d44a8b864a) (w 0xd1c36a83428b97 0x198419f46598cb2 0x1d0e53087428dab 0x2b44e685071391))) (q (q (w 0xbe24e4ca4f0812 0x141c44a4a6183da 0x141c4714a8d9126 0x141c4724a8f91e2) (w 0x1c42549c8f31523 0x2a5637587118efe 0x14a237fc77f0dfd 0x2c44124a9788a2)) (q (w 0xa241424a99815a 0x29ce31e8a729537 0xc1a54ec1e305f9 0x130c1c64a9f8566) (w 0x2a8625884ad0736 0x2a8e264839b095d 0x124c2948417095d 0x2a8c550838d0922)))) (q (q (q (w 0x2a86175863a882f 0x153a399c7770e65 0x25941054aa5926a 0x2a9e1d0842292cb) (w 0x2aa601980370961 0x12b4555c4990719 0x107a556c3ff1336 0x290c2f24aaf8162)) (q (w 0xe6c20e4a438d9e 0xcc01b84ae9563 0x2ad63af85e49567 0x9c42a5858d0b7d) (w 0x174c1138588956f 0x13241c64ab98b9e 0xe8c2584abb8986 0x2afe26b838c957b))) (q (q (w 0x152a560c2b30615 0x17124aaca7312aa 0x27e417d4a9b9536 0x153453782fc9587) (w 0x2b1e2af8624958b 0x1d4c3598735156d 0x1b2c331865b0cba 0x158417e86c50d92)) (q (w 0x196e0f6863d062e 0x187c311822b0b0d 0x1714397854c8cbb 0x1d142ca46638c7a) (w 0x5b6225816c8d8b 0x107255bc0b10845 0x25941854ac988a2 0x1f243df801692cb))))))) (q (q (q (q (q (q (w 0x29a415f8ac28f7f 0xc52886ea9587 0xf401c86eb86f6 0x4f409f810101fa) (w 0xad415e8a5294a3 0x2b3622e838c9597 0x152a567c55f0c41 0x1b4c3a94ad18aca)) (q (w 0x239432d88ea8da7 0x21843e688e311ce 0x187c115862295a7 0x215c04487a095ab) (w 0x6244a2851c95af 0x2b6e19086a495b3 0x2b6c56ec2c9060d 0x1e0c34846a58d4a))) (q (q (w 0x18fc4a7861095b7 0x25464a8851c929f 0x138c56fca010f11 0xc6c09f4ae18c7e) (w 0xf643754ae38076 0x275c0c643d187a2 0x1792572c2fb07b3 0x127a573c597067a)) (q (w 0x1832574c4a7094a 0xaac2e84aeb8bce 0xac1e2804295db 0x622114c2290057) (w 0x2b6c38c43c582c6 0x58c27383c50e33 0x2bbe2af85d495b7 0x2b3255fc4d5157d)))) (q (q (q (w 0x54c2734acd88ae 0xd943124af187ae 0x5c12081e095e7 0x148257ac20303f2) (w 0x5440c44945928a 0x2be61d084b095ef 0x1ad253eca7d050d 0x107a57dc421005e)) (q (w 0x147257ec06300b6 0x62a57fc4e51372 0x1b2234bc63f0d2e 0x270617d86c99382) (w 0xbea580c97d0311 0x25140c44b0393ae 0x2c1621785bc928b 0x1482583c4f112a1))) (q (q (w 0x87c1054b098856 0x1e263c4863e9617 0x1cd237ac6f506f5 0x15842a4863f13b2) (w 0x29c0cb473590da 0x2c36212851e93b3 0x1462587c5c70c3d 0x15224a6c785129a)) (q (w 0x1e42397c5bd0e5e 0x18fc1a28b118cc2 0x1b3e37486ce9627 0xd625480350959) (w 0x2c5620f80310839 0xe8c58bc02d0845 0xaac1b34b19957a 0x2c7636782fe9637))))) (q (q (q (q (w 0x2c7e01a83a90951 0x14a2590c32b0c49 0x25a44a14b238996 0xc1c019820a92d3) (w 0x10042944b25860a 0x2c3c2944b278806 0x2cae0d288049653 0x1db24bbc9770c7d)) (q (w 0xdec2f786f30e42 0x2cbe2b08548965b 0x15f42ab82210c49 0x15f40fe85569663) (w 0x1bbe377837a9667 0x25b62aa896d0ab9 0x147a59ac5750c3d 0x58c1a24b378e46))) (q (q (w 0x1e143c38b369673 0x88c2c347858c7e 0x2cde0b184e68f0f 0x12a4258812109b1) (w 0x1bce379837a9677 0x15242a782190ae5 0x2cfe2658b1e967b 0xdea4a6c94d0c7d)) (q (w 0x1c9c38e4a95952a 0x2c46588863e8e3b 0x21a25a0c96910d9 0x2d0443447358e6a) (w 0x2c4658883409683 0x2d0e4348b2f10d9 0x13925a2c34706cd 0x12a256fc63f15be)))) (q (q (q (w 0x22c3c74b478742 0x2d2e19488569693 0x62a4d7c9af0c7d 0xe3c2094b4d8116) (w 0x1d642578707169f 0x18fc3c7878d0216 0x282c0c547078116 0x22c3cf4a0b8116)) (q (w 0x2d4e194862296a3 0x81a166c1c70599 0x70c10742078386 0x17ee2a285fa841f) (w 0x11ea299c1c90a65 0x714121447b86ee 0x9160e282448487 0xb3a106c1c30419))) (q (q (w 0x15044ca42cf838e 0xea61b983a8932b 0x91a165c1c70595 0xdd41f14247838a) (w 0x16a62a185a887c7 0xf921f0c37507c1 0xdd44b843e586ea 0x161e2a0858692e3)) (q (w 0x16222c5c5410b15 0x71c51545898a82 0x27264e489889457 0x291254cc0a71531) (w 0x151453b4a458386 0x297e0e28a5e94ef 0x267211fc1bd047d 0x19044a1499d8386)))))) (q (q (q (q (q (w 0x15be29c856e9287 0xe5a2f7c53d0bdd 0xdac1cc439786d6 0xf761b683dc8733) (w 0x15ca2b8c5390ae1 0x14f42f845738a72 0xb1e0df82c68be3 0x7ca162c1bf0589)) (q (w 0x14ec2cf41f38376 0x11d61b784748b3f 0x8f223bc36f08ed 0x6ec0fa423d837a) (w 0xe561b5839483eb 0x14ba298c1c10a61 0x142c4d1452f8382 0x1d603a8a269347))) (q (q (w 0x1b72506ca0d141d 0x150c2e546dd8c86 0xf1628783c48b97 0x267a4c1c6451305) (w 0x19044ab499f86e6 0x289e4f98aac92af 0x2bd2352c0130d49 0x6f411c4aad838a)) (q (w 0xf461b683d08473 0x2bfa4a2c50b1289 0x14445054af58a0e 0x105e4f984169417) (w 0xa329c6530005 0x193400146558caa 0x193e32780028c9b 0x152001c6510005)))) (q (q (q (w 0x199c02a46518cd2 0x199e33c80e480ab 0x392334c67501c9 0x1a6c0e740e58cee) (w 0x19de34e81ce8ceb 0x73a33cc69f039d 0x1a8c0e7469b8d42 0x1a7636082de839f)) (q (w 0xdea16fc6c305bd 0x1bc41bd469f8dda 0xef637e83bc86f7 0x18fa350c7910c7d) (w 0x1e4c323463f8f1a 0x191e3ca86468d47 0x152345c7830d15 0x1e0c33440558f06))) (q (q (w 0x1a763c1869c8cd3 0x392341c7770d05 0x1ddc1de40e58eee 0x19be3ac866e877b) (w 0x1a12328c7590ca1 0x1c9c33346858e4e 0x19ce37486728ccf 0x1a32343c6e90d0d)) (q (w 0x1dfc395468d8dd2 0x1b0e3bf86f68d83 0x1ab2353c77f0d4d 0x1e0432646ad8efe) (w 0x19de3c086768c9b 0x199234fc7810d3d 0x1dc432746658ee2 0x19e63b886788c9f))))) (q (q (q (q (w 0xa374c7710ddd 0x1d4434d40038ea2 0xdee3a8837a8d37 0x1bca329c7210ca5) (w 0x1b9c32a46ed8e42 0x70e0e180168cab 0x5a0e9c1d3002d 0x71400b41c98392)) (q (w 0x71e0e38016838b 0x5a0e8c1d1002d 0x210400b46e7905e 0x1bc640180168ddf) (w 0x5a379c845002d 0x213400b46f790a2 0x1c863f180168dfb 0x5a393c855002d))) (q (q (w 0x1e7400b472b9092 0x2600481e0802f 0x782007c00f03c1 0x20c40f040138026) (w 0x14c61b8853083c3 0x14c2297c3710a5d 0x14dc29745318a6e 0x14ce29f85328a5f)) (q (w 0x7223a8c2231329 0xda437341c986f2 0x1b9e45986ee86d3 0x172a0f0c8b503c1) (w 0x203437845cb8802 0x1bc645c86f28ddf 0x1bf2379c8c50ded 0x1fac39046f79182)))) (q (q (q (w 0x1c8646487268dfb 0x5a393c8bd0e55 0x143c56d40178f4a 0x1d661c7841c8e57) (w 0x71a3b8ca010e05 0x2caa3bbc00f0012 0x28043c4477f8a1e 0x1e0e1eb8ae08f03)) (q (w 0x257a201c4030ba5 0x25922b3c5670ad2 0x12b23c6c00701e6 0x194c35f47918216) (w 0x1e562d08ab88f27 0x10543ceca090315 0x1f9404581530f4b 0x1f8e0db81af0f3e))) (q (q (w 0xf8a401c18b1009 0x108420e882f80be 0x21063a2863e9063 0x1042422c49b168d) (w 0x2126212846316a2 0x217a426c9af0821 0x21461e783d7137e 0x3c00980091049)) (q (w 0x1e763ce841090ab 0x1e72459c00702dd 0x62a3cec08b0866 0x1e0427348b580f6) (w 0x22e61868b448f03 0x2656093812f1049 0x104a4d7c21f0609 0xf4256dc0870726)))))))) (q (q (q (q (q (q (q (w 0x143427284e708e6 0x2b861c7840e87a3 0x219c197833510a9 0x217443389c295ff) (w 0x2cae0858b009387 0x12a25a2c1891009 0x2d4623684db15c2 0x2d56144830d06cd)) (q (w 0x70a5abc10b095d 0x179c2ef4b59805e 0x2d76376873c96b7 0x1a5a5afca590bbd) (w 0x20143f2808b02a6 0x2d86376874c8d2f 0x1a5e0d781a50d2d 0x21a25b1c05f1049))) (q (q (w 0x28245a64b658a5a 0x2126231879f1092 0x20123bfc77f10c1 0x6dc0d2879f0e0e) (w 0x217c4e18529084a 0xe845b28b428e0f 0x1ccc08584af071e 0x54c435878b1602)) (q (w 0x6bc0d287e5100a 0x21bc4388707152e 0xe3426188611386 0x1c1e3bf885d10ce) (w 0x27024e1c46d0959 0x201442b8113057e 0x6d40d283290f82 0x17cc42c8623061a)))) (q (q (q (w 0x219c1c684d510de 0x1892383c70710ba 0x1dfc3834b438652 0x1e3607c878c8e0f) (w 0x2d963be868714a1 0x12a25b3c0310961 0x2dae1c78b6988da 0x93c2cf4b6d89c6)) (q (w 0x21525b7c5970b22 0x2dc61a9885590ce 0xe5a23bca9508ed 0x10444928a958046) (w 0x10bc4a64b73885e 0x183410e856e929b 0x1dd429685d9129e 0x1cec3a58b6f0f16))) (q (q (w 0x1e0c237869f0dd2 0x15be3c48a8707ae 0x1bea2ecc52d0b21 0x11cc02480230caa) (w 0x139c492841116e6 0xe3237dc42f09c6 0x1d3a5b9c5010a06 0xabc2e94b758cae)) (q (w 0x2b9e57384e896ef 0x104420786f91529 0x2de625d85150d3e 0x2de45a8852d15cd) (w 0x13b427783d70a2a 0x10ac213856e96a3 0xd6431d456f8a32 0x6a43e04b798936))))) (q (q (q (q (w 0x148427884bf0fca 0x2db44924b7b8a3e 0x25ec3928b7a96db 0x11ea5bdc871085e) (w 0x12bc2548b7d81e6 0xf425c0c39f16ff 0x54c580818b003e 0x69c0cf87e5100a)) (q (w 0x219428f84310f3e 0x15dc2aa419f9046 0x67c3e043d1873e 0x278425d84b5097e) (w 0x21c44bd87250e3a 0x67c2b7886a833f 0x216c432897b0e4a 0x81a0cfcb7b10e2))) (q (q (w 0x2d4442c456f8242 0x1c743b08a8710d6 0x25ec3c587891362 0x67c438885b10ca) (w 0x6b43cf4b518966 0x25ec39285210862 0x2e0e1e18b7e96f7 0x67c2788b7b0fc9)) (q (w 0xefc2e7419f96a2 0x67c4374b518786 0x174c1e485d0833f 0x104454a840e96f7) (w 0xf861fd83e0952b 0x17842ef80e308e9 0x42c08d8b44970b 0x67e0cf8860970f)))) (q (q (q (w 0x15245c4c38f095d 0xfd41f585909717 0x1cfe32b873e87d7 0x2e362ae83c30aad) (w 0x20925c7c3a7095d 0xc1a08cc11f0232 0xefc5bf411f81ea 0xe0c5c043bf8706)) (q (w 0x2e4608589c29703 0x6dc3cf869710c1 0x10420cfc19f10c6 0xa2452046979412) (w 0x2e562f386209727 0xd9a5cbcb5d0ae1 0xdc1034b998652 0xb325cdc5570aaa))) (q (q (w 0x2e76185830905c2 0x12ba5cfc129040a 0x2d3a5d0c39f099e 0x2e8e0cb84af00f6) (w 0xe324b8c49112e1 0x13141c64ba58afe 0x15ec2aa4ba7899e 0x12641ff892a9753)) (q (w 0x2eae21789529257 0xc225cbc21b172d 0x48431284af0aa6 0x17d41918620975b) (w 0x2ec632986aa975f 0x1ab633a86ad0479 0x2ece3c587610bbd 0x21525dac42f0a3d)))))) (q (q (q (q (q (w 0x17cc30f4bb79662 0x2eee19a86249773 0x2ef61c183870e0d 0x2efe1ad835d10a9) (w 0x2efc31d85f316fd 0xe3c27584f10fca 0x25341d786fa9783 0x24942de85991782)) (q (w 0x15d42be886d085e 0x67c411885b0a8e 0x1d4c2af886307ae 0x25ec38e89b11292) (w 0x1bee437886110d6 0x2b9c11d84730ca9 0x13bc27686f510b2 0x165c411885b10ca))) (q (q (w 0x2f0c5b487829787 0x15241c783930722 0x2a1c37d88690a5a 0x1e2438e87330ec2) (w 0xf5c437897b0f16 0x157c431886110d6 0x2ede2d18bb68df7 0x170c2de83b1172d)) (q (w 0x2edc436842f124a 0x17f442d88650b32 0x10945704b978a8e 0x1562570c5cf0aaa) (w 0x24941c78bc10442 0x17d45cb8ae110da 0x13b4277861f0c4a 0x178415f8b4a8ab3)))) (q (q (q (w 0x216430f86250bce 0x1d842ac88690a5a 0x25ec3c587531362 0x2174299886f1292) (w 0x218c430886b07ae 0x21b22acc6fb033e 0x2e5c5b68ae195c2 0x11bc5c0838d07ce)) (q (w 0x1e0c3a989b10e3a 0x21bc433894912f6 0x21ac1eb885d0a66 0x17cc2ac886310c2) (w 0x67c37d861f0bea 0x178419e88589697 0x139c2cb861f0bce 0x1e2438e8761150e))) (q (q (w 0x21a4296897b0f16 0x67c37d85591696 0x218443583d710de 0x15661c78b7e867b) (w 0xe3c0d287e31009 0x218443583d716fe 0x2d1219ec33d177a 0x201237dc10b025a)) (q (w 0xf5c4354b4582c6 0x2db65df863a9697 0x13ac27885990fca 0x1d4c217894d0b7a) (w 0x15d42be894910da 0x12cc430855f0c2e 0x2b824a6c19f067a 0xe3c42a89250b4e))))) (q (q (q (q (w 0x2e9c5d785551666 0xcf40cf886710ba 0x2b864bd89b1129a 0x103c43684250ba9) (w 0x2e6c1c7821f124a 0x26c457085550aae 0x253442e853312f6 0x249643188611696)) (q (w 0x2524391851d10c5 0x2b8619e894d8966 0xf5c1c983911785 0x845e14b338a5a) (w 0x103c20a854f0856 0xf5c2968ae11666 0x1ccc3b08a8710d6 0x1e2c3c489b10e3a))) (q (q (w 0x218c492886912f6 0xcf4265886f10c2 0x10942e9419f833e 0x24960898188867b) (w 0x2bfa570c4eb12a1 0x25dc2e24b33854a 0x2e5e1d0855492ef 0x200e03d8a991005)) (q (w 0x21a45dbc52d0a91 0x10744df8bc1871e 0x2ede1c78bb6978b 0x11b45a38bc10951) (w 0x139454c8b449783 0x188a54cc46d08f2 0x25bc2574b458bee 0x17cc32e496f8746)))) (q (q (q (w 0xf3c5e084e2978f 0x92432b4bc1978a 0x158c19586f510aa 0xae415f886d10ae) (w 0x219431488590b9e 0x17d42af882310b6 0xe3410c846f07ce 0xe6c2a785df0bc2)) (q (w 0x21a45bf852d071e 0x18945cb85e70be6 0x14cc5e0855f0c3e 0x217c433885d10d6) (w 0x1ccc4bd871d033e 0xcae437878b0ec2 0x215a5e3c383178d 0x10943c24bc983e2))) (q (q (w 0xcae431894d0656 0xf764f686ff07b9 0x1bfe2c085750415 0x177c2f282d70be1) (w 0x2f2e2f9838c929b 0x1082195c32b10c1 0xe844df896f16c6 0x2d8c07984ae96c7)) (q (w 0x2dfa5b1cb470742 0x2f3e1c18bcd8736 0x12fc25781190f81 0x25ac30a41198966) (w 0x3e4271871b0eea 0xe1c4ca8b3b08da 0xbc1f18825040e 0x214425983cb00be))))))) (q (q (q (q (q (q (w 0x21c45b189bf0842 0x88c2af886b0656 0x14cc5cb83a10aba 0x21840cf885f10ba) (w 0x214609681b88e37 0x2be449584c716f2 0x25ae433885d168e 0x67c42f88591532)) (q (w 0x81a4cac02f040e 0x138c002846d12d6 0x265421183cf07c6 0x218c28c87230e2e) (w 0x1094430855d0446 0x111c1c684550b8e 0xf2419583a112da 0x217c2998b970e36))) (q (q (w 0x146642e8867033e 0x12bc3e080050add 0x46625984bf0232 0x2e5c2ae82230a32) (w 0xcac43888630742 0x67c42f885d0a66 0x15be23684b08a33 0x217c43685611781)) (q (w 0x1ccc4bd871d033e 0x218443788690f16 0x2e1c256471b8966 0x177c2c8846d09c2) (w 0x2f0455c86030b32 0x12fc5e787c10e36 0x219c43089510966 0x2784296819f10be)))) (q (q (q (w 0x1d84399897b0e3a 0x21a43c48a870f16 0x1c8c586886f10e2 0x92c2c9471b9292) (w 0x8540e7859d0b7e 0x17ac30a854b0dda 0x158421d84350bd2 0x216c432886d1682)) (q (w 0x1dcc3a9852d1046 0x2a1c3c587331292 0x21aa4b5c8690f12 0x1a7c37c471b8e36) (w 0x218c28c871a932b 0xd5c5b8432b8656 0x1c6e1c185048a33 0x2a662b481e90a95))) (q (q (w 0x1522586c3cf083d 0xbc1034b41871e 0x157c14485be96e3 0x2aaa5bcc62106ce) (w 0xf0c20e4aab87f2 0x2f464c288049783 0x10825e9c44714cd 0x20be1d089bf105e)) (q (w 0xe045eac39b1061 0x2f66376876c97af 0x4625edc575172d 0xe845cb855d0af2) (w 0x2f4208ccbdb10e2 0x1e7c21080a100f6 0x27842908983084a 0x21644a4897b0e46))))) (q (q (q (q (w 0x2f46436819f10be 0x2be45eec49108f5 0x17c412802d17bf 0xe844df8b630842) (w 0x21841d08bd096c7 0x2f460cf885f10c6 0xe8425780f3168d 0x81c0768b3a97c3)) (q (w 0xff401783870302 0x26fc210882f16c6 0x14cc2aa855d0446 0x21121fec3a110ba) (w 0x171c1c6863b092a 0x88c5df83fd088e 0x15742aa8bdb07a2 0x219c42e8bd10a66))) (q (q (w 0x218427887e509d6 0x217c1d088630656 0x3bc57c43d1833e 0xfdc1f140ef81ee) (w 0x200c211806307fb 0x10942908729089e 0xf440a580ef16c6 0x67c42f88630742)) (q (w 0x152c014854887a3 0x136c2c88bc30b5e 0x21a4296896b129a 0x2964543897b0e3a) (w 0x1db43c587330f12 0x2194436843b0dda 0x218c27784ed10b6 0x1c8c290886b0656)))) (q (q (q (w 0x19522d7c8631292 0x15243a784730052 0x167c573823b0a96 0x173c12788590abe) (w 0xf3c2d085910b2e 0x208c42d841d1062 0x14b42d5886109de 0x59c07d474f90d6)) (q (w 0x179c15980b315d2 0x17940068479020a 0x2ec20f88030bbe 0x110c1e784df09b6) (w 0x16843868591071a 0xed42e7869f0b32 0xe6c1d185490abe 0x1484212874f071e))) (q (q (w 0x1c745438a590e66 0x1e243c5872313c2 0x21ac296894912f6 0xf4443485af0b56) (w 0x216c432886710ba 0x1f9443784ed09de 0x13ac431886109e2 0x4160cf885f0656)) (q (w 0xcc10383010c45 0x12bc24a896d0446 0x15742aa811916fe 0x219c1d08b471702) (w 0x1bec5e441198966 0x136c26e84ad1786 0x187c2f385df08da 0x153c438855f0772)))))) (q (q (q (q (q (w 0xcac43187350a92 0x1c744f0852d0966 0x1e2452c8a8712f6 0xf46434878b0e66) (w 0x152c2b08b691299 0x1b0c3b683950052 0xe3c1d789ed0dda 0x216c432886d07a2)) (q (w 0x218c19584ed09de 0x296429684b3033e 0x21a43c587330f12 0x2b545878b6c87a3) (w 0x20c5e145af8be6 0x2e1c40284df031a 0x1f04257810b0236 0x16bc43884bb097e))) (q (q (w 0x111c226879f071a 0x219c42e874f08aa 0x218427887e509d6 0x137e435852d0966) (w 0x180c2ef84db16dd 0x1bb439e874d167a 0x137c1c785490772 0x296439983d10b56)) (q (w 0x1e2c4f0871d150e 0x21a4296897b0f12 0x41443585330232 0x217c42d886510ba) (w 0x21bc27684ef033e 0x416431832b10c2 0x4662aa83cb12d9 0x81a195c39d1751)))) (q (q (q (w 0x2f644a643d1843e 0xe6c4b786b489bf 0x180e26485288b5f 0x41237dc39b0951) (w 0x14b439a470d8996 0x1084501838f10d2 0x217c0828bbd02da 0x1cd642e8867033e)) (q (w 0x1cd239ec1a50209 0x20140a9818b00f6 0x4140d787e50e7a 0x1c3443886a1089e) (w 0x1cd6437886110d6 0x2bea39ec2b30609 0x10842ae80cb034a 0x2ef40b685d30742))) (q (q (w 0x14cc55c885d10ce 0x2ef40b687070b42 0x217c082885d10ce 0x20c2383c70d033e) (w 0x1c1c386c3810782 0x4145de816d0e6a 0x2174433819f10be 0x1cd65e789c48e0f)) (q (w 0x2ef40b687070a52 0x67c42f885d10ce 0x185c31d4105820a 0x67e2e985cf06c6) (w 0x2bfc31085c906cd 0x1c1e31485a30c62 0x1c8c0ac871709cd 0xe34281851b0fca))))) (q (q (q (q (w 0x67c1e584eb0932 0x2164433885d0966 0x190c43887070b9e 0x188a38bc64510da) (w 0x1c5c57f874f8bea 0xabc42a879f0862 0x174c2e78227054a 0x21c443583d70e0e)) (q (w 0x1c5e322886d0c86 0x189a401c5a1174d 0xaac57f88550bea 0x189e2e785d50b46) (w 0x18742c0851906cd 0x17d431d48458b9a 0x2bb4152851910aa 0x217449588450ba2))) (q (q (w 0x1caa422c70710ce 0x119c0d188050226 0x215c3e084eb07fe 0x186419483370c76) (w 0x17342c0851906ce 0xf5c42c87070792 0x18924b5c85f10d6 0x21144b585d11666)) (q (w 0x21c442f87170e0e 0x218c322886d0c86 0x21162fa86208e2f 0xa941558aff10aa) (w 0x1c5e38b886092d7 0x1f943cf81530f39 0x6940d781b7100a 0x1c5c42f88611696)))) (q (q (q (w 0x44c572496f820a 0x25be4b7886c95cf 0x173c574c6350c3d 0x132c29489c50afe) (w 0x2c3e38b886710ba 0xe5c035801d0181 0x1bd418d86f90cae 0x13cc21686130d3e)) (q (w 0x139c20882d10bce 0x26b43f188550c76 0x151c50087750cde 0xa2411382a506c6) (w 0x1a44349869507ae 0x2d3443585d31572 0x22c0a983e70b42 0x20143f2879f1576))) (q (q (w 0x6940d781b70f82 0x157c1e589c5036a 0x216c432886710ba 0x7625988711046) (w 0x173c1cbc5a11575 0x219c42e801d0fc7 0x2804578886a803b 0x1e7c0a98b4d0d22)) (q (w 0x6dc27588050fca 0x7429481a5035e 0x1c5c42f8861161e 0x18ea00ec96f020a) (w 0x2d2c42445198a32 0x6bc40287e502a6 0x21844b7801d034a 0x76082871710be))))))))) (q (q (q (q (q (q (q (q (w 0xd0a38bc4c91389 0x1c1c0cf48238cc2 0xdec3b585f0833f 0xafc237843d0bc2) (w 0x296442b84e50a36 0x564184871d0e4a 0x82c25287370e62 0x2c5420e8bc50fca)) (q (w 0x14b41f383f90a06 0x1e7c434838d05a2 0x157c2ba857f10aa 0x89c1b282a5055e) (w 0x21bc42c85d30b9e 0x13ac24c886b0e0e 0x2194433885d033e 0x190c438886110b6))) (q (q (w 0x67e259864510da 0x21740cf8447174d 0x21b4321887110ce 0x1d3c42a419f8c8a) (w 0x16042e982a515fe 0x1462313c6270e0e 0x152228cc70715aa 0x42c1c782fb14de)) (q (w 0x215c15f8a270952 0x157c18683290a5a 0x188c437886b10b2 0x146424988670c3e) (w 0xe342f98b3510d2 0x67c3138447089a 0x190c322887110da 0x74082886710ba)))) (q (q (q (w 0x67c2658862833f 0x189e57d855c889b 0x16842998ab90742 0x694433885d1576) (w 0x19044368451036e 0x4142268871003a 0x1144386819f10c6 0x1134438864110da)) (q (w 0x67c431801d020a 0x6940db85ae889b 0x219c2268529138a 0x67c431801d10ba) (w 0x157401981308b5f 0xe841948533095e 0x21745e3862317c2 0x190443885f310ce))) (q (q (w 0x21b40d281b502da 0x113408285af08a2 0x218c00e885d10ce 0x111455f401d833e) (w 0x67e329876c820b 0xd9a226c6170b9d 0x89c2c545af8512 0x56427247078796)) (q (w 0xcc07981c28e1b 0x21260b388288fcb 0x25ca42ccb4f095d 0x2af41d184af0922) (w 0x5a60b4884890b7 0x1952424c0a9083d 0x194a42fc15b02be 0x167a432c15d02c2))))) (q (q (q (q (w 0x3c414486787e6 0x1e82434c8810026 0x9ec1e8486b8862 0xa7c14043d1805e) (w 0x21a6004886890e3 0xa124b7c8771575 0x108a2a8c5510b9a 0x8341434b0f8152)) (q (w 0x297c1434b1594fa 0x9141404a5f850a 0x2cd60fc85569667 0x104259dc0b10841) (w 0x22044344b4b93fe 0x2d3e111820c90d3 0x21aa5b1c1f90501 0x21ae42b89ab013e))) (q (q (w 0x62a4d5c5750ab5 0x17ea5b4c1530a1e 0x134c0dc4b6d892a 0x2e1e0f1827496df) (w 0x164a5d4c7330a95 0x1ae45c34bbf8b32 0x12a43f284ae970f 0x29be537854e8fcb)) (q (w 0xa5e0ea82971451 0x2f0e58a86a50505 0x164a5e2c3350011 0x1d142df854b04d6) (w 0x2f2631e875712c2 0x293a5e8c6b904e5 0x1fc25ecc9890162 0x2f742574bdb833a)))) (q (q (q (w 0x2f961d18abd17c7 0x28da5f3c0f1038d 0x4ac4c44be9853e 0x8340ea824497d7) (w 0x1845f6ca5f162a 0xff42104bef962a 0x13625f8cab707fb 0x2fce0a383870652)) (q (w 0x2fd62e882590025 0x23d414f83210506 0x153c498877314e6 0x23e43a888f70a5a) (w 0x22bc4778bf3174e 0xe6c1c781e317b2 0x7dc52783a1151e 0xc1c25684b3061a))) (q (q (w 0x70c5f780f501ee 0x22bc5f883a30742 0x2f644c48197149e 0x28ac3104bf791e6) (w 0x198c49c8365060e 0xa7c14488f50b0e 0xe3c1d0820d151e 0x266c55b828314fa)) (q (w 0x2bf40318061084a 0x78c5fb8005001a 0x2f644c48197149e 0xa1c0308a5e95fb) (w 0x26240cb8afd17ef 0x25c42574afd97b2 0x2adc5fcc42112e3 0x23da5fdc3a3157a)))))) (q (q (q (q (q (w 0x161c3128a5d1586 0x56414c829f06ca 0x21f408588dd0fe2 0xe6c1d0822d025a) (w 0xa140328ab7094a 0x2fac092883d050e 0x2624527889515fa 0x2b0e4c4819d17b2)) (q (w 0x2dfa5fec19d1311 0xe842108a35146e 0x8b41418b15053e 0xbfc36389bb14d2) (w 0x42c0d188f7057e 0x21f45ec8a4f17d6 0x78c4c48afd025a 0x2ff43f881591586))) (q (q (w 0xea2534c89511ba 0xea625884ad0782 0x2b0e0e281c3050d 0x2bf61b98375156d) (w 0x2f66058812b17f5 0x2fb41f18bf3060d 0x3dc25884ad0736 0x18c41c80ef01ea)) (q (w 0x23845ec80b1032e 0x26245278a690a0e 0xc845fa846a97d7 0x2fcc5d385890346) (w 0xc2c18381f704f2 0x12b45e1839b15fa 0x20e40cb80f501ee 0x2fac5578ab70742)))) (q (q (q (w 0x29a428388e117b2 0x2fbc4c48a4f0162 0x2f645f58ab70742 0x293c058819711c2) (w 0x2f0e53485071312 0x28dc2c3862109b1 0x2fb60678365053e 0x23ac47385610cc5)) (q (w 0x2fb426384d3088e 0x2bf41b283071456 0x10941cd8991071e 0xe8458a8a7d001a) (w 0x141c4708bd9156e 0xa2414381e314d2 0x65c5e180610506 0x293c0588beb155e))) (q (q (w 0x2fa423d44c79312 0x2abc14180cf001a 0x65c5e1806117d6 0x12b44c48a4f0162) (w 0x19458a44c7898e 0x28ae210841f0742 0xc5c25f8b6514e5 0x161c1f3862511d6)) (q (w 0xa7c3f7846b11ce 0x12941b2819d0532 0x2c540328ab70736 0x22a441b88df151e) (w 0x21ec08d87cd0216 0x28ac06787a9008a 0x131c09681251072 0x293c05888e117b2))))) (q (q (q (q (w 0x2bf653485071312 0xa7c2358a35077d 0x2c40968a2b019e 0x2bf41d08ab707be) (w 0x2f6426381251072 0x2624534850711c2 0x29bc17f43bf949e 0x264447482bf0a5a)) (q (w 0x1944728ab7071e 0xa14141889303c6 0x21ec08580b1077e 0x131c0928839025a) (w 0x29a428388e117b2 0x81a1dfc989149e 0x11ae2aa855d0446 0x23ca263ca630685))) (q (q (w 0x29be44a8a69846e 0xcfa4bac9750681 0x1d0c2ca4a6394c6 0x2bf61d0855c956f) (w 0x2a025b2c3a108d5 0x2a060f682370a5a 0xefc283886111ca 0x88416683069787)) (q (w 0x2fa65ce820b03ae 0x26441d08bc310f6 0x18c0a58423071e 0x6444f385071126) (w 0x1ea25e1c989077e 0x23a25f5c2910346 0x248a5e1c5071786 0x2fb61df89890346)))) (q (q (q (w 0x23dc5f48a8110f9 0x218c4c481910296 0x294a5f7c895077e 0x23ca5f9c1ef03ce) (w 0x2a3c211838f17de 0x279c0318bc3154e 0x2a3c54088f680c7 0x21f447983bf10c6)) (q (w 0xe3c1df89650296 0x2f0e4c481910962 0x21ec5488a8111d1 0xe3c5e1850710c2) (w 0x3dc54789650962 0x18c0778a8d01ea 0x26240c8814b077e 0x27cc4e8885a80c7))) (q (q (w 0x18e4c4819100c6 0x8e2077c2910f45 0x6461388275010a 0x1294540c4c512e5) (w 0x18c0cb89889523 0x2fbe519890c9787 0xdae1b589950729 0x141c43d4085810a)) (q (w 0x18c4c9899590fa 0x196c47c4bf59312 0x2fac569465b97da 0xefc4c4865b0a0e) (w 0x11ea32dc5470b56 0x642569c4a3178e 0x1ce415b82c10d72 0x198c2a78a4b0aca))))))) (q (q (q (q (q (q (w 0x12a432e838f0bce 0x7b42a385ab179e 0x4454841918a5a 0x23a456981909497) (w 0x237c08585470b56 0x64447b4a919152 0x198c2838539115a 0x2b4c0f6810b1522)) (q (w 0x2dfc1c78989024a 0x27442a385ab178e 0x198e35c82708323 0x6465fa892d0321) (w 0x24b63d585070f51 0x2f3c1c683df0321 0x16ac32d8a4b178e 0x2744008811b0a8e))) (q (q (w 0x42c0d1892d0522 0x646549898917ea 0x196e3e785070f99 0x292e431850710c1) (w 0x46c1df865b0322 0x49409589e71312 0xafc17c41919312 0x26240c881969523)) (q (w 0x2e5c47e419180c6 0x11aa569c53f0a82 0x264c0958beb8a66 0xefc1d0898900c6) (w 0x6445478aa706ea 0x292e1df8a4a97db 0x10845f6897115f1 0x2b4c54783a1154e)))) (q (q (q (w 0x2fe457c41918322 0x25ca4b8c3a1154e 0x239a5f6c4910942 0x23a25fac8f50a0e) (w 0x23aa5fcc8f70a0e 0x299a5fdca5d0a0e 0x266600884211332 0x267c1c683df083d)) (q (w 0x444cc83a10736 0xdc429b8a529333 0xbfc15f8bf8933f 0x7b42a687390d9e) (w 0x26541c783a1151e 0x42c52580631326 0x299e2af89891786 0xd1c19f852d14f5))) (q (q (w 0x11ac31d82bf151e 0x2a4c2998bf9046e 0xf3c2e384950926 0x299c21184210952) (w 0x18c4c98995077e 0x279c4cc80111496 0x26245e1812b024a 0x299e4e8819117ea)) (q (w 0x2a3253dcbfb1311 0x189453d4a6794ce 0x23e253dc30d062e 0x2fe25fdc8eb0a0e) (w 0xf3c2cb4bfd8a5a 0x2a341c782370846 0x2e5c547852d0a9e 0x44525853317f2))))) (q (q (q (q (w 0x2f0c095812513ce 0x1d145ffca931312 0x300617e86cb12c2 0x7b454783a10ab5) (w 0x2d922adca4b03c6 0x156c6004c038a66 0x196c5338a7b0216 0x264c5e189950236)) (q (w 0x2ffa2adc98900c6 0x1d143b986150abe 0xbf436589d312c2 0x42c525863d03da) (w 0x13145fd83170966 0x46c32d89d11332 0x279c0318993132a 0x156c4c4812b024a))) (q (q (w 0x6460c88bf51786 0xefc0c88c03151d 0x279c00880631326 0x26245e1812b024a) (w 0xf2c1e184ae80c7 0x156e54387308323 0x188a32dc08d04e9 0x18c527499986c2)) (q (w 0x2fa40178b9c80c7 0x279e531827693a7 0x1572531c4b31711 0x18a533c02f0062) (w 0x110448e49c99392 0x2e2626c84ac94f7 0x259418480f90652 0x293c0568195077e)))) (q (q (q (w 0x26240d089c900c6 0x7b45528a6a9787 0x2a945e18994954b 0xfe41ff841d071e) (w 0x6544f9807b071a 0x27444c48063149e 0x12b21fcca8f1496 0x27241fc84790932)) (q (w 0xfe64c48063032a 0x266e1c0899b17a9 0x18c0ca8a4f07f2 0x2a4c52582371312) (w 0x164c51d8a7287f3 0x18ec2ea859917ea 0xd9419283610b12 0x2fec259830d151e))) (q (q (w 0x27444f98ba714ee 0xb2420c899b1526 0x2b44b280f9095a 0xc244e483bf149e) (w 0x2a3c1c78aa5132a 0x18c0ca807b1496 0xe1c5e149d19312 0xe3c552899513a2)) (q (w 0x266c5478a4b00f6 0x26240318195149e 0x29ac15f8ab493a3 0x11b407c8965132a) (w 0xfe45fc89d10962 0x2b40ca807b077e 0x27244c48063149e 0x2a4c5258237151e)))))) (q (q (q (q (q (w 0x2a345498a8f17fa 0xe84299855c87f3 0x293c0ca89f307f2 0x2faa1fcc98900c6) (w 0x2b41d083bf05e2 0x26240ca89f3149e 0x266c26c49c980c6 0x265418381470652)) (q (w 0x2f8424880f91392 0x29c1fc81c315f2 0x293c0ca89f3015a 0x2a4a4cac98900c6) (w 0x2a3c0f1854f0a5a 0x3e4258838f17f2 0xefc4ca820f12ca 0x2b405383f90386))) (q (q (w 0x293c4c4819513e6 0x17545fa49c980c6 0x1ce435c82750522 0x3e425884191392) (w 0x82c4b28223043e 0x292c4968995041e 0x78c050807b077e 0x2b405383f90386)) (q (w 0x18c0ca89f3149e 0x78c39e40639312 0x1984138833f0143 0x4a45f343bf8d72) (w 0x23c21fcc309060a 0x1094577473d83da 0x262605683a4925b 0x27124cac52d0b25)))) (q (q (q (w 0x78c560439d873a 0x2746133800e9393 0x1a6034806b14a5 0x173a51dc52d0bc1) (w 0x25c3cd4a4b8afe 0x2243d34a4f811a 0x72529ca4f101e 0x10cc2e247098e12)) (q (w 0x2a364ed827694d7 0x2772547c0970f1d 0x1cf443e49dd83da 0x10bc5a585208e7b) (w 0x298400e4a938c8a 0x203c0a887ec94c3 0x5443fd4aa59122 0xd9a55ac89f103a))) (q (q (w 0x10bc2084ac1844e 0x2c163228b0495df 0x1aba36ac6d50d41 0x1ed211ec23d0ca6) (w 0x243794bc3853a 0x225f5c909001e 0x1dda5fac299052a 0x20b25fcc299052a)) (q (w 0x2fee44c800f0012 0xa025fec5d3110d 0x3c00481c50386 0x16c5ac4bff83c2) (w 0x2fea02dc2830502 0x4c5ff4b598026 0x2400786ee97ff 0x1c042084c01902e))))) (q (q (q (q (w 0x205c0098c009807 0x29405581d29803 0x8941108280980b 0xa5e2d18296980f) (w 0x3026218844111ad 0x1ee2605c49109b1 0x1f32606c7ff097e 0xea2607c8eb097e)) (q (w 0x6442c44c11955e 0x305656685d49827 0x1fa260bc3650509 0x300a60cc89509e2) (w 0xe40344c0387ae 0x30761eb840e9837 0x2f1260fc3d70821 0x18745cb4bc5865e))) (q (q (w 0x2dc0cb4c2197c2 0x2e22612cbe71847 0x2e261c0838708f6 0x220a613c4990a09) (w 0xd40984c298a5a 0x80c1424c2b895a 0x117c1c64c2d94ce 0xcc142445988b2)) (q (w 0xf2c3c34c2f805a 0x119a618c6210c46 0x1741224c33870e 0x8840ea8c07050a) (w 0x15842df4c07844a 0x14341eb884c986b 0x30de1978622909b 0x2eea61cc7610bc9)))) (q (q (q (w 0x2b342944c3b8b02 0x205c4068802987b 0x197e32f8274987f 0x2ca64e28b290c75) (w 0x300461bc5f5186d 0xd4c31d4c419876 0x2afc4e285a11887 0x310a622c817101a)) (q (w 0x185c40688171006 0x174c1578b6e9887 0x24ac24c838d0b42 0x30046228c4316e6) (w 0x20342c0857f0c2e 0x18825b7cc41102e 0x30fc2e74c4385ce 0x310440688171256))) (q (q (w 0x200c2e84c3f96de 0x300440b880d0556 0x18ea622cb6f1882 0x200c621c5f51886) (w 0x31045b78c3f188a 0x2042401c817101a 0xf5c2734b6f87ae 0x1186230838c987f)) (q (w 0x162a620c49502d9 0x18741158c458796 0x312611b8592988f 0x107a625c57d0aad) (w 0xd7431d4c4d8146 0xca4182435d96e6 0x14b44b1863e989f 0x1e060ac878092c7)))))))) (q (q (q (q (q (q (q (w 0x1eea628c3c90b15 0x4b41844c53897e 0x315e07c82cc98ab 0xe1c2344c5985ca) (w 0x31642564c5b8706 0x31761948b53060e 0x2c7a62fc2e50609 0x152a630c4a90786)) (q (w 0xd9a631c76312c2 0xa02632c29506ae 0x3c41664c6780ba 0x18ea634c309060a) (w 0xe1c27d8c6b8b52 0x14a42e5863a98db 0x31c65b584e898df 0xa12515c0a91455))) (q (q (w 0xa946004c6798ce 0x118c5294c738556 0x88c1424c7588a2 0x69440d4c77844e) (w 0x3c009872698f3 0xcd41978901178a 0xaac1528868978b 0x2b3422c82b098f7)) (q (w 0x1bd4047865498fb 0xde61bc853298ff 0x18a299c25f0b95 0x15043c345cb834a) (w 0x2aae1ba8aaa8f0f 0x1dda59bc50f166d 0x77414b47778026 0x2bc62868af0852f)))) (q (q (q (w 0x26125a6c5111699 0x7044cf49858a1e 0x2ed63228bb4933f 0x2f1a23bc36f08ed) (w 0x1c5cf4bc78716 0xf761b683dc973f 0x8f2515c0051455 0xddc5f6423d837a)) (q (w 0x30c65198c3097db 0x25a21aec1dd06b9 0x14443ce49698c82 0x216e005885a8f3b) (w 0x159a5f9c1bb17e5 0x7843bb45678a72 0x32062678bce8eef 0x2ed2577c50915dd))) (q (q (w 0x14245494bb58a12 0x1e0e28687829527 0x2fc24b5c29f12d5 0x9642d44bf18162) (w 0x193c33680989907 0x19b644c8b588133 0x152a5acc02d16cd 0x144594b678a5a)) (q (w 0x257a642c1971167 0x154c5a74c878b36 0x1c9428e4c89806e 0x32361a983669917) (w 0x32465ff8c8f8642 0x324e3cc84310fd9 0xa0463382590489 0x325e1908366992b))))) (q (q (q (q (w 0x3266192832117fd 0x215256ec12315b9 0x82a64dc3250642 0x174264ec2cd000e) (w 0x174264fc5410a86 0x10642ae4ca18c62 0x8040fb8a289947 0x329e0168308994b)) (q (w 0x30c2654c2011861 0xc22655c62d03fa 0x18402d4cad9952 0x155c5c6858a80b7) (w 0x204c0db879a971b 0x32c62178433195f 0x1ea2659cadd0025 0x11a42944cb589e2))) (q (q (w 0x32de1c183870926 0x31a064c0690191 0x3fc16f4087810e 0x15c216fc2b90692) (w 0x4a456145718e7e 0x6943d5473f8246 0x1eac21988cc9973 0x2bc05486ee9977)) (q (w 0x107c1ef8416997b 0x32fe1648304882f 0xd4c293852518dd 0x244c2b0892098df) (w 0x3c0098ac29983 0xa5414c81e117ea 0x3c00986f09587 0x2fd614c829517ea)))) (q (q (q (w 0x2400780130e41 0x47a661c90d0e43 0x4b44f9411f8246 0x331e1eb8596998b) (w 0x12b2664c0a51325 0xf5c34b4ccb892a 0x3182666c1870d2f 0x13145a94ccf892a)) (q (w 0x115422881b899a3 0xa143a8842099a7 0x2a2e1558a8a99ab 0x1f7a66bc121060d) (w 0x1e41334cd9835a 0xa7405a8ac280f3 0x3c00981c899b7 0x2e3266ec53f0012))) (q (q (w 0x4c0e14cdf8402 0x338e0f0800f19c3 0x1fe44728153030d 0xa641b34ce59036) (w 0xf245e04ce7866a 0xde45cb4bc18b0e 0x33ae01b842099d3 0x33b60a7814d0ca9)) (q (w 0xc1a677c1110ca9 0x12942ae4cf1824e 0x12643114cf386f2 0xbc6534cf58be6) (w 0xf241e38624994f 0x33de148879a878f 0x18542f581350191 0x1d5433987750c1a)))))) (q (q (q (q (q (w 0x107a064c5c50eb6 0x152a09ac05d00ca 0x206a67cca1f0ac2 0xafc17d4cfb9476) (w 0x131e263827299fb 0x335267fc195095d 0x4c3df4cd58162 0x1f4c00487d3001e)) (q (w 0x3c00487268f7f 0x712680c9010026 0x20d2681c0130012 0x2344009800f0012) (w 0x234c0f688789a0b 0x152c2ad8c489a0f 0x1724310455b83da 0xf5c5a5851a9a13))) (q (q (w 0x20f441a8431011a 0x12cc291841d00c6 0x188c45e88390b9a 0x342431d84eb0c42) (w 0x541ba885d002e 0x20d600583730022 0x7b41a2864b0a95 0x56411b8829057e)) (q (w 0x20e43788c690a5a 0x2fec37986fd0e4e 0x22420e9c1d3104a 0x1ec3d1841f011a) (w 0x20961388275046e 0x107428d843111b1 0x14b41c787b511ee 0x2176031854b0a9a)))) (q (q (q (w 0x8dc15f81590689 0x217444d87f71226 0x1adc4dd87330e4a 0x217641286b10d66) (w 0x14b441289350a95 0x209642e88891106 0x1fc42ec34b17e5 0x1ae4346898b02fa)) (q (w 0x6ec0f381ef00d2 0xf5c21e836a82fb 0x139c28d854908de 0x1c7c39487390e1a) (w 0x56429681ef02fa 0x21d443f87a11106 0x21f43f388731112 0x107c469417d80c6))) (q (q (w 0x272c4c5807b011a 0xafc0ac83450db2 0x1ebc48988fb0472 0x79444d87f7116e) (w 0x20940be81ed03d6 0x7b449b854a82fb 0x238c43d852d046e 0x5f60be88e91126)) (q (w 0x11bc218843d07b9 0x1c34273851b046a 0x26ec5008725068a 0x1a360ac86b10d6e) (w 0x1ec046841f11a9 0xafc0f6868d04ea 0x2214479891911ca 0x1ec448788ff113a))))) (q (q (q (q (w 0x5f6031817d0ff2 0x5161778145020d 0x8240e982cf0012 0x4c168817c8413) (w 0x74259820901a6 0x1bfc65f417d80c6 0x6e2104c0070026 0x4761fc8309023a)) (q (w 0x2614346c1510fdd 0x22f64f588258316 0x4761578aa90239 0x11ec08e86ff03a5) (w 0x13ac144817d0412 0x2aac2ba85cd0abe 0x15fc1c683e716e6 0x33d42fe8bef0c42))) (q (q (w 0x2c6c15782a5106a 0xd9c31d86230a46 0x50c428411d93ee 0xb3c0a2417d97d2) (w 0x14006800f02fa 0x15d42918b73023a 0x2fbc31086230afe 0x20d42fe863b19ea)) (q (w 0x2c6c1b382af054a 0x2adc4c5411d93ee 0x342408e4145846e 0xc1463d411d86ce) (w 0x74e2ba8b9a82fb 0x8262f0875f04e1 0x74c378852d03da 0xa240be82f1057e)))) (q (q (q (w 0x8dc0f081c319ba 0x340441682a510aa 0x4c007800917d6 0x179c2a285f50eee) (w 0xa9458d89f7023a 0x1ae44c5411d86ce 0x17842af8b9482fb 0x25843b0854b0dff)) (q (w 0x1b6436b852d03da 0x8dc0e9833f0de2 0x1d7e15f82f104d2 0x34043af887110a9) (w 0x2fac0e2866d068e 0x3c00481c319ba 0x7842fe8bef0026 0x1d7e08e835306ae))) (q (q (w 0x70c3af830510d1 0x3c3bb80130012 0xd5c0f085fd17de 0x1a4a3afc11d06a6) (w 0x5443fc48358ec2 0x26ec19f8341046e 0x2bb2438c8250d22 0x4742c086210c6e)) (q (w 0x14b4471411d8ebe 0x23341eb88dc8b03 0x1d7e31686208c6f 0x472346c1630d19) (w 0xdcc254493786c2 0x1874594837786ee 0x2aa62a086190afe 0x2aa455bc3650ba1))))))) (q (q (q (q (q (q (w 0x30f249bc11d126e 0x2afc30f85f30c6a 0x168c0f085430b42 0x4741978335126e) (w 0x15fc1b08b288c6b 0x78455f86350c32 0x24dc2a185a30b42 0x18d608e8335065e)) (q (w 0x2ffc28c855b0cd9 0x157c19488690b32 0x14b430e86190b92 0x2437985750de2) (w 0x34042a1800f0026 0x47419a832f0b46 0x312454482f88a33 0x29e41a2455b83da))) (q (q (w 0x2ffc57f82371892 0x2dcc41c86fd02b2 0x14b433682bf0a32 0x17242bf85750de2) (w 0x78419488690b32 0x4c00486f31a02 0xcd42d18543001e 0xa0228cc11d065e)) (q (w 0x7140e1885512d6 0x4c0f0800f0012 0xcd419785430b46 0x156a0e2c519023a) (w 0x19b42adc2bf0a5a 0x7141348b9b0de2 0x2468086f30a32 0x21a466e800f0026)))) (q (q (q (w 0xc342a185990b46 0x47419a8329065e 0xfb42418b5c838b 0x17841d8821b0ae6) (w 0x152c2a785970bca 0x14b411b855b04e2 0x1b2c3a289611396 0xafc17c86c714b2)) (q (w 0x15ce5e2851983da 0x1bc4363cbeb0cda 0x17f42d586e706d2 0xcd41948869061a) (w 0x2faa1b4c11d065e 0xc342fe85ab0ae6 0xcbc19a832910d2 0x22c447e8899023a))) (q (q (w 0xcbc1b480090a6a 0x23f21b4c11d066a 0x3c29a88b10d8e 0xc342fe85ab06d2) (w 0xcbc19a832910d2 0x14646804369823a 0x22c447e866d1212 0x16ac1b480130a6a)) (q (w 0xcbc434830d0bfa 0x74c08e8329066a 0xcd466e832904d2 0x2ffa0e9c11d065e) (w 0x215414f8369993e 0x47419a832f03a6 0x119c05881b883a7 0x8341ae8285019a))))) (q (q (q (q (w 0x319a29ac007002a 0x15ce1bb81d1041a 0x1b1e0f1822d0501 0x2c1c684930069) (w 0xffc5bd81dd0ae6 0x319c41645738ba6 0xffc29a85728dcf 0x15d430e863b003a)) (q (w 0x17445bd85d30c32 0x47419a83370652 0xd5c152863500c6 0x1e229ac1c503a6) (w 0x441234079848e 0x91e0bf835d04ce 0x244c2b9c1ed1589 0x2d842cf48559112))) (q (q (w 0x146c2c983d5097a 0x1c743928a8709ce 0x5642a487370e62 0x1f9c43e87c30a5a) (w 0x221443d887510fe 0x1cde031857310e6 0x56417d89f90689 0x220c47187f7057e)) (q (w 0x1cde42a87371136 0x12b4254810b071e 0x215644d890f046e 0x21cc49bc2371109) (w 0x1e4439b857312d7 0x13ac12484a9071e 0x1414249847d084a 0x11f4249885507fe)))) (q (q (q (w 0x10941ff82470a0a 0x174c2af85750c3a 0x13ac31585d116f6 0xcdc194830d0b56) (w 0xa941248635023a 0x9a40e281d306ae 0x18642e842478a6a 0xa941ab82470c76)) (q (w 0x71608e81c503a6 0x24520e9c6430f09 0x2e6c123c88b0a32 0x246c48587210642) (w 0x16ac49088a3118e 0x2102282c30d06f2 0x18c2ad8c49142a 0x12fc4a845358a5a))) (q (q (w 0x1f142bac6430ae7 0x254231ac063112a 0x18c478893b1446 0x23dc2ba87da8e43) (w 0x15d43eb473780c6 0x1c8439b853511e6 0x1bc2420c0630c6a 0x34043368beb0a6a)) (q (w 0xcb400780130012 0xc341bc8b9b1082 0x2106031801d0a0a 0x4c00485751079) (w 0xc9c19087bf001e 0x18c00e85051082 0x20f427888388aeb 0x3c00980090dfa)))))) (q (q (q (q (w 0x1fe429a87f69083 0x215660c84f10ffa 0x224c471855b10f5 0x23c24fcc8e511d2) (w 0x23cc47b887d0ab6 0x2e6c4fc8c1910aa 0xc341bc88410642 0x20f242ac063003a)) (q (w 0x29e600780130012 0x12fc544c64312a5 0x4c00487bf107a 0x23c2554c063001e) (w 0x225447988f70a6a 0x1f6c2ad87c28a6b 0x12fc562c7d70f8a 0x2e6c29a8a891276))) (q (q (w 0x21540d48aa90642 0xc341bc85750a0a 0x222a282c063003a 0x231c48d890b0a32) (w 0x2b1425f89211146 0x242c12345759276 0x248445188c71236 0x155c29a85751512)) (q (w 0x141419983250442 0xc341bc85ab003a 0x58c492424780c6 0x13c43ff819d1042) (w 0x1b344f087250a36 0x1f7444582bf05f2 0xcce49088eb1146 0xccc321806312a5)))) (q (q (q (w 0x2a42199c063061a 0x1f143ed87c30d92 0x236a282c643097e 0x15545cb838f183a) (w 0x15d4559820c8aeb 0x222c54886cb135a 0x248447588a31236 0xde419984b30a0a)) (q (w 0xcce0f18063061a 0xe3c4668637081d 0x14160318555172e 0x1401782450505) (w 0x15d4282820c8aeb 0x21f454886cb135a 0xccc44a88f311ee 0x32545ff81e3065a))) (w 0xde41238c99180e 0x91e2cc8543061a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(14,11677712430),(21,109412682498185),(26,14497235079),(42,126033247002113479417102347),(45,7158129430351393734795),(49,1835103),(52,16616688715103144019930474951534026758),(58,923333041904107668),(60,4787153802823830214726680507973770),(66,2028448957868624698163589927804943),(67,82209907568657337390530567),(76,1582191371073917348503010435743750),(80,101167351095335),(100,431408928962895565568839664873917484453616551658060082559647236628486),(114,127242468005662085500534803),(119,648580472641036335),(130,75264044999737504878420162),(140,74962256293719262833090758),(142,16712081592),(143,828762947421692051),(154,114363102224523),(162,32644945066125572801159182),(180,6715331001493094449206),(181,10604478619),(182,8412728724089973891266),(190,15975362285431414972430),(200,15638012054),(207,13761568335255637671942),(225,873790146729820294),(226,2040049),(227,873796743799586950),(228,124804368777350),(231,14905419600110310195234),(232,873793445264703622),(233,544988887534764112),(240,107214464712872),(249,10846928735012546469894),(250,10847144907794660253702),(259,819750800968704134),(260,287236849347309189185243791398),(261,1035923583082487942),(262,1035927981128999046),(263,1035927981531652230),(276,109413823348873),(284,2170465435547780508135207559380998),(286,163425616307353245215308726278),(287,10994736874783114616842),(289,11678351531),(290,11544125578),(291,5030634340441964928756432699228240),(299,103915594293390),(331,1117025214175502509),(354,11289920813158069854226),(355,11289920815357093109778),(357,12215287987),(358,12081062034),(359,12215279762),(367,1059711736720071219680811130905),(405,1121523315976560841),(414,132506990280785),(430,9003074067446503940253),(436,8892141388229699272872),(437,30226244894692669781499910),(443,1769667),(444,227),(445,14794739153262386675778),(458,1468216364308684806),(459,8892398121999117525186),(460,1468229558850871302),(462,69823878811473872481214658),(466,1040445877024571527),(468,1035943376841785478),(478,127243279833567804797796360),(479,1072111691360620170398830813226),(482,1288079525166702614),(483,136903225057464),(488,100067437764751),(492,1400671163239284750),(494,262473514573395310948597170186),(496,130305953980554),(497,13691871370),(498,13826089098),(501,1630361895557636173),(508,7158165463547197513866),(510,932356736584630410),(513,1085489020191482032),(523,68917073689729564270510219),(548,8412670175645416308881),(550,9187582063123053093072),(551,3547423),(556,8412728724089973784721),(560,72846193301957052991029393),(565,8523413684433464967302),(570,1522266157712302098),(571,34458075586179676921987090),(573,14228807826),(597,118761349890119),(611,18136064226218758803505166),(616,716150961873731630),(623,61479228978961233119319965065135325250),(652,163354646046384696539016463816118745096239),(663,194620672491619),(664,194621209362531),(665,15906513073),(666,614087780985137517061642584111),(680,72846377854976078946623630),(684,14497251399),(685,284758853980834193189330411567),(691,2454431560583041301546289728946210),(695,13288783955),(696,2434149150677748454006948261855266),(697,4722911471757179977753),(698,792729753228730503),(704,1035891143395270746),(707,1080992019110232232),(708,1117020816129196200),(709,1117024664621220008),(719,1639371844329504812),(724,131957301805228),(727,12617973809),(741,1302623),(748,13355960682703672369226),(759,1675403390463148084),(760,1675405039931916340),(765,136355885252788),(769,123709823779017),(787,571996610133431802201134842000),(794,1008889887535628346),(795,1008919573410086987),(799,28455207006),(803,1819525176011653216),(804,14351864145614343323654),(805,2941243),(806,14499438098204019736582),(807,14647012050793696149510),(808,128451098641342737766514699),(809,14942159955973048975366),(810,15089733908562725388294),(811,15089887040847405711394),(812,1878104952422088730),(813,11142189231282564939793),(814,75264635363109006095352008),(815,34230825744935869176004168674976120846),(816,3547451),(817,1950085030084952102),(818,3252489),(819,129660319644891343849947155),(820,126033542186047456325828627),(822,98967590600762),(823,3481873),(824,3514641),(825,3547409),(826,14315123789751604543522),(827,14499591230488700059682),(828,14647165183078376472610),(830,3252501),(833,3449113),(834,3514649),(835,3547417),(837,3416349),(838,85765866643483),(839,3383583),(843,86744375583969815250460686),(844,11142297321521979711530),(845,14794739135668052885538),(846,126034796609696959604080660),(847,14499591248083033849922),(848,28992077918),(849,1801510777502171232),(850,8412539553661888675987),(851,3186983),(854,2028384577127457100133599765872650),(858,62871780463815627174445190),(860,3547439),(862,3186995),(864,3187043),(865,3187015),(866,1914089222441615402),(867,96768767647783),(871,3547447),(873,3023163),(874,4722789854223926706218),(878,13872496542762679066649),(883,6494042135149816102970),(884,14647165200672710262850),(885,2028448957264014187361744988487686),(886,14942313105852063088706),(887,711649014735487006),(888,1035908187906162790),(889,80273610948722),(890,15052993570294320398402),(891,1080944184179867760),(893,118761350357193),(894,702641815480746012),(895,111834825621627466419028018),(896,3023183),(899,1117024664621359281),(900,113261375897646),(902,104575551798932480008347677),(904,3187027),(907,1026944424931434690),(908,2842911),(909,1008927826257715356),(910,3514715),(912,9150621011629736509532),(914,3514721),(915,80273610948714),(917,3394610777814538117142),(919,316946806196426614562297086022),(921,3449191),(922,8412728729038245978306),(923,1008889887535808604),(926,8486511180284925698087),(927,58639654547857848767987850),(928,3023211),(929,2973999),(930,3481963),(935,136903694680245),(936,136355079839911),(939,3481969),(940,114363102478407),(942,3383667),(943,136904768463032),(944,3449203),(952,2842959),(954,3449209),(955,1026919683100868776),(959,123706735845422),(960,38689094629935189449990173),(961,4722848418613416312911),(962,576514084926357584),(963,1080992019110232231),(964,27918336094),(965,28186771550),(966,1035943925054292115),(967,576512431430483982),(968,14497234967),(969,11326598117525976858630),(970,74962293182703809416765640),(974,4169319985712931749905),(978,28412671679812289127727118),(991,810742502202212376),(1009,72846340947976033670922434),(1010,972886384183664778),(1025,1121528809910419486),(1041,1950091627960025114),(1042,10552240223384739504142),(1044,819735405792378934),(1046,80273610948666),(1047,127007553347788),(1048,114363102494918),(1050,3039519),(1052,80273610948698),(1054,1008886590141939808),(1056,68917036670121387039621213),(1058,136904768422069),(1060,936862535503962251),(1062,4722848418062922276878),(1064,8264965589525796675728),(1068,100953275606853005135699982),(1069,1026934524561440903),(1070,140212951860164038754699212614269315203082),(1071,123615100291544634567647238),(1074,122407096840658888262115334),(1075,1639371844329545772),(1076,819754099772031030),(1077,55011991501149145550733358),(1080,386265704227674618268238471182),(1113,10470252679),(1114,1288108114817835034),(1116,11811659833),(1118,386265704190731588875046871054),(1169,8264925050529462878257),(1170,10551960978765486702617),(1171,196819561537603),(1172,196819561537571),(1173,1026942225639678146),(1174,132502963167313),(1175,11142049619144025038865),(1176,3383655),(1177,2548015),(1178,2941231),(1179,819687571398713387),(1180,9150621011627119288416),(1181,9150621011629736509529),(1182,9150666047626010296409),(1183,6420237140058287759494),(1184,1008859099196284955),(1185,13872496542763753201752),(1186,38689205292379182997913622),(1187,1589822347588845582),(1188,27717009502),(1189,3088695),(1190,112443752355270242096283730),(1191,4722911482202540408888),(1192,576514084926357592),(1193,576514084926324816),(1194,2454451367926602397904283508342822),(1195,36574286196931022469922886),(1196,2892091),(1197,8855473062466563088465),(1198,8855148803293056737310),(1199,2028448957264014187371642338213922),(1200,3481959),(1201,38689869460746878073749542),(1202,8486326530506415587462),(1203,8486150848330982481935),(1204,4464634545523806421080),(1205,100059182391339),(1206,74962256293719262832951494),(1207,8412728726838417211446),(1208,1040456872140914830),(1209,68916778559838786648817806),(1210,18136064262251954405949466),(1211,4722875446808451612720),(1212,1080949679992873053),(1213,28723642462),(1214,19261292638),(1215,2482463),(1216,100617260548135),(1217,12987016787982040104977),(1218,1288079525166702606),(1219,8855198355534348337206),(1220,1040445877024710791),(1221,11142315338119512449038),(1222,91280319559469721832374286),(1223,932354533937168400),(1224,113812808974426),(1225,100615985512590),(1226,13355960682703672369194),(1227,936862535705477259),(1228,136905573990589),(1229,13893181590),(1230,905332938186752167),(1231,29922832695026112912244742),(1232,1364642366220353550),(1233,10551974489564368805902),(1234,1121528814205984944),(1235,1044962122311065775),(1236,136904768422041),(1237,1121528813870170278),(1238,3481935),(1239,828762948696940713),(1240,3514703),(1241,2744623),(1242,3449143),(1243,10589007612394208985168),(1244,2892123),(1245,3416379),(1246,2580767),(1247,127007553347786),(1248,4722789852024635015190),(1249,14496743507),(1250,1026944424931295426),(1251,711601179872026654),(1252,100615380688935),(1253,3481903),(1254,67705712620638843091812430),(1255,8264857495984155508782),(1256,4787213223945863495938016134922379),(1257,8486326528305781686415),(1258,1292563883072208918),(1259,2547999),(1260,932332544376094859),(1261,20335034462),(1262,38689426680315922522431502),(1263,792729753295634571),(1264,3514655),(1265,136905573728409),(1266,11548112178695171801122),(1267,18136064235225958058344462),(1268,932341891634380959),(1269,1292559484488826894),(1270,14315123807345938333762),(1271,824241204979908742),(1272,788217356300238987),(1273,1597590),(1274,932341340804694166),(1275,132503769120943),(1276,8486321988418243330095),(1277,18136064257745605194104854),(1278,3383631),(1279,2892111),(1280,3416411),(1281,127007553347726),(1282,1085491220087185486),(1283,15503745190),(1284,2744607),(1285,2951834874649078087697),(1286,8597191631535258517534),(1287,1117015863494451230),(1288,136354475286641),(1289,132505111470256),(1290,1117015865105063990),(1291,4868288383929288847253312224018446),(1292,136350046027871),(1293,13208413754460270542886),(1294,711631969956159518),(1295,86868331618334),(1296,1008869545362612320),(1297,1117019166458519654),(1298,28411527860064937010446350),(1299,1026942225169916054),(1300,74962293209726508034556072),(1301,936862534161784971),(1302,100617059377294),(1303,1035914786183626779),(1304,136355549806721),(1305,16711983288),(1306,72543814295617704243101838),(1307,1080987070167130256),(1308,3383659),(1309,13651113095330943262770),(1310,11585037196439035699226),(1311,1116994424628682904),(1312,132506721845357),(1313,1400682712608161842),(1314,1035929631336022183),(1315,14497112214),(1316,1035927975893524519),(1317,1121528814205796553),(1318,15200693644016407478328),(1319,711647911263723535),(1320,3122240455364105195389349438561857214248787978),(1321,927828394320977935),(1322,113643749955256794804297784),(1323,87421510336535),(1324,3416435),(1325,11142315338119445266446),(1326,9150593954294085918775),(1327,96218408665226),(1328,93698170950993854387904562),(1329,10067058759),(1330,1116988373153439787),(1331,127008760782983),(1332,1008859097048932395),(1333,111225898279992691517685777),(1334,13208332681418425950255),(1335,123151745146923),(1336,111225898279992692725637137),(1337,113643491664804369251631160),(1338,13651108582383788974135),(1339,136355885293748),(1340,8412724202895677128800),(1341,1080926589241925649),(1342,96218677321870),(1343,31133455732197912253710374),(1344,75264044963703209563013262),(1345,11585073225236054728730),(1346,13355929156954310008879),(1347,3416427),(1348,544988887534731344),(1349,132503769112745),(1350,4722789847075960176654),(1351,4722789864668481708054),(1352,11437499272096421175334),(1353,4169401058206027431950),(1354,827042477460491789297842208840),(1355,1085491220020134095),(1356,13208413748962376736809),(1357,911176765543606636347134902352),(1358,1396207697464320022),(1359,101167351906355),(1360,1062970470956474549),(1361,123708951306390),(1362,927828395126538267),(1363,127007486197902),(1365,1026942225639629000),(1366,571997214079711165617330774162),(1367,936862535503962271),(1368,114363102478537),(1369,14496882823),(1370,1080950782457413659),(1371,132506990739641),(1372,74962293209726508034818248),(1373,1026944424662892738),(1374,115462613680263),(1375,9187505493132019597506),(1376,128105722609833),(1377,1026919682966675598),(1379,136903694680169),(1380,1085491219147604166),(1381,16616688732438838669006218255830958086),(1382,8892357587952331268290),(1383,136905573728361),(1384,13208377720165357658150),(1385,15369625702),(1386,136905573990569),(1387,6715398548333900587023),(1388,316941969976585270535368425494),(1389,100949106390483070995275783),(1390,828762948898119827),(1391,4722789871818260496410),(1392,995365892903387224),(1393,84629271881429188815798289),(1394,28411823044005510452002830),(1395,28411823044005510452027406),(1396,1121526614914212056),(1397,13873054995715153789016),(1398,132506990739625),(1399,12322934001327489499150),(1400,104576031414278396255133725),(1401,136904768684209),(1402,38689205310399632647012378),(1403,10551960980964509982742),(1404,127007687565462),(1405,62871780463815627778539664),(1406,127008761307302),(1408,576512431430516758),(1409,1292563883072307222),(1410,13577312604388730871887),(1411,4722803383716654284829),(1412,106390194929471083827028041),(1413,1035925232752582790),(1414,114363101986891),(1415,932356186829086859),(1416,4722789854223926706202),(1417,4722789853673566847002),(1418,8486322025257252274310),(1419,932356186828890247),(1420,115462614106247),(1422,1950088878576943126),(1423,8486475166888452751554),(1424,1121523865061089449),(1425,136904298954960),(1426,8486331036855090659496),(1427,130307229155533),(1429,680113918785609754),(1430,289712427268365160154757873716),(1431,13208413754460270772294),(1432,1121523315976634537),(1433,792729753228722314),(1434,1044962122311000233),(1435,12765561280205473407007),(1436,11584965138294637936671),(1437,936862535235526815),(1438,7302553858654636807934968194465862),(1439,75264118786709951224545474),(1440,1612398074985767010),(1441,136904768684215),(1442,1121515068766748853),(1443,127008090243279),(1444,4722789864667407892497),(1446,1288072926217846801),(1447,1049465169229701254),(1448,132506990485703),(1449,136905573990583),(1450,12616933425),(1451,14497136663),(1452,14094033031),(1453,1666466560019808338),(1455,1878064824006230098),(1457,1040428282691272873),(1458,8523413689381267292294),(1459,13208386729564038815782),(1460,1288079523287638030),(1461,14496194631),(1462,136355885244596),(1463,711627570298839070),(1464,819750800968704143),(1465,1026942224498704541),(1466,13466573562360965169186),(1467,132506990542993),(1468,911199133549168778855748345964),(1469,132506990485680),(1470,14228807831),(1471,14497251526),(1472,15503917257),(1473,128107601887433),(1474,111838108835827811588194388),(1475,1950150451093954574),(1476,9150593979586612215954),(1477,13208841616765903233122),(1478,9150666051479267508390),(1479,127008089751687),(1480,14496194583),(1481,132506721296433),(1483,127558852821199),(1484,136901815623856),(1485,8560329705972183711912),(1486,100616455241874),(1487,127005875232903),(1488,136904701452438),(1489,827009234103651465859982557263),(1490,75264524651118265860980930),(1491,1121521666105114818),(1492,1896072624640639014),(1493,4722875442960160981071),(1494,9187518998980884619417),(1495,136904768413877),(1496,10883876259756947619846),(1497,4722888963654916227154),(1498,1585329197751697487),(1499,13208765036330985783399),(1500,136904768684245),(1501,136904768684201),(1502,1013427025824710702),(1503,1630433364417462314),(1504,8855486620551492485288),(1505,97318524043280),(1507,1121528264047395029),(1508,8620303888645783627377463232553007),(1509,9187582055974079889602),(1510,118761484574921),(1511,14497210569),(1512,1950085030084952078),(1513,8892357580805304344770),(1514,114363102494921),(1515,13960339657),(1516,1026934526239301767),(1517,123155973406748),(1518,14564352146),(1519,1040450824826962066),(1520,127008090218643),(1521,116011765514386),(1522,113809521000583),(1523,873796744135131270),(1524,8486326528305781686406),(1525,810742502202163314),(1526,1026940026213752974),(1527,15369437304),(1528,932353986262196362),(1529,2089335797133173826439968242941962),(1530,8486529193589360418918),(1531,96218408771726),(1532,68915929865480813361356946),(1534,8707800051580771631158),(1535,8412526042313250930856),(1536,810742502202261534),(1537,111527354886069713331937294),(1538,7158151948349799022735),(1539,12416573609),(1540,1080977166776803345),(1541,9150593986187641815192),(1542,9150287705671201398812),(1543,1116976276981891161),(1544,569515894351560052491110498438),(1545,1117020816128934038),(1546,72846340947976033335263408),(1547,101716570980494),(1548,1008892084679827514),(1549,136123913954124955811270482328714163101705),(1550,100949253964441708053258310),(1551,100949253964441708053258254),(1552,9187519004479986278547),(1553,510083890325488161882828259462),(1554,4178656753193337445729113929236614),(1555,1008927827130155164),(1556,8486321992267675230262),(1557,7969939295830436675730),(1558,1040455770549117063),(1559,96768768532615),(1560,9187577558973266985127),(1561,8265100726655300206736),(1562,111225898316026438285582384),(1563,16711876789),(1564,1896078671618916402),(1565,136905372663977),(1566,72846193360509896266252482),(1567,104576031423286146071388186),(1568,74055119180119577168830658),(1569,1121526065158389941),(1570,1117024664621359272),(1571,131957033476281),(1572,13355929156955920621615),(1573,1121523315976249510),(1574,936862535503962257),(1575,136901480038566),(1576,1117024664621293736),(1577,5829855740962542395422),(1578,101167352037535),(1579,14161445043),(1580,16443400371),(1581,1080981022584717456),(1582,136903694672022),(1583,1103483076057931942),(1584,8597218685024296616130),(1585,1670892643272114214),(1586,12349464749),(1587,96768768655499),(1588,101167352152230),(1589,9003092092840800911532),(1590,9003092095590183960748),(1591,9003024532797532807340),(1592,104580052813493663856910362),(1593,1085466478122352670),(1594,8892344068353730928655),(1595,128104850071694),(1596,15100362782),(1598,4624946526731039330177480918401192),(1599,136126905203972540194209550650157849239558),(1600,16711803081),(1601,131957301805227),(1602,716158112726368391),(1603,153825742750172195952898288667683769876514),(1604,128106460790951),(1605,15827882929327721644120),(1606,12349513904),(1607,12282405040),(1608,8412539553112133042344),(1609,7600761199081552486428),(1610,130303940485286),(1611,103366375415984),(1612,8412548564159745613996),(1613,833266548055834670),(1614,8486313020257289437351),(1615,16175112368),(1616,132506721951920),(1617,8523413690482456576143),(1618,614091105974070521880817033383),(1619,101167351849095),(1620,75264635363083714307678375),(1621,75264487559447543635320999),(1622,75264635363083714307678358),(1623,86867861291024),(1624,711630868967972894),(1625,68915560944106289157628051),(1626,648571678896660496),(1627,72543851184605551442641040),(1628,87420838871056),(1629,8265069165717538734161),(1630,7637740263321761865758),(1632,1117019159076413545),(1633,1116991675178483832),(1634,13087727775),(1635,13355924648408021327914),(1636,824254949747802251),(1637,134704671662230),(1638,2170450587824128617940058913292302),(1639,74055303670081061448696002),(1640,136905573966007),(1641,8892272009660182266008),(1642,74961997935707891241967775),(1643,101167352135833),(1644,86871149625372),(1645,564562924235468658643852935302),(1647,74962256293718160435437736),(1648,564559297457987292910505246854),(1649,8412526040113757872262),(1650,86444025976193100504285198),(1651,136901815558313),(1652,15571149007),(1653,936862533154881671),(1654,123615100178952994481725446),(1655,1012654900665982928595003260938),(1656,101167352135827),(1657,127008156991639),(1659,5829819707764255350814),(1660,108204690571634287585837086),(1661,111831468007961276484829214),(1662,11437499272096421175318),(1663,118760544657551),(1664,98967590600810),(1665,68915929865476964667949194),(1666,927840490828922958),(1667,8486430115490425069607)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2261234,get4 s2261234 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2261234 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcce0ac81630fbd 0x1416286850f101d 0x1b262828c1d101d 0xccc54889d71249) (w 0x21e444888d910ab 0x14143648c1d0f96 0x22c28884128d93 0x1b243d488111196)) (q (w 0x224c548887a8d93 0x24944074aa991d2 0x13a41eb87cb10f2 0x54c3f44ac58a0a) (w 0x2b14199880915ff 0x113c3678a011552 0x1b26364870b0e06 0x239440d850510a9))) (q (q (w 0x246444e87d7110a 0x127c23686c98d92 0xdcc19c838d05d2 0x15540f18221071e) (w 0x127e18683790aae 0x2914554c5750419 0x24dc13b42218442 0x1a544da89cb05fa)) (q (w 0x156c40c49378d26 0x2094522c807103e 0xbf249bc93719ca 0x24dc439880907b2) (w 0x11b41c786c887b3 0xf6408584ad095e 0x20221ecc9f90a0a 0x1f52364c81b148a)))) (q (q (q (w 0x282a49bc1ed0226 0x21cc43c87a10666 0x42c257838f126e 0x307c43c49378d92) (w 0xafc4894a45910a 0x29140f68ae51136 0x24dc0c68695135a 0x27e428283d90d92)) (q (w 0x88464a870918ea 0x16642a1830d093e 0x118c22e8451084a 0x1a4454385948443) (w 0x20e411b898507ae 0x19b46828c0118ea 0x3c00980091a02 0x326419283211936))) (q (q (w 0x6940d785270442 0x109412381b508a2 0x168431483650baa 0x2adc2a185990b46) (w 0x25fc4c24221838a 0x3c00b424784e6 0xf664778a78802f 0x886110862f156d)) (q (w 0x1bc224fc9b50e09 0x23f400780130012 0x9c44998a908d93 0x23c411b870583da) (w 0x23dc43e889511e6 0xd9a29ac5351726 0x152a384c2211942 0x272c399863f0c12))))) (q (q (q (q (w 0x14d413889338d66 0x18c478852d03da 0x8dc47c88f710fa 0x9a45cd889511e6) (w 0x14d6031801d06f2 0x156a3bfc77f0039 0x1eec2e783170b32 0x201c40f81b508a2)) (q (w 0x141450c881b1012 0xde45cd81c51032 0x1c24155829f0efe 0x152a2adc1a50a1e) (w 0x1ccc2f08a910c0a 0x1ac43598a59136a 0xafc29681ed04e2 0x21ec47588e3046e))) (q (q (w 0x24de47288e91126 0x8dc4fcc1b50f89 0x7b418b893304e2 0x6bc19983449267) (w 0x9c435889bb034a 0x24cc4518a65057e 0x1f5a499c1ed0a5a 0x246c18b8a79836a)) (q (w 0xc5c0da87d4956f 0x4c5f54ac5922a 0xc5c0da87da9637 0x2adc56289331242) (w 0x201c56b82469267 0x21cc4428237034a 0x2ade14f82af0512 0x1ed43d781ed10a9)))) (q (q (q (w 0x2b1612380890f2e 0x2b1440c8705103d 0x2240f68a248e0b 0x1e8c44d88090226) (w 0x8dc3824ac58f8a 0x6d40d281af158a 0x9cc4d984108e0b 0x24cc15787049367)) (q (w 0x1c24144829f0efe 0x2245724705838a 0x6943eb881b0226 0x22743d882bf036a) (w 0x2adc49987051232 0x14d43bf89370ab6 0xa241bc81c51736 0x1c2414f82af0556))) (q (q (w 0xb0c23986688a6b 0x2fcc2adc0fd021a 0x22f4348822f046a 0x143c0448b69048e) (w 0x1f5c40d83330ff2 0xb440da81a5035e 0x22ec48c890f0f62 0x1652334cd0111fe)) (q (w 0x173c20f8599079e 0x262c03d8c7514a6 0xd1436c89cb0e8a 0xa2433482370666) (w 0xa7c3bf82a5055e 0x8e2334c7090556 0x9cc23981ef03ce 0x29644e585e504ea)))))) (q (q (q (q (q (w 0x2245b486910d2a 0x20243f4852d05a2 0x22343d1889b0cda 0x19a444e88a1112e) (w 0x2c9415981a5035e 0x1dfc15282af0512 0x88438482ab053e 0x2244f58b6883df)) (q (w 0x6940d788090fd2 0x26144e346698f46 0x1adc4dd89e1068a 0x294a382c2750d62) (w 0x6bc19987050742 0x155c0f186690aaa 0xabc14f877f06f2 0x197a334c7090512))) (q (q (w 0x10942288c750a0a 0x18bc25285288cbf 0xc1c085865f0b9e 0xe3c0d286690566) (w 0x7bc2ab855503c6 0xa7c3bf828906f2 0x2c920f7c2210e12 0x232c1a28b970566)) (q (w 0x20943f7851102a2 0x1adc4dd89e1035e 0x2044044898b0d62 0x224c3d48237034a) (w 0xde43bf81ef11ca 0xabc15582890442 0x91a0f7c709053e 0x4b4183465f8112)))) (q (q (q (w 0x26ec334c3450566 0x78c62a47058d62 0x564382877f84e2 0x197c409819d0fe2) (w 0x23cc3d58863046e 0x14d40f788dd112a 0xa7c15782890442 0x272c3bf41ef8e12)) (q (w 0x8dc33482370db2 0x262c03d89928a6b 0x1ffc32186a10d72 0x18c29a814b02b2) (w 0x198c35045358a26 0x1fdc32181ed0eff 0x144c03187ff0fce 0x190c15f8920917b))) (q (q (w 0x26ec31f8345142a 0x144c03186b11396 0x222c0f689149267 0x1c844ca8736938f) (w 0x194c3a681a10b3e 0x13941a180e30696 0x2a1c1b683d507b6 0x1e04589871d1376)) (q (w 0x271c321897b0f12 0x262c13881bb0042 0x22f427881591266 0x16ac11b85351736) (w 0x1f5a071c51300c6 0x190c27881a10ae6 0x714071891b0ff2 0x74155828906f2))))) (q (q (q (q (w 0xa7c0f7851300c6 0x38e110819d0e12 0x228c60c81a10c69 0x7bc28981c501c6) (w 0x5545f940e3833a 0xacc1a583491626 0x24dc59288e3077e 0x9c403f81e30aae)) (q (w 0x190c35086b91316 0x1ea447587ef046e 0x239444988a911be 0xde40e2819d01c6) (w 0xabc15582890442 0x7bc2898063003a 0x1a82071c709053e 0x2044321808902fa))) (q (q (w 0x239444987a911d6 0x17920ddc51300c6 0xacc5f98b1301c2 0x31241df830504a6) (w 0x20640f6852d100e 0x2054639855705a2 0x22403f81e31016 0xa2411b898b04e2)) (q (w 0x1e24543878b0ec2 0x2612070c6a10d72 0x38440d85358112 0x144c031897b13c2) (w 0xafc18287a081c3 0x9c41a281e30566 0x1ec43cd823702c6 0x1a844dd86b901c2)))) (q (q (q (w 0x18c15782890f12 0x197a070c6430a26 0x1ed440f8573846e 0x15cc41046359232) (w 0x18d4070891b0f6e 0x386157828906f2 0x78c5f985571135 0x9d40b0815d0462)) (q (w 0x278435c818b04e6 0xb44044897b0d42 0x1e8c33688090c86 0x227444b888d1146) (w 0x7407181bb01c2 0xa7c0f7851300c6 0xa2415582af054a 0x7141bc82210e12))) (q (q (w 0x38e22a85d481c3 0x24920ddc5110f49 0x15f45dd41ef82a2 0x1c2604b8a248c6b) (w 0x1c862a285410c3d 0x15e02e805713a1 0x262c44281ed121d 0x2240c5473784ea)) (q (w 0x12ec584474d82c6 0x22f601281f48f4b 0x24ce2ab8c771719 0x2c3204ec09d0749) (w 0x1d142c943a580f6 0x27460548282932b 0x312a4f5c15f0c91 0x118c2e94ab783f2))))))) (q (q (q (q (q (q (w 0x208e41186a095cb 0x63a520c55f1481 0x19220c7c343137a 0xb844fb4b09822e) (w 0x1c6457842e185c6 0x2ca60b68528961b 0x17c25a5c4f10e19 0x15fc60a4b5d8906)) (q (w 0x2e4e1a5867496c3 0x2e5636d84f11915 0x1e125e2c97d1699 0xabc0714beb89e2) (w 0xc540f282f881c7 0x9dc0c282fe97f7 0x27ae0ad89ea983f 0x2b2a584c1151611))) (q (q (w 0x8bc11a81eb03ca 0x1b5611b86d4846b 0x2d762f08b5d0bc9 0x195c360876f0a5e) (w 0x17ac2f04c4b8cea 0x14be39681cf0a5e 0x1cb6049808f0ca5 0x9ca63dc4510ba9)) (q (w 0x44442f4c8b92fe 0x17542d28ba49933 0x116c23045a58ba6 0x8dc19f445b8b4a) (w 0x16966338b3288c3 0x17d42c383cb0c45 0x121c2f74b33975e 0x167a243c60f0c2a)))) (q (q (q (w 0xb9c18245ef96ea 0x25c4c24b7585c6 0x328601e80c6974b 0x2a122c1c5830719) (w 0x7dc6344a8587ae 0x9d40f18c68997f 0x3396085830899bb 0x19aa263c237098d)) (q (w 0x1e4c163466b8c9e 0x251e4a385208f27 0x596327868902c9 0x193e0c6897f04ed) (w 0x78c13682850039 0x1e4a136c28900f6 0x269206fc1bf01be 0x1eca344c26304b6))) (q (q (w 0x1e4e60487a7085e 0x188a4bfc15315b1 0x10c446549a58c72 0x2c1038a0695b3) (w 0x302604b818c840f 0xa6e14d81f70509 0x33d60f0800f1a05 0xcc62fa83310c45)) (q (w 0x31fa681c21f1735 0x11cc23f83e90126 0x113c27284e716d2 0x1a844a88a010766) (w 0x54c27887890f0a 0x23fc45d884718ff 0x221a684c9190ff2 0x25fa685c7a10882))))) (q (q (q (q (w 0x242458d497f89e2 0x78c33187289637 0xf8603283e08cc7 0x6ea686c1c30609) (w 0x343e04b81bb87ae 0x34463fd815311cd 0x13c4586cb0d16d1 0x13e427b86f49a27)) (q (w 0x2e1e5c3830889ef 0x2e1a68ac1631601 0x2e1e3c786a10216 0x183268bc1fd18d1) (w 0x2da268cc53d0a72 0xfa42734d1b93c2 0x13bc3c487851402 0x2400980169a3b))) (q (q (w 0x347e0b18872802f 0x31a2690c5f30c45 0x71c6864d238446 0x2996532891a838f) (w 0x2062588c2bf1621 0x4c37e4d0d83da 0x1bda37ec00f0012 0x349600780090026)) (q (w 0x212c48188bf12bd 0xc7e4f2831e9a4f 0x2d9a4f2c2371671 0x78c5484b3983da) (w 0x34ae0e2891a9a53 0xcdc4d44d2d922e 0xf5c0a9879c9353 0x206c3a687b08f3b)))) (q (q (q (w 0x25c4124d2f913a 0x34c644988cb1022 0x26de27889b716d1 0x34ce1ab83531985) (w 0x62c67bccf71039 0x34d635c844f04ea 0x2352698cb691a61 0x245a69bc8911316)) (q (w 0xac269cc89f046e 0x202269dc1d703b6 0x279a69ec891012e 0x3bc44f49e7846e) (w 0x235c14887a681df 0x35060a88b4c9a7f 0x6a40d087f11026 0x35164be88249a87))) (q (q (w 0x1fa24dbc42f136d 0x1e62698c8251a62 0x2ad414887a302a2 0x34be69788e49a8f) (w 0xd9a6a4c3db0ca1 0x2e943dd4d4b854a 0x35363e587cd0f8a 0x4c00780091071)) (q (w 0x23ac4bf87fe9a9f 0xd9c15781b89aa3 0x34964828d249aa7 0x35563e584bf11b5) (w 0x228a4dbc097136d 0x353a6abc8eb02c6 0x12fc4514d4f91c2 0x35546a68ba51ab3)))))) (q (q (q (q (q (w 0x12fc3cb4d4d981e 0x147c6aa84310f6e 0xc8c3a74d5b8a3a 0x5e3d680169abb) (w 0x24f26accd590f89 0x147428f8d55085e 0x2343d44d5f8a26 0x2dd46344d619196)) (q (w 0x62c38c8c3e96eb 0x35965f787769ac7 0x251e5298793128d 0x359e5478aa51601) (w 0xc2425880370751 0x62404b8aa48753 0x133c2c34d69831a 0x35ae1948b530c42))) (q (q (w 0xd541b3825d0301 0x344130836684bb 0x9740dc42618546 0x12a430b855484bb) (w 0xc04253855c9adb 0x26fc1fd85d29adf 0x11541578d71905e 0x35d608c84ae9ae7)) (q (w 0x1c61aa80710301 0x9cc47382910f51 0x19841a2818502c6 0x12ba6bbc2370d72) (w 0x10e0218229079a 0x2243d481630f45 0x1362114c18d0312 0xd4464b43cd870e)))) (q (q (q (w 0x35e60ed82b10372 0x359a6bdc97d0451 0x2243c74d67835a 0x236421887b49afb) (w 0x12bc2488bd29aff 0x2be41d08ad315f6 0x98257dc9f30a8e 0xe2c1c3877708ca)) (q (w 0x12b4015899d09b2 0x3407c80b90962 0x2a4a015c307059a 0x2b4c6ba40b9812e) (w 0x2e044b642618742 0x151c1d08ad30232 0x2e7410289ee933b 0x9dc027818a9527))) (q (q (w 0x9862a382609aeb 0x1a844f086b91ae9 0x2fa26bac08f12f6 0x274e5ce89d319d6) (w 0x1e345ce803717d1 0x1e360eb8d16806f 0x15be085838f0add 0x1552675c3011719)) (q (w 0xc943c64d178a82 0x360e2a98b7e9b03 0xe845a3849516fd 0x12ba6c3c6231b0b) (w 0xd5c6a54d898742 0x1ddc00489649a97 0x197e32f87b69b17 0x35441b381ad0512))))) (q (q (q (q (w 0x34cc4518a6511d6 0x2bac31d4d8d84d2 0x1dd4391851d09d6 0x172411486930d1e) (w 0x144c6a98367035a 0x3382575c0e10abe 0x338600781e10012 0x2bac1a98d8f98d2)) (q (w 0x36040e28d4b1b1a 0x2512575c0e10a82 0x58c2d182a5067a 0x7144518cc311d6) (w 0x29364a48a4c867b 0x2bac1868321067a 0x3842af8d810216 0x18ec0088b72867b))) (q (q (w 0xb944f78d530b92 0x8141a982c9192e 0x352c18383090eee 0x2bae07085770a82) (w 0x2e943db845511b5 0x1484394844f0e9a 0x168c15285d3084a 0x7144518cc311d6)) (q (w 0x2bf46b98afa9aa7 0xc845268d5295f7 0x157c19e8aeb061a 0xcf62898d8101c2) (w 0xd4c64b82af0451 0x2bae08580f1059a 0x35ce15582230ba9 0x36361348b25060a)))) (q (q (q (w 0x19f401f81cb0205 0x354221870f0cca 0x4f41db848d02e6 0x2bac6c6830d027e) (w 0x2c043c780890126 0xfc42d5810b151e 0x10944bd89e10d0a 0x18ec2e480e0807f)) (q (w 0x5ce1a98c9705ca 0xb340038d730415 0x110e183830902e6 0x3846a9855f1499) (w 0x110c1868321064a 0x254c2758425007e 0x4cc134833d12a2 0xcf60b18b2a807f))) (q (q (w 0x12bc6aa838f1a1d 0x303c0b1833d15f6 0x71448d84b304d2 0x2dac4a6433d86f2) (w 0xdec39d876b167a 0x165c2c983ed0d3e 0x1e2c5438a590e66 0xcf449d852d0f12)) (q (w 0x9a46ac8a651242 0x231c28984b30b56 0x12fc0e2891b1216 0x4cc01f84b7097a) (w 0x2e61eb80b8807f 0x25c69e81631195 0x210219ec18d0312 0x34d2221c35906ae)))))))) (q (q (q (q (q (q (q (w 0x1c4332c7290296 0x1e4c0dc8a530a42 0x25fc47140718a26 0x25f419e467d8fee) (w 0x23ac4db87fe8d3f 0x1362387c8db123e 0x1cee25684b10782 0xd9a420c5611499)) (q (w 0x25fe1828b25043e 0x42c4a3cd67128d 0x128c69049b7807e 0x6b40834aeb88f6) (w 0x2cae1a98d7905de 0x2a9c59ec37512e5 0x110c28e4d0f8742 0x1a3c14487231732))) (q (q (w 0x343c03d818d144a 0x2d1c6b684c51656 0x2bf40f1830315d6 0x144c51983a1024e) (w 0x1e341bc82690216 0x33aa221c379133a 0xde42218329064a 0x110e01f8133136e)) (q (w 0x3e462c8cd108f5 0x1d415181b8936f 0x18b407a80eb1732 0x2ebc31082cd0eee) (w 0x12b42588ba70aa6 0xc24183878d136e 0x144c03ac9f31466 0x18ea575c4430266)))) (q (q (q (w 0x76c1a985a90926 0x31641668b8908f6 0xd4c6354b2b81f2 0x3d412e4c6b83b6) (w 0x31ac16687770056 0xe1c24d849d0932 0x1e34256873b0716 0x2cac1848205060e)) (q (w 0x144c134830715d6 0xae01f84430266 0x9762508c470aa9 0x34403d897d1a61) (w 0x97c03880d1835a 0x3c1ab863b04ca 0x11941c584970926 0x144c5498b8908f6))) (q (q (w 0x349405c8d0080e3 0x18ea05ccd051a9e 0x11e41c685a715c2 0xd5c0ee89f300e2) (w 0x9745c08b6d0172 0x81402181e30642 0xc941bc8329171a 0x1484332818080e3)) (q (w 0x3443c981b914a6 0x119431d826504be 0x29dc1c3849d0932 0x12b4258873b0782) (w 0x10c05c835700e2 0x144c5c681e3040a 0xc94194832106f2 0x110c01f81330056))))) (q (q (q (q (w 0xde403a82608057 0x10c19482608087 0x4cc28984430056 0x31a2015c03f06f2) (w 0x188c2fa85f31b06 0x62a021c4b31686 0x278437a818d1932 0x262c4d986b707a6)) (q (w 0x25c21783670512 0x214c4858a651236 0x35646aa8d33118e 0x144c3c68043127a) (w 0x12f425b82690266 0x1a5c6a64071897e 0x10bc6aa8097181e 0xca449e8d551236))) (q (q (w 0x12fc099851300e2 0xde46c3899c80e3 0xca44ce40758966 0xde4015807100ea) (w 0x26dc1d4402b807e 0x1c64a3810b060e 0x42c1838b2b0751 0x1c628980710d3e)) (q (w 0x293404b856111a5 0x6b43878d3112f2 0x254c4a889e10f26 0x1c4186832912f6) (w 0x2c9400382cc80e3 0x17d463482230416 0x216203acb430c46 0x10bc4bd810b1362)))) (q (q (q (w 0x24f46aa8097151e 0x1d205cc4b30a26 0x1c425980b90652 0xac01f813304d2) (w 0x35ac2fa82cc80e3 0x18b45cc40b9964a 0x31a461880d1843e 0x2e609380b903ae)) (q (w 0x23a43fe8b9508c1 0x1e3a12ec9191142 0x1bd432a81110126 0x7041b885370902) (w 0x10ec12e85e10bc6 0x25446ba8a5912f2 0xd1c1ac878912a6 0x34c105821f1732))) (q (q (w 0x31641f382cd157a 0x30c45d385e70bea 0xc244f982b303c6 0x28cc03a80b9060e) (w 0x33b43f440b984d2 0x249c24586f510be 0x10ec2b089691252 0x35444bc867d1a32)) (q (w 0x2c043c781ad0126 0x1ccc4a487731af6 0x254c4a883f10f16 0x98660c889284bb) (w 0xd1c1ac807b10e2 0x87c1f18367083e 0x2fa41058387001a 0xacc5958abd0e76)))))) (q (q (q (q (q (w 0x97408583070612 0x144c4a98951084a 0x2e609980b904d2 0x2c043c7809310bd) (w 0x253423684ad0216 0xfb437686f50eda 0x2a1c52c8c490b2e 0x299448d87890a5a)) (q (w 0x248446388531216 0x1d412ecd591276 0x12cc25b84bd097e 0x9a409985130172) (w 0x29dc66585fa8173 0x25e4420867c8783 0x35ec0d689511aa2 0x1ec412826087a7))) (q (q (w 0x3d4075841f0302 0x169c132896507c6 0x274c6c58007001a 0x3ae275863b0a86) (w 0x20fc4588c7f0fe9 0x362c58d8d4f1a32 0x3ac1ac83571a66 0x10941e9810b0782)) (q (w 0x254c4a889e10ee6 0x9a4289897b1292 0xca41928321061a 0x12fc12e40eb8172) (w 0x3ac25984b7097a 0xac03880b90652 0xfc099851304d2 0x33dc529898c8057)))) (q (q (q (w 0x198c634403f84d2 0x33dc3cd8d791306 0x2074099851304d2 0x6b458387de80e3) (w 0x8dc08e881100e2 0x1e3401588091036 0x10e19480430652 0x1f7c05cc4f11021)) (q (w 0x11043cd80eb835a 0x1d4259895312a2 0xca408e881d0086 0x18ea021c02b04d2) (w 0x325c30685c90bce 0x384600855f06a6 0x3ac038411d9a96 0x12fc4a884eb023a))) (q (q (w 0x25243b98809046e 0xac40d80431042 0x15b440e40718f1a 0x1bb431d81cf0b46) (w 0x25441da84eb07e2 0x2054400880b0a42 0xd5c124897b0e4a 0x253c60085e70bd6)) (q (w 0xc841928a55149a 0x25243b98071061a 0x10c41084bf103e 0x5cc59240718056) (w 0x175a075cd4b1802 0x3ac0eb82ab1a46 0x206c50f8c490b32 0x3ae40c880904d2))))) (q (q (q (q (w 0x8bc146834b077d 0x1bb40d681cf0fbe 0x17a42f5879b0636 0x25a44c1843b149a) (w 0xfc4075881d0ac2 0x2a244a8842509d6 0x12fc40a88011016 0x2a1c4a487230d42)) (q (w 0x2064404881f0f12 0xac021882100e2 0x1584110881c81d7 0x3ac1868a4d0abe) (w 0x208425f80711032 0x131a015c02b0086 0xac2021c0890522 0x2cf4211407184be))) (q (q (w 0x4760a9889281d7 0x19641b341338fd2 0x2e620c0c2890d22 0x1a82110cd3b05da) (w 0x29c212ec237077e 0x15844bb42658ac2 0x2c9464e8c68851b 0x110e2698bac87a7)) (q (w 0x6b43cb874d0f99 0x1eec3e2897b13c2 0x1f32232c1a90056 0x1ef43e887db18fe) (w 0x11943dc87bb0f8e 0xf143f7402b8056 0x3424472448b95ee 0x1d62698074892f)))) (q (q (q (w 0x6140858a9f0689 0x1266412848b046e 0x1fa44508c7f1125 0x12644158897111a) (w 0x19844bd89e1092e 0xac23283270d42 0xac1938442892f 0xf3c4df880e8887)) (q (w 0xccc3c085cd187e 0xd4c408836709e2 0xc9c6a58c0101c2 0x11943ef88090056) (w 0x125c40d897b0e3a 0x175e0d8803e8933 0x1e0413b84250749 0x20440f184f117d6))) (q (q (w 0x1ae424c85d7171a 0x110c3c683790d42 0xac193881b046e 0x119424b87df1012) (w 0x1d61938074874b 0x11cc2a5834910b9 0x13941ed855f0686 0x204407084f10666)) (q (w 0x8dc3ef88151016 0x206c50f82370b2e 0x1a84330897b0e3a 0x1e2c3998789150e) (w 0xe9440c8809103e 0x2082221c49708ca 0x252403a875304ca 0xe942218819103a))))))) (q (q (q (q (q (q (w 0xac24b81b10f36 0x12545a3402b84d2 0x9960448b8680eb 0x1bf21d2c9a104e5) (w 0x47c61244438fea 0x1fea08fc2cd001a 0xfe2232c7990882 0x25c21fcc1c7040a)) (q (w 0x3dc6114497814e 0x12b45cf8a9317c2 0x23446d40f7825a 0x2c465e44998f6e) (w 0x196647e8bf48baf 0x2d2a331c50d1839 0x142c57b45078a0e 0x199628887088a17))) (q (q (w 0x30d2284c5090f49 0x327c514467d8c82 0x15c629c85708d2f 0x1ab2248c491196d) (w 0xe0c5b0469f837a 0x8d60df82348d5b 0x17ba37ecd4719ed 0x76c63745ef8a76)) (q (w 0x1c3e0df8aca8e13 0x2a3a22dc1dd08b5 0x14445e2474d8a22 0x142632185088f1b) (w 0x1ab2286c50d187d 0xa9c22d437d86fa 0x116e0da8d42854f 0x322356c17110a9)))) (q (q (q (w 0x10c420840c98c82 0x202e1c18c328f4b 0x2f8a1fcc00f07f1 0x1e6241fcb590062) (w 0x33d242ac7a909e2 0x110465a485984b2 0x25444a9897908ca 0x21c62d185d290bb)) (q (w 0xfe60f08cb307f1 0x22c61a98d3b192d 0x249e0d1819d10b9 0x2be461249478056) (w 0xb3400680f501f2 0x141c4dc8d5e92ef 0xdc1d08c0f09e2 0x356425784ad08da))) (q (q (w 0x4b44a384b3181a 0x9a401581a1033a 0x75c1928d22928f 0x315c1d449a19826) (w 0x268407043a9860e 0xac09689471343 0x2be460580f6936f 0x12ba07bc12d092e)) (q (w 0x5cc3a88b89184e 0x352c1848cb307f2 0x6840ce812d060e 0x5ce07085411b02) (w 0x1d442578c0b0961 0x5cc19089770616 0x26dc0708b9f0322 0x4b42898269128e))))) (q (q (q (q (w 0xac0d081a3198a 0x30c406883d287f3 0x3314166800712ee 0x4b41948309060e) (w 0xfe40d181c51162 0x73a015c02b04d2 0x1bb447980d18b3a 0x10fc18c831b0bd2)) (q (w 0x1714526860d0872 0x23b441d88ad0b7e 0x18fc3ab878b0eea 0x125e6be87a287f3) (w 0x206c4048cf704b9 0x34e414887b084bb 0x2245b44947846e 0x1ed447487fd12ef))) (q (q (w 0x56447149b7903e 0x10fc37649d38fee 0x22544c187a29453 0x2a3e11185a494e3) (w 0x694549c92311e9 0xa41b54a9f8346 0x2b2e5978abd8a96 0x31c30781390c19)) (q (w 0x1d6c3aa86730eea 0x1a209cc43314d6 0x61c0628adb029a 0x17ac227867313fa) (w 0x171409c875b0ea6 0x333209cc08b0866 0x33e440c460d82a6 0xe3c5ab4673903a)))) (q (q (q (w 0x31a410f83d28eab 0x166c0f3895e8eb7 0xefe11b83be83cf 0x1fc221cc4391451) (w 0x11043cb4a29981a 0x3bc1324ae1897e 0x2bae3d18809003a 0x1eca583cd3b0eb5)) (q (w 0x6dc40e8ab5169a 0x75c65f4b2b834a 0xd5414a8366967b 0x2d2e0f18b8c86ab) (w 0x15ca5abc1510f19 0x280c5294b598512 0x189a5b0c07b18ea 0x1e8a313c3a108a2))) (q (q (w 0x25de44987e912ee 0x2c4a5b6c3251679 0x204c1598151046e 0x2c943f8889511e6) (w 0x75c0d681b70346 0xac1b2875b160e 0x2cc211475b803a 0x2c1e1b9801106ea)) (q (w 0x2cba5c3c98d1035 0x166c1d984b9010a 0x14b44c585c514d6 0x1eac49c867d1082) (w 0x23e447687cf11e6 0x225447a88f711e2 0x740d281a3153e 0x152c2f581e6810b)))))) (q (q (q (q (q (w 0x183c25c84c11892 0x92449c88410a5a 0x22b441d87cf11e6 0x23dc47888f911da) (w 0x2a1c44a83d911ea 0x1e2c39987750f12 0x166c206836a83cf 0x13040c581110a76)) (q (w 0x312459785970972 0x14b4420815115ee 0x2c6c6008443046e 0x34043648cc30f7e) (w 0x25ec4f0866d1a4a 0x1e2c3998789150e 0x13042cd836a881b 0x312459780210972))) (q (q (w 0x19cc67b8841131a 0x205440d87bb143e 0x7440e88211012 0x1e2454386a10d72) (w 0x259225cc78b0e66 0x3514159807b10b6 0x8a44bb810b1aee 0x25ec4f086a1003a)) (q (w 0x166c25c88188b37 0x25ec4f08d2f0812 0x35144bb44b9803a 0x34bc25c8a53007e) (w 0x6bc0db840d03ba 0x1ccc3ab808503ce 0x1e2c31f89e10d72 0xc9c192897b0d42)))) (q (q (q (w 0xac1b38c97061a 0x2d9a042c75b003a 0x23dc47888f31272 0x1bf441141e791ea) (w 0x9921dfc3bf046e 0xefc48b87b10522 0x6940db8aeb04ba 0x1e2c0f1873303ce)) (q (w 0xd841ac8b750d42 0x740158085068e 0x9764d78b24810b 0x9961a3822d067d) (w 0x19521dfca71113d 0xc34632440d80fa 0x12e647883d91082 0x250c29685e91595))) (q (q (w 0x1b2458d8d010ac2 0x210c45b895e8b37 0x15b466085eb0bd2 0xc34526894f1082) (w 0x10ec2cd824918ca 0x25444a983f1085e 0x1ccc3ba8d190972 0x13c447544b98f16)) (q (w 0x260c3db81ad0ffe 0x25ec39288f912a2 0x79e0f181e68b37 0x1d6e09689270612) (w 0xf142a4802706d5 0x1e6c2b0852d09da 0x256c5e187b10f52 0x260c1f8842f0876))))) (q (q (q (q (w 0x1c944f0895112a6 0x1dd468c873312f6 0xfe447b40278f16 0x9c3e787ab1272) (w 0xa243c587330eb6 0x25ec392829d077e 0x166c25c8321191e 0x79a1fcc08516da)) (q (w 0x4840d08309004e 0x323c14e83bf07f2 0x1c945b684b90642 0x166c3c5873312f6) (w 0x17ac2b34027810a 0xc34526894f14aa 0x10320f3c24918ca 0x261437a8111021a))) (q (q (w 0x20743ec84ed078a 0x10f40ce81a911ce 0x323c14e87b310ba 0xfc44f081e71a4a) (w 0x25444a9877312f6 0x247444f88f51292 0x22fc481891f1222 0x2145b680271096)) (q (w 0x78c63185e4804f 0x12b418482b308da 0x1584090832719ae 0x226c44e87c50a5a) (w 0x2edc3eb41e79142 0x4b40d084af0fb6 0x14b40858b8a877f 0x1eec3ed87d715ee)))) (q (q (q (w 0x286a1fcc4b31452 0x12bc184838f03c6 0xdaa206c121064e 0x12bc1f5810b1692) (w 0x1e5c1c7802903a6 0x6b42a4854b15c2 0x1f5c3e883f90a5a 0xefc20687bb0fb6)) (q (w 0x12d425f84b30ac2 0x2a1c4bd89e10976 0x74e3c587330f12 0x256c3fb8beb11c5) (w 0x74c49d81b10352 0x9c25984bf03ce 0x204c1e288dc83a7 0x12bc0f3c10b025a))) (q (q (w 0x27843998549071e 0x23dc296897b0f16 0x225447888f31272 0x74e01384b303a6) (w 0x1e143b584f906f5 0x110425b84bd129a 0x1edc3ff87dd08da 0x68c0ce81a1095a)) (q (w 0x242c46384b3025a 0x153a1dfc78914b2 0x11b41c785e51392 0x303a1fcc4ad095e) (w 0xfe40858121078a 0x296439983bf1042 0x25ec3c4878b13c2 0x246c45188f90a5a))))))))) (q (q (q (q (q (q (q (q (w 0x12cc0e989151242 0x31943bb41d3804e 0x2ed44dc850c877f 0x2472206c15909e2) (w 0xc241c781e312c6 0x24f40908327095e 0x74c2598911122e 0x1145d84027804e)) (q (w 0x4f441681f301fa 0x42c097812715c6 0x2cbc2a583f90052 0x1dcc34389310eba) (w 0x158417886150efa 0x5b2090c82b111a 0x271429487090bf2 0x44406441d3979e))) (q (q (w 0x22442198139021a 0x19b4647828903a6 0x484186831b18ca 0x22642b08b6d04d2) (w 0x20ac4468897111e 0x32644e88a10a5a 0xd5c090c5a70c75 0x71a09cc66d14ee)) (q (w 0x4bc09384a5132e 0x22c6018a6a8973 0x78c5d4459b8866 0x224425c83090f16) (w 0x323c14488930b36 0x148c55d81390642 0x1e8c29680c90a4e 0x22743e288090fd2)))) (q (q (q (w 0x69444c88a1111e 0x2db40db81b5035e 0x78c5b340c98ac2 0x4e66348d011636) (w 0x287c0f18ce50915 0x12e62b085491436 0x18ec1c7852316fd 0xa2433e85990972)) (q (w 0x4e41a98c8f18da 0x1d5c18685e718ca 0x21044b489e10e66 0x3244bd878b0c7e) (w 0x2db40d781a50ac2 0x19644ef86c88193 0x12545ce81c318d6 0x12b4222816d08f2))) (q (q (w 0x2a8c4e28b6d0a52 0x4e647e885b13e6 0x15ac21f803d0779 0xf3c274846f13da) (w 0x149c55d841f07ce 0x192437c83990272 0x1ec03e88e30c9a 0x278438e89f30316)) (q (w 0x42c086811111a6 0x2c043c6897b0f16 0x1f5440c8a2f0f5e 0x22dc47d88fd1226) (w 0x6bc0d280c91086 0x21401381b7036a 0x3260f18a5e807b 0x107c1c783df0a9e))))) (q (q (q (q (w 0x149c2618abb12e6 0x62c1fc807b0733 0x278452c87330216 0x1e243c58b0111b6) (w 0x14b40a8878d12f6 0x228c41087ff0f6e 0x232448a89211236 0x694042803d121a)) (q (w 0xf601381b7035e 0xef6199868d1021 0x4bc09383010dcd 0xe3c2cc872e887f) (w 0x10fc1e084af0c76 0x19b41ab8c65052a 0x2274450852d16da 0x10fc0e98c8e887f))) (q (q (w 0x2f3c4e28529084a 0x224a0e9c88f1132 0x74c21fc8910f3a 0x227440487e90f46) (w 0x9c0db81af034a 0x74e042803d0966 0x175c2118065050d 0x4bc093838f0dde)) (q (w 0x287c1fc81e3165e 0x305a2b5c81f0ce6 0xe3c50d84b903c6 0x122c03d810b095e) (w 0x25ec4f0856b1a8a 0x1e2c399878914b2 0xf5c6388b2e8973 0x204450f880f0666)))) (q (q (q (w 0x3e44c0456b9036 0x12441c7847b1436 0x122c08584ad095e 0x1c7439984b90ad6) (w 0x74c4bd878b13c2 0x6dc0d781a50ac2 0x21401e84b3004e 0x278445a813883a7)) (q (w 0x1e344bd810b11a6 0x206451787af1602 0x1ccc08583f88273 0x1e243c58b0114b2) (w 0x20843ff852d02a2 0x74c490891b1146 0x6bc0d280850272 0xf42598027036e))) (q (q (w 0x27cc1cc83f8807b 0x62c46b810b00f6 0x1fec55a8b2b15ee 0x24140d281af103a) (w 0x247448b852d113e 0x74e0d78b2a8273 0x278452c87330271 0x24444bd87890f16)) (q (w 0x9e0428027007a 0x25ec4f081e71341 0x740158027112a 0x21624b8808807b) (w 0x34bc4db855f176d 0x7422880e10d6a 0x4e60db81af034a 0xd2418c80ff0d39)))))) (q (q (q (q (q (w 0xfb42f785eb0572 0xa3c11b8c490b2e 0x1eec3cd8a1f0516 0x1f7c40f88011036) (w 0x4e45298d69170e 0x6bc0d2801d0b56 0x4e654381b7036a 0xc6640c8af70fed)) (q (w 0x4e44108af70ffd 0x1ae439980850632 0x1e2c085812f13c2 0x26844bd86a10f12) (w 0x6940db81af003a 0x4e64bb8808810b 0xf601e8085004d 0x323c042cb6d17fd))) (q (q (w 0xa7c14b8c9f0733 0x262a013c027007a 0x68c54f87ab011a 0x25c5a58276807b) (w 0x1a8435c803d1026 0xde46c0899d119a 0x740158895046e 0x9c00e802b11e6)) (q (w 0x1fa421f87a2807b 0xfe644f889d1012 0x9ca01fc9db007d 0x278435c818b0dfa) (w 0x8dc01f897b0d42 0x1ec201fc01d14a6 0x235440d87f916ae 0xde44ce83f9007e)))) (q (q (q (w 0x6940db81af004e 0x2db466f403d807a 0xf6013803d06f2 0x183c27485db1625) (w 0x1fc4186863702b2 0x6740d0817301ee 0x15dc2a0855f0346 0x1c74479823701c2)) (q (w 0x1e2c3ba88dd12f6 0xac44a88f911ee 0xfe013803d003a 0x204c57d8ba51199) (w 0x1a8422781e7007e 0xac1bc889511ba 0xfe013803d003a 0x2a1207bc97d0271))) (q (q (w 0xa2c15c8a870bde 0x2c4c3c48429051e 0x56442686a117a2 0x2004407879b1022) (w 0x351411b87df103e 0x206a0b9c0f70b56 0x3dc31381731a8a 0x6940d781b716c2)) (q (w 0xf400e8379007e 0x202c39d403f804e 0x2d418581a501f2 0xc9c0668419024e) (w 0x31a4438803103a2 0x281c2ae8c67050a 0xa7c1008c8f17fe 0x36041bc8541007e))))) (q (q (q (q (w 0x9e013803d01c2 0xf618580f91739 0x232a01fc42f0cc5 0x179207bc8911a2a) (w 0xe320b9c1bf0382 0xfec55c41bf8f2a 0x20c420e83810712 0xe1c22381be83cf)) (q (w 0xb94171863a8713 0x65439f43f9859a 0x10fe56c87a88853 0x125e40d850d101d) (w 0x141440885111195 0x14161bc855c8973 0x1446471850f1031 0x15ae40b850f11c1))) (q (q (w 0x20fa2cdc00717c9 0x172c25c4659800e 0x166c0d284b88ce7 0x20e233ec12f00c6) (w 0x207234ec6ef0a1e 0x10a364c8e70a1e 0x218444987a90d1a 0x2012021c50f11ca)) (q (w 0x1eea373c8610a1e 0x3a377c7cd0a1e 0x131a37ecac313be 0x206c4048cf70666) (w 0x1b9c36480431022 0x1cfe4e285288e77 0x143c40d475b80c6 0x323c007475d91ca)))) (q (q (q (w 0x201626587208f2b 0x2f3a41cc1e318cd 0x143c40f483f8992 0x5b43ad484d91d2) (w 0x107242ec063178e 0x2552430c37306ea 0xf418381e3061a 0x1584251847b01f2)) (q (w 0x3e603184c30966 0x265c25881270d39 0x4e245ac4b90cfa 0xd8c14186e7046e) (w 0x106c2cb863b045a 0x12e40db83cf07f6 0xefa45bc063035e 0x27bc16480b3167a))) (q (q (w 0x345f443bf860e 0x22dc20f83bf0152 0x1dcc539830d036e 0x1cc4498844f150e) (w 0x255c59785e70e72 0x5b445a838f094a 0x15ac25c867d1576 0x3e403184c30966)) (q (w 0x1444426875d0a5a 0x4400a869c81f3 0x3e633e80f9002b 0x202433083331479) (w 0x152c02187391022 0x31a44bf81e3068e 0x1444426875d0a5a 0x1d042de40438dce))))))) (q (q (q (q (q (q (w 0x10a1dfc63d0b22 0xb341b083630506 0x1b240318c6b035e 0x1941df85990c76) (w 0x10942b083cf00be 0x1d74296844508a6 0x12a424a8511109a 0x18c25c852902da)) (q (w 0x49c34e856b002a 0x1b2407c84af0cfa 0x28e462481388087 0x16f45e487530d2a) (w 0x1cec1a3863b0b32 0x1b9c3ae86c90c7a 0x2c3c211807b035e 0x49c24a869d0086))) (q (q (w 0x10942b084af0952 0x12e4294816d08a6 0x3e42b5867d002a 0x1d7429680630d92) (w 0x3a021c511109a 0x7dc12b830705ce 0xf434e83f90c76 0x11e42538495006e)) (q (w 0x1ea201bc56b0cfa 0xa440778cf7078a 0x7dc1208794807b 0xf45de8c670506) (w 0x12b408581270d3a 0x1d4c2e28289006e 0x1ce44988599089e 0xe3c20c8b2f0e5e)))) (q (q (q (w 0x18f43ae852d0086 0x10942888561109a 0x12e4294816d08a6 0x3e42b5867d002a) (w 0x15ac4e280630d92 0x5403184b9107e 0x132c42e40378cfa 0x20fc00a80371432)) (q (w 0x19f403184b90ad6 0x13240df40378b96 0x1144265803d8986 0x10c5e7875a8087) (w 0x15ac01b806308a2 0x173a07cc67d002a 0x1d6a0dfc5410a86 0x18c22881bf0086))) (q (q (w 0x3314031812d1546 0x172c25c803701f2 0x3e668b8118806f 0x2f843f281c915f9) (w 0x69431341198742 0x2bf41008d710196 0x132c264837912da 0x10841ba805f0232)) (q (w 0x18c56989bf0742 0x19cc01b85470cfa 0x18c22884b88393 0x35bc31142578392) (w 0x36141bc8b47133a 0xe8400a8abb095e 0xdc2a3867d15a6 0x72425c844504ae))))) (q (q (q (q (w 0x4c201bc5cb00c6 0x44c3ef41c9836a 0xfec1e885d284af 0x26fc57e8d0f105e) (w 0x201c287887a859b 0x143c40442e7806e 0x6d437743bf9126 0x114e1738063062e)) (q (w 0x188c01981410261 0x36145f08afd095e 0x132c25c80370742 0xb344ce450f80c6) (w 0xdcc0f342cd86f2 0x19da2dec0630086 0xa6437c801305a2 0x17141d68395052a))) (q (q (w 0x167411682810512 0x16442cb869d0a76 0x10841e783df015e 0xe3c3738831083a) (w 0x2a640f181ed03e2 0x1d5c494854b165e 0x1dcc3bc89311472 0x16f43648a730ac2)) (q (w 0x114c16685110a5a 0x18f429484b30986 0x1024426856b006e 0x1d7403182e70972) (w 0x2c00a40139432 0x18c5918012802b 0x1d4c54d86e68027 0x29fc49881e303da)))) (q (q (q (w 0x18f41c78419165e 0x1b242b0842505ce 0xde25c806308a2 0x42c2368a4305f5) (w 0xafc01b84af0952 0x2aec22982e7077e 0x18c2b58015088a 0x21343ae852d0972)) (q (w 0x28641bc899d0a22 0x12e4031801308a2 0xdc287885c806f 0x114422584451576) (w 0x15ac25c83790026 0xdda009c01500c6 0xccc40840378996 0x271427e8bd4859b))) (q (q (w 0x15ac00a89c485cf 0x12e45eb801300c6 0x69400980630a4a 0x2a640e7401380c6) (w 0x18e07f813c802b 0x3fe48288c10719 0x12ba1dfc0131291 0x1ea2018c031005a)) (q (w 0x4c68a878f0116 0x220408987d288a7 0x4c22980f68973 0x4c0b184e481ef) (w 0x143e009897a88a7 0x9a288c1ad0f45 0x7b454640278026 0xffc201456b8026)))))) (q (q (q (q (q (w 0x100e390865c87ff 0x239a2dec0130f09 0x25422e5c8cb085e 0x2e9440946278026) (w 0x303c4a8463d91ba 0x2e6a32ec01311ba 0x19ce29f81d90a82 0x622150c2a10509)) (q (w 0x1c6a33ec01313aa 0x10bc40e469d8702 0x26f41a246c9901e 0x236c32088d68dcf) (w 0x246c32089168ddf 0x23ac32088e68e37 0x233432188da8e5f 0xf643218cc28e77))) (q (q (w 0x2084320881c8e83 0x299432188f28eb7 0x1d76009801d046e 0x1de6475864311b9) (w 0x1e1648a86411221 0x181e304860714a1 0x19723cac3330681 0x197647588dd0c86)) (q (w 0x1e4a28ec0130a39 0x54c492484d8346 0x1f743ff88211116 0x1e743d1485d8026) (w 0x22743f4889f1012 0x7b43d048b59122 0x4c4ed48b78f5e 0x24a60098d62924f)))) (q (q (q (w 0x1572255c46d0955 0x20421d3c3a70406 0x7b44434931833a 0x4c3c549399222) (w 0x250e0098ade8f17 0x204a4a4cb6f1035 0x23cc47a87ab0f3a 0x6224a7c8dd0fe2)) (q (w 0x4c0c641898026 0x14860098520831b 0x61a0c5c0130315 0x4c4c141878026) (w 0x139e00984e692a3 0x138a272c01309c9 0x4c28f44e38026 0x146e009851a8a3f))) (q (q (w 0x1042274c01309d1 0x4c20944118026 0x103e009840e8827 0x1e3a20ac0130829) (w 0x4c50b478f8026 0x255e0098a2492ab 0x27024afc01315ed 0x4c35049738026)) (q (w 0x1e2600987888d43 0x2a5231fc0130c7d 0x4c58949778026 0x25f60098b0092f7) (w 0x2e8a4c0c01315b5 0x4c00e49838026 0x254e0098952803b 0x1e024c6c01314c1))))) (q (q (q (q (w 0x4c38647818026 0x258e00989628e1b 0x25a24cbc0131765 0x4c49249698026) (w 0x26860098a44924b 0x20924d7c0131365 0x4c56248258026 0x7be00981ee9367)) (q (w 0x2a22356c0130d59 0x4c36a49b98026 0x63e009818e8dab 0x1dfa4e0c01317d5) (w 0x4c4ee477f8026 0x9b6009826c9393 0x208a4edc0131a39 0x4c6ad48238026))) (q (q (w 0x277e0098ae693bb 0xe924f7c0131621 0x4c01543a58026 0x210600988408057) (w 0x193a306c0130c19 0x4c3d2464f8026 0x122e009848a8f4b 0x2932114c0130451)) (q (w 0x4c19e4a178026 0x28660098baa867b 0x3452146c0130519 0x4c6044a1f8026) (w 0x4e0098318944b 0x247218ccd1b0a1d 0x271251cc645038a 0x207a51ec909118a)))) (q (q (q (w 0x28f45914a43834a 0x2ba454b4a3d88a2 0x28f426b8a4b0afe 0x89458d4a3d88a2) (w 0x97c30f86250bea 0x135c1be8a4b0afe 0x271459142259212 0x2314484822506fb)) (q (w 0x234141801c844b 0xcbc5a2457f80f6 0x23146678622948b 0x28f42e8836109aa) (w 0x291458d868904c6 0x89456684d51876 0x2c6c15288c51212 0x2b3426a8c3b148a))) (q (q (w 0x98e4628909044a 0x12bc23c8c2f0261 0x244c0f6801d167e 0xe3c44484d5118a) (w 0x104c0f1838f1356 0x1a544da89ad05fa 0x207c089818d0d26 0x2e6418681a51112)) (q (w 0x291458d82a506ce 0x6d43ed845d1876 0x23144848acd09aa 0x98c51e88d9084a) (w 0x22c5214263844a 0x89423187b504c6 0x72112ca3d11b2 0x26cc4394263853e)))))))) (q (q (q (q (q (q (w 0x227458687e88d13 0x188a4d5c8931122 0xbc10649b38996 0x319c05a8284805f) (w 0xcbc5ff4a3d841a 0x26942944a45866a 0x6241e28afe934b 0x2936045818c9497)) (q (w 0x1962530cb5f0d21 0xc408c4659805a 0x29c60f189568063 0x1bd23aac7550825) (w 0x26ba25bc4b7097a 0x188a539c3d7046e 0x33c253fc32318be 0xfd42e14a898592))) (q (q (w 0x10d439187530a3e 0x10d604b841287eb 0x109e21384ef0a3d 0x161a546c065154d) (w 0x5440c541918322 0x2a6e0868654952b 0x22454fcc8b0319 0x123406a86ea9573)) (q (w 0x123610e857081ab 0x61c2b8c44f0d41 0x2b2e11a82fc958b 0x9d256ccb43004d) (w 0x3402d4adb846a 0x2b7e11b897a80b7 0x2482497c291125d 0x104251cc6431472)))) (q (q (q (w 0xff421147718ee2 0x2b8608480fa87fb 0x208221ac38f0869 0x1c6427448039006) (w 0x2b9e13a801c8e33 0x2ba6385844f0315 0x1eac47985731025 0x2bde13d850495d7)) (q (w 0x246c49085d91229 0x21841ce88308bb3 0x24561598344873b 0x8260f682bf0411) (w 0x94e129824f0685 0x2bee2ae838f0829 0x27124d7c08d135d 0x2d445bf4aff86ee))) (q (q (w 0x2d32586c9c51603 0x1042504c4111412 0x17cc1534ae995d2 0x2612153c5a306ba) (w 0x104238cc1630e32 0x13ac4d68529084a 0xf5c0c589290d2a 0x259407a81969623)) (q (w 0x48c0068007016e 0x1464603801c816f 0x2240c54123861a 0x259e4b3881892cb) (w 0x224a4dec9bd0685 0x18fa589c48b1496 0x319c05a4b258eae 0x2492595ca2d03ee))))) (q (q (q (q (w 0x11542e94b3d82a6 0x1b16362863e88ab 0x2074408840d1035 0x1f7c40788091026) (w 0x2d163a2863e9687 0xbe141802f0501 0x25f25a4c4410a3d 0x13c42734b4b82a6)) (q (w 0x13ec2bb8c1496a3 0x1d441424b57938a 0x143a5afc0b117e2 0xf442104b619362) (w 0x1b161eb86c496df 0x28c2196c32d13ed 0x35043f34b89835e 0x6dc0d788070f42))) (q (q (w 0x1343754b8b834a 0x1c3459b80dd08fe 0x62c00f871d13b6 0x5444be850f13c2) (w 0xece2de86270766 0x2d42504c08b1411 0x10f44f64b5182b2 0xe6c4e24b95886e)) (q (w 0x219a1cdc9051182 0x1984543859104a6 0x1d242a787390e62 0x297c324852d03c6) (w 0x1bdc069891d113e 0xe8c48883df122e 0x14a455a83a11576 0x10841e7838f0736)))) (q (q (q (w 0x20c43688d7083e 0x1ecc044807d0116 0x69440e81b7035e 0x2414460884b117e) (w 0x139a1cdc07b084a 0xf7e27588e71a22 0xc5c4ef82bf113d 0x29441198d488e63)) (q (w 0x4041db80bf1a4e 0x2b8c09e813f07ce 0x212c45f84b31576 0x2fe48288c11206) (w 0x13ec4e28bcd11ad 0x241446085291622 0x18c05f410191ce 0x2842a540638966))) (q (q (w 0xc3430086090bc2 0x245c296810100c6 0x1ccc44f8ab511ce 0x1a4c34a8a590d06) (w 0x221c212818d0d22 0x1fec48f891d0e62 0x3492031c39b103a 0xc841928a770242)) (q (w 0x17fc2a540a186c2 0xc2415981e30bc2 0x296439980a1060e 0x1a4434985231576) (w 0x245c412852d0202 0x18c085889f156a 0x24144608731110e 0x247448f87d9103a)))))) (q (q (q (q (q (w 0x6bc0da81b70f66 0x18e212839b034a 0x3e446b838f0375 0xde44738101133a) (w 0x244440e8ab5122e 0x6941cd842500c6 0x2c8a031c8f5035e 0xd9a05fc42507be)) (q (w 0x6bc05f41019a76 0x62c3488a0100c6 0x23d40d2881d0736 0x6bc0d2881d1a22) (w 0x69455a40bf91ea 0x34b20ddc8f5035e 0x13ac3fd88e715e2 0x17f42c28bc111ae))) (q (q (w 0x18ac30f43df879e 0x16142bd83de8b0b 0x1a4450080bf035e 0x20741cd81bb0316) (w 0x135c2128529034a 0xdf205fc8f500c6 0x18c21289051182 0x139205fc0bf11ea)) (q (w 0xfb42f741bb9386 0x49c09786f686fb 0x2aec1f386068737 0x11b41cd84a9008a) (w 0x6bc2ef87d90ff6 0x247c51885ff036a 0x153c2af838f175e 0x296434187330a96)))) (q (q (q (w 0x6243d986910d26 0x31946928c8f053a 0x212c45f810b0602 0x78c48288c11206) (w 0xc0644f816303ee 0xe3c505841711ad 0x1c243d9847b0962 0x1bdc0db827b18da)) (q (w 0xb241a98c8f05ca 0x24141838c651a4a 0x227c0b181ff03ee 0x245c29688e70602) (w 0x2fc5188911123a 0x18ea0ffc91f0c86 0xa0c4e282c984b2 0x209403d899b0782))) (q (q (w 0x282c39c88d7089e 0x14b448288c10a9e 0x58c48b8911123a 0x2821efc89f11ce) (w 0x23042578abb0e2e 0x1ecc1ef838f120a 0xd5c14a81af036e 0x2fc0ff83211a4a)) (q (w 0x78c48f8a310c86 0x14b4473830103ee 0x286488891d122e 0xc1c63282e51a49) (w 0xc0405083291952 0x7dc488891d0a5a 0x3492050c91711ce 0xca46548c650bea))))) (q (q (w 0x2860fb80a1004e 0xa0a0ffcb450b2d 0x2e5c55385cd00ca 0xc06052812d1456) (w 0x1a5a1efcb1d0d41 0x25ea20bc1d50b46 0x42c4b844d7857e 0x153e0898a1e89cb)) (q (w 0x353a2c2c0890749 0x23022efc3250642 0x20f40158645038a 0x19144094037806e) (w 0x288447845ff903a 0x5b40828bc68c03 0x181e27e83e2820b 0x304ca3b11c9)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,86446682316374402262327318),(10,67133275189388981916361330632406958114),(11,810742502202146832),(14,1425454),(19,16644497536),(21,100613904670767),(23,8486322025807343861928),(24,8523368653385798639754),(26,14497235079),(27,75262827325438418270339119),(30,614091105752709616088798331074),(31,100949475383920686996774982),(33,72846267160999738832707778),(42,126033247002113479417102347),(43,584376614251204040031361687691),(45,873795096478441611),(49,9150665995396523491409),(52,16616688715103144019930474951534026758),(56,8855504605810728960144),(58,1103508916796039375),(60,4787153802823830214726680507973770),(66,8412539555311223431340),(67,82209907568657337390530567),(76,1582191371073917348503010435743750),(78,1040445877024596103),(80,72544035503406607160442911),(91,69520835510653945872801936),(92,711622073679855645),(95,1080934836585889873),(100,96216798019623),(104,1000289707918863523600560095266),(106,16617236399593237087901235419493253126),(111,282270278373146871828672757766),(112,1974504),(113,132506722099345),(114,127242468005662085500534803),(117,8412692695292820635790),(119,1080943079298834479),(123,7600707147087380471830),(124,9150666051479267909830),(127,1080980472493310064),(128,8855283933277748314256),(130,616566683599825472980766023874),(140,8523368653385798598790),(142,31887917817883),(143,34231556134541941606236694553509888134),(144,1098999269116313773),(145,251837033897079331811819407127686217687095),(153,85765799534619),(154,114363102224523),(156,10552249264674559180847),(162,32644945066125572801159182),(178,1825580289944514897476308764278790),(180,6715331001493094449206),(181,10604478619),(182,8412728724089973891266),(185,203417369329699),(190,15975362285431414972430),(192,10589259793079600496666),(195,1288046537603203086),(196,157232243359766),(197,157232243359758),(198,157232243326990),(199,18136064199188363872485390),(200,1080992019109970070),(207,13761568335255637671942),(221,12766119758996068589594),(223,16175112400),(225,873790146729820294),(226,2040049),(227,7158165463545855164550),(228,8301854575173032886406),(231,14905419600110310195234),(232,873793445264703622),(233,1288161449923706959),(240,107214464712872),(243,9150670554527931424966),(247,10551803352778528759833),(249,10846928735012546469894),(250,10847144907794660253702),(255,576519582752784426),(259,1040438728521531560),(260,2353044271366085089298874074783786),(261,1035923583082487942),(262,1035927981128999046),(263,1035927981531652230),(272,75264672256571311836741776),(274,136905372737650),(276,1288108661419532310),(282,247607957310063223079140941863),(284,2170465435547780508135207559380998),(286,163425616307353245215308726278),(287,10994736874783114616842),(289,11678351531),(290,11544125578),(291,27505239328232134907518990),(297,1414190210337841178),(299,5829873719072537124887),(302,8486331036855090684078),(304,123155772055610),(305,16174686254),(306,1414234198319259698),(310,3288653839),(326,4722911480553876881456),(331,1117025214175502509),(333,824254950418817166),(336,1085463728604979342),(339,75264524502480783842451601),(354,11289920813158069854226),(355,11289920815357093109778),(356,1098999267975340203),(357,12215287987),(358,711654506991173659),(359,12215279762),(367,1059711736720071219680811130905),(368,132503299317935),(371,8412728729037709107394),(384,596756922740496699993739157643),(396,576510782163099662),(399,297135834677144667480610062360),(405,1121523315976560841),(406,1085470876437438617),(408,136903694655641),(409,711654509138894875),(414,10552465438549674811414),(426,101166815223965),(430,9003074067446503940253),(436,8892141388229699272872),(437,30226244894692669781499910),(443,1769667),(444,227),(445,14794739153262386675778),(446,33853944677216247882252322),(452,614091105752709606192388309186),(458,1468216364308684806),(459,8892398121999117525186),(460,1026921332167008428),(461,1080964526017429616),(462,69823878811473872548389068),(466,1771099123350428139534),(467,127008761045127),(468,8486430116596984217750),(473,21269676413707195406322908919482277917),(478,86871888060443),(479,3383424),(480,136355884990614),(482,1288079525166702614),(483,136903225057464),(486,9150593986187239162008),(488,100067437764751),(489,8486331036855224877224),(492,1008905284121591904),(494,262473514573395310948597170186),(495,576490992228941846),(496,130305953980587),(497,13691871370),(498,13826089098),(501,1630361895557636173),(506,15200693639617891115056),(508,129757137494162),(510,113812742193290),(511,132505983885488),(513,9187577558973267247304),(518,34156102444244244965580829),(519,1504246261309063238),(520,1504246261309063182),(521,1504246261309030414),(522,1504245711217672206),(523,1117025214175510701),(531,12987084341976249262157),(532,7158160955549053804682),(538,12323321301549594304543),(540,122407908650548009959440401),(543,927820694585819217),(545,810742502202245148),(548,8412670175645416308881),(550,9187582063123053093072),(551,3547423),(553,12765561280206010277919),(554,1085497266461343889),(556,8412728724089973784721),(557,10552226713686711427089),(560,11585037196439035723823),(562,8855139796093801996316),(565,8523413684433464967302),(570,1522266157712302098),(571,34458075586179676921987090),(573,14228807826),(579,931043344366741608341088698420),(581,1288115259294605334),(582,297137347494716231541116469282),(584,8855450582408893153424),(587,104579684166843116713918490),(588,9150512881256066572303),(591,2744631),(597,118757322809415),(603,123314123386405014953541657),(604,1031424380426772503),(611,32340979549718945017839630),(616,716150961873731630),(619,4722884429266077171738),(623,61479228978961233119319965065135325250),(625,1558296054712647754),(626,1040456872140849175),(627,1558296054712582170),(628,1558295504352788506),(635,123314123386407213708361757),(642,15503769766),(643,12765583798204147130397),(644,1585333595798102089),(645,10551974491763392094230),(646,12765628834750780792858),(647,3506304),(648,10536566800),(652,163354646046384696539016463816118745096239),(653,1585320401323098192),(654,1585337444088905816),(655,1585337444088905808),(656,1585337444088873040),(663,549957784193497929607120731413282958934050),(664,194621209362531),(665,15906513073),(666,10551947470166701629457),(679,4722776342875020189721),(680,72846377854976078946623630),(684,14497251399),(685,8458049558437021455910275148619795),(691,2454431560583041301546289728946210),(693,4722830383870988599310),(695,5570617367),(696,2351232),(697,32342123247851515010080785),(698,792729753228730503),(703,792726998207307791),(704,1035891143395270746),(705,72846377841457033391915177),(706,1771099123350428139537),(707,1080992019110232232),(708,1117020816129196200),(709,1117024664621220008),(717,13892763783),(719,1639371844329504812),(722,96768768704678),(724,131957301805228),(727,12617973809),(734,70375254491216),(741,1080977166776877137),(747,932341339932188702),(748,13356559728525194395722),(751,101717107900506),(759,33853944681719847509622818),(760,1675405039931916340),(765,136355885252788),(767,1080987066475487262),(768,1035951067315855456),(769,123709823779017),(771,123709890846858),(772,13651113095330674720818),(774,264946674421302464850604245006),(787,70375254491224),(794,136904701575337),(795,1008919573410086987),(798,86446460955412530855370799),(799,3473536),(803,1819525176011653216),(804,14351864145614343323654),(805,2941243),(806,14499438098204019736582),(807,1734183115005848895502),(808,128451098641342737766514699),(809,14942159955973048975366),(810,15089733908562725388294),(811,15089887040847405711394),(812,1171591),(813,11142189231282564939793),(814,1117015863091495002),(815,5030394144708060616257149094674463),(816,3547451),(817,12322906976431257542726),(818,2914801762269296582678),(819,129660319644891343849947155),(820,94907466065813662272405530),(821,9924645567924050935814),(822,98967590600762),(823,3481873),(824,3514641),(825,127008962429102),(826,14315123789751604543522),(827,14499591230488700059682),(828,14647165183078376472610),(830,2066283055127776673814),(833,3449113),(834,3514649),(835,3547417),(836,569507430025923145685354807343),(837,3416349),(838,85765866643483),(839,3383583),(843,9150670557827942449320),(844,11142297321521979711530),(845,14794739135668052885538),(846,123160135016604),(847,247605539200129040543652315146),(848,3539072),(849,1801510777502171232),(850,8412539553661888675987),(851,3186983),(854,26254585619179429304010524314178920473),(858,62871780463815627174445190),(860,3547439),(862,3186995),(864,3187043),(865,3187015),(866,4722852930459380867114),(867,96768767647783),(868,8855364983771751915550),(871,3547447),(873,3023163),(874,4722848401019082522671),(878,13872496542762679066649),(883,1292565532004139034),(884,14647165200672710262850),(885,2028448957264014187361744988487686),(886,14942313105852063088706),(887,1117024662808698958),(888,1035908187906162790),(889,80273610948722),(890,15052993570294320398402),(893,118761350357193),(894,8412526041763025109131),(895,111834825621627466419028018),(896,3023183),(898,91582920061873432041963546),(899,1117024664621359281),(902,12765561280206010277917),(903,2028404386284037923462673126735878),(904,3187027),(908,3357676757270472679438),(909,136355549028458),(910,3514715),(912,16711983320),(914,3514721),(915,80273610948714),(917,3394610777814538117142),(918,122406174417886809864421391),(919,136355549028442),(921,3449191),(922,8412728729038245978306),(923,91282385702865980080119822),(925,1117015866715676750),(926,8486511180284925698087),(927,8412728726288929980610),(928,9150593965844059193473),(929,2973999),(930,3481963),(934,576504186167091222),(935,136903694680245),(936,136355079839911),(938,12323397862743259406350),(939,3481969),(940,114363102478407),(941,1117024659587473438),(942,9150593962542637735979),(943,136904768463032),(944,3449203),(952,1562793056464879630),(954,3449209),(955,1026919683100868776),(956,136354475286618),(959,576487143736950822),(960,4722780864068108902429),(961,4722848418613416312911),(962,1117024664419311718),(963,1080992019110232231),(964,3408000),(965,3440768),(966,576504185093308433),(967,70370824732686),(968,14497234967),(969,1080977169931051089),(970,94906506713487256108621874),(974,34156102417216046910119953),(978,12322861933837510909966),(991,810742502202212376),(1009,72846340947976033670922434),(1010,972886384183664778),(1025,1085462078800461854),(1026,16711983329),(1029,1008923428546789520),(1041,576493741612023834),(1042,1288115259294605326),(1044,819735405792378934),(1046,80273610948666),(1047,127007553347788),(1048,114363102494918),(1050,3039519),(1052,96768768434215),(1054,1008886590141939808),(1055,15101190345),(1056,4722911480553876947000),(1058,136904768422069),(1060,936862535503962251),(1062,1080977170937684049),(1064,8264965589525796675728),(1066,702640713217318928),(1068,1067478468093370536),(1069,1026934524561440903),(1070,708176662587380121594640662619),(1071,123615100291544634567647238),(1072,13960339651),(1074,122407096840658888262115334),(1076,819754099772031030),(1077,55011991501149145550733358),(1080,132505111232685),(1112,1080964528030990480),(1113,10470252679),(1114,72543149947090631513563194),(1115,8486322008206566809616),(1116,11811659833),(1118,10847144907794660253719),(1162,1414228693244788762),(1169,8264925050529462878257),(1170,1288059732078313497),(1171,2482304),(1172,32342160285471891861487630),(1173,1026942225639678146),(1174,132502963167313),(1175,11142342353119804121105),(1176,10536828958),(1177,74962256293718159898493070),(1178,2941231),(1179,9150620988535831134255),(1180,8855473083357954695207),(1181,9150621011629736509529),(1182,9150666047626010296409),(1183,6420237140058287759494),(1184,1008859099196284955),(1185,576511335945879578),(1186,38689205292379182997913622),(1187,8855085706165807865899),(1188,86866720808990),(1189,3088695),(1190,112443752355270242096283730),(1191,72543814029877285057462351),(1192,1585329197751664657),(1193,70375254458448),(1194,594273484366368259789723713550),(1195,1771099121151404851214),(1196,2892091),(1197,8855473062466563088465),(1198,8855148803293056737310),(1199,1288061931101593622),(1200,3481959),(1201,4722884455657577693222),(1202,1288055334031802385),(1203,8486213921819200970767),(1204,544999334170386520),(1205,100059182391339),(1206,74962256293719262832951494),(1207,8412728726838417211446),(1208,1040456872140914830),(1209,576491542320398358),(1210,18136064262251954405949466),(1211,100957333674368742474727496),(1212,1080949679992873053),(1213,576493191252230170),(1214,70370824765462),(1215,8486349051803691532462),(1216,12322888955985366491143),(1217,100953275647418391828496463),(1218,1288079525166702606),(1219,8855198355534348337206),(1220,1040445877024710791),(1221,11142315338119512449038),(1222,11437765008663691845682),(1223,932354533937168400),(1224,113812808974426),(1225,100615985512590),(1226,1914089222441812010),(1227,576524531696156754),(1228,136905573990589),(1230,1117024664487215311),(1231,29922832695026112912244742),(1232,100952906816085069752877070),(1233,10551974489564368805902),(1234,9187491977384731058360),(1235,1044962122311065775),(1236,16712007833),(1237,7600761170491632508942),(1238,3481935),(1239,24181431311148993462222865),(1240,3514703),(1241,136905574064312),(1242,3449143),(1243,10552249264674559639599),(1244,66526963761232),(1245,3416379),(1246,1292566082363932698),(1247,127007553347786),(1248,576514084724932637),(1250,1026944424931295426),(1251,9150620988537844391975),(1252,4722830383871055749134),(1253,3481903),(1254,67705712620638843091812430),(1255,8264857495984155508782),(1256,932341891634380939),(1257,1035913683047768091),(1258,1292563883072208918),(1259,2547999),(1260,932332544376094859),(1261,576514084724908058),(1262,871584748658467005222938746972),(1263,2066283061724846432270),(1264,3514655),(1265,136905573728409),(1266,94904624852840169098043423),(1267,32340979549720044529565710),(1268,932341891634380959),(1269,117570471193471488694116358),(1270,14315123807345938333762),(1271,4722884429816101527578),(1272,788217356300238987),(1273,1597590),(1274,932341340804694166),(1275,132503769120943),(1276,15099969560),(1277,18136064257745605194104854),(1278,3383631),(1279,2892111),(1280,3416411),(1281,127007553347726),(1282,1085491220087185486),(1283,15503745190),(1284,2951834876848101343249),(1285,2951834874649078087697),(1286,8597191631535258517534),(1287,1117015863494451230),(1288,136354475286641),(1289,132505111470256),(1290,1117015865105063990),(1291,576527279736946744),(1292,576522881220673615),(1293,13208413754460270542886),(1294,711631969956159518),(1295,576510784042164246),(1297,1117019166458519654),(1298,1288072927291629590),(1299,1026942225169916054),(1300,9150593952648576835612),(1301,936862534161784971),(1302,100617059377294),(1303,1035914786183626779),(1304,136355549806721),(1305,16711983288),(1306,72543814295617704243101838),(1307,1080987070167130256),(1308,8657977441),(1309,13651113095330943262770),(1310,4665464295148688608783003817214086),(1311,1116994424628682904),(1312,132502963200105),(1313,15100428318),(1314,9187505471139035340972),(1315,14497112214),(1316,1035927975893524519),(1317,1288115261442088982),(1318,1288072926217814033),(1319,711647911263723535),(1321,927828394320977935),(1322,113643749955256794804297784),(1323,87421510336535),(1324,3416435),(1325,11142315338119445266446),(1326,9150593954294085918775),(1327,96218408665226),(1328,1292596872448065618),(1329,10067058759),(1330,136351119769643),(1331,127008760782983),(1332,1008859097048932395),(1333,111225898279992691517685777),(1334,13208332681418425950255),(1335,123151745146923),(1336,6161428719241707831310),(1337,264946674421302480245042307086),(1338,13651108582383788974135),(1339,136355885293748),(1340,15100362776),(1341,1080926589241925649),(1342,96218677321870),(1343,1121515066753458342),(1344,75264044963703209563013262),(1345,11585073225236054728730),(1346,109411771653779054783848495),(1347,3416427),(1348,101167352160403),(1349,132503769112745),(1350,1040445324852838539),(1351,1049435481946030249),(1352,11437499272096421175334),(1353,8855446057364291846193),(1354,1288061931101593614),(1355,1085491220020134095),(1356,13208413748962376736809),(1357,1012654900665982928595003195398),(1358,1396207697464320022),(1359,1771099123350428106766),(1360,1062970470956474549),(1361,123708951306390),(1362,927828395126538267),(1363,127007486197902),(1364,69519950035413761051132071),(1365,1026942225639629000),(1366,571997214079711165617330774162),(1367,936862535503962271),(1368,114363102478537),(1369,14496882823),(1370,1080950782457413659),(1371,1121523315976298665),(1372,1771099123350428106769),(1373,1026944424662892738),(1374,59485062437019639940388342522091995207),(1375,9187505493132019597506),(1376,128105722609833),(1377,1026919682966675598),(1378,576477796478664718),(1379,136903694680169),(1380,1085491219147604166),(1381,51509613241051774149857492653679403030),(1382,8892357587952331268290),(1383,136905573728361),(1384,13208377720165357658150),(1385,15369625702),(1386,136905573990569),(1387,6715398548333900587023),(1388,127557845835904),(1389,50180385245266858240042181398203031566),(1390,828762948898119827),(1391,4722848400468722704410),(1392,4300390825198883615787042833875091),(1394,1085497267669303441),(1395,1360182748199043086),(1396,2951834876848101343246),(1397,554644895482819829831525859375),(1398,132506990739625),(1399,12322934001327489499150),(1400,104576031414278396255133725),(1401,136904768684209),(1402,38689205310399632647012378),(1403,1040440377453437071),(1404,127007687565462),(1405,100953829351488370453856270),(1406,127008761307302),(1407,1026944424931426504),(1408,1085497267065618633),(1409,1292563883072307222),(1410,13577312604388730871887),(1411,7637830344111207612550),(1412,117570471175457090184601610),(1413,1035925232752582790),(1414,596758433971639284660931559618),(1415,932356186829086859),(1416,557138303620693416452764680206),(1417,157240632008726),(1418,8486322025257252274310),(1419,932356186828890247),(1420,115462614106247),(1421,98967590600818),(1423,8486475166888452751554),(1424,1121523865061089449),(1425,136904298954960),(1426,3022976),(1427,130307229155533),(1428,68917073743777711762563266),(1429,510086611035866179343070920838),(1430,289712427268365160154757873716),(1431,13208413754460270772294),(1432,1121523315976634537),(1433,75264487744095128357609640),(1434,1044962122311000233),(1435,12765561280205473407007),(1436,108203104088588605979025455),(1437,936862535235526815),(1438,10551947467966604615705),(1439,75264118786709951224545474),(1440,1612398074985767010),(1441,8855446074957417906206),(1443,127008090243279),(1444,12987084350772745043985),(1445,576510782163099670),(1446,1288072926217846801),(1447,1049465169229701254),(1448,12765583798203610259485),(1449,136905573990583),(1450,12616933425),(1451,72846304054487886520139952),(1452,53498915531039119662899217),(1453,1666466560019808338),(1454,112443752355270242096021554),(1455,74961997931187249117126794),(1456,2744448),(1457,1040428282691272873),(1458,8523413689381267292294),(1459,13208386729564038815782),(1460,1288079523287638030),(1461,14496194631),(1462,12282355881),(1463,7674777888649905578151),(1464,819750800968704143),(1465,1026942224498704541),(1466,103916198355110),(1467,132506990542993),(1468,911199133549168778855748345964),(1469,132506990485680),(1470,14228807831),(1471,14497251526),(1472,15503917257),(1473,128107601887433),(1474,111838108835827811588194388),(1475,11142617133720371707918),(1476,136355549257857),(1477,10552551020138882097206),(1478,9150666051479267508390),(1479,127008089751687),(1480,14496194583),(1481,960671695881713977011655163933),(1482,117269494288329120636485649),(1483,127558852821199),(1484,136901815623856),(1485,8560329705972183711912),(1487,127005875232903),(1488,136904701452438),(1490,10551947481162623344671),(1491,1121521666105114818),(1495,136904768413877),(1498,1585329197751697487),(1500,136904768684245),(1501,136904768684201),(1503,1630433364417462314),(1504,8855486620551492485288),(1505,97318524043280),(1507,1121528264047395029),(1509,9187582055974079889602),(1512,1950085030084952078),(1513,8892357580805304344770),(1515,13960339657),(1516,1026934526239301767),(1517,123155973406748),(1518,14564352146),(1519,1040450824826962066),(1520,127008090218643),(1523,873796744135131270),(1524,8486326528305781686406),(1526,1026940026213752974),(1527,15369437304),(1529,2089335797133173826439968242941962),(1531,96218408771726),(1532,68915929865480813361356946),(1533,11437526291494759424041),(1534,8707800051580771631158),(1535,8412526042313250930856),(1536,810742502202261534),(1538,7158151948349799022735),(1539,12416573609),(1542,9150287705671201398812),(1543,1116976276981891161),(1544,569515894351560052491110498438),(1546,72846340947976033335263408),(1548,1008892084679827514),(1549,136123913954124955811270482328714163101705),(1551,6288294709540321106910483858055195),(1552,9187519004479986278547),(1556,8486321992267675230262),(1557,7969939295830436675730),(1558,1040455770549117063),(1559,96768768532615),(1560,9187577558973266985127),(1563,16711876789),(1564,1896078671618916402),(1566,72846193360509896266252482),(1568,74055119180119577168830658),(1569,1121526065158389941),(1570,1117024664621359272),(1571,131957033476281),(1572,13355929156955920621615),(1573,503637843795665278203456558679590902759458),(1574,936862535503962257),(1575,136901480038566),(1576,1117024664621293736),(1577,5829855740962542395422),(1578,101167352037535),(1581,1080981022584717456),(1582,136903694672022),(1584,8597218685024296616130),(1586,12349464749),(1587,96768768655499),(1588,101167352152230),(1593,1085466478122352670),(1595,128104850071694),(1596,15100362782),(1597,1085495068646301872),(1598,4624946526731039330177480918401192),(1600,16711803081),(1601,131957301805227),(1602,716158112726368391),(1603,153825742750172195952898288667683769876514),(1604,128106460790951),(1606,12349513904),(1607,12282405040),(1608,8412539553112133042344),(1609,7600761199081552486428),(1610,130303940485286),(1611,103366375415984),(1613,833266548055834670),(1615,16175112368),(1616,82209907541635740163252238),(1617,8523413690482456576143),(1618,614091105974070521880817033383),(1619,101167351849095),(1620,75264635363083714307678375),(1621,75264487559447543635320999),(1622,75264635363083714307678358),(1623,86867861291024),(1624,711630868967972894),(1628,87420838871056),(1629,8265069165717538734161),(1633,1116991675178483832),(1635,13355924648408021327914),(1636,824254949747802251),(1641,8892272009660182266008),(1642,74961997935707891241967775),(1644,86871149625372),(1645,564562924235468658643852935302),(1646,91280688606981318882222094),(1647,74962256293718160435437736),(1648,1026919682631073959),(1649,8412526040113757872262),(1651,136901815558313),(1652,15571149007),(1655,1012654900665982928595003260938),(1656,101167352135827),(1657,127008156991639),(1659,8855148803289835233310),(1661,111831468007961276484829214),(1662,11437499272096421175318),(1663,118760544657551),(1664,98967590600810),(1665,70126220951324129169359015),(1666,927840490828922958),(1667,8486430115490425069607),(1669,8855256889684113629238),(1670,8486213872887242481694),(1671,8523422702080093708430),(1672,1080949679992332315),(1673,32342344752912628957028366),(1676,1693423836756484184),(1679,819705163584626715),(1680,136903694917816),(1681,1049439880529477801),(1682,1080962878159519856),(1684,11437733490063571353655),(1685,16174219370),(1686,8053981290),(1689,136352126795896),(1691,11142761204927982592014),(1692,131948911910955),(1693,1080963428250927248),(1694,927828388549615631),(1695,8855364976073895190575),(1701,16174743725),(1703,98967590600794),(1706,9150512885652569923662),(1707,136347495161883),(1708,1116976276981882938),(1710,136903694672053),(1712,927820694115704847),(1714,6789212565475876470904),(1720,1085494517749637296),(1727,927820695726727249),(1728,15503646889),(1730,134705678319823),(1732,127008090218646),(1735,8412544060560386654376)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2261234 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bde21085271469 0x188c384c49508f5 0x1354690471797ba 0x1e4c65d88f48e63) (w 0x1e4e1bc8afc8e73 0xaa433c97d1025 0xf646618c9b0c86 0x2ba2436c3250642)) (q (w 0x15c44c2499b87ae 0x288636a88f29387 0x119a51ac21f18d1 0x283c0154a5187fe) (w 0x288444a4ae39026 0x299432f4a218056 0xac32188a311d6 0x2bac46e465f803a))) (q (q (w 0xabc571865f112a 0x7464781c50512 0x1d743218894963b 0x71439d475d94ca) (w 0x218643088a68e77 0x12325a2c4330825 0x674459448d876a 0xb946328d649167)) (q (w 0xc241838cad03ee 0x2e7601383290bfa 0x2e8e013832918c9 0x203a5d4c0f71121) (w 0x325c14e8ba9025a 0x7dc6548d0505da 0x2e7408580270652 0x14142c342ed9746)))) (q (q (q (w 0x129431083cb0a0b 0xa645fc8a7f05ca 0x3c445383291466 0xd9a5d1c027189e) (w 0xca41768ba316ea 0x32a2176cb9d004e 0xca41b38b750c5a 0x2bf42c34b9d804e)) (q (w 0x29fc5d78ba38796 0xde4013832918d2 0x9ec2fa8ac29753 0xca45198ba91952) (w 0xbb45ce8299004e 0xdcc1ba842285db 0x108c1fb8420973b 0x18842a986f687ef))) (q (q (w 0x2ea6013832916a6 0xe3224dc49b1a1d 0x15ec2a983f700ea 0xa8c5d4849b15b2) (w 0x28cc12e821f19c6 0xc0c01980270652 0x69440e425d973a 0x1fec47a889f12be)) (q (w 0x7f41ab8ce28937 0x9741b380331466 0x30c256cc0270652 0xd9c56c8bab8c5a) (w 0x976013832904ba 0x88601382211751 0x2d4c31085531501 0x2a065ce83291466))))) (q (q (q (q (w 0x2a042fb84491405 0x2e7401383291466 0x9740eb820b0442 0x544433420b8066) (w 0x6dc65788950fe2 0x88605d81ad0346 0xc0c1948bab12fd 0x248c4ab881284bb)) (q (w 0x31045a3430391ea 0xc0c26589b3137e 0x654059801100be 0x78c08583291466) (w 0x97402fc07b0066 0x2e6212ec01d0056 0x49c41e40cb8196 0xcc00e802b036e))) (q (q (w 0x9c105825d0136 0xde01b8be6824f 0xb6078802d0136 0x31a201bc0f1006d) (w 0x343c2c3420b8652 0x2e9c3108381070e 0x82c0eb8a7f05ca 0xca451980370022)) (q (w 0x882016cc4f005a 0x31a201bc10b0056 0x9c1948b991a76 0x2dd400e8127006e) (w 0xde09380270652 0xdc01384cb18b9 0xd140ac88dc824f 0x8dc13886b11376)))) (q (q (q (w 0x88601587f111e6 0xc240f18923033a 0xca401b83070566 0x49c47a8895004e) (w 0x9760d1801d0056 0x112610f82a31ac9 0x11241b383471441 0xc1c15983090bfa)) (q (w 0x49c0138329006e 0xa241104449803a 0x6b422482e31732 0xc1c159830903c6) (w 0x22540138329006e 0x88600e802b024e 0x248c044892704e9 0x97440982210f56))) (q (q (w 0xc240f1812711ea 0xac0138329006e 0x8dc46a4037803a 0x203c5528a53074a) (w 0x2244093c1af034a 0xdc69f802b119a 0x23340db82ed003a 0xbb400e802b006e)) (q (w 0x12740738106806f 0x17d41a9874f05de 0xaa41518ce281cf 0xd5c6558ce28443) (w 0x6c4073822106ce 0x313c1838033035a 0x330a110c3291466 0x28c212ecd250c82)))))) (q (q (q (q (q (w 0xb418442ed836e 0x233404e84210aa6 0xdc17681b70652 0x191450188d6805b) (w 0x33c2c3801d005a 0x1d3c06583cb053a 0xca41718baf191e 0xb601b82ed0442)) (q (w 0x2761ab82a31731 0xca4519802d0eed 0xdc1768221013a 0x179c51d891c805b) (w 0xc244b889871862 0x62c4af807b0216 0x1b6c36b89e10ec2 0x2ad440e8341122e))) (q (q (w 0xbc446b889f0ff6 0x68c0d682b31466 0xaa41b383470442 0xdc1768329005a) (w 0x23dc30085e08197 0xc244b88c310bce 0x62c4af807b0216 0x1b6c36b89e10ec2)) (q (w 0x1fc465781510682 0x32c32288cd112a 0xb41548367068e 0xacc0db81ad0346) (w 0xbb41948a330442 0xd9a016c0370176 0xc2410f81fd1756 0x132c42840cb864a)))) (q (q (q (w 0xd9c59083590286 0xc94016821f0446 0xc940eb8c690196 0x74532892e8197) (w 0x299414885848287 0x20840a88b6d003a 0x1edc0d781a50ffe 0x7f651886411146)) (q (w 0x2ad454a81810749 0x1d6c04481af0ff6 0x1c6c00e8237034a 0x7f444f87b316da) (w 0xdc19280cb1462 0x2fcc3c240cb805a 0x240c1cd899d008a 0x24741bc82c3117e))) (q (q (w 0xb5415981e30616 0x272c1a1834504ee 0x2a5434886951376 0x60c0d787fb156a) (w 0x28c40448d39113e 0x7469287b30492 0x2e243ff41819162 0x22435b89e1152a)) (q (w 0x190445187b70286 0x306a0a1c01d0302 0x31c062854b042e 0xb0c2da85b30b5a) (w 0xd0c1a2859305aa 0x17b416f41818a5a 0xe4324806913da 0x176406380c507aa))))) (q (q (q (q (w 0x16b42b285630b6e 0x70c2a580d30b72 0xa0405480af03c6 0x319414a830d0506) (w 0x232446388531216 0x2be32089210a5a 0x4fc09d84890871 0x44401c831d018e)) (q (w 0x73c33b86490da2 0xf3c2ec413b8cea 0x10942d9838f083a 0xec2b280c70a92) (w 0x156c09d41fd8c82 0xb44647828903fa 0x8ec05782331986 0x1ccc3378181045a))) (q (q (w 0x27844dd8a870d06 0x261434886930d2a 0x231c429890b05e2 0x1904490852d02c6) (w 0x17943338764815f 0xb0c239810d01fa 0xd243ca413b82c6 0x60652c89bb16ba)) (q (w 0xf3c2d68b410845 0x1a4454385970b26 0x2b420fec6930e66 0x8cc143867503c6) (w 0x60415c81fd045a 0x190434886930e66 0xa0a0fec7690a5a 0xd9466183c10592)))) (q (q (q (w 0x19a10bcd330642 0x70c2d4840507f6 0xc2413c86a507f2 0x85c1b38c65060e) (w 0x42c551885b138a 0x4ec32481fd0916 0x2bc03d807d0106 0x6d429687dd0ffe)) (q (w 0x231c3db88c91242 0x2434699890b10a6 0x1cbc38d86411146 0x5ac1bc8cdf0f0a) (w 0x60c0a18a31035e 0x18ec1cd83c080cf 0xd5c14a8c9518ce 0xfec42440af83b6))) (q (q (w 0xfe41cd85330b52 0x323c54483050612 0x27140578d250642 0x241446080a1107e) (w 0x50c1bc8cdf00ce 0x6943ad40679462 0x1bbc51880670143 0x19e065802d006e)) (q (w 0x31945cc8b590039 0x2e8a057c32906ae 0x17d45d7874f1952 0x4ee1bc83291162) (w 0x1fec4dd81590cd1 0x2074138819d0d62 0x7414480af1a72 0xd5c63281e31732))))))) (q (q (q (q (q (q (w 0x239c09d8d2518d2 0x1ecc44f8329122e 0x19c065802d11ae 0x1074457892a815f) (w 0x185c31d8aab0a46 0xc1c4dd89148287 0x1fc402f86b102b2 0x8dc0ce83f704e2)) (q (w 0x23cc46e8aeb071a 0xca45198895115e 0x5b202fc1e3003a 0x17c0d28529160e) (w 0x50c5a9862b0be6 0x31a41028a330aa6 0xde419583291162 0x1c45cb8b990512))) (q (q (w 0x81467183571732 0x28cc63483d306f2 0x49a02fc3291162 0x17c44888cd1a7e) (w 0x19c065802d003a 0xde01b80af0c8a 0x32a41e584a50a09 0x17d45d7874f195a)) (q (w 0xca46328d0500bf 0x80409d8c68815f 0x2ccc6c741278652 0xdc63280af024e) (w 0xca451980cb005a 0x129435a402d80ce 0x29dc280863a806f 0x299c059406789b2)))) (q (q (q (w 0xd646c2863a815f 0x2e7449f82668197 0x32c5b9817f0016 0x168c20b8b7b00ce) (w 0xd640d4836710da 0x15040e2819d035a 0x197c1ec400b81c2 0x2c740058289054a)) (q (w 0x2b8c0d683591516 0x2e00e81c5033a 0x19e3d586430f6d 0x1612065c1c514c9) (w 0x1734210412782a2 0xc1407081950ea2 0x4ee1b381c5060e 0xd140a1c15911d5))) (q (q (w 0x1ac44dd813b0566 0x1edc0938a0f04e6 0x34cc1b38289055e 0x315209dc1c5004e) (w 0x3842e684210ea2 0x49c507813b00f6 0xd9c14482af0f6e 0x71401386431a66)) (q (w 0x75c69180e08277 0x1ffc065813b02d7 0x2c00e86431146 0x32e0e2886d004e) (w 0x315209dc16b0059 0x4a4642417f9616 0x173450140ad815a 0x5fc56e80e1139a))))) (q (q (q (q (w 0x1eac0938a0f015a 0xf646478289055e 0x32c44a87f10276 0x1d74005801d10da) (w 0x2b601681c5004e 0x99a02cc0591325 0x76c02b8059151a 0x334c03c81d503ba)) (q (w 0x21c41938455088e 0xa942d1841706ae 0x71400580ad1a96 0xf8c20f400b805a) (w 0x6dc0d286b480af 0x65405740598836 0xf0c2c4830b036e 0x338c02b80591592))) (q (q (w 0x16843bb8009001e 0x71463d85d30b46 0xc8422881bf06f2 0xda02bc365064a) (w 0x29dc1728307025e 0xd8c07085c90c76 0xe5c2e94037838a 0x6fc4e28a97006e)) (q (w 0x6940db805708a2 0x113c4128b86806f 0x2f5c01b40578d72 0xb4005845110c2) (w 0x30c03686ec8017 0x192430980390982 0x18ec2af80450bce 0x2814070847d00f2)))) (q (q (q (w 0xb0c2128acd08ae 0x229c46788d910e2 0x236c41988a511a2 0x6d43e587a7038a) (w 0xa2433786930eea 0x2a5434a89cb1a6e 0x22440d787ed101e 0x740db81a514a6)) (q (w 0x73c682830d0b46 0xb5454583670cea 0xa3c1a18c8f068e 0x8dc4f282890516) (w 0x20cc46788d51a6e 0x26ec55287a7005a 0x2a5434a89cb0d22 0x22440d787ed101e))) (q (q (w 0x740db81a514a6 0xaa01bc00b1196 0x2c01b88cd0e76 0x9a005c02d003a) (w 0xde016873b038a 0x2ffc5168ca71655 0x6dc0d28c65191e 0xb4005829f193e)) (q (w 0x299c05a4059806e 0xa146338379015b 0x105c65281b7034a 0xca41928bff0b46) (w 0x327c01b80590642 0xde016800b053e 0x8041bc8ca30509 0xc945ff841710e2)))))) (q (q (q (q (q (w 0xa7c64f83210652 0x2be6328c9080b3 0x16614f8059193e 0x1640eb81d50109) (w 0x2c01b829f193e 0x6b4080400b805a 0x1e1a016c32106a2 0x160c60a40378aa6)) (q (w 0x30e2a1885880b3 0x2d2202dc01100b5 0xca443640cb8c8a 0x4a61bb87e48203) (w 0xfd2097c4d51771 0xddc58f413b8c8a 0x70e1bb8c6082ff 0x1ab20fec1830679))) (q (q (w 0x190414642058306 0x39e19780e6842f 0x2cca110c6411081 0x191450c42678646) (w 0xa3e1bf8388851b 0x4a2164c0970039 0x299c1d080051a1e 0x204a16fcb6515fa)) (q (w 0xb8e04b8a4f036e 0xb962ca874304ed 0x9ca176c1590fe1 0x1fc404681590e0a) (w 0xa24157819d0f56 0x2c1908c8f163a 0xc2e00e88dd112a 0xc766a5816b07b1)))) (q (q (q (w 0xc8e199809715d1 0x151c0d181ad141a 0x21c420b84251016 0x168c31d85fb06ca) (w 0xc2c18e810106c2 0x2254070801d0eba 0x23cc31b8a3111ba 0x2c20480270c86)) (q (w 0x33421480b48203 0xa1463383c1074e 0xa5c2d182010c76 0x2141b0832590e2) (w 0x2db414f8c8f015e 0x23bc45783790202 0x10240138a310c86 0x33423340858016))) (q (q (w 0xffc5bd85d3050a 0x2c204829f194a 0x9c51880e10a82 0xc8c65740af8c5e) (w 0x119c1ae80bb0346 0x21c41ff8b7b084a 0xc2c18e83d906ca 0x2a2c057801d0eba)) (q (w 0x18dc317862b0c66 0x225446e88f3010a 0x2c20488f9115e 0x1ffa042c0271462) (w 0x2e945a88821033a 0x1c2c381844f1402 0x20841998928819b 0x1edc28b81a3035a))))) (q (q (q (q (w 0xf5c32187a50822 0x12640d188208203 0x10240668101012e 0x2ffa066c3d70c86) (w 0x2bc6998c8f064a 0x33400e8b6d053e 0x23ac69688a31192 0xde42a080850c86)) (q (w 0x9c5088a3101c2 0x26f2042c00b0812 0x228a057ca9502a2 0x2ad432087ff02a2) (w 0x19043d941018306 0xc6c309430b8f6e 0x5141a5877d0bde 0x23411b84c717a2))) (q (q (w 0x18ec00e82d10bce 0xa241b1829f18e6 0xe341f385a10ba6 0x32bc400880d102e) (w 0x16ac0da87bb0a26 0x206c1eb855f1042 0x204440481590016 0x149c25981af0fbe)) (q (w 0x2140d280e10796 0x331a0a2c0850986 0x2a1c1a284e90bba 0x1c2c38186611402) (w 0xf5c04682370822 0x319c05682848637 0x745b68ca50d2e 0x10942e385cd0636)))) (q (q (q (w 0x20240ac81450a52 0x3841bc881f1036 0x205c0db800b0812 0x1f7c2898caf1022) (w 0x2b604281a5035e 0x51614f82970731 0x2714291862f1601 0x69427d8817101a)) (q (w 0x1a5a056c085015a 0x13f427d862f00b2 0x1d6c013405996ae 0x2b604281a5015a) (w 0xa5e27a84f30dd9 0x3444031899b122d 0xc140858a7080c7 0xddc586431b860e))) (q (q (w 0xc6c1fc852309f6 0x150405680851512 0xd9c2e48289003a 0x15046a58d8f01c2) (w 0x101a18dca8b01c2 0xf9403b85270b42 0xccc5888abb00b2 0x34040f0800f0cda)) (q (w 0x69400584090bbe 0x2b404281b7035e 0xd9419080e10a82 0x113c085818c80b3) (w 0x1254209870b095a 0x281c2ae8acd071e 0x1d442544077884a 0x1e400680770e12)))))))) (q (q (q (q (q (q (q (w 0x149c29284570c76 0x1642d1841710e2 0x6bc005831b06ca 0xde40568085036e) (w 0x16654580e10a82 0x319c14286590169 0x16414f81450402 0x6dc0d2800b0812)) (q (w 0x1660708541010a 0xd84634816b19c1 0x150402c835306ae 0x18c397405981c2) (w 0x144c005864100b2 0x1660568085035e 0x1c6a031c5990b81 0x23ac005891f0f3a))) (q (q (w 0x1ffc05681b70f6e 0x1de04281af00b2 0x24a4504842d052d 0x191c48d815307ae) (w 0x1edc47580770b56 0x164463890b0ffe 0x6dc0d785130016 0x16601380ad010a)) (q (w 0x2ffc1428201082d 0xc2c14f8a2d191e 0x22c3cf87ad004e 0x2b402c807b012e) (w 0x9e042800b036e 0x16600b808b1801 0x1fea03bc77109cd 0x47203cc7ff0c82)))) (q (q (q (w 0x190445140858d1a 0xca451a40ad913e 0xf6205ac1d7004e 0x7dc00e411d84ce) (w 0x78c6708275028b 0x32ec0d28cb082d7 0x338418242758812 0xca42fe8bef1aca)) (q (w 0xf0c01b4297804e 0xea45cf811e806f 0x2c20481db18ca 0x9c194812d060e) (w 0xac4100811c823f 0x68c457821f023e 0x9c194812d0612 0x7dc05b8be8823f))) (q (q (w 0xd5c6b28d8103f6 0xc2408f8b99191e 0x10240d1812d060e 0x9c19485fd0016) (w 0x152c1c9899e816f 0xae416180450a9a 0x23dc0e385b90496 0x23c401981e302d6)) (q (w 0x36046788307060a 0xd0c1ec82b30422 0x323c1a383570682 0x17f45f7800b1732) (w 0x225445780270652 0x2d408e411f8c8a 0xa740dc411d804e 0x17d44c589e310c6))))) (q (q (q (q (w 0x4746c0829711e6 0x2dc44a80270652 0x262c479411d8512 0xa2408e8c65003a) (w 0x26ec39989cb023e 0x54434886930d2a 0x225405b8813152a 0x5c432280270652)) (q (w 0x31a401b8b7e823b 0x1cc426586251aba 0x7208fc0270652 0xca40ed8c6519ba) (w 0x472096c289004e 0x323c105411d823e 0x132c590416b804e 0x293a0e3c16b0446))) (q (q (w 0x27400e808d1972 0x9c194800b18ca 0x5ac529814483f7 0x2c20481a5036e) (w 0xa6c3d54145816a 0x204c04b808b10c6 0x1ec0058145016e 0x2d0c14e82c8828b)) (q (w 0x2c20480b7129e 0x7ec0a28297191e 0x5c408e8645023e 0xca40fb8c54816f) (w 0x17c692411d804e 0x207400e8c65023a 0xca4005808b011a 0x2db414b405f804e)))) (q (q (q (w 0x7414e8c8f023b 0x68c04e881d012e 0x9c005805f0f66 0xca4632811c80bf) (w 0x213403b411d804e 0x344c0ac83d7103a 0x23d469688e712f2 0x9c2fe800b0812)) (q (w 0x2dc44f805f02e2 0xec035869a828b 0xa5c06380c505a2 0xca41b3812d0512) (w 0xd4c14b403b804e 0x71a01dc03b06ae 0x19bc4e5803b016a 0x2fc3ec87b30d2a))) (q (q (w 0x6d40db81d30d46 0x17f400581450a26 0x17c4258903004e 0xa54573403b816e) (w 0x32a4458405f8512 0x1ae01383290bea 0xfbc023866b00dd 0x19c44d880c50822)) (q (w 0x1adc023c111021a 0xd5402f801d0606 0xa2410f82970492 0x1f3c40983670116) (w 0x6741ac87ab1976 0x1fc40d6806b0352 0x191408f88ad1076 0x9c194800b0812)))))) (q (q (q (q (q (w 0x1992037c1e30076 0x17c00e86b7008e 0x87c14b824906aa 0x1ac1ac83670512) (w 0x1ecc47a84310116 0x6b40d787d9103a 0x22fc42581a9033a 0x2c0f1806f0ff6)) (q (w 0x11e01d80270652 0x1fea02fc20b004d 0xb425987f1051a 0xca4005805f0e9e) (w 0xb601380470076 0x75c3a78cf304cd 0xee01383290612 0x47c023802d023a))) (q (q (w 0xa5c63283d2805b 0x9c19480b504ce 0x1eac491865a808f 0x32bc04b8a9480d7) (w 0x278403580bb0346 0x225431f850f1396 0xac0f188f50fe2 0xd64016801d00be)) (q (w 0x9c6478b99023e 0x17e647811d0016 0x3194100803b052d 0x11c05a80270652) (w 0x29a4123403b80be 0x68c65788dd012e 0x17c14488b10176 0x7401588950016)))) (q (q (q (w 0x11e08f802d0076 0x32ec0fd8a7311b9 0x11c14b809d11e6 0x7401588f5112a) (w 0x2c20480b50076 0xa2408f802d004e 0x58c504400b80be 0xae20488dd0c6e)) (q (w 0x2e01381c50015 0x2022013c02b0f55 0x44c43d402b9356 0x6c4020403b8f9a) (w 0x89c5b140418292 0x58c4484047966a 0x209202fc80f1196 0x2252035c68d137a))) (q (q (w 0x237443e87cf0a9e 0x4cc0c5406f9026 0x9c44a409d904a 0x9e40988cd11e6) (w 0x25f205ac5710315 0x10c42de40b78226 0xbf416980de818f 0x13c41d9411d85fe)) (q (w 0x1eac65d8a08823f 0xf5c40988cd11ea 0x4b646e88cd11e6 0x4ce2088aef1975) (w 0x51614e832f1919 0x227a0a4cabf0c49 0x3c4167416b885e 0x71e31785ce81e3))))) (q (q (q (q (w 0x74e40b880d1389 0x18ea0fbcb270b51 0x336a0fdc61906be 0x7840b68c7d034a) (w 0x89c2a08009001e 0x7ec3a787311646 0x262bd854115fe 0x1e9c407857311a9)) (q (w 0x294c02b870b0826 0x214505400f916a 0x204446587ef0f52 0x69414a801d001e) (w 0x33c2128289035e 0x1e74442400f8a52 0x21644387e70f42 0xe1c2228559001d))) (q (q (w 0x2f2c628400f8a52 0x7860ee81d50792 0x33c62d80750c75 0x1d612d825f0a52) (w 0x12a401a84191629 0x316c31d849504aa 0x96c12f8529019e 0x85c009403580ea)) (q (w 0xc2a009c49b10ba 0x143c39b875b0112 0x7ee34a89e11396 0x1a240fd87910025) (w 0x24dc0d781a5036a 0x144c03a8035003a 0x4bc24a84250512 0x33c31d800f03c2)))) (q (q (q (w 0x4e12d825f0a52 0x4c2fd83650291 0x3c0f081dd03b6 0x96c12f863b0a52) (w 0x231c643891a801f 0x15842b2856310a6 0x4e2e285c30a72 0xddc152800b001d)) (q (w 0xddc5c189c4801f 0x2bcc00784fb03ba 0x261438f8496806b 0x24dc0fd80570666) (w 0x13ac5298b810056 0x271441f801d0016 0x13fc0ee828906ee 0xa940d282950546))) (q (q (w 0x1042007c00f006a 0xccc3f4402b87ae 0x1fac4e2405782a6 0x271203ac4ff0fea) (w 0x224a0a4c899111e 0x208a0f0c68d00ae 0x22e454141fb846e 0x26d434889bb19fa)) (q (w 0xf9c1bd420b8d26 0x87e68f887a842f 0x91e3d886c50f51 0x85433c86e1069d) (w 0x33f417f82d90466 0x26ec4da8795068a 0x1fcc58986910d26 0x1f7c0f087ef0fc2))))))) (q (q (q (q (q (q (w 0x1fa43fe82bf0ff2 0x95655e85488497 0x96e18b800b0fcd 0x254c64984f1087d) (w 0x96c3dc425f8c4e 0xa5e1d786f484b7 0xa6e1f483f30b21 0x87610e82150a95)) (q (w 0xace44e852d1135 0x1a62164cc291109 0xedc06a4303846e 0x13c1c986ea860b) (w 0xeb4239846f198e 0x14b428684150536 0x26b41eb802b0f06 0x143c38e863f0e8a))) (q (q (w 0xc1e21889528537 0x207218dcb250b89 0x79a18ec7b30112 0x190c696432197a6) (w 0x155c1158b8c8647 0x31dc1808c50864b 0x4ac5cb8b651456 0x109459187388603)) (q (w 0x2bf42e68b6e864f 0x216a194c3a1172e 0x2bf45b28b710066 0xcf61fb838c8657) (w 0x7421a8c1130789 0x64c5338b7113e2 0x2b4c0588d0e86ab 0xdde56982de86bf)))) (q (q (q (w 0xcf61d08ad30679 0x4ae09588b3032d 0x21a1bfc70114d5 0xc044ec40398072) (w 0x2c45af855100b6 0x50c3ff408799aa 0x50e41088a3033a 0x7060de81c10b25)) (q (w 0xc0605580a50de5 0x2ae21c4c00b1111 0x28e44b943978226 0x2243da81b711ee) (w 0x2c444811313be 0xe6e0d887da8733 0x44c49283171605 0x1ff40a988e8874f))) (q (q (w 0x2d2c47443a98352 0xf260db88f68767 0x1c3c48c83db00a9 0x8d413980690516) (w 0x19f44e581eb03ca 0x1a4434a82bd056a 0x1ff41cc80890226 0x1ed440f89b70666)) (q (w 0x6dc0d281af062e 0x230c42781b50fb6 0x22840058889120e 0x23dc112892111d2) (w 0x7942f740559472 0xd241a58a8504ee 0x1ac54389cb09ea 0x25c34886951252))))) (q (q (q (q (w 0xad60ac8237174a 0x15ca02ac05510dd 0x6943da881f0522 0x15448e8919036e) (w 0x22844378a3911ee 0x153c40f405591d2 0x6d40d287db0733 0x2284474800b1112)) (q (w 0x2d443fe43d380aa 0x22242a7839a87ab 0x228440f80550016 0x2244e1439b91d2) (w 0x21bc40f839b0f6a 0xe6e02a88e91142 0x11fc23b800107b9 0x141c21b843d0c4e))) (q (q (w 0x1ed427887811382 0x241c0ce81a30ffa 0x11da000c50f0e3a 0x2b7c313847f057a) (w 0x27042838437087a 0x1ff43da815909e2 0x2224483819d0346 0x4287871d0016)) (q (w 0x2284437839b11d2 0x61e988f700aa 0x1ff44e081a31afd 0x22821cdc409033a) (w 0x143c4f088e9174a 0xf7602a886f0002 0x41ee839b103d 0x23a402a83d311ee)))) (q (q (q (w 0x272c56d81268003 0xf2202aca950d2a 0x44c512439b9472 0x13b421586f48793) (w 0x109c25b862712a6 0x244a1e9c50f0e4a 0x37427443dd8742 0x143c38e815d12fa)) (q (w 0x25f419d82fa87cb 0xcee35086cf0226 0x23dc3fe84411381 0x23a40d2819d0f6a) (w 0x62c40f43ef8346 0xfce000807b0162 0x205bc0b7103d 0x151c29843f5853e))) (q (q (w 0x32542c98575041a 0x246400085990b46 0x2d5c2de88f687f3 0x1a5c31d842509d6) (w 0x1da436083f90ba6 0x157c30784870bce 0x1dd4462890901c2 0x2c31f87450f16)) (q (w 0x301c18681c51242 0xb541fa800113ee 0xfe6411897b068e 0x1692202c1d5151d) (w 0x207c089867d03c6 0x27dc0d287db061a 0xa7c58d8353065a 0x104600588890002)))))) (q (q (q (q (q (w 0x104463281b5147d 0xa7c47b80e1080a 0xfe451c800b038a 0x2c8c49043f98002) (w 0x14cc40f854f0c82 0x222431d88e9034a 0xfe448e83530016 0xa5458d81b50fb6)) (q (w 0x208a208c0010532 0x190418b881f0676 0x22242fa8921034a 0x1f6c1fc891d0016) (w 0xa6414a8b1b036a 0x19042a744178002 0x6943a7881f1242 0x2c44483650a46))) (q (q (w 0xa5458d81b50fb6 0x104447480010532 0x10461fc891d082e 0x1bb4490856d039d) (w 0xee42cc82531886 0x12142e285c30abe 0x1d4c09d866109d6 0xefc35089530b7a)) (q (w 0x104447b8a390882 0x247448388c3109e 0xb445e1828907f2 0x414c82951636) (w 0x22240d280b68277 0x2de0da87db0016 0x6a440f811f0ff9 0x230c42788e90342)))) (q (q (q (w 0x2de05b88f7120e 0xc3419d83ef103d 0x1f6c411834706ce 0x4ec0058889016e) (w 0x23a205bc3f9123a 0x1a403d865107b6 0x7a448c82850e1e 0xc3417e81e303e2)) (q (w 0xd2c1a482bd06ce 0x26d41a18345068e 0x1a4434986951376 0x207c3ed811303de) (w 0x6940da87b50ffa 0xe6c47b8889035e 0x213c05b8a39005a 0xfe400089071186))) (q (q (w 0x472016c9130276 0x124041828503c6 0x4461878f00f6 0x29ea041c78b136a) (w 0x2de0008bc3053e 0x24404a83e50ca9 0x18fc4d683d70056 0x18fc4d68663052e)) (q (w 0x108c03283fc823b 0x59c092898283e3 0x207c4f4830111b2 0x4141807b1386) (w 0xb2092c4b31472 0x287c116807b09ca 0x242409289c302c6 0x1ff44a9863f135a))))) (q (q (q (q (w 0x228451c85bd09e2 0x230c427811d11b2 0x13bc4a98485120e 0x47648c8a390b7a) (w 0x151c0b3cbc716fd 0xf5c3318977071e 0x52c4c9820c852f 0xe84312802d180e)) (q (w 0x2c40f88285006e 0x8b414b88d917b2 0x27b436188a1024a 0x1f6c25f84bd1242) (w 0x246408e881f0332 0x230c27784f10ffa 0x26b40008909120e 0x16f424284b30c7e))) (q (q (w 0xde2d58a3912a6 0x23a208eca9b096d 0x58c1fc4037806e 0x4940cc822d103e) (w 0x23a427888a10ffa 0x26b449084bf0fb6 0x28e42de89530c7e 0x24740e28037123a)) (q (w 0x27044744037806e 0x12fc3ed81a90ffa 0x49651c89531242 0x2c6c2e2832f158d) (w 0xa7c14a8299123a 0x12cc1df87530002 0xdc1448a3912a6 0xf544744037824a)))) (q (q (q (w 0x28c20f83cf035a 0x10bc22088d90f6a 0x40e2891d1142 0x109451c87891402) (w 0x12fc50b4125806e 0xd9c196830d0fb6 0x42d18b1b06a6 0x174c09289211472)) (q (w 0x109405b85d50abe 0x2364217891d006e 0x268c3ed4199806e 0x27c0d8881f052f) (w 0x17540cc8c7700f6 0x23646bf842f123a 0x28e428789e10002 0x2c44480b7084a))) (q (q (w 0x286c1ee4199806e 0xe3c3a885d5123a 0x28c142842103c6 0x28e43c587330002) (w 0x49449080b7084a 0x108215ec199006e 0xfca19dc2851912 0x2c2ea833b0752)) (q (w 0xcec03d82970002 0x24742ea8cd5103e 0x66415e87b50882 0x2dc0058889024a) (w 0x143c4f08037084a 0x175201bca390002 0x14cc00440b78676 0x2bdc2658421006a))))))))) (q (q (q (q (q (q (q (q (w 0xde41d08b97133a 0x7dc004858a824b 0x1c1a004c00f1702 0x290a004c0090996) (w 0x1f6c49086410a9e 0xdc47b84cd0996 0x6943ce881e801f 0x14a406781998f6a)) (q (w 0x22241cf89c5001e 0x11c00489a70aaa 0x1ff40ac813b045a 0x23a409288d9035e) (w 0x24741bc89191142 0x23dc462890907ea 0x662004c001006e 0x1ff401b88f7036e))) (q (q (w 0x2e5c007c8d9035e 0x246448e88e906f2 0x3112023c03711ee 0x3c48c40cf8996) (w 0xdc47b891d11d2 0x27440328b0e801f 0x3c1d08119024b 0x23140238405019e)) (q (w 0xdc47b8379185a 0x1ff2007c0090002 0x2ab41fc835b02b2 0x44628909045a) (w 0xc0438c881e808f 0x18ec02382830afe 0x171c23680f30e12 0x15542ae84af0952)))) (q (q (q (w 0x23641eb88a106f2 0x44748919152e 0x2d5c29484630f6a 0x3c48488c50012) (w 0x207a023c03711ee 0x69444487db06a2 0x1c2c227800b036a 0x1094023838f0cc6)) (q (w 0x246454b852911b2 0x245ab88e91142 0x2424462803711ee 0x149c5094047801e) (w 0x242400780471576 0x2401b88f7118a 0x23a432083988013 0x310c4508921034a))) (q (q (w 0x2c6c0da89c50fb6 0xa6414a891d0b0e 0x23144848533053e 0x2401b88f70002) (w 0x25f40a88082801f 0x22c30688e8808f 0x4ba041c7fd103e 0x190414089210f0e)) (q (w 0x1144016891d045a 0x54404188d902da 0x1ed408980471142 0x6dc3fe881f0fb6) (w 0x24240d781a5036a 0xdc47b8001118a 0x3c21289190012 0xb62658920801f))))) (q (q (q (q (w 0x2411284050b11 0xa7c2ea803711ee 0x1cfa000c00f0002 0xdc47b88c51212) (w 0x19040164009801e 0x1f6c3fe81130766 0x6940da81af103e 0x23dc0048001123a)) (q (w 0xf3c5584001806e 0x280457884e711b2 0x207c59e81530d22 0x2601b88f7034a) (w 0x246400484eb0c05 0x6d43ed81af0ffa 0x26474803711ee 0x6bc40f81130105))) (q (q (w 0x23642128919034a 0x1f6c22f87b50896 0x23dc0008009036a 0x22c3aa4001806e) (w 0x41c44009949a 0x3e1bf8b448003 0x1ba415d84710bc9 0x17bc3a4874b0c92)) (q (w 0x94410d85b10b3e 0x1dfc1d8804d0046 0x1a8435c8b6704ee 0x1e2452c863f12c2) (w 0xb629681ff07da 0x18fc4b08759165d 0x1f243e5816d0c82 0x132c3ee84c30fa6)))) (q (q (q (w 0x11e3e9828e806f 0xa2413582810039 0x93c0f183ad0026 0x152c5978591045a) (w 0x25843a2825503fe 0x17ac2f483cf0ea6 0x25a401b83bf0c7e 0x11c3ec86410ac2)) (q (w 0x1f443ea80010a5a 0x132c3ee84c90966 0x1f243e58abb07ce 0xf42009c7d70fa6) (w 0x267457e8d710016 0x4c68784cb06f2 0x1f243e584c302da 0x26b433140138fa6))) (q (q (w 0x10cc4b6863f071e 0x1f0201bc5ab0c82 0xa7c3dc87bb056a 0x16842e981af034a) (w 0xde401b87d9159a 0x2c0db87c30f2e 0x1f742618abb0f7a 0x1f1400987d70996)) (q (w 0x13243e987c90f9a 0x16741198592806f 0x2cbc1c886f50cae 0xb6c10e85e90e8a) (w 0x285c4b4863f0e66 0x429687c50f16 0x1ef43ec86410ac2 0xf9c25987d10f8e)))))) (q (q (q (q (q (w 0x1f5c3e987c91576 0x1f7401b87d50026 0xdc01e40138996 0x130c0098acd0996) (w 0x198a009c7d30f92 0xf0c0e3403796c2 0x30f456689c516fe 0xf63e487d30026)) (q (w 0x1f5c58881630f89 0x1e5c3dd808b0f9a 0x2a5c3e5852908c6 0x694009803d09f6) (w 0x11e23d8c2a807b 0x1eec0a885591415 0x6943dc879718b6 0x1f2c00981af036e))) (q (q (w 0x20e3e28425007a 0x12a423684530f99 0x282c348838f1402 0x10cc0458151152a) (w 0x6943dc87970f76 0x14a40d784eb036e 0x1f6400987cb0106 0x1cd4041c7c5007a)) (q (w 0x1f4c3e480130a52 0x1f2401e8083020a 0x26d467e40cf8fa6 0x1c5c0008693061a) (w 0x36245a3810b1626 0x6943dd80cf17c2 0x1f0c0098083035e 0x1eea041c7c50016)))) (q (q (q (w 0x42c0d287cd143e 0x19043e280131b12 0x20c3ee803d0fb2 0xf40db8c5a819f) (w 0x69400487ba820b 0x26c408284590f2e 0x1f4c350850f089e 0x1f7432080130f92)) (q (w 0x33c3e584250106 0xba067c03d0fb2 0x135c03d822d14fa 0xa440a88a95003a) (w 0x6943dc87970f76 0x171414481af036e 0xefc3508753089e 0x33c3ea85610002))) (q (q (w 0x1f6432087c5084a 0x1f0c04187dd007a 0x11b438640cf8016 0x1c7408584ad0f9a) (w 0x1f64320850f12fa 0x13ac04187dd007a 0x6943dd81510a52 0x4c06781af0f72)) (q (w 0x1b1c19f40138f8a 0xafc36786611522 0x13b427789ec8107 0x1f740e287d8819f) (w 0x21e2082c6430c8a 0x204a08cc7a10116 0x21f2097c8211372 0x1f3a09dc8870c8a))))) (q (q (q (q (w 0x18dc4d74105820a 0x1eac47a88cd1246 0x5b600e873911e6 0x23720ccc32f05dd) (w 0x14720e3c8e70c8a 0x49a0fbc95110aa 0x1e844428873046e 0x29ba093c01d0fce)) (q (w 0x1d740e28d390c8a 0x7143d94225803a 0x1eac32186450f6e 0x94600e82251572) (w 0x9ae04481b70f61 0x54418b8acb074d 0x17f46258000852f 0x61c3488a5903da))) (q (q (w 0x79433a89eb04de 0x8d40f581bd045e 0x25ac11b88bb11fe 0xc8a0c3c00b003a) (w 0x71448b422f8c8a 0x1a4c4da8296846b 0x1fe440d81ef0226 0x2c44281af034a)) (q (w 0x8bc47988bb11fe 0x227411a8a6514f2 0x8d611788f304d2 0x255c4ef830f030d) (w 0x206c135811300aa 0x1f5c3fc87b1128e 0x6d40d781b7034a 0x23fc005888504d2)))) (q (q (q (w 0x16ac38d889d1176 0x15611788f3046a 0x8e20c3c2690449 0x7940f582c1056e) (w 0x222a112c2fd05f6 0x8d600588870c82 0x120421c8ca10dd9 0xd340bc817b00da)) (q (w 0x1b8c07e814d01ca 0xc3c0e7869b0472 0x8c411b81bd13be 0x255c0f581e50d26) (w 0x1a5433786910d16 0x1b60448113031a 0xbcc0a6c2250001 0x255c34989b500da))) (q (q (w 0x20240898089031a 0x1f143f487a301de 0x6d40d781b7034a 0x225c44681871a72) (w 0x15411b800b12d6 0x1a4c4da814c80db 0x29940448317031a 0x6dc0e287c50f46)) (q (w 0x225c4468187036a 0x1b402a823704d2 0x536005887280db 0x1b408989f9030d) (w 0x1b602a8237029a 0x15411b81a51011 0x23ca02ac18700da 0x24d459c406d845e))))))) (q (q (q (q (q (q (w 0x5e6567814d8d32 0x5ee27e85a10c75 0x2720c3c1130025 0x21ea112c1e10dce) (w 0x201c0d787e716d2 0x228a117c00b034a 0x2ba135c8950c86 0x44c3e240af8112)) (q (w 0x2a4417e8809052f 0xdd456488a6856b 0x2d5c68342bb86e6 0x44c54f864f0512) (w 0x6dc0d28a53101e 0x6d43e5800b10f2 0xaec02a82e70576 0x6fe50281bf140a))) (q (q (w 0x2a5a15ec54101c1 0xb6e15e84510fc6 0x44c54f82890ba9 0x6943e58a53101e) (w 0x2c43c81b5036e 0x164c295855685cf 0x341c2e88a870b32 0x193c144869103c6)) (q (w 0x1f2c0898ab9031a 0x203c0058879036a 0xb9c23187a714a6 0x15416d88d5034a) (w 0x216dc1bf0576 0x277c44882e7857e 0x6dc3e58a53062e 0x21e40d2880f036a)))) (q (q (q (w 0xbbe0e2800b11b6 0x10c2bc83790655 0xbbc54b82bd0016 0x9a415d81bf05b6) (w 0x277c5aa82508087 0xd640d481050226 0x9ac00082bf044a 0x714507800b142a)) (q (w 0x9461058188837f 0xafc5b3864b067d 0x22bc32188c88577 0xd1c15d800085b7) (w 0xd9c511873d04d6 0x28542af822b0af2 0x384155800b038a 0x10c03680550c86))) (q (q (w 0xbce2bc8ce885df 0x1b642e88745177d 0xd1c15d833f0abe 0x14b415f812306ce) (w 0x1b400082ab0b56 0x242c463800b142a 0x288c4e3826b038a 0x15400582ef05e6)) (q (w 0x48e0e280430e76 0x16241c183c30641 0xd5c1a987408577 0xde419582ba85df) (w 0x2c15e812301c2 0x10c16d873b04d2 0x68c0334043838a 0x19e04b808d141e))))) (q (q (q (q (w 0x7b417283d70ef1 0x1b402180551446 0x48e0e2800b142a 0x1d1c0f189b115f5) (w 0x1de41eb859505ca 0x1b4021805506f2 0x4aa091c123038a 0x6fc2ae846b07a2)) (q (w 0x1de41eb8415071e 0xde4157806d0016 0x157c07041bf838a 0x6fc511814d0577) (w 0x2c50a806d04d2 0xa2413986b71362 0x10c033800100aa 0x67417641bf838a))) (q (q (w 0x113c330863d068a 0x33415f802b0e16 0x174c1358779084a 0x714033800b142a) (w 0x48c2cc81bf0002 0x71402a806d00ce 0x6d419c40678086 0x2aea066c00b06ce)) (q (w 0x14a41e58589040e 0x2c070862f0b8e 0x150c03381c504d2 0x6bc09c41238b42) (w 0x9cc35b89e1034a 0x174c3d18289011a 0x48c033804300aa 0x17e42e680cc837f)))) (q (q (q (w 0x524566863b01c2 0x226422e81c5111e 0x19c09181b7037e 0x3342928aa08293) (w 0x71407085cd06ce 0x125a0dfc0670246 0x278404e88110666 0x9cc35886b71402)) (q (w 0x10c204805514a6 0x69403384ff09d6 0x19c2e98289036e 0x52609181bf0292) (w 0x27441083170c25 0x1adc3ba89e1045e 0x4c52982730d66 0x6d40d781a50966))) (q (q (w 0x52431d85290bce 0x3842e9855f0512 0x15409181b7037e 0x19c0218409038a) (w 0x44c0d987be8247 0x544057818f002e 0x6946004017812e 0x19b40058869002e)) (q (w 0xd641ab83530886 0x10c02a8123068e 0x144c171401780ce 0x27416683428247) (w 0x1adc4dd89e10272 0x2c4444e41398d62 0x201a035c1e100d6 0x9dc524806b1a1a)))))) (q (q (q (q (q (w 0x69429381230272 0x18c42e98ae50af2 0x10c02a800b01c2 0xd1c00b82ab00ce) (w 0x8ac070404386b2 0x5c033c2ab06ce 0xafc11240178086 0x1540f083a501de)) (q (w 0xa440934043802e 0x9a400588870f42 0x191444a406b802e 0x19143f84123913e) (w 0x44c0c641278ff6 0x1f9c3ef81b50f72 0x6d414b41398016 0x52600588731012))) (q (q (w 0x63e692864507b1 0x24e20d9c1a5100d 0x9dc13988b70522 0x6fe00b80550016) (w 0x2243d586450639 0xaa40c742078bfe 0x179c0bc42258546 0x16b428c8209061a)) (q (w 0x2a1c2cb859306da 0x14b40a686b10a72 0x24420a6c5fd0d32 0x155a0bcc8f10c8a) (w 0x191446b42099a06 0x71a117c8cd0457 0x44c54f429782b2 0x6a42ff8207020a)))) (q (q (q (w 0x1542fa8225033a 0x17fa151c289002e 0x49c0e38163033a 0xaa600b8123052e) (w 0x2dcc31d81ad00e1 0xa8e00b82690546 0x1ce432289790a35 0x2cf42ff81a302da)) (q (w 0x12cc19589e3020a 0x1540e383650c46 0x15f42bd82a3024e 0x9a433983790412) (w 0x8aa151c0170016 0xcac193816d0cc6 0x19cc1bc862b038e 0xa8c2fa82250016))) (q (q (w 0x78c2ae8a07071e 0x26b44f0872504e2 0xd1436c86db1396 0x5e4104857d0552) (w 0x2c09182bf029a 0xde4000828900aa 0x18ea112c269002e 0xac401a86170a46)) (q (w 0x2c104857d00e2 0x1a240a68966806b 0x154038c00b034a 0xd40da80010512) (w 0x9a400b8379044a 0x53454a88188413 0x6940d786890272 0x82413986b713c2))))) (q (q (q (q (w 0xa2402a800b006a 0x9a400b83790002 0x8940db8225036a 0x10c1958a52806b) (w 0x2c134867306f2 0xd1436985c08087 0x14a40ac8599084a 0x20740e988110c76)) (q (w 0xafc00b80550086 0xde41348b9b0abe 0x95c12541398016 0x33dc09c42098f72) (w 0x187430c82090086 0x9a40058b9b0af6 0xde419b8335002e 0x206467b814c8087))) (q (q (w 0x7ba09cc01700aa 0xd1436d801313c2 0xa440a6422582a2 0x8943fd87f70f32) (w 0x15415f80430272 0x6941b38337002e 0x10e01a81af036e 0x202407781491571)) (q (w 0x10c00b80550f46 0x10e00081b7034a 0x44c0b1820b06a1 0x6ec32289788293) (w 0x2e6c195861d02da 0x2a4408581ed02f2 0x1b5c38e89b519fa 0x49c14b83450db6)))) (q (q (q (w 0x5242ff819d0346 0x41bc82bf038e 0xc3402a82690016 0x63c0ee8337020a) (w 0x48c00b832f066a 0x5c01a83670086 0xa441cb8c78806b 0x245c02a81b70f62)) (q (w 0x1b40da87d7002e 0x5c40354035806a 0x10c0d787e68087 0x2c00b813b036e) (w 0xd409d81b3006a 0x6ca01ac0170016 0x4ec3f381b70086 0xd41ac80170016))) (q (q (w 0x4e42be875e8087 0x206c4048c010002 0xd4c1ab81a506c2 0x34fa035c043006a) (w 0x6fc139855d086a 0x1b640f189cb135a 0xde415f833f13ce 0x4e600b80550002)) (q (w 0x4e413985bb017d 0x272c0c1801714a6 0x415f833f0db2 0x1cc41bb40bf80aa) (w 0x4e6134800b0a8e 0x1c42dc8b390f5d 0x4e40df831d0112 0x258405f81b506c2)))))))) (q (q (q (q (w 0xafc19f86d91396 0x10c1a3801700aa 0x144c01a83790002 0xe5c4fc40718306) (w 0x5c02a87a301de 0x2bc3d840bf8086 0x15405f80710ff2 0x1ac01a8359068e)) (q (w 0x230432288ae80d7 0x43c03f899e80e3 0x1784145830f003e 0x9c454882ff04ee) (w 0x155c31081e30bce 0x84415f80550afa 0xc3c1be407f866a 0x14642cb85930516))) (q (q (w 0x1fc0bc852d029a 0x212c48188bf0f66 0x1b42fe801700aa 0x1fc0bc40af8422) (w 0x191449187ab029a 0x5c02a8269015e 0x684103407f80da 0x2cc2057c017037e)) (q (w 0x41405780bf89a6 0x1d144da876100fe 0xcfc36c86d71396 0x1ac091818f057e) (w 0x5c02a800106f2 0xd41a98357068e 0x1bfc59c406b8086 0x41405f81790a5a)))) (q (w 0x25844f0876103de 0xcfc36c86db0dae 0x41bc85ff057e 0x63c09383350346) (w 0x5c02a806d0246 0xd641a98357068e 0xd60358043006a 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,114),(1,14794586003383372562438),(4,100955858448253203230482449),(5,183),(7,316946806048740053836638593038),(9,15100739608),(10,67133275189388981916361330632406958114),(11,16174293039),(14,1425454),(19,8265069173416200503376),(21,12322906976431257542670),(22,1427404240707645428194422476832271544059478050),(23,8486322025807343861928),(24,8523368653385798639754),(26,136904231100463),(27,4722848418062922276934),(28,82209907568657337927475207),(29,819738701105192983),(30,132506251886616),(31,100949475383920686996774982),(32,534850550051423518200377278598),(35,7969948303029691416722),(42,8657428523),(43,711654509138665499),(44,54408008319311277428695055),(45,96768768565387),(47,113260301500443),(49,13577871053491303743536),(51,16174776489),(52,16616688715103144019930474951534026758),(53,136898862391343),(54,15033442410),(55,8264961087025680744544),(56,131956429316225),(58,123709890822172),(59,27808651518889292021841934),(60,1117024659453255708),(65,1072109273214080734491128037431),(66,594266230737807716955831320607),(67,5030634339233002139090813172703391),(76,1582191371073917348503010435743750),(78,157240632008718),(80,1117024664083767326),(86,136355549028410),(90,70370824765454),(91,72845455409661261185933454),(92,711622073679855645),(97,130304208887976),(99,576514084792033297),(100,96216798019623),(101,1585329197751697425),(102,9150598473842270011560),(103,117269494288334069109948482),(104,1000289707918863523600560095266),(106,16617236399593237087901235419493253126),(111,282270278373146871828672757766),(112,1974504),(113,132506722099345),(114,127242468005662085500534803),(115,9187293798106915864727),(117,8412692695292820635790),(120,12215279767),(123,7600707147087380471830),(124,9150666051479267909830),(127,1080980472493310064),(128,9150666010241070784539),(130,123155503915032),(140,7600878292668978028559),(142,136129065463146919049809389030130734678022),(143,2596396046595079620666413895901213),(144,1098999269116313773),(145,131956428775482),(146,932353986329436299),(147,1080987066341269532),(148,118760544723082),(149,10671472775),(150,72543814246051166682873882),(151,9150593953743793422366),(153,827011653689239581708784320526),(154,114363102224523),(157,1080987068086100022),(161,136347495153691),(162,136901345796241),(164,53196979224040642258919449),(178,1825580289944514897476308764278790),(179,1121528264047395014),(180,6715331001493094449206),(181,1080917242319331386),(185,203417369329699),(188,1080990369439555686),(189,1099010815330721980),(190,15975362285431414972430),(191,1035946675645563080),(192,567652800330936346586237618832550301941789),(195,1013393482733314071),(196,157232243359766),(197,157232243359758),(198,157232243326990),(199,8855446060664706367617),(200,1080992019109970070),(204,9187577530382676279444),(207,13761568335255637671942),(217,123707272380446),(221,12766119758996068589594),(224,199018853261347),(225,1049465171511754958),(226,2040049),(227,131956428775514),(228,8301854575173032886406),(231,14905419600110310195234),(232,873793445264703622),(233,1013431425616298014),(240,86871887831067),(243,9150670554527931424966),(247,10551803352778528759833),(248,113812742430862),(249,10846928735012546469894),(250,10847144907794660253702),(251,106391228158827087423873112),(253,4722848401019082498074),(254,1288142746279993366),(255,576519582752784426),(258,2332702427340814160334873642115097),(260,711654513232502812),(261,86746921329209985479163926),(262,1035927981128999046),(263,1035927981531652230),(267,14795212040019890470978),(270,1612345298024603689),(271,100059182260251),(272,544997684231733304),(276,1288108661419532310),(277,1080977168924418126),(279,1080987069696712782),(282,136355549028406),(284,2170465435547780508135207559380998),(286,163425616307353245215308726278),(287,10994736874783114616842),(289,11678351531),(290,11544125578),(291,5313238813359584133136),(296,53196979079923253549154326),(297,1414190210337841178),(298,7261360160768999016160686343028808),(301,702645112874147868),(302,9150666023438097121409),(303,7600761199083632992344),(304,123155772055610),(305,16174686254),(306,1414234198319259698),(307,9187559539074045223080),(309,136354475286586),(310,3288653839),(314,5313171252768238329886),(326,62128917250127),(327,74962293182703809349656776),(331,8855446032619575418907),(333,174243681686432774924282416076835116040206),(336,1085463728604979342),(339,75264524502480783842451601),(345,126451555524666),(346,93697580875871422295498790),(349,1974377),(354,11289920813158069854226),(355,11289920815357093109778),(356,1035927977571672118),(357,12215287987),(359,12215279762),(365,136354475827329),(367,69823878815972524306120878),(368,132503299317935),(371,3959873587),(375,1117015865575145601),(385,91277847448039477437923375),(386,136128400686889749762659555718424179056646),(387,576514084523597841),(389,1117024658647949328),(396,576510782163099662),(397,576522881690370096),(399,297135834677144667480610062360),(402,9150666051479267647654),(404,8892371099300633428145),(406,1085470876437438617),(408,136903694655641),(414,69823288434587174737920102),(424,10551947470167238500377),(426,314458461661066189688532167012274006016143),(430,9003074067446503940253),(431,69823472924549756986056806),(436,8892141388229699272872),(437,30226244894692669781499910),(443,69823804965943084227870822),(444,227),(445,14794739153262386675778),(458,1468216364308684806),(462,69823878811473872548389068),(478,86871888060443),(479,3383424),(480,136355884990614),(482,1288079525166702614),(483,136903225057464),(484,10551893424772149927961),(486,9150593986187239162008),(489,1010197761372883686390122430489),(492,1008905284121591904),(495,576490992228941846),(496,130305953980587),(497,13691871370),(498,576510785048797203),(501,1630361895557636173),(507,113813212414094),(510,113812742193290),(511,132505983885488),(513,9187577558973267247304),(514,128104917229737),(518,34156102444244244965580829),(519,1504246261309063238),(521,1504246261309030414),(522,1504245711217672206),(531,12987084341976249262157),(545,810742502202245148),(550,9187582063123053093072),(551,3547423),(553,12765561280206010277919),(554,1085497266461343889),(557,10552226713686711427089),(560,11585037196439035723823),(562,8855139796093801996316),(570,1522266157712302098),(573,14228807826),(582,297137347494756763937762803746),(584,8855450582408893153424),(591,2744631),(597,118757322809415),(604,1031424380426772503),(616,716150961873731630),(619,4722884429266077171738),(623,61479228978961233119319965065135325250),(625,1558296054712647754),(627,1558296054712582170),(628,1558295504352788506),(635,123314123386407213708361757),(643,12765583798204147130397),(644,1585333595798102089),(645,10551974491763392094230),(647,3506304),(648,10536566800),(653,1585320401323098192),(654,1585337444088905816),(655,1585337444088905808),(656,1585337444088873040),(663,549957784193497929607120731413282958934050),(665,15906513073),(666,10551947470166701629457),(679,4722776342875020189721),(691,2454431560583041301546289728946210),(693,4722830383870988599310),(695,5570617367),(698,792729753228730503),(704,1035891143395270746),(707,1080992019110232232),(708,1117020816129196200),(717,13892763783),(722,96768768704678),(724,131957301805228),(727,12617973809),(734,70375254491216),(741,1080977166776877137),(747,932341339932188702),(760,1675405039931916340),(765,136355885252788),(767,1080987066475487262),(768,1035951067315855456),(771,123709890846858),(772,13651113095330674720818),(787,70375254491224),(794,136904701575337),(795,1008919573410086987),(799,3473536),(804,14351864145614343323654),(806,14499438098204019736582),(809,14942159955973048975366),(810,15089733908562725388294),(811,15089887040847405711394),(814,1117015863091495002),(816,3547451),(817,12322906976431257542726),(822,98967590600762),(823,3481873),(824,3514641),(826,14315123789751604543522),(827,14499591230488700059682),(830,2066283055127776673814),(834,3514649),(835,3547417),(839,3383583),(843,9150670557827942449320),(846,123160135016604),(847,247605539200129040543652315146),(848,3539072),(851,3186983),(860,3547439),(862,3186995),(865,3187015),(866,4722852930459380867114),(868,8855364983771751915550),(871,3547447),(874,4722848401019082522671),(878,13872496542762679066649),(888,1035908187906162790),(890,15052993570294320398402),(891,8855414550312466382990),(893,118761350357193),(894,8412526041763025109131),(904,3187027),(907,136903359135890),(909,136355549028458),(910,3514715),(912,16711983320),(914,3514721),(915,80273610948714),(917,3394610777814538117142),(918,122406174417886809864421391),(919,136355549028442),(920,136904298897592),(921,3449191),(924,1080987069696835665),(925,1085490669324083278),(926,8486511180284925698087),(928,9150593965844059193473),(930,3481963),(934,576504186167091222),(939,3481969),(941,1117024659587473438),(943,136904768463032),(944,3449203),(954,3449209),(956,136354475286618),(959,576487143736950822),(962,1117024664419311718),(964,3408000),(965,3440768),(966,576504185093308433),(967,70370824732686),(969,15503843494),(974,34156102417216046910119953),(991,810742502202212376),(1025,1085462078800461854),(1026,16711983329),(1029,1008923428546789520),(1041,576493741612023834),(1044,819735405792378934),(1046,80273610948666),(1047,127007553347788),(1048,114363102494918),(1050,3039519),(1052,96768768434215),(1058,136904768422069),(1066,702640713217318928),(1069,1026934524561440903),(1071,123615100291544634567647238),(1074,122407096840658888262115334),(1076,819754099772031030),(1077,55011991501149145550733358),(1116,11811659833),(1118,10847144907794660253719),(1173,1026942225639678146),(1174,132502963167313),(1176,10536828958),(1177,74962256293718159898493070),(1181,9150621011629736509529),(1182,9150666047626010296409),(1184,1008859099196284955),(1185,576511335945879578),(1186,38689205292379182997913622),(1188,86866720808990),(1189,3088695),(1190,112443752355270242096283730),(1192,1585329197751664657),(1193,70375254458448),(1194,594273484366368259789723713550),(1196,2892091),(1197,8855473062466563088465),(1198,8855148803293056737310),(1199,1288061931101593622),(1200,3481959),(1201,4722884455657577693222),(1202,1288055334031802385),(1205,100059182391339),(1207,8412728726838417211446),(1208,1040456872140914830),(1209,576491542320398358),(1210,18136064262251954405949466),(1211,100957333674368742474727496),(1212,1080949679992873053),(1213,576493191252230170),(1214,70370824765462),(1216,12322888955985366491143),(1217,100953275647418391828496463),(1218,1288079525166702606),(1220,1040445877024710791),(1221,11142315338119512449038),(1222,11437765008663691845682),(1223,932354533937168400),(1224,113812808974426),(1226,1914089222441812010),(1227,576524531696156754),(1228,136905573990589),(1230,1117024664487215311),(1231,29922832695026112912244742),(1232,100952906816085069752877070),(1233,10551974489564368805902),(1234,9187491977384731058360),(1236,16712007833),(1238,3481935),(1240,3514703),(1242,3449143),(1244,66526963761232),(1245,3416379),(1247,127007553347786),(1248,576514084724932637),(1249,576510784042164238),(1250,1026944424931295426),(1252,4722830383871055749134),(1255,8264857495984155508782),(1256,932341891634380939),(1257,1035913683047768091),(1258,1292563883072208918),(1259,2547999),(1261,576514084724908058),(1262,871584748658467005222938746972),(1263,2066283061724846432270),(1264,3514655),(1266,94904624852840169098043423),(1268,932341891634380959),(1269,117570471193471488694116358),(1270,14315123807345938333762),(1271,4722884429816101527578),(1272,788217356300238987),(1273,1597590),(1274,932341340804694166),(1275,132503769120943),(1277,18136064257745605194104854),(1278,3383631),(1279,2892111),(1280,3416411),(1287,1117015863494451230),(1290,1117015865105063990),(1291,576527279736946744),(1294,711631969956159518),(1295,576510784042164246),(1299,1026942225169916054),(1300,9150593952648576835612),(1301,936862534161784971),(1303,1035914786183626779),(1304,136355549806721),(1307,1080987070167130256),(1310,4665464295148688608783003817214086),(1312,132502963200105),(1314,9187505471139035340972),(1315,14497112214),(1316,1035927975893524519),(1317,1288115261442088982),(1318,1288072926217814033),(1320,596754806935853957900024545424),(1322,113643749955256794804297784),(1323,87421510336535),(1324,3416435),(1325,11142315338119445266446),(1326,9150593954294085918775),(1327,96218408665226),(1328,1292596872448065618),(1329,10067058759),(1334,13208332681418425950255),(1338,13651108582383788974135),(1342,96218677321870),(1345,11585073225236054728730),(1347,3416427),(1352,11437499272096421175334),(1353,8855446057364291846193),(1354,1288061931101593614),(1356,13208413748962376736809),(1358,1396207697464320022),(1361,123708951306390),(1363,127007486197902),(1364,69519950035413761051132071),(1365,1026942225639629000),(1366,571997214079711165617330774162),(1367,936862535503962271),(1369,14496882823),(1371,1121523315976298665),(1373,1026944424662892738),(1375,9187505493132019597506),(1376,128105722609833),(1377,1026919682966675598),(1378,576477796478664718),(1385,15369625702),(1386,136905573990569),(1387,6715398548333900587023),(1391,4722848400468722704410),(1392,4300390825198883615787042833875091),(1398,132506990739625),(1402,38689205310399632647012378),(1404,127007687565462),(1406,127008761307302),(1410,13577312604388730871887),(1412,117570471175457090184601610),(1417,157240632008726),(1418,8486322025257252274310),(1419,932356186828890247),(1420,115462614106247),(1425,136904298954960),(1428,68917073743777711762563266),(1430,289712427268365160154757873716),(1431,13208413754460270772294),(1435,12765561280205473407007),(1436,108203104088588605979025455),(1437,936862535235526815),(1438,10551947467966604615705),(1439,75264118786709951224545474),(1441,8855446074957417906206),(1443,127008090243279),(1446,1288072926217846801),(1447,1049465169229701254),(1448,12765583798203610259485),(1453,1666466560019808338),(1454,112443752355270242096021554),(1458,8523413689381267292294),(1459,13208386729564038815782),(1461,14496194631),(1465,1026942224498704541),(1467,132506990542993),(1468,911199133549168778855748345964),(1469,132506990485680),(1470,14228807831),(1471,14497251526),(1474,111838108835827811588194388),(1477,10552551020138882097206),(1478,9150666051479267508390),(1479,127008089751687),(1480,14496194583),(1481,960671695881713977011655163933),(1482,117269494288329120636485649),(1483,127558852821199),(1488,136904701452438),(1490,10551947481162623344671),(1491,1121521666105114818),(1498,1585329197751697487),(1501,136904768684201),(1504,8855486620551492485288),(1507,1121528264047395029),(1513,8892357580805304344770),(1516,1026934526239301767),(1517,123155973406748),(1519,1040450824826962066),(1526,1026940026213752974),(1531,96218408771726),(1533,11437526291494759424041),(1534,8707800051580771631158),(1535,8412526042313250930856),(1536,810742502202261534),(1538,7158151948349799022735),(1539,12416573609),(1542,9150287705671201398812),(1543,1116976276981891161),(1544,569515894351560052491110498438),(1548,1008892084679827514),(1551,6288294709540321106910483858055195),(1552,9187519004479986278547),(1558,1040455770549117063),(1559,96768768532615),(1563,16711876789),(1564,1896078671618916402),(1571,131957033476281),(1572,13355929156955920621615),(1574,936862535503962257),(1577,5829855740962542395422),(1586,12349464749),(1587,96768768655499),(1588,101167352152230),(1595,128104850071694),(1597,1085495068646301872),(1600,16711803081),(1601,131957301805227),(1604,128106460790951),(1610,130303940485286),(1615,16175112368),(1624,711630868967972894),(1629,8265069165717538734161),(1636,824254949747802251),(1644,86871149625372),(1648,1026919682631073959),(1651,136901815558313),(1655,1012654900665982928595003260938),(1661,111831468007961276484829214),(1662,11437499272096421175318),(1663,118760544657551),(1664,98967590600810),(1669,8855256889684113629238),(1676,1693423836756484184),(1682,1080962878159519856),(1684,11437733490063571353655),(1685,16174219370),(1686,8053981290),(1694,927828388549615631),(1701,16174743725),(1703,98967590600794),(1706,9150512885652569923662),(1707,136347495161883),(1708,1116976276981882938),(1712,927820694115704847),(1732,127008090218646)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2261234 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd601a81b700d5 0x27844b281b70615 0x15408083450db6 0x405682bf1462) (w 0x28400b8035046a 0x6bc00b80351462 0x5e00b80351462 0xd61ab835304b9)) (q (w 0x20542f0883503dd 0x10e15f853d0a6e 0x15629186391331 0xb0c07e847301c9) (w 0xd02035c151021a 0x1f6203fc3490572 0x63a050c7dd0c82 0xabc22a40af865e))) (q (q (w 0x2be19a80ae817f 0xe340d180871015 0x18ec0a483ff141e 0x285419682eb020a) (w 0x174c64f89f70016 0x19c2e88b7b0b12 0xb6c3bc826b0002 0x5c00e8a31053e)) (q (w 0x3624528863a810f 0x5040d881470782 0x19c2c480870672 0x2c2e885d316f6) (w 0x74518829f13ee 0x11e407d4087802e 0xa0c0ca8193180a 0x1d141eb8595045a)))) (q (q (q (w 0x20c450786cb0e76 0x32240a4838d1522 0x15dc2e3877903c6 0x3841358c950002) (w 0xc3416d800b142a 0x166414f8c9f00da 0x27dc17482e10b42 0x168c3a0832d020a)) (q (w 0x28c400b801d010e 0x2c5548c9481cb 0xa7c0728017003a 0x21c2d18017003a) (w 0x19e51880671462 0x741b38c070199 0x1cba043c067002e 0x2b43ad8079040a))) (q (q (w 0xf2066c2350142 0x7844b7867d0226 0x203455d403d8016 0x3842e38529007a) (w 0x40f180cd02f6 0x77c175863b192a 0xd9c18681a5010e 0x5c00e81af036a)) (q (w 0x18bc2e9403d80ce 0xf6033803d0a4a 0x26d417d82e70159 0x1e43978b3d0d26) (w 0x44c1b3830d035e 0x1d6c11a81b50142 0xf603381a5007a 0x602043c1a500cd))))) (q (q (q (q (w 0x1e1403c876f0a5a 0x242c5c681af0cae 0x8cc10a831703c6 0xd1467e82ff037a) (w 0x1a4434989bb136a 0x1d6c0898163078a 0xde439782bf010e 0x284056871b0002)) (q (w 0x8d412e82d1036a 0xf414f8299052a 0xf600b801d00ce 0x132c254898f0f4d) (w 0x5dc23684150182 0x13a4010801b0052 0x14b42c7899f0e56 0x1ac32b876f0302))) (q (q (w 0x28040c185fd0086 0x1fc34a89ad0cde 0x8ec0de8a830696 0x54c34889bb068a) (w 0x26d417f8cfd042a 0xafc0b88b130d26 0xa43e8831e8053 0xbfc1a581bd042a)) (q (w 0x2a0c1a2807f19fa 0x1a4434989bb136a 0x5c40a985fd1626 0x30dc3364029857e) (w 0xa2467380290996 0x61c000829d052a 0x5c00e803d036a 0x30dc0d784428053)))) (q (q (q (w 0x5c00e803d19ce 0xf414a80290996 0x30da014c017003a 0x2c43480438996) (w 0x7401e829519ce 0x10c6804067802e 0xa5467380670052 0xa601e8017003a)) (q (w 0x4b439c864512a9 0x15744df807b071e 0xbfc11681e3050e 0x14cc2d483fb068a) (w 0x1a4c31d89bb136a 0x44c1a88b730d22 0x1c41bc81050372 0x161c0ef829d0306))) (q (q (w 0x2bc2fa86210796 0x48c15f8163186e 0x7414a8ce7031e 0xa409d8001002e) (w 0x134c005803d038a 0xa54014818f186e 0x71400b801d19ce 0x5240914029807a)) (q (w 0x400581c50276 0xf41b38337020a 0x17cc59440678052 0x181c5e0406b8c56) (w 0x187c27e8525073a 0x3254633806b0c76 0x1e8c265879d1122 0x1fa444c888f113e)))))) (q (q (q (q (q (w 0x19f410581e3113a 0x71467381871496 0x40db8337061a 0x6bc01e836700ae) (w 0x5c00e802900ce 0x2f0430f40578306 0x148c292839d0c0e 0x904061863b09fa)) (q (w 0x7401e81c519ce 0x30840e84087802e 0xa044e8802f0406 0x21dc4408379010e) (w 0x339c1b3832f10d2 0x6bc0db808510f2 0xf40e2802900ce 0x5c00e80570016))) (q (q (w 0x28430d806a8143 0x21e443b888106ce 0x19c0d781b7010a 0x2c01e81c50052) (w 0x82c0f7402980ae 0xec44987cd03c2 0x60c005887b0fde 0x19e021803c80af)) (q (w 0x353c14a81af00ad 0x339c0da800100ce 0xa400b801d007a 0xf40e28029038e) (w 0x260c11589ce8053 0x42c0f1827f0326 0x1b3c4d68cfd1522 0x2c09d87670ec6)))) (q (q (q (w 0x15e00b801d13d2 0x64c0ca80fb03a1 0x5e46168283014a 0x17842f1852d08da) (w 0x17cc30d810900ae 0x6840ed80710bce 0x27a439c8c65061a 0x68c00b801d052a)) (q (w 0x2c0e2813b057e 0x13142508ae080af 0x15540c9819506aa 0x1874140802f0506) (w 0x76c0e2819d00e2 0x2c67381a118ca 0x5c00e8295007a 0xa0c6448cfe80cf))) (q (q (w 0x71401485ff0502 0x7414a800b0c3e 0x15c033803d002e 0x1b400083790596) (w 0x17fc0ed8123033a 0xf400581c50052 0x139c28d863680af 0x2abc38e87250e72)) (q (w 0x1a741a28aab0db6 0xa5c275892b038e 0x1c4259861b0c76 0x7740ce812700da) (w 0xa42ff81a318ca 0x30c00082bf045a 0x76c00b801d19ce 0x2c01e81c50276))))) (q (q (q (q (w 0x2c431b84e880cf 0x6ec142846d09e2 0x2a4408581e3095a 0x1b5c38e89b519fa) (w 0xa5c1a281c70db6 0xa540ce812700da 0x5c00e8c65061a 0x4ec15f80290bfe)) (q (w 0x19c005803d038a 0x48c02b822d0002 0x23d202bc03d038a 0x13c43a9863b00c6) (w 0x18e03b89fd09d6 0xe3c11783d70cc6 0x1ce40cb84b100f6 0x41c1af80e901da))) (q (q (w 0x49c0cc80e7093a 0x740a281c5033a 0x151c01e85f5002e 0xf5c031802a80cf) (w 0x27d403d8739045e 0x3c416780f5032e 0x157c1e5858700ce 0x68414b8621038e)) (q (w 0x5142fa8c370512 0x15c057818f06ce 0x74673800b0246 0x674093806d002e) (w 0xf40e280290bfe 0x28f4003804680af 0x11e00b801d0016 0xe3c15a849f0cc5)))) (q (q (q (w 0x11c2ab855503c6 0x1ac294880f084a 0x339c2f986190c56 0xa540ee803d036a) (w 0x203440d830d036e 0x2c403800106f2 0x694014881118ca 0x18e02b8017003a)) (q (w 0x11a414189d10061 0x18ec29485a704b2 0xa540e2857b03a6 0x694014880d036e) (w 0x187c02b8017003a 0x11a018c03d00c6 0xc40178bc7010e 0x6d40e28ce700c6))) (q (q (w 0xa540ee81db007a 0x740d2800b036e 0x482017c057002e 0xbc55f861b0a46) (w 0x77463281a5101a 0xa401e8017003a 0x10c600402f80ae 0xf402b802919ce)) (q (w 0x6940178017003a 0xbe1b1802980ae 0x5c00e880517fd 0xbc014835306ae) (w 0xa4202875e8063 0x740178031066a 0xda401a4031802e 0xd4c1ab8017003a))))))) (q (q (q (q (q (q (w 0x54412840358052 0xf603c875b030e 0x27ec18b81871005 0x78c00983bd12ea) (w 0xf420285d1192a 0x6d400082bf034a 0x5c00e8031006a 0xa41ac8357068e)) (q (w 0x10140704013805e 0x740178a310063 0x4c01482ef002e 0x179c2028620806b) (w 0xafc36b87610bc2 0xde455b81790a5a 0xd1c0008a8300da 0x63c0578017003a))) (q (q (w 0xd5c0098035038a 0xa5c017802906a6 0x4c01a81c5024e 0x4ea009c02906b2) (w 0xbe0058a15038a 0xd5c43482990061 0x74005802906a6 0x29840c54031802e)) (q (w 0x2cfc164811908da 0x2ca42f38001078e 0x1cc456a89a50c6a 0x6dc19a84cb00aa) (w 0x201c0a8888110ee 0x21a40188235034a 0x1f9c017835306ae 0xa41ac800b0026)))) (q (q (q (w 0x132c3168ad48027 0xd5c33681c50246 0xbe014801306a6 0x78c0c389d50319) (w 0x224464a88090116 0x31ec2e881a5062e 0x6d420287a30f8a 0x2b413588a3036e)) (q (w 0x21cc3368299005e 0xa41ab83530026 0x4e00b801d0016 0x5e00980970169) (w 0xf7a014c0130635 0x4c26b82bf04de 0xc66298820805f 0x147201ac0130a41))) (q (q (w 0x4c308403d8026 0x11e00986148087 0x16fa02ac0130b85 0x4c28f40578026) (w 0x19e00985c480c7 0x2952035c0130f1d 0x4c313406d8026 0x1de009897280e3)) (q (w 0x2bd203cc0131289 0x4c1df40858026 0x22e00986a0810f 0x1e2204bc0130f15) (w 0x4c28740a18026 0x2b6009863e814b 0x25f2057c01312f5 0x4c4a940b58026))))) (q (q (q (q (w 0x33600989628183 0x16f2072c013132d 0x4c36a40e78026 0x3be00989c081d3) (w 0x1dfa078c0130f19 0x4c68c40f58026 0x3f600989c881f7 0x276a080c0130e99)) (q (w 0x4c41141058026 0x42600989dc820f 0x285a090c01313dd 0x4c50f41238026) (w 0x4b6009856a824f 0x3da09cc0131285 0x4c21340f78026 0x52600984d68277))) (q (q (w 0xc620a6c0130a9d 0x4c0ff416d8026 0x5e600986c482ef 0x2de208fc013023d) (w 0x4c562417b8026 0x63e00982468303 0x2b7a0c9c01304bd 0x4c4e141998026)) (q (w 0x1be009806e8373 0xa6a0ddc01303f5 0x4c06341bf8026 0x71e00983d2818f) (w 0xf920f7c013060d 0x4c00741fb8026 0xb6009802c801f 0x7da01bc013006d)))) (q (q (q (w 0x2c44b840138026 0x4cc4d680ac83ef 0x4aa0ffc8cd0c6e 0x26d404b40ab8156) (w 0x80e248847a8257 0x21e2095c12b1521 0x81e553820582f2 0xa1443c85331455)) (q (w 0x75c103820d02f2 0x21ec44280050b32 0x2b42968994840f 0x84646988d50417) (w 0x1d140bc85810b25 0x8441168599015a 0x2212108c599045a 0x206c0b181490016))) (q (q (w 0x5640ce87f8844b 0x89466488850292 0x90c44e806111ca 0x9641168211048a) (w 0xd144ac80628423 0x63c0ac84f10862 0x6940d187f911e6 0x5220c7c8e5033a)) (q (w 0xafc0c7881b02c6 0x166444e800b110a 0x63e47288d5045a 0x5e644881791125) (w 0x27dc186812b040d 0x90c02e83e1045a 0x2ab40bc863104b2 0x8b42cc854303c6)))))) (q (q (q (q (q (w 0x2c0068011031e 0x4612c82430422 0x4464a85c90aad 0x84412c824306f2) (w 0x150c52286208023 0x96412182790c52 0x2dfc62383668257 0xe1c318812b1912)) (q (w 0x84410080111906 0x4ae12c824304f2 0x9a102c20510f5 0x12cc25289f10182) (w 0x15740a28c370e72 0x320c200862f1646 0x2adc061812b0022 0x964121821106f2))) (q (q (w 0x2a44102402780c2 0x22c3678367061a 0x78c100827902f2 0x166400880271266) (w 0x63c1088379045a 0x18c412c824300ba 0x460008259048a 0x9e44e80cd1135)) (q (w 0x91409a85c701c1 0x912030c01104b2 0x1846418401026a 0x3122008c2590022) (w 0x18640c881b143a 0x238a061c1b5030d 0xa640338b8d0ac2 0x1ea422085a50512)))) (q (q (q (w 0x239c1bc8c650362 0x4ae47580ad0eae 0xd1c5c68ac10aad 0x23941bc84611492) (w 0x21ec15f808b0cc2 0x4d60f188930002 0x7409581b511b9 0xc5c0f187cd026a)) (q (w 0xafc03b82ff061a 0x23ac04586cf10f6 0x2c095c8930002 0x298c59741458216) (w 0x238c0bcc52d0442 0x239c4728379064a 0x447580ad12c2 0x2d9a0c7c30d028a))) (q (q (w 0x2c43d42018ac2 0x63c0f18a91040b 0x404586cf061a 0x684408418f9126) (w 0x81e11b8199183e 0x11044dc860b00cd 0x6d41b388dd0512 0x7e467087a906a6)) (q (w 0x81c00e8c650362 0xafc54883170f9a 0x804471800b10f6 0x239c47288e103c6) (w 0x1d5c04586cf0d72 0x447580ad12c2 0x720fcc18f1126 0x89c10382118b4a))))) (q (q (q (q (w 0x2e342ab87cd03aa 0x80454888e3062e 0x1ae447388e506f2 0x2b44b0808b0d9e) (w 0xc2443d82bf11d6 0x40c7814503f2 0x5e400042079126 0x101409a801c82f3)) (q (w 0x238c5c68557044e 0x4ac10382f502f2 0x63c0fc830910f6 0x23ac0568961028a) (w 0x4ae47388e506f2 0x1ec0c281971021 0x204209ac14b0216 0x1ea419b81a30076))) (q (q (w 0x262c144829106ce 0x6642308347026a 0x51604586610d72 0xd240af89310fdd) (w 0x52419f86770c9a 0x74411686a901a6 0xa0461681f50492 0xa2410985a518ce)) (q (w 0x237c41b88a906f2 0x22c33082bf1156 0x740f185470002 0x3c3d440d39126) (w 0x3e0cb84d1013e 0x6ac4c885cb11b9 0x3c40883bd0076 0x42c178814b026a)))) (q (q (q (w 0x1d5c033801d071e 0x3e4738893015a 0xb7406e819f0be1 0x8ec2f085e50906) (w 0x3c0a481210b1a 0x157c0a280d300ae 0x78c01285570aba 0x22a41bc8a9105f6)) (q (w 0x17f447388e5106e 0x1b3c15f82f10256 0x296405687570116 0x151c44980010142) (w 0x1542468056801f 0x1da43888474804b 0x2d7424180dd00cf 0x942c685e10bca))) (q (q (w 0x524090823305b2 0x29640568757057e 0x120c033409f8142 0x16342f085e516ba) (w 0x31946a74025804a 0x92033c30d05a2 0x2b43ab82bf0466 0x27c06c80a114b2)) (q (w 0x2dcc00988dc804b 0x18ec259857b138a 0x353c2fa8c370c42 0x23846328367053a) (w 0x27e1bc8ab71156 0x27c2cc862902f5 0x20dc012833f068e 0x198415f85fd11ca)))))))) (q (q (q (q (q (q (q (w 0x1d5c05287250116 0xc342a38893015a 0x41bc8ab700ce 0xd9c1a98d4e804b) (w 0x94069c28918ca 0x961868379156e 0x7452d81350331 0xafc47282f5004a)) (q (w 0x224c000808b0d72 0x66c4c88d60804b 0x27ac0aa88110fde 0x15c2ce86750c92) (w 0x20dc454826d0092 0x366056875711be 0xb6406c85af1315 0x7ac0cc8461068e))) (q (q (w 0x85418686610d72 0x36604586cf05fe 0x27a069c30d01a5 0x2d742c6833f068e) (w 0x16642ce86570ede 0x7403380d300ae 0x15742af857d01b2 0xbfc0f182150aae)) (q (w 0x151c007830d004a 0x239446f883706f2 0xafc09585fd11ce 0x1c9404586610d9e) (w 0x29640568757014a 0x3e44980010142 0x74012c2270809 0x157c1e58b390b0e)))) (q (q (q (w 0x4ac47286210c46 0x18242f380ad12c2 0x296415f800f11c6 0x15e00088930142) (w 0x1c4a033c10b0321 0x158c23a8ba7042e 0x19c30f856f0a92 0x292406e801d180e)) (q (w 0x15c1868a9105f6 0x18242f285e70906 0x296400788e30a5a 0x2b405086cf12c2) (w 0x417882bf0116 0x22ac46f88a911c2 0x4ac44988e711ca 0x15e0eb8266801f))) (q (q (w 0x161a007c00f0409 0x21ca012c3cb004a 0x19e44e889b1672 0x23c44a881a30f5d) (w 0x1c9426584b31222 0x674009409f814a 0x29439284b30346 0x18ec275807081a7)) (q (w 0x34941ab85a701b3 0x34c07f8335065e 0x186c26284cf0966 0x289c5558c1081a7) (w 0x42c31d846d0156 0xd5c2d385e5131a 0x21f41ec82bf19fa 0xe340058335065e))))) (q (q (q (q (w 0x22bc47788950c02 0x132c267800101a6 0x26d430d830d098a 0x27e04f80970ec2) (w 0x1f9c055c5a706b9 0x2ac3df40d390d2 0xe3406982090226 0x49c08584b913e6)) (q (w 0x34c66c895c81a7 0x1bc060807109e2 0x3c0058335065e 0x186c26284cf0966) (w 0x27e26984cb013e 0xcbc60c80ab0cd9 0x22541c68071066a 0x12cc04f8899111e))) (q (q (w 0x132c30d84c5099e 0x984038409f801e 0x15c63440ab912a 0x1e840d687e680af) (w 0x304038844109e2 0x34e007888710fa 0x6b43cd814d0f2d 0x68c23240dd833a)) (q (w 0x5343ec40ff8412 0x6b406e895d12a2 0x1c427880ff033a 0x294392800f0182) (w 0x940cc801c81bb 0x179c3f8862102b2 0x180403785e1033a 0x3c15f80dd11e6)))) (q (q (q (w 0x25c3b084b301a6 0x254428840258002 0x9444f88950156 0x15c25980a50e4a) (w 0x9626584d3013e 0x227c44a828d1121 0x221c146887880af 0x68c409406f81ba)) (q (w 0x233401b814d1976 0x23d447987cf10fa 0xc24007805700de 0x2bf4623838f094a) (w 0x132c01285570aba 0x961bc84b309a6 0x1e82037c2bf0331 0x8b40bb409f83de))) (q (q (w 0xf3c58a88850592 0x25c41fb841f0746 0x2a54085807b15ae 0x2e2c403887912be) (w 0x27840db8527034a 0x21dc4408abb014a 0xf32069c8730fce 0x13c443d40dd8702)) (q (w 0x34c43e84b300e2 0x3fe0d780d38fce 0x2ff2095c44d0c75 0x21f40608425051a) (w 0x39a09ac4b301fe 0x3f20a2c89504c2 0xffc31d414b8112 0x7740ed85fb071a)))))) (q (q (q (q (q (w 0x18ec24985a316f6 0x5041e08a47095a 0xa946a58339028e 0x76c17881c506ae) (w 0xbe20a0c5a303aa 0x201a0a3c2fb117a 0x5e6439887b0372 0x19b4680816300dd)) (q (w 0xbe017818082f7 0x12cc0c7c4250181 0x2e9a0c8c0ff10fa 0x342a0cfc88110ee) (w 0xb7c13d80a30ba6 0x26fc57e833d07f6 0x151c440887710f2 0x6ae1c38381084a))) (q (q (w 0x221c3d085a116ed 0xde40d5842f0862 0x3fc43e80c1084a 0x64441741ab8966) (w 0x67406941d190f2 0x14d401081f283af 0x21cc0bc8569019a 0x22140f38255071e)) (q (w 0x74435388830592 0x10f45ca888710f2 0x6b43d084410862 0x304069887510fe) (w 0x1c427784ed0322 0x2944f080970e66 0x3fc43e819f1116 0x75c40384b310f6)))) (q (q (q (w 0x3740d380d28323 0xa3a06ec19101fe 0x10c444388790356 0x30406e87a10882) (w 0x3fc43e88810966 0x137a0cfc1910702 0x10f4276876109b6 0x304038809702ee)) (q (w 0x221443a887f0592 0xd44ff89a083a3 0xddc43c8431011a 0xde44b581d10a8e) (w 0x17f41f3838710ae 0x21a4156813483a3 0xa9c2d0812b06b6 0x21f443b842f110e))) (q (q (w 0x34c281838101fe 0x5da095c4250322 0x22144b581ab0592 0x4d642b8191079e) (w 0x1664442896b0415 0x4d44df84071106 0x1cc212812b10f2 0x67c25981d10f42)) (q (w 0x215c069850310f6 0x30407f887d0322 0x1ce07f887d0966 0x13a42ee81771109) (w 0x58c025804d068a 0x6e40508a011376 0x71c5ca80988257 0x43409586550c92))))) (q (q (q (q (w 0x6e409384ed0222 0x209c43f80710182 0x3fc43e84b310ea 0x21cc403807304d2) (w 0x4d643d84d30f86 0x109406e841f0231 0x201c0dc807b0182 0x3fc43e887b10e6)) (q (w 0x19220c8c4b3026a 0x1e841e78b9503f6 0x13b400f80dd0322 0x21ec0dc81270256) (w 0x21cc09a80710182 0x209c43f84b3100e 0x37607f887d10ea 0x2f6443c819b013d))) (q (q (w 0x37443e88810966 0x27e06980ff00e6 0x21e40cb84a51675 0x3040f7842510d6) (w 0x21f4259819b0f42 0x5a407f807304d2 0x1ce06980dd013e 0xfa04fc761012d)) (q (w 0x2b4c2aa88d1071e 0xfe2a0853f11fa 0x1c841c78b2f1219 0x362069c38b16fe) (w 0x34c25985430a8a 0x2b44d6803f0a5a 0x25c399800f1202 0x42a080e1120a)))) (q (q (q (w 0x4840ac87f4807f 0x401f834706b2 0x22042a080e1001e 0x52a01fc8990016) (w 0x2c6458a40d38522 0xf3c236807b172e 0x1d459b845302da 0xd1c116863b09d6)) (q (w 0x5ec0908149003a 0x58c0508a010002 0x77c600889911c2 0x15140ec83850a7e) (w 0x22042a1854103ba 0x69401f88ef0016 0x1aa03ac03f11de 0x6940da8c01030e))) (q (q (w 0x22040ee81d903be 0x36601f88ef0016 0x3640d281b700b1 0x23bc0ee81d903be) (w 0xfe03a88d1007e 0x202202cc1f1050d 0x11b450e85e5057e 0x206400080970ec2)) (q (w 0x1bf203ac00b100e 0xfc1bc899d0662 0x36419489d081b3 0x4c45b285d703e2) (w 0x155409480330446 0x3cc03a837915fa 0x1d625384a30016 0xde45b283290249))))))) (q (q (q (q (q (q (w 0x2a40f88b1481b3 0x36609480d9041e 0x274206ecb65041d 0x108c03280dd053a) (w 0x20c406c8a370136 0xde400581290066 0x128c2538b7f070e 0x16605480588067)) (q (w 0x278411481a71625 0x4c402c801d014a 0x3cc03a810b000a 0x1660058033094e) (w 0x14b404b82bf1871 0x20a439386f1105a 0x11b402c83e3162e 0x129c5bf838701e6))) (q (q (w 0xde40198afd0946 0xff2019c0010016 0x129c085806b00f6 0x140e4405980ea) (w 0xcc079800b00b2 0x13a202cc1a50067 0x23743f8889502b2 0x1d6271865c80cb)) (q (w 0x30460784f11451 0x10940e2807500ca 0x196052871d0842 0x6740328a371061) (w 0xe1c1f180a70346 0xf3c02c846d16fa 0xcc08d84a70066 0x129c0ca842280b3)))) (q (q (q (w 0x1bec019c03300b2 0x19601f80ea80b3 0x25c203ac03f10b5 0xfc5f6409b807e) (w 0x2a601f8bd2814f 0xb7a06cc03f1585 0xfc59440dd807e 0xfe01f81f681c3)) (q (w 0x9cc04687931199 0x3d435c81e30e7a 0x743d582370116 0x23cc144829f055e) (w 0x2e4a075c8950016 0x55407486490692 0x7ac03782bf02ae 0x20ec00080ff83ca))) (q (q (w 0x2c43e88ed115a 0x22e4074411b803a 0x46c00082bf1522 0x25c4da801d11e6) (w 0x46e5ed800b10fa 0x496005814110f9 0x319c02e8a571539 0x202dc24500b6)) (q (w 0xa0402ec1e31522 0x49404b89b500b6 0x46c005887d061a 0x2092c0eb112a) (w 0x2972041c3470106 0x21f40458083038a 0x46c09283670016 0x7fa041c89501d6))))) (q (q (q (q (w 0x27a414180eb80f6 0x225208dc8f30346 0x176005887d00ba 0x174075c0eb0509) (w 0x23d404b89b50346 0xbf4085803e80bb 0x174058828503c6 0x2c43e8097136a)) (q (w 0x8346178074807f 0x295a02ec0b1050a 0x83417e800702de 0x17407581e304fa) (w 0x67408d8241007e 0x21f404b89b50346 0x23cc04188f50016 0x18dc099400783aa))) (q (q (w 0x27a414188cd00f6 0x26c44da800700b6 0x21f40d180a5012e 0x23cc04188f50016) (w 0x26d46948bf6800f 0xafc03b809714ae 0x2c43e8001112a 0x204062403f8162)) (q (w 0x8640e780690ca6 0x154548810f0b3a 0xb44000803919fa 0xf6433889b50ea6) (w 0x29404b80870052 0x1ce41448299052a 0x2254041800711ea 0x1f3c3d5803f119a)))) (q (q (q (w 0x6740d081a30fe2 0x23cc47688ad1076 0x2112003c00b10fa 0xa6401483d90abe) (w 0x29741868c650512 0x9d4003800b10fa 0x20c47a81a30306 0x23c44c086528053)) (q (w 0x5541198ab7039e 0x48419f83d9009e 0xa41b3834706a6 0x1f3c3d58313061e) (w 0x6840d18a5d04ea 0x60c47688ad1076 0xc340ce87f118ca 0x198405289b1000e))) (q (q (w 0x23cc04188f50116 0x2c43e82bf06f2 0x99453e4029912a 0x3224310403999ce) (w 0x30dc2fa80250dee 0x23344e7803907b2 0x297400082bf0052 0x20c04586610346)) (q (w 0x21f41348c65112a 0x1e003830d0016 0x9644a812711b9 0x18041a5801516b9) (w 0x20ec15f807f0242 0x4478889511da 0x26c58486530ed2 0x54454a807b00fa)))))) (q (q (q (q (q (w 0x6a40d887f10f56 0x45c08a81130f9e 0x1d8433080250216 0x25c04589e10e66) (w 0x21f4456883b014a 0x1c40988950016 0x6c422d87aa802b 0x944f081130f9e)) (q (w 0x2254005887d014a 0x1c4098015119a 0x4f4182813e800f 0xcc6c4401587e2) (w 0xa62598025968e 0x27c1b7837114e9 0x25840564033911a 0xfe26580248073))) (q (q (w 0x21d2019c0330001 0x192019c0330016 0x1561d080250986 0x62a02dc21903e5) (w 0x33ba02ec09102c2 0x2d2032c033021a 0x12ac2f240698226 0x13b459640758a92)) (q (w 0x2c2203bc03309de 0x2060198017009e 0x1a7c08b821d05f5 0x5dc2c8824f047a) (w 0x2a1c29685db09c2 0x25c39989b50142 0x27e019815d02c2 0x10ac02e8b09019d)))) (q (q (q (w 0x294060807113c2 0xebc01b40ad8066 0x3160198515019e 0x3ae17d89d70311) (w 0x1da087c9790079 0x11c01e82d7076a 0x1a3c3ba87230086 0x62403c80eb0d26)) (q (w 0x1de01982388087 0x194a001c0330005 0xcc32a40798066 0x496019837a8237) (w 0x1bd2094c03313d9 0xcc324412b8066 0x4ce019864c8263 0x217a09ac03310c9))) (q (q (w 0xcc11e414b8066 0x55e019856682ab 0x2c220b4c0330e59 0xcc27b416d8066) (w 0x596019816482df 0x35206fc03301bd 0xcc08f40d58066 0x2660198098823f)) (q (w 0x71a0bdc033037d 0xcc01641878066 0x33e01980ce805b 0x3fa08ec0330239) (w 0xcc00a40ff8066 0xce0c181e0802b 0x16920c8c00b1715 0x2f7c01241958aea))))) (q (q (q (q (w 0x1ec403787a2832f 0x27840c5896515ae 0x4a20cdc01d014a 0x1b4160819f8262) (w 0xe45b3406d85f6 0x6427780d48073 0x4f401e8035076e 0x1b343428725027e)) (q (w 0x277c17d80eb0092 0x58400a40498226 0x268c01e80350032 0x2784392813f0312) (w 0x21200ac1130d0a 0xb1c0b084ef0bb6 0x19fc35e8131024a 0x35c24781030cf6))) (q (q (w 0x4fc09e83bb0036 0x1b406f401985ae 0x58401084ef076a 0x6244d1803d006a) (w 0x1a04343868f0e52 0x11c17e82d70032 0x543bd86cd0dba 0x5625f81130092)) (q (w 0x67a00cc02d0415 0xfa4026846f0976 0x2cdc283803d00c6 0x278438e87250316) (w 0x78c17c401b89e2 0x8b41b38281061a 0x1b6c5418345068e 0x61a026c2bf0d9a)))) (q (q (q (w 0x434413887f0236 0x17408083c90222 0x46a036c0a513c2 0x1ac05a809502ba) (w 0x209c43f818700ca 0x21605289e100ba 0x2d404a815d0261 0x278402e806500d6)) (q (w 0x12d40384065814a 0x12d409440d58252 0x278402e816d015a 0x4cc37c40d7814a) (w 0x22540be808a81d7 0x164551410191e6 0x1f1403787d680b3 0x206c089802e8207))) (q (q (w 0x2022017c10300de 0x74081802f00d2 0x12bc05384b0805f 0x29e07788e480d3) (w 0x4e2081c1a90ff1 0x54c27880b51722 0x206c47281a90ff2 0x8fa088c4d30342)) (q (w 0x1e433a86af17f6 0x1fc025834b02da 0x45c08a81490242 0xafc2858a9502a2) (w 0x23fc423889d0206 0x68440d800b110a 0x22c33086cf089e 0x1fe00081111236))))))))) (q (q (q (q (q (q (q (q (w 0x1b3c03d80c905fd 0x48a064c08b00d6 0x206a081c0c1125a 0xc5c08141119346) (w 0x2c4428d2d0207 0xa7c48b807f0fae 0x6b43d88441122e 0x1c406084f10ff2)) (q (w 0x2c4088413991ca 0x1f5c005888500f6 0x67440d411180fe 0x39c3fc80cf00ca) (w 0x23542178187014e 0x12f447288ff108e 0x1f5c25f8d2b122e 0x832032c13900fe))) (q (q (w 0x2c5598b4f1776 0xa1461b80d8827b 0x2944f08111027a 0x12fc48d8065004a) (w 0x1fc3eb81390966 0x13141bc80dc80cb 0x376032800b004a 0x67409b81a30025)) (q (w 0x454882bf05fe 0x34b444e814d1036 0x7b42fe807f0fae 0x1c8c4728885121e) (w 0x7404586cf010e 0x37600580dd00ca 0x29c21881a30f61 0x1b440d819d0ff2)))) (q (q (q (w 0x1fc3eb800b11ca 0x19400e80dd11aa 0x58c15f804280cb 0x206c08980150092) (w 0xc5c47f8847033a 0x246c25f800b110a 0x1fe403f87d700ca 0x13c4038401591ca)) (q (w 0x19448d84bf11ca 0x5603f87d7002a 0x332021c15d0169 0x5da011c0210046) (w 0x2372024c04f00a2 0x57c0c0404f9282 0x7d435481330122 0xafc67e82ff062a))) (q (q (w 0x2a42028c08b0d9e 0x11e2af80471296 0x242a032c43b0181 0x47c43d406d81f6) (w 0x21fc41388730fce 0x39c20584e680ff 0x1fe03f887c8123 0x228c439850901ad)) (q (w 0x294392813b112e 0x262598008814f 0x1afa053c0a71129 0x11a06bc2c502d2) (w 0x2bf45cb84b303c6 0x1cc0124047804a 0x3765b5866280e7 0x30422789b10011))))) (q (q (q (q (w 0x26218808b014a 0x3ee29c853b1609 0x62a088c1170319 0x13c4048413780fa) (w 0x2242048c0a50e3a 0x254088413982d6 0x7ec02e8130812b 0xf5c4f080c50726)) (q (w 0x294060803701ce 0x226c4488139113a 0x187a088c8971056 0x11b45ad413d8386) (w 0x2c4a09fc17f0806 0x2944f081af0186 0x21e40c88872829b 0x2c05289e1029a))) (q (q (w 0x2c4c0d687a8829b 0x278407b80bb078a 0x6c408c40bb814a 0x21cc04281b90f86) (w 0x21643e887b10f2 0x1b7c06c82d1069d 0x1c0b682830122 0x740de822d049a)) (q (w 0x2e940a4812100f6 0x27840b181b900ba 0x7140078091814a 0x47c0d487ec81ef) (w 0x233c46688330f96 0x2ec08980f71196 0x1f1205dc001029a 0x1e8c0c380f78362)))) (q (q (q (w 0x225c0218a4d0236 0x2944f0805d1056 0x104076871682a7 0xcdc31a84ad171e) (w 0x2b43e284b31742 0x2540a9810b0226 0x20ac44a88931122 0x27840a680bb112e)) (q (w 0x840284041814a 0x355c02f815b106e 0x2d409381fd05fe 0x2944f0818300d6) (w 0x8615f8097136a 0xc44297806f028d 0x233408f834f0396 0x1aa404888db119e))) (q (q (w 0x5b409980790dbe 0x4840de824d0096 0x151c0b181b90292 0xafc04b8761136a) (w 0x1ea2025c117022a 0x232c01d80090362 0x2c010804b11ba 0x104000814d0a8e)) (q (w 0x4c406780d48013 0x25402e80a70086 0x224c44885090276 0x225c41588a3112a) (w 0x1c8c4f080410012 0x5340058087014a 0x2400580848013 0x6a43de4009829a)))))) (q (q (q (q (q (w 0x6c43d140218fc2 0x6e40d4803a8083 0x42c04d807b0016 0x13b421e819e8097) (w 0x12c44987a302c2 0x5cc08b81150146 0x2be423680970ec2 0x13c060807107e2)) (q (w 0x27840c5809d035e 0x42c04d807b014a 0x12e00480250966 0x27402581ad0165) (w 0x343b989e100da 0x65c2cd8087014a 0x1ec01284b30306 0x36004810b0136))) (q (q (w 0x12cc210818f009d 0x1ec01283a100aa 0x24025c06b016a 0x26143e2400d801a) (w 0x26c269807b0076 0x12c0858113004a 0x2944f080090016 0x240058073001a)) (q (w 0x6a401940098002 0x5600a88f2801b 0xae41a780790dc9 0x94c049808f01b6) (w 0x5c409389e50376 0x21ec10f81790416 0x60c441882700fe 0x2c0458661046e)))) (q (q (q (w 0x292460f404b8012 0xafc03789e5009f 0x26d435c86610096 0x2400580970116) (w 0x740008015046e 0x4740d487c28097 0x6b43d0895100fa 0x49c0828723003e)) (q (w 0x60c043807f02f2 0x209c43f804b000e 0x2c10f887b110e 0x28bc0d487d480a3) (w 0x1784241847480ab 0x58c007405d8bca 0x47c0d487f680bf 0x23ec42188e30faa))) (q (q (w 0xd3c00d805c80db 0x1b7c3b4871316ba 0x5b4001853d05ba 0x9340de823b0bc2) (w 0x48415f81490a5a 0x45405280970ec2 0x1b400080b5022e 0x14402f80b50226)) (q (w 0x12c00380150012 0x12e25d80648037 0x1c5402e852d00a9 0x45c08980210296) (w 0x54415f80090306 0xbfa010c15b02c6 0x1d8401080c91072 0xafc14f8097136a))))) (q (q (q (q (w 0x2ba010c01b002a 0x62c03d8283045a 0xafc010804d13c2 0x87a010c01b053e) (w 0xec41b5404d8016 0x3345b3847d07da 0x78c054820b02ee 0xa0c14280b7045a)) (q (w 0x2d3403d801f0232 0x1ccc02680b50316 0x1e84052809713c2 0x220c43b887f0592) (w 0x54004800b0042 0xea010c01b053e 0x2006c00b001a 0x187434b40218042))) (q (q (w 0x2d3c63b89f71566 0x4408385d1068e 0x1ec1418285045a 0x2c05289e10316) (w 0x82a008c009053e 0x7143ff403b9482 0xbf40d681b104b6 0x26d403d82a103c6)) (q (w 0x58c006809700d6 0x1fa006c01102a2 0x8400681ad0016 0x58c027400d8036) (w 0x8dc005806f057e 0x22c35c8097136a 0x4600e80010012 0x21e2010c38f00d1)))) (q (q (q (w 0x13400b819b017e 0x7411b820b0b32 0x2c00480111106 0x136008804c809f) (w 0x36c16a80d70315 0x6640dd80b513c2 0x209c027804d014a 0x54006801d0022)) (q (w 0x5ba006c01b0016 0x2ed40b28413075e 0x2244088813900ae 0x21c3918895112e) (w 0x61444f80a51362 0x21cc08a81170236 0x20ac44e82b30092 0x2d9c1d883948023))) (q (q (w 0x6e44e889b004e 0x13840e6815502ed 0x17842f2805d013e 0x44204801b05ee) (w 0xc09987130df2 0x20ac44b8117022a 0x1d8439988731136 0x22741598049012e)) (q (w 0x2254088800e8007 0x2532008c009001a 0x137427680cf0976 0x26409889510196) (w 0x224c09a80430eda 0x1ac01180110812 0x225c15980490006 0x227444a889b1056))))))) (q (q (q (q (q (q (w 0x25c3b080870e46 0x3444f80090016 0x102001c00104d2 0x44c3e2889101e2) (w 0x2c4398003016a 0x840134011801a 0x82c03c80d08037 0x364116804505a2)) (q (w 0x7a4142828714be 0x225c008801b03c6 0x227c44e889b1056 0x2d408a81170216) (w 0xc0c5807b10e6 0x2c00680a513c2 0xe52001c0010012 0x4608b811501d6))) (q (q (w 0x24c16082b700ed 0x25c4da806b05fe 0x44c4d487c48037 0x159445180190036) (w 0x19c01382010abe 0x1ccc44e882b112e 0x2c43981ed012e 0x3da00cc0091136)) (q (w 0x226c06987a30226 0x7400588730012 0x6e006889f0006 0x24c04782d301bd) (w 0x2d403582ff05fa 0x740f680190036 0x26d4439889b0006 0x227c004800b012e)))) (q (q (q (w 0x5840cd4003801a 0x20ac20480e30022 0xaa00cc00b10e6 0x34f4056817b0a2a) (w 0x225c0c180191122 0x26c444e88951056 0x157c1348003014a 0x21cc0f680270762)) (q (w 0x25c39980671136 0x3400480010016 0x44024819a8033 0x2274415840901c6) (w 0xec42af82690566 0x226c43981ed004e 0x2c04b873300ce 0x5bc06340118012))) (q (q (w 0x59408d86bb0526 0x12411880810436 0x34f400b812d01fa 0xec400c80111122) (w 0x60c0f68067004e 0x225444d882b112e 0x16ac04b8733113a 0x2400082b30006)) (q (w 0x344398115022e 0x5042d240118016 0x5bc029811a802f 0x1664073820b0b22) (w 0x157c2ea85d1084a 0x78c0138b670762 0xa7c0d487e9002e 0x4543e28011003a))))) (q (q (q (q (w 0x20ac44b81170226 0x227444a88731136 0x28454380970e66 0x415980030016) (w 0x1e8a008c00d0012 0x34f4044855f01c6 0x240c1800b00ce 0x8b401d8b66802f)) (q (w 0xa7c142828303c6 0x1ac03d8017003a 0x227444d80010022 0x2400680970e66) (w 0x53c09b40038006 0x2d40618002801b 0x5e0d780028023 0xff40f880051629))) (q (q (w 0x16c2a440058016 0xe3c35582c9019a 0x43400280790002 0x3403d801f15ae) (w 0x1f9c3d087c312ca 0x220c413888502f2 0x2d400889e10e66 0x2c00480a5012e)) (q (w 0x6dc0da81830066 0x6e2002c0170006 0x44439887b0232 0x5c01981b7000a) (w 0x1c2001c0030016 0xb453640058052 0x2064030852d03da 0x28454380970e66)))) (q (q (q (w 0x2611b8801102a 0x8dc18180bd0259 0x466ac8056801b 0x4ac2f5859d0cad) (w 0xfac2f08485160a 0x2ed42b0804b1532 0x208415f8a1d051a 0x20244078819103a)) (q (w 0x29439288151002 0x1d8439980870ea6 0x5e0508a87012e 0x17942f3846d0279) (w 0x287425985e10033 0x206440e82bf051a 0x25c3b08809101e 0x4f4236894c8037))) (q (q (w 0x3745c2401f8bfa 0x1dac00f85e701ca 0xeac09481250e22 0x12cc24283eb027e) (w 0xacc02b8139176a 0x1c944d88897113e 0x2a1c04b8761014a 0x6c00b401f8142)) (q (w 0x6e3618976802f 0x26c44088949018a 0x402010c815014a 0x7454987ab011a) (w 0x9e6ac80aa8047 0xa600180831025 0x24ea009c013021d 0x952015c4b3004a)))))) (q (q (q (q (q (w 0x9440c8a1d0ac2 0x254424284f90966 0x6a43cd87df0196 0x1c9440a84090362) (w 0x12c04b8733014a 0x2062016c003103a 0xc418b8221133a 0xde4410802d0f76)) (q (w 0x3132016c003103a 0x2d440178425079e 0x6b43ef83bd01de 0x29438e88090362) (w 0x33ea017c0031022 0x9420188190bce 0x12cc04b87611902 0x2074017879b12a2))) (q (q (w 0x2943928809057e 0xb60018813005a 0x1bc1e78aaf0039 0x3bc0ac8b51084a) (w 0x1c740138c0f181a 0x32c3d1402f814a 0x3ba019c89f04c2 0x14b447187f712b6)) (q (w 0x9420185e70bc2 0xafc04b87611902 0x4c259802f0066 0x68400a80a50e4a) (w 0x4e016819d0346 0x2a4c11b80ff01e9 0x20ec3f88007003a 0x67400988ed112a)))) (q (q (q (w 0x4e00a802d0346 0xc00981a91685 0x1eec25e8020804b 0xa3400b8547004a) (w 0x1b24073880f103a 0x5400180131026 0x96206800e802f 0x446068d55127a)) (q (w 0x30400a819d0342 0x4c00b81a30e72 0x1fb4077800e8023 0x5c0d18739033a) (w 0xe3c0b3402d8026 0xce25987ef0cc6 0x238c29680190c11 0x7c15f8033081a))) (q (q (w 0x25c3b080a51362 0x51200cc0c10966 0x12f400d401f8e72 0x1fbc3dc83d7018a) (w 0x30407380a51362 0x642a3801f004a 0x540ce81a101f6 0x68c39c80870ea6)) (q (w 0xb40088013002e 0x1ce4073819d12f2 0x4600980170346 0x4400380231199) (w 0x400980170346 0x2d9c3028a90800f 0x178414f85a503c6 0x2450e82bf003a))))) (q (q (q (q (w 0x22c36788191012 0x200c04b87610e66 0x4004c0030282 0x9a008c007002a) (w 0x2da009c007038a 0x5e005829f0162 0x74037800d13a5 0xd442a8425002e)) (q (w 0x1ae4009802f007a 0x54052808b0e4a 0x440ce81a30342 0x360008007038a) (w 0x2ce410582891481 0x7ba009c2370606 0x663d188911ab2 0xe427c831102ad))) (q (q (w 0x303424282330286 0x304090833f1276 0x166421283470382 0x301c57685d513ee) (w 0x78c1068b4f1522 0x2c14f85a5032a 0x5040ce80150006 0x2a1c04586610d9e)) (q (w 0x29439281090142 0x1c0e28019057e 0x3400881a10346 0x4c0ba87f68037) (w 0x6c00e806f01d2 0x22c35c819d002a 0x1c9408480970e66 0x71400c82bf014a)))) (q (q (q (w 0x440d081a3000e 0x7bc3f6400d801a 0x2008c7991452 0xaec091400d801a) (w 0x1eec18b81c50062 0xc0a088030352 0x2e40024013800e 0x8403140058006)) (q (w 0x151c3cd8431025e 0x6640780a50e4a 0x6c43dd80310205 0x203c2848019055e) (w 0x540528725000a 0x50440181c5001a 0xc00987df000e 0x262400b8b64800b))) (q (q (w 0x2c01580c1084a 0x6840e283790a8e 0x36003800d000a 0x4242788c0f0325) (w 0x294392800d0022 0x6740d181a1038a 0x1c0148007000a 0x33f40858074800b)) (q (w 0x22c3678a1d057e 0x404b87610e66 0x1eec18b82210966 0x20644108561036a) (w 0x6940018809103a 0x74c0704007800a 0x20342658059178e 0x3cc101400d8006)))))))) (q (q (q (w 0xe3c26584af0952 0x3440784330cc6 0x206c0db879b1022 0x2944d88003103a) (w 0x14003800d834a 0xc004881a800f 0x140d280070002 0x261bc899c800f)) (q (w 0x11b41bc80f90951 0x32c420784e9071e 0xef4004880f1292 0x26c438e81af1022) (w 0x14404881d014a 0x222a004c003000e 0x110425f8887038a 0x13c400580ef00e2))) (q (q (w 0x6743f3887d10f6 0x6843e181a30f42 0x2c0028003100e 0x208418b8046800b) (w 0x43dd8379007e 0x1c0018809036a 0x1e00281a5000a 0x2600281a50011)) (q (w 0x1bc0f182630421 0xc5c1de80011522 0x20840d781b50f76 0x22c36788091036) (w 0x240a080050006 0x4c005034a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,114),(1,31),(2,224),(3,1695799),(4,2031671),(5,183),(6,136905305669857),(7,1966170),(27,481935193277063238),(69,432),(82,428),(217,123707272380446),(226,2040049),(444,227),(478,86871888060443),(628,1558295504352788506),(695,5570617367),(871,3547447),(910,3514715),(1188,86866720808990)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2261234 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (w 0x15bc0d783bd09d1 0xe3c2ae81e305fe 0x22c01b871d0d9e 0xafc0078949014a) (w 0x1e6c219800106f2 0x202440d880f103a 0x69400280070006 0x2400281b7001a)) (w 0x140d98009038a 0xb0006 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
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
  intro h31 h55 h59 h61 h80 h95 h96 h107 h109 h111 h123 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u126 (R u125 Z3151 125) 126) 127)
  have u117 := (R u127 (R u126 (R u125 Z3152 125) 126) 127)
  have u93 := (R u127 (R u126 (R u125 Z3154 125) 126) 127)
  have good : Claims4 f s2261234 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3961,(R u1 Z12 1),(R u1 Z12 1)⟩,Z961,(R u98 Z1943 98),Z3084⟩,⟨⟨Z304,Z4043,Z304,Z304⟩,(R (R Z1177 u95 95) u119 119),(R u34 Z2122 34),Z3432⟩,⟨⟨Z472,(R Z4144 u117 117),Z472,Z472⟩,Z1375,(R u126 Z2374 126),Z3680⟩,⟨Z722,(R u98 Z1735 98),Z2691,Z3868⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3979,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z998 82),(R (R Z2009 u111 111) u119 119),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z335,(R (R Z4062 u93 93) u121 121),Z335,Z335⟩,Z1218,(R u107 Z2198 107),Z3493⟩,⟨⟨(R u107 Z548 107),(R Z4165 u121 121),(R u107 Z548 107),(R u107 Z548 107)⟩,(R u96 Z1421 96),(R Z2460 u16 16),Z3756⟩,⟨(R u96 (R u80 Z809 80) 96),(R u107 Z1789 107),(R u126 Z2793 126),Z3901⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4003,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1052,Z2031,(R u63 Z3269 63)⟩,⟨⟨(R Z374 u16 16),Z4096,(R Z374 u16 16),(R Z374 u16 16)⟩,Z1251,Z2243,Z3564⟩,⟨(R u80 Z597 80),(R (R Z1470 u31 31) u61 61),(R u98 (R u82 Z2583 82) 98),Z3801⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1827 98),(R Z2882 u55 55),Z3922⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4024 u109 109),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1119 82),Z2056,Z3339⟩,⟨⟨(R u1 Z424 1),(R Z4126 u109 109),(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1316 82),Z2294,Z3601⟩,⟨Z633,(R u96 (R u80 Z1644 80) 96),Z2652,Z3837⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z1901 u117 117),(R (R Z2934 u59 59) u61 61),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3965 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,Z965,Z1958,Z3089⟩,⟨⟨Z308,(R Z4047 u121 121),Z308,Z308⟩,Z1182,(R u34 Z2132 34),Z3445⟩,⟨⟨(R Z511 u66 66),(R Z4148 u121 121),(R Z511 u66 66),(R Z511 u66 66)⟩,(R (R Z1392 u95 95) u123 123),(R u63 Z2390 63),Z3686⟩,⟨(R (R Z747 u16 16) u31 31),(R u98 Z1740 98),Z2697,Z3882⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3984,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1010 82),Z2015,(R u126 (R u125 Z3208 125) 126)⟩,⟨⟨Z342,(R Z4083 u109 109),Z342,Z342⟩,(R u96 Z1225 96),(R (R (R u107 Z2217 107) u111 111) u123 123),Z3500⟩,⟨Z555,(R u96 Z1427 96),(R (R Z2482 u111 111) u128 128),Z3764⟩,⟨(R u96 (R u80 Z815 80) 96),Z1795,(R Z2802 u117 117),(R Z3908 u109 109)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4008 u117 117),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1076,Z2041,Z3317⟩,⟨⟨(R Z379 u16 16),Z4100,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1264,(R u107 Z2254 107),Z3575⟩,⟨Z615,Z1506,(R (R Z2615 u55 55) u59 59),Z3810⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1837 98),Z2898,Z3927⟩⟩,⟨⟨⟨Z249,Z4028,Z249,Z249⟩,Z1129,Z2060,Z3366⟩,⟨⟨(R u65 Z437 65),(R (R Z4130 u109 109) u121 121),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1328 82),(R Z2302 u61 61),Z3620⟩,⟨Z646,Z1659,Z2656,Z3842⟩,⟨Z926,(R u34 Z1906 34),Z2968,(R Z3945 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3971 u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,Z970,(R Z1982 u55 55),(R Z3094 u59 59)⟩,⟨⟨Z315,(R Z4053 u93 93),Z315,Z315⟩,Z1192,(R u98 Z2145 98),Z3462⟩,⟨⟨Z517,Z4154,Z517,Z517⟩,Z1398,(R u63 Z2402 63),Z3697⟩,⟨(R u80 Z751 80),Z1752,(R (R Z2721 u55 55) u61 61),Z3886⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3992,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1027,Z2020,(R u126 (R u125 Z3212 125) 126)⟩,⟨⟨Z346,Z4088,Z346,Z346⟩,Z1231,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3538⟩,⟨Z559,Z1436,Z2512,Z3786⟩,⟨(R u96 (R u80 Z820 80) 96),(R u34 Z1802 34),Z2872,(R Z3913 u117 117)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4012 u121 121),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1089 18),Z2045,Z3323⟩,⟨⟨Z402,Z4107,Z402,Z402⟩,Z1288,(R u107 Z2258 107),Z3582⟩,⟨Z621,(R u96 Z1538 96),Z2624,Z3823⟩,⟨(R u82 Z902 82),Z1854,(R (R Z2907 u119 119) u128 128),Z3932⟩⟩,⟨⟨⟨Z281,Z4032,Z281,Z281⟩,(R (R Z1151 u31 31) u55 55),Z2074,Z3397⟩,⟨⟨(R u65 Z446 65),Z4135,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1341,Z2333,Z3637⟩,⟨Z671,(R u34 (R u1 Z1669 1) 34),Z2671,Z3854⟩,⟨Z937,(R u34 Z1916 34),(R Z2991 u62 62),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3975,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z974 18),Z1991,Z3112⟩,⟨⟨Z323,(R Z4058 u93 93),Z323,Z323⟩,(R u96 Z1213 96),(R u98 Z2154 98),Z3467⟩,⟨⟨(R u107 Z542 107),(R (R Z4159 u117 117) u121 121),(R u107 Z542 107),(R u107 Z542 107)⟩,Z1410,Z2456,Z3735⟩,⟨(R u80 Z804 80),(R Z1772 u43 43),Z2753,Z3896⟩⟩,⟨⟨⟨Z146,(R Z3998 u109 109),Z146,Z146⟩,Z1039,Z2027,(R u126 Z3222 126)⟩,⟨⟨Z352,Z4092,Z352,Z352⟩,Z1242,Z2239,Z3543⟩,⟨Z585,Z1444,(R u34 (R u18 Z2557 18) 34),Z3792⟩,⟨(R u80 Z825 80),(R u34 Z1813 34),Z2877,Z3918⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4018 u93 93),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1109 82),Z2052,Z3331⟩,⟨⟨(R u1 Z417 1),(R Z4111 u121 121),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1299 18),Z2275,Z3594⟩,⟨Z628,(R u126 (R u96 Z1542 96) 126),(R Z2644 u123 123),Z3830⟩,⟨(R u82 Z909 82),Z1867,Z2920,Z3936⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4038,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1156,(R u107 Z2094 107),Z3408⟩,⟨⟨(R u65 Z452 65),Z4139,(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R Z1363 u31 31) u59 59),Z2344,Z3644⟩,⟨(R Z692 u16 16),(R u98 (R u65 Z1695 65) 98),Z2680,Z3862⟩,⟨Z950,(R u98 Z1936 98),(R u126 Z3010 126),(R Z3956 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3962,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z962,(R u98 Z1948 98),Z3085⟩,⟨⟨Z305,Z4044,Z305,Z305⟩,(R (R Z1179 u95 95) u119 119),(R u34 Z2125 34),Z3434⟩,⟨⟨(R Z484 u2 2),Z4145,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1381,(R u126 Z2375 126),Z3682⟩,⟨Z724,(R u98 Z1736 98),Z2692,Z3875⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3981,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1000 82),(R (R Z2010 u111 111) u119 119),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z336,(R Z4063 u93 93),Z336,Z336⟩,(R u96 Z1222 96),(R u107 Z2200 107),Z3495⟩,⟨Z550,Z1424,(R u80 Z2474 80),Z3758⟩,⟨(R u96 (R u80 Z811 80) 96),(R u107 Z1790 107),(R u126 Z2794 126),(R Z3902 u93 93)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4005,(R Z191 u66 66),(R Z191 u66 66)⟩,(R (R Z1071 u93 93) u117 117),Z2034,(R u63 Z3270 63)⟩,⟨⟨(R Z375 u16 16),(R Z4097 u121 121),(R Z375 u16 16),(R Z375 u16 16)⟩,Z1254,(R u107 Z2250 107),Z3569⟩,⟨(R u80 Z598 80),(R (R Z1471 u31 31) u61 61),(R u98 (R u82 Z2586 82) 98),Z3803⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1828 98),(R Z2883 u55 55),Z3923⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4025,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1120 82),Z2057,Z3341⟩,⟨⟨(R u1 Z426 1),(R Z4127 u109 109),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1319 82),(R Z2297 u61 61),Z3602⟩,⟨Z634,(R u96 (R u80 Z1646 80) 96),Z2653,Z3839⟩,⟨Z917,(R (R Z1903 u109 109) u117 117),(R (R Z2935 u59 59) u61 61),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3967,(R u65 Z27 65),(R u65 Z27 65)⟩,Z966,Z1962,Z3091⟩,⟨⟨Z309,Z4048,Z309,Z309⟩,Z1185,(R u34 Z2134 34),Z3452⟩,⟨⟨Z512,Z4149,Z512,Z512⟩,(R (R Z1393 u95 95) u123 123),(R u63 Z2392 63),Z3688⟩,⟨(R (R Z748 u16 16) u31 31),(R u98 Z1742 98),Z2699,Z3883⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3985 u93 93),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1011 82),Z2016,(R u126 (R u125 Z3209 125) 126)⟩,⟨⟨Z343,(R Z4084 u109 109),Z343,Z343⟩,(R u96 Z1226 96),(R (R u107 Z2218 107) u111 111),Z3505⟩,⟨(R u107 Z556 107),Z1429,Z2488,Z3765⟩,⟨(R u80 Z816 80),Z1799,Z2859,Z3909⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4009,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1077 18),Z2042,Z3318⟩,⟨⟨(R u80 Z387 80),(R Z4104 u109 109),(R u80 Z387 80),(R u80 Z387 80)⟩,(R (R Z1283 u93 93) u121 121),(R u107 Z2255 107),Z3577⟩,⟨Z618,Z1508,(R (R Z2616 u55 55) u59 59),Z3813⟩,⟨(R u18 Z891 18),(R u98 Z1839 98),Z2901,Z3928⟩⟩,⟨⟨⟨Z261,(R Z4029 u117 117),Z261,Z261⟩,Z1130,Z2063,Z3375⟩,⟨⟨(R u65 Z440 65),(R Z4131 u109 109),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1329 82),Z2329,Z3632⟩,⟨(R (R Z667 u93 93) u109 109),(R u34 (R u1 Z1663 1) 34),Z2664,Z3847⟩,⟨Z934,(R u34 Z1910 34),Z2969,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3972,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z971 18),(R Z1983 u55 55),(R Z3095 u59 59)⟩,⟨⟨Z317,(R (R Z4055 u93 93) u109 109),Z317,Z317⟩,(R Z1208 u32 32),(R u98 Z2148 98),Z3463⟩,⟨⟨Z518,(R Z4155 u121 121),Z518,Z518⟩,Z1402,Z2435,Z3703⟩,⟨(R u80 Z752 80),Z1765,(R (R Z2722 u55 55) u61 61),Z3890⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3993,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1032,Z2021,(R u126 (R u125 Z3213 125) 126)⟩,⟨⟨Z347,Z4089,Z347,Z347⟩,Z1235,Z2223,Z3539⟩,⟨Z565,(R u96 Z1437 96),(R (R Z2539 u117 117) u121 121),Z3787⟩,⟨(R u80 Z821 80),(R u34 Z1810 34),Z2873,Z3914⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4013,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1094 18),Z2046,Z3325⟩,⟨⟨Z406,Z4108,Z406,Z406⟩,(R u18 Z1290 18),(R u107 Z2259 107),Z3589⟩,⟨Z622,(R u126 (R u96 Z1539 96) 126),Z2630,Z3826⟩,⟨(R u82 Z903 82),Z1855,(R (R Z2909 u119 119) u128 128),Z3933⟩⟩,⟨⟨⟨Z288,(R Z4034 u93 93),Z288,Z288⟩,(R (R Z1153 u31 31) u55 55),Z2083,Z3399⟩,⟨⟨(R u65 Z447 65),(R Z4136 u117 117),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1343,Z2336,Z3639⟩,⟨Z678,(R u98 (R u65 Z1689 65) 98),Z2673,Z3858⟩,⟨Z938,(R u34 Z1917 34),(R u126 Z3003 126),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z3976 u117 117),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z983 18),Z1997,Z3113⟩,⟨⟨Z330,(R Z4059 u93 93),Z330,Z330⟩,Z1214,(R u98 Z2157 98),Z3488⟩,⟨⟨(R u107 Z545 107),(R Z4160 u117 117),(R u107 Z545 107),(R u107 Z545 107)⟩,Z1414,(R Z2457 u16 16),Z3737⟩,⟨(R u80 Z805 80),(R u107 Z1777 107),Z2756,Z3897⟩⟩,⟨⟨⟨Z158,Z3999,Z158,Z158⟩,Z1043,Z2028,(R (R u126 Z3229 126) u128 128)⟩,⟨⟨Z353,(R Z4093 u117 117),Z353,Z353⟩,Z1245,Z2240,Z3545⟩,⟨(R Z586 u16 16),Z1453,(R u34 (R u18 Z2560 18) 34),Z3794⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1815 34),Z2879,Z3919⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4020,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1113 82),Z2053,Z3333⟩,⟨⟨(R u1 Z420 1),Z4112,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1303 18),Z2281,Z3595⟩,⟨Z630,(R u126 Z1545 126),(R (R Z2645 u119 119) u123 123),Z3832⟩,⟨(R u82 Z910 82),Z1872,Z2922,(R Z3937 u121 121)⟩⟩,⟨⟨⟨Z300,(R Z4040 u109 109),Z300,Z300⟩,Z1161,(R (R Z2115 u109 109) u121 121),Z3412⟩,⟨⟨Z455,Z4141,Z455,Z455⟩,(R (R Z1364 u31 31) u59 59),(R u126 Z2367 126),Z3651⟩,⟨(R Z694 u16 16),(R u34 (R Z1729 u2 2) 34),Z2681,Z3863⟩,⟨Z951,(R u98 Z1937 98),(R Z3015 u121 121),Z3957⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3963,(R u65 Z24 65),(R u65 Z24 65)⟩,Z963,(R u98 Z1950 98),Z3086⟩,⟨⟨Z306,(R Z4045 u117 117),Z306,Z306⟩,(R (R Z1180 u95 95) u119 119),(R u34 Z2128 34),Z3437⟩,⟨⟨Z492,Z4146,Z492,Z492⟩,(R (R Z1389 u95 95) u123 123),(R Z2377 u109 109),Z3683⟩,⟨Z735,(R u98 Z1737 98),Z2693,Z3880⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3982,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1007 82),Z2011,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z340,Z4079,Z340,Z340⟩,(R u96 Z1223 96),(R u107 Z2205 107),Z3496⟩,⟨(R u107 Z551 107),(R u96 Z1425 96),(R u80 Z2476 80),Z3762⟩,⟨(R u96 (R u80 Z813 80) 96),Z1791,Z2795,Z3905⟩⟩,⟨⟨⟨Z194,Z4006,Z194,Z194⟩,(R (R Z1074 u93 93) u117 117),Z2039,(R u63 Z3272 63)⟩,⟨⟨(R Z377 u16 16),(R Z4098 u121 121),(R Z377 u16 16),(R Z377 u16 16)⟩,Z1259,(R u107 Z2252 107),Z3572⟩,⟨(R u80 Z604 80),(R (R Z1473 u31 31) u61 61),(R u98 (R u82 Z2587 82) 98),Z3806⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1829 98),(R Z2884 u55 55),(R Z3924 u93 93)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4026,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1121 82),Z2058,Z3353⟩,⟨⟨Z429,(R (R Z4128 u109 109) u117 117),Z429,Z429⟩,(R u82 Z1323 82),(R Z2299 u61 61),Z3603⟩,⟨Z643,(R u96 (R u80 Z1649 80) 96),Z2654,Z3840⟩,⟨Z922,(R (R Z1904 u109 109) u117 117),(R (R Z2938 u59 59) u61 61),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3968,(R u65 Z28 65),(R u65 Z28 65)⟩,Z967,Z1971,(R Z3092 u59 59)⟩,⟨⟨Z310,(R Z4051 u93 93),Z310,Z310⟩,Z1186,(R u34 Z2135 34),Z3458⟩,⟨⟨Z513,Z4150,Z513,Z513⟩,Z1394,(R u63 Z2396 63),Z3690⟩,⟨(R (R Z749 u16 16) u31 31),(R u98 (R Z1745 u66 66) 98),Z2707,Z3884⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3986 u93 93),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1023,Z2018,(R u126 (R u125 Z3210 125) 126)⟩,⟨⟨Z344,Z4085,Z344,Z344⟩,Z1227,(R (R (R u107 Z2219 107) u111 111) u123 123),Z3517⟩,⟨(R u107 Z557 107),(R u96 Z1432 96),Z2499,Z3773⟩,⟨(R u96 (R u80 Z817 80) 96),(R u34 Z1800 34),Z2870,Z3911⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4010,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1081 18),Z2043,Z3319⟩,⟨⟨(R u80 Z388 80),Z4105,(R u80 Z388 80),(R u80 Z388 80)⟩,(R (R Z1286 u93 93) u121 121),(R u107 Z2256 107),Z3578⟩,⟨Z619,(R (R Z1522 u32 32) u62 62),(R (R Z2619 u55 55) u59 59),Z3816⟩,⟨(R u18 Z894 18),(R u98 Z1840 98),Z2904,(R Z3930 u109 109)⟩⟩,⟨⟨⟨Z262,Z4030,Z262,Z262⟩,Z1135,Z2064,Z3385⟩,⟨⟨(R u65 Z441 65),Z4133,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1332 82),Z2330,Z3633⟩,⟨(R (R Z668 u93 93) u109 109),(R u34 (R u1 Z1666 1) 34),Z2665,Z3848⟩,⟨Z935,(R u34 Z1911 34),Z2975,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3973,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z972 18),(R Z1984 u55 55),(R Z3096 u59 59)⟩,⟨⟨Z318,(R Z4056 u93 93),Z318,Z318⟩,(R u96 Z1210 96),(R u98 Z2151 98),Z3464⟩,⟨⟨Z524,Z4156,Z524,Z524⟩,Z1403,Z2446,Z3706⟩,⟨(R u80 Z755 80),(R Z1768 u43 43),(R (R Z2724 u55 55) u61 61),Z3891⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3994,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1037,Z2025,(R u126 Z3220 126)⟩,⟨⟨Z348,Z4090,Z348,Z348⟩,Z1236,Z2235,Z3540⟩,⟨Z573,(R u96 Z1438 96),Z2541,Z3789⟩,⟨(R u96 (R u80 Z822 80) 96),(R u34 Z1811 34),Z2874,(R Z3915 u121 121)⟩⟩,⟨⟨⟨Z218,Z4014,Z218,Z218⟩,(R u82 Z1103 82),Z2047,Z3327⟩,⟨⟨(R u1 Z411 1),(R Z4109 u117 117),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u18 Z1293 18),Z2261,Z3591⟩,⟨Z624,(R u96 Z1540 96),(R (R Z2641 u119 119) u123 123),Z3828⟩,⟨(R u82 Z906 82),Z1860,(R (R Z2910 u119 119) u128 128),Z3934⟩⟩,⟨⟨⟨Z293,Z4036,Z293,Z293⟩,(R (R Z1154 u31 31) u55 55),(R Z2086 u43 43),Z3403⟩,⟨⟨(R u65 Z449 65),Z4137,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1349,Z2338,Z3641⟩,⟨Z681,(R u98 (R u65 Z1692 65) 98),Z2678,Z3860⟩,⟨Z940,(R u34 Z1922 34),(R u126 Z3004 126),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3977,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 Z985 18),(R (R Z2005 u111 111) u119 119),Z3117⟩,⟨⟨Z333,(R (R Z4060 u93 93) u117 117),Z333,Z333⟩,(R u96 Z1216 96),(R u98 Z2158 98),Z3489⟩,⟨⟨Z546,(R Z4162 u121 121),Z546,Z546⟩,(R Z1416 u32 32),(R Z2458 u16 16),Z3739⟩,⟨(R u96 (R u80 Z806 80) 96),Z1778,Z2757,Z3899⟩⟩,⟨⟨⟨Z159,Z4000,Z159,Z159⟩,Z1044,Z2029,(R u63 Z3235 63)⟩,⟨⟨Z363,(R Z4094 u117 117),Z363,Z363⟩,Z1247,Z2241,Z3553⟩,⟨(R Z588 u16 16),Z1464,(R u34 (R u18 Z2561 18) 34),Z3799⟩,⟨(R u18 (R u1 Z836 1) 18),Z1824,(R Z2880 u55 55),Z3920⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4021,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1114 82),Z2054,Z3335⟩,⟨⟨(R u1 Z421 1),(R Z4124 u109 109),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1306 18),Z2283,Z3596⟩,⟨Z631,(R u126 Z1546 126),(R (R Z2646 u119 119) u123 123),Z3833⟩,⟨(R u82 Z912 82),Z1875,Z2932,Z3938⟩⟩,⟨⟨⟨Z302,Z4041,Z302,Z302⟩,Z1167,Z2117,Z3415⟩,⟨⟨Z460,Z4142,Z460,Z460⟩,(R (R Z1366 u31 31) u59 59),(R u126 Z2369 126),Z3654⟩,⟨(R Z695 u16 16),(R u98 Z1730 98),Z2682,Z3864⟩,⟨Z952,(R u98 Z1938 98),Z3071,(R Z3958 u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3964,(R u65 Z25 65),(R u65 Z25 65)⟩,Z964,Z1955,Z3088⟩,⟨⟨Z307,Z4046,Z307,Z307⟩,(R (R Z1181 u95 95) u119 119),(R u34 Z2131 34),Z3439⟩,⟨⟨(R Z507 u66 66),(R Z4147 u121 121),(R Z507 u66 66),(R Z507 u66 66)⟩,(R (R Z1390 u95 95) u123 123),(R u63 Z2385 63),Z3684⟩,⟨(R Z746 u16 16),(R u98 Z1739 98),Z2696,Z3881⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3983,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1009 82),Z2013,(R Z3123 u128 128)⟩,⟨⟨Z341,Z4080,Z341,Z341⟩,Z1224,(R u107 Z2211 107),Z3498⟩,⟨(R u107 Z554 107),(R u96 Z1426 96),(R u80 Z2479 80),Z3763⟩,⟨(R u80 Z814 80),(R u107 Z1792 107),(R u126 Z2799 126),Z3906⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4007 u117 117),(R u1 Z201 1),(R u1 Z201 1)⟩,(R (R Z1075 u93 93) u117 117),Z2040,(R (R Z3290 u32 32) u62 62)⟩,⟨⟨(R Z378 u16 16),Z4099,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1260,(R u107 Z2253 107),Z3574⟩,⟨(R u80 Z610 80),Z1500,Z2594,Z3808⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1836 98),Z2897,Z3926⟩⟩,⟨⟨⟨Z244,Z4027,Z244,Z244⟩,Z1126,Z2059,Z3363⟩,⟨⟨(R u65 Z434 65),(R Z4129 u109 109),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u82 Z1325 82),(R Z2300 u61 61),Z3613⟩,⟨Z645,(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2655,Z3841⟩,⟨Z924,Z1905,Z2965,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3969,(R u65 Z29 65),(R u65 Z29 65)⟩,Z969,(R Z1979 u55 55),(R Z3093 u59 59)⟩,⟨⟨Z314,(R Z4052 u93 93),Z314,Z314⟩,Z1188,(R u34 Z2137 34),Z3460⟩,⟨⟨Z515,(R Z4153 u117 117),Z515,Z515⟩,Z1397,(R u63 Z2398 63),Z3691⟩,⟨(R Z750 u31 31),Z1746,Z2719,Z3885⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3991,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1025,Z2019,(R u126 (R u125 Z3211 125) 126)⟩,⟨⟨Z345,Z4086,Z345,Z345⟩,(R u96 Z1228 96),(R (R (R u107 Z2221 107) u111 111) u123 123),Z3524⟩,⟨(R u107 Z558 107),(R u96 Z1433 96),Z2511,Z3784⟩,⟨(R u96 (R u80 Z819 80) 96),(R u34 Z1801 34),Z2871,Z3912⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4011 u121 121),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1083 18),Z2044,Z3321⟩,⟨⟨(R u80 Z399 80),Z4106,(R u80 Z399 80),(R u80 Z399 80)⟩,(R (R Z1287 u93 93) u121 121),(R u107 Z2257 107),Z3579⟩,⟨Z620,(R (R Z1526 u32 32) u62 62),(R (R Z2620 u55 55) u59 59),Z3817⟩,⟨(R u18 (R Z900 u2 2) 18),Z1852,(R (R Z2906 u119 119) u128 128),Z3931⟩⟩,⟨⟨⟨(R Z272 u2 2),(R Z4031 u121 121),(R Z272 u2 2),(R Z272 u2 2)⟩,Z1141,Z2070,Z3395⟩,⟨⟨(R u65 Z443 65),Z4134,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1337,Z2331,Z3635⟩,⟨(R (R Z669 u93 93) u109 109),(R u34 (R u1 Z1668 1) 34),Z2670,Z3849⟩,⟨Z936,(R u34 Z1912 34),(R Z2990 u62 62),(R Z3951 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3974,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z973 18),Z1985,Z3111⟩,⟨⟨Z320,(R Z4057 u93 93),Z320,Z320⟩,Z1212,(R u98 Z2152 98),Z3465⟩,⟨⟨Z529,(R Z4158 u117 117),Z529,Z529⟩,Z1404,Z2449,Z3733⟩,⟨(R (R Z776 u95 95) u111 111),(R Z1770 u43 43),(R (R Z2726 u55 55) u61 61),Z3895⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3997 u109 109),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1038,Z2026,(R u126 Z3221 126)⟩,⟨⟨Z349,Z4091,Z349,Z349⟩,Z1239,Z2236,Z3542⟩,⟨Z575,(R u96 Z1439 96),(R u34 (R u18 Z2551 18) 34),Z3791⟩,⟨(R u96 (R u80 Z823 80) 96),(R u34 Z1812 34),Z2876,Z3916⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4017,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1107 82),Z2051,Z3328⟩,⟨⟨(R u1 Z414 1),Z4110,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u18 Z1297 18),Z2266,Z3593⟩,⟨Z626,(R u126 (R u96 Z1541 96) 126),(R (R Z2642 u119 119) u123 123),Z3829⟩,⟨(R u82 Z907 82),Z1866,(R Z2911 u128 128),(R Z3935 u117 117)⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4037,(R Z294 u66 66),(R Z294 u66 66)⟩,(R (R Z1155 u31 31) u55 55),(R Z2088 u43 43),Z3405⟩,⟨⟨(R u65 Z450 65),(R Z4138 u121 121),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1355,Z2342,Z3642⟩,⟨Z691,(R u98 (R u65 Z1694 65) 98),Z2679,Z3861⟩,⟨Z948,(R u98 Z1932 98),Z3007,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z3978 u121 121),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z997 82),(R (R Z2008 u111 111) u119 119),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z334,(R Z4061 u93 93),Z334,Z334⟩,(R u96 Z1217 96),Z2166,Z3491⟩,⟨⟨(R u107 Z547 107),Z4163,(R u107 Z547 107),(R u107 Z547 107)⟩,(R Z1420 u32 32),(R Z2459 u16 16),Z3741⟩,⟨(R u80 Z808 80),(R u107 Z1780 107),(R Z2779 u62 62),Z3900⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4002,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1046,Z2030,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z366,Z4095,Z366,Z366⟩,Z1248,Z2242,Z3560⟩,⟨(R Z590 u16 16),(R (R Z1469 u31 31) u61 61),(R u98 (R u82 Z2577 82) 98),Z3800⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1826 98),(R Z2881 u55 55),Z3921⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4022,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1115 82),Z2055,Z3337⟩,⟨⟨(R u1 Z423 1),(R Z4125 u109 109),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1311,Z2285,Z3598⟩,⟨Z632,(R u96 Z1643 96),Z2647,Z3835⟩,⟨(R u82 Z914 82),Z1882,(R (R Z2933 u59 59) u61 61),Z3940⟩⟩,⟨⟨⟨Z303,Z4042,Z303,Z303⟩,(R Z1176 u95 95),(R u34 Z2119 34),Z3417⟩,⟨⟨Z471,(R Z4143 u117 117),Z471,Z471⟩,(R (R Z1367 u31 31) u59 59),(R u126 Z2371 126),Z3661⟩,⟨(R u80 Z712 80),(R u98 Z1731 98),Z2690,Z3866⟩,⟨Z960,(R u98 Z1942 98),Z3082,Z3959⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
