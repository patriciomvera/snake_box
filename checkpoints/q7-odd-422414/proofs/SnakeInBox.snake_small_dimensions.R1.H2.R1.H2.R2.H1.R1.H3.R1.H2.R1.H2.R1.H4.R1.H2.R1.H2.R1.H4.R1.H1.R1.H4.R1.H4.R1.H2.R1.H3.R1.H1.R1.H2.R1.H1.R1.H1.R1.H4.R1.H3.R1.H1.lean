import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2563740 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 16912859182) (lf 286727) (lf 286727)) (lf 1450033) (lf 1008921229322158224) (lf 139104664395965)) (node (node (lf 1220629) (lf 16644874360) (lf 1220629) (lf 1220629)) (lf 1396146674501828630) (lf 51133398212635) (lf 3359031)) (node (lf 10551960966121102950414) (lf 103916399599773) (lf 63229100089443) (lf 3342691)) (node (lf 7046832169) (lf 13893214411) (lf 130307900154029) (lf 10201096216))) (node (node (node (lf 1663117) (lf 123157785346106) (lf 1663117) (lf 1663117)) (lf 97318457409680) (lf 6241853525) (lf 3350935)) (node (lf 1253401) (lf 8120639543) (lf 53332555817037) (lf 3408193)) (node (lf 6509830173) (lf 175925618933792) (lf 57731273482311) (lf 3457393)) (node (lf 58827831877675) (lf 14027432139) (lf 1666395641519685682) (lf 10469531676))) (node (node (node (lf 43431850270727) (lf 2064451) (lf 43431850270727) (lf 43431850270727)) (lf 133602945179827) (lf 14564253847) (lf 3244315)) (node (lf 17044376608787) (lf 833265998702641304) (lf 139103322218701) (lf 3195211)) (node (lf 368681) (lf 12027628456416746422278) (lf 7047274569) (lf 3219847)) (node (lf 3288703019) (lf 12322848423588720623630) (lf 139104933028083) (lf 14630469662))) (node (node (node (lf 114910844559497) (lf 136354072559706) (lf 114910844559497) (lf 114910844559497)) (lf 12416622771) (lf 16711885013) (lf 3211559)) (node (lf 85837127663781805736280076) (lf 102816351084699) (lf 6375989279) (lf 3342681)) (node (lf 88858040197222780681601030) (lf 15638012103) (lf 1630362445917274154) (lf 113259361976336)) (node (lf 1433647) (lf 53331750412305) (lf 1693419987324829752) (lf 15704342563)))) (node (node (node (node (lf 2617368583) (lf 119858981978166) (lf 2617368583) (lf 2617368583)) (lf 3288719401) (lf 63228026183699) (lf 2072801)) (node (node (lf 117108525703317) (lf 133056342933606) (lf 117108525703317) (lf 117108525703317)) (lf 101717107957911) (lf 12765570287955624935450) (lf 3522871)) (node (lf 18144022470673) (lf 139100905906333) (lf 128658297356515) (lf 3539303)) (node (lf 12416524455) (lf 129207314800843) (lf 1135037413527748780) (lf 10201374744))) (node (node (node (lf 1400987) (lf 128655343566906) (lf 1400987) (lf 1400987)) (lf 32439284441139) (lf 14564368595) (lf 3547567)) (node (lf 84122774184073) (lf 8120639541) (lf 12839352759550854397980) (lf 3522881)) (node (lf 88521223381137) (lf 811075) (lf 1612345848116297766) (lf 3359091)) (node (lf 10994736881380184383522) (lf 14832771277) (lf 134706483585203) (lf 10469810204))) (node (node (node (lf 25840603750407) (lf 15369617486) (lf 25840603750407) (lf 25840603750407)) (lf 133053122248883) (lf 14497235094) (lf 3408159)) (node (lf 32437673615379) (lf 33539064487979) (lf 139103053652125) (lf 3359055)) (node (lf 1876137) (lf 15503794375) (lf 108807751456828358694338600) (lf 3408255)) (node (lf 3288702989) (lf 113813078204559) (lf 139104664576181) (lf 15435874334))) (node (node (node (lf 7674638256168252850316) (lf 126458870415456) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12685090997) (lf 15101272217) (lf 3244331)) (node (lf 121508719730837) (lf 103366643761306) (lf 53332287299617) (lf 3490139)) (node (lf 127005338443943) (lf 14027399305) (lf 130307900137643) (lf 15369109520)) (node (lf 1360113478899417126) (lf 6510223377) (lf 136905641107641) (lf 100067235512366)))) (node (node (node (node (lf 92919001391241) (lf 126456051843126) (lf 92919001391241) (lf 92919001391241)) (lf 3288702993) (lf 16309199059) (lf 3187075)) (node (node (lf 17044108140563) (lf 136355146301546) (lf 17044108140563) (lf 17044108140563)) (lf 101167352135830) (lf 121510733373595) (lf 3473723)) (node (lf 53328528793625) (lf 1135011022027194524) (lf 860261) (lf 3359083)) (node (lf 11879653513) (lf 1053962173398221003) (lf 7047094321) (lf 133051108442136))) (node (node (node (lf 10537279629) (lf 13825065027) (lf 10537279629) (lf 10537279629)) (lf 32439284424723) (lf 14832836821) (lf 3244303)) (node (lf 119307280507017) (lf 94300641405253634983526424) (lf 123709890977949) (lf 3227973)) (node (lf 123156108116112) (lf 1745097) (lf 128108608413863) (lf 3277173)) (node (lf 12550774955) (lf 14832738445) (lf 134156727763122) (lf 136349911810076))) (node (node (node (lf 11745239183) (lf 136353267253326) (lf 11745239183) (lf 11745239183)) (lf 4094074931) (lf 66526963769429) (lf 3522847)) (node (lf 10404369013426366930962) (lf 11584825526706189451290) (lf 9298167940976811278492) (lf 3539279)) (node (lf 125356406571176) (lf 5436416071) (lf 1049465172316979368) (lf 3539327)) (node (lf 12684992683) (lf 114363102445710) (lf 9298276040562678857908) (lf 2064414))) (node (node (node (lf 5570207763) (lf 16913268832) (lf 5570207763) (lf 5570207763)) (lf 16443220149) (lf 123709622493337) (lf 3440943)) (node (lf 8117414157133615939732) (lf 4094124077) (lf 12986944728738332016672) (lf 3375457)) (node (lf 126455515512999) (lf 50033081294923) (lf 129758144315562) (lf 136349106503696)) (node (lf 97318524477583) (lf 123709085573321) (lf 136904835801273) (lf 119858445107246)))) (node (node (node (node (lf 109962438312073) (lf 16912924726) (lf 109962438312073) (lf 109962438312073)) (lf 401425) (lf 1744981) (lf 3260675)) (node (node (lf 30238650327047) (lf 16913465464) (lf 30238650327047) (lf 30238650327047)) (lf 1515577) (lf 120960977551514) (lf 3309885)) (node (lf 2214830105) (lf 3825606689) (lf 1908965) (lf 3309933)) (node (lf 15637749897) (lf 6241787981) (lf 202317119488048) (lf 10469269532))) (node (node (node (lf 95118293082253) (lf 15435874371) (lf 95118293082253) (lf 95118293082253)) (lf 92484965266054652776169490) (lf 16443416725) (lf 3211543)) (node (lf 7969822186296669536392) (lf 136901614297257) (lf 121510733389981) (lf 3211591)) (node (lf 417827) (lf 125358554317000) (lf 127558852591782) (lf 3375481)) (node (lf 129205167055019) (lf 44535523139599) (lf 66528306159669) (lf 12214255646))) (node (node (node (lf 113261375783055) (lf 15369715802) (lf 113261375783055) (lf 113261375783055)) (lf 7852204085) (lf 66526963769369) (lf 3260709)) (node (lf 14698373275) (lf 1414162721943142426) (lf 6510338127) (lf 3277139)) (node (lf 56628540153895) (lf 7047094345) (lf 59930564976683) (lf 95667175669776)) (node (lf 15906250925) (lf 5436465229) (lf 66527500640313) (lf 13825064995))) (node (node (node (lf 3422773267) (lf 15705350250) (lf 3422773267) (lf 3422773267)) (lf 31339772796951) (lf 9150593986187708924056) (lf 3162419)) (node (lf 18144022421519) (lf 4094009373) (lf 15101304993) (lf 3514795)) (node (lf 3288670247) (lf 12175328513094859710530) (lf 7315742765) (lf 10200834072)) (node (lf 792729753094504590) (lf 123709085524113) (lf 16980549821) (lf 126455514972206))))) (node (node (node (node (node (lf 1161964990027153414) (lf 102266795671606) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 3288719405) (lf 1008921229187940496) (lf 1139544861982818492)) (node (node (lf 29138736029715) (lf 2064485) (lf 29138736029715) (lf 29138736029715)) (lf 1396146674501730326) (lf 50033349713947) (lf 3408183)) (node (lf 10551960965571011592206) (lf 139100906021037) (lf 106993846205060452603936802) (lf 3359079)) (node (lf 7046897705) (lf 129207314784459) (lf 1135037413930598604) (lf 113259898847256))) (node (node (node (lf 1269903) (lf 12483076154) (lf 1269903) (lf 1269903)) (lf 97318457376912) (lf 7852466261) (lf 3449251)) (node (lf 48932092846103) (lf 66524279136297) (lf 53332555816989) (lf 3440961)) (node (lf 2214797329) (lf 581699) (lf 57731273482279) (lf 3482023)) (node (lf 58827831894059) (lf 14832738507) (lf 1666395090623021106) (lf 113260167282716))) (node (node (node (lf 25840603766799) (lf 119860592590926) (lf 25840603766799) (lf 25840603766799)) (lf 133603213615283) (lf 14161600663) (lf 3391773)) (node (lf 32437673631771) (lf 1116994424628740264) (lf 123709890863261) (lf 3244363)) (node (lf 10773348927599370633250) (lf 12027736542807803314182) (lf 7047274537) (lf 3416479)) (node (lf 4094009387) (lf 12322848423588720590862) (lf 136905641320661) (lf 15033171998))) (node (node (node (lf 6493974569610265067656) (lf 16913219674) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12685058227) (lf 14564368537) (lf 3309863)) (node (lf 121508719730843) (lf 846779546229620890) (lf 1843297) (lf 3359067)) (node (lf 88859811084653856798556166) (lf 13490512009) (lf 1630361895557480490) (lf 119856431841296)) (node (lf 26941189349391) (lf 5436465169) (lf 16712114409) (lf 16241279011)))) (node (node (node (node (lf 4764852231) (lf 123157516910646) (lf 4764852231) (lf 4764852231)) (lf 3288719377) (lf 12470404363979179180050) (lf 2040033)) (node (node (lf 116560313385109) (lf 136354877866086) (lf 116560313385109) (lf 116560313385109)) (lf 101717107859607) (lf 12765570287405265141786) (lf 3211577)) (node (lf 2214846493) (lf 1135011022429913260) (lf 133056343867619) (lf 3211625)) (node (lf 11342766217) (lf 14698537163) (lf 7315726417) (lf 15369175064))) (node (node (node (lf 1663131) (lf 133053390143546) (lf 1663131) (lf 1663131)) (lf 63225610018867) (lf 14832804051) (lf 3383707)) (node (lf 119307280507029) (lf 3825541145) (lf 123709890978005) (lf 3547567)) (node (lf 123705863938201) (lf 630857) (lf 1612345848116068390) (lf 3391859)) (node (lf 102816082665643) (lf 15906513101) (lf 133605898215603) (lf 126454307012636))) (node (node (node (lf 43432789794823) (lf 126457662455886) (lf 43432789794823) (lf 43432789794823)) (lf 133053390684339) (lf 14497136790) (lf 3440927)) (node (lf 50029859659795) (lf 33539064487963) (lf 9298167940976811344076) (lf 3408207)) (node (lf 1482925) (lf 15503843527) (lf 136904835915977) (lf 3441023)) (node (lf 7315267629) (lf 114363102478534) (lf 134706483601589) (lf 15704342558))) (node (node (node (lf 7674638256168252850312) (lf 128657893703776) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12416622741) (lf 16711885001) (lf 3309867)) (node (lf 121508719730829) (lf 102816283967642) (lf 12986944728738600517712) (lf 3244381)) (node (lf 127005875314855) (lf 15638143177) (lf 129207851638955) (lf 126453501706256)) (node (lf 1360113478899417102) (lf 101553310987325458780586000) (lf 16712016089) (lf 102266258800686)))) (node (node (node (node (lf 110511187435657) (lf 128655075131446) (lf 110511187435657) (lf 110511187435657)) (lf 401453) (lf 133605361361107) (lf 3195139)) (node (node (lf 17044108140551) (lf 16913350762) (lf 17044108140551) (lf 17044108140551)) (lf 828762948696850582) (lf 120960977617098) (lf 3506491)) (node (lf 2214846481) (lf 4094107697) (lf 893029) (lf 3391851)) (node (lf 15637815465) (lf 1679437) (lf 202317388120144) (lf 136349643374616))) (node (node (node (lf 11611021453) (lf 14630469699) (lf 11611021453) (lf 11611021453)) (lf 63225878470707) (lf 16443449557) (lf 3326223)) (node (lf 119307280490633) (lf 101717107974297) (lf 139103053766869) (lf 3293509)) (node (lf 123156108083344) (lf 1745101) (lf 127008828350631) (lf 3309941)) (node (lf 129205167038635) (lf 15906480269) (lf 133605831098546) (lf 16912711708))) (node (node (node (lf 13892722831) (lf 16913121358) (lf 13892722831) (lf 13892722831)) (lf 7852171315) (lf 53332287332377) (lf 3178789)) (node (lf 12550643867) (lf 1414163272303001642) (lf 9298154428528259072156) (lf 3244369)) (node (lf 1368103) (lf 5973286983) (lf 1117020815994978472) (lf 83572547584016)) (node (lf 15906218155) (lf 113813011087502) (lf 2039929) (lf 11677319203))) (node (node (node (lf 1812127763) (lf 15435874405) (lf 1812127763) (lf 1812127763)) (lf 16443154581) (lf 136903762026649) (lf 3457327)) (node (lf 8117414157133615939724) (lf 4094124061) (lf 12986944727638820388896) (lf 3440993)) (node (lf 126456052383911) (lf 58829174317131) (lf 129207784521898) (lf 16912613392)) (node (lf 96218744414351) (lf 114912858284177) (lf 1121530463204868280) (lf 123156980039726)))) (node (node (node (node (lf 1171597) (lf 12482797626) (lf 1171597) (lf 1171597)) (lf 97318524526737) (lf 5973385299) (lf 3285391)) (node (lf 10256632912558071889926) (lf 3825655861) (lf 120410617757850) (lf 3326269)) (node (lf 53328528777241) (lf 175925887434800) (lf 1941733) (lf 3342701)) (node (lf 8560118009301034123400) (lf 7315529805) (lf 1990771) (lf 95667980976156))) (node (node (node (lf 112710479126669) (lf 15704342595) (lf 112710479126669) (lf 112710479126669)) (lf 92487031301390908245950482) (lf 9003002018649834406036) (lf 3424537)) (node (lf 7969822190145161576584) (lf 136901614297241) (lf 139103053766813) (lf 3293511)) (node (lf 811043) (lf 1630279) (lf 127008761233574) (lf 3424633)) (node (lf 15772016811) (lf 44535523106831) (lf 66528305913909) (lf 12482723870))) (node (node (node (lf 1187857) (lf 126458467762266) (lf 1187857) (lf 1187857)) (lf 4094074901) (lf 12691792317210304249880) (lf 3309861)) (node (lf 119859250954395) (lf 103916399648939) (lf 6510338079) (lf 3293523)) (node (lf 56628540203047) (lf 7047159881) (lf 58830516477995) (lf 100065222246416)) (node (lf 12684992653) (lf 53331750412361) (lf 1693419988130267224) (lf 14630469667))) (node (node (node (lf 5570256915) (lf 16241279077) (lf 5570256915) (lf 5570256915)) (lf 31339772698647) (lf 1794139) (lf 3277107)) (node (lf 17044242358287) (lf 11658617006051033448476) (lf 15101272273) (lf 3539297)) (node (lf 3825541159) (lf 12175328519691929477186) (lf 13429720636300764741676) (lf 95667712540696)) (node (lf 96768768688270) (lf 1008921229322191048) (lf 16980484317) (lf 128654538260526))))) (node (node (node (node (node (lf 1006706695) (lf 12214362166) (lf 1006706695) (lf 1006706695)) (lf 3288719405) (lf 1728595) (lf 3129438)) (node (node (lf 46732801122323) (lf 2064613) (lf 46732801122323) (lf 46732801122323)) (lf 1396146124410372118) (lf 12765570287955625001034) (lf 3424567)) (node (lf 1318945) (lf 139100906021021) (lf 106994141352965631956762658) (lf 3424615)) (node (lf 7046766601) (lf 14698520779) (lf 1135037413930598572) (lf 119856968712216))) (node (node (node (lf 1400975) (lf 15369453626) (lf 1400975) (lf 1400975)) (lf 97318323159184) (lf 5973385237) (lf 3482023)) (node (lf 84628054252200188107210772) (lf 66524279136281) (lf 53332555767837) (lf 3473729)) (node (lf 6509830169) (lf 614467) (lf 56631493189671) (lf 3506545)) (node (lf 10994520702001000833058) (lf 15906480331) (lf 134706483716307) (lf 119857237147676))) (node (node (node (lf 43432789811215) (lf 123159127523406) (lf 43432789811215) (lf 43432789811215)) (lf 133603213631667) (lf 14497235142) (lf 3490077)) (node (lf 50029859676187) (lf 1116994424494424216) (lf 139103322218653) (lf 3293515)) (node (lf 1417385) (lf 13893181639) (lf 66527500754985) (lf 3359103)) (node (lf 7315234859) (lf 12322848423038629232654) (lf 136905641320629) (lf 827422))) (node (node (node (lf 7674566190327676371080) (lf 15033213024) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12148170901) (lf 15101272265) (lf 3162411)) (node (lf 121508719763613) (lf 103366643826858) (lf 53332555800657) (lf 3391835)) (node (lf 88859811120682653817520134) (lf 14564335817) (lf 130307900334283) (lf 123154966773776)) (node (lf 26941189316623) (lf 6510223437) (lf 16712114393) (lf 16643981347)))) (node (node (node (node (lf 2617434119) (lf 12214640694) (lf 2617434119) (lf 2617434119)) (lf 401455) (lf 12470512450370236071954) (lf 16913465568)) (node (node (lf 116560313417877) (lf 16913317990) (lf 116560313417877) (lf 116560313417877)) (lf 100617327796375) (lf 121510733439179) (lf 3359035)) (node (lf 53328528793629) (lf 1135011022429913244) (lf 133056612303075) (lf 3309929)) (node (lf 15637749927) (lf 15772278987) (lf 7315726385) (lf 126454038577176))) (node (node (node (lf 1663147) (lf 136351925076026) (lf 1663147) (lf 1663147)) (lf 32439150206995) (lf 16443416787) (lf 3162383)) (node (lf 101715631349911) (lf 8120639529) (lf 123709890977997) (lf 3178821)) (node (lf 123705863905425) (lf 11953940565911115726914) (lf 1612345298024710182) (lf 3424627)) (node (lf 11745468587) (lf 14027432077) (lf 134156727894226) (lf 128653330300956))) (node (node (node (lf 43433863667727) (lf 128656685744206) (lf 43433863667727) (lf 43433863667727)) (lf 1482805) (lf 14094483606) (lf 3473695)) (node (lf 50031738740763) (lf 33539064422427) (lf 8265136760400524181660) (lf 3457359)) (node (lf 1876141) (lf 126457663258823) (lf 136904835915945) (lf 3473791)) (node (lf 7315365933) (lf 936862535504150670) (lf 9150688575524852891828) (lf 16241279006))) (node (node (node (lf 7674638256168252833928) (lf 133055940280416) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16443187381) (lf 14564270233) (lf 3359023)) (node (lf 6936696433977169445004) (lf 1548349) (lf 12986944728738600517664) (lf 3342685)) (node (lf 127005875364007) (lf 15638012041) (lf 129758144512202) (lf 128652524994576)) (node (lf 1360113478899384334) (lf 123709085573325) (lf 16712016057) (lf 11677491246)))) (node (node (node (node (lf 110512261243017) (lf 133053121708086) (lf 110512261243017) (lf 110512261243017)) (lf 3288670225) (lf 16309248211) (lf 3219847)) (node (node (lf 30238650343447) (lf 136355683172466) (lf 30238650343447) (lf 30238650343447)) (lf 101167352037526) (lf 990912328639266970) (lf 3522875)) (node (lf 53328528793617) (lf 4094107681) (lf 958565) (lf 3457387)) (node (lf 12416524425) (lf 5436448843) (lf 202317388120112) (lf 16912678936))) (node (node (node (lf 13758505101) (lf 15033172035) (lf 13758505101) (lf 13758505101)) (lf 63225610002451) (lf 16443482325) (lf 3490065)) (node (lf 7969714099905612644488) (lf 136901614297269) (lf 121510733455517) (lf 3342661)) (node (lf 319523) (lf 1876173) (lf 127558852821190) (lf 3342709)) (node (lf 15772000427) (lf 8707854109071898132620) (lf 2007157) (lf 286750))) (node (node (node (lf 113811198713999) (lf 123159932829786) (lf 113811198713999) (lf 113811198713999)) (lf 4094107701) (lf 66526963769417) (lf 3195173)) (node (lf 14698127515) (lf 1414163272303001626) (lf 9298167940976408625308) (lf 3342673)) (node (lf 30239724216359) (lf 7047028807) (lf 1925227) (lf 85771570872336)) (node (lf 12685025453) (lf 1712209) (lf 66528306077785) (lf 12214255651))) (node (node (node (lf 3422740499) (lf 15436914790) (lf 3422740499) (lf 3422740499)) (lf 9002857885867424759956) (lf 123709622395033) (lf 3506479)) (node (lf 8117414155484147122316) (lf 33539064504349) (lf 15101305049) (lf 3473761)) (node (lf 126456052433063) (lf 58829979639883) (lf 1941613) (lf 85772107743256)) (node (lf 792729753094504590) (lf 123709085573265) (lf 16980549869) (lf 11677769774)))) (node (node (node (node (lf 1269901) (lf 113262180548666) (lf 1269901) (lf 1269901)) (lf 97318524493969) (lf 6241820755) (lf 3293443)) (node (lf 12282175639) (lf 3825655849) (lf 1810525) (lf 3350935)) (node (lf 2214830097) (lf 175925887434784) (lf 2007269) (lf 3285391)) (node (lf 1400875) (lf 5436448781) (lf 1666395641519816786) (lf 100066027552796))) (node (node (node (lf 1171471) (lf 16241279043) (lf 1171471) (lf 1171471)) (lf 92487031319405306755432466) (lf 14564352199) (lf 3490073)) (node (lf 7969822190145161560200) (lf 136901614280857) (lf 139103322218709) (lf 3342663)) (node (lf 368675) (lf 56630151028807) (lf 1908841) (lf 3449251)) (node (lf 15772115115) (lf 43435743043599) (lf 13724904574675183108148) (lf 548894))) (node (node (node (lf 82209907429036952849072136) (lf 128657491050586) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 7852236853) (lf 12691900403601361141784) (lf 3326245)) (node (lf 1286173) (lf 103916399648923) (lf 6376087631) (lf 3342675)) (node (lf 56628003266567) (lf 14027399367) (lf 1630362445917470794) (lf 102264245534736)) (node (lf 15906349229) (lf 5436465225) (lf 1693419988130267192) (lf 15033172003))) (node (node (node (lf 5570453523) (lf 16242221170) (lf 5570453523) (lf 5570453523)) (lf 30239992635415) (lf 51133398278219) (lf 3309875)) (node (lf 10551960966121102983190) (lf 103916399665309) (lf 1013430876934635680) (lf 3162467)) (node (lf 3825606697) (lf 120410416455883) (lf 139104127639757) (lf 100065759117336)) (node (lf 96768768655502) (lf 941365585509941392) (lf 16980484285) (lf 133052584837166))))) (node (node (node (node (node (lf 1543626759) (lf 113261912113206) (lf 1543626759) (lf 1543626759)) (lf 3288719401) (lf 63228026200147) (lf 2072825)) (node (node (lf 99516339658901) (lf 128658296356966) (lf 99516339658901) (lf 99516339658901)) (lf 101717107957927) (lf 12765570287955625000986) (lf 3506487)) (node (lf 18144022470681) (lf 139100905971869) (lf 133606435250403) (lf 3457383)) (node (lf 11879653543) (lf 15772262603) (lf 1067481769849749676) (lf 123155503644696))) (node (node (node (lf 1663119) (lf 126456320278586) (lf 1663119) (lf 1663119)) (lf 1466419) (lf 7852499029) (lf 3514795)) (node (lf 84628054252200188107210760) (lf 3825639449) (lf 53332555702301) (lf 3506497)) (node (lf 6509830161) (lf 680003) (lf 1612345848116297798) (lf 3539313)) (node (lf 10994736874783114616866) (lf 13758980237) (lf 134706483716275) (lf 123155772080156))) (node (node (node (lf 43433863553039) (lf 13825253454) (lf 43433863553039) (lf 43433863553039)) (lf 102266796671155) (lf 118761350283414) (lf 3359007)) (node (lf 50031738724379) (lf 1531963) (lf 139103053717661) (lf 3342667)) (node (lf 1482921) (lf 127007486189767) (lf 8121032745) (lf 3383707)) (node (lf 4094042157) (lf 114912858300615) (lf 139104664576213) (lf 1875998))) (node (node (node (lf 7674638247921714299016) (lf 15369764960) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16443154611) (lf 16711950553) (lf 3195179)) (node (lf 121506572181645) (lf 103366643826842) (lf 53332555800609) (lf 3473755)) (node (lf 100617059377319) (lf 15638077641) (lf 130307900334251) (lf 9664503824)) (node (lf 25841409253391) (lf 6510223433) (lf 16712114361) (lf 2064419)))) (node (node (node (node (lf 4765048839) (lf 15369420854) (lf 4765048839) (lf 4765048839)) (lf 3288719377) (lf 14698586323) (lf 3162371)) (node (node (lf 1237015) (lf 133056611369066) (lf 1237015) (lf 1237015)) (lf 101167352135846) (lf 121510733439131) (lf 3391803)) (node (lf 2214846489) (lf 1135011022429847708) (lf 827491) (lf 3342697)) (node (lf 12416589993) (lf 15772377291) (lf 7315529777) (lf 128653061865496))) (node (node (node (lf 909820593553129612) (lf 16912957498) (lf 909820593553129612) (lf 909820593553129612)) (lf 63225878454323) (lf 14295916693) (lf 3211535)) (node (lf 101715094462601) (lf 8120639513) (lf 139103322218715) (lf 3195205)) (node (lf 123156108116120) (lf 1679561) (lf 128108608643271) (lf 3178869)) (node (lf 129204361732267) (lf 15906611405) (lf 134156727894194) (lf 133051376877596))) (node (node (node (lf 9961593105863934074886) (lf 133054732320846) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 3825639475) (lf 1777753) (lf 3490079)) (node (lf 10404224882845128286226) (lf 32439015923739) (lf 9298167940976811344028) (lf 3490127)) (node (lf 1876149) (lf 1646665) (lf 136904835670185) (lf 3506559)) (node (lf 11879686315) (lf 114363102478478) (lf 9298262528114529304756) (lf 16643981342))) (node (node (node (lf 1812111379) (lf 136354475212896) (lf 1812111379) (lf 1812111379)) (lf 12685058197) (lf 16711884953) (lf 3408175)) (node (lf 8117288054694580748428) (lf 4094124085) (lf 12986944728738600452128) (lf 3318163)) (node (lf 100067236446375) (lf 1663051) (lf 129758144512170) (lf 133050571571216)) (node (lf 1360112928808026126) (lf 114912858316945) (lf 16711884985) (lf 113261375242286)))) (node (node (node (node (lf 109961364504713) (lf 136351656640566) (lf 109961364504713) (lf 109961364504713)) (lf 401449) (lf 133055538430163) (lf 3227907)) (node (node (lf 30238650327059) (lf 16913416306) (lf 30238650327059) (lf 30238650327059)) (lf 100617260679318) (lf 120960977617050) (lf 3277117)) (node (lf 6509830175) (lf 4094042145) (lf 1876195) (lf 3244397)) (node (lf 15637881001) (lf 6241755211) (lf 202317387923504) (lf 10469228572))) (node (node (node (lf 13758603405) (lf 827459) (lf 13758603405) (lf 13758603405)) (lf 63225878437907) (lf 14832803989) (lf 3424531)) (node (lf 7969822190145161576596) (lf 101717107875993) (lf 139103053766861) (lf 3162439)) (node (lf 352291) (lf 1876181) (lf 127558852821158) (lf 3252619)) (node (lf 12550791339) (lf 1695823) (lf 66528306159701) (lf 11677319198))) (node (node (node (lf 13892968591) (lf 14630559834) (lf 13892968591) (lf 13892968591)) (lf 3825639445) (lf 53332287234073) (lf 3227941)) (node (lf 120409073885339) (lf 1414163272302936090) (lf 6510338139) (lf 3162451)) (node (lf 56628003282983) (lf 5973352521) (lf 59930565173323) (lf 9663922192)) (node (lf 11879686285) (lf 53331750412365) (lf 66528306077753) (lf 12482723875))) (node (node (node (lf 5570224147) (lf 15704342629) (lf 5570224147) (lf 5570224147)) (lf 1499191) (lf 136903761928345) (lf 3522863)) (node (lf 8117414157133615890572) (lf 4094074909) (lf 15101305041) (lf 3490145)) (node (lf 1384489) (lf 12175256455500821782594) (lf 7315742797) (lf 10200793112)) (node (lf 96768768688294) (lf 123709085556881) (lf 16980549853) (lf 15369355310)))) (node (node (node (node (lf 1400973) (lf 119859250413626) (lf 1400973) (lf 1400973)) (lf 97318457409704) (lf 7852433491) (lf 3326211)) (node (lf 12215058583) (lf 3825655833) (lf 53332555817045) (lf 3375425)) (node (lf 53328528777233) (lf 175925887369248) (lf 1892455) (lf 3375473)) (node (lf 58827026571307) (lf 7315628109) (lf 1666395641519816754) (lf 102265050841116))) (node (node (node (lf 17043571204103) (lf 16643981379) (lf 17043571204103) (lf 17043571204103)) (lf 102816619602099) (lf 14564352151) (lf 3522841)) (node (lf 1269787) (lf 136901614182553) (lf 123709890928797) (lf 3162443)) (node (lf 434211) (lf 56630151012359) (lf 8121032807) (lf 3187075)) (node (lf 1417261) (lf 12322848423588720623686) (lf 13724918087123332661300) (lf 13825064990))) (node (node (node (lf 114908697043081) (lf 133055537627226) (lf 114908697043081) (lf 114908697043081)) (lf 93091568025198314593337364) (lf 15101272277) (lf 3162407)) (node (lf 85837127663781805736280084) (lf 103916399583387) (lf 6376087583) (lf 3211609)) (node (lf 56628540137479) (lf 14564270279) (lf 1630362445917470762) (lf 9664225296)) (node (lf 15906218125) (lf 6510223439) (lf 1693419988130136120) (lf 15435874339))) (node (node (node (lf 82814444134824463330082835) (lf 16643981413) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1396146674501828646) (lf 51133398278171) (lf 3391797)) (node (lf 10551960966121102983182) (lf 139100906021045) (lf 1859683) (lf 3309923)) (node (lf 3288670217) (lf 129206509478091) (lf 139104127639725) (lf 102264782405656)) (node (lf 96218677297294) (lf 1008921229322190992) (lf 16980353213) (lf 136351119769646))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fca44dc4150889 0x15ea44ec765041e 0x8343ac489f8a26 0x13641df48a18432) (w 0xca429348a387be 0x16a422448a58646 0x4ec29448a78522 0xd9419c48a9826a)) (q (w 0xf4c1ae83ce9157 0x22be4508598915b 0x1c0a458c04303d5 0x1d1c32348b38e8e) (w 0x21ba45bc69f116b 0x1e3245cc8690a7e 0x22f629f88bb88b2 0x3f245fc7470d3d))) (q (q (w 0x135c08b88c1819a 0x230e43087cf105a 0x154462c3ef079d 0x1aa631486a8918f) (w 0x22ec43448c98642 0x189c35348bb9116 0x1cea465c64f0642 0x233e35188cd8e7a)) (q (w 0x2082468c2190641 0x141c29a48d3819a 0x235e012857091ab 0x19b246cc46d0671) (w 0x1cf437948db8e8e 0x2376278873b8e76 0x237e08b84db09e1 0x1bc2470c53f0bb5)))) (q (q (q (w 0x1d3c30248e3916a 0x193c472c6270e9f 0x1812474c10111cf 0x1ce4475c62b0e8a) (w 0x23be47188de91db 0x181437887470e89 0x1ce2479c4f111e3 0x1d1c34648b39166)) (q (w 0x23d61f4876a8d1b 0x196a47bc3e90ead 0x23e60a186b30dde 0x23b42ef48fb865a) (w 0x23fe312870691fb 0x62414849018a5a 0x23be47780fc9207 0x124a336c8bf0cd9))) (q (q (w 0xa6414849058712 0x24260c68552920f 0x22aa485c4150925 0x243e1e8890d8742) (w 0x1d14488c7470e3d 0x244e29f86050b32 0xce248ac02707a1 0x194248bc3ef07e6)) (q (w 0x1cdc38b46518c52 0x246e2bd86571233 0xcb42bd89190d61 0x18d637c86348af7) (w 0x7a248cc1b903fd 0x914148491d82b6 0x24861748820923f 0xb92491c8db0e3d))))) (q (q (q (q (w 0x8341904925848a 0x19cc391864c924f 0xc7417987a49253 0x24b604782909257) (w 0x24be2968153052d 0xf4a498c0cd01fd 0x8c24c490f921e 0x24d61c5893387a6)) (q (w 0x5ac29c8197051d 0x22be29f88ae926f 0x24e626b84db0f81 0x24e442a84df0f85) (w 0x24ee0d181ea9273 0x1d9249ec7b70f76 0x166249fc1170226 0xc8427889418bb2))) (q (q (w 0x250e34f86f10e3e 0x19e24a2c3f507a1 0x8ec32986798e7e 0xa8413f49478286) (w 0x9b613685d09293 0x252e1ae83650895 0x3fa4a6c9110e05 0x254080494f9252)) (q (w 0x98412349518222 0x2556346869e92a7 0x1934312867303d9 0x1cdc35849578202) (w 0x256e0b6853692b3 0x4024aec6090f29 0x11724afc31f116e 0xb9a22ec6150dbe)))) (q (q (q (w 0x1be437b4615860a 0x13bc4b1c6a712c3 0x1b3639186cc92cb 0x19d4367c6f90d9d) (w 0x188e311868492cf 0x1b8a342c8e309dd 0x25a637886e38e8e 0x1a3a4b5c6270d25)) (q (w 0x25ac374496d8e86 0x34c06a881e92d7 0x25964b2831e92df 0x197419686210d69) (w 0x25ce1f8833892e3 0x1f424bac34b0795 0x12b44b949778c12 0x1d2e3a5860492e7))) (q (q (w 0x12f626084bd0671 0x130625b837d0931 0x19ca46cc46311b1 0xa6414149798c4a) (w 0x25f61f6833892f7 0xc7a340c7470d01 0x189c343497f8d52 0x191e48886468d0f)) (q (w 0x1c9a488c6230c95 0xa124c0c5990c52 0x1d32343c64f0d0e 0x181433989838e46) (w 0x19da4c2c1ed0ce7 0x6b40fd49878c52 0x262e0b682969313 0x193a4c6c4b70671)))))) (q (q (q (q (q (w 0xa8443746278c4e 0x1d0432a464f9016 0x19ea345c1430d16 0x186e32c823d0c36) (w 0x5424c7c6ad0659 0x188432e4991910a 0x95c47c46218286 0x15c0ff465d865a)) (q (w 0x264e01181fe91f3 0x6ac17482e5050e 0x26561c58498850f 0xb924cbc51d0b5d) (w 0x13ba4ccc2e70052 0x258c18f499b91e2 0x267e0dc81f6933b 0x18ae31586c90785))) (q (q (w 0x1bc24d0c1b90ae1 0x246c0a1462b8c56 0x17062e085ae9237 0x1b224d1c5070add) (w 0x269637886c98e8e 0xf424d3c7430dc9 0x1b3432649a9868a 0xcb422e86ae9357)) (q (w 0x10dc074808c88bb 0x9c1e549ad84de 0x13843db49af87a2 0xe2c24949b18fde) (w 0x26d60b685389367 0x1eca4dbc16d03fd 0x22fc3a249b985e6 0x1eaa45fc605063e)))) (q (q (q (w 0x14aa4ddc82705e6 0x26fe3e489bd8a7e 0x16624e0c8cb0201 0x1f2429f89bf129a) (w 0x21fc34582b0937f 0x21a426d87c88563 0x270e28087ca8d17 0x140443549c58f9a)) (q (w 0x271426d886d138f 0x2726132808c938b 0x272e3e384db10cd 0x21524dfc9bf0f9d) (w 0x16b24e6c7a7018a 0x7ea4e7c5170a3a 0x1c824e8c057036e 0x15c428649d38c4a))) (q (q (w 0x7742b849d58056 0xeac2c449d783a2 0xccc20149d98a36 0x1d1c38849db8662) (w 0x2776202849a8e23 0x1cb24efc9230b29 0x94031472d8e7a 0x1d1c39449e1803e)) (q (w 0x20240ad885a8e53 0x1cac3a1868293c7 0x98413482e693cb 0x27a639f860e93cf) (w 0x27ae0a180030ca6 0x16dc2ef49ed833e 0x1cae3a1872a93df 0x14b24f8c1a303dd))))) (q (q (q (q (w 0x1a7c18f49f382a6 0x27de150889093eb 0x27e60f5866d063d 0x183e308860f0005) (w 0x184634787430cdd 0x27ee14f82a10f25 0x1ffa4fec95505ad 0x1fa24ffc82d0346)) (q (w 0xcec2234a018542 0x18a63148694888f 0x15ca285c5170a15 0x280e01486958056) (w 0x15ca502c38907a5 0xc82503c025004e 0x83c2cc4a098542 0x18943524a0b87d2))) (q (q (w 0x136426d87be8c4b 0x211427087c2941b 0x24e41c48a0d941a 0x28460dc81fa941f) (w 0xc84312c6250e41 0x1ddc26d87868e43 0x202c26d87b89427 0x285e11985a2942b)) (q (w 0x124c4c6c4b31319 0x1fcc26d87b69433 0x28761a2898c9437 0x287e43584db0f95) (w 0x7ea38ac7230e29 0x7ea391c1d103aa 0x8cc16a4a21830e 0x28960d185609447)))) (q (q (q (w 0xb4a389c7430e25 0x248c0f54a278c52 0x1b5e39f86d69247 0x1cfc35f4a298d5a) (w 0x25ce25589728d7f 0x1194515c3450895 0x28be20a849a945b 0x7b2382c73d0e09)) (q (w 0x240c0b849df93be 0x28c61a583d29207 0xce2519c023079d 0x10c419c4a35895a) (w 0xea44a58449146f 0x28ee1af84489473 0x89251ec3a3092d 0x119419c4a3f8296))) (q (q (w 0x89c14b4a4188be 0x29160a282c49487 0x28d2523c42b0671 0x5141104a358956) (w 0xf1c22242218446 0x16644a6852a8447 0x292638a8560878f 0x165a1f8c3f112f9)) (q (w 0x260433b49239246 0x25f60c481708cef 0x1ab24c0c903052d 0x1ab6196800313d2) (w 0x8a6114823113d5 0x8c630082710ba1 0xa5a4f4c4ff0b5d 0x9141754a4b848a))))))) (q (q (q (q (q (q (w 0x142628b8508949b 0x13424cec99d09d9 0x13c2267c4cf0666 0xac1e944d187d2) (w 0x1c9637c8724949f 0x16b2528c4150891 0x104c24b8a53886a 0x295e1c483ca94ab)) (q (w 0x1d6a51dca3b0899 0x50a52cc7e90086 0xec4033461b8c36 0x7ec4504a5b8752) (w 0x238c2764a5d8402 0x28f424d48e381fa 0x297e12285b2947b 0x1922530c5330a15))) (q (q (w 0x23c42764a638e86 0x12144d3874894cb 0xdc43564a678c0a 0xd9c1ae853894d3) (w 0x125c015849294d7 0x99c2d485cc94db 0x158c16785a28b9b 0x110c220843a94df)) (q (w 0x29ce1b1801894e3 0x1b4a372ca630dc9 0x1b4e1f5832d12b2 0x11c623a84710671) (w 0x11d61ba80c50911 0x2566133827105c9 0x1782531c0c301f9 0x237629f845911ba)))) (q (q (q (w 0xa453ac3a90931 0xe2c02b81fb079e 0x21c4303886e94ef 0x29ee1a5844c94f3) (w 0x28ca510ca2103fd 0x25a42764a338056 0x1a743634a7d890e 0x1b1e00183790c3e)) (q (w 0x15b253fc2450fd5 0x2a0e1bf8a818afa 0x231237bc7250ded 0x9142d7472586fa) (w 0x50c2118970950b 0x2a1e2e1855292e3 0x2a262da82270b61 0x164a545c2e70fd5))) (q (q (w 0x4443db4a8d87be 0x2a460de8a4c951f 0x13c2549c3db09e1 0x1d143a386f107be) (w 0x61c0b847458c0a 0x2a5e47388c0952b 0x1faa3a4c7490c09 0x1e6a54cc7b7152e)) (q (w 0x1ad41964a9b860a 0x16240a285508d6b 0x112414485f30c0e 0xccc2e184610b62) (w 0x137c0888a98953b 0x169c1474a998f6e 0x6d40b882c50ae6 0x112404e8589028a))))) (q (q (q (q (w 0x1fdc2e584330b8e 0x239437445cb8666 0x1284363848b11cb 0x1a7436e840d14fa) (w 0x24c04880030c3e 0x118c3bd8a990222 0x15543e987ed0892 0x1edc06684d70832)) (q (w 0x2a643bd46c78fd6 0xedc363808f013a 0x18144c187068d8f 0x137c36ec53f0a4e) (w 0x2904222833b0f6e 0x1dea383c7f90fee 0x11642248983813a 0x1c1c3f986c7089e))) (q (q (w 0x16b42d884ff048a 0x1fdc54e87ff0b96 0x17ca2e5c3330b36 0x91c4a981470aa2) (w 0x2b405780628d8f 0x8c160860b0806 0x154417485f31466 0x5140ec81dd03be)) (q (w 0x1b1c12186070b12 0x16b42d884490ace 0x2b619985c308c2 0x1d1c39c8a010bb9) (w 0x15cc27f85270e06 0xcec2c4853f03a6 0x16d421985c7088a 0xb063fc83330fee)))) (q (q (q (w 0x14fc29388b30bc1 0xa94226833b0ff2 0x113c231877b013e 0xb042d684ff0fd2) (w 0x1b1e3a686048acf 0x135c36ec6dd0ff1 0x13fc2b384450676 0x2b43ff82c10b5a)) (q (w 0x159e3f885cb0fee 0x1b72381c6091001 0x111419d87b709be 0x13fc2b387f31482) (w 0x2b43ff82c10b5a 0x1fc419987f70b96 0x13740928744815b 0x290423187f30ef6))) (q (q (w 0xccc3fb8445089e 0x159e4a685268583 0x181416c86290ea1 0x1fbc1a682c08b97) (w 0x2002056c7f1015a 0x2b605684930966 0x10cc222838d0699 0x2b605685650b5a)) (q (w 0x1d44160c6ab0d11 0x29922b2c6050502 0xa340b74689824a 0x1c1e2838a870a6e) (w 0x112438381450b11 0x16cc21987f70666 0x2b428385ad0b8e 0x1c1e1608284815b)))))) (q (q (q (q (q (w 0x1d1e1e780250ae5 0x1d223a6c34d0889 0x15f440048b38e86 0x1fdc0568339129b) (w 0x29f62278448815b 0xa3a470c8ed11c1 0x25a42774a8782e2 0x33408b84871533)) (q (w 0x2a7e08b87b6953b 0x1fdc4a684110671 0x15f430640ad815a 0x2a8647685e0929b) (w 0x149a551c34d0895 0x63c14a4aa58a7e 0x2aa63038800954f 0x1534555c16b0a6d))) (q (q (w 0x171412085ae955b 0x1ac6358832c955f 0x242629a89090a75 0xb5c347c8b30d1d) (w 0x2ac647884ea9167 0xa42559c36f0ae1 0x33416c45e98bd2 0x2ade0c68550956b)) (q (w 0x122255cc4ff0a4d 0x27423c4abb819a 0xcb255ec445089a 0x99c2e846b38d66) (w 0xf4a55fc5ad0b66 0x72c2bd4ac1804a 0x31454d87ea9587 0x28a41964a9b819a)))) (q (q (q (w 0x18ae31584f09453 0x126a374c6f90dd1 0x23843fc4ac581b2 0x10ee044843a958f) (w 0x15b2564c45f0e99 0x2b362b78acb805a 0x260a347c68f05a9 0x11124c1ca01055e)) (q (w 0x141c5654acf8696 0x11407f4acb9346 0x2b4e14f832095a3 0x9b22e7c51d0b9d) (w 0x14742e8426d8a3a 0x161e28d85868ba3 0x154a2a8c5190aa1 0x146c2c445538a32))) (q (q (w 0x160e28d85828b13 0x17322c2c51b0b09 0x10d411845cd8a3a 0x69e09b81a68463) (w 0xd0a2dec5150b79 0xc941bd43438646 0xde6192837886f7 0x6a21bbc32506ed)) (q (w 0x14442a441a9826e 0x16fe28a85be8a93 0x8ea11ec1390479 0x4e411c423b8272) (w 0x58609a81608473 0x1032205c3270815 0x4dc0d2440d864e 0x59609a8164834b))))) (q (q (q (q (w 0xd020b1c13502c5 0x4ec28243418646 0x140e09d85028a0b 0x23024a8c4db12a1) (w 0x4e44a348c189be 0xac63f282b0928f 0x29a24f6c13713d9 0x136c4774a69864a)) (q (w 0x187630e800291df 0xa30fc61f0005 0x185c00146138c26 0xe30c80028c2f) (w 0x50a03fc63700fd 0x19540a146198ca6 0x194e32b81428c6f 0x50a32ac6590285))) (q (q (w 0x19fc12f41438cb6 0xcb6357832c84bf 0x190a302c7510c09 0x1d0c12f46438e86) (w 0x18ee39e863a84bf 0x18f203fc73d00fd 0x1be4322463d8df2 0x18fe355863e8c8b)) (q (w 0x1ada32bc73f0df9 0x1cfc31646598e7e 0x196e39f865e8c5b 0x199a32fc73f0cc9) (w 0x1d0436046658e82 0x184e3a086128ccf 0xcb231bc7410c6d 0x1cdc30b432d8e82)))) (q (q (q (w 0x194e39b86528c2f 0xa33fc7370d61 0x1c7432a40038e3a 0x1aae37786ba8cab) (w 0x1b6a357c6ef0d89 0x1bbc30e46b18dde 0x1ace37786b28c3b 0x1a6a319c69d0c65)) (q (w 0x1a7430f469b8d3a 0x141619485048c3f 0x1412281c3290a05 0x143c28145058a1e) (w 0x143628b850c8a07 0x8c22e6c42d0b99 0xeac2c342318a3a 0x1ade01489d48d3b))) (q (q (w 0xc7235dc9a70d95 0x23ac34f46c185e6 0x1b6e31285968d8b 0x19f2377c08f0891) (w 0x54c14a46f98c3a 0x1c762158a528dfb 0x1cde2d7842d0b65 0x165a39ec0ff0f6d)) (q (w 0xd2c4d7473f93a6 0x3cc137808a8e83 0x1b6e36d831e84df 0xc823a1c1810c41) (w 0x233c2f047518d8a 0xab44a348cf8642 0x27a611389e893ab 0x125a483c227120d)))))))) (q (q (q (q (q (q (q (w 0x3f2529c0bf080a 0x29a256ac74f0c4e 0xcec1df4ad78812 0x2b6e354831c95b3) (w 0xf1256ec6c50639 0x3f43db4adf8d9a 0x11f456c844495c3 0x74c2c4447d880a)) (q (w 0x1fba571c57315b3 0x89c4964ae58e82 0x2b9e56a87b6925b 0x1262574c40f14d9) (w 0x10142244aeb817e 0xc84312859895db 0x2bbe04580f68c4b 0x2672578c7f702a1))) (q (q (w 0x28a42064af38242 0x2bd61ba84849453 0xd0a533c37514cd 0xf044518af78016) (w 0xf7c5584af987be 0x131c264833895f7 0x2bfe27f85a295fb 0x164a580c4050909)) (q (w 0x157457c88a30a42 0x23ac38986cf0e3e 0x1fec1ba87490e9e 0x2b622a8575015a) (w 0x2be62e384110875 0xf041df86b915ed 0x2c0e22a84e5065a 0x13ba582c1250639)))) (q (q (q (w 0x2c261ef8b07953e 0xc72585ca9f09e1 0x16e415485a104a2 0x250c10982170286) (w 0x1154273847d0d66 0x128424f8b0b089e 0x1b3c47583df1612 0x1814354874f12c2)) (q (w 0x1f4c3ff874b0e5a 0x111223ec7f50fda 0x121419d8b09880a 0x5e40a14b0d9146) (w 0x2c4620b8444961f 0x2c1a589c3490a69 0x2c5e1ef8b1591e2 0xefa206c6d90819))) (q (q (w 0x299236cc3c115ee 0x141c55f4af7953e 0xdd446a87fa9633 0x14fc3fc8b030692) (w 0x1b3c4e985930a7a 0x1394056874f0d8e 0x1fd422a832d0d72 0x15d424f84a10fda)) (q (w 0x11fc03b8ae6815b 0x2b9e283856c88ff 0x2c0c1b783750ff6 0x12843f687f50ff2) (w 0x11fc5144b1b893e 0x1eda23fc7ed0fea 0x11fc245861f0196 0x227c1ba88a3067e))))) (q (q (q (q (w 0x14fc2c985990396 0x269c36789d31636 0x1f4c3a4874f0d8e 0x1c5c35a84e509ce) (w 0x1fb43fa84550cfe 0x1ff4056849f0942 0x2b658b87ff08fa 0x16f20e5c3490895)) (q (w 0x2c2a12cc5e104b2 0x11f61ef874f12c2 0x10442d640ad815a 0x11fa219c43308ff) (w 0x9642ed447f8b8e 0x1c5e04e844a84b3 0x2c2e12085c90b5d 0xa644c1816b0529))) (q (q (w 0xc24183831d15e2 0x169455e4b1785da 0xe641cb83be9637 0xf0c003861e963b) (w 0x2c861568142963f 0x12a2591c2790471 0x102a375c67f0dd6 0x1f62cf859d00fa)) (q (w 0x29b2592c0d50931 0x2ca624e8b27882a 0xdea595c38f1649 0x115433f8b030d86) (w 0x2c943cd467f88a2 0x15541c7867f094e 0x12743f887ed0fea 0x2b860478ae08cff)))) (q (q (q (w 0x8dc2d1855b0b95 0x1edc3f58ad5163e 0x2b84225833b01b2 0x124c24c8405017e) (w 0x1fd435a8b0306de 0x113c24e87d30fda 0x1394273845108aa 0x1d2c39686050ca2)) (q (w 0x692273c74f0d9e 0x16843328143045e 0x151c35c86ab0382 0x1b642b084050baa) (w 0xe5c53685930b2e 0x19fc3fd84e7073e 0x139422a87d30fea 0x1d24389874b0e5a))) (q (q (w 0x1b1c4e9874f0d9e 0x1fc424e87ff08fa 0xe7c56144e7815a 0x156e29f85930b32) (w 0x1ffc3f687f50aaa 0x19fe19d844a8ccb 0x1aae1cf83970ab9 0x164c2cc8579161d)) (q (w 0x1f42dc85d50a52 0x1aac359898f0dae 0x139c33287fb0a02 0x1c14396871313a6) (w 0x1fd43a587490d8e 0x115405687d30fda 0x1ffc23e84e508a2 0x1fc424e8b270ffa)))))) (q (q (q (q (q (w 0x188438740ad815a 0x139e1a4844488fb 0x2c5236bc96309d9 0x28ba056c3df015a) (w 0x272405c470f81aa 0x14ec1b085368fd7 0x2b0e1798af29393 0x922579c2710ba1)) (q (w 0x2c0e17582e904c6 0xa02587c68501f9 0x90c2d74b1f844e 0x34c1744b258b92) (w 0xc82597c1bd165b 0xcec29a4b318d3e 0x2c061b78b009667 0x2cd619883491621))) (q (q (w 0x2bb259bc2451331 0xdbc24c4b39811e 0x2cf6122828e9677 0x1fca59fc6210e69) (w 0xce2056c0ad0e06 0x2b625a0c4b9096a 0x2b662b68573075e 0x19a63298669034d)) (q (w 0x12745a1c3df1335 0x2d1e11b85a0968b 0x14da5a4c3df09dd 0x9841254b4b82de) (w 0x2b25a6c297052a 0x10a448640ad9552 0x11ac2308338969f 0x2d4e2a5853496a3)))) (q (q (q (w 0xce2589c54b1625 0x22aa239c47708e6 0xa5223bc4310752 0x2a02455c44b0a62) (w 0x9241724a818706 0x186432f81a496ab 0x1d2c396859c96af 0x2d6e29e853496b3)) (q (w 0x2ea5aec2710b9d 0x25ac2434b5f8022 0xc1c1848af092d7 0x2b5e2038ad695e3) (w 0xb922f4c5e90b5d 0x13ba5b0c2450366 0x1b8c5864b638dee 0xe942494b0d8d92))) (q (q (w 0xea419c4b65875e 0x2bae24e8aea96cf 0x16c25b4c24505cd 0x2a1a5b5c5c50486) (w 0xd2c29a4a87848a 0x2dbe214890496db 0xf4a39ec03d0e79 0xe341e94b7180a6)) (q (w 0xde25bac05316e7 0x16fa5bbc98f0d7e 0x2de62ce85a304a6 0x168c3f482350c3d) (w 0xd04202809d0d7a 0xd4c00784450896 0x1fb429385290676 0x24544ba4b7b8fa6))))) (q (q (q (q (w 0x2df61ea899a922b 0x1cf25bfc27105cd 0x2d0424c473d817e 0xcc41a28b109703) (w 0x1d1e1c687469707 0x2b925b7c43116dd 0x14c4ed4ae5815a 0x2ac25c2c34b1622)) (q (w 0x2b43f78b85089e 0x2ac63f98ae507aa 0x2ac45c3c38d1461 0x1fba558c0ad0fde) (w 0x2e2628580ad0e8e 0x25845c483d5160d 0x2ac63f98ab10e9e 0x2b9654f8b7d15c9))) (q (q (w 0x1cf61c4873d0931 0x194439e85fb11ad 0x28c454f84ef0df6 0x1fbc1c4897507aa) (w 0x2ac43f98801015a 0x164c54f8b628e7b 0xf542ba87f90a7e 0x1cf4285856d0e8e)) (q (w 0x1ffc3f98ab10712 0x1cf605687ef1552 0xe2446bca330931 0x2c1e1c589749563) (w 0x2db43a083671211 0x13b25b1c7f70696 0x2d8c3f7473b8e76 0x1cf42868aa9015a)))) (q (q (q (w 0x3c35c834096c7 0xf942db8529065a 0x1b74563853f07ce 0x1fe405687ed0fea) (w 0x157a5bec74b0e0a 0x50c2bc85950382 0x178429486b302f6 0xf9c1f285b70b72)) (q (w 0x1fb43fa8ac70a7e 0x1ce438f85010fa6 0x1c4c3a5870511d6 0x13aa563c7f90e92) (w 0x2df647586f116fa 0x2dea5c4c32d0d71 0x1c143fc80ad0a7e 0x1dec227874b0e5a))) (q (q (w 0x1fe42808b7d08b2 0x1fcc39e87fb16c6 0x1cf63fe8aa90ffe 0x18825b1c3310999) (w 0x14a25bdc213042e 0x17ca2a2c54502b2 0xdbc1e74b7d887e 0xf543a04b8b80a6)) (q (w 0x2e3e1d18a36971b 0x2a3c4608a7f0b61 0x2af43bd87b70b8e 0x29ec1b2808f013a) (w 0x29fe1a587f3159e 0xf3a547caf70fe5 0x2e460298af7871a 0x10442e1c5c30b59))))))) (q (q (q (q (q (q (w 0x9144818a4a9727 0x2aa655487fe9207 0x13a462c37f1189 0x1fa4295810102be) (w 0x23c04e833b0f6e 0x12125cac449088a 0x18cc5ca84051716 0xfa41f287590d6a)) (q (w 0x1fd458a83d509d2 0x11443fc853f0fda 0x1d3c374862708aa 0x11643bd874b0e0a) (w 0x2b9405687ef089e 0x226c50e8b268c67 0x18cc3f84a1d8fee 0x113c5548801143a))) (q (q (w 0x1fcc05687ef151e 0xdfc1e546338e7a 0x2b3c2d28b6c8e7b 0x232646486fa943b) (w 0x91a547c345135d 0xe8c5234aa984c6 0x8e633d8238948f 0x2a2a33dc6b30e65)) (q (w 0x2a2e05f8a9b019a 0x228254dc6f709e1 0x181c3ff4ae587e6 0x2e2e2148416962b) (w 0x24225cacb8d09e1 0x1bc45ca4b978c0e 0x2b43f787f311d6 0x1fcc5638b14972b)))) (q (q (q (w 0x2b1c5c887fa958f 0x13c426883d50eb2 0x1fcc40088eb0de2 0x1ff45ca80ad0fde) (w 0x1d045c28b728eb3 0x156a563c44f0696 0x1c7c58a84e508aa 0x155456387f911d6)) (q (w 0x1fc424f87ed0fea 0x2b43f786330fe6 0xd2c59a8b96958f 0x2c525c2c44f0fee) (w 0x1fe428088010dba 0x14fc5848b78962b 0x1ccc1a0800f0a52 0xd4c4c786b30cb2))) (q (q (w 0x1fb43fa8b150676 0x1fcc319849f0942 0x1cac280844f015a 0x1fe43a587050e92) (w 0x2b1c3fd850d170a 0x200405687ef0eb2 0x2422563c7f10ffa 0xf4a584c53506d6)) (q (w 0xe244994b158046 0x1fbc1a58633093a 0x2c542604b85815a 0xd9c574833906fa) (w 0x2e142868b6d0e82 0x18cc24e87f70696 0x2b43f78801158e 0x2d4e1a38b52970b))))) (q (q (q (q (w 0x2b825cac3ab0671 0x1c9c05f894b0ca2 0x2a0433284990672 0x12743fb8ab10712) (w 0x24d2332c0ad0fde 0x1fec28086dd0676 0x1ffc22a8ae90cca 0x1fbc3fe849d0c0e)) (q (w 0x1fe44008ac7015a 0x1fcc2728b850a16 0x199631987590842 0x25d236ec2a90c41) (w 0x2bc430183ab074a 0x242455e85ab126e 0x181c3fb832f0666 0x2b942cb47598696))) (q (q (w 0x180c20885750672 0x19444e98b1714fe 0x13c437d86f50d52 0x1fdc3ac874107aa) (w 0x1fc4251879b093a 0x181c3ff87f30c66 0x200405687ef0cca 0x1fee58d89088eb3)) (q (w 0x1d041b283671439 0x1fdc3ac85c70ff6 0x2004332834b0c0e 0xc823acc0ad0fde) (w 0x1a7c27885e10b22 0x1d2c4758961119a 0x1d6450087f78e9e 0x200430387ff0fe6)))) (q (q (q (w 0x15941138a8a8eb3 0x2743db87e915aa 0x112c3bd808f1306 0xd2c3ac844f08b2) (w 0x1fc43f980ad0fde 0x2b640086070ffe 0x1acc39988ed04b1 0x1fd447884f107ce)) (q (w 0x1284332859b0fda 0x1fcc31987f1093e 0x1ffc05687f90a7e 0x17723acc8010c0e) (w 0xaa418e877b84ba 0x250c10982170c42 0x1d2c47588cd0d3e 0x128427284550d6a))) (q (q (w 0x1fe43ac853f093e 0x1fc430387ff015a 0x1fcc3e987ed0fea 0x18ca056c8010c66) (w 0x2b605686651652 0x1344319c6f70b31 0x2a7c056466587d2 0xd2c4a240ad8fe6)) (q (w 0xf2c24684448def 0x2b638180ac8eb3 0x1112381c3451135 0x19e411e47d3868a) (w 0x1fa623284bc8cf3 0x24223f7c0c7090d 0x193c2ee47f38a0e 0x17440a585888feb)))))) (q (q (q (q (q (w 0x197c0d445f58bea 0xc143ce47f98c32 0x15c23fdc4a31032 0x6dc17448018376) (w 0x23c61ef880691db 0x7241ce84250cb9 0x38607080df02fa 0x205a0e4c4690895)) (q (w 0x182440c439d855e 0x113c19d862a884b 0x18ae26c8449089a 0x206232ec1b905d5) (w 0x141c2b949358c0e 0x260e212880a928b 0x280618082fd02a1 0x186250ec0c90c3d))) (q (q (w 0x187253fc203040e 0x12fc19c4a8b8196 0x128c5614a9f8986 0xbbc153831c9563) (w 0x80c1038142957b 0x231e1bf88c6958f 0x2b86174826305d5 0xba2572c80f02a1)) (q (w 0x6e41744ae981ae 0x10ce283843295e3 0x7fa58bc05707a5 0x298258dca2102e6) (w 0x5a429b4a618b36 0x2e164d283c09653 0x29ca12cc67b04b1 0x19ee03280690322)))) (q (q (q (w 0x233e106853f119d 0x29ce573850715c5 0x2b8e12185c50b5d 0x3fa5cbc16903ed) (w 0x126a5ccc0c509be 0xf2449c84430046 0x136c3e64b9b941a 0x1a7c39485a310da)) (q (w 0xba417688a10636 0xa6413082270496 0x28544e28295052e 0x142c202815b0ae6) (w 0x15c517849b1436 0x24e401280530046 0xd2c34583c902a6 0x1e1a1e4cb9b141a))) (q (q (w 0x2e6e14f864f08de 0x283458ac34b1629 0x2e7e30387ce973b 0x1f3c29f8567115d) (w 0xf4c19d87d10c0e 0x100c1d484990046 0x78449c8a0d1296 0x159e3e183e900b6)) (q (w 0x12645d0c98d0fa1 0xf2c1e783450046 0x24e450689cb0ace 0x252c53a84028acf) (w 0x24e45068975173a 0x126c51c8a3294eb 0xeac2014ba38926 0x27143a3856d1296))))) (q (q (q (q (w 0x2e8c20a850b0ace 0x272c02d8a750d16 0x124a2b3c939141a 0x24e419c840f1742) (w 0x24e4506838b1396 0x29d650683ef07e6 0x28345d0c053079d 0x126c49c4a7594ea)) (q (w 0x2e964c684969747 0x29d25d3c7050a51 0x29d649c8a0d0716 0xf4c23b80230929) (w 0x272c5d4c38b0796 0x2eae2228939141a 0x28cc5d6c3a90805 0x2eac1a28a751746))) (q (q (w 0x24e450689b3141a 0x26ce50689390716 0x1d1a5d1c5b50be5 0x272c1a283390756) (w 0x2ebe5078a0d0ada 0x74c5d789d914ad 0x103c285856d0ae6 0x283c49c8a0d082a)) (q (w 0x295c23b84449763 0xd1450c4bb3920a 0x2ebc5604bb59766 0x1054207850b0ae6) (w 0x28344e58a0f176a 0x89c4cc4a0f9272 0x1ca418f85a305da 0x2b06393871f0d52)))) (q (q (q (w 0xf5456088af173d 0x6144b848af8f9a 0x282c2bb857904a6 0x16742d1805d09e6) (w 0x18d44b0871f0abe 0x19d446d87130e56 0x1eec49e81a30cde 0x1e5c08f820f115e)) (q (w 0xce424e84bb069e 0x8c50d84c10932 0xf4c1ea803d00ae 0x1ed450689cb0796) (w 0x1d5c3e187c50f7a 0x103c2028a1f14ea 0x24e420a89c50f9a 0x17628f87d1141e))) (q (q (w 0xddc12986530d85 0x168c0ab85770af2 0x7a42af85630b3a 0x1c7c4c387110e52) (w 0x15d42cb411f8e4e 0x29d42b38756830b 0x26fa1bbc05d0886 0x29dc0ff820102a6)) (q (w 0x286c51983d50c0e 0x1264014802306ee 0xcec1a2898d0672 0x147c50689cb00ba) (w 0xe2c49c840f0fa2 0xf1a02ec939141a 0xa5422681530676 0xa845098a15013a))))))))) (q (q (q (q (q (q (q (q (w 0x1aa44688299055e 0x49c10c85990e4e 0x181c3e783e90a7e 0x1f4453a87570f86) (w 0x2ea4567405d80ba 0x15c438f818486ef 0x7b4286818591b6 0x54c1e3cb6d041e)) (q (w 0x15c53583671436 0xf42608339004a 0x25d41e98b9d07aa 0xd2c53a87571396) (w 0x1054506805d0f92 0xe2c49c89b3081e 0x24e2279ca0d1272 0x13522b3ca0d0716))) (q (q (w 0x126420783af1682 0x14ec2868bb30ae2 0x25d427989cb14d6 0x9449c8b9d145e) (w 0x1f241a5856707a6 0x7b2279ca0d00ba 0xd9c1e34185830a 0xf5424c83a90672)) (q (w 0xd2c1e9803d12ea 0x29d43ab89cb145e 0x286c0128939173a 0xd2c2b383d300ae) (w 0x54c506805d0f92 0x103c1bb43c789e6 0x1743e4834b078e 0x17649c8a0d1396)))) (q (q (q (w 0x21c21bbc3a91465 0x24e44e5838b1432 0x136c5068bab068a 0x19dc0f643c780ba) (w 0x2834499893889e7 0x8644bf87088acf 0x181c45c852705e6 0x20843d3810910e2)) (q (w 0x271424c80d901aa 0xd2c345850b175e 0xfbc3b285670676 0x103c19c8415141a) (w 0x136c4e58939078e 0x24e450688d700ba 0x159c1a289328acf 0x28341c58939141a))) (q (q (w 0x283c5d845679272 0x18d60298a0c8b3b 0x1c244c3889d03d9 0xf2402b852d1436) (w 0xf3c19d803d0c6a 0x1a2c2ce89c50796 0x17426d8a0d12ea 0xf1c2b3848d082a)) (q (w 0x14fc53c43c99272 0x18d602e84db0d16 0x21c40d185ff1241 0x287c31a8599023e) (w 0x11ec1db868b0b3a 0x21b420287dd10ca 0x286c1ea848f082a 0x22b41f98025113a))))) (q (q (q (q (w 0xea419c8a0d091a 0x136c4e5840f0ace 0x24e41e383c900ba 0x14340a98184823f) (w 0xd9c1ea853514d6 0x16744e2811e830b 0x22b401281850d16 0x22741a2848d082a)) (q (w 0xfcc3b28a1b0086 0x103c2b383a90672 0xf244e58939078e 0x2c5c02e84db141a) (w 0xf241d48339068a 0xf1c2078567091a 0x1764e58a0d1272 0xbcc08fc9fd063d))) (q (q (w 0xf1e1318310830b 0x10ac5b343c983aa 0xd74246c49b0932 0x16b413382468acf) (w 0xa458d459d8b66 0xf445a7844a8c6b 0x11241af834c8cdf 0x10542d94675889a)) (q (w 0x16b413385b28cef 0x70c4f5468b882a 0x1a2c12385b28d87 0x6dc5814729882a) (w 0x23460b68294915f 0xf3c1a5802d1635 0x6340b7492187a2 0x1e12499c5350a76)))) (q (q (q (w 0x2e6c4054939824a 0x25c61d78588927b 0x14ea4bfc36b0a71 0x159c1e749b38696) (w 0xd2419c456787a6 0x27161a58932937f 0xa424e5c4050b45 0x5c40a381890496)) (q (w 0x8340f449fd969a 0x283e17982d6941b 0x5760ae815713d5 0xd02509c65f0c31) (w 0x2eb250ac3231712 0x286e1e983cf068a 0x7a250fc72b0b41 0x8cc13f4a75930e))) (q (q (w 0x14645b6887494ef 0x8345694ac18a2e 0x28c43378a7a95a7 0x10f4487466f8696) (w 0x19b40f44b4f8852 0xca428789ea8cdb 0x2e26303885296cf 0xc725cdc3491265)) (q (w 0x18045ae4b9d8d3e 0x15462a885f28c03 0x16225aecad90931 0x113c33f4b9f83ba) (w 0x2eae23c84488cff 0x12625d6c94b151d 0x54c5214baf8976 0x184c33081649487)))))) (q (q (q (q (q (w 0x2ece280885e9763 0x2ed62b783a50ae5 0x2ede023804d0ead 0x2edc3df80430ec1) (w 0x26c64d880ac976f 0x23a25dcc3e30b31 0x2e142784bbb809a 0x10542d64b8587be)) (q (w 0x1efc06187a2977b 0x2544e04bbf903a 0x2f0e5c983389783 0xba25e2c3df0781) (w 0x2e7e5da856f173e 0x2f1e1b283670be5 0x19aa513ca270c09 0x7ea0d2c1a50c3a))) (q (q (w 0x2f2e1748bc98046 0x2f363e381510356 0x105a143c1d5050d 0x1832247c48f0856) (w 0x1f1c0a84bcf8392 0x16bc39b826c97a3 0x177e39d85de84db 0x14da5e9c5070a75)) (q (w 0x9a41724bd58a0e 0x63c0c481f697af 0x2d561818b5497b3 0xba25edc57f0add) (w 0x2f5a5eec1ab0e46 0x6240fa4bd784c2 0x128c3d94bdf831e 0x1ec422c877497c3)))) (q (q (q (w 0x218422c878497c7 0x2084251879e97cb 0x2fa61ba83be97cf 0x121419d8adf0dcd) (w 0xccc20b8baa95bf 0x2f844314bab865e 0x2fae280881097c3 0xb925f6c4ff0a75)) (q (w 0x6e42b94bef85fe 0xcbc19884d297e3 0x2f865f0887097e7 0x7ea5fac09f0891) (w 0xce25fbc1b700a2 0x2f325fcc3f707f2 0x7740ec81450296 0xbac0ea8bc8979b))) (q (q (w 0xcbc2004bfb85ca 0x14fc2ca43ff87fe 0x2ba25fec20d0803 0x1d45914ae9860a) (w 0x196430c4b23849e 0x1d3c36783c097ff 0x1f02600c4dd06ea 0xdd42444c0386ea)) (q (w 0x301e06b8496980b 0x17c40cb836b0aa5 0xdac1af88d48be3 0x302e0b582469813) (w 0x2d2a606c54d0a6d 0x11fc3e84c0f8aa6 0xb45da83490672 0x29ca608c5070f8e))))) (q (q (q (q (w 0x304e283833308fe 0x90460ac26d0521 0x305e0a385531696 0x5ac29b81970529) (w 0x17445e885af048e 0x15f455f8443182e 0x6ec0de8c130672 0x15cc57381d30f8e)) (q (w 0x30461a485071822 0x1f42609c295048d 0x30466088c178c0e 0x17242a9832f14e5) (w 0x2f4412085af0b8a 0xb40dd81b51266 0x2354283853b031a 0x1cd42de45c99822))) (q (q (w 0xf8c03387569833 0x1c7c2ca85930402 0x1f043df84dd11d6 0xe3c503838d0042) (w 0x181c2a9836706da 0x235429d818d0a7a 0x15bc2ba85731822 0x91a60dc5070b92)) (q (w 0x2f360a5816d179a 0x1d5c5db820f13bd 0x14f4503838d00ce 0x304429d815311aa) (w 0x17242b785750ae6 0x16bc5e687b70a0e 0xcc41b3836d0ba2 0x235429d818d0aa6)))) (q (q (q (w 0x77c0ec814b1822 0x15bc60d8bb50b12 0x2f0a3dbc5070b92 0x23543e387b70a96) (w 0x141c2e48bb51822 0x1ede1c483ce8b93 0x277e1fa8055079d 0xc36186814b061d)) (q (w 0xc3e092829f0ea1 0x240628089010d8d 0x1dda5e1c3670aa5 0x16a41254bcd88b2) (w 0xdd44494c1184ce 0x307601281f69837 0x7d260fc24b051d 0x2482610c19d007a))) (q (q (w 0x30740fe492180ae 0x308e2e487cc983b 0x24fc3ab81270f85 0x30961d58570927f) (w 0x2f2613c4ad1481 0x1344034c29810e 0xbcc09089649857 0x1a760ec869c92cb)) (q (w 0x2ada300c4350c01 0x137c55d4ab78a32 0x1ade28b86b69577 0x2be223ac4dd08e9) (w 0x13845684af988c6 0x24c626f893095a3 0x2d9a616c4db0e9d 0x273c55f4b678276))))))) (q (q (q (q (q (q (w 0x28a61938a28957f 0x6925bbc32516ed 0x4d40ae41a5826e 0x2be62638af882bb) (w 0x2f125c1c46b1705 0x13645a44bc589b2 0x2ac626b8ab09693 0x2bea5c2c4d91709)) (q (w 0x13745334afb89b2 0x30be17988be94cf 0x13a2c3c1d30b0d 0x16ba618c6170c62) (w 0x23ea619c7370ba2 0x14042944c35839a 0x30e62bb88fa986f 0x2b32186c30d04e9))) (q (q (w 0xa45e44c3b8a36 0x14dc4e48552987b 0x223429f8898987f 0x310e2d5850a9883) (w 0x1522622c66102c1 0xf8c422447d88fa 0x2743bb4c478eca 0x15bc5da85889893)) (q (w 0x222429f88949897 0x313e4408150989b 0x1782628c3750ac5 0xdb400c473b8e76) (w 0x314e04e829086db 0x142262ac24504d9 0x91459e8c3302d6 0x31662618a4098af)))) (q (q (q (w 0x54262dc51702a1 0x10b42e74c5d847e 0x1a5e32a869698bf 0xba2630c37d1481) (w 0x14fc2ee4c638056 0x319e0dc8bca98cb 0x187a634c0c10c3d 0x31b635a8c6b8126)) (q (w 0x2b12637c0d70931 0x25c42b84c71871e 0xba41808c5c98e7 0x8fc1714c7585d6) (w 0x2dec35a4c7785fa 0x31ee01182e898f3 0x1124226835f146d 0x91411f85ce946f))) (q (q (w 0x31de0698c768b9f 0x246263ec5750b29 0x7642b74c7f940e 0x83c3ab4c819896) (w 0x1a5634a82e89907 0xa3a622c6371889 0xb41e74c8582da 0x5ac62e4c87804a)) (q (w 0x1f2a644c291052a 0x8cc14045c98b92 0x2f5c5ec8c5a9917 0xad415c8c5a97af) (w 0x323e17f82e6991b 0xf125bfcb7f1509 0x28ba648c74f0d9e 0x542649c029005a))))) (q (q (q (q (w 0x56c4034c959092 0x30c3d24c979096 0x326e07f89311933 0x215264ec50110b5) (w 0x326264fc84506ea 0x5cc60e4c99819a 0x200c0d188129943 0x31c06687969947)) (q (w 0x137426f87be994b 0x32a6062879e994f 0x32ae0ad80950f19 0x24c2656c9a708e9) (w 0x542657c1eb1252 0x259c1e04cb190ea 0x29d4302496783d6 0x205c0ad888a94eb))) (q (q (w 0x28f451b84969967 0xd9444d4cb5882a 0x1b0c0f44cb786ba 0x15cc62182ea9973) (w 0x310e56280d9037a 0x1c86106872117f9 0x252429485b513d1 0x233431187050bba)) (q (w 0x15bc1008c7c93d3 0x2f6a63ec1b91796 0x179c5424bdb8366 0x83418f4cbb98aa) (w 0xa7c087831c997b 0xece1d98588997f 0x255a660c04d1089 0xec2654cc3809a)))) (q (q (q (w 0x2702662c0f101da 0x221a663c20b0086 0x7b449d881302b6 0x1940c8821e9993) (w 0xa843a84ccb80d2 0x333612285b08ea3 0x1a2522c14b1489 0x3ca667c1df03b2)) (q (w 0x10c07f4cd1893a 0xb044a44cd3819a 0x2c161578b0499ab 0x15ca66bcb7b0e69) (w 0x6a40f44cd9871e 0x30cc0de895899b7 0x2a4a4acca85048a 0x166c60f4a9388aa))) (q (q (w 0x7ac004816499bb 0x340b14cdf83d2 0x2fee0db8bfa99c3 0x5b461f81931839) (w 0xc40764ce392b6 0x186432d8cde99cb 0x186432d816299bf 0x15ee1cf857a99cf)) (q (w 0x2622674c1bb03f5 0x1c542af498980a2 0x33b602b81fa99d7 0x3032621c38f1885) (w 0x45c56e4c0d82d2 0xdfc2b84cef89b6 0x33ce0a981f499e3 0x7e267ac0990c1d)))))) (q (q (q (q (q (w 0x12c30741f9833a 0x28a42434cf78192 0x33ee1f28c7899f3 0x16fa67ec4a30fdd) (w 0x196c30c441f883e 0x239e4738ad08b7f 0x183a67fc4a31335 0x340e30c8d018192)) (q (w 0x13aa67ac09719e9 0x68c51344eb88aa 0x102e358840a944f 0x168a682c69f0635) (w 0x140c20fc59f083e 0x186431086570e6a 0x140c2dc859e9a0f 0x187237fc6ff0286))) (q (q (w 0xd642a44d098092 0x71c0e685970b2a 0x18842118c189a17 0x343649481ea9833) (w 0x15cc50380290acd 0x73c0ec85709a1f 0x344e0b68c1c9a23 0x2aaa68ac2ad1235)) (q (w 0x108c2de4aab832e 0xf322dec5dd0bc2 0x13449845e186de 0x2b1e6848ac69a2f) (w 0x307a512c3751449 0x127459d4d1982ce 0x24ec30882d69677 0xa843ce46118346)))) (q (q (q (w 0x8f637c823c9a37 0x14e237cc1b71659 0x19040684d1d8676 0x7f405640d18c2e) (w 0x80401e815303ca 0x4e403c823c9a3f 0x348610a8320847b 0x1a5c17d4d23853a)) (q (w 0x2882692c2510d2f 0x7c07a4d2780ae 0x16062c085709a53 0x1862695c0110171) (w 0x12c0684d2d8536 0xfa41ef876081a3 0x238e06288e29a5f 0x173a698c0491515))) (q (q (w 0x86c0fd4d33886a 0x30ac3dc4d358356 0x27ec1ce877c9857 0x34de0268100873b) (w 0x34e610e816703f9 0x33c269dc20d117d 0x56c4c24cf18afa 0xe5402486ac930b)) (q (w 0x12245cc84090836 0x269c1ab8651090e 0x1d244cd860514ca 0x238a69ec0c50946) (w 0x11c4fc48e38946 0xa843ad4d3f8416 0xe3c2b84d418ee2 0xf7c3198b489a87))))) (q (q (q (q (w 0x351624e80f48c67 0x351e5a48963124d 0x1ad26a4c8570dd5 0xc72252c4a7094a) (w 0xbdc31044a785ee 0x307a6a5c31d0d6a 0x14442ed4c1f82d6 0xa6414a4d4d8a2a)) (q (w 0x7b419081531a9f 0xc7c0f182d69aa3 0x2b72349c6a70d26 0x2b763e787b90542) (w 0x1ab26a9c4e5090d 0x189c5cc4d558196 0x35664e985949aaf 0x266c4d383950911))) (q (q (w 0x249a6adc4a10e92 0xe407946c58d8a 0x54462e8c8e8073 0x35761338150991f) (w 0xe26afc0cd1005 0xac1da40398612 0x358e04480ee9ac3 0x23ea6b2c18b0529)) (q (w 0x27fc4484d678942 0x2d7e15b8b5e93ff 0x314a04dc6390135 0x29d231cc2b30482) (w 0x8343a84d69833a 0x35b601880649ad7 0x3ca6b7c1890a6d 0x8cc3474d619ac2)))) (q (q (q (w 0x185c32080ce9ae3 0x49c3aa40cf80f6 0x63c16146418242 0x13ae1ed84ea9ae7) (w 0x2b5e2448ad7090d 0x214268dcd1b0f61 0x313a6bac8070542 0x1e8a572cae50542)) (q (w 0x4846174d778242 0x1f6c41988fa9af3 0x127c35a4d7b90ae 0x35fe0c581709afb) (w 0x2a326b2cd650175 0x2ad25adc33b16b6 0x128c23a4ab58346 0x73e0e781509b03))) (q (q (w 0x360e4148d810f3d 0x168a6c2c15b186d 0x319441644838906 0x1a145cc4d87904e) (w 0x5bc61f46858946 0x20bc49887d09b13 0x2743f58c529b17 0x1eea6c6c44f0fd7)) (q (w 0x298a6c7c81d009a 0x15d44914d91821a 0x4243d34923833a 0x45c09287769b27) (w 0x44408687749b2b 0x1ddc08d87969b2f 0x11644284d979b2e 0x4d45d84d998f06)))))))) (q (q (q (q (q (q (q (w 0x83c2cc81ed0a8e 0x2ec622c882c8a8f 0x22623b4c76902a1 0x1dfa6cdc79508b2) (w 0xf7c6cc4bb19762 0x1e8a6cec4ed09de 0x22a08dc7830236 0x367e07680f3086e)) (q (w 0x25626d0c42704b1 0x1345df49598a0e 0x15c26d1c10101fa 0xe8c0174da593b2) (w 0x362e6c588629b4f 0x218a6d4c5330899 0x2f8a6d5c82f019a 0x112a5f1cbb11b22))) (q (q (w 0x3343ae4dad9612 0x40407e80430ec6 0x36c619984789b5f 0x12526d9c3d512e9) (w 0x1345c24db581aa 0xd2c5608dac970b 0x20bc0d188929b5b 0x2f0c5838b349b6f)) (q (w 0x2b045b68b091212 0x36b2484c51f0696 0x51c60f4b078a3e 0x307e28c85349787) (w 0x15ca6d6c34b0895 0x238c42d4db9837a 0xd7c23c4dbb8f56 0x2a826dec449089a)))) (q (q (q (w 0x2f9c40f4dbf8a7e 0xf941f38da097cf 0x23cc53288e10e72 0x207a6d0c53f11d6) (w 0x151a6e0c79f018a 0x2745af4547801a 0x282e29f8a0a9b87 0x151a387c38f0e1d)) (q (w 0x23a407f81ed0192 0x454021820f07d2 0x261c505874f0c4e 0x151e47586050e3e) (w 0x1e926e2c20f0cc9 0x14da6e3ca631182 0x7aa6e4c16b0326 0xfa43aa494f929e))) (q (q (w 0x160c1d58cce9b97 0x2bec08d45838b0a 0xda400c411b94ca 0xdb21b4c06300d2) (w 0x77c1d9436d8332 0xece10d898883bf 0x33f24c4c4dd17d1 0x136c6c84be989ae)) (q (w 0x330e2708cc299fb 0x2a4a5bfc23f16fd 0x144423e4a9389b2 0x2d5e09b8b5688fb) (w 0x35222bdc5130af5 0x44c6634d499066 0x136e26d8b0e998f 0x8a2587c1411a15))))) (q (q (q (q (w 0x135c47142298272 0x2eee2708bba91c7 0x315a342c4d70d09 0x5146504c57828e) (w 0x324626e8c909943 0x962473c4e111cd 0x135c69e42599a9a 0x136626c84ea89af)) (q (w 0x334a275c4dd1809 0x4344714c0589be 0x1a16086868491c7 0x135a26ec4dd15ad) (w 0xf841e044d7821a 0x74e0e9815095af 0x2a82669c0c70f65 0x4245cc4d0b9882))) (q (q (w 0x1dcc43187b30086 0x77462541098fa2 0x267e0b3899e9733 0x8e2625c16d187d) (w 0x364c3e142398006 0x2082320c6410eca 0x1e9a39dc82d0e76 0x1af41a04107820e)) (q (w 0x150c2a088fa8d7b 0x55e0ab88fa9a7b 0x23ee22c83e90ea5 0x242268cc1471a31) (w 0x24265b689b3031a 0x24ea6c8c0c305a9 0x139c19c493b930e 0x364e2278aec89cf)))) (q (q (q (w 0x37363e788e10f91 0x14b26e7c1531379 0x101419d85a31486 0x13aa521c4490896) (w 0x4542684dd1818e 0xf5457b8d2e9ba7 0xe346d28af69bab 0x369601681fa95ef)) (q (w 0x33a26ebc1671839 0xabc4674ce980a2 0x376e35489269bb3 0x30ca6eec1250efd) (w 0x914548850916fe 0xf3c0ec89d89bbf 0xe3402b81fb0ae2 0x34c6ef4de18376))) (q (q (w 0x378e48987c89bbf 0x379610684e9022e 0x323a6f3c4e30c19 0x2cf26f4c2e90606) (w 0x8c0a8816717be 0x249417582ff0606 0xf325efc245036e 0x1264221898d07e6)) (q (w 0x37ae029838b0936 0x12841f380491aa9 0x23cc4748ad50b6e 0x34aa6aac8e114ca) (w 0x6c46474d2b856e 0xabc3a94c8f9bd2 0x371629f88cf1b8a 0x331a6f4c38b1095)))))) (q (q (q (q (q (w 0x1e343b587c9055e 0x22d40804dc59b8a 0xf7c02689431bdb 0x35543c84def841a) (w 0x1e143c087790f12 0x91430a87749aab 0x37ac3c28d5511c6 0x1e2c3bb8def0f06)) (q (w 0x185604788cf055e 0xc1401880811a89 0x25846dd80a509da 0x1a8c3538deb0c76) (w 0xabc6f789271096 0x185443a878d0f92 0x180a040c08f1b8a 0xba230acbfd0aea))) (q (q (w 0x54c69d82ed1ad2 0x233c14c863b852a 0xabc3624d45841a 0x2b40408d450f1a) (w 0x238c3c240819bce 0x1f22471c7770eea 0x238c15788cf1b76 0x1e1426b879091c7)) (q (w 0x1de43c087770eea 0x135c44447798f12 0x21cc3e487ab10b6 0x233c6b4c7df1072) (w 0x23c4818779055e 0x2b406980d911c6 0x285429340818102 0x1c14024850107ca)))) (q (q (q (w 0x1d2c474878f1286 0x1e441828b2f11d6 0x37bc3c4820d0ef2 0xbb469d48e38eee) (w 0x238c12282e71b77 0x23c22a845108b2 0x250c0218dec91c7 0x116410688fb0ea6)) (q (w 0x1e2c6f588e291f7 0x1ddc47d8def1b32 0x27d2471c08f08b2 0x1de449288b505da) (w 0x34c06c802901fa 0x23c3bb88e3017e 0x180a471c459041a 0x2cbc21582e90b0e))) (q (q (w 0x2eac3bc8417060a 0x130419c458789c6 0x1b244a149f5868a 0x36641ef804d0786) (w 0x1ddc2c3840f13ea 0x112422c878b041a 0x161e227844b0676 0x161c06980d90ef1)) (q (w 0x240c22489810b9a 0x116445d88bd11c6 0x379c2718081089e 0x27e2040cd95015a) (w 0xbac173819d05da 0x1de604e80808b0f 0xba40ce86fd14e9 0x323c15b863a8dfb))))) (q (q (q (q (w 0x2b41068d4510ea 0x18ee6f380810ef2 0x1c7c2da849d0c29 0x185647588e114ca) (w 0xb741484779815a 0x35a446787790532 0x34c06c809d1206 0x18ec0408de7015a)) (q (w 0x185617686148c77 0x1b123bcc8eb1285 0x36ec10686fd0532 0x1b1604080ad013a) (w 0x1bf60a98d4f124d 0xadc6b28d2b0261 0x5c46a787208263 0x10bc30181310aea))) (q (q (w 0xb7420b848f0b9a 0x240c6b489810892 0x138c06980d9013a 0x18ec22786c5015a) (w 0x1efa040c0811bce 0x2bf44568de515f6 0x7c01280f3093a 0x1f1c18282e9005a)) (q (w 0x4146f380ad0f2e 0x4c604081170242 0x4c40b8c0d30f2d 0x2060408121022e) (w 0x3682098c66d063d 0x233c15787890f02 0x166c6aa87768c77 0x19b6467863b055e)))) (q (q (q (w 0x209c3e48a9710b5 0x2f9454b87768d8b 0x1b1433684591762 0x37ac6f787828cdb) (w 0x233c157878b0eee 0x3662390c08f1b8a 0x1ddc47d8def1bd6 0x1e0604784590f16)) (q (w 0x1f246f58def1095 0x1e046e2872110ea 0x2040568de70cda 0x185469d4721811e) (w 0x1c8604e87208c2b 0x13b430f83e71af9 0x1e0622c809109e2 0x4a401880391995))) (q (q (w 0x1e2e2cd89fc8f13 0x354a31dc0ad0c76 0x1d3c20289430dd2 0x1ddc22480cd11d6) (w 0x113c22c8bb117ca 0x18ee056820d0c76 0x258446f83e50f01 0xabc04989270d4e)) (q (w 0x22ec3c687c910b6 0x18ec3ef883910e6 0x18ee05684e30cda 0x30d2336ca9b0b31) (w 0x22a415682a90a26 0x249c5fe83e5114a 0x1a7c38f89430e0a 0x834475874b1a76))))))) (q (q (q (q (q (q (w 0x114422a87818a7e 0x14c3c448bd8c2a 0x1dac24e83d51096 0x151c53288f30e8a) (w 0xe22a3c839015a 0x332c009878995fa 0x4a401888cf80ca 0x21d41ea88f500a6)) (q (w 0x2ac42a387aa91c7 0x18422a3c0ad041a 0x26ec44386e90d26 0x23d44718b91090e) (w 0x184641383d509ca 0x212a3bcc20d0ef1 0x10143bc83df0c22 0x3342a3844f0892))) (q (q (w 0x22f441387c910b6 0x2b413b820d0c76 0x151e6f380810e42 0x113c224841513f9) (w 0x2672308c0ad0c2a 0x185624e84bb1376 0xdbc1c58b851095 0x185610686150932)) (q (w 0x27d442583df0ef1 0x113c224844b081e 0x184443a87c90c2a 0x2b46f387210a8e) (w 0x358c19c45478102 0x233c1f983ef15fa 0x378a308c03100a6 0x1f1c30887bf07be)))) (q (q (q (w 0x45c6ca893f0f2e 0x151c082820d0242 0x151e0568de709c6 0x11446d085b711c1) (w 0x2ff445287810a26 0x244c38f870507ce 0x14fc10688eb0e96 0x18ee4dd8d3a8c2b)) (q (w 0x13942c985570ab5 0x114429f848b090e 0x2bf4301472188aa 0x19466581d50026) (w 0x10041ea857500d2 0x1e06475871f1226 0xf9c3598b21124d 0x1a7c17882ef093e))) (q (q (w 0x34ec53288f31ab6 0x1f7c05f885b11d6 0x185441388731072 0x22f604080ad0a8e) (w 0x185445e80d50c75 0x18ee05680810a8e 0x2ef416c896b10b5 0x27f40d182270b9a)) (q (w 0x2e4428488871302 0x1394224884b080a 0x2741ea83df11ea 0x18ec22788bb0ef2) (w 0x2b42718615104e 0xb660408547017e 0x1f1c6e685b50f01 0x365449f80db0f92))))) (q (q (q (q (w 0x414056820d09c6 0x379c04082d9022e 0x2062a38023003a 0x1e5a30acde50159) (w 0x45c090808101aa 0x2062a382d90c2a 0x1d5a16cc1290c21 0x7d401e805111d2)) (q (w 0x12922a3c08f051a 0x20c43d183e716f6 0x23cc5328d4d0fb2 0x184647587390e8a) (w 0x54c0b389bd1961 0x113c22582950676 0xc7414c82a90c22 0x1a7c38289d10a8e))) (q (q (w 0x23ac3a582010432 0xbfc18181b7117e 0xba417582ed060a 0x18b44c74547836e) (w 0x134402783e7093e 0x1bc43a288f314ca 0x734200461191d6 0x1ad45bd8621117e)) (q (w 0x238415682a9084e 0x14fc45288a91b7e 0x35343a587050e3e 0x1b12213c8eb0e72) (w 0x216c4988611000e 0x109c41c88270f92 0x29946a683e507ce 0x189c475873911e6)))) (q (q (q (w 0x2f8c3bb46118e9e 0x2f9230ac08f013a 0x2743bb8bb11182 0x335c2de462d811e) (w 0xc74190825d0c77 0xa542cd82990bba 0x2a940a9850f169a 0x1de629f88a9137a)) (q (w 0x1d45bd82ef05a9 0x1ad4272860f1286 0x1c6ad8487131e 0x216c3628931019a) (w 0x20e443988270f92 0x101419d87790fbe 0x11543168a7d0896 0x1844227845908a2))) (q (q (w 0x189c47587390d3e 0x1814314874f0dd2 0x1262308c74b0e0a 0xf9c24e84271bd2) (w 0x1d144798a6507ca 0x1e442808a6e8c5b 0xe3c20284150f1e 0x2b5424c849706de)) (q (w 0x18543bb8bb10976 0x1d3c313808f013a 0x18563a4872b0e26 0x1854225833b0ef1) (w 0x1c1447587390d3e 0x185622c844f0e96 0x212c5a48b3b1145 0x112c207833b13ea)))))) (q (q (q (q (q (w 0x21d445d809d14fa 0x1844316844f0c2a 0x23ac3a786f10d9e 0x2846de461589c6) (w 0x151c0f086148c5b 0x18560dd8cd88a8f 0x151e04085471bcd 0x1a7c39c87050ef1)) (q (w 0x109a362c8eb0e96 0x23cc53283e507ce 0x23c56a8c48884f 0x292c5d9885c8ef3) (w 0x13fc287872118fe 0xcec4de8aa502a6 0x1de4224844b080a 0x2294213844f08b2))) (q (q (w 0x1d2c38f86e90e0a 0x1c8629f88eb0e9e 0xf541ef8a331095 0x216c251899b0f03) (w 0x34c06c87210f56 0xcec3624721817e 0x113c22c87790896 0x8045e44427884e)) (q (w 0x129436e8cee8d8b 0x85c10987ab1376 0x18444cd894301aa 0x21cc41c87df11d6) (w 0x115405f84270f92 0x1c84213878111e6 0x151c05f808103c2 0x151e20885b0884f)))) (q (q (q (w 0x184609081170f2d 0x184436ec3050df1 0x41467286108e43 0x1de6125826304ca) (w 0x125a3c0c1170f7d 0x19fc6df48758976 0xa440a982990a56 0x1c1429f8779169a)) (q (w 0x1e245e847798e96 0x112c23681170f8e 0x54c0b3852b0676 0x1844271893f020a) (w 0x30723c4cd95013a 0x13a42cc88a58402 0x1e2414a82991b7e 0x1c1404e87790c72))) (q (q (w 0x14fc475874b0e3e 0x138c49f8d950e42 0x1de608b87c88e43 0x109c0408de70e42) (w 0x1e2606986108e43 0x45c18a868f0f75 0x365414c8c53044e 0x804679852a9177)) (q (w 0x13a422585990676 0x27445d8dbf089e 0x23ac3a5871f0e0a 0x1e243bc8d950a7e) (w 0x1c8405f80230052 0x183a040c4270102 0x4c03244e980ea 0x107c2bc8b3e8e43))))) (q (q (q (q (w 0x225444885010abe 0x89c122819d037a 0x249c17382e904aa 0x1a7c389872b05da) (w 0x1f9447587491a76 0x2264647817710fe 0x1e263ff888b1102 0x10842a185411acd)) (q (w 0xfa426885991336 0x22ee475871f0de2 0x244155815d1971 0x12442882d90f26) (w 0x1f3c4618931009a 0x220443f883f0fca 0xbbc17887ff041a 0x22ec3b88861105a))) (q (q (w 0x21fc41f87e510c2 0x18144c3874f0c4e 0x1ec469d82ef05e2 0x249c106882d1af2) (w 0xb663ff88eb0d3e 0x228c2b1852514e9 0xe3c428889113fe 0x12ec24c836f0716)) (q (w 0x1b3c38987b105b2 0x8343a787491af2 0x222c44c882d0ffe 0x226216cc0810f12) (w 0x1440fa8167191e 0x22fc10082190ee2 0x20444082e905da 0x31e2292c2d9036e)))) (q (q (q (w 0x1a3c1f3841b049e 0x2fa418e8a651ab6 0x128c6bc80c719fe 0x1ba4475869f05e6) (w 0x150c158441b8e9e 0xfa426885990146 0x122a158c71f0de2 0xbc30b836f00ee)) (q (w 0x1dc402780310c62 0x89c2e5819d0562 0x24c404780070522 0x15c3e788c3019a) (w 0xb640f08277076e 0x1ec43a786e90c4e 0x20fc43f88610836 0x22fc17782f10fca))) (q (q (w 0x23ac34f83210532 0x204292882d1116 0x128424f8d3c8563 0x21441ef8b490b32) (w 0x22fc17882ef0562 0x1bc443f883f0fca 0x20b444588eb0e3e 0xac604088610a4a)) (q (w 0x6b4329824d189d 0x13c69c81fb0c62 0x78443f87e5076e 0x19a30bc77100a2) (w 0x112c1a6894b06c6 0x185c4288745089e 0x230c498808f000e 0x1dc402880310f9e)))))))))) (q (q (q (q (w 0x80410c8213042e 0x218420d87b10562 0xb6443f883f0fca 0x1494416874f0c4e) (w 0xe2c2b342b18102 0x20416c888100ae 0x23c53146178562 0xefc19d844b0f9e)) (q (w 0x20b43d8849906de 0x1baa318c49d07be 0x165c2cc839f0a82 0x1e2613280f48ca7) (w 0x1dc40288da50931 0x37432982010432 0x113c24e84210c62 0x21441ef87451692))) (q (q (w 0x1b3c158847b0c2e 0x1d3c378871f0c4e 0x222c43f883f11d6 0xac6040852505b2) (w 0x34f216cc0771451 0xc7c2cc82f105de 0x1bd4354852593a6 0x188230bc4f10df6)) (q (w 0x1494326463185e2 0x31e2292c8b50d3e 0xd32329c457157a 0x4a4225806906ba) (w 0xc43298793013a 0x149410082190ee2 0x20fc3f288b50d3e 0x21441ef888b10fe)))) (q (q (q (w 0x364c2434653889e 0x23c3a786e914ca 0x218425188bb95aa 0x34c06c87cf0f62) (w 0x22f615880bf0102 0xac405f88bb0f9d 0x2852467c08110c2 0x14b43a288f306a2)) (q (w 0x2d345218153089e 0x225443f88910a02 0x1d2c38287490e56 0x189c4988007011e) (w 0x15cc4168a970e9e 0xa4015888b0a16 0x1f3c250849f117a 0x2041588861119e))) (w 0x11c7 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979736741134342),(28,76472675437228434505547921),(46,1835103),(62,111838108835827811588194388),(63,127242468005662085500534803),(64,9150620989087667724382),(77,14462490561363849658374),(86,11677712430),(103,205517995937372218446829543430),(104,14955417426364607916704153666395979791),(112,212523165492200682788326650029407069528578917757329434),(131,8264843959342521901081),(132,10552672637125198479407),(141,62265435778904875860721752),(143,2213875027614258954266),(152,2213825487468602114080),(161,14905419600110310195234),(171,140212952225284553751133286757572687487010),(174,255045873673483133110347685906),(176,10846928735012546469894),(177,10847144907794660253702),(178,10847144912192706764806),(184,102814739316764),(194,2176931996571732779034),(210,19949416053143706691321862),(211,1342130966160048171),(212,1342130966965354539),(228,123708346933398),(229,127008090169494),(231,1026919682966642856),(233,1067478468093370536),(239,16913375373),(252,792729752825872427),(272,11879694480),(273,972892982260392139),(276,247607957310063223078939590662),(280,136355885326525),(284,163425616602537183590800834566),(285,11289920813158069854226),(286,34456821090472030252523526),(300,7626485626920758319577906935300162),(303,126034796609696959604080660),(310,9298276039463032791218),(311,544757696257672149703024877708),(323,6899915550115629490349),(344,74961887142624315939995680),(352,3547447),(364,34458075586179676921987095),(390,623995531137845708197954027668),(391,436900844592824345),(406,14499591248083033849922),(416,1468216364308684806),(417,1468229558448218118),(436,53198934889711963091353740),(438,15637610633),(443,121509928083611),(444,1486246156383649867),(445,1486246157188956235),(462,136351656902713),(473,11745468561),(483,1135011021960085660),(484,1135011021960126620),(504,1026944424327389391),(511,123159329751184),(512,1657391190574424112),(517,1824007332746125330),(518,1801502528748806162),(525,2028481149145902771803269584125981),(527,112443752355270242096021554),(530,15100985398),(531,74961887142606173998137376),(537,1094503917571219669),(541,73752592536779443454320793),(547,118761349890119),(558,297135835857880420980431011864),(568,1026944424662892697),(569,1121521666105114777),(570,104576031414278396255133725),(571,125359158403281),(574,297137347494716228791800496162),(575,139104530219221),(577,111829881506892948152139803),(582,8412701700842472407194),(583,133055739748507),(594,123314123386407213708361757),(595,1441182670641168413),(606,1139536065151606984),(608,1139531116141191322),(615,1135030266232520860),(616,12986944728738331623441),(619,2332724721747607905148502559416349),(620,12987052816778924777545),(621,29319845686869884500394006),(622,57491443542417847953778846112267059206),(627,8523422701530337919180),(628,14351864154961266008070),(629,12765628834750780792858),(633,3837283081693209870350),(641,194620672491619),(642,194621209362531),(644,15705358563),(645,16242229475),(646,16242262243),(658,390661273064132045320905266790280764604448),(674,13208413748962376736809),(675,134156727787698),(676,13282196222757367775272),(680,75264635318065311360942248),(681,136355079848104),(685,61146942240142593863819813062277922882),(690,423369154989801494),(691,8412701699742960402574),(701,32947139713123221101887532),(704,1058458625931321514),(705,9298226494914899878030),(706,138554371817644),(707,56523849801454888566390798),(708,138554371571884),(718,1094498968359354550),(734,113652751966364216383176756),(735,10884029392041627942946),(736,1139547611231699122),(737,1121529913046376658),(740,133606165790750),(741,423370803921633306),(742,136355885244595),(743,9298262511619103187123),(744,1135043461982617780),(751,299616551934922590019721297952),(752,936862535235256395),(756,75264598406563314047271062),(760,15638143161),(762,1117027413668823244),(768,134706416558269),(770,3539038),(775,1751936541212688390),(776,10469777441),(777,1769950939722170374),(778,129207784661167),(779,9409531959622792646427937711088207628937457844256),(780,14315123789751604543522),(781,2312442300355490579888528234397714),(782,1823994135250616326),(783,1842008533760098310),(784,15089887040847405711394),(785,3449143),(786,468418345470132256),(787,3514655),(788,3547451),(789,63474139989883294159470606),(790,9150593983438795227161),(792,123616354679162591376637986),(793,3837359667078278545440),(794,1035927981598662798),(795,14499591230488700059682),(796,133602945179801),(797,7626485626920758373605707690156066),(798,3514649),(799,3547417),(800,123155772473377),(801,3416349),(802,3514653),(803,3023135),(807,1117015865104793657),(808,3547423),(809,214781552436196948318394029243036432095011388778831904),(810,14794739135668052885538),(811,3187043),(812,3187015),(813,3186983),(814,1058448728716075162),(815,3186987),(818,31435650401717404901310481),(819,3219787),(820,262473513392659557448776220706),(822,31435650401717407048925216),(823,1040456872140914830),(825,2482270),(826,126457931743382),(827,133605831172274),(828,14352080331592878678034),(829,62871485144761566481203340),(831,10067058759),(832,3383607),(834,3579078221848289452046),(835,1292563332980850710),(836,436900847076179993),(837,133605831172277),(838,3383611),(839,423371354281492506),(841,129357276573792385525563407),(842,1058470169864003754),(843,247606446115881701997610811420),(845,3350845),(846,130307833077937),(852,3547457),(853,1630361895557636173),(854,247613398103517356855681761286),(855,3318091),(856,3318099),(857,14942313105852063088706),(858,15052993570294320398402),(859,133056746512539),(861,2842959),(862,1837511533753065478),(863,3187019),(864,1441184320109936669),(865,2028404386888390116774549011972102),(866,96218677207089),(867,3473502),(868,3383631),(870,3481935),(871,3514703),(873,2028478670243140771177216585777168),(875,11843246596168608317472),(876,827042477460491789297842208840),(877,486432744248049696),(878,139100771704989),(881,3383643),(882,2842911),(884,3514715),(885,247616118703174372530829410332),(887,14497234967),(891,1040455222873432206),(892,103366643802269),(894,11806740448372448354336),(895,549957784193497929607120731413282958934050),(897,1094495120471482569),(898,3449191),(899,1950088878576943126),(903,133606435152029),(904,3383659),(905,3416427),(906,3481963),(907,118760544854169),(910,133605831188693),(912,62871558931738411075223692),(913,103915594293390),(914,986402131606118542),(916,1094498968963334326),(917,3416435),(918,3449203),(923,133605831123122),(925,41210611589628740188066691079513505824),(926,1058460275534569670),(927,233653469315120),(928,15503851727),(929,123616539322239865447612450),(930,436900846807670816),(931,129207784571087),(932,3407966),(933,3440734),(934,1035946675645563080),(935,3506270),(936,544987235649716256),(940,8154447287659232092358),(948,810742502202146832),(956,126450683093025),(957,13872496536163193389109),(960,113256207859745),(964,66497856869826268782346380),(965,8486340044054076768371),(987,1058466322915647630),(1001,118761350357193),(1012,1139536065151607001),(1013,65289816507440175504367752),(1015,104575551798932480008347677),(1017,74962366992199753001402566),(1018,931005871208383140415272714336),(1019,4464548966684518973472),(1020,262473513614047507931055063074),(1021,57128644878783260614418486),(1024,129758144315567),(1082,1139531116342124698),(1101,133605361385670),(1102,1008901983707070513),(1103,1639370194860736556),(1104,11678122033),(1105,1504255607157899334),(1106,11745411121),(1107,9039999089586736652438),(1108,196819561537571),(1109,8597223188622178967702),(1110,113813011112078),(1111,1089973926376104090),(1112,11142049619144025038865),(1113,423371354281426970),(1114,3383583),(1115,2629919),(1116,1117019166458323040),(1117,29319919527921810527215642),(1118,74961887160654657368080416),(1119,51681073430560),(1120,10551947470165694996502),(1121,86447346669393527331102742),(1122,1058459725644046478),(1123,1058459725644292241),(1124,194067560792096),(1125,157783677075488),(1126,3449209),(1127,614087780763781085729307459616),(1128,1040432681274695830),(1129,8264979067335235330075),(1130,1094503917638443206),(1131,990912328505090250),(1132,125358889861273),(1133,3383599),(1134,299612622926008835875686055961),(1135,1585320401054597151),(1136,544999333499224152),(1137,614091407984119460652020121632),(1138,2842718),(1139,355801964828901393),(1140,423355959239426062),(1141,3383390),(1142,103366643802266),(1143,29319698112917294823981078),(1144,927841585306673206),(1145,436900846807679008),(1147,79171347423262),(1148,113811198918822),(1150,544999332895195192),(1151,3481959),(1152,4243233078744483151910),(1153,8966153550553756844182),(1154,1058466873409683663),(1155,100615380738099),(1156,1117025763998843087),(1157,133605428519114),(1158,1026940026280878283),(1159,8412692695292820635790),(1160,2547999),(1161,544992186069549104),(1162,127007553347782),(1163,1026937277300465809),(1164,1058448728514674830),(1165,269902968788123804504984715298),(1166,11142297321521979711530),(1167,1094477526137757846),(1168,114363102314671),(1169,8744526850458294542350),(1170,1094478076094898346),(1171,175925618925600),(1172,2482463),(1173,96722109052197495193927712),(1174,101167351095319),(1175,108205613165563492789141574),(1176,10551947470165694996494),(1177,1040455772025569454),(1178,16711598134),(1179,1040440377856114857),(1180,981868288160776225),(1181,15975362285431414972430),(1182,1008925625757204537),(1183,15033565217),(1184,13577348622738778431536),(1185,124523823969273488976773152),(1186,1094503917571096746),(1187,282280554095039643588122443794),(1188,1396182408629731366),(1189,14027399318),(1190,1117023015488192717),(1191,232747236229669978938445873166),(1192,10551974489564368805902),(1193,102266998014131),(1194,2629947),(1195,232747236229651964539936358414),(1196,76171477315286115515064503),(1197,1044962122311065775),(1198,15100739608),(1199,28411970586423007132172302),(1200,3514721),(1201,2892097),(1202,29319919527915765025341469),(1203,232756908816962640674497576974),(1204,2892123),(1206,3416379),(1207,86322065391674),(1208,138554371711148),(1209,8412728729038447321295),(1210,127007553347786),(1211,1843230),(1212,3481903),(1213,1396217593001721878),(1214,126456253759655),(1215,1040450824424702118),(1216,1035928531555958934),(1217,12214599734),(1218,3800452647788931833870),(1219,3547439),(1220,12322906976431257542726),(1221,1040432131183337622),(1222,1139536064883155144),(1223,14315123807345938333762),(1224,138550546104488),(1225,96218677297307),(1226,120960977592474),(1227,133606032556210),(1228,12617998514),(1229,436900847076114464),(1231,8670811988390934077609),(1232,1062978718233223343),(1233,1094504467595583658),(1234,2892111),(1235,3416411),(1236,114363102470286),(1237,2744607),(1238,14832607381),(1239,13960339654),(1240,13825851438),(1241,127008761307302),(1242,1044962120432017583),(1243,1040432130981970062),(1244,138548934582331),(1246,1612355193964904486),(1247,1040456872476901575),(1248,28411823012470417455759374),(1249,1053905541636317214),(1250,1040455772629549230),(1251,8634085096041432768608),(1252,127008761258150),(1253,1666447868322136114),(1254,8265123215508995563547),(1255,16309330130),(1256,113812004274351),(1257,3481969),(1258,2454453842596057850413397265711122),(1259,129206173802669),(1260,138554371612844),(1261,123159598211216),(1262,120410080493651),(1263,1013423729169260689),(1264,792727553399988360),(1265,8486484158686758821927),(1266,3039543),(1267,102816753819802),(1268,1042418959786412277014991396902),(1269,247607957051759260403119570950),(1270,2170465435547780508135207559380998),(1271,13872496542212319518776),(1272,11142315338119445266446),(1273,1612380482732572742),(1274,76472970792327787375550618),(1275,1117021357562339383),(1276,2213825487468602064910),(1277,136349642858551),(1279,9150639005139001606187),(1280,1026924631440031901),(1281,15772434587),(1282,1058466322848465038),(1283,15772434575),(1284,1441218404903419936),(1285,13577348630436500594705),(1286,166029410254886),(1287,1414162721406165018),(1288,1058448728581857422),(1289,11031603344631304355874),(1291,13651108582383788974135),(1292,9335079442422691348680),(1293,8265136754352538648718),(1294,123615100291544634567647238),(1295,1878064824006098994),(1296,96218677321870),(1297,11585073225236054728730),(1298,109411771653779054783848495),(1299,3948026603128125538351),(1300,34458075586179676921987090),(1301,118761148981398),(1302,123708951306390),(1303,133605361270938),(1304,127007486197902),(1305,13960339611),(1306,1026944424931451080),(1307,1026942225169875094),(1308,1026942225169916054),(1309,14094508182),(1310,120410617782426),(1311,99517681959056),(1312,125359426838732),(1314,136351858401432),(1315,1026942225236975816),(1316,1914089222441615402),(1317,1094477526070509718),(1318,1094477526070542490),(1319,113812742299790),(1320,133605361385622),(1321,120960976576539),(1322,1094498968963555482),(1323,1058466322915647686),(1324,6715398548333900587023),(1325,8154384215269987958920),(1326,93468153200689),(1327,1094498968359362743),(1328,124807925784691),(1329,86441664356061815668711446),(1330,436900847076180000),(1331,481935743771099215),(1332,2028466290842674116885172300431366),(1333,127007620407462),(1334,14765744338),(1335,7505387856700126030729720984199195),(1336,9003002016999626956948),(1337,9298253517067185127626),(1338,423364756406353958),(1339,11437499272096421175334),(1340,15033368672),(1341,127007687565462),(1343,14315123789751940145186),(1344,1139539913509396685),(1345,1139539913509298381),(1346,1099011914909311159),(1347,73450729886136926427529384),(1348,133604756594739),(1349,122407096840658888262115334),(1350,1657384043480358991),(1351,13960339657),(1352,1094503914618151066),(1353,12987052816778052313120),(1354,126455716888743),(1355,3468397745861227175958),(1356,12802477288001504935968),(1358,240188780772735499330029838367),(1359,1026944424931295389),(1360,544992735825428536),(1361,1035946675377078422),(1362,1612355193965133894),(1363,824256049930616982),(1364,103916332564659),(1365,1040455771153162409),(1366,1121523315976364201),(1367,1121529913046130869),(1369,129758144053323),(1370,94904624852840169098043423),(1371,128108541313191),(1372,1612413468148555846),(1373,12765561280205473407007),(1374,1441184319908610073),(1375,9298276039463033012434),(1376,15369625702),(1377,29319919527920163071852573),(1378,120410617757883),(1379,2028404384168196360188290884845583),(1380,8486515700934635012296),(1381,133606502392039),(1382,15839617250),(1383,127008090243279),(1384,10551893412126692425745),(1385,1441182120482701337),(1386,423355959239458838),(1387,100948885029553636389298190),(1388,1135036313882042570),(1389,238048294404128),(1390,9150404767373192331294),(1391,492728548786953075409384194062),(1392,102816485294234),(1393,1121529913046163637),(1394,9150404814659709632569),(1395,1094504467595583690),(1396,1139531114798727325),(1397,120410079993883),(1398,14496743507),(1399,544757697290793403921059741836),(1400,1058449279075868826),(1401,1135043461982617789),(1402,104576031423286146071412815),(1403,9298217472873043673230),(1404,1139544310682984601),(1405,53332488683599),(1406,1139536064882999453),(1407,1666456664415027250),(1408,12766097270135124099163),(1409,1089973926376063130),(1410,1441218407722090521),(1411,1117019716349190294),(1412,9150625517433354133702),(1413,1139544311555612853),(1414,1022603758023075036290379014218),(1415,13578425000093626638381),(1416,1089990971088339142),(1417,136904701657289),(1418,127007486197915),(1419,113813011087535),(1420,623996742166823858302160109778),(1421,1035927981598785678),(1422,12322848430735546228806),(1423,1396214294534086678),(1425,1378133375638200343),(1426,1139544311555645621),(1427,16309256411),(1428,1044962122311000233),(1429,129207382007965),(1430,103366643761309),(1431,129205234262173),(1432,226503153811488),(1433,127558852821063),(1434,1089998118048170185),(1435,133603280773303),(1436,14496194583),(1438,1094477526137757862),(1440,1026942225773822109),(1441,436900847076106272),(1442,995348850271707168),(1443,13651113095329265180691),(1444,1585320401323024416),(1445,8560329705972183711912),(1446,1089973376687325334),(1447,1026940026213752974),(1448,136904500256972),(1449,1121523315976560841),(1450,76473487157030168680571050),(1451,30225285546890752019488808),(1452,522480785271013458),(1453,111229698818180833809653831),(1454,9298217483321558515866),(1455,65288746528717261354746001),(1456,8966176069101918019757),(1457,8265136760399987286172),(1458,130306826453197),(1459,3652689537967054798854),(1460,1094478076094898330),(1461,1121529911972421813),(1462,127558852821199),(1463,1058466323519676623),(1464,113813011087505),(1465,129206509420686),(1466,129206509420689),(1467,32040223946947669793529928),(1468,112443752355270242096283730),(1469,1842027226665984034),(1470,9187577554573945405591),(1471,8966135536155247419546),(1472,8412701696994047139994),(1473,1121529362753642697),(1475,129208120107150),(1476,16711794766),(1477,133055538471123),(1478,15503843409),(1479,1026942225639629000),(1480,129206576603281),(1481,136905506963669),(1482,1067478470241165512),(1483,1040428282691272873),(1484,9298226495469085237418),(1485,1040455772226896046),(1486,226503422312480),(1487,9298217483319410770074),(1488,114363102478481),(1489,1121523865061097589),(1490,9335079442422691332250),(1491,1896072624640639014),(1492,8412701705241055846598),(1494,13893181590),(1495,1139531115805253786),(1496,9150422813660022513722),(1498,129207784546474),(1499,113259361722383),(1500,1657381842778980369),(1501,355810211233259542),(1502,134156727894235),(1503,927843788289327131),(1504,232749654376484134973912326158),(1505,8929264565456276480169),(1506,1504255607157899278),(1507,1121530461661241528),(1508,96768768688283),(1509,846779546095444138),(1510,684613670324084766),(1511,1135043458828017814),(1512,98967590600734),(1513,1094503917571063974),(1514,1094503917638443174),(1515,8375664084311025746090),(1516,101716571013289),(1517,1139539913509134509),(1518,842269349196808334),(1519,9335147001363360571567),(1520,1135030266030686301),(1522,9150566928848098377817),(1523,8265123232005697019962),(1525,8486321992267675230262),(1526,127006881923171),(1527,1139513522210095274),(1528,1058470170803527855),(1529,1135028616763613340),(1530,118761350152344),(1531,102816149790865),(1532,1026944424327389329),(1533,102816284008621),(1534,1657391190574424111),(1535,12064621012759039246370),(1536,481935193277063182),(1537,981843547941068830),(1538,86441553675605619815735313),(1539,990912328639144093),(1540,1094503917571219657),(1541,8523233530552564129959),(1542,1121523315976298665),(1543,74961924229792541808378024),(1544,134704335896755),(1545,6863017556719449718934),(1546,76171477315281164491440278),(1547,2039838),(1548,289712427268387664956875931682),(1549,1135035755065368651),(1550,11812593830),(1551,127008962789574),(1552,792729752825061391),(1553,129208119345182),(1554,1058460825156141226),(1555,1026944424931451097),(1556,65288783476248604570755208),(1557,927841582420713487),(1558,28723388447),(1559,423370803787333661),(1560,193138595101796551330933891078),(1561,9298276039463032750258),(1563,13208386729564038815782),(1564,18112901908010467452966108524538298402),(1565,15772459234),(1566,11812593819),(1567,1117019716348870822),(1568,138555109982313),(1569,129208053096635),(1570,2028374673607142817089751238328326),(1571,1008919575893114961),(1572,100615447625752),(1573,9150625516330956480680),(1574,1117025763930816617),(1575,1116991675178483832),(1576,13355924648408021327914),(1577,101167352135833),(1578,76171477315281164759933111),(1579,623996742166819330510323900585),(1580,1026944424931434653),(1581,124806650757288),(1582,8412557571359201657000),(1583,1135041812513841332),(1584,8412728727938801459403),(1585,111613048217770),(1586,1693419988130259000),(1587,1058449279075877039),(1588,123615100178952994481725446),(1589,123615100178952994213257234),(1590,16617053857906804222867422093523476498),(1591,990912328102273181),(1592,129207314825403),(1593,9298217480571638349994),(1594,68915671624569631903293594),(1595,842273747780321437),(1597,103366643761295),(1598,111229846392177409991762024),(1599,1058470169796796582),(1600,1135036313881682090),(1601,79168125919262),(1602,1040432681274720431),(1603,13960339627),(1604,69823878640316744065187990),(1605,11437499272096421175318),(1606,1121521114201645228),(1607,9335079424828693086362),(1608,409871001766641678),(1609,16309248171),(1610,927840490828922958),(1611,8486430115490425069607),(1612,981870484633411611),(1613,708167594684214036332414230542),(1614,8486484121854260568154),(1615,8265123242997524987979),(1616,1035927981665935533),(1617,8633913996085943459883),(1618,85768014356507),(1619,13825204315),(1620,6862891406993494630427),(1621,69518842685763405895426071),(1622,126034464712438064106168349),(1623,225322920576877649162462814222),(1625,9150620988537844391975),(1626,1094500068474699926),(1627,133605361328329),(1628,3367548648892260790728930442054176270729756678),(1629,9298253512116429856951),(1630,175925887361056),(1631,1441184869798633497),(1632,8265069139324829949967),(1633,23878056036510077672480790),(1634,41875225666782005104206695762565955729),(1635,3468240113277132259345),(1636,747786514375139103323181146126),(1637,62870562861605474578579596),(1638,1099011913835569335),(1639,8744693534779314937998),(1640,6936696433977169379421),(1641,1134992874111721499),(1642,1950125162796302374),(1645,747805852612901954708832616486),(1646,6863017558368784269427),(1647,411078048925814595148352666896638757109794),(1648,10847144907794660253719),(1649,1117019716348993711),(1651,2069053383298060412922936460328966),(1652,129204428857489),(1653,1914089222441812010),(1654,113811266068650),(1655,53330340937759),(1656,1139539912234213546),(1658,14351864157160289329175),(1659,963141229284199191599173033999),(1660,470969739345992489385703566724623493185554),(1661,2028481146123219314910669719347234),(1662,10551974491763392094230),(1664,117570471193471488694116358),(1665,16616688732437931716369072554770653190),(1666,226503422312496),(1667,503637843795665278203456558679590902759458),(1668,122406174417886809864421391),(1669,76171477256676639001739320),(1670,1292559484488859662),(1671,8670996659618042208458),(1672,129206173704365),(1673,127005875372207),(1674,2454441465010640245104871706296354),(1675,86441553765684210439553055),(1676,8929061902373466005673),(1677,1116992773615460380),(1678,127558852329543),(1679,51680335159311),(1680,1441182669835862033),(1681,1441182120080048145),(1682,247606446115877198397983440924),(1683,113811198918825),(1684,8117414163180929892500),(1686,117269494108169190139822114),(1687,113259362132049),(1688,1002758937318736161087940681743),(1689,9298262516566905512115),(1690,842269349196734606),(1691,86441664446142054620454934),(1693,51681073422368),(1695,2914855805465093472273),(1696,1116992772810154000),(1697,129758144454826),(1699,3579082724899838877728),(1700,65889888668765151050661916),(1701,3568255358670103675185909465260822270727946269),(1704,792372905794208177751364730894),(1707,15827716260403152658446),(1708,233653469511728),(1709,3579091738697572548634),(1710,1103507265045233832),(1711,6863008500583537827867),(1712,584374197137547170308611612812),(1713,66498779112442267255906444),(1717,544987235649708064),(1718,7674566196924947480712),(1719,1044962122311082153),(1720,4243174508307478405146),(1721,1116994424628740273),(1722,1117005969499996217),(1723,927827291655487521),(1725,539769061058762446553242501160),(1727,126455515504777),(1728,104576031436796394391986205),(1729,7018293135022669957784852675117087),(1730,108203104088588605979025455),(1731,113648177664765879021682744),(1732,9150625516330889363624),(1733,10552672637127210827790),(1734,64079857665638975358959705),(1735,927843781712404495),(1736,11584825526706189361181),(1738,10201341985),(1739,85772108308513),(1740,9150512885652569923662),(1741,1135043455740551257),(1742,871584748658466979382133751840),(1743,56826155070416369027842188),(1744,2454453843504338828792584372502560),(1745,5801279234161369737517631954739222),(1747,8154384211972057055372),(1748,1040456322586566806),(1749,1135026965347295259),(1750,127008090218646),(1751,5801308944721869864786460504481814),(1752,9150593986187239162008),(1753,127007486197841),(1754,990912328639266973),(1755,1135035761440448555),(1756,129207784521915),(1759,544992186069614648),(1760,8043618171433854951451),(1761,7969817691493806317713),(1763,708167594684214036332414230550),(1764,1040455771018895529),(1765,702640713217220636),(1767,1612380483940573254),(1768,104576031414278396255363101),(1769,12986944728738331615249),(1770,1058425086799519825),(1771,100617126535337),(1772,4464575984980996653081),(1773,238048025894944),(1774,837753100084658209),(1775,76171477315283363783172253),(1776,138554237378735)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563740,get4 s2563740 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563740 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7a417882ef02ad 0x14944bc869307ce 0x55e106864d0c4e 0x25e434f86fd03d1) (w 0x89c55a86910d1a 0x230c047820d1302 0x27fc1068caf02ae 0x21fc41f87e50ffe)) (q (w 0x127c41680bf1116 0x233c44887cf0942 0x20415888bd10c2 0x2842a0845c82af) (w 0x229c14c8a450c4a 0x185c461844f011e 0xf5418486030a4a 0x28cc62782010d3a))) (q (q (w 0x20fc3f28d2703f6 0x20b4014802310fe 0x122c35d89888c4b 0x112422584050676) (w 0x185c461844f011e 0x21fc41f87e50a4a 0x21841ba83df105a 0x230c32988ee8d23)) (q (w 0x21441ef87cf105a 0x214436286908ca7 0x224458581570c4a 0xa405f888b0a12) (w 0x128424f849d117a 0x238c15884a30f62 0x20443088cf1132 0x230c22786ee82af)))) (q (q (q (w 0xce429286170822 0x28cc456857d07aa 0x21fc41f87e50ae2 0xa4011802b1102) (w 0x149468b4625905a 0x834312885107be 0x20b443f883f0fca 0x31b2292c7cf10c2)) (q (w 0x1e4c30b84570122 0x2144329863907be 0x34440b3862518b6 0x15cc0fd81ff0402) (w 0x238c0ab85250ffe 0x12843d888990f9e 0x2184467849f0946 0x222c43f883f0fca))) (q (q (w 0xa4011802b017e 0x20415888bd105a 0x1a3c047890682af 0xbcc3e78ad519de) (w 0x55c06a882d0f62 0xac405f8081117a 0xac608b87ce82af 0x3d2040c08102ae)) (q (w 0x10a455141578872 0x149633a84170662 0x185e09c813b0b45 0x18965038c8103f5) (w 0x189231cc2ad1a41 0xd8c05c46258376 0x140462840b986be 0x1a4638e84ca8ca7))))) (q (q (q (q (w 0x210a349c1170f8d 0x1a7665387c109c2 0x1f4227dc4fb07a1 0x216235dc86309be) (w 0xbaa26fc7c709be 0x138442946fd836e 0x171c2a344e18fa2 0x88e11184928a8f)) (q (w 0x30723ffc8850671 0xe2c46b48a782a6 0x233e10681ec917b 0x138246bcc1f1611) (w 0x1652471c05d0c12 0x12bc27048f5841a 0x23ee20783f089c3 0x2f0a24ac0290929))) (q (q (w 0x22f447149079556 0x1744428a4092d7 0x103c44283f09303 0x25ac1f689810446) (w 0x174304805d11c6 0x88e02e86090d76 0x1ffa270c05d09c2 0x12bc27a8759068a)) (q (w 0x138402e84ab095a 0x13dc11144e18446 0x1aea270c4e100ba 0x137c111805d097a) (w 0x138434e8a8f09c2 0x176111805d09ee 0x1c7455f8a4715b1 0x137e28b8c3a8447)))) (q (q (q (w 0x226a270cd590d49 0x6dc58d469d937e 0x1d661c7890a8d77 0x218a3ffc1bd0ae1) (w 0x238e449885309d6 0xe424b5ccd310c5 0x269c47149818746 0x26ee02e8adc933b)) (q (w 0x27f6089810b0ea9 0x1f043df8a670f95 0x1740668486942b 0x22ee06688ba9487) (w 0x21aa3c0c7811089 0x1d44a34a7d822e 0x2a8e08b87c09537 0x1e9253eca7d0f95))) (q (q (w 0x1dd2555c7c10216 0x1745324775821e 0x2b7602389669563 0x141c1d7871d09a5) (w 0xcc42654b099596 0x10145334b21865e 0x2cfe429874d1677 0x1a425c2caa310a9)) (q (w 0x1a465658507075e 0x139a5d5c8e511c5 0x2ece20284e7939e 0x29ca5e1ca431429) (w 0x2c0602e8b191602 0x2f8e19d84ff1549 0x1efc3c181111b39 0x314a5f4c05d108a)))))) (q (q (q (q (q (w 0x1744cd4c1f8576 0x2c244b58baa986b 0x224a4b5c05d093a 0x1d2453389a71602) (w 0x182c580c05d110a 0x12fc26184e7080a 0x218c429849d12d6 0x45c54c8aba92d7)) (q (w 0x1745864a9980ba 0xdd454c87d0961b 0x21c434883df1126 0x218c429849d12d6) (w 0x2eae305889892d7 0x111261dc8e50fdd 0x10141b78ad917c6 0x3345218abb11c6))) (q (q (w 0x1d2c4d387050fa2 0x218c24e88990e92 0x25ac305805d111a 0x101454e87d097c7) (w 0x2c84438874d07be 0x214c431849d17c6 0x1dd24b5c05d12d6 0x13d44b547758216)) (q (w 0x2bd657a87ca953b 0x2afa5f1c3df1085 0x31b644985091676 0x299463cc1170fa1) (w 0x25ac438844f093a 0x1eb24b5c05d153a 0x269c02e8a670fde 0x371a54ec05d0e92)))) (q (q (q (w 0x10143e58449011e 0x269c6528a9d09d6 0x1743a786270e92 0x1efc0898760953b) (w 0x329e304896a994b 0x17442a8be514c9 0x52428c8b4a995f 0x1a243c14cb18a2e)) (q (w 0x334e6e887a68d13 0x1bc266bcb4310a9 0x32ba66ccb49161a 0x11d43e149399272) (w 0x18444d3886b0f4e 0x2a7602e8a9d0e92 0x1f643d187810835 0x17442288471062))) (q (q (w 0x1e9c08587c28837 0x2a7420d46118c22 0x106c66b88428837 0x174653849d0c22) (w 0x327c55d87c28837 0x2742ce4a9d90d6 0x1672657c4050892 0x1124273809d0a12)) (q (w 0x2a746ce8bc3080a 0x1d243a789a712c2 0x2bd266bc05d058e 0x335a57ac05d1486) (w 0x25ac26384c9093a 0x10144728af499af 0x131c264849d09ce 0x32bc6ca4af580ba))))) (q (q (q (q (w 0x1d244d38a9d1786 0x2bd4284805d058e 0x25ac24e8cd70f02 0x2d0a20dc41b194e) (w 0x106c42188551546 0x106e02e849d194e 0x239602e88e51539 0x275254ec5fb1595)) (q (w 0xc7412b80710542 0x1aa40e080df0fde 0x22cc45f8643134e 0xbcc3a486050d1e) (w 0x219443787a7018e 0x1742cd849d194e 0x23c5768a4280e3 0x3343a48ad5134e))) (q (q (w 0x127403884c50f86 0x1332038c05d12d6 0x2b2c28383af08fe 0x95e304885481bf) (w 0x2d8a038c96b00e2 0x2a744b54643865e 0x22ee02e88ba8fdf 0x22ec4eac3df0f7d)) (q (w 0x2d1245dc05d1336 0xaa430c4aa380ba 0x22ec551884295db 0x1e9a038c071093a) (w 0x182445dc05d1876 0x2a8e24e874d080a 0x2a7455186090c85 0x1672551c41b12d6)))) (q (q (q (w 0x111404e833b1572 0x43c20287870892 0x1c1445c87c31486 0x21a43a7874b0dd2) (w 0x127455184c50fde 0x1c420d896b058e 0x95e4b5825700ba 0x2b23f7c20d0635)) (q (w 0x1664100820d19d2 0x2754475853f0e3e 0x24fc3bc81170f9e 0x1c412b8a9d09c6) (w 0x181c02e896b0836 0x141c5cd407192d6 0x91c4a98c2884af 0x273c59d88788837))) (q (q (w 0x334c42248799092 0x1d243f489a710d6 0x1c402e849d10f2 0x2bec6bb47e992d6) (w 0x1fa44a9c05d14ca 0x1fa6038844f093a 0x10144708a890d1d 0x22ec43480c705e6)) (q (w 0x254c02e886f0f4e 0x113c24e87e901be 0x31e038896b09ea 0x202404e88d1084d) (w 0x1aa418e82990542 0x13b410686fb015a 0x1e9409082f31586 0x11e4063886110aa))))))) (q (q (q (q (q (q (w 0x113c24e84f50c86 0x31e02e80710862 0x21a223cc49d11c9 0xabc23c8c091b7e) (w 0x21bc57e88d90f0e 0x1314038844f10ce 0x1744b580c70992 0x113c57d868888f3)) (q (w 0x2bec424468980ba 0x11e4227868911b2 0x31c2648071093a 0x236449c447992d6) (w 0x132423c885910aa 0x25ac24e80c7098a 0x26d4056407180e2 0x11e61ce8320818f))) (q (q (w 0x1c64b5860700e1 0x1e5a344ccad0e91 0x1dd63ba87770232 0x17444986890fa1) (w 0x1fa624e88530f66 0x22ee3d9810b0fa1 0x2b22472c071105d 0xe8c3ff49398856)) (q (w 0x23924b5c3af12a7 0x134c1d783a30ffe 0x2fcc2678b091272 0x224a267c8630fd2) (w 0x56c3ad44d3967e 0x17433947e98ed6 0x13ac02080ce8ce7 0x1b2437183c1090a)))) (q (q (q (w 0xdd41f084ef0de2 0x1ef43da875700ba 0x101422340418f96 0x111e2288a28819f) (w 0x1124225840515bd 0x45c3dd47ff80ba 0x10fc2f449399042 0x130c62c84e68bd3)) (q (w 0x2c0442949cf897e 0x130c25f8a29893a 0x273e28b89cf080a 0x2afc20284c31451) (w 0x133c30684bf139e 0x28a660d8cd8939f 0x290e15f80110179 0x21c4514893f1b2a))) (q (q (w 0x3a418080e518b6 0x182c24e8b6b0df2 0x2a2607186fc9453 0x214a551c5ab0df2) (w 0x28a64178aa31452 0x87401e8d2f0c55 0x2e5c04f8d95005e 0xb6c071815110e2)) (q (w 0x16c442986f90602 0x11bc5a885e50762 0x2a8c5b585171452 0x2cf2315c60b105e) (w 0x18ac666816d0bce 0x542315c82f1546 0xcd437c8301181a 0x18ac38e8ae30996))))) (q (q (q (q (w 0x182c4c08071105e 0x2cb2315c4cf139e 0xafc5fa4a298362 0x316c4cc85a70be6) (w 0x2cdc59681b116d6 0x133c41784450a5e 0x2b4a551c9cf00e2 0x201c3c181250dae)) (q (w 0x1e3a36bc05d108a 0x1c44628881315a6 0x13b437d86f10d52 0x367c0ce810510e2) (w 0x113c27f80d305d2 0x2cdc05686d700ba 0x113c5b5860b093a 0x145c5a883b108de))) (q (q (w 0x18ac4178aa300ba 0x1c4603884cf139e 0x1c442d580d305cd 0x1c4603884cf105e) (w 0x332c1068bb713f1 0xbac1d4819d004a 0x2fd421585ab0996 0x36540568071105e)) (q (w 0x161a551c05d10e2 0x44106893f176e 0xafc2f980bd0b4e 0x20bc2a680ad1546) (w 0xa3a551c05d00e2 0x2a8c1228c8d02d6 0x32f2551c071105e 0x365427686fb0d52)))) (q (q (q (w 0x21c402e82ed1573 0xbb4551844f08de 0x39407480eb01c6 0xc0417e8c5b015a) (w 0x133c305882f0e22 0x18ac4e7849d00e2 0x311c56e471180ba 0x174435876506ea)) (q (w 0x2a8c0948cca9547 0x27c0ce80250362 0x2b410680d305d2 0xdd402687ff00ba) (w 0x174056886b0f86 0x16a46b785f28fff 0x102551c54d17ea 0x23c106893f1986))) (q (q (w 0x61c0c5844914b6 0x17cc29b85a902a6 0x5442a68aa3057e 0xb9c17480250362) (w 0x182c06e849d01a6 0xea43ff8ae3066a 0x182c41788530762 0x2cdc02e80ad093a)) (q (w 0x332c3b94041905e 0x16a60ce80251a7e 0xbc5518a4300b1 0x24fc2d4405985d6) (w 0x54402c80251996 0xbb402e80ad15c6 0x2ab40a840598602 0x3941808ae300b2)))))) (q (q (q (q (q (w 0x214c02080e301d2 0x20bc1d883a9066a 0x1345e040418c16 0x24f43e18787041a) (w 0x2bec02cc05d1016 0x2b8c0698d9f020a 0x2cdc22780ad0dae 0x1622d4c05d08de)) (q (w 0x1663e18787021e 0xec4305849d0b51 0x2b455c80588763 0x174429846f089e) (w 0x9142f48a5e8b53 0x1041d882ed0b52 0x1c4438e84cb105e 0x12744e7860b0c56))) (q (q (w 0x218c4c084cf00e2 0x127463688528083 0x218c02085090e3a 0x2bec43843b18c16) (w 0x214c59084d3089e 0x10624e80410762 0xec61228a89166d 0x202020c04110c5)) (q (w 0x10c43a644d380ba 0xbb45e544318856 0x2f22d4c31d0402 0xec42d58bf5002a) (w 0x2e7c1758c5b17ae 0x38c17e80e90602 0x290419c84f90df2 0x133c25f84c309be)))) (q (q (q (w 0x268200ac0410372 0x132a071c3af0746 0x2c8434880e30862 0x564728041002a) (w 0x141c65882570445 0x32cc02688ce81d3 0x2cba111c8510f9e 0x133c150831b05da)) (q (w 0x834475869f0082 0x2b4472881900ba 0x2b4111805d002a 0x5407486c712f2) (w 0x27a200ac05d0082 0x25646ef40e98542 0x239402084cf002a 0x10c44b584ca802b))) (q (q (w 0xcdc265422391ca 0x10d46664257866a 0x182c00a43358856 0x1043488222802b) (w 0x182400ac0151642 0x1ba423a87ba8083 0x88e40e88290e9e 0x13bc27683d7088d)) (q (w 0x13ac03d87bb022e 0x1d3c37886e909b2 0x12744168a6711d6 0x207441488211046) (w 0x542cd860700ba 0xebe0388041103e 0x114422a86a91a95 0x1cec37d8213042e))))) (q (q (q (q (w 0xe4c29f8b490c66 0x208c40e87d7093a 0x1e7c090882d1036 0x5406f88271042) (w 0x13321d8c05d00e2 0x190c06f83b10862 0xa841d78041002a 0xec6038882d1006)) (q (w 0x1a5a223ca9d0029 0xc746c384c384ba 0x84c10b86a9119a 0x2d2431986fb0de6) (w 0x111c41389390a7e 0x208c40e87d7093a 0xa840208821075e 0x374038882d1006))) (q (q (w 0xebe00a86070762 0x2c7a1d8c87910b1 0x28dc2d982c1011e 0x127453384050c0a) (w 0x25c67c44cf80ba 0x356c1ab8451134e 0x266c532874915aa 0x1746b544d980ba)) (q (w 0x1efc06284d889bf 0x211c42188510f46 0x1a243e144d9908a 0x13e602e87a710d6) (w 0x13e42f4c05d1685 0x6dc5e544f98c22 0xc8418e820105da 0x2d243f886fb0d52)))) (q (q (q (w 0x218442a82a11a8e 0x184426c84f90c22 0x1041d7859b093a 0x1b8c23a87b889b3) (w 0x204c0908b490de2 0x2024403879d1016 0x11d6020849d09b2 0x136600a860901bd)) (q (w 0x4763cb811d0ead 0x133227cc5a90641 0x104321843112a6 0x11d400a85fb09b2) (w 0x35ac4374475875e 0x133c43544d980ba 0x11b402c44cf90aa 0x21ac533840509ce))) (q (q (w 0x2eca02cc49d10aa 0x45c6ca8a1508da 0x1663c0849d00b2 0x1ee2158c2b110dd) (w 0x2b2273c80b022e 0x2d0c428405980b2 0x1be405684d909be 0x542628305093a)) (q (w 0x2d0c40545a980ba 0xebc24e85a9100e 0x17400a8475098a 0x2bf437c80588b53) (w 0x132424e8acb0762 0xebc18285fb098e 0x5423a84c50b52 0x45c50a405980ba)))))))) (q (q (q (q (q (q (q (w 0xec42d684cf080a 0xa843c0849d0a12 0x139c02c8b2f0562 0xc1426485f70b52) (w 0x5423a84c5075e 0xebe60187ca80b3 0x16600a860700b1 0x127402e82230f3d)) (q (w 0x3772111c071103e 0x20427783490e2e 0x1741ef8b0d0de2 0x351c06388268763) (w 0xd7c3bf82af11ba 0xf7c1d8846d06d6 0x131457e88211272 0x20b441483750446))) (q (q (w 0x1274412881f103a 0x17402c801500e2 0x83415788c8818f 0x88e428878317d2) (w 0x31c12285ff1331 0x202063c059002a 0x54304882101be 0x17403880c700b2)) (q (w 0x2084223808086d7 0x16400a836b098a 0x1c602e8071018e 0x83402682ed12bd) (w 0x23c04087c3166e 0x1744d882231206 0x20404e89028103 0x37c26680e30c22)))) (q (q (q (w 0x5419a849d0082 0x10602c8071018e 0x1c40208305166d 0x54303801500b2) (w 0x1064fe811c802b 0x543a68431082d 0x2a7c62c8b3480b3 0x20602e85de80e3)) (q (w 0x402063c05d01f9 0x17427840df80ba 0x3f602e84ec81c7 0x40a07fc05d01fd) (w 0x174244410180ba 0x47602e84868207 0x13ba111c05d0909 0x174245433580ba))) (q (q (w 0xec602e894286d7 0xf0a1e0c05d0781 0x1741df43c380ba 0xf1602e83c4877f) (w 0x23a2223c05d12bd 0x1744ab447580ba 0x121e02e89c0890b 0x298a244c05d09a1)) (q (w 0x1742b2448b80ba 0x131e02e88ea898b 0x1812264c05d11f9 0x1743a544cd80ba) (w 0x134602e8748899f 0x1b1a276c05d0e9d 0x17436c44ef80ba 0x159602e85ca89e3))))) (q (q (q (q (w 0x2c722d4c05d15a9 0x17405645cb80ba 0x177e02e88f2815b 0x2d622fbc05d1201) (w 0x17418745fb80ba 0x17fe02e8c2e861f 0x2382302c05d12c9 0x1744b3462b80ba)) (q (w 0x190e02e8c9a8c67 0x1a3a332c05d0cc9 0x1743a8468980ba 0x1a4602e8a268d1f) (w 0x29d2363c05d117d 0x1744c246d780ba 0x1bce02e8d1e8db3 0x22ca388c05d1ab5))) (q (q (w 0x174663473b80ba 0x1d2e02e8d3a8e93 0x36823a7c05d1ae1 0x1744a7475180ba) (w 0x1ffe02e8d0a8fe3 0x2b5a412c05d1b7d 0x1746e3485980ba 0x22ce02e8dae90f3)) (q (w 0x368a45fc05d1541 0x17408d48dd80ba 0x19b602e866c8237 0x1d12213c05d084d) (w 0x1743fb474580ba 0x238602e89128fef 0x34da472c05d152d 0x1746e948e980ba)))) (q (q (q (w 0x23ae6ab84ec80bb 0x162479c6e909d9 0x7ec05648fd946a 0x240e0fe80ac9203) (w 0x244e06388c11951 0x1a524a1c04501bd 0xdf44ba46958372 0x253e0298a3086fb)) (q (w 0x21b24a9c03101dd 0x181c44b49578c16 0x1c6258807092b3 0x257e22984570d69) (w 0x25961ba81a30c65 0x2b24b3c96301c5 0x32f4100896b9a26 0x34741e14981863e))) (q (q (w 0x266e3048896930b 0x165a4d8c05307a1 0x1bc438f8335073e 0x1341e149c187ca) (w 0xf5c2508334939f 0x11241338c5e93d3 0x99e2f986070522 0x187a4fec0c301fd)) (q (w 0x343406f4a158122 0x22d437880e2944f 0x107403d86ac9487 0x1ab60bd81e880f7) (w 0x1cc006817b0d85 0x37c07f81ed03d6 0x1b0e12a8651130e 0xcd252dc6071129)))))) (q (q (q (q (q (w 0x68c44f4a63934a 0x299e0c1847c94cb 0xc7a356c6ad19bd 0x1b0e35483210d86) (w 0x244052806f018d 0x1aa44c38d5080df 0xd8455b829494eb 0x11bc15d844b04ce)) (q (w 0x2a5e08b87cc9513 0x2a7607784770179 0x1332550c53d0a71 0x2ae60808aa38ca2) (w 0x2a5e54b860910d9 0x225a561c0531ad9 0x11a427e4a97952e 0x2b2e263871e9593))) (q (q (w 0x16240ef81dd01ed 0x2b5661e80ac83bf 0x1b256bc201041a 0x2b7601d80ef0166) (w 0x288256fc4c71a09 0xf7c4b34af58372 0x2bee0a3855292cf 0x1592580c2010d8d)) (q (w 0x26941e14b098346 0x295a4d2c3df01c6 0x22c2586c36506be 0x5b429d48b1841e) (w 0x7540ed806c8a77 0x2c76280889083b7 0x2b2372c6e506d5 0x194407f4b1f83da)))) (q (q (q (w 0x15c0174b2d8da2 0x2cbe1c58a33190e 0x2cee0e681c505ad 0x2cfe1e089ab15a1) (w 0x1682596cb2d0781 0x1b944984b399672 0x131c5984b43819a 0x209c36c88029663)) (q (w 0x1b043d34b459992 0x27342d44b599042 0x244c40f49cd986a 0x1cb4267487990f2) (w 0x2d8e24e83349227 0x2dae0858cf5018d 0x165a5cdc1b909f1 0x274c4a04bb38432))) (q (q (w 0x13424a0c4ef1662 0x2b6c2664a1f943e 0x2f061c4849a95b7 0x31a524ca4909dd) (w 0x232c07f48b7916e 0x51c0a5821e9197 0x2f0e38a84ee843f 0x186a5f4c3e90669)) (q (w 0x9fc141825100ea 0x84c35482c1063a 0x2fd659884cd042e 0x38a30dc2510c35) (w 0x1b3c27640e387be 0x29261ba8a489807 0x3fc06f809918d1 0x30ee1ba836a985f))))) (q (q (q (q (w 0x27aa59fc045167d 0x5fc00281c704b6 0x29c190806f014a 0x854576400581be) (w 0x1be18f831d0422 0xc72052c10b0d81 0x63c60e4005800a 0x7fc0288224814f)) (q (w 0x22dc18e417f983a 0x8961468992842b 0x248212dc2eb0619 0x96e05b825b051a) (w 0x96e12d82b31241 0x20b2186cbc30ac5 0xfd451946c18542 0x10d421b825a916f))) (q (q (w 0x1940098a9f0672 0x1824643802103fe 0xfd427e83a3116e 0x86c234815113be) (w 0x1e7a12dc21d00aa 0x22de3cb87a51576 0x24ae40f8aab1255 0x11224c9c0c50205)) (q (w 0x264c55549eb815e 0x19444d38879116e 0x2dc04784cd09a2 0x75463187d113d6) (w 0xce424e84371996 0x4c27e8a9f148e 0x841c0806508e2 0x18241fa8027005a)))) (q (q (q (w 0x96e1c5836f04b6 0x96e12d83f51741 0x133245bc10b0f61 0x8cc2b247078e0e) (w 0x7ac06f8c829327 0x100a4f5c9870ca2 0x157441d4a4786ca 0x2dea555c3250652)) (q (w 0x10141b54aed85de 0x223c0d186d69743 0xbbc0a14bc39056 0xbc468180fe98d3) (w 0x194404c829b053a 0x133423a8b310d8e 0xb54177861898db 0x34b2646c0fb19ea))) (q (q (w 0x32342d484c51a02 0x323626686290452 0x31b4178829d0096 0x131c34f831f0642) (w 0x326e1c48d0e98db 0x31ba653c09511c9 0x2ec40714c6f8976 0xa7c04a84869953)) (q (w 0x32be02683c4995b 0x2baa658c0430909 0x8344814aeb86de 0x146c30149038402) (w 0x2e9c2674cc78a3a 0x332617686c6974f 0xa3460e820111da 0x182c028893f0046))))))) (q (q (q (q (q (q (w 0x334e5dc8756999b 0x36543c3810f0f85 0x271e4e3886899af 0x3092669ccd30f7d) (w 0x55c2e74c258742 0x15e45ab41579a66 0x33662518c3496af 0x1dd2672c42d082d)) (q (w 0x10fc5624cf3813a 0x1b44328810899f3 0x76c5db8853078a 0x275c00c812f06de) (w 0x14dc19d850d013a 0xf1c0a2874d0a72 0x32ba084c28d048a 0x2acc0edc8e91356))) (q (q (w 0x1114556833b0a1a 0x16243e888530e9a 0xb74084830118ea 0x178c2f2851d011e) (w 0x29b4198860b07f6 0x8fc62f85cf0666 0x42612286071a66 0x14344e78dd5188d)) (q (w 0x4bc29b833b0cf6 0x1b3404e874d088a 0x214c04780c70c9a 0x8c00e80d30fa2) (w 0x42417443c7817e 0xcc419983fb078e 0x178c11f8c5f0b9e 0xa3430586070bca)))) (q (q (q (w 0x2ab43a64109848a 0x6f40d8850d02a2 0xcc42f2851d0212 0x181c11f8c5f0b9e) (w 0x34c4a94109848a 0xf1e0828611127e 0xa340db8ccd03fd 0xba4176874a8bc7)) (q (w 0x2b233dc0ad0bcb 0xbb42f1874d8e96 0x2ace01182e91357 0x22405585cf0be5) (w 0x11842f94ccd8512 0x8fc666808b0872 0xccc5884ccd8512 0x27466b4cff87f6))) (q (q (w 0xba559c60b1566 0xf1c0758867171e 0xbb43a586111b2a 0x46c53c40eb85d2) (w 0x3ac06c80d317c2 0x27423584610116 0x113c303860b0ba6 0x46e349886681d7)) (q (w 0xf1a075c0eb0159 0x34cc2e781090872 0x178c05686070c16 0x6640c980628213) (w 0x24fc0698c750062 0x10e628c81050c22 0x311a2e7c60b0cf6 0x178c2e7467b9a5e))))) (q (q (q (q (w 0xf542cc45cf9566 0x1a4e03180650402 0x8345a48c470b31 0x2741b6812f0d26) (w 0x22d44e986f110a6 0x2f843e880c70c9a 0x2fc06c801d01a6 0x23c29e84390b9e)) (q (w 0x178c05686070c16 0x3ac2f9436d9566 0xa2411f8ab306da 0x2f42075c1090bc6) (w 0x2edc00b819b144e 0x2b449f8221041a 0x1f445dd8852802f 0x41466286108337))) (q (q (w 0x118404580170336 0x17cc67c809d08d6 0x24fa00bc0ad011e 0x33fa0cdc10500c6) (w 0x7c0128067091a 0x334a110c34d005a 0x2edc4f58a270e4e 0x64c0cd8221041a)) (q (w 0x5442a7854d0332 0x5c29e85190bd6 0xb840d8801f005a 0x3ac0ce802505b6) (w 0x181c2f180ad0212 0x23c11f82450c16 0x29e200bc28d0512 0x7942cc40eb986a)))) (q (q (q (w 0x1c7c382888d0a56 0xcec26384cf08ea 0xf4c1ea854d0fa2 0x6c40168c8702a2) (w 0x5c047823f004a 0x14f42f180ad0c0e 0x30d443841098a32 0xf5451985e48443)) (q (w 0x34c5f042218442 0x8842f2836d81b2 0x42405686070c16 0x100a084c5e3002e) (w 0xf3c01780370062 0x317c5be4221915a 0x1f422a7c607158a 0x28cc1b683d5139a))) (q (q (w 0x3aa2e7c0d901a6 0x11042f9815717c2 0x321c1e9854f07aa 0xba4012801f005a) (w 0x424144823f0ba6 0x5c30586070b9e 0x3ae4d58245011e 0x180412b84770be5)) (q (w 0x332c666838b078e 0xb6c18084390442 0x178c3038289048a 0x5c02980d3020a) (w 0x3ac308893f0062 0x2746cf40178c16 0x24fc0698031002e 0x182c07581050c22)))))) (q (q (q (q (q (w 0xe342864017847e 0x2652075c9b31462 0x280c5cf410981b2 0xce019836882af) (w 0x1662110caa31261 0x279c0a84257841a 0x33dc2d442898312 0x375c0a842db88ea)) (q (w 0xf4c1d083d086d3 0x227424287c28873 0x173e05f80ee8a9f 0x178e2d4892d0d11) (w 0xa52298c531156d 0xac58a45e5802e 0x321c51982ea8c03 0x32ec2fc89988d27))) (q (q (w 0x13ba44ec2450b5e 0x13fc5d3492d91fe 0x211429f86091976 0x26ae42584d310a2) (w 0x26ac15a8bfb02a1 0x54c424824512fa 0x14cc22549ab8312 0x26ac2f785e7150a)) (q (w 0xc0c5e745e78516 0x2cdc1348151058a 0x6244248a850a66 0x17e442942c58516) (w 0x26ac2f382c5166e 0x325417f8852858b 0x179c18188528bcf 0x2b22f3c16b166e)))) (q (q (q (w 0x1a7c65e831f0d8a 0x1efc08580c7116a 0xbac05f80d30f46 0x32922f7c08f048a) (w 0x4c4362c10513c2 0x2b46bf8a95041a 0xbb42f7819d036e 0x914162829102a6)) (q (w 0xb1612289990bce 0x31c6498a8b1085 0x23c3ec88310f7e 0x147c45a81650cc6) (w 0x142434f89f90012 0x227465e820d0262 0x29c0de86c5015a 0x32540bb818f032a))) (q (q (w 0x9a42f7819d03a2 0x292c59e899905da 0x29e1228277058a 0x4c644e8a310a11) (w 0xb40984165967a 0x4c659e81bd004a 0x165c2ba857102c9 0x376c393802b041a)) (q (w 0xbac01181ff015a 0x33cc59e8299048a 0xf5409882eb01a6 0xc7a098c2450d26) (w 0x65634f816595ae 0xcd2162cc530ee9 0x1f4430487c30946 0x1f040b286a712c2))))) (q (q (q (q (w 0x65445a80c702e2 0x2cdc1768245058a 0x36406980bf07aa 0xa2c04782450d26) (w 0x110c52f41658262 0x5420b8c3d30a12 0x14cc2d78b7f0a3a 0xb41e9817102d6)) (q (w 0x293454881d1004a 0x2cdc122813102ca 0xa2462d89968263 0x6241228a4d03a2) (w 0x17e465d416584d2 0x25f20b8c2450b5e 0x5c42998c5b17f6 0x594015802307a6))) (q (q (w 0xa5c148818904d2 0x29c1228b370262 0xa5c0b28b68814f 0x2f22098c2450522) (w 0x52c5aa416585be 0x6562f2828e82e3 0xa26198840f1749 0x14220e9c51b03a5)) (q (w 0xb1633b84151b52 0x32b212dc12d04b5 0x51401945e5821e 0xa2619b82888067) (w 0x19a219bc3310861 0xb841124431826e 0x1ee193807a844b 0x2992170c12915b9)))) (q (q (q (w 0x174c26945e7838a 0x109e2e984268bdf 0x1ffa2fcc09d1511 0xbfc62d46698ba6) (w 0x36437e42ff8606 0x1b1615087b88d27 0x1bf64568b95079d 0xdac11180bf19a1)) (q (w 0xd861b085308fff 0xca1c8c3a10721 0x271c5d340338046 0x1232298c86910da) (w 0x1e1a246c023004e 0x2b32083cd97020e 0x254404489d8b12 0x36ac471497d8f0a))) (q (q (w 0x7407b49978fa2 0xabc41640db81b6 0x64c5cb49ab8efe 0x33440e49cd9652) (w 0x30ea4f5c7bf1086 0x370407f49f9819a 0x61c55346438c86 0x299660d886294bf)) (q (w 0xf8608a83e11869 0xa14141824f0479 0x414079861094f3 0x2a4610c89409513) (w 0x1fd643788b90fe9 0x200a54ac6c50f9d 0x31943e746c18d82 0x68c6284aa78f92))))))))) (q (q (q (q (q (q (q (q (w 0x1efc3e087bb0b92 0x2ace10c87568b93 0x1b1a521ca4301fd 0x63c59e4ad78432) (w 0x1f0a4cfc167133e 0xf44a84add9982 0x26e64dc882e92a3 0x15ca06dc0db01e1)) (q (w 0x5fa0e9c56d03a6 0x2284363417f8376 0xb4c0e08430962b 0x1ddc15787ce85a7) (w 0x2d5614c8c531653 0x1dd2070c35701c1 0x18243084b69860a 0x2dfe3048cd696fb))) (q (q (w 0x12f63e384bd0fa1 0x1f1e04e82bb1155 0x22ae4098a091121 0x1f9441f8c391121) (w 0x144429f85430a82 0x13aa504c5990b2e 0xdd41e04b8f91e6 0x2ec13580b4972b)) (q (w 0x2e7e085832084d7 0x1e8a5d3cc991b81 0x68c39d4bcf85e6 0x306e01383b497f7) (w 0x2eca61ccd5f1011 0x8342cb4c4787c6 0x21443a2886e98bf 0x3266304886e992b)))) (q (q (q (w 0x1ad2656ca2f0029 0x2a942bb8cbb86a6 0x319428085930846 0x196c0b188250a7e) (w 0xbbc0068b7b0c32 0x13341608a771916 0x1c7c2678705119a 0x330610b8213098e)) (q (w 0xe561ca839b0ab9 0x33160c1817b0a51 0x333620884630891 0x33464148501104d) (w 0xce25f5cbeb1025 0x15ca586cb6f161a 0x2c5a2b9c56d1246 0x2dbe1a58923871a))) (q (q (w 0x17ae29a85eb11ad 0x10ce2198c090671 0xdaa137c03104dd 0x2b2c2cc4c09819a) (w 0x82c02186c299a7 0x33de2f6819499e7 0x22e267cc8a11661 0x83466988e10ef2)) (q (w 0x33cc2664cff8562 0x3416106866c99e7 0x1aea400c38d1001 0x182445d46bb80ae) (w 0x321c0174d0b8c22 0x14c5198381006a 0x321e30387b2806b 0x3436100820d1201))))) (q (q (q (q (w 0x2cc2687c03d08e9 0x2641144d1d841a 0x1e5c0a989490506 0x1d545fb8c1d0f3e) (w 0x86410b8213015a 0xb0418d8201041a 0x1e7468d84cd0d52 0x321c3d887a10f52)) (q (w 0xc6e0a38a3e8453 0x307410086110d8d 0x1ec411485ef02da 0x1ecc30487a7190e) (w 0x2b4308874a8453 0x8a63d986090452 0x28fe3d386090f65 0x83468fc9410bbd))) (q (q (w 0x18243d386111a43 0x34ae64387b10f66 0x34ae69583df147d 0x7fc266815319a9) (w 0x266417482270046 0xbb43d889b9036e 0x1a3a697cc870f3a 0x321c3ce87b10c22)) (q (w 0x34ac3cd8d2f0c12 0x12843d24d338452 0x115424e86b51216 0x30d45bd87af08a2) (w 0xb41778cc10bbe 0x33a4686879f0f5a 0xc5c3aa805117ee 0xf7c69982010432)))) (q (q (q (w 0x346c69786090f4e 0x1e843cc87a90f3a 0x1e6c1148c870f62 0x80468f47559a56) (w 0xf7c2f7816d183a 0x1ec430487a70c22 0x1d54695879b190e 0x8944db85249983)) (q (w 0x266459b80d90046 0x33044dc81b711da 0xbb4695879b0eaa 0x3482112c3b70452) (w 0x14c05686411b96 0x1e8c64387b100ae 0x8a630487a7044a 0x2cc447f8dcf1205))) (q (q (w 0x134c68d861109de 0x1e9c64387b10f56 0x1e8c1e9833b0c12 0x8943d18a31044a) (w 0x1662114c7b30452 0x17bc51f47559a1a 0x7fc056815b0f3a 0xf4419d89bd02a6)) (q (w 0x1c7c47f875507aa 0x1eac29f84c709de 0x9c5c68c870f62 0x8943d18229005a) (w 0x1e9c30883b0844b 0x89468687b30c12 0xb464387b1098e 0x30fa112c229004e)))))) (q (q (q (q (q (w 0x249a0cbc537032e 0x15437b422992ce 0x15be5cc856e8a6f 0x16745de823105d1) (w 0x16c237bc415092e 0x1672118caa90462 0xce23aac9330886 0x1b241df479b8872)) (q (w 0x2aa43c449678de2 0x2b043cd4789848e 0x2b3c208879b8696 0x2aa62f7882c947f) (w 0x7c601e81f11309 0x4dc09d8c510fc1 0x21ac5c78844930b 0x2e3608286c69583))) (q (q (w 0x4ee09b813b0abd 0x319a5c7cabd1a05 0x15be0dc856f1902 0x4945cccd1d0ff9) (w 0x2252092c791055e 0x3472092c12512b2 0xf6c35a4c81853e 0x257c55885df093e)) (q (w 0x321e276896113d2 0x81e10382ab1661 0x255a5ccca971731 0x2e641578895024a) (w 0xc407941258f22 0x2e6609480d712af 0x113c03280e70179 0x2d0455889170026)))) (q (q (q (w 0x4a45cc849d096a 0x2dac060860e81cf 0x3632060c29d0c32 0x26342598ab10026) (w 0xbb40738897093a 0x4944368d1d0532 0x266c54b874b10fa 0x348452d44b58ffa)) (q (w 0x12d40844b6b87aa 0x1ebc17c80c1102a 0x21b4092887d01ce 0xbb414c84ed0c4e) (w 0xf468e874b04aa 0x1b0c026884f0092 0x2a5c106883d099a 0x1ff443d87e31336))) (q (q (w 0x2a5c5b5886c8183 0x2c22073c7fd1336 0x186468085a909d2 0x1edc4478bc302f6) (w 0x20ac178889701ce 0x34743a582550182 0x1344278049007a 0x83441e84cd0d86)) (q (w 0x1ff443d87e3152e 0x5ec13d8a9a8183 0x21ec4478bc3156a 0x2a5c41588e50ffa) (w 0x227c1f38c5e81cf 0x34243078719131e 0x2aec1b5849f00ee 0x39c2aa83cf06de))))) (q (q (q (q (w 0x20ac17888e5019a 0x13bc4e984ed0dd2 0x131c4e084d112da 0x34743a5825510da) (w 0x1344278049007a 0x83441e84cd0d86 0x21ec3f1899b152e 0x5ec66d40e78ffa)) (q (w 0xdaa084c66b0286 0x187425ac5a900ee 0xf3c1b781091516 0x25e427686e90aaa) (w 0x17e4269410989de 0x23c04b88150cde 0x21b443e80cb0b52 0x217c092899b152e))) (q (q (w 0x16542ac810289d3 0x60c25180c503d2 0x223c0a182fb02f6 0x13b4374886d0212) (w 0x954277897913a6 0x12401e8d1d0e96 0x1334361804d109e 0x266c54b820d107a)) (q (w 0x1a643fe887b0fc6 0x332a073c0e7058e 0xbe43d781290062 0x1ff43a58125037e) (w 0x342442f80e7152e 0x13442780c109d2 0x20f426686c3007a 0x1ff443d8a97041a)))) (q (q (q (w 0xd6c4c740e78fc6 0x245c66985df0832 0x13a430780e707aa 0x134024884f0182) (w 0x13344e086c3007a 0x20f43f1820d098e 0x21b43fe887d10f6 0x12d2060c99b152e)) (q (w 0x39e27686e90196 0xdbc24e8a630781 0x124a081c49b092e 0x22d41b786f116c6) (w 0x40c05f80ff165a 0x20f43f18cf28207 0x1dbc54b87fd10f6 0x115444a40c18182))) (q (q (w 0x3043e641098c0e 0x177c5488a5a8183 0x11643fb412587d2 0x7a65b780c082f7) (w 0x1dbc4a0820119d1 0x213c1ef81250e8a 0x2a5c304886d03d2 0x7a60608607112a)) (q (w 0x14fc150863b0d1d 0x131c39c887b0fc6 0x1f8c189863a896b 0xe6c48d44e990f6) (w 0x16542cc82ad0c77 0xbc417784e90642 0x20aa34cc87b0fc6 0x30429f869918fa))))))) (q (q (q (q (q (q (w 0x1ce452d82ed0aaa 0x2a5c263869f0e3e 0x1a660f4850b1112 0x2542d482cb0501) (w 0x16a238cc4cd0582 0x1f3405f808f152e 0x213c4a187cc8f5f 0x6dc5fb8ced0ede)) (q (w 0xa1440a47fd8182 0x54c0478227051a 0x21f466482e290fb 0x1f3423a803d03fe) (w 0x189c16087fd0402 0x6dc04784ed099a 0x1ebe54b87af0182 0xbbc30c81810b79))) (q (q (w 0x1a3c56d88cd038e 0x1cbc43d87e3099e 0x21c15e82748ffb 0xaf6626859884eb) (w 0x13a44a382ad1661 0x181c44a8c4d096a 0x189c3e680c700ea 0x13b417882ef119a)) (q (w 0x21ec39d84cf0aca 0x262a25ac889112e 0x48466c426184c2 0x177c22c8a5a90fb) (w 0x187a44fca97112e 0xdd45ca804b01ce 0x262465d84ef0d9a 0xf4a48dc4ef0d9a)))) (q (q (q (w 0xd6c22e4947805a 0xd2c444852b137a 0x213c2678705113e 0x30d421084a11236) (w 0x20f443d8a970bbe 0x54c4a3833b0fc6 0x223c48d884f03fa 0x30d421084a10f9a)) (q (w 0x20f443d8a970bbe 0x1540fd80c10fc6 0x1f8c447891b109e 0x1084060887b107a) (w 0x177c61a87cd0942 0x7a425a489f952e 0x28440ce882b019a 0x30454b805503f6))) (q (q (w 0x33434c873a896b 0x3040ce81b91056 0x3fc2408bc48d33 0x213c34c81fb007a) (w 0x3043e6889f096a 0x13b431384ef0d9a 0x12d654b8c35112e 0x1dbc54b8125112d)) (q (w 0x28544af4125896a 0x1aac2908a8c896b 0x14a2290c5770b96 0x155e0608557114e) (w 0x1ebc41582db0f99 0x228c19d844b011e 0x1484546898f0aae 0x20f43f18889189a))))) (q (q (q (q (w 0x1c7c267870510f6 0x13bc38a86cd098e 0x115461a8421089e 0xb6e54b85df112a) (w 0x196437987fd17e9 0x21ec3f184f1178a 0x177c22a84ef0d9a 0xa842638a970762)) (q (w 0xdbc61e84988a43 0x147c67188150a42 0x30d424e80c105b6 0x49442f888f0a1a) (w 0xb6e54b8607112a 0x1bac0a182a9094d 0x84c10b85770d66 0x242415e8c4d0b26))) (q (q (w 0x225422a82db109e 0x21ec41e87e30c0e 0x1084263871f0d3e 0x49454b85df186a) (w 0x49644b888f0a1a 0x22542ad81e91111 0x1c7c43d883d0c0e 0x225c0848555098e)) (q (w 0x177c61a8421024a 0x344c2f74109952e 0x7a646885ee824b 0x205414c82bd813a) (w 0x804060868f1662 0x177c22c87910212 0x4264ac8895152e 0xabc40a82bd0f21)))) (q (q (q (w 0x3044ac88950d1e 0xaf654b8b310532 0xaf410081250181 0x164427440c1912a) (w 0xa8418e85910ef6 0x233454b80c1102a 0x424263869f099e 0x3063038895057a)) (q (w 0x225a084c16d0bdd 0x61c29c40c18182 0xfb439e41258326 0x3044cd886c857b) (w 0xb6e0ea8bd68183 0x16a456d82cb0989 0x129e2eb8ada87db 0x7dc64282db05c9))) (q (q (w 0x14f40f842db82da 0x33408041f19772 0x12641b78a6e89d3 0x148643a84bb080a) (w 0x23fc61b858d0dad 0x7dc056453989de 0x1a6662b8a868aaf 0x1dbe21a842b0b61)) (q (w 0x34723bdcc031311 0xc642cc47918532 0x2fdc05647af8bba 0x1f8e5e980c08f9b) (w 0x263a3fec0790b45 0x30240ac49f0942 0x294c50f46778cee 0x1e1a415c2331326)))))) (q (q (q (q (q (w 0x2544ae478792ba 0x213e28e8d5c907b 0x30242fc4af092d 0x7844e245b38b66) (w 0x21ee65b80c090db 0xb52444c72d1a0d 0x13a2117c2f5045e 0x30cc06042f5809a)) (q (w 0x16be2d780c089d3 0x223e1a5802b162d 0x224244acaa301fd 0x30428585f717e2) (w 0x2c5c05381530676 0x15c01586bb03fe 0x223e447888b076e 0xba462781d519d9))) (q (q (w 0x223e4478d2715c2 0x297c4688287189d 0x274c36681f0850f 0xa1c04780df0c9a) (w 0x80401e823f07c6 0x1f3c02887710226 0x1dc408986c683e3 0x7fc0fb80510402)) (q (w 0x8fe3e782e905da 0x1b1c56d82111a59 0x1f9443f883f19ea 0x250a0bbc11302ee) (w 0x214408981770d0e 0xba417682eb044e 0x1dc40a988170f9e 0x29340b9818717ee)))) (q (q (q (w 0x21820bbc88f047e 0x23aa108c8911802 0x6943e788b70096 0x168c2ae81c50812) (w 0x2244280837518a2 0x323c3d8816718fe 0x1cb438a8899060a 0x20fc43084cf09de)) (q (w 0x21440f082c71102 0x89c45782e90a16 0x5dc445888f0182 0x4845808c1c847f) (w 0x217c3d8816710de 0xbb44408ae9191e 0x168c202889905d2 0x224428084cf0e5a))) (q (q (w 0x89c457823f0c2a 0x5dc28580c11116 0x2f74627417785d6 0x8fe0dc8ae115ea) (w 0xba4627802713ad 0xa1e11f81b915c2 0x64c5ea81f1115d 0x8fc1438b9702d2)) (q (w 0x223c428817705d6 0x8420c9c0230372 0x44c3e741f187c6 0x9c56242118ee2) (w 0x338c457423f882a 0x189c56880bf0a1a 0x8440c9823f09da 0x1443b887cf10a2))))) (q (q (q (q (w 0x8fc0db8176847f 0x13b43138ad1017e 0x8443b888510f9e 0xf40f8421180a2) (w 0x64e108819310a2 0x1dc20f8c6091131 0x64e02b819300a2 0x2a54108cab31661)) (q (w 0xa1e0858224847f 0x2252343c60b0c21 0x227e4298897809a 0x845fc802b1ac5) (w 0x1d5c0878752914f 0x48c0898776916f 0xa6c1694123916e 0x36d20bec17d0466))) (q (q (w 0x124a169c38b1682 0x22de1c588bd11f6 0x22dc51a8973151d 0x8cc0f38706916f) (w 0x268c06048bd9326 0x23ee5e687ce91d7 0x92a20ac4150181 0x904060424b8b36)) (q (w 0x90e12180c08483 0x3022e2c5c50181 0x16c406045ad8b5a 0x141e28380c08b63) (w 0x302286c59b0a19 0x16ac06045a78b4e 0x16962d280c08b57 0x105a124c59b0491)))) (q (q (q (w 0x171c06044178b36 0x104620880c08b8f 0x302209c4130181 0x166c35b4245848a) (w 0x246e51780c08d6f 0x302285c59b0a15 0x2afc060494394aa 0x25b652580c092b3)) (q (w 0x2c424b9cb190181 0x11fc060499b8b36 0x235646a80c088ff 0x3024d1caf90181) (w 0x1cdc060471d8e3a 0x275e5c980c08e6f 0x2cd250acae70181 0x226c0604a2f8b36))) (q (q (w 0x1fce3f980c09137 0x2e0a381c7030181 0x1ca40604a4b8b36 0x1a2e34580c08e53) (w 0x302529c59b1699 0x2b8c0604a5594e6 0x22be2cd88ae94b7 0x302247c59b091d)) (q (w 0x1704060426d84da 0x29be62a80c08b83 0x302539cbbd0181 0x24940604a85950a) (w 0x2a1e59e80c0924b 0x302547cc570181 0x324c060459d8b3a 0x247e48f80c0952f)))))))) (q (q (q (q (q (q (q (w 0x30255fcb610181 0x32d40604a5194a2 0x2b8e59280c095a3 0x302573cb0b0181) (w 0x25140604aaf955e 0x2be660a80c0928b 0x3462484c59b1211 0x151c0604b0b8b36)) (q (w 0x14962cd85248a8f 0x241a588cbdf0181 0x5406049078b36 0x242e48580c0802b) (w 0x30258ccb370181 0x3a4060469d8d3a 0x293652680c081d3 0x17e2133c59b04cd))) (q (q (w 0x2f5406045f98b36 0x29e05380c0964b 0x2c0a098c1310181 0x166c5c54b038b36) (w 0x14c62cd8530965b 0x3aa162c2c50181 0x166c67240eb8b36 0x5c62cd8170966b)) (q (w 0x3022e1c5c30181 0x1d6406045c98b92 0x2cde65680c08eb3 0x302387c70f0181) (w 0x2c9c060499f933e 0x10ce21980c0964f 0x302118c2310181 0x28fc06047558eaa)))) (q (q (q (w 0x2cf666680c0947f 0x1c237bc6f70181 0x1a6406040718b36 0x3063b780c08b37) (w 0xc7a34cc8a1163d 0x186417882d10382 0x1aa414e829b04f2 0x68c50642d18c52)) (q (w 0x21c23b7c81f10ba 0x86c0a848a19b36 0xe745984b1f843a 0x2d8611984c4969b) (w 0x33aa5b1c0291a51 0x21345b5c4ef0a02 0x32742af4b839096 0x2e2e27787151492))) (q (q (w 0x2e4e41485f7104d 0x23de3e188f70b2d 0x2b25ccc53f186d 0x1dbe0a9816d0ede) (w 0x20a44138d851005 0x2ef61f38cfa9773 0x2072398c731083d 0x2c225e1c8210e8a)) (q (w 0x12745584bc58466 0x2f4e08687b8979b 0x177c40383d51241 0x202c5eac44f0e8a) (w 0x1e743dc810b08d2 0x18243fb880a97bf 0x42c40c8bdf073a 0x1ee43ce844f102e))))) (q (q (q (q (w 0x11bc0838bd48217 0x42c233880b0f72 0x1d6c1a589b0820f 0xf543a283e9100e) (w 0x1e745e9844f0bbe 0x113c6ec410b9306 0x24d440b8107015a 0x257408c810b1022)) (q (w 0x1df208cc79d08d2 0x113c40788d91bb2 0xf43924467902e 0x133426b86c31012) (w 0x1d6c1ef88070f72 0x83429f86650cda 0x464405812108ce 0x24d440b810b1022))) (q (q (w 0x1f544068107015a 0x41e3ce844f100a 0xb9a085c32f1b61 0x35c078808b04ca) (w 0x2062045c429020e 0x301c04580f1860a 0x1df40888bcd020e 0x22e212880b089e)) (q (w 0x2e041d380f101e5 0x203c46c846d0972 0x22e045810701ae 0x3c621281171015) (w 0x14c059c0b300c9 0x201c3ad803b01ee 0x12743fd80e300ba 0x3c42ef8ab107aa)))) (q (q (q (w 0x203c46c84ed12c2 0x10944058107089e 0x42a02ec8090f72 0xe743fb40f18c0e) (w 0x1df4088844f102e 0x2d42088c4251016 0x1094407811101e2 0x1ee4045805d1032)) (q (w 0x17ec27f890880bb 0xbc431086b5083a 0x16444088807063e 0x1f54406862b01c6) (w 0x1bc434f8803100a 0x202c5588399098e 0xaa41ac844f084a 0x22e40b85d7055a))) (q (q (w 0x2ef435a8631063d 0x22c2ed85b707ce 0x20343fb82a9055a 0x205c40188050faa) (w 0xe6426387390d3e 0x113c212880b1562 0xbc43a18b308117 0x16e425385d70d6a)) (q (w 0x22c46f40f18b6e 0x113c26386f1022e 0x1743dc84251016 0x22e304880a80bb) (w 0x44640c860909cd 0xb0a08cc1d50615 0x11c427e426584d2 0x4c54f803b00be)))))) (q (q (q (q (q (w 0xb0e1ce800480bf 0x125a233c2991661 0x15bc5a5447181aa 0x12e6283856e894f) (w 0x33b2273c0430db1 0x193c5ac41ad835a 0xa04670827e8bb7 0x202411087b88c57)) (q (w 0xc1c54446319006 0x27243e446658c22 0x24ca336c15302b6 0xd7c4bf4725937e) (w 0x1d0e45e8ab886bf 0x4363d2810d10a9 0x18640aa820903d9 0x334a0aac0f919ea))) (q (q (w 0x83427042099542 0xe7404044e1997a 0x2d4452088171016 0x16d4088844f11b2) (w 0x28f4284880f14e6 0x20620a8497093a 0x4441ef89670669 0x12bc305895892cf)) (q (w 0xcec40389671016 0xdbc040889b0e06 0x246c51e8339093a 0x142420a8943092e) (w 0x36424b4081901e 0x2024a1c4150e52 0x28f45a8869d18e2 0x2064078729082a)))) (q (q (q (w 0x1bda4b3c0d90e51 0x259c38e8081152e 0x12dc40c40819286 0x1ee4063808f146e) (w 0x1bec3288415017e 0x203c613880b01fa 0x2c9c24e844f0222 0x1e7425d88188def)) (q (w 0x23c3dc81110916 0x194440186f715a2 0x309c40580fd0df6 0x12742278111101e) (w 0xb0c3be46f7964e 0x2b445a888d9011e 0x1f5440684910746 0x18fc32886a9100a))) (q (q (w 0x309c40580fd0df6 0x12742278111101e 0x1bdc56287b9164e 0x136c3dc42c3882a) (w 0x2f0405f8a3307aa 0x2b3c51a85091016 0x105440781110e06 0x23c593849d0102)) (q (w 0x202a248c2c314a2 0x1bc440c84af1692 0x1ee43ce848b116a 0x444638870f1006) (w 0x29440478b27093a 0x10541618491100e 0xd244c688188923 0xb0c44d80810a12))))) (q (q (q (q (w 0x2062488b27101e 0x130a161c80f16a1 0x6040e3835901e2 0x11e458288bf0992) (w 0x205c46c877d073a 0x177c16184a10d3e 0x113c4048ab1098e 0x44440287d5101a)) (q (w 0x202c08380dd101e 0xd6437540f1884a 0x20341ce89ef117e 0x233408380dd100a) (w 0x2ac42ef8399099e 0x44422784251016 0x11ec40788d9102e 0x172078c2c301e2))) (q (q (w 0x109408581070252 0x177c1f4875b01e2 0x202c088844f126a 0x1d14405405d884a) (w 0x341a078c111100e 0x23c53a410785e2 0xb0e150831c8217 0x26421acc20d1239)) (q (w 0x18240a6814f0292 0x124614c85e288f3 0x30d2261c4b1180d 0x11e408d45e3977a) (w 0x18fe30388848237 0x5cc40789030d1d 0x1da45b68055084e 0x14645a48be91092)))) (q (q (q (w 0x30b44b0863f1102 0x5340a7814917a2 0x46c23c88670a2e 0x2b944ad84268def) (w 0x127466382ed15b6 0x52408d85190dee 0x11e4433814d029e 0x183431f88810a2e)) (q (w 0x2b9231fc4790c7e 0x17cc5b68881084e 0x2ac45a4844f1092 0x219c28c851d0a2e) (w 0x52468e829908f2 0x1bc408d814d029e 0x52631f80ad098e 0x52424e86031109))) (q (q (w 0x18fc056874b05da 0x46e28d851d0236 0x139a0a4c3e91765 0x14c49f414d841e) (w 0x182c5948b30829f 0x26bc1fa81231566 0x5ea107c09d0886 0x312460b87cf1652)) (q (w 0x83c04e8cd70f86 0x83e48b89b082f7 0x34843e744798236 0x245c1e644e78c0e) (w 0x335c68743cd80a6 0x46c04e808f07e2 0x5ea28bc17b0796 0x1466047803d08ea))))))) (q (q (q (q (w 0x146e08280ef0081 0x2dc4011801b0a32 0xf4c28b842b085e 0x146606686e48a2f) (w 0x14763b1875d1166 0x27b40f182a70641 0x39c18680490d3e 0x140423a84c7040e)) (q (w 0x1d8c28e876d014e 0x1d4c3b5838b071a 0xdbc1db87670ebe 0x18fe0218474840f) (w 0x28fa103c405040e 0x1b9628f80eb14d6 0x147237bc20b1961 0x54c14686f705d6))) (q (q (w 0xe2c016802b0dca 0x48c1b78405040e 0x10fc04e851707a2 0x2302103c08f02f6) (w 0xb8c3ae85198a32 0x14763b186c705da 0x3d4099842f07e1 0x88c5d3849d0ffe)) (q (w 0x23cc08d840506d6 0xaac01f8b8e8def 0x194419080df018e 0x207c17884cd0d52) (w 0x20cc3ed88570f0a 0x48c17682e30dee 0xfc09186c6807f 0xa3428e83d10042)))) (q (q (q (w 0xac0fd820103fe 0x81c056838b005a 0x145c1b7809d0246 0x9c047840502f6) (w 0x335c68e403f8a2e 0xf440ff83f5015a 0x14c1458299013a 0x7ee28b802d007e)) (q (w 0x134c2f9853d04ad 0x1c7c39685a3138e 0x2b411384c7099e 0x10140ff86e5051e) (w 0x10b420883d5087e 0x21a429f8530840f 0x2adc2f984d310de 0x36ac063428b82a6))) (q (q (w 0xbac12b87270ca2 0x2db4056853d0c0e 0xa3414589b71212 0xf5421f808f040e) (w 0x335c208850d085a 0xf441fa891707e6 0x14c0fd809d02f6 0xb41c6838b007e)) (w 0xfe08d85170056 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805979736741134342),(2,3568508561317665567577733999289327619426951190),(10,121510666289266),(11,1121499123834839191),(25,6494033124652630605969),(26,114363102503057),(28,76472675437228434505547921),(31,950373334117703831),(32,10470162465),(44,8486497689285307252936),(46,119309226369078),(47,564568665895151981096003018889),(55,960738189015586722443776229393),(56,8523422706478743789683),(61,247616118444883924500303011846),(62,111838108835827811588194388),(63,127242468005662085500534803),(64,120408737988662),(69,139100435513398),(77,14462490561363849658374),(82,1441184320109928477),(83,102816619053134),(86,1425454),(89,537328847096122236276697055372),(92,7416487435122425118868),(96,121510330515570),(99,1288047087694594070),(103,118757322809415),(104,14955417426364607916704153666395979791),(109,66498963705999737239085204),(111,1288047087694561294),(112,25942769225122153660669548427196984680334556897306),(113,1585320401054588960),(115,409868250168680467),(116,127243907139973097386860582),(117,1040445324517294195),(120,1008919578443186230),(126,1585320401323098144),(127,1288047087694594062),(128,1288046537603203086),(129,542281209391555010140188172302),(131,4125801216374089959042716460785138797541392418),(132,824254950284402785),(133,130872971697813208642543630),(134,8265123215508592926751),(136,12214255649),(140,1135011022429913265),(141,229),(142,1558296054712647706),(143,2213875027614258954266),(145,10201727009),(146,127006882013353),(152,842273745968218226),(157,199018853261347),(161,14905419600110310195234),(164,202317388062737),(166,463901001343295505),(167,123159195017249),(170,411077715929216198275269310286772478140439),(171,1135036313881764010),(174,255045873673483133110347685906),(176,10846928735012546469894),(177,10847144907794660253702),(178,851283145722814619),(184,9334894774494520754291),(187,74961887160650264221007992),(190,52174531574135881641439197620817240110),(191,1058442131243597990),(194,2176931996571732779034),(201,1116995523670302840),(202,1121499123901980838),(203,1117019716349010086),(205,8264934056631018258465),(210,19949416053143706691321862),(211,1342130966160048171),(212,1342130966965354539),(214,113811266068653),(228,123708346933398),(229,127008090169494),(231,1026919682966642856),(233,1058470170803470504),(237,23879015370789649801011222),(239,76171071383316655280201876),(244,6789226074074258546785),(248,16644841592),(252,792729752825872427),(260,1040440376714461232),(263,1026937277166174353),(264,79168595558430),(266,2213861508018545573910),(271,12148154542),(272,409860003831472142),(273,1558296054712647754),(274,1277980),(276,3579064710501329395744),(279,11585073224685896048666),(280,74961555222847426533965938),(284,163425616602537183590800834566),(285,11289920813158069854226),(286,34456821090472030252523526),(287,1116992772809949214),(288,100617462112370),(289,102816485367922),(290,102816619585650),(292,100067639189619),(293,102266662445171),(300,7626485626920758319577906935300162),(301,8412728721339046895761),(303,126034796609696959604080660),(304,8523229028602338467990),(306,1116996623853338792),(307,75264192533139554221342835),(309,7969808679346279465096),(310,9298276030114432434290),(311,544757696257672149703024877713),(314,75264635128894884081279129),(323,10469253151),(324,139102919499930),(344,136354475212833),(350,1058469621383405766),(352,3547447),(353,1441218405239021600),(354,8634062612682207576178),(360,71952335094390630085134960507564015639),(361,8412701701392563765405),(364,34458075586179676921987095),(365,69823841746828046554751146),(368,4462667441652123926058495919726737),(378,86441553765684210439544854),(383,1139535512979595432),(390,58830449360938),(391,53330005327897),(397,12148154512),(406,14499591248083033849922),(410,1585320401323032608),(411,126458669998286),(416,1468216364308684806),(417,1468229558448218118),(428,1360143716006092842),(431,127008157278374),(432,15637995687),(436,8412539555311223431340),(437,1558295504352788506),(438,1135030263950303325),(443,121509928083611),(444,1486246156383649867),(445,1486246157188956235),(446,1040451924406165709),(456,1053962173599563979),(458,1630361895557537869),(462,136351656902713),(471,1053962164874338334),(472,15200662105623265411104),(473,11745468561),(479,1504246261309063238),(480,1504246261309063182),(481,1504246261309030414),(482,1504245711217672206),(483,1008927275360616481),(484,1135011021960126620),(486,8412670174545569169553),(496,436899746691670033),(502,2176968032515577339926),(504,1026944424327389391),(511,123159329751184),(512,1657391190574424112),(517,1824007332746125330),(518,1801502528748806162),(520,14295916658),(521,120410819158130),(522,14698569842),(523,119860996235379),(525,534846318737317434148089176200),(527,112443752355270242096021554),(530,15100985398),(531,1035928527730122784),(536,32040223802814887383883816),(537,8671010171516301705330),(540,113813212414094),(541,73752592536779443454320793),(547,2213825479221526577166),(558,297135835857880420980431011864),(563,12415533088),(568,120960977617053),(569,1121521666105114777),(570,17594266599438),(571,125359158403281),(572,116562125701265),(574,297137347494716228791800496162),(575,139103389261938),(577,111829881506892948152139803),(578,14508844000472858901004302),(579,2066251526631850164238),(580,1585320401054203921),(581,10551803340134145040406),(582,1026941125591105679),(583,121510196109427),(584,55310570122401846132989978),(586,990912328639266987),(594,123314123386407213708361757),(595,623992812752063723985691918504),(602,16617317561419301641822435184342130694),(604,9298217486068189880434),(606,123709890822174),(608,1139531116141191322),(609,1013430326775996573),(610,30790016974870),(611,413),(612,66528238829624),(614,432),(615,420),(616,416),(617,136354878382177),(619,2332724721747607905148502559416349),(620,9150593919656718098464),(621,29319845686869884500394006),(622,57491443542417847953778846112267059206),(623,66524144853024),(624,486445938387574816),(627,9334489394444507545630),(628,9298276030114096889970),(629,12765628834750780792858),(630,428),(631,424),(632,100957333674368742474727496),(633,3837283081693209870350),(636,11806758476523107713056),(637,1013429227063132302),(641,194620672491619),(642,194621209362531),(643,129208120270962),(644,15705358563),(645,15436898419),(646,15705333875),(652,27506087995559712257204246),(653,8117261028148343046177),(656,503678055741790088286143465109240276279323),(658,1035947774888296563),(667,1040455222873677969),(668,34760639186070445586989094),(669,1040455772025577647),(674,13208413748962376736809),(675,139102516559986),(676,13282196222757367775272),(679,4543690597876516979978727061635086),(680,75264635318065311360942248),(681,136355079848104),(683,96768433111086),(685,61146942240142593863819813062277922882),(690,32438948806682),(691,8412701699742960402574),(695,1135036313881764015),(697,71032730740451889146880014),(701,32947139713123221101887532),(704,1058458625931321514),(705,9298226494914899878030),(706,138554371817644),(707,56523849801454888566390798),(708,138554371571884),(717,5111781309110353287455068074131570),(718,1017928976990388338),(722,134705409843314),(723,134705409581170),(724,17594266632214),(725,124808731189362),(726,134155586912370),(727,134155586650226),(728,134154512908402),(729,124258908258418),(734,113652751966364216383176756),(735,10884029392041627942946),(736,1139547610090455154),(737,1121520566325100658),(738,136905640812658),(739,139104664330354),(740,7342804270714112604443776148430878),(741,1504253408134668358),(742,136355885244595),(743,8117288054694178029595),(744,1135043461982617780),(749,792356586808438597562869219360),(751,53332220182560),(752,936862535235256395),(753,2028481148541181607575075779002400),(754,247724369865023502),(755,13429720619805338624043),(756,53332488609824),(757,127008761389254),(759,126456119107681),(760,15638143161),(762,1117027413668823244),(763,517972787932479526),(764,1121522763334623347),(765,63779392733266),(767,32438814507037),(768,15503843483),(770,3579082725449796026397),(775,1751936541212688390),(776,15033663521),(777,1769950939722170374),(778,129207784661167),(779,203417369329699),(780,14315123789751604543522),(781,2312442301262406305528384630046738),(782,1823994135250616326),(783,1842008533760098310),(784,15089887040847405711394),(785,3449143),(786,138554237534383),(787,3514655),(788,3547451),(789,767611684168065468537604784168),(790,9150593983438795227161),(792,8043618185727237685262),(793,24181431311148993462222862),(794,1035927981598662798),(795,14499591230488700059682),(796,1441218403963764753),(797,269902968788146322503121567778),(798,3514649),(799,211686776753012753),(800,123155772473377),(801,86446239720617418101612558),(802,3514653),(803,3023135),(807,1117015865104793657),(808,3547423),(809,109412029908202684592807978),(810,14794739135668052885538),(811,3187043),(812,3187015),(813,3186983),(814,1058448728716075162),(815,3186987),(818,76472823222861751339024417),(819,3219787),(820,1135033558055452728),(822,8338833575081543000094),(823,1040456872140914830),(825,303),(826,126457931743382),(827,124259512238194),(828,14352080331592878678034),(829,123159127916625),(831,10067058759),(832,3383607),(834,3579078221848289452046),(835,16711385121),(836,32989308665882),(837,124259512262770),(838,3383611),(839,66524144861216),(840,481918149437308975),(841,120409074057391),(842,1058470169864003759),(843,247606446115881701997610811420),(844,1360182754641494030),(845,3350845),(846,69823878784449526273507442),(852,3547457),(853,1630361895557636173),(854,411078048925822023393198867443441444667426),(855,3318091),(856,3318099),(857,14942313105852063088706),(858,15052993570294320398402),(859,129757607059571),(861,1035941726299537583),(862,1837511533753065478),(863,3187019),(864,1116994974383554617),(865,8782530966338077492384473463119886),(866,100063678767134),(867,4026925088),(868,3383631),(870,3481935),(871,3514703),(873,2028478670243140771177216585777168),(875,26391433527334),(876,463901001410535438),(877,486432744248049696),(878,139100771704989),(881,3383643),(882,8523368654486182871182),(884,3514715),(885,247616118703174372530829410332),(887,14497234967),(889,3288653839),(892,103366643802269),(894,8744783628215493673102),(895,549957784193497929607120731413282958934050),(897,986407079543119986),(898,3449191),(899,30239925518358),(904,436899196801646618),(905,3416427),(906,3481963),(907,118760544854169),(908,18438295717155610491609113),(910,124259646742642),(912,62871558931738411075223692),(913,103915594293390),(914,69823878815972524104794286),(916,1017933924792713330),(917,3416435),(918,3449203),(920,120906233092572646318964786),(923,124259109585010),(925,32989308600346),(926,1058460275534569670),(927,233653469315120),(928,15503851727),(929,34758794277445106609111062),(930,53332220174368),(931,129207784571087),(932,252227419736555537),(933,4026916896),(934,11677433888),(935,517946946456313882),(936,299615947693400735936191938592),(938,69823804848835749483831410),(940,129207382007922),(951,747786514412194790885234630746),(954,10470228001),(956,126450683093025),(957,481935193277063238),(960,123159127375905),(963,10201333784),(964,66497783087353573571510412),(965,8486340044054076768371),(968,12415524896),(973,8523350638987691802726),(983,113652604392412726218588193),(987,1058466322915647630),(995,9187528014428624052377),(998,102816149545006),(1001,118761350357193),(1009,1058472919313989746),(1012,8486322008206566809616),(1013,65289816507440175504367752),(1015,175925887434799),(1016,14508844018487257410519054),(1017,74962071826278523992588402),(1018,113648177664786774172270688),(1019,544988887131815968),(1020,262473513614047507931055063074),(1021,57128644878783260614418486),(1022,13651108582383788711955),(1023,856711332602670283501880361034),(1024,129758144356527),(1034,117269494288334069109948482),(1042,66527366414392),(1045,66499000275189672045895722),(1054,1013393482733314071),(1063,134702188298408),(1068,12322861933837510909966),(1071,1139534415481421978),(1078,1040455772629549103),(1082,1139531116342124698),(1084,86446239720617418101612566),(1085,120410550640754),(1086,53332421509149),(1092,573055446647536724749984978595671617896482),(1095,9150517408498885935224),(1098,17594266632206),(1099,355810211233259546),(1101,120411020378226),(1102,1135036313881903276),(1103,9298086780513523327002),(1104,1135043460572840025),(1105,1504255607157899334),(1106,11745411121),(1107,4624946529148891009929788924305553),(1108,196819561537571),(1109,96723216208173269390852128),(1110,113813011112078),(1111,842273197621723251),(1112,1360112928807968785),(1113,708167595791243854139286085654),(1114,3383583),(1115,125359426855119),(1116,1117019166458323040),(1117,16912711713),(1118,34758794277445106273533967),(1119,66527433523256),(1120,10551947470165694996502),(1121,86447346669393527331102742),(1122,1058459725644046478),(1123,1058459725644292241),(1124,194067560792096),(1125,2066251526631850197006),(1127,166029410222094),(1128,1040432681274695830),(1129,8264979067335235330075),(1130,1058473471284658290),(1131,1117019716349272262),(1132,125358889861273),(1133,3383599),(1134,708163969013839053447290413078),(1135,1585320401054597151),(1136,66527366348848),(1137,104581381609640746623402010),(1138,409860003831472150),(1139,355801964828901393),(1140,10551893420373096783894),(1141,1062978720179241074),(1142,103366643802266),(1143,29319698112917294823981078),(1144,927841585306673206),(1145,347),(1146,202317388120111),(1147,13577812523738846330910),(1148,113811198918822),(1149,1116976276981882910),(1150,69521647356570215791575240),(1151,3481959),(1152,96768432914478),(1154,1058466873409683663),(1155,8523413677836462268531),(1156,1117019716349190259),(1157,120960977551474),(1158,1026940026280878283),(1159,8412692695292820635790),(1160,2547999),(1161,371),(1162,127007553347782),(1163,1026937277300465809),(1164,1058448728514674830),(1165,120410080493682),(1166,11142297321521979711530),(1167,842274297670189170),(1168,114363102314671),(1169,129206509420719),(1170,846779546565165170),(1171,175925618925600),(1172,2482463),(1173,11806898094157930905656),(1174,359),(1175,108205613165563492789141574),(1176,10551947470165694996494),(1177,1040455772025569454),(1178,16711598134),(1179,1040440377856114857),(1180,123157785034785),(1181,15975362285431414972430),(1182,1008925625757204537),(1183,15033565217),(1184,544984488548368416),(1186,1058472919582457970),(1187,113812742430862),(1188,1396182408629731366),(1189,14027399318),(1190,1117023015488192717),(1191,127007486197905),(1192,10552181678238582693913),(1193,8117288054694580748433),(1194,2629947),(1195,8117414157133615939729),(1196,9298276030116244635762),(1197,1044962122311065775),(1198,15100739608),(1199,123314123386405014953541657),(1200,3514721),(1201,2892097),(1202,264946674421302480245042307086),(1204,2892123),(1205,127005875372078),(1206,842273746773524594),(1207,86322065391674),(1208,138554371711148),(1209,623996741871657937073956601970),(1210,127007553347786),(1211,1843230),(1212,3481903),(1213,1396217593001721878),(1214,8043600154838469697559),(1216,1441278886632980512),(1218,1630431714076123171),(1219,3547439),(1220,12322906976431257542726),(1221,1040432131183337622),(1222,1139536064883155144),(1223,14315123807345938333762),(1224,138550546104488),(1225,517946396431958042),(1226,120960977592474),(1227,104581381609640746624172124),(1228,12617998514),(1229,981903480251269235),(1230,126039814907800414474436634),(1231,8670811988390866919538),(1232,1062978718233223343),(1233,1139527814250438770),(1234,3579064710502268796942),(1235,3416411),(1236,114363102470286),(1237,1116994972370288697),(1238,14832607381),(1239,13960339654),(1241,127008761307302),(1242,1044962120432017583),(1243,1040432130981970062),(1244,138550948626493),(1245,1116992767172804638),(1246,1612355193964904486),(1248,1855536377958367264),(1249,1053905541636317214),(1250,1040455772629549230),(1251,8634112177563386011744),(1253,1666447868322136114),(1254,1040455770481967273),(1255,12322785372643577421855),(1256,113812004274351),(1257,3481969),(1258,113256207884318),(1259,136904366006386),(1260,138554371612844),(1261,123159598211216),(1262,120410080493651),(1263,1013423729169260689),(1264,792727553399988360),(1265,8486484158686758821927),(1266,3039543),(1267,102816753819802),(1268,12986944727088460570656),(1269,981897980947316763),(1270,2170465435547780508135207559380998),(1272,11142315338119445266446),(1273,1612380482732572742),(1274,76472970792327787375550618),(1275,1117021357562339383),(1276,104576031409769848825667615),(1277,136349642858551),(1278,10551803340134145040398),(1279,9150639005139001606187),(1280,1026924631440031901),(1281,15772434587),(1282,1058466322848465038),(1283,15772434575),(1284,7464540823129261119710281981100076),(1285,13577348630436500594705),(1286,166029410254886),(1287,1414162721406165018),(1288,1058448728581857422),(1289,11031603344631304355874),(1290,1062978720179503218),(1291,13651108582383788974135),(1292,9335079442422691348680),(1293,8265136754352538648718),(1294,123615100291544634567647238),(1295,63779392602162),(1296,96218677321870),(1297,11585073225236054728730),(1298,109411771653779054783848495),(1299,14508844018487257410486286),(1300,103366643785885),(1301,118761148981398),(1302,123708951306390),(1303,1040451375187173491),(1304,127007486197902),(1305,13960339611),(1306,1026944424931451080),(1307,1026942225169875094),(1308,1026942225169916054),(1309,14094508182),(1310,120410617782426),(1311,69823436008539760924442726),(1312,125359426838732),(1313,29319698112917294823981070),(1314,136351858401432),(1315,1008925627570028688),(1316,486447589735653418),(1317,1121516167875862643),(1318,842273747041992818),(1319,113812742299790),(1320,120411019985010),(1321,837770147146154099),(1322,9298217486069330952306),(1323,1058466322915647686),(1324,6715398548333900587023),(1325,1121520564580032626),(1326,93468153200689),(1327,100617193595030),(1328,124807925784691),(1329,1508759207657734176),(1330,1135035763588194379),(1331,297137347494716231541116469282),(1332,2028466290842674116885172300431366),(1333,127007620407462),(1334,14765744338),(1335,76171477238698530483658866),(1336,9003002016999626956948),(1337,134155586986098),(1338,130872972157180921396854798),(1339,11437499272096421175334),(1340,6287829247410390991799128628051974),(1341,127007687565462),(1342,128657893703713),(1343,14315123789751940145186),(1344,1139539913509396685),(1345,1139539913509298381),(1346,1099002566443196530),(1347,842274297670320242),(1348,8265132240304329556001),(1349,122407096840658888262115334),(1350,1657384043480358991),(1351,623996741834566266351730892914),(1352,544984488548237329),(1353,12987052816778052313120),(1354,136351656124446),(1355,14698242162),(1356,29319845736435871566487583),(1357,282280554095039643588122443799),(1358,37887237359087562859652910133361606792),(1359,1026944424931295389),(1361,287),(1362,1612355193965133894),(1363,13873068562588792979486),(1364,9150620990741095915578),(1365,199027308986435),(1366,1121523315976364201),(1367,1121520564311597170),(1368,53332488683552),(1369,9664077854),(1370,94904624852840169098043423),(1371,128108541313191),(1372,17044175241230),(1373,12765561280205473407007),(1374,1441184319908610073),(1375,8670816494190054449266),(1376,70730425516595134570651674),(1377,7674777867757506666632),(1378,120410617757883),(1379,2028404384168196360188290884845583),(1380,1013430876397371545),(1381,369),(1382,15839617250),(1383,127008090243279),(1384,1026941121899708530),(1385,1441182120482701337),(1386,11812429870),(1387,4026794001),(1388,1135036313882042570),(1389,4026990624),(1390,1008919572671488015),(1391,4026990640),(1392,102816485294234),(1393,1139534963089514610),(1395,1139534962821079154),(1396,1139531114798727325),(1397,120402764980251),(1398,15089887045796214743074),(1399,544757697290793403921059741836),(1400,1058449279075868826),(1401,1135043461982617789),(1402,1058448728514699406),(1403,9298217472873043673230),(1404,76171477238696330990370930),(1405,136355079848117),(1406,1139536064882999453),(1407,1666456664415027250),(1408,11878760480),(1409,842273197286178931),(1411,1117019716349190294),(1412,481917599077490714),(1413,6863017558368448749683),(1414,8670996655769617293516),(1415,13578425000093626638381),(1416,9335079424828693143666),(1417,136904701657289),(1418,95667175784480),(1419,113813011087535),(1420,103366643867762),(1421,1035927981598785678),(1422,9150638968851158327395),(1423,1026919682966675601),(1424,1135030266232520905),(1425,1378133375638200343),(1426,1058473471284396146),(1427,14765744242),(1428,136349642858526),(1429,129207382007965),(1430,119861331779699),(1431,986402681496395916),(1432,3758489632),(1433,127558852821063),(1434,134704805863539),(1435,995408780903792754),(1436,13651563455843972562967),(1437,1414190210337841178),(1438,117108257243250),(1439,24181431311140196295327761),(1440,1026942225773822109),(1441,27506087995559712257204238),(1442,747786514375157185341655736334),(1443,13651113095329265180691),(1444,1585320401323024416),(1445,8560329705972183711912),(1446,1116992773346951200),(1447,1026940026213752974),(1448,136904500256972),(1449,1121523315976560841),(1450,1116993324847669278),(1451,269903271019497643369119965224),(1453,111229698818180833809653831),(1454,9298217483321558515866),(1455,65288746528717261354746001),(1456,517946396499173398),(1457,990895283591422100),(1458,130306826453197),(1459,3652689537967054798854),(1460,1139514622124163105),(1461,517973337956999210),(1462,127558852821199),(1463,129208120107183),(1465,129206509420686),(1466,129206509420689),(1467,32040223946947669793529928),(1468,112443752355270242096283730),(1469,1842027226665984034),(1470,16979820577),(1471,16979787809),(1472,8412701696994047139994),(1473,70730646877534465519370282),(1474,123159932780577),(1475,129208120107150),(1476,16711794766),(1477,69521277926230652866912298),(1478,10805018672),(1480,129206576603281),(1481,70730646787462470421659686),(1482,12322906976431257542670),(1483,1040428282691272873),(1484,13208413755560050876454),(1485,11806974655902626807840),(1486,226503422312480),(1487,1441182670305615901),(1488,1558361475654434842),(1489,1121523865061097589),(1490,9335079442422691332250),(1491,981886983817388059),(1492,8412701705241055846598),(1493,16913277048),(1494,13893181590),(1495,1139531115805253786),(1496,9150422813660022513722),(1498,129207784546474),(1499,113259361722383),(1500,7261682063565781206096727329161263),(1501,355810211233259542),(1502,247617327407619541977706930210),(1503,927843788289327131),(1504,1058466323049865370),(1505,8265069188805604884512),(1506,4243233054552609906714),(1507,1121530461661241528),(1508,96768768688283),(1509,846779546095444138),(1511,927827290380279867),(1515,8375664084311025746090),(1516,101716571013289),(1517,1139539913509134509),(1518,842269349196808334),(1520,1135030266030686301),(1521,981897974974726225),(1522,9150566928848098377817),(1523,8265123232005697019962),(1524,1585320401322639377),(1525,8634112154473641828406),(1526,127006881923171),(1527,1139513522210095274),(1529,1135028616763613340),(1532,1026944424327389329),(1533,481918149437284378),(1534,1657391190574424111),(1535,12064621012759039246370),(1536,481935193277063182),(1537,335),(1538,86441553675605619815735313),(1540,12765556771658043711519),(1541,8523233530552564129959),(1542,1121523315976298665),(1543,74961924229792541808378024),(1544,134704335896755),(1545,6863017556719449718934),(1547,2039838),(1548,289712427268387664956875931682),(1549,8707854109071897649292),(1550,11812593830),(1551,136901480038553),(1552,792729752825061391),(1553,129208119345182),(1554,129206643695786),(1555,1026944424931451097),(1556,65288783476248604570755208),(1557,927841582420713487),(1558,28723388447),(1559,8296213649545309759541139105619982),(1560,193138595101796551330933891078),(1562,53332488618016),(1564,8043618185727237677083),(1565,12765628834200420999194),(1566,11812593819),(1567,1117019716348870822),(1568,138555109982313),(1569,129208053096635),(1570,2028374673607142817089751238328326),(1571,202317387915281),(1572,100615447625752),(1573,9150625516330956480680),(1576,13355924648408021327914),(1577,101167352135833),(1580,1026944424931434653),(1581,124806650757288),(1582,8412557571359201657000),(1584,8412728727938801459403),(1585,111613048217770),(1586,1693419988130259000),(1587,1058449279075877039),(1588,122105197404644304371384354),(1589,123615100178952994213257234),(1590,2028436574840827119644608366379039),(1591,1139531115805499549),(1592,129207314825403),(1593,9298217480571638349994),(1594,68915671624569631903293594),(1595,842273747780321437),(1596,16912228385),(1597,103366643761295),(1600,30239724142617),(1601,79168125919262),(1602,1040432681274720431),(1603,1010189298781438891347935494169),(1604,69823878640316744065187990),(1605,11437499272096421175318),(1606,136123914096138964260731154650880610000902),(1607,9335079424828693086362),(1608,409871001766641678),(1610,9150593980134220038176),(1611,8486430115490425069607),(1612,139104864895072),(1613,1058471271926030543),(1615,8265123242997524987979),(1616,1035927981665935533),(1617,8633913996085943459883),(1618,113259361976353),(1619,3357573164031870754841),(1620,871584747920597216432744775712),(1621,69518842685763405895426071),(1623,12322780866295170981919),(1624,14508844000472858901004305),(1625,9150620988537844391975),(1628,3367548648892260790728930442054176270729756678),(1630,175925887361056),(1631,1441184869798633497),(1633,23878056036510077672480790),(1634,1612345298024603689),(1636,12683968544),(1639,8744693534779314937998),(1640,8634112156672665083962),(1641,6979977264),(1642,1950125162796302374),(1643,15033630753),(1645,747805852612901954708832616486),(1646,6863017558368784269427),(1647,411078048925814595148352666896638757109794),(1649,1117019716348993711),(1651,2069053383298060412922936460328966),(1652,129204428857489),(1655,53330340937759),(1656,1139539912234213546),(1657,30225580672271335360290833),(1658,14351864157160289329175),(1659,1121524412870746278),(1660,95667175751712),(1662,10551974491763392094230),(1663,9150621011624904220705),(1664,117570471193471488694116358),(1666,3837359664879322390560),(1667,503637843795665278203456558679590902759458),(1668,122406174417886809864421391),(1669,1277985),(1670,11409670193),(1671,78617229123606),(1672,129206173704365),(1673,127005875372207),(1674,2454441465010640245104871706296354),(1675,86441553765684210439553055),(1677,1116992773615460380),(1678,3758481440),(1680,544988886594871328),(1681,1441182120080048145),(1682,247606446115877198397983440924),(1683,113811198918825),(1688,1002758937318736161087940681743),(1690,842269349196734606),(1696,1116992772810154000),(1697,129758144454826),(1700,65889888668765151050661916),(1712,584374197137547170308611612812),(1718,7674566196924947480712),(1721,1116994424628740273),(1722,1117005969499996217),(1725,539769061058762446553242501160),(1728,104576031436796394391986205),(1729,7018293135022669957784852675117087),(1730,108203104088588605979025455),(1731,113648177664765879021682744),(1732,9150625516330889363624),(1733,10552672637127210827790),(1735,927843781712404495),(1736,11584825526706189361181),(1740,9150512885652569923662),(1747,8154384211972057055372),(1749,1135026965347295259),(1750,127008090218646),(1753,127007486197841),(1755,1135035761440448555),(1756,129207784521915),(1761,7969817691493806317713),(1764,1040455771018895529),(1776,138554237378735)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563740 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5ee011801b0a35 0x7ee010802b01dd 0x46c1e6412b8256 0x95e0948952840f) (w 0x2cc201fc443007d 0xfd410680431a82 0x1dac6c2876c8517 0x110c107428f8eb6)) (q (w 0x1932107c11b0822 0xf40a780df0e7e 0x56c29f84f28557 0xaac3dc87c90f9e) (w 0xf542ba820d007a 0x941e58571015a 0x24ca155c38d00ae 0x16ba171cb6f0a0e))) (q (q (w 0x23c15543cd8bea 0xaae01f844305c6 0x24fc10684870fa1 0xce45e382990c0e) (w 0x281c2b885a50756 0x2b44d78025071a 0x15c08d803d0822 0x83c221808f0556)) (q (w 0x16a2107c44316e6 0x343c1e842ab9b56 0x266c4ed89ae85c7 0x2dd421f8443041e) (w 0x320c47b420f8886 0x1bd432889d301be 0x19042a783350df6 0x5bc0a289d90976)))) (q (q (q (w 0x29ac24e857502a6 0x142c05684990ae2 0x248c0118025091a 0x281401e83891936) (w 0x245c08d8a5707aa 0x83c20a840f14ae 0x46c221803f011e 0x83e60b87ce82df)) (q (w 0x1d5c3e187c91416 0x17ec5d18770885b 0xa3c2808b990a7a 0x133c382814d0eda) (w 0x56c4bd814d82b6 0x18fa147c4cd0582 0x4563b58869022a 0xa3c0888a5908e9))) (q (q (w 0x131c38f842d022a 0x81c58b80ad138a 0x10fc01f8405011e 0x1054286840f0886) (w 0x2a9a08ac38b02de 0x1704147c7cf0d8a 0x1f4426387390a12 0x12364a381fe885b)) (q (w 0x54c0ad84f3815a 0x10b428bc227050a 0x13341608443011e 0xfc0b787b90f92) (w 0x23c28b85ae885b 0x110c21685b50f72 0x1f2426682c10a12 0x1b62216c16f007e))))) (q (q (q (q (w 0x15c02980ad1906 0x17cc3e74517807a 0xa0c5cc853d0532 0x1aec056815b1b0a) (w 0x270c2d182330f76 0x23c28b842d166a 0xb043e5843f080a 0x133c3968705099a)) (q (w 0x45401f87b90f92 0xb3c33c442d82de 0xa1403c8815049e 0xb041b582230506) (w 0x13b4266830d0dd2 0xd3c1b38b6d09fe 0x28c43cd815306de 0x1ef43e284050dca))) (q (q (w 0x104428f87c10f86 0x54c33981ec80f3 0x2b46418209015a 0x245c03c803d00ae) (w 0x1ee408a808f0822 0xf540b787cb007e 0x10b4221843f122a 0x305c48440798236)) (q (w 0x5bc21680790a1a 0x202428c880280f3 0x10b64a38b1a8413 0x5d228bcba70b51) (w 0x145a0bac8af138a 0xac12b81750c22 0x26bc4ed805307a6 0x1e401f808f013e)))) (q (q (q (w 0x10ac217816f0a1a 0x45421f84431336 0x4140fd861082eb 0x123602b848c8a2f) (w 0x146e459825710f1 0x3bc0fd801b07a5 0x47445e8be683f7 0x7ec5d3810d0202)) (q (w 0x40628d81050222 0x404086c023149d 0x2b427686270dd2 0x1014047809f091a) (w 0x266c215842f00f2 0x5d408a843f0886 0xb45814101807e 0xf41e985a9017e))) (q (q (w 0x10ac08083c708ea 0xfc047899b085e 0x1e408a8443087e 0x1d7c3f48a788203) (w 0x2b452c80430092 0x11d416082c70d76 0xbaa021c4cd0b52 0xd9c5b6811d8b56)) (q (w 0x147c1e98a3f005a 0x4744e24175922a 0x4340ba8057004a 0x10fc04784790086) (w 0x110c080841100f2 0x36dc4584043807e 0x476303882e821b 0x2b20bac08f05c5)))))) (q (q (q (q (q (w 0x189c01e88b3085a 0xc320fdc4ed08ea 0xa0c36089f7059e 0xaac1608607050a) (w 0x2db427f85a9099a 0xdbc1b381530412 0x15c58b879b0dca 0x245c0fd851f080a)) (q (w 0x22ca0fdc11b0822 0x245c0fd80ad1546 0x10fc047804302ea 0x104403c816f022a) (w 0x46c01f84430202 0x104448b893e8087 0x1e608d80430202 0xe0401087210671))) (q (q (w 0x24fc08ac053040e 0x110c080841100f2 0xfc0218105013e 0x245c08a40438236) (w 0xa2c23a40798236 0x4061fa80ad047e 0x347208ac50b140d 0x4ac1e9416f952a)) (q (w 0x10bc080817b0082 0x26bc1fa83f109ee 0x10c221808f0c16 0x40608d803f013e) (w 0x143430589091635 0xf4401683f10822 0x4044918057162e 0x46c01f84430086)))) (q (q (q (w 0x1104231890e807f 0x11b422240438236 0x5d601f87d28203 0x16c20bdc03f0889) (w 0x2a404385d10836 0x7ee07980ed086e 0x2d12104c4170029 0x2b428687250ce6)) (q (w 0x369c079423f8236 0x46c19c4037806e 0xaae08d890c8517 0x28e2167c11b11b1) (w 0x46c4c642e38236 0xfc608d83f08673 0x25ca20dc11b1481 0x46c0a8442d8236))) (q (q (w 0x10de08d8b5082a3 0x2d0221fc11b08ed 0x46c23944778236 0x11e608d87f288e7) (w 0x2ea2246c11b15f9 0x46c337451b8236 0x14c608d85668a3b 0x2e922a7c11b1431)) (q (w 0x46c5a745678236 0x170608d8bf88b63 0x31d22e8c11b18b9 0x46c51b45f58236) (w 0x18fe08d8c888bf7 0x2e02320c11b15a1 0x46c647464d8236 0x19ce08d89f48cdf))))) (q (q (q (q (w 0x1a7233cc11b18c1 0x46c51a469d8236 0x1bd608d8c588dcb 0x2a7237bc11b153d) (w 0x46c47e470f8236 0x1c9608d8a008e43 0x73a12dc11b04b5 0x46c48b41cf8236)) (q (w 0x1da608d8c9a8e7f 0x1bf21b4c11b06d1 0x46c21946fd8236 0x1db608d8b0c8867) (w 0x229a038c11b00e1 0x46c588477d8236 0xb4e08d82d28f0b 0x2c7a3e9c11b116d))) (q (q (w 0x46c02f47f38236 0x46e08d8c2680bf 0xc32407c27b1661 0xca419280ad0346) (w 0xfc6d648499036 0x21e62278867959e 0x285a440c43710cd 0x32ba442c3270652)) (q (w 0xc9460448a79806 0xc8c45348b3864e 0x22de41888a7864a 0x10544ac871d14d9) (w 0xb8c04784da917b 0x233645987bc85c7 0x1ef408b86091069 0x2104303883f09be)))) (q (q (q (w 0x23de305883491b3 0x1fe247ec6071081 0x23643f647f98386 0x229e45387bc91b3) (w 0x221640d89131109 0x2102481c5071389 0x10541c487030a9e 0x23ce47988b2921b)) (q (w 0x206c486890f9066 0x243646c82770d76 0x245646c82770d75 0x243e40d8729121d) (w 0x9dc4868509122a 0x142435d890e921b 0x2002487c8d904ee 0x20cc3b6841516ca))) (q (q (w 0x243c48a881b11e6 0x1db63de88d9121a 0xc322b7c6070add 0x15bc41d8aab16ae) (w 0x168c41f85430456 0x1cb438a8aa50a4e 0xb1c26784ef0e0a 0x20dc19483250646)) (q (w 0x221446c81e1064e 0x15be41c876d0a16 0x2a9445188f7107d 0x133c27787050d9a) (w 0x20c419483250646 0x21022b7c8390ade 0x484531476d8c12 0x20d43d088a307be))))))) (q (q (q (q (q (q (w 0xc8c24e84af0976 0x27340a84121864a 0x12e40dc8ae317b6 0xe2c29844b98a0e) (w 0x219c1a5851a9003 0x182441a88a31062 0x10542b783250646 0x20ca28dc4ed0d9e)) (q (w 0x197405f836b01b2 0x5422b7c327064a 0x2104693817117de 0x15bc41d830d033a) (w 0x1ba413b8329064a 0x168a0b8c8d909da 0x5c4113856f9226 0x5c644283270652))) (q (q (w 0x20d215ec2bd0835 0x1b3c41bc8a30eda 0xc8c0b8883109da 0x233440d4171864a) (w 0x20d425187a10dba 0x146c41982230c12 0x13b437481711082 0x5c646c8327064a)) (q (w 0x226c1a486e514d9 0x13d45364223882a 0x612111c4150446 0x342c40d87a10346) (w 0x20ec05f80d901aa 0x20fc4968aa4830b 0x20e419483230c16 0x48453644f58446)))) (q (q (q (w 0xb8a090c4151082 0x28cc171c49d07aa 0x2f0405f87bd022e 0x105427a8835120a) (w 0x61228dc1211062 0xb8c59787ed041a 0x7406a87bd0c22 0xe2c536891b017e)) (q (w 0x105409088310a36 0x29b2090c4f5106a 0x2f5c5374185893a 0x1e140ed87ec85c7) (w 0x27458c87bd16d2 0x5c440283250646 0x201227ac08f1082 0x13d627a8171014e))) (q (q (w 0xa440c482ff1631 0x2c6228dc96d048a 0x146c57381510606 0x91414881891082) (w 0x5c440284f512da 0x2d0c089875e89eb 0x251c4db451b8f7a 0x2a9441c834b0ebf)) (q (w 0x1ef445986e711fe 0x2014194832300ae 0x206c090883302e2 0x23f441f883109ea) (w 0x212627a88488f43 0xf3c41c83d511c1 0x212441d838d1462 0x83447e883f1062))))) (q (q (q (q (w 0x146a3d0c7a10fda 0xc943d0803d00a6 0x206c0908833064e 0x20da28dc83109ea) (w 0x20cc45986e70d9a 0x146c27a881b0242 0x4863de83250646 0x48419383290add)) (q (w 0x146e1798d9089eb 0x133c1138705125d 0x65440d456f89ea 0x1b1c59882cb0532) (w 0x13d441a87bd022e 0x133c382852d02a6 0xc8c1948171100a 0x7f43f646e79072))) (q (q (w 0x20fc373820103ca 0xf429681530bde 0x133c23a85a90e0a 0x1ef408b83290646) (w 0x20e441a8171100a 0xc8c41c856f011e 0x15be0b888050652 0x1b9e047803d0a39)) (q (w 0xc9c19285191686 0x15bc41a87bd022e 0x29843c88292864f 0x45c090803d140a) (w 0x5c440288350f7a 0x3fc16589808527 0x189c11386a90526 0x45c61684f5099a)))) (q (q (q (w 0x20d40b888050f7a 0xa4e19388330ade 0x2fc24e8db309b5 0x23c01f8bc1120a) (w 0x20d43de81170526 0xc9c41983890ade 0x206c19388330ed2 0x25d2149c7bd116e)) (q (w 0x1264193c867087e 0x229c41880d90712 0x29ea26dc2930ade 0x48428cc867165a) (w 0x13464847918ade 0x20cc3de83250646 0x1e4441847a189b6 0x291a26dc4db0f42))) (q (q (w 0x33c41e989af00a6 0x15bc433834b071a 0xc8c0ed4791837a 0x20d43de8117064a) (w 0xa4c3c8884083b7 0x136c04781db1062 0x14f41ea8d0483b7 0xd2c5b6844f135e)) (q (w 0x20d43de811710ce 0x4840ed850d0ade 0x343a0edc7bd116e 0x6744c589b7011e) (w 0xc9427a830d044e 0x20143de81170652 0x1fb42b7883502e2 0xc8c451429383b6)))))) (q (q (q (q (q (w 0xc8e41a8c03064a 0x234414c8b9b14a5 0x20d43de81170242 0x15bc0ed87ed02da) (w 0xa4c41d8171100a 0x3aa149c4cd0d52 0xa4c04780df007a 0x133432883231062)) (q (w 0x4840ed87ed02da 0x5c440287bd022e 0x219a075c56f106a 0x3aa090c34b09f6) (w 0x182431240eb8eda 0x10b20b8c5071266 0x15fc30584790662 0x141c2d685b3109e))) (q (q (w 0x23ac3f188d5031a 0xa341e641db8822 0x76c145844b0a96 0x141c4758bb50866) (w 0x76e0b888d50fc6 0x2b9c2a9832f14a9 0x76c01681d3155e 0x1f8c46a818d0a0e)) (q (w 0xd24145417182e2 0x5c42838bb5031b 0x1672149c41103b7 0x30fc2a9828d094e) (w 0x23ac2c481450892 0x1cdc1988bb50866 0xa4c305850703b6 0xdfc14541db8c12)))) (q (q (q (w 0xb450a428d868e 0xccc52a429383b6 0x76c14985690c12 0x51c1208b4a8647) (w 0x302c0e943258a0e 0xc962838b25064a 0x154c0cb81471825 0x65e283832506c2)) (q (w 0x13a457c8147181d 0x110c31281bd032e 0x5c4283860b085a 0x76c14985690c12) (w 0xd240b841978646 0x13545364171832e 0x3ac0488c6a832f 0x8640898b3083b7))) (q (q (w 0x149c06785a28527 0xc8e1eb8334819f 0xca62078337092d 0x20821a3c40f0515) (w 0x2bd40b943cd8c12 0x2b840a8442d9232 0x11e60dc8af517ba 0x17ea253c47f0515)) (q (w 0x2c92265c4cb0856 0x23245f444d58a9a 0xc5c2f14127824e 0x1a5c25184db81d6) (w 0x1f4227ac213042e 0x10cc0e544fb821e 0x128c5f141cb8516 0x28522a9cab10bbe))))) (q (q (q (q (w 0x11fc0e5857d070e 0x2bec19245698a0e 0x51c6c4456f848e 0xe940dd856f09d2) (w 0x10440e5832f176a 0x11222b7c5070b3a 0x10cc0e5857f8822 0xe946dc856e8397)) (q (w 0x15ca2b7c1cb0a0e 0x19c33d820d176e 0xc946e4819900cf 0x281c0b884e902a2) (w 0x190a0ccc0ad0a0e 0x214c02681ef1252 0x2bcc1398a8916c6 0x90461f85af02a6))) (q (q (w 0x15bc6118199028e 0x1d1c00f8b37015a 0x6d40de8a150756 0xccc014802d0376) (w 0x141c0e58bb5033a 0x2abc0a8419982e2 0x19a139c507155a 0x54426a81870316)) (q (w 0x19e2838a0702e2 0x1e2434389b909c1 0x17145a585af0a7a 0xeac1398067028e) (w 0x2cdc2b680ad0aea 0x6ec0da81bd0a3a 0x280c503801f070e 0x66428381cb176a)))) (q (q (q (w 0x72c5da8a970ad2 0x35d468e401f8a0e 0x203c40686c280cf 0x2eec02681ed026a) (w 0x3ac2778979099a 0x34741068a95028f 0x3ac67a418780ce 0x37c69880c68317)) (q (w 0x1424394419981d6 0x72e18182e8836b 0x2052139c49115b5 0x2ac41ed830399ea) (w 0x1dea192c0eb0bbe 0x3ac272881506a6 0xa0448880c687b7 0x135639f8b908923))) (q (q (w 0x1114029841b148d 0x235a270c3d30796 0x11bc48444e98696 0x300c4e7456990ce) (w 0x55e0de81568adb 0x1b5a0fbc56b03ed 0x13bc4bc89f1158e 0x17c034456f81d6)) (q (w 0x17e1fa825b00d6 0x15ce0758cf30159 0x27b2181c0eb0605 0x3ac00145e381d6) (w 0x1876075861c8007 0x156a30fc0eb0c3d 0x3ac375455b81d6 0x1a1e07586b28c87)))))))) (q (q (q (q (q (q (q (w 0x1ad2359c0eb131d 0x3ac19646b581d6 0x183e075860e865b 0x2a2a309c0eb0c25) (w 0x3ac50e46eb81d6 0x69607581a48e8f 0x57212cc0eb04b1 0x3ac65c415d81d6)) (q (w 0x1e260758d088edb 0x15ea3c8c0eb1a01 0x3ac252457b81d6 0x135e07584d6894b) (w 0x34211ec0eb0479 0x3ac3a840d181d6 0x1b0e07586c28ea3 0x32323d0c0eb12bd))) (q (q (w 0x3ac61747bd81d6 0x1607580048fc7 0x1b4a3f6c0eb18d9 0x3ac22e46d381d6) (w 0x20160758c3088bb 0x382407c0eb1779 0x3ac67940e181d6 0x20c60758c869037)) (q (w 0x205211cc0eb0471 0x3ac25a481581d6 0x3ae0758154896b 0x2e720aac0d31499) (w 0x2c6447482ed116a 0x1aec0564833811e 0xc7c16681ea8d77 0x1aa44c380ff059b)))) (q (q (q (w 0x20d627684cd0c4e 0x22b241bc38b1235 0x20e641b80230716 0x20dc20a837714d9) (w 0x286c688803286ef 0x17ec04e812f15ee 0xddc145871d0a12 0xe2c2a780230052)) (q (w 0x35453688390dca 0x8c5188837082a 0x30f2019c38b106e 0x4be4dc874d1602) (w 0x1dd41fa825b00d1 0x4bc08286110082 0x1d2a00ec023003a 0x22ec02b80ad1372))) (q (q (w 0x1e2a00ec01d1002 0x15c298412f807e 0x7406a838b04b7 0xcbc1a284e086ef) (w 0xf2a169c38b05a6 0x4bc16943cb9296 0x98c12544e18066 0x17c4099829101e6)) (q (w 0xfc2868b6d0ad2 0x6c2148b2b07e2 0xc9c4ba82d300a6 0xddc2708a3110ce) (w 0xcc1c5801d01aa 0xba41768b14803b 0x1f4c0298025029e 0x7406c838b0a62))))) (q (q (q (q (w 0x1f7443285728497 0x98e26987650f86 0x92a169ca2d0dc9 0xe2c00e80d904b6) (w 0x112c21b8262803b 0xc9c25789d1040e 0xfc5be8a5f0ce6 0x19bc26082890932)) (q (w 0xe2c06c8ac518de 0x19cc1e54207803a 0x1264144803f0672 0x92e00e838b0936) (w 0xd141e883650889 0x124a12dc48f0672 0xe2c518825b025e 0x8c103801d0066))) (q (q (w 0x17fc112401d8496 0x142c0a987691726 0x342c4db81ff0402 0xcec01480d5187a) (w 0x7402b8b170a62 0x761c58033040e 0x15c1c58a310c69 0x15c1c58531003a)) (q (w 0x4be01f82d28067 0x81e4058be90eb5 0x21a414c893d0299 0x2b45f48cf90f86) (w 0x5362768961040e 0x81e3e9814f1001 0xe2c4ca812f0935 0x5343f48698825f)))) (q (q (q (w 0xf405684cd130e 0x4bc103880100a6 0x246c019850b0ed2 0x1274193801d0716) (w 0x126c202838b0932 0x52c4ec40538716 0x242c25980c1048e 0x15c43db850b0dfa)) (q (w 0xa400e838b0ed2 0x30602980d90046 0x7402980d9036a 0x1e745078802825f) (w 0x18a406a80bf1946 0x7402980d9099a 0x53601980ad0182 0x187c2a086bd0bed))) (q (q (w 0x209c3eb8bb902b6 0xbcc3a741b5978a 0x25c0da88290f5a 0x1c1407f8007029a) (w 0x13b426785a90c4e 0x35405f83b7025e 0x3640608033015a 0x1ca20a6c01d00a6)) (q (w 0x1ee43e587bb178a 0x8d414242078a12 0x20a4024815b036a 0xb043a18ab9104e) (w 0x91e2678705099a 0x1eb4102822f01d5 0x2d143f088771052 0x25c04c80f9036a)))))) (q (q (q (q (q (w 0x261c3148705048e 0x44409784cd099e 0xedc0608207029a 0x2fc01980ad003a) (w 0x28c402980d901aa 0x761c580530046 0x125a019c08f01bd 0x19fc1e14053882a)) (q (w 0x209433f89bc8183 0x15740e281a481d7 0x7aa07cc37518a2 0x232a097c20b008e) (w 0xa641068587017e 0x20bc053804d048a 0x54c1068484829b 0x53448f8a87011e))) (q (q (w 0x53641780a7009a 0xbf44c8860b151d 0x55458c81bd0602 0x26440e88b18836b) (w 0x5540da82b3056e 0x45c685879510e2 0x534056410f821e 0x43c122898b02ab)) (q (w 0x13405341b5905e 0x3fc01e8a11015a 0x7460db82da838b 0x1424522809d0369) (w 0x6d641787d114de 0x746284824503a1 0x6244b68833014d 0x2b458c82691322)))) (q (q (q (w 0xa643e881b503a2 0x5920c4c82f14de 0xb9432e82e303aa 0x9140a680ad0372) (w 0x5363e88189105e 0x1a7c45a81c50fa1 0xbb40ea80bf063a 0x5960d98abf149a)) (q (w 0x16ca0aac2c702a9 0x28442848a651742 0x269c34f831f0402 0x8c32488b510c6) (w 0x293405f80c70d26 0x321404781b705da 0x55412282911632 0x218c5328ba08313))) (q (q (w 0x25b44c582c50cea 0x85434f808f0dc6 0x293417680bf063a 0x26440d5816505ca) (w 0xa640a682b50572 0x91416383b70312 0x5363e880a702aa 0x43e0a6810f0fa1)) (q (w 0x7fa0a6c2a11755 0x6ec31284ff13e6 0x214116825e82ab 0x18dc17782a90b76) (w 0x5843308613065a 0x1a2413c85a8810b 0x626307861882cb 0x2f20dac5070b39))))) (q (q (q (q (w 0x40a05ec2bf08e6 0x2daa0dcc04d07be 0x11a461441c58a72 0x8160dd8d4283a3) (w 0x299a103c09d1651 0xc84071825506b6 0x82e34f86f1063e 0x8b615280950921)) (q (w 0x8b2117c26111a1 0x2554161422d8466 0x2a4c18142479446 0x92e3f3888312c2) (w 0x33bc363864501c1 0x3866168ab1186a 0xf5c1e083971869 0xbea12dc4ed0d9e))) (q (q (w 0x1e8425a869b027e 0x1aca09fc0930942 0xf041a183710cb2 0xcd437886c90786) (w 0xc8418e8213027e 0x24c406f80930146 0x115c22986a90ca2 0x2a32049c3df0d0a)) (q (w 0x85c10985490af6 0x165c0e6820a827f 0x4fc18f825f8b32 0xd0c45a80010d3e) (w 0x120432c870b01fe 0x27a419a86b3065a 0x1c9c1e183c1172a 0x114c04986d10df6)))) (q (q (q (w 0x165a000c3df08ae 0x1b4439389890af6 0x28c46082fa8127 0x194418f8321054e) (w 0x31a049c0930d52 0x152406585990c8e 0x4f40a081db0c3e 0x1a6c38583430126)) (q (w 0x20543d0832d0cb2 0x115c22984a30942 0x24e000804b07be 0x28e19a896909b9) (w 0x1fe041807f0c95 0xf12041c1db018d 0x205209ec04b067e 0xf0400583530c1e))) (q (q (w 0x4fe0658481077e 0x1aca04dc6130135 0x5060c5832508a2 0x2ae2130c6130d71) (w 0xa0a131c7431b1e 0x3ae0ad80eb011e 0x226c1a4833914d9 0x10c43342a5882a)) (q (w 0xe1432640438a3a 0x208449d84cc854f 0x2cb422642b390d6 0xef41b542b78896) (w 0xb163bc8868857f 0x7f40ff818f039d 0xb4e63c8870839f 0xb8e30880d5175e))))))) (q (q (q (q (q (q (w 0x134119866d0e0d 0x23c04e86330222 0x63c05680bb0346 0x18c1ea82010fe6) (w 0xa2c0a8801300ca 0xe453e850d059e 0x14c04380890f02 0x3541c78027070a)) (q (w 0x12ec0188517003a 0x184466b810505a6 0xb8c1b78939127e 0x3cc043811885c7) (w 0x8fa17dc03104ae 0x328452e80ad176e 0x4641858535013a 0x3cc1b3835d1296))) (q (q (w 0x9c2e0808707fa 0x4ac1d0802d0042 0x18245368499081e 0x14c286846909fa) (w 0x12c4595810501aa 0x29b2095c2e3003a 0xc4077826f085e 0x12c406a812b0246)) (q (w 0x4ae68582e3020a 0x6211fc73f079d 0x6603280690322 0x13ea0c8ca3b0515) (w 0x2132171c95d0c12 0x363c600431d8ada 0x2fc5fd896f103a 0xd9c18e87ca86cf)))) (q (q (q (w 0xcec1a689b7015a 0x36c176809d0896 0x4ac25f81050112 0x2d4008826486cf) (w 0x98c3dd40b5816e 0x2fec3e542638e9e 0x1dec40e42658f76 0x99418e8bfb12de)) (q (w 0x98c20884450676 0x742131c111017e 0x30f4185806104d2 0x22412b86090766) (w 0x2b2030c5c1097e 0x2d4047806104c6 0x8c014857106ce 0x36c12b81df05da))) (q (q (w 0x12fc30580890efa 0xfe41ea812b020a 0x18241fb841b0b82 0x2d82030cd0b05c6) (w 0x1dca0e8c74f062a 0x1840efc1130c12 0x27e43e8406192ee 0x98e4c486cb134e)) (q (w 0xfea132c333082d 0xc2e00f84170666 0xc26184830702a1 0xdd436589a70ffe) (w 0xc41858a7d1312 0x101421e8b5f05a6 0x24fc30883d5020a 0xcec3c0812b170a))))) (q (q (q (q (w 0x335c04e835d069a 0xf543bd431d80c2 0xcec3c0812b170a 0x14cc529436780c2) (w 0xd9c53e801f159a 0xc7422482cf0756 0xd340308cd7013a 0x11bc306431d86ba)) (q (w 0xeac1fd436799ae 0x94054819a86e3 0xea4612825705f6 0x41456686b707f6) (w 0x24fc308803119ae 0xc741b88443036a 0x6d6030835d069a 0xd340da830b0891))) (q (q (w 0x184095836706ba 0x6d43bd8a7c836b 0x1e040958b8507aa 0x11220dac33b00c2) (w 0xfec5b0808f04ca 0x29f449c8acd0a0e 0xf5419d81110ef6 0xd741a68b850f02)) (q (w 0xac2185c12b00c2 0xdc4303830b0542 0xd740da831d0222 0x120c1df41b580c2) (w 0x133c4c986cf0e5a 0xb3c612819d09da 0x13fc2838233036a 0x1dec53e8371159a)))) (q (q (q (w 0xd741a6831d0222 0x24e466b83d50676 0x1843c0812b170a 0x5b43f98c1c836b) (w 0x2e5453e430b845e 0x18c4f0803d0ae2 0xc2456f80110402 0x16d4367860305da)) (q (w 0x41415084c909da 0xc7649f861119ae 0x169449b83090c05 0x334a1aec5eb0b56) (w 0x134c41288b90632 0x11bc158844f058a 0xc74088835d19ae 0xf54226826506ce))) (q (q (w 0xaac2278b850c22 0x118c21f846f0562 0x335c16783ab075a 0x2b7c100819a84cb) (w 0x3bc15082ed0046 0x274055811101b6 0x4ac08282650162 0xac40da87810c22)) (q (w 0xb3c1d6843f08de 0x1112055c06119ae 0x173c0e840b18822 0x112c222808f0856) (w 0x66e04480b1020a 0x29f467f85fd1429 0x8c5ca80ad1512 0xf5401e802700a2)))))) (q (q (q (q (q (w 0x24fc3088031170a 0x2fb42e441d18c1a 0x2e1449c8cff05ea 0xa433242658f02) (w 0x2b460e81ff0fe6 0x54c30681d104ca 0xf5415882a10506 0x184401881110f02)) (q (w 0x1b3c313808f127e 0x1c5426682c109da 0x181c16941d189de 0x335c38b81d104cb) (w 0x1114104899b0896 0x4ac0da80610156 0x24fc30880310336 0x2ac38b81111272))) (q (q (w 0x1860308cd7036a 0x180c21d803f0169 0x15d42da82d3091a 0x1c7c39c859318ca) (w 0x134c54a853f098e 0x22449f81050562 0xb1408b861119ae 0x26f201fc86704ca)) (q (w 0x1b840a9845b06a6 0x94c0ce8b7b03ea 0xc64344873b117e 0x1ebc02a8201062e) (w 0x33fc45c80ad0b32 0x1ce438282650562 0x33426384cf0e3e 0xfc3ee88650f86)))) (q (q (q (w 0xb3c20c8867058a 0x2841f783f30e7e 0x335c49f8939170a 0xfe03083d50256) (w 0xfc03083f503bd 0x1f2447087ce8157 0x219c1ea80ab1566 0xfd4091860b08d2)) (q (w 0x28b201fc03f00c2 0x13f437b806182ea 0x24fc02084690157 0xa1a05ac1050246) (w 0x13f403084bd0dee 0xf3a0bac03f020a 0x1ba455d836f029e 0x314c327419b89da))) (q (q (w 0x15405641b58532 0x2b7c3f78d0d03a3 0x1cec113819d036a 0x6d6263869f0d12) (w 0xe6c1ab84210da5 0xc542cc8595104a 0xedc45c81b5062e 0x2194263871f00b6)) (q (w 0x2d408b80cd0336 0x2b20cdc2c50562 0x44454a80eb1242 0x1c140cd87c30bde) (w 0xfc26684cf0582 0xac40958b851272 0xa2a075c175058a 0x2d42368463006a))))) (q (q (q (q (w 0x2aa075c0eb007e 0x335c3ba80350836 0xfc08280b501d6 0x8c13780ee8157) (w 0x335a00cc03b0032 0x9c66740b585c6 0x13f45668ad9113a 0x5d602880ac81d7)) (q (w 0xc40368201168a 0x261c0758d6d007a 0x32bc05640eb899a 0x265c56c862506de) (w 0x2740758ca512ee 0xd8c36786e90a4a 0x2fcc4cd84ed0676 0x12743908337065e))) (q (q (w 0x41423484fd0c12 0x2d4055803f0256 0x66e16980eb8a16 0x16dc0dac6210d69) (w 0x8cc2a2859f0b72 0xcec19e87170222 0x14042bb8579154a 0x133c382853f1152)) (q (w 0x14041ba855d0a26 0x116c19686de83bf 0xf7441285dd0846 0x164c432831907b2) (w 0x2b342ba8a8d0802 0x28429f81df14fa 0x1c7c1588b850a16 0x1cac38984c70e72)))) (q (q (q (w 0x24e43c082c509a2 0x4ac05580b501d6 0x9c3f980688143 0x2b46b083b5060e) (w 0x194c2ae81a30aea 0x41453e850106ea 0xec3c08b851272 0x2b320efc611127e)) (q (w 0xb3c24681df0afa 0x1c4c0cd80a108da 0x3ac30882c509a2 0x2ac01f812b0a16) (w 0x25341da40a1816a 0x80456f40eb870e 0x2fc2f782e1152a 0x1ffc1b587c305da))) (q (q (w 0x3ac53e837513f2 0x13b43748105059e 0x3ae49f80310562 0x8c0a8803905f5) (w 0x1b4032826b031e 0x112c1a683630176 0x41433a840501d6 0x2e1449c8015007e)) (q (w 0x2d401887810256 0x24fc0508d0b0156 0xf436c80ac8073 0x1b403282010fe6) (w 0x3ae01880870152 0x194008830905a5 0x3ac07780f70046 0xc401c809d0222))))))))) (q (q (q (q (q (q (q (q (w 0xfc082893f058a 0x28409580151a16 0x5456480ab016a 0x41405580b50142) (w 0x1a201cc03f0256 0x36c12b81190046 0x3ac08840a18062 0xbea055c105013a)) (q (w 0xc403680650046 0x3bc055844a816b 0xb140a78023069a 0x2d4009803108de) (w 0x24fc66b86110c0e 0x41401f80390c16 0x7fc10f80a08157 0x1c5c22581730152))) (q (q (w 0xbec5198029069a 0x4400980ab00d2 0x335c237812b016a 0x24fc30880310c0e) (w 0x41401f80390c16 0x10d405785508157 0x2b0c14584cb0022 0x2ac5908059006a)) (q (w 0x11bc49f86110256 0x41401f860b19ae 0x12f201cc0390c0e 0x545178071050e) (w 0xfc095810509fa 0x294a02cc03910ce 0x1c5c15d826706c2 0x12341694071813a)))) (q (q (q (w 0x219c00a8a2f0157 0x16430880390256 0xaec3e38266815f 0xc2405040eb813a) (w 0x22405b80db04d2 0x2745af8449082e 0x184401f812b020a 0x2860578059127e)) (q (w 0x36c05f82ed0e9d 0x17f4079417381de 0x2d40138023076a 0xa2c22480a900ca) (w 0xfc0828089082e 0x16449f86110062 0xe40958a2f015e 0x414050811102e6))) (q (q (w 0x184401889390256 0x2860578059127e 0xed205aca710161 0x2dc05a828b0b06) (w 0xc240a8827104d2 0x2514008801303aa 0x8c014806500d2 0x414077851701b6)) (q (w 0xc401c812b007e 0x2bc02c893f0c22 0xf7c4b240b58142 0x2b44a28a7d0566) (w 0x1fcc01e8027004a 0x2a403680650402 0x2e1449c803f020a 0xe443387810256))))) (q (q (q (q (w 0x21c050893f0062 0x28602c8611016a 0x44036818f0175 0x77460d806880db) (w 0x1b418481510232 0x28422583490516 0xc401c803f020a 0x22404380af127e)) (q (w 0xe602c8611016a 0x54414581d91ac1 0x19403480110026 0x22401c8a890046) (w 0xc405780b5010e 0x41402c8611127e 0x8c0594039807e 0x18440828a8901ee))) (q (q (w 0x11b401f80ab127e 0x11a449f86110062 0x2ac308406d8072 0x15f45128a7c8143) (w 0xed417082fb0aea 0x41426887130142 0x24fc30880311272 0x1440118781015a)) (q (w 0x2e1401f814f004e 0x118c236828b0256 0x28601c8469127e 0x19400883090c19) (w 0x24fc018806d0142 0xe4234846f0c22 0x6201cc03f020a 0x106c22f84650dea)))) (q (q (q (w 0x335c3ba812300b2 0x66082803f0072 0x4c43d80271ad9 0x35c029891b08ee) (w 0x24fc3088cd7020a 0x5407940398032 0x41406984d50062 0xc14169403f8032)) (q (w 0x24fc01c803f00b3 0x31ca01fc0190c22 0x3b400a8301071a 0xfc04489a3078e) (w 0xe466b8105037a 0x1844018801901a6 0x164544403f927e 0x53c050c01500db))) (q (q (w 0xc40698039005e 0xbe3088019127e 0x21e04382fd01d9 0x1c3c044873f0141) (w 0x444f08065031e 0xe40d8802502a2 0x34c49f8031010e 0x41400c8cd70c22)) (q (w 0x1cfc044870e8143 0x1940318391031e 0xd1414540638022 0x5404480790153) (w 0xc0407980ed006e 0xbc013806302a2 0xc401f80870142 0x64082803901a6)))))) (q (q (q (q (q (w 0xbe49f861119ae 0x184400c83011451 0xe61748018806f 0xe430880590031) (w 0xe600c861101a6 0xb4c1628c6f145d 0x370c08886d702b6 0x335c00c810506ca)) (q (w 0xbe017893f0c22 0xbc14583a900d9 0x8040c7870f0112 0x944f080ad00ca) (w 0xe40ce81b7005a 0x34c04381510022 0x184466b8019020a 0x24fc0188037127e))) (q (q (w 0x10bc2e040118c22 0x822017c4fd01de 0x1bdc25884bf00c2 0x2242e0402f805e) (w 0x2c0a01bc25709fa 0x1840328015004a 0xdc27b86f70026 0xbc2618449013a)) (q (w 0x6408280d30062 0x25743b9801108d2 0x22ec3e884fb0226 0x182400840198022) (w 0x3043a240118032 0x83436184cc8033 0x112c2d8844c805f 0x23944f481408063)))) (q (q (q (w 0x16a201bc4c70de2 0x1b3c250813f0282 0xf7c2768455186a 0x21dc3f0884d0e8a) (w 0x12c3a340398022 0x1660478a50807f 0x1c7c2ea857b0b25 0x13942288455098e)) (q (w 0x29dc291850280c3 0x1294250869700fa 0x188435886870e02 0x2ce414040638286) (w 0x17740c080630456 0x1ce443b87e100c2 0xb04268872b098e 0x114422a844f099a))) (q (q (w 0x16442ee4061838e 0x1942dc84da80cb 0x22ac56d8061186a 0x9dc43b87e108a2) (w 0x174c26387390d3e 0x19606585a880c3 0x26004800b0bed 0x19ba036c1ab0159)) (q (w 0x2f74056407981b2 0x21e57a80ac80fb 0xc7a050c2f10d59 0x258c4c040ab85e2) (w 0x2ce27c80ac815f 0x2b205ac4790159 0x104c2e140b78972 0x3065cd80ac8177))))) (q (q (q (q (w 0x2152065c61d0cc5 0xc4c0be40d791a6 0xa8c065816281db 0xb041198c8b050a) (w 0x241c62540ef899a 0x1f3c54a87f681ef 0x4463a2884a820b 0x7ba089c3e70bbd)) (q (w 0x2342091c137026a 0x1d4440b412b839e 0x18aa0a7c811101a 0x8bc09541638b7e) (w 0x23c00f412b82da 0x23c01e812a82e7 0x189c2d480ff02fb 0x274529418189da))) (q (q (w 0x200c5498140831f 0x25844f48823105a 0x62c1ed414189da 0x205c44883250337) (w 0x50441041ab90fe 0x6c6073860e8283 0x203440986b306ea 0x8dc157809a83bf)) (q (w 0x1074001840c83eb 0x27e4275800381ce 0x1b9c110420986ea 0x5e43de421f91ca) (w 0x1a3c53b809905e2 0x35d44728221048e 0x20744f58851100e 0x133416088470fb2)))) (q (q (q (w 0x63e0c78d98845f 0x1bc31c82f118d1 0x19f2037c60f0c3a 0x1d7a11dc23b0f12) (w 0x2294190425380ae 0x94a12bc16d0d52 0x4fc0c042538696 0x348461a86cf015a)) (q (w 0x20841ef874509da 0x208c3eb881d105a 0x3340c04265903e 0x9a644b80ac84cf) (w 0x290a133c0cd04ce 0x63c0bec8ef02fa 0x214469080ad02da 0x9ae33d80cd04ce))) (q (q (w 0x9ac42288e70ec9 0x6ec4db426b819a 0x1434028c05104df 0x334134827181ee) (w 0x68c1bc80e684d3 0x1ab404d86bf050f 0xab417889870c32 0x1c4402482af0552)) (q (w 0x34743a588e5099a 0x9c4056820d005e 0x9a442387d910a2 0x9a606682770a3e) (w 0xa8e44b81810159 0x3341358269108a 0x2740b68a5284d3 0x1d146908be5015a))))))) (q (q (q (q (q (q (w 0x210c430885507be 0x13d2132c26504d2 0x50456d84c50456 0x1b0441084510d1e) (w 0x2f0c40e882d1006 0x1862134c8230fae 0xbbc10b826b8316 0x1fb447282ab85e2)) (q (w 0x1f9440b82330d12 0xc92159c0cd10fe 0x36a01bc03708aa 0x4a42248417085e) (w 0x17545a38a6881b7 0x185c2bd8a8d0a22 0xcec202877b1146 0x23c109844b0892))) (q (q (w 0x1b3c38f872b0096 0x113c22a84511282 0x134411088e5186a 0xf7c3a284ed098e) (w 0xc0c09342c58566 0x123406d87610432 0x113c22a808f145e 0x1e0c1768bcf10a6)) (q (w 0x8b412387f70922 0x21444038d750466 0x33416288470fb2 0x1ef2093c26504d2) (w 0xb16347822d842e 0x124417880990442 0x21944378233048e 0x49c405864f0fba)))) (q (q (q (w 0x49e1328269019a 0x127404782ed01b5 0x131456d892b0ec6 0x86461a844f17ca) (w 0x1d1411982a10d52 0x2024266868f07be 0x210c40f886110aa 0x20ba093c265024e)) (q (w 0x9a609382658c12 0x99c169c60910a5 0xb12134c12704d2 0xbc440c87e71106) (w 0xb143a78818858b 0xacc110804b0c12 0x49c1348265019a 0x218a134c12705a6))) (q (q (w 0x49c13482c58c12 0x8641f483b0824f 0x26ac5d8800484d3 0x11d401e80430efe) (w 0x189c31e87d71046 0x1626686a909da 0xbc05680550255 0x208c002808f01f6)) (q (w 0x131c134875d0fae 0x1b9c07f4005905a 0x13b431380050b52 0xc6c66e40059042) (w 0x2b414c816d1a26 0x208c3ae881b0526 0x15ac4db42e18fae 0x3dc02a850d05c7))))) (q (q (q (q (w 0x17c4dc42f593be 0xf44d58609025a 0xbd4056802f1a3a 0x1334354898105c2) (w 0x49c00287d71046 0x17e01e8a42800b 0x1432170c6e711c9 0xbd607b805504de)) (q (w 0x49a17dc8790fed 0xa32181c005043e 0x35ec42e828d8832 0xf9c0d183d1079e) (w 0xab435689c107aa 0x34741068d21007a 0xbbc17a80ad005e 0x9a44c0876305e2))) (q (q (w 0x133426386a9130e 0x1413b81270a3e 0x215443088570fb6 0xc0c16240058606) (w 0x1fdc4104005800a 0x87c17ac82d0d82 0x140938867089e 0xc1e43c82f48607)) (q (w 0x215440482a105f5 0x14093830310c2 0x219c1a582bc85f7 0xa4c29b875c857b) (w 0x1b0426f8303815a 0x1417d81f11006 0xf40904309824e 0x49c18482210243)))) (q (q (q (w 0x14dc3b1430985f6 0xa8426f80ad0526 0xbec18488611012 0x160088127000a) (w 0x166201bc03711c9 0x1ad2093c3df0416 0x141c671420b95da 0x2144133882c85f7)) (q (w 0x30d4367813e8613 0xf7c15184ed0e8a 0x99c41187d71042 0x1abc1438788862b) (w 0xab4178814319be 0x34743a5820d0552 0x133438880ad130e 0x27ac42282210302))) (q (q (w 0xc5442387d9103a 0xa1e13b851f0612 0x2b404e830b0ec5 0x1d146908be51522) (w 0x21545f188611086 0x94427a4287850e 0x1a3c56d84c508a2 0x1f5c41187450282)) (q (w 0x1b044108803105a 0x1f940b981aa8613 0x77c4fc80388357 0x7c2248985080a) (w 0x113c21081ab1526 0x3343a287111692 0x239404782210096 0x13b437484c70de2)))))) (q (q (q (q (q (w 0x2b6c1558b308073 0x1f74432864f1016 0x239426887130072 0xe600282870612) (w 0xa4c00380971009 0x20743ec822111ca 0xe440380671aea 0xcec2e54039850e)) (q (w 0x23c179844b1a92 0x1b3c227845508a2 0x1d1461a83ed15b6 0x6ae150881f09da) (w 0x218442a880917c6 0xe614380391086 0xb4c15180cd04c9 0x77e01c82c50072))) (q (q (w 0x131431580990195 0x84c10b80e70c36 0x1a3c16184df06ea 0x20b440186c11052) (w 0x133416086a91046 0x32e2688713130a 0x12c10486091125 0x261406580cd0442)) (q (w 0x134438984ed0dd2 0x82616280388197 0x77c10480cb05a5 0x1428f803902e2) (w 0x32e27488668073 0xf4047812b13fd 0x20545bb81b08257 0x1241f283e7093e)))) (q (q (q (w 0x2b40178d211562 0x20b4410887905f6 0x15541db88230fae 0x5c40b988e482e3) (w 0x14140e1855e82e3 0x260432b86210b16 0x1c4c35986b504b2 0xf9c24f86a90e72)) (q (w 0x134415482ad07ca 0x177c55884cd098e 0x208443c88290fee 0x147c41187d7105a) (w 0x83417088348363 0x5c40d88253015a 0x9940b8c039000a 0x144428985948363))) (q (q (w 0x834090883483bf 0x6c40668181015a 0x35ea090c03902e2 0xf9c1e883cf051a) (w 0xbc401e83d507ca 0x20d469082a9055a 0x2b468e874b041a 0x32120b8c86105f6)) (q (w 0x7f414c87f30482 0x1ab20c0c05504ae 0x347410681b18346 0xbc41778181015a) (w 0x9a44c0876f0ec6 0x133426386a9130e 0x1428f817110ba 0x215c3ed803904ee))))) (q (q (q (q (w 0x160908861103e 0x48400282c510a9 0x137c1818306800b 0xe441688030d82) (w 0x87c01c4121800a 0x15428e41218242 0xa4c056808f0ec6 0x202415084df07da)) (q (w 0x14090881f10c2 0x2162002c0110072 0xa8c02283e115d6 0x1b3c40e88210eba) (w 0x1a3c40c403989da 0x15630e866a808b 0x27943154121834e 0x2b20b8c6630dfe))) (q (q (w 0xe4690805180a2 0x207441083df105a 0x5c403b840a8073 0x18c12885a10502) (w 0x85c2bd8a8d0baa 0x1c7c160872b0426 0x1a3c56d845508a2 0x131c26684d1186a)) (q (w 0x1f5c41184df05ea 0x200c41083df105a 0x11ec28f80390d82 0xe640e8555000a) (w 0x13405682e301ed 0x1c7c0934063807a 0x147c17884c702e3 0x30c59d41818fca)))) (q (q (q (w 0x10841cf857b0c86 0x16645a480e306b6 0x1a9c34689d312c2 0x260436d869f0d4a) (w 0x21fc2aa847b0302 0x9c43b840e387be 0x38c1068219015a 0x60625d8b2a81c7)) (q (w 0x3dc0b681f70931 0x2b424e80bf0402 0x348461a82a31282 0x1407183df0e8a) (w 0xbbc56d40e38072 0x18a439580ed1a0e 0x13441068213042e 0x205c11987ed099a))) (q (q (w 0x18da0fbc87f0fca 0x10c435c882b0faa 0x96c2e5804b0686 0x2b6c05282ef0c86) (w 0x2a3428885d90baa 0x1b3c10982170af6 0x250424e869f0e3e 0x131c276845508a2)) (q (w 0xf7c3a28d21186a 0x11ec28f80e303ee 0x38e01c80050aaa 0x2c2c0a5c14b02fd) (w 0x63c3fb829919ba 0x2d1a0bfc85102da 0x1ad42d480770b6e 0x186431087910c1e)))))))) (q (q (q (q (q (q (w 0xf9c02482f10e56 0x134415482ad07ca 0x3474690802f0e96 0x146c0c087a2831f) (w 0x11c20c0c2330d1a 0x1a0c39585a3080a 0x195c32d85030c56 0xbbc5e786190976)) (q (w 0xc841618213042e 0x35d411981810d3e 0x63c056817f100e 0x38c42387d910a2) (w 0xe400285550a3e 0x5fe1ef8d2081c7 0x2b2071c0e30c19 0x13fc017818181ee))) (q (q (w 0x101424c85a300c6 0x21c43d388750976 0xa8c17980bf0596 0x1a7c43287dd1302) (w 0x85c0b14063898e 0x1fb40fec2f105de 0x193c11984df0586 0xb0439580631016)) (q (w 0x131c26684d10d3e 0x1f74432886f108a 0x1428f803901c6 0x10cc23f869c8073) (w 0x183400285071502 0x12c3de40398072 0x1fb423a8213042e 0x1a7c055817080c7)))) (q (q (q (w 0x17e1ea805e8157 0xe6002801d0071 0x12bc41740e383e2 0x126405f82a282e3) (w 0x8520b8c81d02e2 0x30c4ae808f055e 0x8944dc87170896 0x12c4257811b0692)) (q (w 0x1d32104c0050dca 0xa401189b9136e 0x82424c86091656 0x1401c80e302e2) (w 0x20b2071c005071e 0xe20b8c85103ee 0x23c2d441f784ca 0xd24112844b0186))) (q (q (w 0x1437284b10236 0x30c12388188413 0x1459582251372 0xe40fb82090c12) (w 0x147c2aa80e302e2 0x34611a80d082e3 0x5c428380e30e51 0xe601c82bd000a)) (q (w 0x38e064804b01dd 0x208201cc0110071 0x1e9a077c81d0bd2 0x5c615180c31692) (w 0x1e8c5df8bcf01c1 0x5c442387d9108a 0x127407784c70de2 0x30c511881882e3))))) (q (q (q (q (w 0x133456d86291a36 0x1e720fbc3391372 0x185c3d887a301c6 0x33f42d4847511ba) (w 0x112c222808f080a 0x133c39684ed0c4e 0x38c1a481f681c7 0x1bc42ed80fd089e)) (q (w 0x5c407784c70d3e 0x3f624e80050a3e 0x1bc44298b4910e1 0x1407e84bb098e) (w 0x12ec43840fd893a 0x1407e8611022e 0x125c153834681fb 0x110c52940d581aa))) (q (q (w 0xb601689b6822f 0x205c3d882330a35 0xb0c40c4171905a 0x122c09582d683ef) (w 0x1a7c45a868d13fa 0x20b406182f31302 0x2ac46d81ea8257 0x21bc4ff804d041a)) (q (w 0x2b43f28851105a 0x20740bf88208413 0x134106883482ff 0x211c3ec818e842b) (w 0x2b74017418f842a 0x63c10fc7dd10ca 0x3dc056820902fe 0x5fe01c850d0a3e)))) (q (q (q (w 0x356225834901a9 0x5c4031844f011e 0x21444168817192a 0x1334314887f0fca) (w 0x129417b8b7a8413 0x4a44b789568483 0x1d7417682410f3e 0x32a4134868f0586)) (q (w 0x208440180ef1526 0x11ec41187d7103a 0x90626386f10d3e 0xf424c80291a19) (w 0xcec45183c306de 0x13b4367851f01c6 0xa63a2844f07be 0x38e1cf8b5b0b95))) (q (q (w 0x91e28885131519 0x11ec01480dd0c85 0x1d143788b490842 0x38c263871f048e) (w 0x2a4c5a483df0762 0x1c7c378850d000a 0xe427686cf098e 0xc8411981fc8053)) (q (w 0x35d4403806719de 0x1a7c01488470fb2 0x147c2678623098e 0x38e0fe82c28053) (w 0x193c26f868f0466 0xa43ee88651016 0x1a7c31182090482 0x147c0bf84c7099e)))))) (w 0xa600880fd000a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,163352485807477868378934013755221728239630),(1,2312424979169722398095233664671750),(2,1117019715812147231),(4,517972787932028935),(8,33),(10,121510666289266),(11,1121499123834839191),(12,100950840397936798575362062),(14,1794255),(15,129208119640178),(20,74961924220788641356472351),(22,1040443126635159694),(23,3689560502618242146318),(24,113812742258830),(25,1288112508703596558),(26,114363102503057),(27,20106601917395091343323788918999220255),(28,1117021915707818015),(31,123615579906890551015989263),(32,10470162465),(33,127007485796494),(34,1135007169776058400),(40,1058472918307184686),(41,120960977158258),(42,164379270201350),(44,120411019690007),(46,119309226369078),(47,63171650280566999824457754),(48,4746383463504526401792493467656224),(49,247611886318976961277103169558),(50,409845160357314579),(51,9150512902143968927776),(54,102815948431406),(55,6490670684883363956996053819072518),(56,9187451428493732290675),(60,1139531114798833832),(61,247616118444883924500303011846),(62,842268248410013742),(63,710602367484690443780088840211),(64,120408737988662),(65,123623216746345976574459929),(66,38091735754146744303198525659517859394725582487558),(67,1058448728111824942),(69,139100435513398),(73,1338183563734858702712592429880664814919082009),(77,1992401495543645356038),(80,3367551376800415157656411500290138221190660130),(81,1282428977981034861928598644399261375155879942),(82,1441184320109928477),(83,102816619053134),(84,116562125750471),(85,8356649893145104130272396304465952),(86,1425454),(87,1589897674336206880),(88,118761551609970),(89,11806758473766678151200),(90,1058448727105191982),(91,1058472918575366190),(92,7416487435122425118868),(93,1121520566727778418),(94,75263159303789047847223432),(96,11806974655894640771104),(99,1288047087694594070),(101,136354945843407),(103,7505377983706775189520537713655858),(104,156544844201038249854373295587863847723023),(106,8523386674382854398102),(107,8265123232001669980187),(109,36558191984225705916709225670280093811),(111,1288047087694561294),(112,2028481148540296019733353320390682),(113,29233489526837445885728162901104313353148679077920),(115,409868250168680467),(116,127243907139973097386860582),(117,9187518998980817264755),(118,6368961373795883984928796530057262),(119,8265069188805873319968),(120,1008919578443186230),(123,74961924229784845294100595),(124,7342497225312352008643822783447046),(127,1288047087694594062),(128,115462211420313),(129,542281209391555010140188172302),(130,9150404769024338821150),(131,4125801216374089959042716460785138797541392418),(132,824254950284402785),(133,130872971697813208642543630),(134,91283197593862222844780561),(135,138551015956594),(136,8486430071511235362848),(137,53332220125216),(138,129208052473971),(139,7785422317698141175923),(140,1135011022429913265),(141,123709890978009),(142,16711630906),(143,2213875027614258954266),(144,32038231518424479794610182),(145,166029410197518),(146,127006882013353),(147,68462706006793751885177676274103238688),(149,5030617007466328918872530555756573),(151,1360130521329647633),(152,842273745968218226),(157,199018853261347),(158,12322888955435275247623),(159,454633859523945114543345161980447652306971),(160,337597330142431757359596737468186002448407),(161,14905419600110310195234),(163,6714970653592272502815),(164,202317388062737),(165,1058445429979807910),(166,138553565061175),(167,614087779435304764047528214560),(168,12081004712),(170,108208159072964589980016710),(171,138554237534395),(174,31133529438104465258635282),(176,10846928735012546469894),(177,421967084667289578646179748031015021772834),(178,18136064266755552825303066),(183,1116992766300389406),(184,777501304935043455967577399327),(185,129208119345175),(186,9731956782),(187,74961887160650264221007992),(189,118761148956823),(190,4685689757391997989963503994396698),(192,74961924229784845293609006),(194,14698561629),(195,1117005969499742240),(196,30225064149929771279728646),(197,1751930493898842135),(198,127007821758663),(199,510067870434808034346773250079),(200,116562327077014),(201,1116995523670302840),(202,1121499123901980838),(203,76170591763471540606828700),(204,1002817873374779577945752330262),(205,145657470359732989718601013915608349401111),(210,2140029502325308669958),(211,1342130966160048171),(212,1342130966965354539),(213,36225235712936046026289542536762753055),(214,113811266068653),(216,3367558182780851589346452151154772564425146402),(218,247613398103517349159771635746),(220,66196436693304503045455903),(226,4243233078741328805926),(228,123708346933398),(229,1139513521673158810),(231,833264898855452814),(232,113809185431598),(233,1058470170803470504),(237,1841990941372784663),(239,24696889392),(244,6789226074074258546785),(248,16644841592),(250,2454456306084646770123447126384646),(251,11807051214343889190944),(252,792729752825872427),(253,188591442939127396983696156356798960403760381107994738),(258,129758144454831),(259,1116993323035729950),(261,247613398103517354108580667426),(263,983070),(264,79168595558430),(266,355816809309667359),(271,8265069139324829958175),(272,409860003831472142),(273,127008694296690),(274,1277980),(276,3579064710501329395744),(278,16616546745666279146001329055661678598),(279,41210489944713506075491999704972263455),(280,74961555222847426533965938),(284,17531416866987304116436998),(285,2312328408058450683973249662074895),(286,4206118886174890352646),(287,954876934013198478),(289,102816485367922),(290,102816619585650),(291,202316918300751),(292,100067639189619),(293,583966414772609378673503750622413647503383),(297,127007486042287),(301,436892599731879950),(303,560846487607654415443412557146536387297312),(304,179772432990214),(305,623954121923183110449932058683),(307,69822218000946813294870559),(308,1855549573439946769),(309,247604632505755320172889235479),(310,9298276030114432434290),(311,1058472918307430542),(313,6751778579393078878234),(314,75264635128894884081279129),(324,139102919499930),(325,14228750536),(327,13873068562593222656030),(329,3758350353),(338,1139537714016354418),(341,247606446152788703692288417815),(344,136354475212833),(345,5030488228151931893005810797903903),(347,119860056211571),(350,129208120254671),(351,104575441073425443669098511),(352,3547447),(353,1441218405239021600),(358,792372901218956279758641651726),(359,14564294809),(360,71952335094390630085134960507564015639),(361,15101182030),(364,34458075586179676921987095),(365,69823841746828046554751146),(378,74961665795221622866001952),(383,1139535512979595432),(390,58830449360938),(391,53330005327897),(397,12148154512),(401,12986944727638216384544),(403,127008425763018),(404,1035948325114331290),(406,1769969634775760968),(410,1585320401323032608),(412,139103053766856),(416,1468216364308684806),(428,1360143716006092842),(431,127008157278374),(436,824257699667894444),(437,1558295504352788506),(438,1135030263950303325),(444,1486246156383649867),(445,1486246157188956235),(446,1040451924406165709),(458,1630361895557537869),(462,136351656902713),(471,1053962164874338334),(472,15200662105623265411104),(480,1504246261309063182),(481,1504246261309030414),(484,1135011021960126620),(486,139100703948858),(493,960673812940915499691307376719),(502,2176968032515577339926),(511,123159329751184),(512,1657391190574424112),(522,14698569842),(523,119860996235379),(527,112443752355270242096021554),(530,15100985398),(531,1035928527730122784),(534,8671005645374336917646),(536,32040223802814887383883816),(539,16711885004),(540,113813212414094),(547,2213825479221526577166),(558,36271464338120168576712728),(563,12415533088),(570,17594266599438),(571,121510733349021),(574,297137347494716228791800496162),(575,139103389261938),(578,14508844000472858901004302),(579,2066251526631850164238),(580,1585320401054203921),(586,990912328639266987),(594,15052993577442286829597),(595,1139534964230520946),(602,2028481147634191950832189986496518),(610,30790016974870),(611,413),(614,432),(615,420),(616,416),(617,136354878382177),(619,284756435760206032662715162653),(620,9150593919656718098464),(621,247617327702780955207162798114),(623,66524144853024),(627,9334489394444507545630),(630,428),(631,424),(632,100957333674368742474727496),(633,932353985658077230),(634,2028481148238950130156719084806178),(641,194620672491619),(643,129208120270962),(644,15705358563),(645,15436898419),(646,15705333875),(652,1040451374582775923),(654,127007485771918),(656,503678055741790088286143465109240276279323),(658,1035947774888296563),(669,1040455772025577647),(674,13208413748962376736809),(675,139102516559986),(681,8043708210992822616093),(683,96768433111086),(685,7464226347673656477517067024203848),(690,32438948806682),(691,1139531116342476954),(692,1040455772629311603),(695,17780452830676257372643791779796344850),(703,118761551216754),(704,1058458625931321514),(706,138554371817644),(708,138554371571884),(717,5111781309110353287455068074131570),(718,1017928976990388338),(723,134705409581170),(724,17594266632214),(725,124808731189362),(726,134155586912370),(727,134155586650226),(734,113652751966364216383176756),(736,123709286916241),(738,136905640812658),(739,139104664330354),(742,136355885244595),(744,842273747646120104),(749,792356586808438597562869219360),(751,53332220182560),(752,936862535235256395),(753,264949393471234821048244518918),(754,247724369865023502),(755,13429720619805338624043),(756,53332488609824),(759,126456119107681),(762,6899906535768945041562),(763,517972787932479526),(764,1121522763334623347),(768,15503843483),(770,3579082725449796026397),(775,213857293451270),(776,15033663521),(777,216056316706822),(778,129207784661167),(780,14315123789751604543522),(782,222653386473478),(783,224852409729030),(784,15089887040847405711394),(785,3449143),(786,138554237534383),(787,3514655),(788,3547451),(790,9150593983438795227161),(792,8043618185727237685262),(795,14499591230488700059682),(797,269902968788146322503121567778),(799,8523238036351483216022),(800,120406859235442),(801,30226576990133590396829724),(807,1117015865104793657),(808,3547423),(809,109412029908202684592807978),(810,14794739135668052885538),(812,3187015),(814,1058448728716075162),(815,3186987),(819,3219787),(820,1135033558055452728),(825,9335038906177552965786),(826,126457931743382),(827,124259512238194),(828,1013430327245922507),(829,123159127916625),(832,3383607),(835,1824012830304206920),(837,124259512262770),(839,66524144861216),(840,481918149437308975),(841,120409074057391),(842,1058470169864003759),(843,247606446115881701997610811420),(846,8523382169133691535474),(852,3547457),(853,1630361895557636173),(857,1747451636638908488),(858,1837523629186318408),(859,129757607059571),(861,1035941726299537454),(863,3187019),(864,1116994974383554617),(865,1072086298937728802744458010638),(866,100063678767134),(867,4026925088),(870,3481935),(871,3514703),(876,463901001410535438),(878,139100771704989),(884,3514715),(885,14942272545964605792262),(887,14497234967),(889,3288653839),(892,103366643802269),(897,986407079543119986),(898,3449191),(904,436899196801646618),(905,3416427),(906,3481963),(907,118760544854169),(908,18438295717155610491609113),(913,103915594293390),(914,103916399558813),(916,1017933924792713330),(917,3416435),(918,3449203),(920,120906233092572646318964786),(923,124259109585010),(926,1058460275534569670),(927,116562259992721),(928,15503851727),(930,53332220174368),(931,15089702383366206349318),(932,252227419736555537),(933,4026916896),(935,517946946456313882),(936,36574212364917082023460896),(938,69823804848835749483831410),(940,129207382007922),(948,129207784661199),(950,411077715827796721407849408258558233034758),(957,481935193277063238),(962,1139513522344288370),(963,10201333784),(964,14942074387581001416719),(965,8486340044054076768371),(968,14351832620417824284678),(973,8523350638987691802726),(976,15052993577442018426905),(990,16616546745664767841152858179516882950),(998,102816149545006),(1009,1012721392360838498943123038222),(1012,8486322008206566809616),(1013,65289816507440175504367752),(1014,247611886318976968973818789919),(1016,14508844018487257410519054),(1017,98967926202513),(1018,113648177664786774172270688),(1019,544988887131815968),(1020,262473513724754998369123106850),(1021,57128644878783260614418486),(1022,13651108582383788711955),(1026,23575750736072334194630662),(1031,30226724537062931430776866),(1034,14315123814493904920648),(1042,66527366414392),(1048,123314123386406114666217497),(1050,2176931999320511864846),(1054,1013393482733314071),(1071,1139534415481421978),(1075,15503917263),(1078,1040455772629549103),(1082,1139531116342124698),(1084,15503843417),(1086,53332421509149),(1088,136904701501644),(1092,573055446647536724749984978595671617896482),(1095,9150517408498885935224),(1098,17594266632206),(1099,355810211233259546),(1101,120411020378226),(1102,1135036313881903276),(1103,9298086780513523327002),(1104,1135043460572840025),(1108,196819561537571),(1109,96723216208173269390852128),(1110,113813011112078),(1111,842273197621723251),(1112,1360112928807968785),(1114,3383583),(1116,1117019166458323040),(1118,1135043460707606642),(1120,10551947470165694996502),(1121,86447346669393527331102742),(1122,1058459725644046478),(1123,1058459725644292241),(1127,166029410222094),(1133,3383599),(1135,1585320401054597151),(1136,66527366348848),(1137,104581381609640746623402010),(1138,409860003831472150),(1140,10551893420373096783894),(1142,103366643802266),(1144,927841585306673206),(1146,202317388120111),(1148,113811198918822),(1149,1116976276981882910),(1151,3481959),(1152,96768432914478),(1153,8671010159969080557682),(1156,1117019716349190259),(1157,120960977551474),(1164,1058448728514674830),(1165,120410080493682),(1166,11142297321521979711530),(1169,129206509420719),(1170,846779546565165170),(1171,175925618925600),(1176,10551947470165694996494),(1178,16711598134),(1180,123157785034785),(1182,1008925625757204537),(1183,15033565217),(1184,544984488548368416),(1188,1396182408629731366),(1191,127007486197905),(1192,10552181678238582693913),(1197,1044962122311065775),(1198,15100739608),(1205,127005875372078),(1206,842273746773524594),(1208,138554371711148),(1211,1843230),(1212,3481903),(1214,8043600154838469697559),(1219,3547439),(1220,12322906976431257542726),(1225,517946396431958042),(1227,104581381609640746624172124),(1228,12617998514),(1229,981903480251269235),(1230,126039814907800414474436634),(1231,8670811988390866919538),(1232,1062978718233223343),(1233,1139527814250438770),(1234,3579064710502268796942),(1236,114363102470286),(1238,14832607381),(1239,13960339654),(1241,127008761307302),(1242,1044962120432017583),(1243,1040432130981970062),(1244,138550948626493),(1245,1116992767172804638),(1246,1612355193964904486),(1249,1053905541636317214),(1251,8634112177563386011744),(1253,1666447868322136114),(1255,12322785372643577421855),(1256,113812004274351),(1258,113256207884318),(1259,136904366006386),(1260,138554371612844),(1261,123159598211216),(1262,120410080493651),(1265,8486484158686758821927),(1267,102816753819802),(1268,12986944727088460570656),(1269,981897980947316763),(1276,104576031409769848825667615),(1277,136349642858551),(1279,9150639005139001606187),(1281,15772434587),(1283,15772434575),(1284,7464540823129261119710281981100076),(1286,166029410254886),(1289,11031603344631304355874),(1293,8265136754352538648718),(1295,63779392602162),(1296,96218677321870),(1297,11585073225236054728730),(1299,14508844018487257410486286),(1301,118761148981398),(1310,120410617782426),(1316,486447589735653418),(1317,1121516167875862643),(1318,842273747041992818),(1320,120411019985010),(1325,1121520564580032626),(1327,100617193595030),(1328,124807925784691),(1330,1135035763588194379),(1334,14765744338),(1335,76171477238698530483658866),(1337,134155586986098),(1338,130872972157180921396854798),(1339,11437499272096421175334),(1341,127007687565462),(1343,14315123789751940145186),(1345,1139539913509298381),(1346,1099002566443196530),(1352,544984488548237329),(1353,12987052816778052313120),(1354,136351656124446),(1355,14698242162),(1356,29319845736435871566487583),(1357,282280554095039643588122443799),(1361,287),(1362,1612355193965133894),(1364,9150620990741095915578),(1366,1121523315976364201),(1367,1121520564311597170),(1368,53332488683552),(1370,94904624852840169098043423),(1371,128108541313191),(1374,1441184319908610073),(1376,70730425516595134570651674),(1381,369),(1385,1441182120482701337),(1386,11812429870),(1387,4026794001),(1389,4026990624),(1390,1008919572671488015),(1392,102816485294234),(1395,1139534962821079154),(1396,1139531114798727325),(1399,544757697290793403921059741836),(1400,1058449279075868826),(1401,1135043461982617789),(1403,9298217472873043673230),(1407,1666456664415027250),(1408,11878760480),(1411,1117019716349190294),(1412,481917599077490714),(1415,13578425000093626638381),(1417,136904701657289),(1419,113813011087535),(1420,103366643867762),(1422,9150638968851158327395),(1425,1378133375638200343),(1427,14765744242),(1432,3758489632),(1433,127558852821063),(1435,995408780903792754),(1438,117108257243250),(1439,24181431311140196295327761),(1444,1585320401323024416),(1446,1116992773346951200),(1449,1121523315976560841),(1450,1116993324847669278),(1454,9298217483321558515866),(1456,517946396499173398),(1458,130306826453197),(1459,3652689537967054798854),(1461,517973337956999210),(1468,112443752355270242096283730),(1469,1842027226665984034),(1470,16979820577),(1471,16979787809),(1473,70730646877534465519370282),(1475,129208120107150),(1476,16711794766),(1477,69521277926230652866912298),(1478,10805018672),(1483,1040428282691272873),(1484,13208413755560050876454),(1487,1441182670305615901),(1489,1121523865061097589),(1491,981886983817388059),(1494,13893181590),(1501,355810211233259542),(1503,927843788289327131),(1505,8265069188805604884512),(1506,4243233054552609906714),(1508,96768768688283),(1509,846779546095444138),(1511,927827290380279867),(1516,101716571013289),(1520,1135030266030686301),(1521,981897974974726225),(1525,8634112154473641828406),(1533,481918149437284378),(1534,1657391190574424111),(1535,12064621012759039246370),(1538,86441553675605619815735313),(1542,1121523315976298665),(1544,134704335896755),(1547,2039838),(1548,289712427268387664956875931682),(1551,136901480038553),(1552,792729752825061391),(1553,129208119345182),(1554,129206643695786),(1557,927841582420713487),(1562,53332488618016),(1564,8043618185727237677083),(1565,12765628834200420999194),(1568,138555109982313),(1569,129208053096635),(1570,2028374673607142817089751238328326),(1571,202317387915281),(1572,100615447625752),(1573,9150625516330956480680),(1577,101167352135833),(1581,124806650757288),(1585,111613048217770),(1586,1693419988130259000),(1587,1058449279075877039),(1592,129207314825403),(1595,842273747780321437),(1597,103366643761295),(1600,30239724142617),(1605,11437499272096421175318),(1608,409871001766641678),(1610,9150593980134220038176),(1611,8486430115490425069607),(1612,139104864895072),(1615,8265123242997524987979),(1617,8633913996085943459883),(1619,3357573164031870754841),(1621,69518842685763405895426071),(1623,12322780866295170981919),(1624,14508844000472858901004305),(1625,9150620988537844391975),(1630,175925887361056),(1631,1441184869798633497),(1633,23878056036510077672480790),(1634,1612345298024603689),(1636,12683968544),(1640,8634112156672665083962),(1641,6979977264),(1642,1950125162796302374),(1643,15033630753),(1645,747805852612901954708832616486),(1646,6863017558368784269427),(1647,411078048925814595148352666896638757109794),(1651,2069053383298060412922936460328966),(1652,129204428857489),(1655,53330340937759),(1656,1139539912234213546),(1659,1121524412870746278),(1669,1277985),(1670,11409670193),(1674,2454441465010640245104871706296354),(1675,86441553765684210439553055),(1678,3758481440),(1680,544988886594871328),(1681,1441182120080048145),(1682,247606446115877198397983440924),(1690,842269349196734606),(1696,1116992772810154000),(1712,584374197137547170308611612812),(1721,1116994424628740273),(1722,1117005969499996217),(1728,104576031436796394391986205),(1729,7018293135022669957784852675117087),(1730,108203104088588605979025455),(1731,113648177664765879021682744),(1733,10552672637127210827790),(1735,927843781712404495),(1749,1135026965347295259),(1756,129207784521915),(1764,1040455771018895529),(1776,138554237378735)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2563740 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa407ec01d0009 0x5fe25d8b268053 0x1409587b10c1a 0x4ae01c82b10052) (w 0x30c17981650149 0x162052c4c70d3e 0x214464a8063089e 0x1f9443f8029000a)) (q (w 0x4ac40b882d0562 0x127405f805280b3 0x29ec0478ab10b52 0x4ae4338415089e) (w 0xac44378059000a 0x2a5c4db40598052 0x40c01e8d8f015a 0x20841ef881d082a))) (q (q (w 0x5960028029103a 0xce4259835f0d39 0x5b420a8a6d096e 0x68c106811e83fb) (w 0x6e44268bbf179e 0x7f4056841502fe 0xa43068039000a 0x2fc320411f82ca)) (q (w 0x83451387f1011e 0x18320bfcadd0346 0x21ac0bf80ad03fa 0xe40028165023e) (w 0x37a08fc0110052 0x113c15241658132 0x47c014800505ea 0x294422787f682ff)))) (q (q (q (w 0x20415083ed011e 0xa4002817f0373 0x20ba0bfc11f00b2 0xa4002817f0372) (w 0x622014c11f00b2 0xaac56d405985de 0x193c3f6806302ff 0x1f7443288451016)) (q (w 0x4408f80291042 0x47e09a8a0c8053 0xa6002801d0051 0xfe23a803f0b51) (w 0xfc04c80970c3d 0x7f6026802e8373 0x82643f87e510a2 0x208c3eb8d8f005d))) (q (q (w 0x95e30480288483 0xb3212cc04d10a5 0x95c12c80ff041a 0x261c07b80ad0482) (w 0x13b4266869f0c4e 0x3de01c850d098e 0x12ac256811b0d39 0x3dc11180288237)) (q (w 0x3de07e8011000a 0x16a43eb80d11039 0x3745b084c508ea 0x26e40fb817081a3) (w 0x20f423480d481fb 0x226415080d1011e 0x95c07e84b1084a 0x131c266869f0c52))))) (q (q (q (q (w 0x3dc014800508f6 0x20f42348a5081a3 0x95c41740d5811e 0xa8406a83ec81fb) (w 0x95c07e84251132 0x3dc014800501a2 0x356286890881a3 0x242a07bc03901a2)) (q (w 0xa8444c40fd8cf2 0x219c08d80fc8447 0x344014800501ee 0x360c41040058022) (w 0x2152014c81f103a 0x2e2c5c140d19582 0x1e943d4803681ef 0x264c0528bcf026e))) (q (q (w 0xa42ed81711446 0x131c34f8277174e 0x133431484ed0dd2 0x13140e08d248053) (w 0x1a3c16186530a8a 0x1b044138cd10282 0x1f5c40e882d1052 0x1a7c13b881f1046)) (q (w 0x1c4c2678705098e 0xa406e800509a2 0x37611788428053 0x188434384a50645) (w 0x2b207ec2f70286 0x14843d3414183f2 0x13d20b8c0bf0186 0xb0c6c384510b72)))) (q (q (q (w 0x200c36082f50d1e 0x1a7c39c8427045f 0x20b4410881f098e 0x95e00288230fae) (w 0x156a132c4d3102d 0x2d24549845107be 0x2044403880d01e2 0x1c7c37882650bde)) (q (w 0x2142132c005098e 0x1862138c8610566 0xa1e4f58791048e 0xa1c07f8c211325) (w 0x54c09a800d02f2 0x8041f682ef05e2 0x1a3c15082c31292 0x8cc0c380ad04e2))) (q (q (w 0x1c7c34f826504ee 0x188c2768627098e 0x23c2924265899e 0x99442a88e5050f) (w 0x249c0d34265800a 0x1874307866b05a2 0x264c3a7809705e2 0x88400384d3102e)) (q (w 0x1f9443088c3019a 0x131c34f84cd10fe 0xde20d3c4ed0c4e 0x13c073862f0cce) (w 0xbc468a428d900a 0x1d2c68e8bfd05de 0x1c441348007051a 0x202461c822111ca)))))) (q (q (q (q (q (w 0x1c7c408880d0faa 0x1862146c005098e 0xa8e066879110ae 0x264c01e81e50281) (w 0x340bc82a301fe 0xbbc1788153026a 0xb0c4a4820107da 0xa34119868f0542)) (q (w 0x131c34f81a70bde 0x133c31184ed0c4e 0xa52006c3b7000a 0x26f40a986f308ce) (w 0x133c38280310676 0x85c2184141807a 0x264c26f85b90426 0x50440587f50d1e))) (q (q (w 0x21a411088e5011e 0x215406b886510de 0x131c39c8265001a 0x3612b8555000a) (w 0x1fb403180ed02fd 0x214410484d3102e 0x18a441687e510fe 0x142c4378769099a)) (q (w 0x11542ad417f8aaa 0x3bc3a2871f08a2 0x20741ef8823098e 0x209c006817f0aaa) (w 0x342858769000a 0xbbc67341a7800a 0x252410982170132 0x8cc34780630586)))) (q (q (q (w 0x212c43987df1022 0x133c31184c70d3e 0x2a4c228855a8413 0x91c1ef87451692) (w 0x136c407855a84af 0x1fdc177845108aa 0x201c6ba868f0586 0x14fc4548257108e)) (q (w 0x15540c785ef0412 0x1bc434f800d02fe 0x133c38284c70e3e 0x142c3b48005034e) (w 0x18520bfc005001a 0x3410f80ad0a16 0x3400e800502fe 0x5fe00284d2801b))) (q (q (w 0x200a0c7c2711059 0xfa014c00d0052 0x1acc35a80850316 0x85c29386ab067e) (w 0x14fc28081350426 0x8245cc894108a2 0x91c1ef87451692 0x63c549802904ca)) (q (w 0x1bc40bf818701ba 0x133c38284c70e3e 0xa600284d10e26 0x1f5c416822f103d) (w 0x131c39c869f1046 0x201469187bc81bb 0x25c5e289930342 0x205c06682210132))))) (q (q (q (q (w 0x1f9443088911186 0x189c263869f10fe 0x39c402418f89da 0xedc0f083d306de) (w 0x7d455a41a1807a 0xcec0d080ad1a3a 0x18c44728aa50012 0x20443ea880917d6)) (q (w 0x18a426787051026 0x3740c78269099a 0x131c01483b702fe 0x3fa0d3c005001a) (w 0x26404b82a3100a 0x84c10b82ef026a 0x137c16189490502 0x69c119868f0542))) (q (q (w 0x5fc06e818f04d2 0x131c34f8029076e 0x133c31184ed0c4e 0x1aca014c005001a) (w 0x1aac073860f080e 0x34464f89f9067a 0x215427686e9108a 0x34643287dd10d6)) (q (w 0x15e4177823702b9 0x13cc5fe874b156a 0x3c01e815301a2 0x2a941108b990676) (w 0x2084432886f10d2 0x271c42a80d710d6 0x1c14263871f0052 0x1c4c2668629099e)))) (q (q (q (w 0xa6002800d09a2 0x114410980fd0c85 0x1aac34782c30a8a 0x3bc4018bc31526) (w 0x20a44138cd1103a 0x1a7c41187d7105a 0x133c38284c70de2 0x12a40dc86ec81a3)) (q (w 0x2d2421080a50d56 0x214464a88170a02 0x1bc43f2888b1122 0x3c04240dd898e) (w 0x2a943558213042e 0x2a4c1ef8b4919a6 0x201c4068beb1732 0x1c4c26386f11026))) (q (q (w 0x133c382853f1152 0x18428080ce810b 0xa043fb808f089e 0x14fc04282330542) (w 0x61c06880dd0412 0x1cb4382862302fe 0x342688713099e 0x186014847b000a)) (q (w 0x221c43987df0361 0x3465ff8340810b 0x1a3c15084df01c5 0x21cc3ef88110466) (w 0x133c31184c70d3e 0xa400e806081bb 0x158c10081f880c3 0xeec1de80ad0b32))))))) (q (q (q (q (q (q (w 0x131c38f8845043e 0xf401880e3807a 0x3fc19d8153011e 0x2a945cc88b90b52) (w 0x2084437886902e2 0xa403089c710d6 0x189c382872d0e26 0x3427684cf09a2)) (q (w 0x62c53f400d800a 0x3be0ae856e8053 0x36006806110e1 0x16a407f80070c39) (w 0x1cd420f82370596 0xbbc17886210286 0x133c39684ed0c4e 0x3f60f8800c80c3))) (q (q (w 0x10042cc81cd0c75 0x14fc15482ad0626 0x5fe304800c82e3 0x249c0c7c6250159) (w 0x1c7c34f850b02e2 0x1f9c441888d098e 0x33a43b941a78aaa 0x1d2c1008219015a)) (q (w 0x1407e81a70d8e 0x4341f541a782fe 0x15dc1a88161112e 0x166436a86610f22) (w 0x188431b86190802 0x1c7c15082ad0626 0x220c2668987098e 0xbbc00788930fce)))) (q (q (q (w 0x164a086c82f05e2 0x1ad20b0c3950aee 0x31945bd842306a6 0xbbc0868b310cd2) (w 0x220c41784c70e72 0x14045528b990fce 0x133c382888d1126 0xab41098c44821b)) (q (w 0x1b1c161874b0552 0x3c0b0810d15b6 0x224c2808b99154a 0x220c3f38c41034e) (w 0x1c14389817f111a 0x133c268869f0e3e 0x342718005098e 0x4fc5a4400d81fa))) (q (q (w 0x97427a40fd87be 0x1b0434782c31b0e 0x1d4422885ef1006 0x209c41687d71046) (w 0x131c39c869f103e 0x36ac1e68005001a 0xa8c0ac8948821b 0x71c17782cb0132)) (q (w 0x1a3c15082c307da 0x131c34f80cd0fb6 0x30e209fc4cf0c46 0x218442d813f0bde) (w 0x182406b413f819a 0x146d5810d027e 0x19cc5a4881c81af 0x14c44d8289093a))))) (q (q (q (q (w 0x20b44118751089e 0x131c37883cd105e 0x34002882f104e 0x1ec425d8052821b) (w 0x4fe06180bf1132 0x105442f88750f4d 0x21c4258805282b3 0x113c38187a282c3)) (q (w 0x159c24e8ab11692 0x1bc420a805310ea 0x2fc08680c3098e 0x30c0ac800d01ae) (w 0x3406b80bf021a 0x8c401081fa82b3 0x190448d84d30252 0x22843b9841500a6))) (q (q (w 0x138c3a88269089e 0x1ecc0b08883111a 0x30c09f84c702b2 0x3400280d7021a) (w 0x2aa41e640c3817e 0x97460c40d7905e 0x20946c382170426 0x200c360868f15b6)) (q (w 0x34263873901ae 0x209c41687d71046 0x26a414540d7800a 0x3a4351410d8e7e) (w 0x188439a85bc81d3 0x5662698c98827f 0x1fb410b82130f79 0x159413c829282c3)))) (q (q (q (w 0x33c4462819d0ee2 0x23c01883450516 0xa4c0c582d082ff 0x20120d3c5a9099a) (w 0xd620d8c7e503c2 0x69c0d880ad13fe 0x268c0b0885102fe 0x26401e87b10f26)) (q (w 0x2946538987012e 0x205c26685a90442 0x222c44c886102b2 0x34002887f0fca) (w 0x3ba0acc0d70186 0x2c2417782f100ea 0x211c3ec81a317f6 0x16a444b884b109a))) (q (q (w 0x5fe304886881df 0x20244098c3b100d 0x34341dc8cd28363 0x22e420281bb06d6) (w 0x134c33a8855108a 0x5c20dcc03d0c12 0x249c42588470fb2 0x1c7c34f8897197a)) (q (w 0x6e405641cd898e 0x23c27686e9039a 0x155455180c701fe 0x7a408481ce8373) (w 0x1014316809a8213 0x1f741ba89f901ce 0x424435884510aa 0x13b437482770c12)))))) (q (q (q (q (q (w 0x11fc5738007011e 0x189c07f803d0a12 0x3bc05685a909da 0x2112077c005001a) (w 0x6e407741098c12 0x30c06b8159000a 0x204401b885a81df 0x1bc412b82470fbe)) (q (w 0x82a01bc4c70e3e 0x2b6c598845108aa 0x211c3ec87510e22 0xdc42588431aea) (w 0x22a44328160806f 0x1c140bf853f0c12 0x189c07f8007099e 0x22c08485a909da))) (q (q (w 0x27e41ef81aa8213 0x8b20d5c4ed0dd2 0x71c0d588470fb2 0x10140d8868f0586) (w 0x1ba4263869f0b3a 0x13b431380ff000e 0xdc2aa85090b52 0x3400280ef0212)) (q (w 0xde06180d702b2 0x3be00285ef02b1 0x2a6a084c14110d1 0x23c08441ab855a) (w 0x189c07f80ef0c12 0x56400284ed0b52 0x432077c0370186 0x254462878d167a)))) (q (q (q (w 0x42604788110ed6 0x2a9427f8a83094d 0xcec1a282690212 0x133c38284c70062) (w 0x13b431380ff007a 0x3582084c5a9011e 0xe941d383a30252 0x8fc3d5878d05da)) (q (w 0x29404a82c30e7e 0x131c34f88110ed6 0xcb4317804e8373 0x143c3a8845108aa) (w 0xcec1c981b9154a 0x7845d680310516 0xf42678705076e 0x131c134808f000e))) (q (q (w 0xbc40d58564809f 0x328c68e880d05de 0x13c05684df0e96 0x34084850908fe) (w 0x16a401b80d702b2 0x3bc276862701fe 0x2012027c0c3000a 0x143c0458097034e)) (q (w 0x784018833b154a 0x1c01e808f076e 0x189c07f853f1152 0x133c38285a909da) (w 0x2b426f808a8213 0x3bc027817f0212 0x35c0618005006e 0x101415f403782b2))))) (q (q (q (q (w 0x1ba401e867502aa 0x13e267870509da 0x265c532800313f1 0x214c056804f1126) (w 0x88400387e7113e 0x23c27686e910c6 0x8840a0888d0b52 0x22342d4808f10c6)) (q (w 0x3406180d702b2 0x214a001c037000a 0x8843f3888302c2 0x4c145404f90c6) (w 0x1cfc034806b0076 0x1dcc59e8129009e 0x8043d9806f0f2a 0x1140528097012a))) (q (q (w 0x1a7c04780031032 0x131c2d4803d000e 0x220c3f388630442 0x30c0068159006e) (w 0x105433a400381ae 0x142d4801d011e 0xe00680030186 0x1d62006c44f1049)) (q (w 0x2b2009cb49093a 0x2cf405440379bc2 0x31c01e808f0062 0xa2a01dcdab1b16) (w 0x156a022c2cf1456 0x164a027c32b0732 0xa034c5770732 0x1a435a40038022)))) (q (q (q (w 0x1ae303800280d3 0x1be4c381230d85 0x22e110800702c1 0x211442a880b00c6) (w 0x18e41087dd10ca 0x2a6376825b0951 0x2dec204823700fd 0x1ad425a860f0106)) (q (w 0x28c04984a1102a 0x115c00084530096 0x1fe56582468003 0xc82041c3df10a5) (w 0x3ac3ca4093842e 0x1f9c0be844f0002 0x33428f85d31106 0x22d43f380aa8003))) (q (q (w 0x4056820d1a2e 0x20bc431851f0ba6 0x6438808310a6 0x20646d5808b0b51) (w 0x20bc03f88630fce 0x1ac000806310a6 0xf7c40e40018006 0x20bc133885280c7)) (q (w 0x22e001860710c6 0x592049c29d0125 0xcec13140a38096 0x11bc224844b080a) (w 0x5cc04a88930f2a 0x206442988e5011e 0x218c3038083105e 0x22c00180010c0e)))))))) (q (q (q (q (q (q (q (w 0x20e001860710e2 0xd32045c33f195d 0x12d4225845d069e 0x113c24f808f000e) (w 0x30d447282210e22 0x220c3f383df0bbe 0x47406685d30c0e 0x20e00180831712)) (q (w 0x20c001860710c5 0x30e30388708107 0x20e04180cd8006 0x2d7206bc11d0005) (w 0x26e405740eb9406 0x2be24e84771692 0x15342f6814b19b9 0x220c037872681df))) (q (q (w 0x426026820d0b32 0x424056816d01dd 0x3be001853d07be 0x9bc08b803d0205) (w 0x1aca081c16d136a 0xe5c1bd84210d7e 0xf0446f833506a6 0x1bc36886fb139e)) (q (w 0x13410681090a22 0x3bc1ef8103015a 0x20c2aa806b08f6 0x1124328803281df) (w 0x26941e1844f0da2 0xb424a410387be 0x2bc081803d136e 0x5b429d833b022e)))) (q (q (q (w 0xb6001854b0a1a 0xb405683df0211 0x3bc03580830a7a 0x1b4459989ce805b) (w 0x834084851100de 0x256c056804d07be 0x1ac077802d0a1a 0x2ba016c0031712)) (q (w 0x1a72057c0030c0e 0x3be197833108d6 0x3bc20a80af14d9 0x2e24041802d0006) (w 0x1ff430f402d8006 0x37c2d4804b00f6 0x334435587a103b6 0x1dfc30a84571052))) (q (q (w 0x1f5c411850b00e2 0x18c2ef844f186a 0x133c39684ed0c4e 0x90426880ad0e26) (w 0x11f4034407b8006 0x2af422b888716f6 0x2b4038878d0c2a 0x113c21082170426)) (q (w 0x44405581fd1692 0x142c2e988730fbe 0x131c38f86f10d3e 0x23c1ef801880d3) (w 0x6627686cf08ea 0x1e5425a803f0f41 0x224c28086ab0fce 0x1d14123844f00e2))))) (q (q (q (q (w 0x18542f484c70e3e 0x142c03580190096 0x1ec03484d10e26 0x660018083005a) (w 0x1ec00c82150159 0x214a00cc083005a 0x6600c802d80d6 0xfe20a81851691)) (q (w 0x131c37880830032 0x18200cc0cd005a 0x1b1a016c5270a86 0x1a6263871f04be) (w 0x28c0b0874701fd 0x2a2038c4ed0c4e 0x2d240b080710842 0x131c378807f0e8a))) (q (q (w 0x13b431380a3014a 0x64035881880e3 0x35c3f3807080f7 0x1ac03d807188f6) (w 0x1ae03588530106 0x1c642980711031 0x1e5203dc49d164d 0x103c0c6407f88de)) (q (w 0x1dfa052c4490896 0x11bc01e897d1262 0x23c04a88670a3a 0x219c230879a8153) (w 0x189c05440af8a3e 0x622054c4ed08ea 0x33c03b825d0a86 0x1c1416a85a30b3e)))) (q (q (q (w 0x133431484cf0e5a 0x151444c40cd811e 0x974066861900fe 0x70c2cf818b0a2a) (w 0x1d3c11989930a02 0x264267872d0e0a 0x26f203fc5a9012a 0x2640af84750016)) (q (w 0x30d2005c4cf0e0a 0x482027c3e5009e 0x264c04b81370386 0x43204ac0070e9e) (w 0x44a066cb3d118a 0x8ec07f40d788aa 0x16a4313807504a2 0x3be2768b0917f6))) (q (q (w 0x26404b82610681 0x8d411585e28207 0x188c23a82850092 0x93c11e4109899e) (w 0x56c02482850506 0x131c38f804e8223 0xb3c0bd8044809f 0x11fc022c28b068a)) (q (w 0x44406f41139506 0x31e32882c1018e 0x12642028aff1405 0x13c206fc38f0926) (w 0x1f041d783db0cb2 0x4463e284ed0d9e 0x2ba03dc07b1869 0x1cb406f41179496)))))) (q (q (q (q (q (w 0x275461a849d099e 0x322c04780ce81bf 0x133416089c30466 0x33e267872d0e0a) (w 0x2b2090c1670159 0x6bc05641238376 0x5060ff80ac8253 0x2b20a5c1b70159)) (q (w 0x7cc056415582da 0x15e02b80ac82b3 0x2b20b0c1690159 0x86c0564165843a) (w 0x5a64e880ac82cf 0x2b20b6c7230159 0x268405641739442 0x5f646380ac82f7))) (q (q (w 0x2b20bfc1e10f15 0x2e5c0564185915e 0x6365e580ac8313 0x2b20d5cbc90159) (w 0x246405641af97b2 0x6e64ad80ac836f 0x2b20ddcd350159 0x2c5c05641cd9896)) (q (w 0x7a647680ac83b7 0x2b20f8c6f90159 0x1a5405641f3981a 0x7e657880ac83eb) (w 0x2b20fdc65d0159 0x1a4c05641ff98ce 0x82e1b480ac8413 0x2b210ac8f90159)))) (q (q (q (w 0x7843aa421b933e 0x88616d80ac843b 0x2b20bbc1770159 0x1e1405641938326) (w 0x8be44780ac845b 0x166a118c6dd0159 0x1fcc056423b83c2 0x6b60d680ac847b)) (q (w 0x240a120c9230159 0x10b405641e183c2 0x73e0e780ac849f 0x2b2102c2050159) (w 0x94c05641a18342 0x84c12e8142815b 0x1774161804f0d0e 0x114422a83210126))) (q (q (w 0x209434f87390022 0x14fc3e287b5098e 0x1f3c3e48277152a 0x13e2aa80030f86) (w 0x85c10982ef027d 0x131c3478adb0e72 0x2cf4022413f8542 0xc4bb804e842f)) (q (w 0x94e0a98140809f 0x13a04ac09501fd 0x1fe448e425b8c0e 0x167a12fc7d7104e) (w 0x97a130c5150a1e 0x8343a580930536 0x131c34f88231a3a 0x2e8a12fc4cd130e))))) (q (q (q (q (w 0x10142958a1f0a7a 0x23c22584490676 0x1c1426682c1050a 0x96c4174263899e) (w 0x18643c8809484cb 0xfb40e382ef0132 0x13343288cef1662 0x8cc267872d04c2)) (q (w 0x57c3c885a8812b 0xbc4131861904f6 0x3b43ca86c708de 0x25414c829f0536) (w 0x1f9c438888d0126 0x18a439682610fa2 0x131c26684cf0d3e 0x8cc12d804f0aaa))) (q (q (w 0x11bc131409584ca 0xa64446879502b6 0x131c34f8d1d15a6 0x155404a825f0466) (w 0x182c008825b009e 0x3343ca4095809e 0x69c653808f0ee6 0x36ac431803d0b52)) (q (w 0x1f443f388831b16 0x1334328809504b6 0x214a066c265003a 0x131c37888710026) (w 0x4c04187d08027 0x182c04a825b019a 0x1e52009c011009e 0x1c6465f404f861e)))) (q (q (q (w 0x1a7c3e88795053e 0x4143e14095898e 0x4c1a58240819b 0x71e01c87ba820b) (w 0x1e5c24e80df01b5 0x30d422788fb011e 0x84426282ed05e6 0x1f0c4dd89d5019a)) (q (w 0xe413b87cf0d8a 0x4140e382330026 0xe44bb40db8026 0x58a06dc0db0026) (w 0xbc41778179026a 0xb0456d8b3114ee 0x133c3968261099a 0x4406d40df8466))) (q (q (w 0x36c26f882c81b7 0x58e26f80da820b 0xa7414d82f11111 0x21fc68e874b099e) (w 0x147c2aa81630fca 0x41411980db0026 0x4c01c8c230022 0x141c10e801e8073)) (q (w 0x36e283818e803f 0x4054803d022d 0x601c801304ee 0x2274054c6070071) (w 0x4141c180ea820b 0x2fc4ee40eb8152 0x1cb411989930b46 0x1ac3dd4105899e))))))) (q (q (q (q (q (q (w 0x14bc22241639042 0xa642da84050be6 0x8cc645859f0b46 0x1cb426682c109fe) (w 0x16241024179899e 0x83403441c78152 0x1f5c40e806300d3 0x23c0e3887102f2)) (q (w 0x444408437014a 0x2a401c85d30a3e 0x412031c0eb0026 0x29627f819d0ad6) (w 0x20ba082c93902c5 0x3ac2b880a9014a 0x58a052c0630706 0x133c39685a30466))) (q (q (w 0x2d94008837d080a 0x2a400980a513b2 0x18e03180eb09fe 0x101421b86ef02f1) (w 0x1cb411984ff0b46 0x227401c8013099e 0x296054882f0152 0x18c000c0010fa1)) (q (w 0x2940be893f0152 0x1f9c055887080c7 0x18a4396826101da 0x1334267885301be) (w 0x147c052c233098e 0x174c0098555105e 0x18c00880a90072 0x2ae054882e80c7)))) (q (q (q (w 0x1d2c049829b020d 0x8cc13087e71a3a 0x131c267869f0e5a 0x2ac2e9851f0aaa) (w 0x4405480390026 0x2202031c0630157 0xe400983890b02 0x2031c0630252)) (q (w 0x605580630152 0x214c1ef80690149 0x174c41785550fce 0xe405480010a3e) (w 0x4405488710026 0x36a000c0390c16 0x4c01c80010c0e 0x9dc0098001003e))) (q (q (w 0x113c29f80ce8003 0x1f243dd8a95019a 0x413b80030f9e 0x21c200fc6070027) (w 0x7c3e8827700e2 0x4740094039803a 0x1f9c6d5807e8027 0xe40008893111a)) (q (w 0x7c3e8801f0026 0x95c44340138022 0x1bc44358891109a 0x222a00fc4c70e3e) (w 0x84c02c403981ba 0x2b6c09a815f00ee 0xb0453b8c8b1662 0x1cb41198261099a))))) (q (q (q (q (w 0x131c34f8093099e 0x18e304801280b3 0x182c0014069905e 0x168c111805880e3) (w 0x8cc267872d0a02 0x4c30582770072 0x1a400080631126 0x8d439840138022)) (q (w 0x1eea01cc5e30caa 0x1dfa02cc013000a 0x58c2b480af12a2 0x1944009850d0f76) (w 0x18e4108001099a 0x2a5202cc60700b1 0x147c06f8277000a 0x7442448752800b))) (q (q (w 0x15a4057844f127a 0x12034cb1310ce 0x4400980590c0e 0x4145a9806280b3) (w 0x1eec00180010a1a 0x18e3dd80710026 0x1a43e8806b10e1 0x131c378850d04ee)) (q (w 0x37c14f80590002 0x4c03180050a3e 0x4c03180050c16 0x4dc08f40058022) (w 0x1a610688aa80b3 0x49c0a989b300cd 0x249c26f8a0d0c9e 0x1c7c34f851f041a)))) (q (q (q (w 0x13344c38059098e 0x68c13b874b05e2 0x1a7c286827700d2 0x18243038071898e) (w 0x18c00080050026 0x13c2b4885280ff 0x21c403885d3024e 0x1c7c009851f0a1a)) (q (w 0x16434882f1098e 0x1fc4498233041a 0x4266898700c6 0x1fc493814d000a) (w 0x4400284c70d3e 0x181c00187ba800b 0x10e44404013905e 0x25c3b6404f8696))) (q (q (w 0xf8c2ac83c080c7 0x11e0978c47008e 0x1ed43e2853f027d 0x4c00187c90f9e) (w 0x442038c011000a 0x1efc4ea84db00f6 0x21e422882ef1662 0x1f3c3da87c501ae)) (q (w 0x1f2c06689bb152a 0xc00980010f86 0x1413b80710a3e 0x11bc43340718022) (w 0x1fe303807080f7 0xd2052c2231a39 0x69c19987730e7e 0x9dc3948dab0076)))))) (q (q (q (q (q (w 0x13343288509000a 0x4c04a88830fce 0x20a01ac00100fe 0x1413b80350e52) (w 0x1fc3e880010a12 0x1ac03d80948003 0x1fc00080710026 0x1fc438807f0fa2)) (q (w 0x10e401e85e48003 0x22041a587950fa2 0x44000400580f6 0x1f42009c6090003) (w 0x2cfa009c0130006 0x1f44429877314ca 0x43058012806b 0x67c101891c8003))) (q (q (w 0xee00088188027 0x1c63e785ef0f85 0x1fe00180010f72 0xc03f80ad0f71) (w 0x181c01d407f8002 0x181c01b403b80fe 0x181c03f403780fe 0x2a62808892812b)) (q (w 0x684139833b0059 0x362c4318dab0012 0x1c1426686511106 0x182016c7e7099e) (w 0xb41398293198a 0x1c143f388831b56 0x223444980a9099e 0x25441785d3003a)))) (q (q (q (w 0x1f4403f80370076 0x6b4105402d812a 0x2f8430287b280c3 0x4cc0448044812b) (w 0x2a6424e80f301ea 0xdbc01580210702 0x2adc60885f28043 0x27423782950892)) (q (w 0x2bba044cc1f0576 0x100c1d680890266 0x22b41e78a1b13b6 0x1dcc1f480950042) (w 0x20bc43887d110c6 0x1841008119047a 0x142400e8aaf0c0e 0xec03f802d006e))) (q (q (w 0x2b401d402180ae 0x25da010c0110042 0x8430580210006 0x131c38f81708043) (w 0x205c408874b1a3a 0xc00087b8805b 0x1f443048070806f 0x179a01bc0370006)) (q (w 0x175c47a8cd30736 0x1c0438d85030b3e 0x1cb466f86210592 0xbc4156871f130e) (w 0x131c26684cf05de 0x308c106874b1a3a 0x147c3da87c50aaa 0x1f3c3dd80010042))))) (q (q (q (q (w 0x28201dc003006e 0x1d2c68e898705de 0x26ba030c20d099a 0x1c61a58d2107aa) (w 0x1f143da851f00c1 0x8401d87cb0346 0xc3dd8001006e 0x449a80378022)) (q (w 0x18630380368077 0x5fa03fc11d006d 0xec6d585a9011e 0x1f44010850b0ed2) (w 0x15fc086408980c2 0x1dcc04788c5086e 0x218c60288c1007a 0x1f4427686271b16))) (q (q (w 0x18400e8021006e 0x33c2044c08900fe 0x744408117004a 0x26e204ac089006e) (w 0x23c22382ed01e6 0xeb409980230a32 0xdfc39e894f064e 0x45c1a5803d1102)) (q (w 0xdc010820d00f6 0x1f4400e80950112 0xdfc4404095812a 0x141c5568aaf03a6) (w 0xdc01d8089012a 0xda044c0370c16 0x4404440958c16 0x8e4399841e8113)))) (q (q (q (w 0x168a050c0490f12 0x284032840900ea 0x1d2c017872b04aa 0x334468e881f09a2) (w 0x43eb88230f76 0x8404480370ba6 0x334c1a8834080cb 0x5740a185430a56)) (q (w 0x184c35c84cf0e0a 0x1c7c0ef80490f12 0x17e43c740a1898e 0x32458485a90122) (w 0x2460108037046e 0x95417880a10109 0x8343a58d1d106a 0x261c01083b70002))) (q (q (w 0x261c02c8091099a 0x84044803b099a 0x1843e8801d00ca 0x36ac07788928077) (w 0x7402c807f00c2 0x8400084cd130e 0xdc60b803b0112 0xee01e804e8043)) (q (w 0x13c4d7844f00bd 0x21c46d5834b10ce 0x84030801d006e 0x4404a8037182e) (w 0x134c02887568043 0x1f0c3a283df1522 0xc3e787b90f7e 0xde30380210002))))))))) (q (q (q (q (q (q (q (q (w 0x1463dc80810105 0x43dc806b1015 0x643e8405f8042 0xde02f80370042) (w 0x6010800100a1 0x1f0c3df83df09cd 0x17c01080370032 0x8402f80190fa2)) (q (w 0x1f3c0c085ee806f 0x8400c87c30c0e 0x1f4401b850d00be 0x14602f80210032) (w 0x144030cd21041d 0x643df87c307be 0x62028c02100be 0x6602880010042))) (q (q (w 0x294419d89890f81 0x116447d8c490e2e 0x13b43a286cf089e 0x1f0c3e587cf07be) (w 0xdc02880010f7e 0x6460b80190042 0x182c00189770003 0xb1c000c0110002)) (q (w 0x6635d80008007 0x1292010cc430001 0xde5a483bd0fc6 0x94a028c14b0001) (w 0x204c3ad8b9903a2 0x193c15082691022 0x131c34f822f0166 0x430884ef11fe)))) (q (q (q (w 0x12943ea8b7a80bf 0x35c15082a90762 0x28244454065898e 0x343414d86c705f2) (w 0x10840328193102e 0x1d145a4824707be 0x894059864f1aea 0x144574861100be)) (q (w 0x131c38f86f10d3e 0xda02fc0010042 0x144c40c87d10fce 0x2dac429830d154a) (w 0x194426386f10a02 0x35c27788ff099a 0x17c3064037911a 0x2de40c5872e80bf))) (q (q (w 0x124c05f84050b52 0x1084186836f0932 0x1d145a48501093a 0x20643f38853111a) (w 0x133c39684c70de2 0x1ae0c2800080cb 0x203fc2430001 0x6cc000408185fa)) (q (w 0x2160de80008107 0x2044c0d90001 0x34c000409185ba 0x2861728000812b) (w 0x2054c2e90001 0xc1400040ab85ce 0x2be1758000815b 0x2064c0030351))))) (q (q (q (q (w 0x1b400040cd848a 0x33e180800080db 0x2069c2df0001 0x266400040d982d2) (w 0x3764b6800081b7 0x206fc17b0001 0x296c00040eb8ff6 0x3be00181a481db)) (q (w 0x2c8a079c18d0001 0x6dc00040f58006 0x1f603e8000820b 0x2083c9e70001) (w 0x1744000410d94de 0x45e2fa80008223 0x208ccc710001 0x318c000411d950a))) (q (q (w 0x49e4928000823f 0x2094c00319b5 0x31dc000412f8c7e 0x4d63e680008267) (w 0x209fc0030d2d 0x7a4000414b8376 0x5760f88000829b 0x20afcb190001)) (q (w 0x36e400040b38166 0x5a6526800082c7 0x20b8c1f50001 0x7ec000417983f2) (w 0x5f6392800082f7 0x20bfc1ff0001 0x3040004087810e 0x29e05380008183)))) (q (q (q (w 0x20c0c2090001 0x654000418585fe 0x5e00b8000831b 0x2098c1310001) (w 0x31ec000419586da 0x69610d80008347 0x20d3ccf70001 0x5dc00041a98442)) (q (w 0x6b6570800082ef 0x20c9c1930001 0x8bc00041b3845a 0x6ee1188000836f) (w 0x20dec23b0001 0x93c00040b7816e 0x2d605a8000838f 0x20e5c1cb0001))) (q (q (w 0x43c000415782ae 0x3e600180f8821f 0x31a000c0790001 0x5cc0a840038006) (w 0x31e56b875a80f3 0x5ce0e081c30d8d 0x1d403b8beb0b45 0x5cc0774075812e)) (q (w 0x1e603e807882e7 0x21c4449817300c9 0x3fc00386070ba6 0x16a403a84cd0ca2) (w 0x133c396806b017e 0x17c303801d0fa2 0x319202fc0110042 0x19642588511aea)))))) (q (q (q (q (q (w 0x1ce4032803f0fe9 0x181c2da84c70de2 0x17c010850914e6 0xd8c05e403f803a) (w 0x33c072889b02a2 0x26b40cb84370516 0x19040298a3d013e 0x2ec04484150152)) (q (w 0x84284868b117a 0x4401f805100be 0x112c157800c807f 0x11d4039808f0136) (w 0x3c19d80e301fe 0x271c5cc8aa502a6 0x21a43ee886b1172 0x1c5426987c310de))) (q (q (w 0x1334277865111fe 0x33433b400d84ee 0xfc284801d001a 0x4840c6400d8042) (w 0x4d43b9400f8572 0xbb40ea831f0432 0x3c08880a90396 0x14404484c70d3e)) (q (w 0x4401f800d0302 0x863278ada801b 0x223201fcb1d1115 0x11441cf86430ca6) (w 0x1d145a480d71716 0x131c378826110a6 0x133c39684ef0e2a 0x24c09f405f9132)))) (q (q (q (w 0x94409c85791032 0x1aa401b81f700be 0x3dc2898899099a 0xbb405440379126) (w 0x3ac06280e080bf 0x1f5440688090f3a 0xbb405682c31376 0x1842032c4cd0d52)) (q (w 0x1940a6407d8376 0x66c2d440bb801a 0x218407e80bd9692 0x1f3c40b8c9510a2) (w 0x1b3c05d887f0fca 0x131c276801f0de2 0x440918019001a 0x24c12e8b668177))) (q (q (w 0x202c010800b01ce 0x1334354886910de 0x1ce43fa807d01c3 0x292418684c70af2) (w 0x21144358855193e 0x67409180bb0f86 0x5da03ec019001a 0x34056861100ca)) (q (w 0x1844010807d0152 0x1f405482ed015a 0x91c42340218c1a 0x2024329880680fb) (w 0x127430140bb9022 0x163c2ee8c350b6a 0x15d426387390b1a 0x2182071c68f0542))))) (q (q (q (q (w 0x38c44588510ca6 0xdc00f80f70176 0x840ce812301a6 0x6400684ef0e2a) (w 0x34e14385a88177 0x34c072c68f0f71 0x3ae03280f30402 0x16a404c807501f1)) (q (w 0x205c428803f10c2 0x2fc00f80eb0f9e 0x133c39684ef0e2a 0x642858a030176) (w 0xc7a01fc00d0042 0x1d407781c10386 0x206401b85a90132 0x1cb4501803f0fa2))) (q (q (w 0x142c26684cf0d52 0x6401080bf001a 0xa8412b8810806f 0x1aa42aa80c11aea) (w 0x131c38f86f1099a 0xfc0c981c6807f 0xdcc359403f8032 0x1fdc228818b100a)) (q (w 0xa8404b813b0ac2 0x35c277871501c6 0x2ee00384c704d2 0x25c05d821301dd) (w 0xb6205dc0070d1e 0x20240d884510e22 0x16a407f80bb01e2 0x13b437484cd0ca2)))) (q (q (q (w 0x35c263871f00fa 0x38c29f85928177 0x2ec3dc87c913aa 0x131c38f801f00ca) (w 0x214405e886080cb 0x1f943e78817192a 0x1bc438f807d00ca 0xdc00c84c7003e)) (q (w 0x3401080bf007e 0x214c12588e2803f 0x16a427686e910c6 0x7c3e888191132) (w 0x8405f800d007e 0x3e200fc0110032 0xc843fa821301c2 0x39c35487390e2a))) (q (q (w 0x131c277800b0c9e 0x202c4358c9f099a 0x211442a886910de 0xf40a981048017) (w 0x194447f80ff0a52 0x280c27f84cd09de 0x22e443480bf0016 0x7c3e180190022)) (q (w 0x181c005c00d0042 0x8607380f8803f 0x117413d83530a59 0x27a407e849f0b52) (w 0x223442987451692 0x1b3c37887e710c6 0x1f427788ff09da 0x30414f84c70e3e))))))) (q (q (q (q (q (q (w 0x63c27f84cd0d52 0x7c00c88190ba6 0xf6a01bc00b001a 0x28c5a480e70c1e) (w 0x224c4298a650e8a 0x1bc426686510fce 0x218c263871f00fa 0x643e880371032)) (q (w 0x7e008800d003e 0x2e00f80c30015 0x224c53285010041 0x7e2778715111a) (w 0x2d2010c5ef036d 0xde2858a03140e 0x49c50181850c19 0x48c01b8169034a))) (q (q (w 0x14401040378016 0x54c02b84f28043 0x23fc5528b990676 0x21bc4e3886b09de) (w 0x2c01b802110d2 0x1ec404a81768043 0x22443298d81033a 0x1f3c445886110a2)) (q (w 0x13bc38a84ed0dd2 0xdc005800d0bde 0xcfc648403f8042 0x4407380f90096) (w 0x21ac4e38c9f108a 0xfc3e1886910aa 0xdc01084ef0e2a 0x6cc5794021801a)))) (q (q (q (w 0x33408e873702be 0x2c01b85090042 0xde303818e8043 0x142c01b86071125) (w 0x3143cc81a0807f 0x11d42d4833b0012 0x54c04781330bee 0xad40c6829100a2)) (q (w 0x7440a581510222 0x4fa025c00f00b6 0x21f42bc8cc504aa 0xfa40a482930d8e) (w 0x1c7c3f387730432 0x140427788ff098e 0x144c0a4876680b7 0x1c7c303804b00b6))) (q (q (w 0xfc3038863098e 0x181c3e88607111a 0x54415a818c807f 0x12e007806d02b2) (w 0x2c0108011007d 0x843038871001a 0x16a405f80ae807f 0x7a00bc08f002e)) (q (w 0x214c1ef877b067e 0x1f44446889310c6 0xdc01f800d0c0e 0x3e200fc0210a16) (w 0x1c541ba8501027a 0x13b407384ef0d9e 0x21544358c9f108a 0x4400f87c310d2))))) (q (q (q (q (w 0x342858037007e 0x181c087400d8042 0x2c010800d003f 0x360d680788017) (w 0x7da010c6090015 0x131c34f817700be 0xde00580510c12 0x16ba01fc0e50f9d)) (q (w 0x22401b405b95e6 0xdc05f80d280cb 0x843e880650032 0xdc01181c680db) (w 0x16e02d80a080f3 0xd3405c8d731201 0x1fc048815d011a 0x20f40e48b3d00b6))) (q (q (w 0x23c01e86091032 0x189c00585a901fe 0x14401b80bf09da 0x1b403c85090032) (w 0x16b42da828e80fb 0x1f041d7836b080a 0x1424036807d0f7e 0x131c39c84ed0dd2)) (q (w 0x1e401b80bf00ca 0x2a200cc0110032 0x182c00c4037833a 0x4540b440198016) (w 0x1960918019016a 0x342c1768b0115a9 0x280c2858095024e 0x19603281230032)))) (q (q (q (w 0xbb4363820101b1 0x1faa036c011029a 0xd34090836302fa 0x27423481c9052a) (w 0x2b6c14c82af0f0e 0x1440bb80a905da 0x2c27180110652 0x1b1a03cc06d0032)) (q (w 0x155c0ba82010082 0x2742924041801a 0x2b6a03ec2af0f0e 0x5dc008807d00be) (w 0x59c088405f82d2 0x14402f407d82ca 0x1b400584e300f2 0x17e005860b0032))) (q (q (w 0x189c07f80070b51 0x26f4446400789da 0x6dc01581db0676 0x14402f821502a6) (w 0x1b627788ff0042 0x16a404780890a49 0x1f44036805f017e 0x16a02fc0110042)) (q (w 0x8402f80cd0e6e 0x14403285090032 0x2424005c00b0c16 0x14405740198a1a) (w 0x133466a80c68043 0x64c1768021044e 0x155c006813502a6 0x16e02880a903aa)))))) (q (q (q (q (q (w 0x2a417681bb0081 0x1fc02d815102c2 0x144005806b0042 0x183434784248083) (w 0x5440c482010082 0x64c010807f00b6 0x2c028806b001a 0x29841e940218022)) (q (w 0x5c40d1811f042a 0x7540118af68083 0x224010405b8356 0x196011808680bf) (w 0x23c39589cb0899 0x298401f85a909a2 0x68c1008227020a 0x61401fc17f0142))) (q (q (w 0x19450184ff017e 0x2252032c02100a2 0x27a036c141007a 0x105c4cd844d08d2) (w 0x75435b85890666 0x18340368a610356 0x14450187d1017e 0xfc032805f0042)) (q (w 0x280c27f8051017e 0x6600c803f8042 0x154c5f1894110c1 0x1ba46ba864f1b02) (w 0x25411280b309da 0x240430482011156 0x189c05f80ff007a 0x19626686a909da)))) (q (q (q (w 0x840328a950165 0x1334354805f00a2 0x2e7a00cc03f0032 0x25440c82250446) (w 0x3fc01e89010402 0x189c0288021017e 0x6426686a909da 0x8200cc0190fa2)) (q (w 0x4400c403f95aa 0x17e300800a8033 0x332405040658042 0x5940b3815100fe) (w 0x64028803f0402 0x27c1a4810080db 0x17342e381910516 0xffc00a83b50c06))) (q (q (w 0x2840ec81d70c12 0x5840a8816d023e 0x8c01f831b0282 0x2c044806500da) (w 0x6602880190042 0x6440c868f1131 0x342a00cc03f0402 0x660108019012a)) (q (w 0x860e68dc912d5 0x27644b88b8d09f9 0x9c06f85fd0c1a 0x316c52f81250882) (w 0x80405482ed03aa 0x6a42ab807d0636 0x8428681050246 0x8c005801902aa))))) (q (q (q (q (w 0x840aa850d020a 0x6a201fc00b0032 0x8401f80cd00a2 0x27a00cc00b0032) (w 0x102010c5190ad2 0x14400c860700b6 0x1434010403f80d6 0x1ac0058089007e)) (q (w 0x41453082b68043 0x189c04780ff007a 0x1f4405f84ed0b52 0x238a01fc607031e) (w 0x182c27686e917c2 0x22404a803f017e 0x64303806b0042 0x2cdc1da40218022))) (q (q (w 0x6bc2d385f3086e 0x5f42c281f30a9a 0x9c0548607019e 0x182c0ba83ff0036) (w 0x2c00680af00ae 0xa2c2d58b12807f 0x10dc00580b1088a 0xd244eb828a8083)) (q (w 0x2cdc1da80410a66 0xf240ee85570016 0x6c1ff803f0622 0x181c02b8175004e) (w 0x2bc05b80190c16 0x2c028800d0152 0x6e02f800d8042 0x54401181610281)))) (q (q (q (w 0x22401a40278016 0x6430381670cf6 0x182c01381ab017e 0x3400580b70032) (w 0x44010801b00a2 0x3402881ac801b 0x2674350831e8037 0x804176853307a6)) (q (w 0x2b5406d81950282 0x144044802b0046 0x3b4005860b0c0e 0x3400d80bf00fe) (w 0x2c01080b70032 0x335c04082748037 0x1fc2e2801b1a16 0x64010860b001a))) (q (q (w 0x5e408b83c8801b 0x69c0dc401b82f6 0x3c2ab801b0a1a 0x73c02581690c0e) (w 0x640aa818d056a 0x73c011800d0016 0x55400c818d056a 0x1d2c005c00b001a)) (q (w 0x3617680ad16fa 0x2aa007c1870015 0x4a2006c00d0492 0x223200cc1c31426) (w 0x13bc4bc820d123a 0x20643a582ed006e 0x186432f80c88037 0x8ac14d827e8043)))))))) (q (q (q (q (q (w 0x2c006801a8047 0xa4141400d8022 0x211c3ec868f0046 0x13426786231aea) (w 0x3404281ac8037 0xa7400c8a0c804f 0x66106874b124e 0x36142fb83550205)) (q (w 0x7f408181088053 0xd5428881370a86 0x17dc27788ff1b0a 0x77c0e1802102b6) (w 0x249c02c829d141a 0x1c7c34f820d0e96 0x56c2778979098e 0x181c4454021849a))) (q (q (w 0x8449382a1111a 0x168a010c4c70d3e 0x178c11a828500ee 0x83450686d90012) (w 0x270c0ad8d850a86 0x843e287c90f96 0x13bc47f8979049a 0x86267872d0c46)) (q (w 0xcec1ea85e10619 0x2e6455288e103ce 0xae01e84ef11fe 0x30ac0158935102d) (w 0x2fac409802f041a 0x1f5440688110f72 0x3400580270042 0x8602a80c8801b)))) (q (q (q (w 0x280a006c0110019 0x1db2013c00d0a16 0x834049829b04f6 0x21cc01ac927197a) (w 0x150408140378fbe 0xde01b800a807f 0x62014c15b0051 0x16401488770046)) (q (w 0x1c03a803702b6 0x1a7c05f85a9112e 0x13341608987098e 0x2c267872d0e0a) (w 0x2cc40c18038800f 0x1cb400481e30d1e 0x67c26787051b0a 0xb040ad8023038a))) (q (q (w 0x13344c388cf099a 0x1f143e589c302b6 0x3400387c90f6a 0x107a003c0270016) (w 0x83407a82550056 0x131c34f89270e96 0x20445f584cf0e5a 0x19f444b88071026)) (q (w 0x16a403a87890e66 0x2fc07f84cf0e5a 0x2c2668651001a 0x1c3dc87d5004e) (w 0x14744238034800f 0xf42d4808f012e 0x131c34f804d0092 0x36266898700b2))))) (q (q (q (q (w 0x8e3868b0f0285 0x79434740278dd6 0x6e02688510036 0x2a014c1e50505) (w 0x261c467403590da 0x249a01bc00b099a 0x131c34f803704f6 0xe6005803788ea)) (q (w 0x106005860702dd 0x2c020801b0072 0x27ec68e401b8c0e 0x2c01b803d0086) (w 0x181c00d8041000e 0x2d3416080288037 0x2a01bc9fb099a 0x30ac40687d5005e))) (q (q (w 0x6c020c7b90016 0x1c00d805d10ce 0x12e10681468037 0xe600d80390fa1) (w 0x7b40f781c10041 0xe412c800a8043 0x6c3e840398036 0xd201cc0390037)) (q (w 0x9f401040518a1a 0x29ec27f84050b46 0x25c04c8059006a 0x11d44c3872d011e) (w 0x155400584cd099e 0x10c01b402180a2 0x1c01c800b009e 0x2c00680fb007a)))) (q (q (w 0x6c00380390042 0x17443380410037 0x2eea003c0070036 0x6e02684cd0216) (w 0x41c0b5808302a1 0x861488297015e 0x214c00dc20d0035 0x1f0c4ea8060806b)) (q (w 0xe63038156806f 0x1cc30f88310135 0x10e269821e8083 0x409f84d71085) (w 0x1f644238145037e 0x3 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2821324690694066225895072878554412536599740447),(1,1072090532207275337998464704534),(2,9298280536464314261552),(3,12214755360),(4,517972787932028935),(5,46),(6,69817495436279719643004943),(7,136353267761184),(8,33),(9,11142315362309238022189),(10,121510666289266),(11,9187302800907787567135),(12,53175245381570451223987359618831761440),(13,824202165672476703),(14,1794255),(15,16711606386),(16,8671010146774672425110),(17,8195004640015727065780428596379682),(19,4103500469015442121046602315874679980766224390),(20,93693817303194937204064271),(21,4198758404205968220860610131648527),(22,5030607089133721492664278495543328),(23,3689560502618242146318),(24,113812742258830),(25,1288112508703596558),(26,9298086855281320656927),(27,1008919569383030814),(28,16712032482),(29,136904701501455),(31,259998540967796795741149847575),(32,16617317566371968050606810036680450054),(33,614087780985245644681096986655),(34,116562125750425),(35,111233499189733038693408785),(37,819698566045106207),(39,136904701501582),(41,120960977158258),(44,20267261987),(49,27586958524918756138235790225135642005888464773126),(51,9150512902143968927776),(52,96723216208173269390843936),(55,130869909538296972857040910),(56,8523328073703641964576),(61,136904701501593),(68,1794203),(69,100949106322925775902466055),(73,175925551767584),(82,1135043449230581792),(83,12281856078),(88,118761551609970),(101,136354945843407),(102,12282388594),(104,2028434100774579986650773856731142),(106,1117021365952176243),(107,66526963638304),(110,100616455241842),(116,97020761649607368019206182),(127,1288047087694594062),(134,9298276030114432475250),(137,9335110971468171911282),(140,15772377298),(141,1040455223813562482),(149,69823546688956921161187359),(151,1040432681274671254),(152,100615649935474),(167,614087779435304764047528214560),(171,16913359074),(175,12617965682),(177,15772434634),(183,1116992766300389406),(195,1117005969499742240),(198,136901547188390),(204,1002817873374779577945752330262),(218,247613398103517349159771635746),(222,623996741834759921135707373615),(240,8671010159969080066095),(254,3689704624953277808671),(259,1116993323035729950),(267,932357283320610930),(276,3579064710501329395744),(287,954876934013198478),(309,247604632505755320172889235479),(310,9298276030114432434290),(350,129208120254671),(359,14564294809),(361,15101182030),(462,136351656902713),(522,14698569842),(570,17594266599438),(575,139103389261938),(578,14508844000472858901004302),(579,2066251526631850164238),(611,413),(614,432),(615,420),(617,136354878382177),(620,9150593919656718098464),(623,66524144853024),(630,428),(631,424),(643,129208120270962),(644,15705358563),(645,15436898419),(646,15705333875),(675,139102516559986),(736,123709286916241),(763,517972787932479526),(785,3449143),(787,3514655),(808,3547423),(832,3383607),(839,66524144861216),(852,3547457),(867,4026925088),(870,3481935),(871,3514703),(898,3449191),(907,118760544854169),(918,3449203),(928,15503851727),(932,252227419736555537),(933,4026916896),(950,411077715827796721407849408258558233034758),(1012,8486322008206566809616),(1075,15503917263),(1088,136904701501644),(1112,1360112928807968785),(1122,1058459725644046478),(1133,3383599),(1140,10551893420373096783894),(1144,927841585306673206),(1146,202317388120111),(1149,1116976276981882910),(1166,11142297321521979711530),(1171,175925618925600),(1178,16711598134),(1198,15100739608),(1211,1843230),(1212,3481903),(1219,3547439),(1239,13960339654),(1249,1053905541636317214),(1251,8634112177563386011744),(1253,1666447868322136114),(1258,113256207884318),(1265,8486484158686758821927),(1286,166029410254886),(1338,130872972157180921396854798),(1341,127007687565462),(1354,136351656124446),(1361,287),(1411,1117019716349190294),(1432,3758489632),(1438,117108257243250),(1450,1116993324847669278),(1471,16979787809),(1475,129208120107150),(1501,355810211233259542),(1534,1657391190574424111),(1547,2039838),(1554,129206643695786),(1557,927841582420713487),(1577,101167352135833),(1600,30239724142617),(1611,8486430115490425069607),(1621,69518842685763405895426071),(1624,14508844000472858901004305),(1625,9150620988537844391975),(1633,23878056036510077672480790),(1634,1612345298024603689),(1643,15033630753),(1656,1139539912234213546),(1678,3758481440),(1680,544988886594871328),(1696,1116992772810154000),(1722,1117005969499996217)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2563740 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x1e0c000809d025d 0xab415782a90532 0x21144288d1d0e96 0x1c30380430036) (w 0xd400340018016 0x29d2000c0010016 0xb4a019c6510066 0x400580070036)) (q (w 0x25dc00580370003 0x142c0ab40018002 0x26bc0128c248037 0x41a5804f1102) (w 0x6e303801b004b 0xce266820d0065 0xd6288851311e9 0x13344c38059005d))) (q (q (w 0x2c263871f006a 0xc201bc0010076 0x17dc0ce833b002e 0xa640c68153141a) (w 0x261c449888d1a3a 0x2c019803d099a 0x1c0008607006e 0x89c4e540178036)) (q (w 0x2c1c0108a7b09fe 0x1cb404780ff017e 0x13b426784750c4e 0x6e0008007002e) (w 0x400d803d170d 0x6e00b800101aa 0x86285838d02c5 0x271c017820d0055)))) (q (q (q (w 0xd4434886b10de 0xaa018c4c70e3e 0x223444c88930a02 0xd4017820d0c12) (w 0x134c01884c70e3e 0x261c010800b00b2 0x400b801b099a 0x1c43e14017800e)) (q (w 0x401282bd0f9e 0x4010800b002e 0x5c60b80ca8037 0x86000801b0a1a) (w 0x15040cf800901a1 0x14a42968a0d03da 0x81c14a4009841a 0x1ed40048153031a))) (q (q (w 0x95466282990f8a 0x270c1db8d1d0e96 0x133c38284cd130e 0x6c3e580210f92) (w 0x1c000800b002e 0x11c6a040018022 0x83403480671662 0x261c35484ed0d9e)) (q (w 0x1e263871f099a 0x182466b8607001d 0x1f0c47d82288013 0x23c05f8130802f) (w 0x29c00588e901fe 0x29c005804d0002 0xa7c403401b8002 0x347400540218f06))))) (q (q (q (q (w 0x2a015ccd7004b 0x1ee2010c0210096 0xac0108777053e 0xc266402199ae) (w 0xc6551801a8057 0x2062019c2ed02bd 0x844ae800b1902 0x5a004c0110012)) (q (w 0x29c066860716aa 0x13b4313801b0002 0x1f440048cd70016 0x2427686270036) (w 0x2d5468e401799ae 0x2c00880310c16 0x5c0048001019a 0x428380388013))) (q (q (w 0x6e20a8118802f 0x86000811b00a5 0x29c012c39d0049 0x181c0008009076e) (w 0xd4037403796fe 0xe626384cd0e3e 0xedc05380051031 0x24005820d0002)) (q (w 0xac3c64005806e 0x2064000800b1902 0x1ddc64087b88077 0x25c14e876c8087) (w 0x16440c82551956 0x1c7c4c38049006a 0x133468e874b0072 0xedc053803b098e)))) (q (q (q (w 0x2c10680010012 0xedc053800b0086 0x1401b80010012 0x241db80a7004a) (w 0x62002c0110002 0xac00540098536 0x400d40258002 0x25e434f80088037)) (q (w 0x1f9c0fe88528013 0x56c004402b9106 0x1f2426384ef1a3a 0x278c0cc80228013) (w 0x16400c827b02b6 0x25e414e829b006a 0x1d2c313869f0e3e 0x13b426384ef1a3a))) (q (q (w 0x206400585d30aaa 0x6600b86070036 0x1ed43e280090f71 0x155400580170032) (w 0x2c0f081868013 0x214200bc0090002 0xa0a00cccb31986 0x1a7c0268681192e)) (q (w 0x641508927090e 0x2c40224019841a 0x14b4462833b059e 0x12143848771007a) (w 0x222c65980031962 0xe00080050016 0x89c46285470089 0x1a0414182810fd2)))))) (q (q (q (q (q (w 0x1d24243869f007a 0x13fc00182a1124e 0x83400280190226 0x14a2001c0010016) (w 0x19c4382852d007e 0x222c3f28cb3123a 0x8fc3f44019876e 0x28340f588b1007a)) (q (w 0xa84493869f11b6 0x33c41bf819d0032 0x3c089821709fe 0x4001808f167a) (w 0x83400b8009000a 0x203401640038016 0x2c2aa80030faa 0x3a2001c009002e))) (q (q (w 0x1f3c493815b0a7e 0xc3dc8a950f92 0x2c00b80090002 0x2064052800a8007) (w 0x7a001c0090006 0xcc36340098002 0x40058003041a 0x1ec01540038022)) (q (w 0x3e303800b000a 0x22340ad80630049 0x25e4024803500b2 0xe414e829b0e3e) (w 0x34743a584c709de 0x181c00bc00b041a 0x3e60b8935001e 0x4005812b030d)))) (q (q (q (w 0x3200cc00b09b2 0x218414d8049004e 0x137c68e802f0126 0xd434f874b0a3e) (w 0x25e402c84c70e3e 0x3c00c800b09de 0xf543a088f0801b 0x3440588171a42)) (q (w 0x1a3a006c00b001e 0x11d44288d750052 0x6626786231776 0x74005800f030d) (w 0x94009826a8037 0x3474049888b0536 0x1a401a805909be 0x25e4263871f0d3e))) (q (q (w 0x34001800b09de 0x22c0204013801e 0x201c07f847506ea 0x1b3440687d51856) (w 0x15e40da401d89de 0x35c0a78bfd08a2 0x34741c982ad0552 0x423f801d008a)) (q (w 0x20343ea8509000a 0x204440488171026 0x189c00584c70e3e 0xc009880b09da) (w 0x3600d800f001a 0x3600680131031 0x34009c16f0015 0x3e018800d801e))))) (q (q (q (w 0xedc3e789d51a41 0x240058001014e 0x44006800f0f86 0x22006c6090013) (w 0x224010400f8c16 0x6440c401b8012 0x2cf4047800d0016 0x3c09684fd0b82)) (q (w 0x142348867002a 0x56000801b0012 0x54001800f000d 0x1423488670016) (w 0x206400680170012 0x182c0094007801a 0x1e0088009000e 0x1c5c06e85330219))) (q (q (w 0x11a404e8c530c12 0x182c00080cd000a 0x6f2002c009000e 0x14284860904da) (w 0x2400380cd0c16 0x800b0006 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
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
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h31 h32 h55 h56 h59 h61 h62 h69 h79 h95 h96 h107 h123 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2563740 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4033 u62 62),(R u1 Z10 1),(R u1 Z10 1)⟩,Z1182,(R Z2062 u120 120),Z3222⟩,⟨⟨Z459,Z4150,Z459,Z459⟩,(R (R Z1364 u31 31) u59 59),Z2285,Z3572⟩,⟨(R Z749 u31 31),Z1534,Z2499,Z3774⟩,⟨(R u18 Z983 18),(R u69 Z1882 69),Z2789,Z3926⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z4056,(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,(R (R Z1232 u96 96) u120 120),(R u34 Z2128 34),Z3328⟩,⟨Z565,(R u32 Z1401 32),Z2331,Z3615⟩,⟨(R u32 Z793 32),(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2597,Z3829⟩,⟨Z1032,(R u98 Z1932 98),(R (R Z2935 u59 59) u61 61),Z3947⟩⟩,⟨⟨⟨Z307,(R Z4101 u62 62),Z307,Z307⟩,Z1265,(R u107 Z2205 107),Z3445⟩,⟨Z619,(R Z1441 u96 96),Z2369,Z3663⟩,⟨(R u18 Z890 18),(R Z1768 u43 43),(R u56 Z2653 56),Z3868⟩,⟨(R u18 Z1077 18),(R Z1982 u55 55),Z2992,(R Z3971 u79 79)⟩⟩,⟨⟨⟨Z398,Z4131,Z398,Z398⟩,(R u82 Z1316 82),(R u107 Z2252 107),Z3500⟩,⟨Z695,Z1490,(R u63 Z2402 63),Z3732⟩,⟨Z938,(R u98 Z1828 98),(R (R Z2724 u55 55) u61 61),Z3906⟩,⟨Z1129,Z2020,(R (R Z3096 u59 59) u64 64),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4040,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u56 Z1189 56),Z2083,(R u128 (R u127 Z3293 127) 128)⟩,⟨⟨Z498,Z4155,Z498,Z498⟩,Z1370,(R Z2300 u61 61),Z3579⟩,⟨Z779,Z1546,(R (R Z2537 u81 81) u97 97),Z3792⟩,⟨(R u82 Z998 82),Z1892,(R Z2805 u120 120),Z3932⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),Z4060,(R u69 (R u65 Z237 65) 69),(R u69 (R u65 Z237 65) 69)⟩,Z1236,(R u98 Z2145 98),Z3339⟩,⟨Z593,(R u32 Z1407 32),(R Z2354 u62 62),Z3619⟩,⟨Z814,(R u34 (R u1 Z1669 1) 34),(R (R Z2616 u55 55) u59 59),Z3833⟩,⟨(R Z1048 u5 5),(R u98 Z1942 98),Z2948,Z3953⟩⟩,⟨⟨⟨Z317,Z4107,Z317,Z317⟩,(R (R Z1285 u73 73) u81 81),(R (R (R u107 Z2219 107) u111 111) u123 123),Z3462⟩,⟨Z630,Z1452,Z2375,Z3680⟩,⟨(R u82 Z909 82),(R u107 Z1780 107),Z2671,Z3882⟩,⟨(R u18 Z1088 18),Z1997,Z2998,(R Z3975 u79 79)⟩⟩,⟨⟨⟨Z403,Z4135,Z403,Z403⟩,(R u82 Z1325 82),(R u107 Z2256 107),Z3521⟩,⟨Z716,(R (R Z1497 u95 95) u125 125),Z2453,Z3739⟩,⟨Z950,(R u98 Z1838 98),Z2736,Z3911⟩,⟨(R (R Z1151 u31 31) u55 55),(R u56 Z2031 56),Z3113,Z4017⟩⟩⟩,⟨⟨⟨⟨Z184,Z4044,Z184,Z184⟩,(R u32 Z1196 32),(R u107 Z2093 107),Z3318⟩,⟨⟨Z513,Z4160,Z513,Z513⟩,(R (R Z1390 u95 95) u123 123),Z2311,Z3594⟩,⟨Z784,(R Z1552 u96 96),(R u34 (R u18 Z2557 18) 34),Z3801⟩,⟨(R u82 Z1008 82),(R Z1899 u97 97),(R u56 Z2878 56),Z3937⟩⟩,⟨⟨⟨(R u69 Z275 69),Z4079,(R u69 Z275 69),(R u69 Z275 69)⟩,Z1247,(R u98 Z2154 98),Z3385⟩,⟨Z600,Z1418,Z2359,Z3635⟩,⟨(R (R Z827 u79 79) u96 96),(R u98 Z1736 98),Z2630,Z3847⟩,⟨(R u69 Z1057 69),(R u98 Z1949 98),(R (R Z2961 u123 123) u125 125),Z3959⟩⟩,⟨⟨⟨(R u69 Z329 69),Z4112,(R u69 Z329 69),(R u69 Z329 69)⟩,(R u18 Z1293 18),Z2235,Z3467⟩,⟨(R Z643 u5 5),(R Z1468 u31 31),Z2379,Z3688⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u34 Z1800 34),(R Z2696 u120 120),Z3886⟩,⟨(R u82 Z1107 82),(R (R Z2009 u111 111) u119 119),Z3017,(R (R Z3980 u62 62) u79 79)⟩⟩,⟨⟨⟨(R u1 Z415 1),(R Z4140 u62 62),(R u1 Z415 1),(R u1 Z415 1)⟩,(R u82 Z1332 82),Z2262,Z3539⟩,⟨Z720,(R u32 Z1502 32),(R Z2460 u64 64),Z3758⟩,⟨(R (R Z966 u67 67) u81 81),Z1854,(R (R Z2750 u119 119) u125 125),Z3916⟩,⟨Z1161,Z2042,Z3117,Z4024⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z4049 u62 62),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R u56 (R u32 Z1202 32) 56),Z2117,Z3323⟩,⟨⟨Z529,(R Z4167 u62 62),Z529,Z529⟩,Z1394,(R (R Z2326 u111 111) u125 125),Z3603⟩,⟨(R u32 Z789 32),(R u32 Z1623 32),(R u98 (R u82 Z2583 82) 98),Z3816⟩,⟨(R u82 Z1012 82),(R u34 Z1916 34),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3941⟩⟩,⟨⟨⟨Z287,Z4091,Z287,Z287⟩,Z1256,(R u98 Z2163 98),Z3424⟩,⟨Z615,Z1429,Z2364,Z3644⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2645 u119 119) u123 123),Z3858⟩,⟨Z1064,Z1962,Z2969,(R Z3964 u79 79)⟩⟩,⟨⟨⟨(R (R Z351 u67 67) u79 79),Z4126,(R (R Z351 u67 67) u79 79),(R (R Z351 u67 67) u79 79)⟩,(R u18 Z1303 18),Z2242,Z3493⟩,⟨(R u69 Z664 69),(R (R Z1473 u31 31) u61 61),(R u63 Z2390 63),Z3703⟩,⟨Z926,(R u34 Z1811 34),Z2710,Z3900⟩,⟨(R u82 Z1115 82),(R u56 Z2014 56),Z3091,Z3993⟩⟩,⟨⟨⟨(R u1 Z423 1),Z4144,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1344,Z2275,Z3553⟩,⟨Z729,(R u32 Z1514 32),(R u128 Z2477 128),Z3763⟩,⟨(R u18 Z971 18),(R Z1875 u5 5),(R u56 Z2757 56),Z3920⟩,⟨(R Z1178 u119 119),Z2055,(R u128 Z3216 128),Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4034,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,(R u32 Z1184 32),(R Z2063 u120 120),(R Z3228 u125 125)⟩,⟨⟨Z462,(R Z4151 u62 62),Z462,Z462⟩,(R (R Z1366 u31 31) u59 59),Z2294,Z3574⟩,⟨(R Z750 u31 31),Z1535,Z2511,Z3784⟩,⟨(R u18 Z985 18),Z1886,(R Z2800 u120 120),Z3928⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z4057,(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,(R (R Z1233 u96 96) u120 120),(R u34 Z2131 34),Z3333⟩,⟨Z575,Z1403,Z2333,Z3616⟩,⟨(R u32 Z794 32),(R u34 (R u1 Z1663 1) 34),Z2598,Z3830⟩,⟨Z1038,(R u98 Z1936 98),(R (R Z2938 u59 59) u61 61),Z3949⟩⟩,⟨⟨⟨Z308,Z4104,Z308,Z308⟩,Z1268,(R u107 Z2211 107),Z3452⟩,⟨Z621,(R Z1442 u96 96),Z2370,Z3665⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1770 u43 43),(R u56 Z2654 56),Z3875⟩,⟨(R u18 Z1081 18),(R Z1983 u55 55),Z2994,(R Z3972 u79 79)⟩⟩,⟨⟨⟨Z400,(R Z4132 u62 62),Z400,Z400⟩,(R u82 Z1319 82),(R u107 Z2253 107),Z3505⟩,⟨Z707,(R Z1494 u95 95),Z2435,Z3733⟩,⟨Z940,(R u98 Z1829 98),(R (R Z2726 u55 55) u61 61),Z3908⟩,⟨Z1132,(R u56 Z2021 56),(R u128 Z3108 128),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4041,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u32 Z1190 32),(R Z2086 u43 43),(R u128 (R u127 Z3296 127) 128)⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4156,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,Z1375,(R Z2302 u61 61),Z3582⟩,⟨(R u32 Z780 32),(R Z1548 u96 96),(R (R Z2538 u81 81) u97 97),Z3794⟩,⟨(R u82 Z999 82),(R u69 Z1893 69),(R u56 Z2871 56),Z3933⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z4062,(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,Z1239,(R u98 Z2148 98),Z3341⟩,⟨Z595,(R u32 Z1411 32),Z2356,Z3620⟩,⟨Z816,(R u34 Z1719 34),(R (R Z2619 u55 55) u59 59),Z3835⟩,⟨Z1051,(R u98 Z1943 98),Z2958,Z3955⟩⟩,⟨⟨⟨Z318,Z4108,Z318,Z318⟩,(R (R Z1286 u73 73) u81 81),(R (R (R u107 Z2221 107) u111 111) u123 123),Z3463⟩,⟨Z631,Z1453,Z2376,Z3682⟩,⟨(R u82 Z910 82),(R u107 Z1789 107),Z2681,Z3883⟩,⟨(R u18 Z1089 18),(R (R Z2005 u111 111) u119 119),Z3001,(R Z3976 u79 79)⟩⟩,⟨⟨⟨Z404,Z4136,Z404,Z404⟩,(R u82 Z1328 82),(R u107 Z2257 107),Z3524⟩,⟨Z717,(R (R Z1499 u95 95) u125 125),(R Z2456 u64 64),Z3745⟩,⟨Z952,(R u98 Z1839 98),Z2745,Z3912⟩,⟨(R (R Z1153 u31 31) u55 55),Z2033,(R u128 Z3114 128),Z4018⟩⟩⟩,⟨⟨⟨⟨Z185,Z4045,Z185,Z185⟩,(R u56 (R u32 Z1197 32) 56),Z2096,Z3319⟩,⟨⟨Z517,(R Z4161 u62 62),Z517,Z517⟩,(R Z1391 u123 123),(R (R Z2323 u111 111) u125 125),Z3595⟩,⟨(R u32 Z785 32),(R u32 Z1617 32),(R u34 (R u18 Z2560 18) 34),Z3803⟩,⟨(R u82 Z1009 82),Z1905,(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3938⟩⟩,⟨⟨⟨(R u69 Z276 69),Z4083,(R u69 Z276 69),(R u69 Z276 69)⟩,Z1248,(R u98 Z2157 98),Z3390⟩,⟨Z606,Z1423,Z2361,Z3639⟩,⟨(R (R Z828 u79 79) u96 96),(R u98 Z1739 98),Z2636,Z3848⟩,⟨Z1058,(R u98 Z1950 98),(R (R Z2964 u123 123) u125 125),(R Z3960 u62 62)⟩⟩,⟨⟨⟨(R u69 Z330 69),(R Z4113 u62 62),(R u69 Z330 69),(R u69 Z330 69)⟩,(R u18 Z1297 18),Z2236,Z3488⟩,⟨(R u69 Z652 69),(R (R Z1469 u31 31) u61 61),Z2380,Z3691⟩,⟨Z917,(R u34 Z1801 34),(R Z2699 u120 120),Z3895⟩,⟨(R u82 Z1109 82),(R (R Z2010 u111 111) u119 119),Z3071,Z3981⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4141,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1334 82),Z2265,Z3540⟩,⟨Z721,(R u32 Z1503 32),(R Z2461 u64 64),Z3760⟩,⟨(R (R Z967 u67 67) u81 81),Z1855,(R (R Z2752 u119 119) u125 125),(R Z3917 u62 62)⟩,⟨Z1167,Z2044,(R Z3121 u123 123),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z4051,(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,Z1211,(R u34 Z2119 34),Z3324⟩,⟨(R Z536 u43 43),(R u32 Z1395 32),(R (R Z2328 u111 111) u125 125),Z3604⟩,⟨Z790,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R u98 (R u82 Z2586 82) 98),Z3817⟩,⟨Z1021,(R u34 Z1917 34),Z2912,Z3943⟩⟩,⟨⟨⟨Z288,Z4093,Z288,Z288⟩,Z1259,Z2166,Z3434⟩,⟨Z616,Z1430,Z2365,Z3649⟩,⟨(R u18 (R u1 Z840 1) 18),Z1746,(R (R Z2646 u119 119) u123 123),Z3860⟩,⟨(R u69 Z1065 69),Z1965,Z2981,(R Z3965 u79 79)⟩⟩,⟨⟨⟨Z353,Z4127,Z353,Z353⟩,(R u18 Z1305 18),(R Z2245 u43 43),Z3495⟩,⟨(R (R Z667 u73 73) u79 79),Z1478,(R u63 Z2392 63),Z3704⟩,⟨Z935,(R u34 Z1813 34),Z2719,Z3901⟩,⟨(R u82 Z1119 82),Z2016,(R (R Z3092 u59 59) u64 64),Z3997⟩⟩,⟨⟨⟨(R u1 Z424 1),Z4147,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1349,Z2276,Z3559⟩,⟨Z735,(R Z1525 u62 62),(R u128 Z2478 128),Z3764⟩,⟨(R u18 Z972 18),(R Z1877 u5 5),(R Z2778 u62 62),Z3922⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2058 u120 120),(R u128 Z3217 128),Z4029⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),Z4036,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u56 Z1186 56),Z2064,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z469,(R Z4152 u62 62),Z469,Z469⟩,(R (R Z1367 u31 31) u59 59),(R Z2297 u61 61),Z3575⟩,⟨Z777,Z1536,Z2512,Z3787⟩,⟨(R u18 Z986 18),(R u69 Z1887 69),(R Z2801 u120 120),Z3930⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),Z4058,(R u69 (R u65 Z232 65) 69),(R u69 (R u65 Z232 65) 69)⟩,(R (R Z1234 u96 96) u120 120),(R u34 Z2132 34),Z3335⟩,⟨Z588,Z1404,Z2342,Z3617⟩,⟨(R u32 Z796 32),(R u34 (R u1 Z1666 1) 34),Z2610,Z3831⟩,⟨(R Z1044 u5 5),(R u98 Z1937 98),Z2946,Z3951⟩⟩,⟨⟨⟨Z309,Z4105,Z309,Z309⟩,Z1274,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3456⟩,⟨Z622,(R Z1446 u96 96),Z2371,Z3668⟩,⟨(R u82 Z906 82),(R u107 Z1777 107),Z2656,Z3880⟩,⟨(R u18 Z1083 18),(R Z1984 u55 55),Z2995,(R Z3973 u79 79)⟩⟩,⟨⟨⟨Z401,Z4133,Z401,Z401⟩,(R u82 Z1322 82),(R u107 Z2254 107),Z3517⟩,⟨Z713,(R (R Z1495 u95 95) u125 125),Z2446,Z3735⟩,⟨Z941,(R u98 Z1836 98),Z2732,Z3909⟩,⟨Z1135,(R u56 Z2025 56),(R u128 Z3109 128),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4042,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u56 (R u32 Z1191 32) 56),(R Z2088 u43 43),(R u128 (R (R Z3316 u96 96) u120 120) 128)⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R Z4157 u62 62),(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,Z1381,Z2307,Z3589⟩,⟨Z781,(R Z1549 u96 96),(R (R Z2539 u81 81) u97 97),Z3799⟩,⟨(R u82 Z1000 82),(R u69 Z1894 69),(R u56 Z2872 56),Z3934⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),Z4063,(R u69 (R u65 Z239 65) 69),(R u69 (R u65 Z239 65) 69)⟩,Z1241,(R u98 Z2151 98),Z3382⟩,⟨Z597,(R u32 Z1412 32),Z2357,Z3632⟩,⟨Z821,(R u34 (R Z1729 u2 2) 34),(R (R Z2620 u55 55) u59 59),Z3837⟩,⟨(R u69 Z1052 69),(R u98 Z1944 98),(R (R Z2959 u123 123) u125 125),Z3956⟩⟩,⟨⟨⟨Z320,Z4109,Z320,Z320⟩,Z1288,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3464⟩,⟨Z634,Z1455,Z2377,Z3684⟩,⟨(R u82 Z912 82),(R (R Z1795 u67 67) u97 97),Z2682,Z3884⟩,⟨(R u18 Z1094 18),(R Z2006 u111 111),Z3015,(R Z3978 u79 79)⟩⟩,⟨⟨⟨Z405,Z4138,Z405,Z405⟩,(R u82 Z1329 82),(R u107 Z2258 107),Z3536⟩,⟨Z718,Z1500,(R Z2458 u64 64),Z3749⟩,⟨Z961,(R u98 Z1841 98),(R (R Z2747 u119 119) u125 125),Z3913⟩,⟨(R (R Z1154 u31 31) u55 55),Z2039,(R u128 Z3115 128),Z4020⟩⟩⟩,⟨⟨⟨⟨Z187,Z4047,Z187,Z187⟩,(R u32 Z1199 32),(R u107 Z2102 107),Z3320⟩,⟨⟨Z518,Z4165,Z518,Z518⟩,(R (R Z1392 u95 95) u123 123),(R Z2324 u111 111),Z3596⟩,⟨Z786,(R u32 Z1618 32),(R u34 (R u18 Z2561 18) 34),Z3806⟩,⟨(R u82 Z1010 82),(R u34 Z1906 34),(R (R u56 (R Z2881 u55 55) 56) u64 64),(R Z3939 u62 62)⟩⟩,⟨⟨⟨(R u69 Z277 69),Z4085,(R u69 Z277 69),(R u69 Z277 69)⟩,Z1251,(R u98 Z2160 98),Z3397⟩,⟨Z613,Z1424,Z2362,Z3641⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1740 98),(R (R Z2641 u119 119) u123 123),Z3849⟩,⟨(R u69 Z1059 69),Z1955,Z2965,(R Z3961 u79 79)⟩⟩,⟨⟨⟨Z336,Z4124,Z336,Z336⟩,(R u18 Z1299 18),Z2240,Z3489⟩,⟨(R u69 Z653 69),(R (R Z1470 u31 31) u61 61),Z2381,Z3696⟩,⟨Z922,(R u34 Z1802 34),Z2700,Z3896⟩,⟨(R u82 Z1113 82),Z2011,Z3085,Z3983⟩⟩,⟨⟨⟨(R u1 Z420 1),Z4142,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1337,Z2267,Z3542⟩,⟨Z722,Z1506,(R u128 Z2473 128),Z3761⟩,⟨(R (R Z969 u67 67) u81 81),Z1866,Z2753,Z3918⟩,⟨(R Z1176 u95 95),Z2046,(R u128 Z3214 128),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z4053,(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,Z1214,(R u34 Z2122 34),Z3325⟩,⟨(R u107 Z548 107),(R u32 Z1399 32),Z2329,Z3613⟩,⟨(R u32 Z791 32),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R u98 (R u82 Z2587 82) 98),Z3823⟩,⟨Z1023,(R u34 Z1918 34),(R (R Z2933 u59 59) u61 61),Z3944⟩⟩,⟨⟨⟨Z300,Z4097,Z300,Z300⟩,Z1260,(R u107 Z2198 107),Z3437⟩,⟨Z617,Z1436,Z2367,Z3651⟩,⟨(R u18 Z886 18),Z1752,Z2647,Z3861⟩,⟨(R u69 Z1069 69),Z1971,(R Z2990 u62 62),(R Z3967 u79 79)⟩⟩,⟨⟨⟨Z378,Z4128,Z378,Z378⟩,(R u18 Z1306 18),(R Z2247 u43 43),Z3496⟩,⟨Z671,Z1479,(R u63 Z2396 63),Z3706⟩,⟨Z936,(R u98 Z1826 98),(R (R Z2721 u55 55) u61 61),Z3902⟩,⟨(R u82 Z1120 82),(R u56 Z2017 56),(R (R Z3093 u59 59) u64 64),Z3999⟩⟩,⟨⟨⟨(R u1 Z426 1),Z4148,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1355,Z2281,Z3560⟩,⟨(R Z747 u31 31),Z1532,(R Z2483 u111 111),Z3765⟩,⟨(R u18 Z981 18),Z1880,Z2787,Z3923⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2060 u120 120),(R u128 Z3218 128),Z4031⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z99 1),Z4038,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u32 Z1187 32),Z2070,(R u128 (R u127 Z3291 127) 128)⟩,⟨⟨Z497,Z4153,Z497,Z497⟩,Z1369,(R Z2299 u61 61),Z3578⟩,⟨Z778,Z1545,Z2525,Z3789⟩,⟨(R u82 Z997 82),(R u69 Z1888 69),(R Z2802 u120 120),Z3931⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z4059,(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,Z1235,(R u34 Z2134 34),Z3337⟩,⟨Z590,(R u32 Z1406 32),Z2344,Z3618⟩,⟨(R u32 Z797 32),(R u34 (R u1 Z1668 1) 34),(R (R Z2615 u55 55) u59 59),Z3832⟩,⟨(R Z1046 u5 5),(R u98 Z1938 98),Z2947,Z3952⟩⟩,⟨⟨⟨Z310,Z4106,Z310,Z310⟩,(R (R Z1282 u73 73) u81 81),(R (R u107 Z2218 107) u111 111),Z3460⟩,⟨Z628,Z1447,Z2374,Z3670⟩,⟨(R u82 Z907 82),Z1778,(R u56 Z2665 56),Z3881⟩,⟨(R u18 Z1087 18),Z1985,Z2997,(R Z3974 u79 79)⟩⟩,⟨⟨⟨Z402,Z4134,Z402,Z402⟩,(R u82 Z1323 82),(R u107 Z2255 107),Z3519⟩,⟨Z715,(R (R Z1496 u95 95) u125 125),Z2448,Z3738⟩,⟨Z948,(R u98 Z1837 98),Z2733,Z3910⟩,⟨Z1141,(R u56 Z2028 56),(R u128 Z3110 128),(R Z4015 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4043,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u56 Z1192 56),(R u107 Z2091 107),Z3317⟩,⟨⟨Z512,Z4159,Z512,Z512⟩,(R (R Z1389 u95 95) u123 123),Z2309,Z3591⟩,⟨(R u32 Z783 32),(R Z1550 u96 96),(R u34 (R u18 Z2551 18) 34),Z3800⟩,⟨(R u82 Z1007 82),(R u69 Z1898 69),(R u56 Z2875 56),Z3935⟩⟩,⟨⟨⟨(R u69 Z244 69),(R Z4064 u62 62),(R u69 Z244 69),(R u69 Z244 69)⟩,Z1242,(R u98 Z2152 98),Z3384⟩,⟨Z599,(R u32 Z1413 32),Z2358,Z3633⟩,⟨(R (R Z826 u79 79) u96 96),(R u98 Z1735 98),Z2623,Z3842⟩,⟨Z1053,(R u98 Z1948 98),(R (R Z2960 u123 123) u125 125),Z3958⟩⟩,⟨⟨⟨(R Z323 u5 5),Z4111,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u18 Z1290 18),Z2223,Z3465⟩,⟨(R Z639 u5 5),Z1464,Z2378,Z3686⟩,⟨(R u82 Z914 82),Z1799,Z2693,Z3885⟩,⟨(R u82 Z1103 82),(R (R Z2008 u111 111) u119 119),Z3016,(R Z3979 u79 79)⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4139,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u82 Z1331 82),(R u107 Z2259 107),Z3538⟩,⟨Z719,(R u32 Z1501 32),(R Z2459 u64 64),Z3756⟩,⟨(R (R Z964 u67 67) u81 81),Z1852,(R (R Z2748 u119 119) u125 125),Z3915⟩,⟨(R (R Z1155 u31 31) u55 55),Z2041,(R u128 Z3116 128),Z4022⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4048,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u56 (R u32 Z1200 32) 56),(R (R Z2115 u73 73) u97 97),Z3321⟩,⟨⟨Z524,(R Z4166 u62 62),Z524,Z524⟩,(R (R Z1393 u95 95) u123 123),(R (R Z2325 u111 111) u125 125),Z3602⟩,⟨(R u32 Z787 32),(R u32 Z1620 32),(R u98 (R u82 Z2577 82) 98),Z3813⟩,⟨(R u82 Z1011 82),(R u34 Z1910 34),(R (R u56 (R Z2883 u55 55) 56) u64 64),(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R u69 Z282 69),Z4087,(R u69 Z282 69),(R u69 Z282 69)⟩,Z1254,(R u98 Z2161 98),Z3405⟩,⟨Z614,Z1428,Z2363,Z3642⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1742 98),(R (R Z2642 u119 119) u123 123),Z3854⟩,⟨(R u69 Z1063 69),Z1958,Z2968,(R Z3963 u79 79)⟩⟩,⟨⟨⟨(R u69 Z342 69),Z4125,(R u69 Z342 69),(R u69 Z342 69)⟩,(R u18 Z1302 18),Z2241,Z3491⟩,⟨Z654,(R (R Z1471 u31 31) u61 61),(R u63 Z2385 63),Z3697⟩,⟨Z924,(R u34 Z1810 34),Z2706,(R Z3897 u79 79)⟩,⟨(R u82 Z1114 82),Z2013,Z3086,Z3985⟩⟩,⟨⟨⟨(R u1 Z421 1),Z4143,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1341,Z2269,Z3543⟩,⟨Z723,(R u32 Z1512 32),(R u128 Z2475 128),Z3762⟩,⟨Z970,(R Z1874 u5 5),(R u56 Z2756 56),(R Z3919 u79 79)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2052,(R u128 Z3215 128),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z4055,(R u69 (R u65 Z226 65) 69),(R u69 (R u65 Z226 65) 69)⟩,(R (R Z1230 u96 96) u120 120),(R u34 Z2125 34),Z3327⟩,⟨(R (R (R Z559 u67 67) u73 73) u79 79),(R u32 Z1400 32),Z2330,Z3614⟩,⟨Z792,(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2594,Z3826⟩,⟨Z1027,(R u34 Z1922 34),(R (R Z2934 u59 59) u61 61),Z3945⟩⟩,⟨⟨⟨Z305,Z4099,Z305,Z305⟩,Z1262,(R u107 Z2200 107),Z3439⟩,⟨Z618,Z1440,Z2368,Z3661⟩,⟨(R u18 Z887 18),Z1765,(R u56 Z2652 56),Z3866⟩,⟨Z1076,(R Z1979 u55 55),(R Z2991 u62 62),(R Z3969 u79 79)⟩⟩,⟨⟨⟨Z392,Z4130,Z392,Z392⟩,Z1311,(R u107 Z2250 107),Z3498⟩,⟨Z694,Z1481,(R u63 Z2398 63),Z3726⟩,⟨Z937,(R u98 Z1827 98),(R (R Z2722 u55 55) u61 61),Z3904⟩,⟨(R u82 Z1121 82),(R u56 Z2019 56),(R (R Z3094 u59 59) u64 64),Z4005⟩⟩,⟨⟨⟨Z429,Z4149,Z429,Z429⟩,(R (R Z1363 u31 31) u59 59),Z2283,Z3564⟩,⟨(R Z748 u31 31),Z1533,Z2488,Z3773⟩,⟨(R u18 Z982 18),Z1881,Z2788,Z3924⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2061 u120 120),(R u128 Z3219 128),Z4032⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
