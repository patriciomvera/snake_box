import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 132503030800529) (lf 1859683) (lf 3514795)) (node (lf 10035244958226898321416) (lf 8120639529) (lf 129758144315562) (lf 113259361976336)) (node (lf 120409073868939) (lf 13893181639) (lf 139104664576213) (lf 15436374118)) (node (lf 7046766631) (lf 62127843418129) (lf 3227941) (lf 136354877866086))) (node (node (lf 10134610055) (lf 133603213615283) (lf 56631493189671) (lf 3391851)) (node (lf 14161436819) (lf 1414163272302936090) (lf 132507057873069) (lf 113259898847256)) (node (lf 1302679) (lf 7047159881) (lf 136905574121656) (lf 126456051843126)) (node (lf 58827831877675) (lf 14698569875) (lf 3522863) (lf 58827831877675))) (node (node (lf 5033385995) (lf 16443154611) (lf 66527500754985) (lf 3506547)) (node (lf 10671562903) (lf 8389107741) (lf 16175169768) (lf 119857237147676)) (node (lf 417827) (lf 113813212455051) (lf 8658067569) (lf 13825065027)) (node (lf 7315234829) (lf 14094483606) (lf 3375425) (lf 7315234829))) (node (node (lf 43432789811215) (lf 12416639127) (lf 1117020816129196200) (lf 3539325)) (node (lf 50029725442067) (lf 581699) (lf 134156727894194) (lf 126454441230366)) (node (lf 3691323431) (lf 15906480269) (lf 3514795) (lf 14630559834)) (node (lf 166029477330958) (lf 16980336853) (lf 3359055) (lf 166029477330958)))) (node (node (node (lf 1204363) (lf 32439284441139) (lf 106994141370980030466244642) (lf 3342691)) (node (lf 1204243) (lf 136901614297241) (lf 68727060930667) (lf 128652524994576)) (node (lf 1279055281468424204) (lf 13490512007) (lf 139104933028021) (lf 16107462768)) (node (lf 89464347826477860678582280) (lf 1728595) (lf 3162407) (lf 136355146301546))) (node (node (lf 13355901063) (lf 6863008549520194945170) (lf 1612345298024710182) (lf 3309933)) (node (lf 86321931657363) (lf 12550758555) (lf 139104396091597) (lf 128653061865496)) (node (lf 1302685) (lf 127556839325832) (lf 2072701) (lf 136351656640566)) (node (lf 90068884532266470469812234) (lf 1744981) (lf 3359031) (lf 90068884532266470469812234))) (node (node (lf 13624270987) (lf 1499191) (lf 108807751456828358694338600) (lf 3342709)) (node (lf 12282159251) (lf 1135011022429913244) (lf 132506990739632) (lf 131951865233436)) (node (lf 1466531) (lf 120410416439435) (lf 1056881) (lf 16107044931)) (node (lf 12685025453) (lf 1558297154224275530) (lf 3506497) (lf 12685025453))) (node (node (lf 5301723147) (lf 828762948696850582) (lf 58830516477995) (lf 3441023)) (node (lf 32437673615371) (lf 630857) (lf 2007157) (lf 136350046027806)) (node (lf 6912663591) (lf 12322848423588720623686) (lf 3457297) (lf 133055537627226)) (node (lf 7583703085) (lf 16980336797) (lf 3244369) (lf 7583703085)))) (node (node (node (lf 1543626759) (lf 32439284424723) (lf 133056612294818) (lf 3457383)) (node (lf 3422773267) (lf 1116994424628740248) (lf 68726792478765) (lf 138548129792016)) (node (lf 1302559) (lf 15503777927) (lf 1135043461982617780) (lf 16644333688)) (node (lf 12416589993) (lf 12470404363979179180050) (lf 3195179) (lf 138554572243056))) (node (node (lf 9740205152083657170950) (lf 3825639475) (lf 1044962122311188646) (lf 3408241)) (node (lf 30238247673875) (lf 4094124077) (lf 1135037413930401964) (lf 138548666662936)) (node (lf 10537345169) (lf 58829979639883) (lf 1711438235534524476) (lf 119859250413626)) (node (lf 837764100167843978) (lf 1745107) (lf 3506487) (lf 837764100167843978))) (node (node (lf 7453250302387237781643) (lf 30239992635415) (lf 132506789404841) (lf 3424633)) (node (lf 1253401) (lf 1499295) (lf 1666395641519816786) (lf 10603487262)) (node (lf 1384611) (lf 1053955576194228362) (lf 3227907) (lf 119860592590926)) (node (lf 15906218125) (lf 12765570287405265141786) (lf 3195205) (lf 15906218125))) (node (node (lf 5301854223) (lf 3825655849) (lf 1630361895557480490) (lf 83572547584016)) (node (lf 50031738707979) (lf 1679561) (lf 68727329415221) (lf 12482723875)) (node (lf 127005875314855) (lf 13893189830) (lf 3359007) (lf 15704342629)) (node (lf 925745) (lf 1679517) (lf 3293523) (lf 925745)))) (node (node (node (lf 4764917767) (lf 92484965266054652776169490) (lf 958565) (lf 3211625)) (node (lf 10403111059) (lf 33539064487963) (lf 110016824868412175078228012) (lf 10939990040)) (node (lf 1288081172555022350) (lf 5973286983) (lf 13872528070710125199416) (lf 12214362166)) (node (lf 15637881001) (lf 14295916691) (lf 3408175) (lf 15637881001))) (node (node (lf 1812062219) (lf 3825639445) (lf 66528037642343) (lf 3359091)) (node (lf 30238650327047) (lf 4094074909) (lf 13577380161132188991568) (lf 100066027552796)) (node (lf 86871888822416) (lf 99740291179273090748661770) (lf 139104597409980) (lf 131953878499386)) (node (lf 7315234859) (lf 1720518) (lf 3506491) (lf 7315234859))) (node (node (lf 1171471) (lf 1396146124410372118) (lf 136905372803241) (lf 3375485)) (node (lf 17044376608787) (lf 175930450870328) (lf 134706483716307) (lf 10603749406)) (node (lf 1482921) (lf 7315529805) (lf 3326211) (lf 131955220676686)) (node (lf 3288653839) (lf 1794261) (lf 3211591) (lf 3288653839))) (node (node (lf 711647915559436422) (lf 66524279136281) (lf 129207851638955) (lf 10939924496)) (node (lf 120407060603019) (lf 1630279) (lf 112434676557187076642734132) (lf 14630469667)) (node (lf 1035920284480454790) (lf 113813011087502) (lf 3490079) (lf 16912449637)) (node (lf 3288670225) (lf 1135026967093543068) (lf 3473755) (lf 3288670225))))) (node (node (node (node (lf 1138823) (lf 97318323159184) (lf 63229100089443) (lf 3162467)) (node (lf 10035389090457605750792) (lf 8120639513) (lf 1062978719843958954) (lf 119856431841296)) (node (lf 8043492070650799079562) (lf 127007486189767) (lf 139104664576181) (lf 15704342563)) (node (lf 3825606697) (lf 62127843385361) (lf 3260709) (lf 138553901154406))) (node (node (lf 11208351879) (lf 133603213631667) (lf 1612345848116297798) (lf 3457387)) (node (lf 7748434236364146507923) (lf 1414162721943142426) (lf 139104127639757) (lf 119856968712216)) (node (lf 1302671) (lf 15638012103) (lf 16712106168) (lf 128655075131446)) (node (lf 3959775243) (lf 16309182611) (lf 3162419) (lf 3959775243))) (node (node (lf 13624254603) (lf 12685090997) (lf 66528037642313) (lf 3539315)) (node (lf 10268893319) (lf 95509714816837451367415836) (lf 132506990739632) (lf 10469810204)) (node (lf 811043) (lf 129207314784459) (lf 1056893) (lf 14630469699)) (node (lf 11879686315) (lf 66526426865689) (lf 3408193) (lf 11879686315))) (node (node (lf 5301739535) (lf 12282388631) (lf 1117024664621220008) (lf 3359103)) (node (lf 50031738724379) (lf 614467) (lf 134156727763122) (lf 128653464518686)) (node (lf 6912548903) (lf 1695823) (lf 3547567) (lf 126458467762266)) (node (lf 166029074677774) (lf 14698586269) (lf 3457359) (lf 166029074677774)))) (node (node (node (lf 1335435) (lf 63225610018867) (lf 133606435250403) (lf 3359079)) (node (lf 1812127763) (lf 136901614280857) (lf 62129722712141) (lf 131951059927056)) (node (lf 1286299) (lf 15503843527) (lf 136905641074869) (lf 16241279011)) (node (lf 11879653543) (lf 63228026200147) (lf 3309863) (lf 138554169589866))) (node (node (lf 13356032135) (lf 8929043885775664726162) (lf 128108608643271) (lf 3342701)) (node (lf 954862087519248530) (lf 846779546229620890) (lf 139104396091565) (lf 131951596797976)) (node (lf 10671562897) (lf 1663051) (lf 68727329366077) (lf 138550679928886)) (node (lf 129205167038635) (lf 5973385299) (lf 3408183) (lf 129205167038635))) (node (node (lf 11476885643) (lf 31339772796967) (lf 108807751488355205353373736) (lf 3252619)) (node (lf 12282224791) (lf 1135011022429847708) (lf 1990771) (lf 133051376877596)) (node (lf 1859747) (lf 129206509461643) (lf 3162371) (lf 16241279043)) (node (lf 11879686285) (lf 1558297154224275482) (lf 3522881) (lf 11879686285))) (node (node (lf 2080497671) (lf 1515577) (lf 1630362445917470794) (lf 3473791)) (node (lf 50029859659787) (lf 827469) (lf 68727597867123) (lf 138549069316126)) (node (lf 6912532487) (lf 12322848423588720623630) (lf 3211543) (lf 136354072559706)) (node (lf 401449) (lf 2072789) (lf 3342673) (lf 401449)))) (node (node (node (lf 2617368583) (lf 63225878470707) (lf 827491) (lf 3506535)) (node (lf 5570256915) (lf 1116994424628641944) (lf 68727060930637) (lf 85772107743256)) (node (lf 17044242358287) (lf 1035941177416278150) (lf 2039929) (lf 16912449571)) (node (lf 11879653513) (lf 12470512450370236071954) (lf 3244331) (lf 136355683172466))) (node (node (lf 756688309946753158) (lf 4094074931) (lf 127558852591782) (lf 3457393)) (node (lf 17044108140551) (lf 4094124061) (lf 1135039063399170220) (lf 86871887822876)) (node (lf 1286297) (lf 50033081278475) (lf 1711438235534458940) (lf 12483076154)) (node (lf 1417261) (lf 16443416787) (lf 3522871) (lf 1417261))) (node (node (lf 95117487743115) (lf 1396146674501828646) (lf 136904835915977) (lf 3449251)) (node (lf 12416393367) (lf 12483739806) (lf 1666395641519816754) (lf 10940039198)) (node (lf 1417379) (lf 1053962173263995018) (lf 3260675) (lf 13825253454)) (node (lf 8707709976289488486540) (lf 14698569931) (lf 3227973) (lf 8707709976289488486540))) (node (node (lf 113809185431691) (lf 3825655833) (lf 130307900334283) (lf 85771570872336)) (node (lf 85232590957988797898440714) (lf 1745097) (lf 68727597867093) (lf 12483584058)) (node (lf 127004935774343) (lf 113813011087502) (lf 3408159) (lf 16107044965)) (node (lf 7583703057) (lf 2072733) (lf 3359067) (lf 7583703057)))) (node (node (node (lf 4765048839) (lf 92487031301390908245950482) (lf 1892455) (lf 3309929)) (node (lf 12013723795) (lf 33539064422427) (lf 110016824881924623227781164) (lf 100065759117336)) (node (lf 10551960965571011592206) (lf 7047028807) (lf 13872528070710125068344) (lf 113261912113206)) (node (lf 15637749897) (lf 133605361361107) (lf 3440943) (lf 15637749897))) (node (node (lf 2885804043) (lf 12416622771) (lf 62129454243913) (lf 3391859)) (node (lf 10256632912558071889926) (lf 8389107765) (lf 13577380161132188991536) (lf 102265050841116)) (node (lf 1335331) (lf 99740291233316286277107722) (lf 1056863) (lf 133053390143546)) (node (lf 4094042157) (lf 14094483606) (lf 3522875) (lf 4094042157))) (node (node (lf 17043571204107) (lf 12416639155) (lf 132506789159081) (lf 3391869)) (node (lf 17044376608779) (lf 175930450870320) (lf 134706483585203) (lf 113260301500446)) (node (lf 1482925) (lf 1679563) (lf 3350935) (lf 133054732320846)) (node (lf 2886000655) (lf 1794253) (lf 3342663) (lf 2886000655))) (node (node (lf 927828394321764490) (lf 3825639449) (lf 129758144512202) (lf 100065222246416)) (node (lf 120409073885339) (lf 56630151028807) (lf 139104933028083) (lf 14631067738)) (node (lf 1384489) (lf 62127843434573) (lf 3522847) (lf 128658296356966)) (node (lf 7583703081) (lf 6376087631) (lf 3490139) (lf 7583703081))))) (node (node (node (node (lf 1204359) (lf 131953275011240) (lf 106993846205060452603936802) (lf 3260771)) (node (lf 11879456911) (lf 136901614297269) (lf 129207784521898) (lf 9664503824)) (node (lf 1286173) (lf 113812943986823) (lf 134706483601589) (lf 15704809578)) (node (lf 7046832169) (lf 12396576851988690042896) (lf 3309861) (lf 131957099724906))) (node (node (lf 13355835527) (lf 133602945163411) (lf 1612345848116297766) (lf 3178861)) (node (lf 1220629) (lf 12685107371) (lf 139104127639725) (lf 10201374744)) (node (lf 10671595673) (lf 13490512009) (lf 16712007864) (lf 131953610063926)) (node (lf 7181131819) (lf 133605361344659) (lf 3277107) (lf 7181131819))) (node (node (lf 10403045515) (lf 16443187381) (lf 66528037642281) (lf 3277173)) (node (lf 12282175639) (lf 139100906021045) (lf 16175169712) (lf 126454307012636)) (node (lf 1368227) (lf 129206375243915) (lf 8658034801) (lf 15435874371)) (node (lf 12684992683) (lf 66526426767385) (lf 3440961) (lf 12684992683))) (node (node (lf 2080497675) (lf 100617327796375) (lf 1925227) (lf 3383707)) (node (lf 32437673615379) (lf 680003) (lf 1099011914909499570) (lf 131951999451166)) (node (lf 56628540153895) (lf 44535523139655) (lf 3383707) (lf 128657491050586)) (node (lf 1450033) (lf 16980336845) (lf 3490127) (lf 1450033)))) (node (node (node (lf 1335443) (lf 63225878454323) (lf 128658297348258) (lf 3408231)) (node (lf 3422740499) (lf 136901614182553) (lf 62129722712109) (lf 133050571571216)) (node (lf 1286285) (lf 13893165191) (lf 1117027414004367540) (lf 16241680498)) (node (lf 12416524455) (lf 63227623530515) (lf 3424553) (lf 133057014022256))) (node (node (lf 1122313) (lf 8929061900174174208146) (lf 127558852821190) (lf 3285391)) (node (lf 1237015) (lf 1548349) (lf 132507057627309) (lf 133051108442136)) (node (lf 1302681) (lf 50033081294923) (lf 1711438235534524524) (lf 12482797626)) (node (lf 129204227498123) (lf 7852433491) (lf 3424567) (lf 129204227498123))) (node (node (lf 13624369291) (lf 31339772796951) (lf 136905372803303) (lf 3375481)) (node (lf 12282159239) (lf 1532087) (lf 64329148555347) (lf 136349911810076)) (node (lf 368681) (lf 129207314768011) (lf 3187075) (lf 16643981379)) (node (lf 15906250925) (lf 1558297154224209946) (lf 3547567) (lf 15906250925))) (node (node (lf 43432789794823) (lf 3825655861) (lf 1630362445917470762) (lf 3506559)) (node (lf 50031738740763) (lf 827477) (lf 66528306159701) (lf 12214255651)) (node (lf 56628540137479) (lf 12322848423588720590862) (lf 3244315) (lf 138553095848026)) (node (lf 7583703081) (lf 1745053) (lf 3162451) (lf 7583703081)))) (node (node (node (lf 4764852231) (lf 63225610002451) (lf 860261) (lf 3539303)) (node (lf 5570453523) (lf 1531963) (lf 68727060930605) (lf 86871619387416)) (node (lf 1288081172555055126) (lf 1646665) (lf 66528306077785) (lf 16912769148)) (node (lf 15637815465) (lf 14698586323) (lf 3309867) (lf 138554706460786))) (node (node (lf 900812294652502150) (lf 7852171315) (lf 127008761233574) (lf 3482023)) (node (lf 30238650343447) (lf 8389107771) (lf 1974385) (lf 10469269532)) (node (lf 1286289) (lf 58829174300683) (lf 14020102025498824900668) (lf 126456320278586)) (node (lf 3288703019) (lf 2007253) (lf 3359035) (lf 3288703019))) (node (node (lf 112709673787531) (lf 1396146674501828630) (lf 136904835915945) (lf 3187075)) (node (lf 828746454143238280) (lf 4094107697) (lf 1666395641519685682) (lf 100066161770526)) (node (lf 1482915) (lf 5436448843) (lf 3285391) (lf 126457662455886)) (node (lf 3288686631) (lf 14698504347) (lf 3293509) (lf 3288686631))) (node (node (lf 113809185431687) (lf 8120639543) (lf 130307900334251) (lf 86871082516496)) (node (lf 102814874558611) (lf 1745101) (lf 68727597867061) (lf 13825064995)) (node (lf 127005875298439) (lf 13893189774) (lf 3440927) (lf 16241279077)) (node (lf 3288702993) (lf 16980287645) (lf 3391835) (lf 3288702993)))) (node (node (node (lf 11208302727) (lf 92487031319405306755432466) (lf 57731273482279) (lf 3342697)) (node (lf 14161207443) (lf 1414163272303001642) (lf 139104396091627) (lf 102264782405656)) (node (lf 1302683) (lf 5973352521) (lf 13872528070709319761976) (lf 119858981978166)) (node (lf 1400875) (lf 133604958691475) (lf 3457327) (lf 1400875))) (node (node (lf 5033287691) (lf 12685058227) (lf 62129454243881) (lf 3424627)) (node (lf 87421443301523) (lf 4094009373) (lf 13577380161132188794928) (lf 10469531676)) (node (lf 319523) (lf 120410416455883) (lf 25636634718) (lf 136351925076026)) (node (lf 7315267629) (lf 1720470) (lf 3277117) (lf 7315267629))) (node (node (lf 17043571204103) (lf 101717107957927) (lf 136904835670185) (lf 3416479)) (node (lf 32437673631771) (lf 175930450837552) (lf 133605898215603) (lf 119857371365406)) (node (lf 98967590600866) (lf 15906480331) (lf 3449251) (lf 136353267253326)) (node (lf 166029477363750) (lf 2072795) (lf 3293515) (lf 166029477363750))) (node (node (lf 927828394321764486) (lf 8120639541) (lf 129758144512170) (lf 102264245534736)) (node (lf 120407194820747) (lf 12027628456416746422278) (lf 136905641320661) (lf 1335397)) (node (lf 3288670247) (lf 62127843434569) (lf 3178789) (lf 131956831289446)) (node (lf 7583703057) (lf 6376087583) (lf 3539291) (lf 7583703057))))) (node (node (node (node (lf 1335431) (lf 1466419) (lf 106994141352965631956762658) (lf 3309923)) (node (lf 792713258540826760) (lf 136901614297257) (lf 1941613) (lf 126453501706256)) (node (lf 1279055281468424212) (lf 15503794375) (lf 139104933028053) (lf 16107044899)) (node (lf 7046897705) (lf 12396716465226405969936) (lf 3326245) (lf 133056611369066))) (node (node (lf 11208417415) (lf 133603213598867) (lf 1612345848116068390) (lf 3244397)) (node (lf 15944596496403) (lf 12550824107) (lf 130307900154029) (lf 126454038577176)) (node (lf 10671595665) (lf 15638012041) (lf 136905574121656) (lf 133053121708086)) (node (lf 7181000715) (lf 1089990970819895442) (lf 3309875) (lf 7181000715))) (node (node (lf 11476787339) (lf 9002857885867424759956) (lf 108807456308923179341512744) (lf 3309941)) (node (lf 10671546515) (lf 139100906021037) (lf 16175136944) (lf 128653330300956)) (node (lf 1400995) (lf 129207314800843) (lf 1056889) (lf 15704342595)) (node (lf 15906218155) (lf 1794139) (lf 3473729) (lf 15906218155))) (node (node (lf 43432789794827) (lf 12282290327) (lf 59930564976683) (lf 3408255)) (node (lf 50029859659795) (lf 811075) (lf 133605831098546) (lf 133051511095326)) (node (lf 3691307015) (lf 43435743043599) (lf 3293449) (lf 131956025983066)) (node (lf 401453) (lf 14698520733) (lf 3539279) (lf 401453)))) (node (node (node (lf 89070240874630) (lf 63225475784723) (lf 133056343859362) (lf 3424615)) (node (lf 5570224147) (lf 833265998702641304) (lf 68726792478797) (lf 136349106503696)) (node (lf 1548445) (lf 127007486173319) (lf 1135041812513849524) (lf 16643981347)) (node (lf 15637749927) (lf 63228026183699) (lf 3162411) (lf 136355548954736))) (node (node (lf 22541666230281) (lf 1482805) (lf 127558852821158) (lf 3375473)) (node (lf 17044108140563) (lf 4094124085) (lf 1080994218401956012) (lf 136349643374616)) (node (lf 1302673) (lf 58829174317131) (lf 14020102025498824900668) (lf 113262180548666)) (node (lf 129205167022219) (lf 7852466261) (lf 3473719) (lf 129205167022219))) (node (node (lf 13624500363) (lf 31339772698647) (lf 132506789404873) (lf 3408249)) (node (lf 6715326495144419672198) (lf 1532063) (lf 64329148424243) (lf 138548935098396)) (node (lf 10773348927599370633250) (lf 981897982156300426) (lf 3195139) (lf 16912449603)) (node (lf 15906349229) (lf 1558295504352788506) (lf 3178821) (lf 15906349229))) (node (node (lf 5301723143) (lf 66524279136309) (lf 1630362445917274154) (lf 3539327)) (node (lf 50031738707987) (lf 11953940565911115726914) (lf 66528306159669) (lf 12215148598)) (node (lf 88859811120682653817520134) (lf 12322848423038629232654) (lf 3391773) (lf 15435874405)) (node (lf 401425) (lf 2072781) (lf 3277139) (lf 401425)))) (node (node (node (lf 2617434119) (lf 63225878437907) (lf 893029) (lf 3178857)) (node (lf 12013707411) (lf 33539064487979) (lf 110016382146554406048989228) (lf 10200834072)) (node (lf 1288081172555055118) (lf 5436416071) (lf 13872528070710125199448) (lf 102266795671606)) (node (lf 12416524425) (lf 16309199059) (lf 3359023) (lf 138555109113976))) (node (node (lf 2885787659) (lf 4094107701) (lf 1908841) (lf 3539313)) (node (lf 30238650327059) (lf 68723570860061) (lf 62129722695729) (lf 10940022812)) (node (lf 1253521) (lf 58829979607051) (lf 16980549869) (lf 128655343566906)) (node (lf 4094009387) (lf 14161600663) (lf 3391803) (lf 4094009387))) (node (node (lf 918828892453707914) (lf 1396146674501730326) (lf 136905372803273) (lf 3219847)) (node (lf 1269787) (lf 1441222253529727024) (lf 1666395090623021106) (lf 102265185058846)) (node (lf 1417385) (lf 7315497035) (lf 3293443) (lf 128656685744206)) (node (lf 3288686607) (lf 120410617757850) (lf 3342661) (lf 3288686607))) (node (node (lf 113810124955787) (lf 66524279136297) (lf 130307900137643) (lf 9663963152)) (node (lf 102814874558603) (lf 14228750536) (lf 112434676543674628493180980) (lf 13825761358)) (node (lf 819747502366670982) (lf 13893157006) (lf 3473695) (lf 16643981413)) (node (lf 7583703085) (lf 16980222109) (lf 3440987) (lf 7583703085)))) (node (node (node (lf 13355786375) (lf 133602945179827) (lf 57731273252903) (lf 3359083)) (node (lf 14161240211) (lf 1414163272303001626) (lf 132507057873101) (lf 10201096216)) (node (lf 10671546511) (lf 7047094345) (lf 16712106216) (lf 12214640694)) (node (lf 7181017131) (lf 16309248211) (lf 3506479) (lf 7181017131))) (node (node (lf 2885902347) (lf 12148170901) (lf 66527500755017) (lf 3473779)) (node (lf 10268893331) (lf 8389107757) (lf 13577380161131920359472) (lf 113260167282716)) (node (lf 352291) (lf 129206509478091) (lf 8658067577) (lf 138550948364346)) (node (lf 7315365933) (lf 1622166) (lf 3350935) (lf 7315365933))) (node (node (lf 2080514063) (lf 101717107957911) (lf 1080992019110232232) (lf 3441021)) (node (lf 50029859676187) (lf 1441222253529727024) (lf 134156727894226) (lf 10604027934)) (node (lf 1368103) (lf 1941709) (lf 3482023) (lf 138552290541646)) (node (lf 166029477363726) (lf 1794205) (lf 3342667) (lf 166029477363726))) (node (node (lf 1187857) (lf 3825541145) (lf 1062978719843958954) (lf 9664225296)) (node (lf 120409073868947) (lf 12027736542807803314182) (lf 136905641320629) (lf 15435874339)) (node (lf 3825541159) (lf 62127843434513) (lf 3195173) (lf 133056342933606)) (node (lf 132503030833297) (lf 6375989279) (lf 3318163) (lf 132503030833297))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12623ccc39f0771 0xb9c211479b882e 0x50c212479d85c2 0xbe41dc479f827a) (w 0x1e8e02f81de8f43 0x15c2305c6650c15 0x1e9e2e087a58cca 0x194c2cd47a9822a)) (q (w 0x17023d5c60f0b37 0x3b408a47ad8cca 0x1ec602380788f5f 0xb742e5c5630b95) (w 0xb742b085c88f67 0x194c32845c98af2 0x14643dac5c50ca3 0x7f416e47b785ba))) (q (q (w 0x1eee205842c8f73 0x145a3dec6650b2d 0x198c29e47bf8872 0x199433147c18aca) (w 0x16d633285b48f87 0x53c2ea85ff0b09 0x157c30847c585de 0x19323e4c4290f8f)) (q (w 0x1f2e29e87c38f86 0x118a2cbc7ad0b2d 0x841bb47cd831e 0x1f46332862e8f9f) (w 0x189a3e9c5630af5 0x126624c85810c96 0x11ea3eac16903b9 0x1ef431747d789b2)))) (q (q (q (w 0x1f6e0f882dc8fb3 0x19ba336c66d0a79 0x15ee2bd853d0ac6 0x1f762ce86350aed) (w 0xefa3efc2b30d91 0x3b408b47e18186 0x1f960d281de8fc7 0x1f9e0a48227001d)) (q (w 0x15f42d1c6550b45 0x94a3f4c14f0436 0xad416b47eb84ea 0x7b422284ba8fdb) (w 0x1fbe3ee811683db 0x14e23f8c23b0451 0x17023f9c1c5038e 0x127426047f58b6a))) (q (q (w 0x1fe627d84e28fef 0x1fee16d87a70231 0x178a3fec5650cb1 0x18042f245e38c6a) (w 0x15762ae85ac8bcb 0x170a2b8c7fd0ae1 0xb6c3ffc65b0cba 0x200e33285f29003)) (q (w 0x16da2dcc5610b71 0x201e2b988058cba 0x3a2dcc5b90bf5 0x200c32c46fb8df6) (w 0x202e38a800e9013 0xdc2379c6f3001d 0x19a429e480d8616 0xfbc1f582f68cd3))))) (q (q (q (q (w 0x20462af859c901f 0x16a2409c5c703c2 0x95c2e085a98cca 0x205e103829e902b) (w 0x15e412b85610b61 0x1bbe377800e8b63 0x14f42ce86350cd5 0x168240cc1e10b3b)) (q (w 0xf9417b45a18ac6 0x207632e865a9037 0x167a40fc5610af1 0x15862bc81e10ac2) (w 0x160c10e85550b49 0x15e638a815c8aab 0x156e0a7855b0b0d 0x1c5a2c3c4fb0a45))) (q (q (w 0xe841de459f859e 0x126624c814e8e2b 0x11f2410c4fb09c1 0x204c16d48238816) (w 0x209e33285e0904b 0x1ba2414c65d0be9 0x115c407482b8a8e 0x1e42417c525105b)) (q (w 0xdda418c783089a 0x13ec28f48338602 0x20de2f18576906b 0x1e22cdc59b0b59) (w 0x16b61bb83710092 0x20e615a82b30d9d 0x14f416d87ad0cc5 0x1b1241dc2c10cc7)))) (q (q (q (w 0x1cea41ec7350566 0x1daa41fc6cb0566 0x109a420c6e907fa 0xffc3ae48438872) (w 0x172408c48458dd2 0x1bde37b800e8b93 0x2aa423c4030dc5 0xe641de40ab847e)) (q (w 0x5e60a281789093 0x212e0c5818f098d 0x1cd437080dd0d89 0x213e2bd8118909b) (w 0x187a428c55f0c65 0xc3c1bb461f8cca 0xadc0d282a090a7 0xa4c0ac829090ab))) (q (q (w 0xa4e0f782dc8523 0x14ec0f7881305b9 0x21663ec84ba90af 0x18e231ec6530c79) (w 0x64410146658cca 0x14c43ff82d890b7 0x1c740b4876290bb 0x215e0b4885690bf)) (q (w 0x1962430c7ff0a61 0x19742d548638c3e 0x1ff431c45ab8c76 0x14b440e864e8c73) (w 0x19542a5464f8a32 0x53c000857d0ffb 0x219e0cf81a710cb 0x18ea434c4eb0dd1)))))) (q (q (q (q (q (w 0x794262463b8cba 0x21b60d281e290d7 0x1baa437c2750f11 0x165c16d486990d2) (w 0x7bc15a887183be 0x152c00048738a76 0x2074318454b8a9a 0x18c627584d48a9b)) (q (w 0x16662db865d0b31 0x16de13982750d5d 0xb643fac7f50541 0x21de29d82b510eb) (w 0x16ea43cc1a50e79 0x121c29945638ac6 0x21ee0b484288b77 0x16ba207c14b081d))) (q (q (w 0x134242487d8abe 0x124242487f8096 0x9d416e4881808e 0x22160f984be9107) (w 0x1782443c49d08f9 0x157c2e345e18fa2 0x1f4616e855f8c66 0x206a444c21309ad)) (q (w 0xe841eb481b87c2 0x2fc1dd488b81fe 0x223631a86228777 0x94c308c87d0c21) (w 0x84c14f487d8852 0x188632e8620911f 0x1302448c5630539 0x1f640ef4893889e)))) (q (q (q (w 0x10c60af84308fb3 0x17b62e786550bd9 0xf5a44ac4eb0ebd 0x14ec3dc4897868e) (w 0x7c40f7868a8f73 0x226e24485329133 0xbda44ec301077d 0x22741de889f8762)) (q (w 0x228e1cf83d69143 0x183a452c4890979 0x21640f0460f8ca6 0x116022837490b3) (w 0xef2453c3db05ed 0xc041b848a98192 0x22b604c83bc9157 0x1304262819508c1))) (q (q (w 0x22be18683c0832b 0x147c29282450a1d 0x22ce04f83bc9163 0xdd245ac3d9114d) (w 0x184412b48b78246 0x13a428f48b9884e 0x10dc29248bb886e 0x8ec14748bd84d6)) (q (w 0x148c0cc845e917f 0x223423748c18a3e 0x1a6634c800e9187 0x15962b286590a65) (w 0x173a2cdc59b04ad 0x173e17780010ffa 0x826104821110c9 0x8463ae83fb0ed5))))) (q (q (q (q (w 0x1c6a0a8c151001d 0x1a8a3fec71d07f6 0x1382462c6a107f6 0xe7c1de48c78802) (w 0x232e1da84de9193 0xd1c1b848cd8736 0x234622e851e919f 0x66628f81990a45)) (q (w 0x53a469c05f0cf5 0xd6c1eb45558aaa 0x235e32e857291ab 0x13ac29e87c30a35) (w 0x236641486668f87 0x173a46dc53d0792 0xb622e7c32d0666 0x12c246ec5430582))) (q (q (w 0x15942f948df86be 0x122423545658792 0x7c192803491c3 0x1134263401f832e) (w 0x17d646b85f4832f 0x235e19880df0799 0x131c26081cd11bd 0x188c31a85f891bf)) (q (w 0x188e19884710792 0xf02471c0dd0229 0x13402248e58616 0x13443008640808b) (w 0x128c23d404d8bf6 0x88c27048e7867e 0x13a410384e291d3 0x23b62bd87ae91d7)))) (q (q (q (w 0x199a477c6670a79 0x14f432dc65b0cba 0xbba478c52d0ccf 0x98c1de45d78bae) (w 0x23d62bd811491e7 0x23de2fd86010cd9 0x14f247cc7ff0a65 0x23ee31a866b8cd6)) (q (w 0x196e29e865b0a65 0x19ba47ec1af0fcd 0x14f415188ff8ac6 0x240e18983b89203) (w 0x16ca482c5cb11b9 0x95433785b38b9a 0xa41de45cd8a7a 0x941b840298772))) (q (q (w 0x841bc490786ea 0x148a457c8af061a 0xadc14f49098476 0x240e01489029217) (w 0x1efa486c2870a49 0xd7c17b47bf8f96 0x18ce47d8632921f 0x108a47dc397121d)) (q (w 0xcac24249118872 0x10bc0c685249227 0x96c270418d88aa 0x11540b8842e922b) (w 0x13fc10f84e0922f 0x174e2e982ee9233 0x1f3621687cd0869 0xa8a48dc44d0a3d))))))) (q (q (q (q (q (q (w 0x175417742a381da 0x247620084de8bab 0x137c27382410a21 0x24863e5851c923f) (w 0x108c21481810895 0x242648484e28303 0x17ea2f6c5ed05dd 0x4041eb45fb8c02)) (q (w 0x23fe47f853c8c03 0xd3a2f9c7ad0be5 0x1eb623e847b009e 0xf2a47fc8ff053d) (w 0xee246cc53d11b2 0x113426049238616 0x249e0308116924b 0x2aa494c27305b9))) (q (q (w 0x52c2064097812e 0x8b60a4822c8157 0x10420bbc14502ed 0x524115440d8296) (w 0x6c60a381b08457 0x1fc2114c1490451 0x105422344118292 0x13de20c84f6888f)) (q (w 0xcea17fc2e105fd 0xb8c19c433b85c6 0x6a609f81a88673 0x112a224c4150891) (w 0x106427c444b882a 0x8760a0821c89f3 0x86210dc1410435 0x105c24d42198282)))) (q (q (q (w 0x125e20b84968937 0xe4a1c8c2e50721 0x4f40b7439385ca 0xbf617082fc82df) (w 0x1012203c143080d 0x50c20444058286 0x1ebe1fe87ae8813 0x1fa23f8c54503d9)) (q (w 0x4fc43347e98282 0x173e17185ce90cf 0x241dc5431075 0x156400045578aae) (w 0x153e2a780008ab3 0x22a8c5510001 0x15f40a740018aa6 0x15f62bf814e8aa7))) (q (q (w 0x53a2bfc581029d 0x16140a745818b06 0x6262c68188829f 0x14f2177c5d105dd) (w 0x19742b7453d8cde 0x62632981888adf 0x180a2b4c6350ad1 0x19542c445838caa)) (q (w 0x162632a858e8b0b 0x153a2c6c6570b21 0x195c2be454f8cae 0xbbe32b82ee8afb) (w 0x15fa2a8c64b0aa1 0x192c2e9457f8c96 0x164631686048b1f 0x1602000c62d0001))))) (q (q (q (q (w 0x17fc2b345818c5a 0x17462ff85dc8acf 0x155a2e9c5ff0be1 0x17fc2ea45578bfe) (w 0x15662df85588bab 0x3a0a2c145001d 0x52c007415582aa 0x4ee09d800e8297)) (q (w 0x3a0a3c147001d 0x54c00741498292 0x16fe37e800e82a7 0x3a2eec6d3001d) (w 0x1c3400745f18e02 0x180e384800e8bff 0x3a302c6b7001d 0x1c14007462d8e22))) (q (q (w 0x3e33c800e8c6b 0x572003c00702b9 0x340ae400b8016 0x5761738406801b) (w 0x1022202c2e70809 0x104c0ae440785ce 0x1016209840482bb 0x1fb2203c413080d)) (q (w 0x5d411444098a86 0x55c23084c682eb 0x654230c4b1039a 0x194e071890a8c97) (w 0xef232ac25f0821 0x1c0a446578136 0xacc16c465d8016 0x19e61af84c48cdf)))) (q (q (q (w 0x1f12254c4a90329 0x170221fc43f0882 0x155c2d346b78f82 0x1bf61d888ca8da7) (w 0x1c0627083b309cd 0xd4a382c837022d 0xddc1b887098092 0x131c0e684b08e1b)) (q (w 0xafc2ad44b18982 0x15c62b885328e23 0x12f23f6c3891239 0x144427148cb83fa) (w 0x24762ac86089217 0x1472495c6b705b9 0x79421b82dd0f6a 0x138a3dac4c50982))) (q (q (w 0x57c219492d8712 0xa043f4492f886e 0xdfc382836a9263 0x81c463470580c2) (w 0x196e244865a918f 0x14c2499c44d11bd 0xe3c2e74935903a 0x24de2e582d88b9f)) (q (w 0x159624483310ac9 0x131249cc6b705b1 0x24ee0f28533090e 0xb7a49ec5e306dd) (w 0xf2a16fc6610b96 0x194e2988653099e 0x14c249fc7a705b1 0x200627582c11002)))))) (q (q (q (q (q (w 0x12144a0c1c70965 0x18a24a2c47b1287 0x111a4a3c4970baa 0x1f122bec57d0c32) (w 0x148a30cc4950926 0xe241de47c584c2 0x252e27485229293 0x12fa329c0e30ca5)) (q (w 0x253616e855f8abe 0xf2a2afc55f05b5 0x1341e4494f81be 0x254601283c0809b) (w 0x254e17c83890771 0xd6c23d49558792 0x11ac0dc849a92af 0x25564aa836892b3))) (q (q (w 0x236a1c9c5ed0725 0xfdc17b45ed8662 0xe241e443f587ea 0x236e2ad862a87ef) (w 0xe9a4adc4890a59 0x25761df83b9013a 0x113c216495f860e 0xbcc4af4961860e)) (q (w 0x258e09083bc92bf 0xefa4b2c3070859 0xc1c1df4967818a 0x2586205896092d3) (w 0xef24b5c3230981 0x79416e496d872e 0x1f8618887e092df 0x11ea4b8c40b123d)))) (q (q (q (w 0xe5c26f49738816 0x13824bbc50112eb 0x93410c49798a06 0x134404a839092f7) (w 0xd0c23d497d89a6 0xf419d497f893e 0xefa4c0c36d06d2 0x156c30e498385f2)) (q (w 0x261e18383b8930b 0x228a4adc4eb12b5 0xc8c21740f981f2 0xd6c3d64989886a) (w 0xefa4c5c40b12e6 0xc241df498d8622 0x264618482f6931f 0x9524c9c96b0771))) (q (q (w 0x12744c94995840e 0x265e29b896a9327 0x2666281822109c1 0xb724cdc4d90a71) (w 0x266c3d6499d8b82 0x7ec14084089337 0x268615a8662933f 0xb5a1fbc32b07ed)) (q (w 0x13cc30c828103f6 0x268e299853109ea 0x2696178844f0961 0x13524d3c0ad1291) (w 0x113c20749a98712 0x26ae24e87f70f5a 0xbda442c37f1109 0x25021f3c3e707c6))))) (q (q (q (q (w 0x250623d848506be 0x14924d6c4e90a41 0xac0bb49af8322 0x6344d8c42f085a) (w 0x26d624f847a9367 0x25924dbc45705ed 0xed4458496588a6 0x26ee226891b1373)) (q (w 0x26f617984571161 0x13024dfc89f1205 0x143c29149c1893e 0x271625182f69387) (w 0xb6a4e3c2b505b1 0x81c13449c9856a 0x142414285209397 0x19a431e84d0939b))) (q (q (w 0x274621b8426939f 0xa1429149d38a3e 0x11644d784c293ab 0x70c10149af893a) (w 0x117c0ac850e93af 0x100423e49d99182 0x120e195848293b7 0x173a4eec2f912b9)) (q (w 0x13fc4ea45cf8716 0x277e1d284e693ab 0x4524f0c1ff0991 0x12ac29c49e3816a) (w 0x279e205896493cb 0xbda329c2b70ca5 0xc2c21649e9893e 0x27b619f82f693d7)))) (q (q (q (w 0x148a4f7c1c70361 0x1f3c1df49f18a16 0x141c46047cf861a 0x82c26949f385e6) (w 0xc044ae49f589e2 0x11c1ba49f785e6 0xd2c4fcc485008f 0x26d619f89b493f7)) (q (w 0x17624fec4eb0a61 0x7ec2ad42ef85de 0x59421241f783ee 0x8c43f449ff8882) (w 0x280e19583749403 0xf2a502c2f90845 0xd2c1ba4a079292 0x22a61d188a89413))) (q (q (w 0xe5c505c4fd09bd 0xe9407f83d6941b 0x284619f8374941f 0x12c2509c35d0981) (w 0x285e17b8a1588ae 0x131a50cc3a30779 0x2ac37e4a1b8322 0x20343848376943b)) (q (w 0xc0438647098616 0x1182510c2f1143f 0x284c258446186ba 0x118623081949427) (w 0x227a511c49d0989 0x169410c489f86b6 0x289e21b84b0944b 0xc2c1df809d1245)))))))) (q (q (q (q (q (q (q (w 0xa3614685249453 0xbd42574a2b88aa 0x28be1828376945b 0x28c618083a30771) (w 0xa82519c4cb13ed 0xf4c1dc45b98b72 0x22aa51ac30106e2 0xc041dc4a37868e)) (q (w 0x203a51dc39f1473 0x14242914a3d93ee 0x29062848526947f 0x147a521c3b11205) (w 0x115c2608a458a6e 0x158c1504a47901e 0x292e07183ca9493 0x2936288815b0965))) (q (q (w 0x293e013809d0289 0x6a2528c30d077d 0x1ca2529c5530b12 0xb043954a558506) (w 0x296615b853294af 0x296e22184450c31 0xb6252ec3310e39 0x154a52fc27d0576)) (q (w 0x155a530c1e703d6 0xbda531c0e701d6 0x53a532c3f107da 0x1bba533c1e703d6) (w 0x1ae2534c00d0016 0x295e1f883ef14ae 0x29a23d9c7b30cc1 0x102c4a14a69800e)))) (q (q (q (w 0x1f9c4ef494392e6 0x13fc2704a6b8dde 0x1fb447042218442 0x29b60e484c48fdb) (w 0x45a537c0e310a9 0x22b2538c0df07fa 0x16d442a48ad8742 0x29ce15b889b0cb2)) (q (w 0x29d6186807506ed 0x22c24dcc9b90a3d 0x16ac12b49d993b2 0x1494274826b09a2) (w 0x293c1df45ab8a3e 0x18442144a778772 0x754236461184ae 0x1f1c44684bb084a))) (q (q (w 0x1f6253cc53b10a2 0x215a3ecc8a5034a 0x1fd416d4a7b84e6 0x205640a82dc8feb) (w 0x8a253ec09b0291 0x139c26f8a7f8482 0x2a0e1cf84e69503 0xe7c26f824109cd)) (q (w 0x2a1e0db8864950b 0xe7c542822909cd 0x2a2e13988149513 0x10b421a818f02ed) (w 0x2a3e18583be951b 0x234109891d080d 0x10a40d281a30022 0x7740f0825704a6))))) (q (q (q (q (w 0x17043de85a90c16 0x68e0b4853b05ba 0xb6a2ccc5990541 0x7bc0d1491d8566) (w 0x100423841a384e6 0x2a4e1af84b29523 0x27be24289ef08f5 0xbda54ac30b0869)) (q (w 0xc2c5464a97860e 0x2a6e1a384849533 0x2a760b5816310c9 0x154a54fc40309a1) (w 0xbbc17e4aa18b12 0x7c454542ef85c2 0x135631d84d49517 0x94a551c5a103b9))) (q (q (w 0x7c44944aa58426 0x165e2cb81dc9253 0x2a9e173841310c9 0xefa554c2b50de5) (w 0x75414e4aab8646 0x2abe03181e0955b 0x148c0cc8243051d 0x8c01284349563)) (q (w 0x2ace0d288728047 0xdda55ac1ef1391 0x10ba55bc4b10646 0x13ac3b64ab9889a) (w 0x100c3b24abb8ed2 0x3840538106957b 0x38620184d2814f 0x14e255fc4570981)))) (q (q (q (w 0x8ec32e84a5058e 0x28429181990822 0x2b0627d84e109be 0x2b0e23e835d0909) (w 0x2b1603180710ce9 0x2b1436d805f0d01 0x2b1e05a884e958b 0x213a564c37f097d)) (q (w 0x7c42e44acb80e2 0x2b3e1cf84de959b 0x1cbc36d80dd0d7d 0x1b9406e86c895a3) (w 0x128423e4ad38e72 0x2b5e50682f695ab 0x197420881ab1586 0x2840cc85230476))) (q (q (w 0x1e4256cc4e109be 0xa3a56dc5430a92 0x8ec56c8aab01a6 0x138428f81990a46) (w 0x2b7608583f895b3 0xad4448c8910a79 0x2c00385fe95bf 0x2c00386f295c3)) (q (w 0x2c2ee4ae3801a 0x17841b54ae5800e 0x2b960068ae48bc3 0xb7e16082df1135) (w 0x10ba573c40b0869 0xed42864ae98816 0x2bb6252847c95d7 0x5762ad860902b9)))))) (q (q (q (q (q (w 0xd421b4c33106d1 0x17e21a8c3d711aa 0x24f61e482f9127a 0x1d6a1ccc39905ed) (w 0x13ac3464895912a 0x13ec29c4aef8d22 0x2bce201872095e3 0x24b2257c35f095d)) (q (w 0xbcc1fc492d89d2 0x12243714af585e2 0x12be257853895ef 0x2be61de8029019d) (w 0x12ea57dc5410a59 0x2bfe0f88afd8872 0x2c060ff820115c9 0x25ee118808d12f5))) (q (q (w 0x29b2261c44d0985 0x142428f4a6d8956 0x14dc0c885269607 0x2c1622c84c1098e) (w 0x2c0a583c49d0a71 0x2c0e5828ae5105a 0xf32582c3310db9 0x141894b098662)) (q (w 0x148a189c3a712ba 0x11cc56c84e104b6 0x102c48a8ad884b7 0x2c2e0d2846c922b) (w 0x5c4114800913dd 0x13fc47e8ae502e3 0x2c3620584df09ce 0x2b942288171085d)))) (q (q (q (w 0x12144a181c711fa 0x195a0b8c40b12e6 0xc442ee4b0f8142 0x1772588c04f161e) (w 0x139c589c3110746 0x2c46205804f1622 0x2b0c18386fd05ed 0x5c2588c40b1622)) (q (w 0xe5c4bb84df0a0a 0x5c620582f50e02 0x2c444b98003121e 0x5c44e2891e962b) (w 0x25cc20583111626 0x5c61838b151622 0x1154217802b1619 0x102c4b981c715ca))) (q (q (w 0xbdc561835b02e2 0x102c0b884ff09fa 0x137a22acb13060e 0x115620584551626) (w 0x2b9425287f31045 0x2b04270821f122e 0x12123f9c40b09f6 0x11540d6847d04b6)) (q (w 0x149212dc40b02e2 0xbdc229898904ba 0x6b4561825b09fa 0x115410f891715ca) (w 0x26ca12dc40b02e2 0x23f456182f708a6 0x102c27e84ff0452 0x5c422a80090006))))) (q (q (q (q (w 0x102c12d8ad904b6 0x2b0c54b425b82e2 0x102c12d870104bb 0x6b40c68ae49047) (w 0x96c27084ff1046 0x5c6205817108aa 0x96e24f844f05ed 0x96c23182f11285)) (q (w 0x138438084ff0a06 0x25cc5468ae5043e 0x63c001804f035a 0x5c43dd840b086a) (w 0x5d60ba85dc88ab 0x102c21a845514ed 0x894546445582e2 0x5d621a8175000a))) (q (q (w 0x156c1e1864909ed 0x1fc428e851903d2 0x16a4428864d0976 0x1a5413c82530b5e) (w 0x1b44546802701aa 0x151421a815f0dbe 0x87c11d823f0daa 0x8bc28184e1040e)) (q (w 0x1b942318ae5064e 0x1fcc24e84a50dd2 0x63c21b84cb0a52 0x121c0b887bb086a) (w 0x7a6205845508fa 0x19d456281f310b1 0x5d4440834b010e 0x10d40af87bb086e)))) (q (q (q (w 0x11f4243848502e2 0x2a820bac40b08aa 0xec0d4826f04ee 0x16cc0ee81e104a6) (w 0x7cc25d86370b42 0x2a3401180870cea 0x5d414a82230daa 0xc9c28884e1040e)) (q (w 0x1b44374846305e6 0x57c21b84650dbe 0x5c43dd8435031e 0x1bac3728541090e) (w 0x7440e681b302b6 0x11f40f48ac30966 0x2b5a011c40b08aa 0x5c43dd802308a6))) (q (q (w 0x8e20584551586 0x96c572850512e9 0x10d40c7802315aa 0x115423e81710f76) (w 0x114c17b40238816 0x5d613383be82e3 0xb2a0f4c34706e9 0x19aa10fc2c902b6)) (q (w 0x8b211dc4030f92 0x28612084db0142 0x240a116c38909cd 0x29fa11fc3b90646) (w 0xef426f809b04c6 0x1b9a120c701072e 0xbc455b425b8046 0x9be22c84c684cf))))))) (q (q (q (q (q (q (w 0xee413bc3230a49 0xb3416886d68593 0x11560ce84808597 0x91a281c0710e35) (w 0x14c4052820709d2 0x201440e8107053e 0x2722052c2b70ade 0x150445242478a86)) (q (w 0x16be006865c8a0b 0x226a31bc53f13f9 0xfec46b465d8a82 0x1f261fe894e8f77) (w 0x1f8a3f8c3ff124d 0x14fc52f47e387fa 0x208e0a18aa68fe7 0xe4a42cc54515fd))) (q (q (w 0x1504539439385ca 0x1efe2a287be9103 0x188a3e1c53f0f85 0x14fc400462387f6) (w 0x1c161ff87049003 0x186242ec54310b9 0x105452d4619882e 0x229609e8a9c9137)) (q (w 0xb7a21fc415087d 0x151c3da42df8a92 0x1ec001807c8f6b 0x1f62a2895a80f7) (w 0x24a246bc5431569 0xfec2f648fd8a92 0x245e17889aa8bdb 0x2b7a493c5431341)))) (q (q (q (w 0x7f416f49298a86 0x1f662a087d885bf 0x13824a7c2b30cc5 0x25424adc7010a22) (w 0xb0442e49518042 0x10924d0c73f12eb 0x10dc26349ab8806 0x10bc4c484629367)) (q (w 0x1e0c21c8796938b 0x11ec02781b09393 0x261422449fd88fa 0x297e062869494b7) (w 0x12ce23e8ac30965 0x29ce3bf84390f25 0x29fe3bd84390f11 0x1c005800d0c59))) (q (q (w 0x2a9e1988470953b 0x2ad63e488090a61 0x15a01ac3270069 0x2bac4f2436186c2) (w 0xbbe1e182ee93cb 0x1c005800d0295 0x5160068144956f 0x1e3256bc3b30a1d)) (q (w 0x16f256fc79109d6 0x13ac39445bd8b02 0x2c361da89d895ff 0xa2588c4390a31) (w 0xd343004b13873e 0x19742a685048c03 0x2bae57585388a9b 0x143258ac4371591))))) (q (q (q (q (w 0x28b62578aeb145a 0x19d258bc30506e5 0xcac1eb4b1983e6 0x14fc33386369637) (w 0xf2c4968530963b 0x1f042fd8659125b 0x8c3714b1f8cda 0x2ada590c6e70047)) (q (w 0xdba143c285050e 0x228a591c66d0bca 0xbda025c04b009e 0x28d61ed83d9146a) (w 0x2282592c4e9153d 0x48c090837506b6 0x28d435183fd0d2a 0x205629d8814964f))) (q (q (w 0x2ca61bb811f077d 0x14ec16081fd0abd 0x103c24286a88abf 0xe7c1e9819d034a) (w 0xef40318873060e 0x4bc0908671077e 0xffc34a82cf0d3a 0x1a841ed83d905ee)) (q (w 0x2c9c46283dd0d62 0x1842bd87e290e7 0x3400381468af7 0x2c00386f6964f) (w 0x5a438d4b2b801a 0x11642924b2d8eaa 0x1eae3d581e0965f 0x1f8c598c0dd0d81)))) (q (q (q (w 0x11344d84b33822e 0x26b621b89ac966b 0x22e2598c0ed1661 0x3b435948b982d2) (w 0xff436d4b3781c6 0x2d43534b3987f6 0x20a43dd4b3b82d2 0x77c3ee87e2967b)) (q (w 0x3400385f0967f 0x345704b418016 0x15862b08a70801b 0x14f2570c05f167d) (w 0x5a43c04aa39546 0xc8c3cc4b3f8e52 0x5241a4823e9687 0x1e64271842b0136))) (q (q (w 0xbdc1da86fd1626 0x235446488a31686 0x15043354b45873e 0x77401d8a86968f) (w 0x3744f14b4983c2 0x2d3653e83bc9697 0x1f460f887d110b1 0x1fac21284e9118d)) (q (w 0x19442ae860f0a32 0x2bb60d58aec918f 0xb625a7c1f105b5 0xa140674b5184e6) (w 0x2d4e00480030516 0x2d560f7805f0b91 0x23e6204854311f1 0x2d5e2a485470f1d)))))) (q (q (q (q (q (w 0x2ad2495c2751255 0x138a55ac2c10a86 0x16e41e642238446 0x3b402f81168b73) (w 0x2b860d28ae096b3 0x1c4224bc629092d 0xec0d446298576 0x572388c1dd03c2)) (q (w 0x5ba0aec4eb09ea 0x16140ee81df0026 0x1641bb45858aa6 0x1d603a885296b7) (w 0x11b2429c0591405 0xd245274a03911a 0x241e1a38906949f 0xdd25aec5b304a5))) (q (q (w 0x2d860398b5f8692 0x14825b1c0e90a95 0x11dc1ba4521889a 0x2926524853c88ef) (w 0x127c5b2c33f0901 0x127c1a1848096cf 0x2074414892c96d3 0x2dae05c854a925b)) (q (w 0x1fc45b6c5f50f75 0x13e61d684f896df 0x131a4d4c4e91351 0x15145884b7188ae) (w 0x2dd617c89d096e7 0x1094214831b0895 0x78c089825896ef 0x2d8e0728b6296f3)))) (q (q (q (w 0x2dc5b54b7b8aa6 0x22460d2889096d7 0x2df6056826b04a9 0x135a557c169155d) (w 0x101427cc4d309f2 0x154c2ad85830c92 0x101427784d296ff 0x155a5c0c607029e)) (q (w 0x11225c1c06b00ca 0x6fc25e84bb063e 0x73424044498376 0x12b44db4b858386) (w 0xa72256c4c5098e 0x24450049b7834a 0x14e25c3c2a1053a 0xb62121c2450486))) (q (q (w 0xebc27b4b89970e 0x126a27bc5190a3a 0xd5c24d48db91b6 0x2e3622784c69717) (w 0x126a5c7c32b06e5 0x13e25c8c3570c56 0xfd25c9c2170c92 0x18745bb4b959126)) (q (w 0x249a5ccc55b172f 0x1c43f14b9b83e2 0x22ee45d852e973b 0x277a5cfcb8314cd) (w 0x214c23749df844a 0x6942cc87e490a7 0x1b2c27586ce8b33 0x2e8e13a86b89743))))) (q (q (q (q (w 0x220a369c6d30439 0x11442634ba583de 0x15442b680f2974f 0x50404886d281e7) (w 0x1b4e17c83728adb 0xb0a5d4c1f905b9 0x17c3fd42c38b7a 0x129e25384808b7b)) (q (w 0x1afa5d5c4d90a45 0x9b42a94bad8582 0x24d62748934975f 0x136e26d84dd15b1) (w 0x16f2253c1ab094d 0x1ac53145bd83de 0x116410084c69763 0x140e28186d49767))) (q (q (w 0x29562db8a550d35 0x4625dac26b12dd 0x7c43314bb780e2 0x2c9e0058b269773) (w 0x11ea5b2c4a316c9 0x5a440c4bbb93da 0x7bc03188709033 0x1a3c13a867a977b)) (q (w 0xb6c16c81ef177f 0x1b2416087909783 0x1b2406f87669787 0x2f1e5b68a70978b) (w 0x1d1a5e4c2b905b1 0x2f2e17287430bda 0x1eae0b487ab084d 0x23fa5e6c7a711b9)))) (q (q (q (w 0x38c35f4bcf840e 0x75c3f14bd18ea2 0x19b44938a49103e 0x77a5e9c0ed056a) (w 0x9d449c4bd58536 0x14925ebc6e90daa 0x207c5384bd9889a 0xc002810297b7)) (q (w 0x1b3416087968207 0x74e15681d297bb 0x14925efc0ed0e2d 0x7bc5704be188ae) (w 0x21e643c878897c7 0x24aa05dc56b0175 0x25ba2b5c54703e2 0x8045d34be58b82))) (q (q (w 0x2f4e2a18bd297cf 0xe1a5dcc5491771 0x2b43fd43878bd2 0x1fee10988fe8bd3) (w 0x10a25f4c5f30791 0x173c1e54beb8802 0x13fc29145cf879a 0xec2ab4bed8516)) (q (w 0x1d5c244875897df 0x2e8e5d186cc97e3 0x2fce38d82750eb9 0x2fd607780f10aad) (w 0x128e17b84a31775 0xa8a5ddc05906e5 0x5a44d542a3834a 0xcc406f870497ef))))))))) (q (q (q (q (q (q (q (q (w 0x1b6c5ac86808e0b 0x1e14588878896b3 0x2c4439e4bf98ef6 0x1b925fdc7350e72) (w 0x6943c24b199632 0x1f8c3754bfd8e72 0x1c436b4bff8e7e 0x1c45384c018e5e)) (q (w 0x3016367875f1807 0x14ca603cbf10ebd 0x27ba604c75f17e2 0x16bc4104c0b868e) (w 0x2b2c56888f4981b 0x303e24e89fc95a3 0x1db25ffcbff0ed9 0x21a608c73f01da))) (q (q (w 0x1f0c3c6405380a6 0x6943c54c138f22 0x293c4064c158e7e 0xc2c3e6892312be) (w 0x304c3c747cd938a 0x2c0038144938b 0x51621c8920800f 0x293e35d80df0e61)) (q (w 0x18ce0f986331591 0x5e207cc34d01f1 0x1ebc360402b8056 0x12244784c1391c6) (w 0x30660a38484982f 0x1d9a3f7c7ef03bd 0x18c3ae4c1b8cba 0x66c01a4c1d8d1e)))) (q (q (q (w 0x66e0e88360806b 0x22121b0c3fb06d1 0x15243ed43698a92 0x22162a28afc8fb7) (w 0x279252dc41514b5 0x105c4a349e582b6 0x5760a1815c928f 0x1f4246dc41711b5)) (q (w 0x53422447d18a92 0x8260a08208829b 0x2c8a224c3ff1595 0x15244d14acb87f6) (w 0x2bf61fd8b089347 0x23e20aec41902b9 0x151c5d248f9856a 0x24ae2a3892a9613))) (q (q (w 0x173a256c1ff0959 0xfec2bd45cf87f6 0x2c8e0e38b268af7 0x16625d2c2f90651) (w 0x1b3a60fc05f03e6 0x1f0c4e44c2181c6 0x17c5384c239242 0x1bac348876d0d9e)) (q (w 0x1f661bf87d8984b 0x1d8a440c0e31101 0x2892613c6c501c6 0x308c5394a258002) (w 0x1752490c9c51242 0x2d7c31a49c58706 0x2214564848917e2 0xe044e24a738872))))) (q (q (q (q (w 0x2bee30c8afa938b 0x1f325afc32b00a1 0x27ac54a8a8f031e 0x1f660f987d88f9b) (w 0x1b724f5c0dd053d 0x1b5c37186b31102 0x261e4c382f69103 0x308e59b8b310db9)) (q (w 0x1c52614c1470965 0x7c40ee4c2b8192 0x165e2cb82da985b 0x30be39788ed0ea1) (w 0x22ca618c0731411 0xa0c1494c338132 0x2b447a8a5e986b 0x30e61cb84e2986f))) (q (q (w 0x2fba234c4690845 0x281a5f7c14f0022 0x281e056866d0bf6 0x1adc1494c3b91ea) (w 0x11e02780468d6f 0xbda5d4c2811751 0x7144f24c3d8952 0x256a61fcc0f110e)) (q (w 0x51c0aa8149110e 0xd740ca4c418296 0xd76386837105e2 0x3520bcc84b02f1) (w 0xd1c60c40d5864a 0x8b6103822c864b 0x232260cc0ad0e29 0x22ec53c4c438192)))) (q (q (q (w 0xb6c2e185c7103a 0x7c429d82c10912 0xe5418488a69177 0xc2606683bd077e) (w 0x2ce436e83ff0ea1 0xc3459cc2d1114f 0xc2618480cd077e 0x2642622c0cd14a1)) (q (w 0xa601483bf072a 0x264637083ff0ea9 0x311e37283ff0eb1 0x1a82624c1a50f0d) (w 0x1472625c69507fe 0x182c328842305de 0xe041c185c10b8a 0x10e40fe894d0f72))) (q (q (w 0x1b82177c2830a76 0x1baa1c0c76307fa 0x1d521c1c76d07fa 0x1d62626c76307f6) (w 0x1a0a627c76707f6 0xfec55d4c5187f6 0x20e44db4895912a 0x26864d086ba936f)) (q (w 0xe7c55dc26309cd 0x1bda629c39f077a 0x247a37bc5dd07fe 0x2d1446683dd0a4a) (w 0xffc3af4c55873e 0x20e442e4c578dd6 0xb2452649a19342 0x98c130848109c6)))))) (q (q (q (q (q (w 0x12c1ee83d905ee 0x22a41de814b069a 0xe7c62980ab07b6 0xff437d4a4d8612) (w 0xff43724c538bba 0x2cc460f4c598ece 0xff43b287310d06 0x30e62808c38983f)) (q (w 0x1a5262dc04906ed 0xdc262ec6a307fa 0xedc62d8c5f876e 0x32462988a718c3) (w 0x2aec52680cb0612 0x30c453281389577 0xd2c62f83b90602 0x314c4538abb0156))) (q (q (w 0x32c06283090192 0x13f44604abb949a 0x2c6459b859898bf 0x307c36e86e30dae) (w 0xff43984b1998b2 0x2c644408839183f 0xdd4166805900e6 0xe5c17b834114ca)) (q (w 0xc2462c88a918a6 0x2aec44e880f0706 0x314c4fd83bd149a 0xc245268abb1152) (w 0x120447d83bc9103 0x2204055834b008e 0x227418488a918a6 0x2ce41688a4d1576)))) (q (q (q (w 0x12243e84881949a 0xef247dc2830fa3 0x203a1ccc89d0732 0x229c0648a4d913a) (w 0x2aee18483dd18a6 0x19944888953153d 0x254e20186590c16 0x254c29782cd1551)) (q (w 0x202c244853b09d6 0x2aa618486350c06 0x18b41ef88bb0c09 0x18d440584031552) (w 0xc242ff85f10c06 0x18166158abb1102 0x1b8a45dc8fb0701 0x21ca47dc76507fa))) (q (q (w 0xdd403c88bb026e 0x23ec1ad838318b2 0x314c06483991576 0x22ee30288a70612) (w 0xbd445d89d91081 0x314c064889d0732 0xc2455d8605114e 0xc9437b46059102)) (q (w 0x220420783091856 0xb344f743258c0a 0x314c0648399067e 0xc243028325114e) (w 0xbda192c881081e 0x254c03e43999156 0xc941a483988c0b 0x1d6a1ccc3d907b6))))) (q (q (q (q (w 0xffc3ab48bb87fe 0x22ec37349538dc6 0x27be1ca89029177 0x148a302c4eb0c09) (w 0x29e4130863f164a 0x220445d8403188e 0x2a7a31fc99112a6 0x18e629d852d0c72)) (q (w 0x8fc55583890c7d 0xbdc24489b9086e 0x181442283d907b6 0x315c4a988811176) (w 0xe644c88c4707ba 0x18fe14189a08733 0xe641a683dd1281 0xe661928881081e))) (q (q (w 0x22041cc8a3d114d 0x1da41fe86e69343 0x2684302838294f3 0x29e462c83811082) (w 0x26861cc88fb1102 0x2684460880f1619 0x22041cc88a713ee 0xc941cc88a713f6)) (q (w 0x109a192c881081e 0x170430584391306 0xc9616883248733 0x22061dc8c6118a5) (w 0x203c44e83010192 0x307c16549838612 0xd7c32549a1859a 0x2aa61ae8301032a)))) (q (q (q (w 0xec41da87c50779 0x1640f288708f8b 0xd6c1af8375098a 0x69455487c5142e) (w 0x268415a853b11f6 0xc9451a89830706 0x2c661a58c409577 0x227445589f70192)) (q (w 0x3141418c5c964b 0xec42e583bd05b2 0x127c29982f70cc2 0x21045928195090e) (w 0xe0c4d082b50a76 0xc9451a83091306 0x4d42d649a19576 0x1ec2592c30115ea))) (q (q (w 0xdd460fc4c5010a 0x314e1ad835f16ce 0x26843e28b2505ee 0xc2451a89831576) (w 0x7fc02947c5864a 0x1f12005c0730016 0x18fc422405385a2 0x312c27182c909d2)) (q (w 0xef4062826304c2 0x315c45382cd073e 0x25c13447c580a6 0x12c4250885b01aa) (w 0xefc555896b098e 0x18fc43980c5026e 0x26f442284eb02f2 0xbdc19287c51176))))))) (q (q (q (q (q (q (w 0xf7c18483d907b6 0x14c45383dd18ae 0xfec3af4053859a 0xb4402940978eda) (w 0x3560f881e080a7 0x2a520bcc0771411 0xc2c5148a770296 0x1f161bb8049064b)) (q (w 0x14c184880d0616 0x1cbc1ff86d68613 0x13ac166863e9307 0x1e6406288bb1896) (w 0x315c17b8307077e 0xf741ed83d907be 0xb441848053108a 0x114c3cc89b89343))) (q (q (w 0xf6c1ec82f7060e 0x14e02989a107ba 0x2ce24d0cc510d01 0x1b02029c30900a6) (w 0x10ca184c6bf07f6 0x2826227830702ea 0x14c36a83ff0e35 0x10c621b843087ff)) (q (w 0x95253bc27507fd 0x5a440a4abb815a 0xff438e481584ea 0xc921fec0530daa) (w 0x2c96406834b0f9e 0x184259cc27507f9 0xc92308c26b02d2 0xc9640687090682)))) (q (q (q (w 0x114c24486391321 0x1494623838909d2 0x21144de82c90a46 0x9ac62b88bb14ee) (w 0x95c21885189897 0x198432f85b30ca2 0x311c1df807d015a 0xffc29d89a5060e)) (q (w 0x1f662b84eb12a6 0xf6c1ee823f0961 0x193451385188863 0x10c41c48a9f0cca) (w 0xf6c29d8605188e 0x26441ee8c5709d6 0xbdc1ee807d12a6 0x21a03ec3db07b2))) (q (q (w 0xa3c0ad8057040a 0xf7c1ed80530272 0x34c06780030042 0xe8431c84e90a46) (w 0x117424489910712 0x114c11f8aab064e 0x21144de88b1188e 0x315c45d805300fa)) (q (w 0xbdc4a98c4b081a 0x15e1ee83db07b2 0xf4c229840f1281 0x21144de82c90a4a) (w 0xf6c17b83dd14ee 0x1f6135805707b2 0xca4425801d02ed 0x146200ec44f0866))))) (q (q (q (q (w 0x16cc3268257125e 0x100426886430cca 0xf4c056801d1282 0xc1c1dc83bf0712) (w 0x5de1ee80530a76 0x121c0f287b30a59 0xee411f896b098e 0x25bc26342058a76)) (q (w 0x172c3288519086e 0x121c29686610cbe 0x14ec10283d308f6 0xf7462b84eb02ee) (w 0xffc1ed83d905ee 0x2b417c88b8840b 0xf4c218c3bd0772 0x10e41ff83dd1282))) (q (q (w 0x26442078205188e 0xf6c17b83ff02ee 0x13ac03e805707b2 0x1f645d83dd18ae) (w 0x8fc20783d31281 0x21144de88b108a6 0xf6c17b83dd00fa 0x15e51a805707b2)) (q (w 0x26c16480d315f1 0xef40298a83123e 0xf641ed82f707ba 0x29dc47c407d873e) (w 0x149430088451306 0x26457c86f701a6 0x121c23981e51146 0xef4029896b098e)))) (q (q (q (w 0xf745a18b1318ae 0x1e64183807d0156 0xe7c1ec83db05ee 0x23ac28c417780ae) (w 0x182c2d9864d04aa 0x29dc21c89110c2a 0xb22102c3ff0a76 0x311c10288450c22)) (q (w 0x2b403e840102ee 0x264417c83ff077a 0xf6c17b8799060e 0x1f602b839f07b2) (w 0x1f40bbca3b05ed 0x15e1ec83db00ae 0x1c2203ec3d306e5 0x816554880d06b6))) (q (q (w 0xe021ffc057114e 0xffc62c87cd0c0a 0x29e442088fb081a 0x229c4fb880f0706) (w 0x20340ca445d80ae 0x95a239c35b06be 0x14b433085b302d2 0xe040ca80ad090e)) (q (w 0xec459283bd1672 0xff429d847305ee 0x2104407838309d6 0x2502302c057114e) (w 0x22e2308c80f06b6 0xbe402b83fd1672 0xec41de83b9015a 0x103c21c861105ee)))))) (q (q (q (q (q (w 0x31644208b250702 0x229c4fb845d0c0a 0x203a22ec05714f2 0xfbc50f46058602) (w 0x229c1ff8611901e 0x1f4447d43ff80ae 0x193a31cc0571672 0x18e41c146438a76)) (q (w 0x1f3c1928381101e 0x21041ff8c59114e 0x15c4538a2100ae 0x81c0b4887c87ff) (w 0xee4271840105f2 0xbdc1cb83b50dfa 0x210459c83fd08e6 0x11741ff8b250702))) (q (q (w 0x250231cc057114e 0x1bf448f864f913e 0x18542e587da8cbf 0x2ce41fe8169084a) (w 0x100402b8c590872 0x2c941c086390cbe 0x229c1ff845d1082 0x22021ffc057101e)) (q (w 0xc04518889d0f9e 0x15c453845d07fe 0x38412581e087ff 0x1640f285a10c76) (w 0xdd426286150c1a 0xbe41ad835f0846 0x13a41da895d05ee 0x229c1fe826b0a46)))) (q (q (q (w 0x26e421b8a790806 0x117602b880f07fe 0x1641af886b03c1 0x227c1d8837505ee) (w 0x16cc12b80ad077a 0x5a421286150b42 0x117402b83fd114e 0x23ec1c08a790806)) (q (w 0xc9440789b9086e 0x15c45383ff0f9e 0x183658688c088bb 0x1f3c192880f08ba) (w 0x117602b88a707fe 0xbe402c81e50f55 0xd7c1b88375098a 0x10dc1c083fd06b6))) (q (q (w 0x1f3c192880f11be 0x35230ac057114e 0x15c62c83fd02d2 0x13a429686610b42) (w 0x316446080590912 0xbdc1ad861506ea 0xe04055845d0dfa 0x229c29d87cf064a)) (q (w 0x23ec407838307fe 0xd7c23d438380ae 0x11761da82f706b6 0xd7c1ba8c1f08fd) (w 0xec4218447f86b6 0x148c135847f05ee 0xe043e783fd08ba 0x229c1c18b25081e))))) (q (q (q (q (w 0x203c1ff89b9086e 0x81c43e443180ae 0x138c20082f904d6 0xed437e83b90a46) (w 0x5a462982f7072e 0x2c941c087cf07fa 0x10c402b88a707fe 0x2b454544318706)) (q (w 0x4dc1de816910e6 0x120423d87b109b2 0x27641ad835f06ea 0x316446083b505ee) (w 0x2c943e783810862 0x229c29d880f0706 0xe061ff805707fa 0x4cc069858715e9))) (q (q (w 0xe0c3e780ce8707 0xe044fb8a31113a 0x15c1ff88a700a6 0x19ec559871680af) (w 0x4bc029872b0e46 0x1f621c0c05900ae 0x1a3c39e878f00c6 0xff63ae87970f12)) (q (w 0x1d921ffc1690fd5 0x2fc4244843187f6 0x2f2c3a0445d989e 0x10c43ab447f8a76) (w 0x18560968a548863 0x1faa31cc05700a6 0x2ba462646658416 0x118c0c489ff02be)))) (q (q (q (w 0x181c0bd802f080e 0x157c1e289c50c32 0x1d0437a889b0a3a 0x14c3fe82750a76) (w 0x122420b865103fa 0x13cc265845d189e 0x226a231c21109ea 0xfec1b487430df2)) (q (w 0x84427984f508c6 0x119c1e74463989e 0x29c5e888770726 0x10643a887570e5e) (w 0x15bc2e0880310ba 0x23742e1881d0a66 0x29e18482c10a76 0x53c01781610311))) (q (q (w 0xfec37c87650922 0x14c3fe85d5014e 0x217420c85c508fe 0x23742e1881d0a66) (w 0x79418482c10a76 0x4bc4d084c5059e 0x121c27a84f309d6 0x14cc218848f08ba)) (q (w 0x14ec46e85c3103a 0x15c0968873078a 0xc24160885d0a2a 0x9d4407809714ca) (w 0x22d410880530ffa 0x14cc243845d0f6a 0xb0446e85c3103a 0x9d429d8a650612)))))))) (q (q (q (q (q (q (q (w 0x25c10880530ffa 0x118a017c8b5101e 0x14cc243898b032a 0x171c305881d10a2) (w 0x26842e085c30b8a 0x4bc46e885d10e6 0x9d402b853b025a 0xb0410880530ffa)) (q (w 0x203c04b8a650612 0x2172017c02f116a 0xc24160802f112a 0x9d4407809714ca) (w 0x14c45a87fd0422 0x1dec16f8686805f 0x1fac0b4877d0d8a 0x14b42448bc2814f))) (q (q (w 0x4a429d853117f2 0x14c02b812d14aa 0x19ec16f87248313 0x81c05387230d72) (w 0x19440c484e909c2 0x170c2e285a9103a 0x2ac44c82dd0b82 0x14ec1ad8205101a)) (q (w 0x29540978129005e 0x29e0298057025a 0x1c240c4ca1d07f1 0xbc02b8129014e) (w 0x20540568398814f 0x1ee4406878302d2 0x7f4029872b04ea 0x84602b812f0d22)))) (q (q (q (w 0x227c1ad89230311 0x8143c88a650422 0x2372053c02f014e 0x15c029812d14aa) (w 0xb0432e86610b96 0x814532878f0d9a 0xbc05387970f12 0xffc3be40a7901e)) (q (w 0xb7c3c341898e4a 0x2e842758aef15be 0x122421c86428423 0xb045e186c70d8a) (w 0x1092108c21110ba 0x1704177860b02da 0x1e0c3dc89c90806 0x1cac3c586910f22))) (q (q (w 0x1f3410887950ef2 0x10341b1820510e6 0x4b452a812f0252 0x29c017805300ae) (w 0xb7c102878e814f 0x4bc366868f0b6e 0xbc02b8129025a 0x1e243cb80530e52)) (q (w 0x2862053c80f014e 0x84602b8205818e 0x5240aa880f12b5 0x5e43e782110296) (w 0x15a16fc057005e 0x25d433942ef92c6 0xbba1c9caef0d22 0xbc23982f70762))))) (q (q (q (q (w 0x103c32782ee8733 0xb7c1cc880f164a 0x30a2017c02f014e 0x22d401740a782a6) (w 0xc1c09083be805f 0x68c397415380ae 0xbe403187410dea 0xb3c09083bf10ae)) (q (w 0x4bc4d080530ffa 0xfec3b441a380ae 0x68c62642df8eb6 0x4b446281530733) (w 0xf3e017863900ae 0x6945de8bd10541 0xc0459443fb8566 0xf3e0178057079e))) (q (q (w 0xdfc1ffc1fd0a99 0x1df43c1877b107a 0x14c2231c7550d0e 0x11ce3c88bc315be) (w 0x10e453983690ebd 0x171c40e885108e6 0x11ce29d82dd0b86 0x15c23fc1211555)) (q (w 0xe4c1d084728a2b 0x226462a83bd0052 0x484091846307fa 0x4a417882cf023a) (w 0x15c0968a55025e 0x145446f80ab00a6 0x15c096829107ba 0xbc1e7815300a6)))) (q (q (q (w 0x1dfc41e86368053 0x20fa08ec7810f06 0x14ec31f853309d6 0x15c09688730252) (w 0x1d7c03188568523 0x14c1c982910e56 0xa4602b812f0252 0xa443cb88f90e79)) (q (w 0xb742e1881d023a 0x250424384c703ca 0x23241e9840f08f6 0x14541678121077a) (w 0x295409483dd0a76 0x54c0298057025a 0xa61e78029005e 0xca053c14b014d))) (q (q (w 0xce26383290326 0x227208ec2cf00ad 0xc0402b8377023e 0x1972014c02f0052) (w 0x262c22e402f8582 0x14cc1cc84871236 0x14ec16c85c3103a 0x2314139885d09d2)) (q (w 0xb0402987fd025a 0x25c02b81290612 0x48446441538052 0x1e620a9c15300ae) (w 0x10442724193952e 0xa4627e83970a46 0xe040078a7b0be1 0xd6c1ba805900ee)))))) (q (q (q (q (q (w 0x4bc029829107f2 0x15c09688730252 0x1f3c19280ab0422 0x2282007c02902a6) (w 0x29c0a58121136a 0x1f3c08e800f02f2 0x3e108815300ae 0x4761ec83db02ed)) (q (w 0x148c0cc88bf09c1 0x54c08e800e82ef 0x147c28a880e801f 0x3e007802909f6) (w 0x100c21183b113b9 0x11744dd8c4d1206 0x10dc04b82df0862 0x10ac1df411d9372))) (q (q (w 0xb3c0908c4d13fa 0x14c3fe82730346 0x47402b812d10e6 0x14cc147848702b6) (w 0x182c40e85230332 0x21742e085c309d2 0x2bd44dc82c111ba 0x4a4184853b012e)) (q (w 0x21cc02987fd04e6 0xe6204bc057025a 0x9cc04b880f12be 0x4b443980530ffa) (w 0x11fc45a405380ae 0x15c02983dd1372 0x1cbc1b4873880a7 0xda439240978cfa)))) (q (q (q (w 0xa208ec71b0cf6 0x22da014c00f00a6 0xa44fb82ef113e 0x165a007c00f00ae) (w 0x1f41dc405382d2 0x22d444e8301023e 0x3e02b800f0052 0x1cdc39c802f0e7d)) (q (w 0x62c13740298d76 0x15e59a844d085e 0x1eb203ec2c107fd 0x14fc3c8411f893a) (w 0x2bf43b641538a8a 0x1db20c5c78b0ebe 0x306c3b241a39842 0x20a40c583cb0423))) (q (q (w 0x2f5a148c00f103a 0x841df42df801e 0x15043c74025804a 0x18434142ef8a7e) (w 0xc2600788ed109e 0x1b7436d85ed0dc5 0x3c1848c2e864b 0x3c07683ca8613)) (q (w 0xe0603086908653 0xe4e3d785f50651 0x150c1c483090649 0xc8c55583b9015a) (w 0xe6609a88df14ca 0xf3e05683890725 0x2aac375876d0772 0x237c1cc8a650646))))) (q (q (q (q (w 0xdfc2f085048733 0x1dec038881887a7 0xff600786e30e46 0xa4605689490521) (w 0x3c1988b370b71 0x38c15b85b887ff 0xa6c32e4411801e 0x17ec32c846f15fa)) (q (w 0x2d1c33687c1111a 0xa6e00784890a82 0x1eea108c2b50421 0x1cdc35d80291012) (w 0xe2447b8a4a8863 0x2f3c58f445d9206 0x1bf41fc4463801e 0x11ce4c5840b06be))) (q (q (w 0x2f4415b854308c5 0x1d7c3a881290d7e 0x18845488a8089cb 0x6942f688ef0712) (w 0x145600782950662 0x1b1c28ec0e308c5 0x19ca28ac2d10a2a 0xcc40d28411177a)) (q (w 0xad428a4411856a 0x14f413a89048a2b 0x1dac168853b8e3a 0x145600785150d82) (w 0x1a2452585f311ad 0x104600784110d8e 0x1a0c0d282b51779 0x240c1c484110eca)))) (q (q (q (w 0x81428a8933025e 0x10462a18af509ca 0x305419888390b71 0x10443c5876d0346) (w 0x4a4007829509ca 0x131422c89d68823 0xd6c4e081950902 0xec41fc812f06be)) (q (w 0x139657a84731206 0x2f4a208c4110252 0x1d4436d8515801e 0x2cdc231454d8ebe) (w 0xffa2afc543056a 0x10442af43ff834a 0x21544038b328abf 0x1b040078b3100e2))) (q (q (w 0x15342af86dd0eca 0x20e41ff455f8822 0x15342af876d0f16 0xa1416943ff8822) (w 0x13640e18523156e 0x11ec24084c508b2 0xd7c1ad89c1032a 0x11cc48183b107f2)) (q (w 0x104414a8af507fe 0xe6614a839887ff 0x3c5a880b50f51 0x2d643d388d68a9b) (w 0x1d7c3a881350d02 0xad4231455f801e 0x19d40f789268b2f 0x205c49645a9801e))))))) (q (q (q (q (q (q (w 0x3b45ce8573100a 0x3c15a85430b52 0x20742dd896a8b53 0x235c05685c3077e) (w 0x1a0c15a85430b7a 0x299409a85a90dba 0x243448545a9801e 0xb4c101826302b2)) (q (w 0x8fc4b584c70942 0xca41c483bd0772 0x3b43f885731052 0x16a43b686eb0d22) (w 0xfb44b082950abe 0x10441cc8a65026a 0x3c493426387fe 0xe6627f891a8653))) (q (q (w 0x16e21ffc3890bd9 0xffc48144118662 0x17d457e455f8ebe 0x5a42ce81e28b53) (w 0x1284572459d801e 0x16e626384c508b2 0x16ee076800f1875 0x19e22f0c35f0329)) (q (w 0x62a2f9c35b170a 0x1164486418b91ee 0x182e15a8c088beb 0xefa14dc3310535) (w 0x3041f683f1152e 0x271c1688a551746 0x165c071853d0b96 0x306007826305de)))) (q (q (q (w 0x18e6364829b0d8d 0x304372829b0dc5 0xbbc477881d0c16 0x1592060c00f04c6) (w 0x3b42cb429b801e 0x30613182ef0182 0x159653283151345 0x1dc43c28789056a)) (q (w 0x18e417183310e06 0x207407183c90c16 0x23bc2cb85cb1052 0xe2400782ef0a7a) (w 0x30405586fd123e 0x199c10840c184c6 0x3c13182ef0182 0x84615b851c8183))) (q (q (w 0x172c40e85650d7d 0x1d4c29e88ef0422 0x3c15a86f50e82 0x147617787590eba) (w 0x251c1ab835912a9 0x1c9413a8409037a 0x3b427986e505a2 0x118c2998531062a)) (q (w 0x1d2436482b514ca 0x844060851d08ca 0x2074414853d0b96 0xbbc33685e511de) (w 0x208a2b2c00f04c6 0x108c21386b902da 0x125427a82fb05a2 0x10e407880ef166e))))) (q (q (q (q (w 0x118c29985311346 0x1af415a899f0d8a 0x147423986c30d6a 0x14f42e582110182) (w 0x19a430788ef103a 0x3c2b2826305de 0x299418a861881df 0x2442078c7450dfe)) (q (w 0x156c17d8609080e 0x10e43cf879d1346 0x125420b899f01e2 0x121c27a84f31316) (w 0x119426585330a62 0x23bc40e853d0b96 0x3c600786690c1e 0x3c4b883f71285))) (q (q (w 0x147415a80f082db 0x159413182ef0182 0x4a437440ef81de 0x1b3415a846301da) (w 0x98c177821101de 0x174417d898081df 0x13d44c5814f0ec6 0xba41be8487092a)) (q (w 0x267c4d185330a62 0x19b42e5881d0bca 0x1d0c232853d11de 0xad43a886f90ec2) (w 0x1dac3b382ef001e 0x30607782630182 0xfb41f881710a3d 0x148c13589c681df)))) (q (q (q (w 0x172c078c53109d2 0x3c477881d0a7a 0x10b2060c0c1056a 0x5c6229830709b2) (w 0xfc40778a65130e 0xbee04d865485d3 0x137a060c5430181 0x1b921bec51f0856)) (q (w 0xdf41dc43f795ee 0x62a216c3b506fb 0x1e442a484730346 0x62e00782630182) (w 0x17b4414816d0f15 0x3ba0b6c00f11de 0x261c1c4816d02e2 0x62c1f683f114ca))) (q (q (w 0x1e442a4876d0ebe 0x1b3a077c2630182 0x15243b68af508ba 0x30407782630f22) (w 0x4d434840ef801e 0x5c609480ee82db 0x152409a857b0d21 0x1d7c07781710dd6)) (q (w 0x30413187910eda 0x3be0a987968183 0x21d20b8c33111c1 0x1d5c1598283034a) (w 0x1d745e886bf0d42 0xefc183880e8317 0x292c36341a38242 0x2a02131c00f0bda)))))) (q (q (q (q (q (w 0x117610283bd0196 0x3c477882904c5 0x1d941fd868284c7 0x23bc13188050d82) (w 0x68c055845d0712 0xfcc14a818b025e 0x68e096800f0182 0x2cdc57e8b9d0dc5)) (q (w 0x1b740388b3287f7 0x19b4414881f07f6 0x62e0c5800f11de 0xfee21981750039) (w 0xc22231c44f060e 0x1d445e886db140e 0x304a184c00f052a 0xe2437183bd015a))) (q (q (w 0x20a459b826315fa 0x3c336881f11de 0x1a0c59887f084c7 0x19b4131881f0dba) (w 0x62c09b8309001e 0x62e06083f30346 0x10420d1c5470eb9 0x1e2443c80e30566)) (q (w 0x3c14a85470d9a 0xc262a3876a84c7 0xf3e55583cf047d 0x62c0d182630611) (w 0x1f020c5c0c107e6 0x26c2734263801e 0x452208c3bd1502 0x1fda279c00f0b62)))) (q (q (q (w 0x1f7c16c447f88fe 0x14f42e58a550fb6 0x11fc09682d1001e 0x62c1f783eb05ee) (w 0x9d4498451d8182 0x2d5c23f880e8acb 0x14760c580c10a3a 0x2f5c16c8283186d)) (q (w 0x23b435986e90566 0xf2c1c483bd015a 0x23bc29e88290b96 0x15ee28e800f166e) (w 0x1fdc407844f079d 0x14742bd8b571056 0x13da1e7c18b0182 0xfcc1e744f78c92))) (q (q (w 0x8e42b243cf8182 0x2340da810705b2 0x2924331856f0b96 0x23bc29e88f511fe) (w 0x1d9a083c00f0566 0xacc407847f1772 0x3c06083f30d82 0x1b7459881068473)) (q (w 0xc241f986c10472 0x132c1e787610ed6 0x154a083c18b0182 0x3344c7418b84fa) (w 0xf3e0f882d68473 0xe0c270825f02ed 0x203c2298aab0156 0x5de27d851f0b0e))))) (q (q (q (q (w 0x245228ec0c1020e 0x152449b456589f6 0x1acc37285fd0566 0x3c59b83930796) (w 0x152449f88e28727 0x1b043b386dd0566 0x2aac05681210726 0x13ec28f880f08ae)) (q (w 0xe24007858704d6 0x14742b2823f07e6 0x41c27d851f0b0e 0x261c05540c18182) (w 0xbcc17884df020f 0x41e08384108727 0x26241df80271519 0x14762058411860e))) (q (q (w 0x12744cd899305ed 0x15ee52a82dc8acb 0x1e5a2cbc00f0cc5 0xb2a2e8c5430a8e) (w 0x170438b88030f76 0x19e40f288dd1256 0x1cf434e8283001e 0x1cbc39b873f0d76)) (q (w 0x19e40f285968c17 0x1ba230cc3f90ba2 0x1d7436687890f76 0x295c2e0892b1006) (w 0x18e60078a5505ba 0xb3c166867903ca 0x1744060860b0c32 0x37c5b7460b87f2)))) (q (q (q (w 0x1cdc35d86d70cfa 0x2cf447746198e5e 0x295c4958bdc8c7f 0xb3433c81e50b2e) (w 0x4dc30c800f0ba2 0x3041fc860b025a 0x240c21584b08c17 0xbd41d886fd0772)) (q (w 0x5c2305caf50c16 0xe2430f891f0802 0xb04014829b0cb2 0x1cdc39f86bb0e72) (w 0x24e2014c5d10e5e 0x7c431c4619801e 0xb3c52a86191786 0x2f7230fc5d1059a))) (q (q (w 0x3c5e18a570ad6 0x1bac5b68c048c73 0x190e3af86cf0f16 0x304014861f07f1) (w 0x17b4363461f8c16 0x20a41e580df0d7e 0x193e007832511de 0x1baa32acbad0ebd)) (q (w 0x3c160878b0c7e 0x174431c85968ccf 0xfe409b8899059a 0x182c06080290c3e) (w 0x23bc14888f48053 0x196c3634291801e 0xa445e280df0d9e 0x1fb2148c00f05be)))))))))) (q (q (q (q (w 0x305c2f6862109d2 0xba30fc33111de 0x1aec39c817110c6 0x196e39787370e7e) (w 0x199c5d185cd0d71 0x174416782910caa 0x81c32d8223001e 0xef42718401015a)) (q (w 0xa41d883b50dfa 0x26fa014c0c10c16 0x15ac38b42238bc2 0xa4600780c105a2) (w 0xa4436b88f70f91 0x11cc57a89030712 0x1ce400780c10d76 0x88c2e880c10e7a))) (q (q (w 0xa4657a802908e6 0x3c29e85cb0af5 0x4b40978899059a 0x18e452a82d88c17) (w 0x11540ef46398ba2 0x18e409b8ac51132 0x174429e85cb0b42 0xb34007835f06b6)) (q (w 0x11561fc85d10c16 0x1152305c37f1299 0x11cc52182910446 0x14ea014caf50052) (w 0x1744007876b059a 0x1b0406087310eda 0x3c30f40298052 0x3be17780ee8523)))) (q (w 0x13a4291826b11b9 0x200c2e586590a62 0x150c16083c90bfa 0x1cdc39f86bb0662) (w 0xbbe00787310e5e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600871),(5,72845418394568225165762696),(6,1089970077414260850),(7,95),(14,1085494517279801526),(15,109413823348873),(17,1094501713648107550),(18,1171591),(20,9298276039462496092316),(21,126457193234599),(23,1711436585461702685),(25,72846340826363995962343558),(26,128103306305670),(34,13892804747),(35,13892935819),(37,133605361016971),(38,35063091961365645899743306),(41,4722830386620304588842),(43,1121528813870399670),(58,127007485730951),(61,113260302041231),(62,4612194984014521802769),(75,111230030769545052141977658),(80,134704335896755),(82,8458230325794783869926466490966042),(83,9298240006262598221958),(85,15705358563),(93,14462490561363849658374),(96,133605294194747),(106,166033839407118),(112,13651113095330943262770),(119,138555110064257),(120,114859759901063630058651707),(121,1825580289944514897476308764278790),(124,1094503916765421707),(129,981871590655615111),(131,73450877572693801848750262),(142,111230030769542853118722102),(143,76473450479738995181469900),(157,80273610948643),(162,38690090848697360352739384),(163,94018043199622),(164,98416089710726),(165,124804368777350),(166,911232676960712175905661231149),(167,14905419600110310195234),(168,92918531571846),(169,138554572284025),(170,99515601338502),(174,37783396502000237560561704),(182,138549002207248),(183,10847144912192706764806),(184,109412398870107956041179215),(186,13289054375),(187,1139547611231764698),(188,129206509101195),(192,7302553858654636807934968194465862),(196,93700606493217119598936114),(197,117270269065076169429549090),(198,136904701657257),(201,1094501717742616780),(202,1117025214578606280),(203,136905372786864),(204,16712106153),(205,130302598029450),(209,136353267327054),(212,10994736881380184383498),(216,102266125508746),(233,8707655931444491026493),(244,129207314800782),(246,13577380165530571079721),(251,15089945614031377539106),(258,16308756627),(260,2028404386284037923462673126735878),(264,8965694149300729634845),(268,11289668611578937106450),(269,11289920813158069854226),(270,11289920815357093109778),(271,138551150198940),(272,1121529913046163637),(273,1117025214175756488),(276,837769598330101906),(277,1089971177462849682),(278,133605830058035),(284,13490380935),(285,38689869460746878073749542),(287,128108541395150),(288,133605831123130),(289,139104060121269),(291,175930249535536),(301,1058472916629209118),(302,8671010170416454492330),(305,3383424),(307,9298244509316563935374),(311,136905372336297),(315,136902688170168),(323,1121521114201645228),(326,136904768299161),(328,73446966471083675018289231),(329,175930450837521),(333,316950433158366403387655315516),(337,11585037213481465954335),(353,2515266397298923014271456770277404),(356,136903292166328),(357,12281397278),(367,9150404802562128052254),(372,1121529913381912733),(375,5111783784989989221927339462115386),(381,102266997989527),(382,1468216364308684806),(383,1468229558448218118),(388,136354072633434),(393,73148498570860252624437448),(402,70730204155700337332338718),(404,8389091376),(412,12175328513094859710474),(413,12175328519691929477130),(424,8634062630277010899082),(430,74962293200719308108980422),(432,12322906976431257542726),(436,1657386792259280913),(446,1121530463943188690),(448,9297807599670978142223),(449,9187573043277065298071),(451,14610325754071552163856),(456,1522266157712302098),(457,1099011915446370505),(460,1121529914053157045),(477,115462009725075),(487,1441222257086529592),(489,2535581007247571317337777145782286),(499,14698479773),(506,16980181149),(507,8855491084563197567006),(509,1085495069048905926),(510,579425458335512291777595433008),(511,950329897300746319),(514,194620672491619),(515,194621209395299),(516,1441220604195176496),(518,16242262243),(519,16242229475),(520,127008761258166),(534,1121529913381920978),(536,5111761502068101268229460528152607),(543,2454431560583041301546289728946210),(547,13282160193960348811304),(548,70374046031894),(549,13282196226605859799080),(558,1094498968359354527),(560,76171477306278366437531848),(561,16175128777),(564,108202808927172076109348907),(569,76171292811814381505069212),(571,1067482318196007054),(575,1139543212648112287),(577,1062978719843696715),(587,14905473674646081077292),(588,2515288693821595256373964144181282),(589,13429788193594314162220),(593,9335110971468507898056),(595,1058458625931436205),(596,9335169526511208865992),(598,1121528812594897041),(599,9335151511563211866284),(600,1135039612953886924),(601,9298240006267967209642),(609,1121528814205984944),(618,1878064824006098994),(621,9187573052623585460403),(626,623995230935762356572551110812),(633,2066283055127776673814),(635,8276154087889625704133850279903284),(636,921139219441970303187357696050),(641,927841589400092687),(642,13577366650333239574576),(650,68725584125983),(654,1094503917571088566),(656,1121530463808970936),(670,28992077918),(677,14351864145614343323654),(678,4722636729085937795097),(679,14499438098204019736582),(680,14647012050793696149510),(681,14315123789751604543522),(682,2312442300355490579888528234397714),(683,14942159955973048975366),(684,15089733908562725388294),(685,15089887040847405711394),(686,3449143),(687,623991300635418848397580132443),(688,3357523615090053718030),(689,3547451),(690,5132051341429416895469587640451260),(691,3318025),(692,3481873),(693,66528037552183),(694,282270278373146871828672757766),(695,3416349),(696,1292603470189002812),(700,1135006073687965820),(701,11807033199947460640816),(702,2271889873848535090615370251567138),(703,14647165183078376472610),(704,14794739135668052885538),(705,3187043),(706,50180425894264476946820392258879422498),(707,139104933011640),(708,3186987),(710,3219755),(711,14647165200672710262850),(712,3285347),(715,8590426160),(716,3947873480190300733454),(717,1364621477110136854),(718,576517380843585550),(719,100066228912182),(720,3547439),(721,3186995),(724,1292591923034972186),(725,616564261504849560192244039702),(726,932353985121222790),(727,98968060395688),(728,1292563883072208918),(729,3547447),(730,3383611),(731,136349642858551),(732,75264524660099074420359198),(733,70374851567647),(734,4722789854222047428625),(735,80273610948709),(740,38689094467781960478670862),(741,3547457),(742,4722789852024635015190),(743,7017998479299016757760075512365062),(744,16913465473),(745,3318099),(746,14942313105852063088706),(747,15052993570294320398402),(750,711649014735487006),(752,1117025214175748296),(753,3481935),(754,3514703),(756,45641672480306474533511182),(758,576519582283087951),(760,1035908187906162790),(761,132506923409581),(762,136905372393641),(765,3514715),(767,1089951383434608754),(768,1058466323049701515),(769,1080944184179867760),(770,16980238535),(773,38689795660246587663581201),(774,9298280542513844240584),(775,3449191),(776,139103926173903),(778,136351656960057),(780,8590426168),(784,3416427),(785,3948044634570608992298),(788,15089999657227509891106),(790,1116972981198831736),(792,13651153631026661179442),(793,4722875446808451604497),(794,1053922586415644778),(795,1711436585998639164),(797,3416435),(798,3449203),(799,38689574254288305488388125),(801,76170960639776529203560539),(805,76171477306278366437540040),(807,579421832443497178822769074258),(808,3449209),(809,63145348290971402350547985950191345693),(810,1135020366264647741),(811,14094327955),(814,1711436585461702716),(815,76171477315288864562888904),(817,70375052902448),(818,11437526324480443850790),(820,28186771550),(821,28455207006),(822,28723642462),(823,1441222253462618141),(828,16174915760),(844,684627416971264024),(859,70375052869649),(873,113813010628679),(887,819735405792378934),(889,837749804301860922),(893,981864992377716826),(894,16309305557),(896,133605831123122),(898,34156102417216046910119953),(902,1053962173465329862),(904,91284894117785883143143462),(906,14698070163),(972,16309248198),(973,13429788191944845393964),(974,196819561537603),(976,1720391),(977,1360113478563782673),(978,3383583),(979,2629919),(982,8707921672962785788108),(983,1288079525166702614),(987,4722911482203211235376),(989,12765628834200219279389),(990,3383599),(991,4464634545523806421080),(992,27717009502),(993,4612231017210527285304),(994,1040445327000780934),(995,3481959),(996,1558295504352436253),(997,25301090398),(999,1695879),(1001,3547423),(1002,1360143716006101034),(1003,9039999100585275711690),(1005,21475762232),(1006,2482463),(1007,1080949679992578107),(1008,15503401095),(1009,1288079525166702606),(1010,1360145915297792014),(1011,1094477525801844870),(1012,282280554095039643588122443794),(1013,1396182408629731366),(1015,3468204081731334258702),(1017,175930250043445),(1018,4722636731286102032410),(1019,139104396075240),(1020,1139547611231568050),(1021,38689869402176441069002778),(1023,3121473),(1024,563016481592705053),(1025,3383643),(1026,3416379),(1029,1134987379708313724),(1030,15503843530),(1031,2072776),(1032,3481903),(1033,176474837794830),(1036,4722830405312002261006),(1037,16980336840),(1038,3416445),(1039,3514655),(1040,1139547611231699122),(1041,29922832695026112912244742),(1042,576493740873793550),(1043,3383631),(1044,3416411),(1045,136350046101534),(1046,139104932995305),(1047,139104932995256),(1048,9298280537558256320614),(1049,13893181582),(1050,139104933011688),(1051,2744607),(1052,138548934582331),(1053,68725785362461),(1054,1035930179346415677),(1055,1089973374874959933),(1057,13208413754460270542886),(1059,8633787858466026315806),(1060,14295416979),(1062,8486340030308973068315),(1063,576512431430483982),(1064,3481969),(1065,13356375013869389955087),(1068,1657391190910009447),(1069,101716705247376),(1070,68727261855800),(1071,1035947773277192231),(1072,1445725857519665212),(1074,2028404384168011861222355525255174),(1075,264949393987766173110248816646),(1076,9298275992726473170974),(1078,1360145915297710094),(1079,1117021357562339383),(1080,576493740873826318),(1084,1117021362931564587),(1085,1612345298024710199),(1087,129207784136843),(1089,1441222257623359536),(1090,13577348635934797389872),(1091,1139543212648317098),(1092,13651108582383788974135),(1093,120410080764051),(1094,3481963),(1095,11585073225236054728730),(1096,4722848419710847377458),(1097,132506990731465),(1099,1058466323049865370),(1100,16107307057),(1101,2535600816102142132265419658395682),(1102,13893181590),(1103,14161633480),(1104,13893206166),(1105,133605361270938),(1106,255045873673483131460744527882),(1108,16308953235),(1109,13893189833),(1110,14698111123),(1111,115462614106247),(1112,1135044011537268948),(1113,10403102867),(1114,1794248),(1116,3837386676579871416342),(1118,16710967353),(1120,1121530463741853896),(1121,1914089222441615402),(1123,8539496120686536751460354921783334),(1124,16309248150),(1125,13577380161132188794897),(1126,133605831172309),(1127,129207314800838),(1128,136905573867689),(1129,819734300642762767),(1130,120410617782426),(1131,175930249535505),(1132,576512435457507354),(1133,307042983687456028022492430370),(1134,175930249510941),(1135,138554640253160),(1136,13356005721448725102666),(1137,10551960980964509982742),(1138,127007687565462),(1139,1139539913509298381),(1140,1099011914909311159),(1143,27918336094),(1144,576529479565672542),(1145,14094360755),(1146,576512431430516758),(1148,563009331009093680),(1150,175929444196377),(1151,4722789854223926706202),(1152,4722789853673566847002),(1153,126457931743432),(1155,129207314800775),(1156,1121530463943016629),(1158,136904768413865),(1159,15906537672),(1160,13208413754460270772294),(1161,129207784259659),(1163,76473487400253688167121097),(1164,1121529913046130869),(1165,136905574195431),(1166,1441222253462552605),(1167,9298276039463033012434),(1168,41875712504042078660114793304267882552),(1169,15503868111),(1170,136905372827879),(1172,563001634427650090),(1173,66526762164272),(1177,1135044011470176487),(1178,1878135743378858044),(1181,14020610933906588794929),(1182,60147527923586310206996494),(1184,1135039063265132746),(1186,9298240006267967471818),(1189,16711614581),(1191,576512433309745181),(1192,14094033031),(1195,129758144512205),(1196,7383693401798483610300883088785451),(1197,9298276039463032750258),(1198,133055538430150),(1199,133056410894537),(1201,1720479),(1202,136904701657289),(1203,13289054361),(1204,15503794326),(1205,132506990485703),(1206,16309198998),(1209,1094504467595583690),(1211,139104530219221),(1212,1139544311555596466),(1213,1378133375638200343),(1214,111838108835827811588194388),(1215,1085496717980950733),(1218,13318999609771288756258),(1219,127007821807820),(1220,127008761258150),(1221,8966180598543021719758),(1222,15503376519),(1225,1139543212648186057),(1226,1396214294534086678),(1227,1139545412074021063),(1228,1139544311555645621),(1230,226507985715248),(1233,63144820480378256494269469948987801634),(1234,1135039612953878729),(1235,679959),(1236,1666466566462398514),(1237,13208386729564038815782),(1238,136901546647657),(1239,1139547611097555113),(1240,1044962122311057576),(1241,16174678121),(1242,1085496717980852429),(1243,11585690271164783878194),(1244,138555177189608),(1245,1135044011537342695),(1246,1135044011537342665),(1248,132506923630797),(1249,9298280542511964815540),(1251,1441222257891827768),(1252,9298276032309361516649),(1253,828762947891413043),(1254,1139547610493149365),(1255,4722888963654916227154),(1256,1612416766616059942),(1257,13208990287230585585702),(1258,136905506611381),(1261,129758144053347),(1263,1094498968963309715),(1264,1085497268139040913),(1265,10551960978765486702617),(1266,9335169527061702738093),(1267,1121529913650503881),(1268,1085497818096500936),(1269,11584825526706189361181),(1270,1058462474557808840),(1271,1035948325114331336),(1272,136903493353653),(1273,1139547611030405333),(1274,13651153627726985224245),(1275,133055538389193),(1276,1058470171139195019),(1277,129207784562827),(1279,13208413748962376736809),(1280,282280554205729115229634494482),(1281,1914089222441812010),(1282,1612398074985767010),(1284,132506654941367),(1285,1121529913046376658),(1286,136905506963669),(1287,1094495119531794579),(1288,129206509478030),(1289,1135039612953886923),(1290,9298280541963685560521),(1291,9298280541963685626060),(1292,16308682899),(1293,132506721919145),(1295,1053962173465329865),(1297,139104396075184),(1298,1338782651207984607975840436797446),(1300,15503843475),(1301,136904701190297),(1302,626472622208523650349258932396),(1303,113812943519879),(1304,133604555956371),(1305,119860660609139),(1307,129207314800841),(1308,14094557385),(1309,133605361311945),(1310,139104463044815),(1311,139104932528309),(1312,1139547610493157557),(1313,126458133070024),(1314,139104932962536),(1315,16980582641),(1316,4722789854223926640666),(1317,12765570287405265018909),(1318,16980238486),(1319,8043618171433854951451),(1320,13892763783),(1321,2150183023526277184971203076702218),(1322,136351656902713),(1324,14020102025498287628317),(1325,297137347494716228791800496162),(1326,8043600130098720235574),(1327,824245603361079320),(1328,1747451634491203618),(1329,122407096840658888262115334),(1330,1638557),(1331,1819509228529131554),(1332,819754099772031030),(1333,601707171482019217629267410998),(1334,139104395698349),(1335,11585118287072999202845),(1336,1288079523287638030),(1338,13892722823),(1342,98416425255046),(1343,9150639029324163661929),(1344,8966135548799832473746),(1345,133605831172274),(1346,133605831172277),(1347,16616688737389691836617105506075492358),(1348,8966135553747634798738),(1350,1040455772025569414),(1351,15503843478),(1353,138554573168812),(1354,127008761307302),(1355,127007821758663),(1356,1040455772629549190),(1357,1058470171944542378),(1358,1116991675178483832),(1360,11031603344631304355874),(1361,576512432571498534),(1362,11437499272096421175334),(1363,13355924648408021327914),(1365,15638012054),(1366,11584825526706189508647),(1367,11142297334716589015057),(1368,1121530460318908568),(1370,4612208486017445126173),(1371,124806650757288),(1372,1121528813870399654),(1373,1396198901371297842),(1374,8634058074443668545626),(1375,136905372827849),(1376,9335174031210683580598),(1377,129207784546474),(1378,113260302041103),(1379,4722789851473268383758),(1380,111225898279992691517685777),(1381,4722776353871411855374),(1382,38689795615197945328222222),(1383,134156727894235),(1384,510087517066062512724203790358),(1385,8855274911783164182555),(1386,1085496717980573866),(1387,1135041812513841332),(1388,9187577560622870315190),(1389,16913399937),(1390,1135026967093543067),(1392,3948013091778749259793),(1393,837768498281513018),(1394,810742502202261534),(1395,1094503917571063974),(1396,1094503917638443174),(1397,9335169527061367193780),(1398,1139539913509134509),(1400,1139547611231781052),(1401,8486321992267675230262),(1402,138553096478876),(1404,945855987910377618),(1405,63140865388220204789723465664258441250),(1406,1558304301049831450),(1407,9150404784419448447030),(1408,8892141388778314014750),(1409,9335174030106943537182),(1410,8043492043707663343646),(1411,1139544862318485692),(1412,175929981067281),(1413,1630362445917470779),(1415,1466515),(1416,113643749955257346237980728),(1417,16309248135),(1418,111229772163807112736407569),(1419,932356187030143111),(1420,614091710621479308325842731142),(1421,120410617364555),(1422,563016481593081916),(1424,1040418382992457758),(1425,130304208887976),(1427,98967590625448),(1429,927840490828922958),(1430,1035941176207327271),(1431,136905372401833),(1432,981870484633411611),(1433,86446239585475346231975950),(1434,9187564043226314096808),(1435,711654509138894875),(1437,8486186851288941322263),(1439,1117019163639873575),(1440,1035926881885814886),(1441,133606300934345),(1442,133606300934298),(1444,411077715929231053555777610326019267510278),(1445,86441664356074460052430873),(1446,115460734533766),(1447,175930451304508),(1448,1441222253529718809),(1449,9187311814154826997899),(1450,4722789852023024173073),(1451,16644964481),(1453,13893156879),(1454,1950089428668399654),(1455,6272586617478584557643),(1456,120410415964299),(1457,117570471193471488694116358),(1458,1139539912234213546),(1459,1085496716705767594),(1460,1085496717511073962),(1461,117570471175457090184601610),(1464,136905372541104),(1465,13872496542763753201720),(1466,1612416773058781222),(1467,891425031574052344718489354278),(1468,767614100285683726121861111835),(1469,16616688732437931716369072554770653190),(1470,1396217599444312114),(1471,4125806661722910743014263376384913609589063714),(1472,549957784193497929607120731413282958934050),(1473,14942159955973921456143),(1474,129206173704365),(1475,52174511276858908223245567086349860904),(1476,435613604454066501002861218304346774913064),(1477,13429788193594314154028),(1478,132506654941360),(1479,113812742193227),(1480,15053101672080754696236),(1481,8276139231400080858972935762116627),(1482,1139543212715466909),(1483,1010267275345448851108805279782),(1484,487304290122605574901487157182466651111458),(1485,68727060807739),(1486,1288079526509109279),(1487,247607957051781775102520213519),(1489,1116992773615460380),(1490,127556838817863),(1491,132506654736553),(1492,1441222257623244817),(1493,1121529913113469112),(1495,117269494108169190139822114),(1496,122407096840658888262115343),(1497,136905372278929),(1498,175934277034112),(1499,1288081175776321558),(1500,7584071740),(1501,113813011087375),(1502,576504187039596561),(1503,1116992772810154000),(1504,11807033199946923769916),(1506,8855419025868774957083),(1507,3948013102772724670478),(1508,1441222253261266973),(1509,1053962168162705475),(1510,157788307652637),(1514,11142108172536653242382),(1516,136905372786872),(1517,1932094270001618958),(1519,6863008500583537827867),(1520,136905372541112),(1521,481935191867383825),(1522,226511274639416),(1523,132506654679185),(1524,1445707163540013130),(1525,1612413468081176614),(1526,136905506594969),(1527,16616688715104353277841031299877453839),(1528,8855491110951476633678),(1529,1117005969499996217),(1530,122407096840672632358789126),(1531,13208386729564038815799),(1533,7626800101776549144912080545464376),(1534,1080992565912535083),(1535,86447494243346119557873678),(1536,927843788423381007),(1537,1288079526508879901),(1539,9298240005716868702286),(1541,8670987648569691291786),(1542,76473745663672969002844328),(1543,9335137998015013798060),(1544,9298140900131283918875),(1546,1135035761441079339),(1547,4722929496602325114974),(1548,14698045463),(1550,1117005966950203407),(1553,981871590654828571),(1554,86447494243330726261031036),(1555,8486484144393913065499),(1557,14698340499),(1558,166033839439910),(1560,129206508986507),(1561,1269907),(1562,1441222257623113745),(1564,139104530112690),(1566,9335169526511208923336),(1567,76473708765689471985008826),(1568,74962367019223544285446278),(1569,133605361115283),(1570,13893034119),(1572,1089999760335003691),(1577,8892389103253648031878),(1581,113813078196363),(1583,9187573055373639852232)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x193a22ac55f0f15 0x14ee4818389059e 0x237409b82730d45 0x1f040f785c10d06) (w 0x1b0438e82c10cc6 0xb34007853b0eda 0x24cc481838905de 0x14ee57a80290182)) (q (w 0x157e16785430c85 0x157c30fc5430ed9 0xe2406082ef0a76 0xa457a89331206) (w 0x1afc3e486da85df 0x1b1c3e486e28a77 0x3c1e4853b0662 0x1afc53886da8a77))) (q (q (w 0x1cbc21886d68abf 0x19f41bf807c8863 0x1cdc39f86bb0e72 0x2c5428f407d8e5e) (w 0xcc427486890f0a 0x207442883c90a62 0x17042e185c71006 0x18e600782c105b6)) (q (w 0x1f232dcbe90fb5 0x157a03ec12f059e 0x150c5f886550ae2 0xdf449a85c28abf) (w 0x18e4160838905b6 0x19cc19883d28ae3 0x15c400786c70d92 0x150c44c8ac50abe)))) (q (q (q (w 0x37c2a643d38c86 0x1a8436d871b0caa 0x9cc392455f8d7e 0xb045a788dd0d56) (w 0xe24274837c8ae3 0x200c40e853b0a62 0xb042b885c10b86 0x2d41398acc86fb)) (q (w 0x1ae4364869300e2 0x157c007837d0d66 0x4dc16686430a86 0x30403e843107a6) (w 0x2d3a1bec02905de 0xb0401783d38ffe 0x1b043b287670c3e 0xbbc1be84318eda))) (q (q (w 0x3c2a188ee86fb 0x1e442a484548ae3 0x1f429d88290ae2 0xdf421889030712) (w 0x1f61778af50182 0x1ce436b87050cf9 0xbbe39787370d76 0x1b8436a82c100a5)) (q (w 0x1c406f87ee80a7 0x14e007805306fb 0x1ae436280710b39 0x150c2af80530d66) (w 0x1b3c1be86ea80a7 0x14e00780530ebe 0xb0403881691049 0x1d8c30f86dd0e3a))))) (q (q (q (q (w 0x14c3a8876d0d82 0x148c1018287026e 0x67426c81e5170a 0x120423d867908b2) (w 0x240c44f84e51382 0x11cc52183f906be 0x14e0148af500fa 0xa1e34381690cf5)) (q (w 0xb043728861169d 0x23021bec543156a 0xfe41af80530fae 0x11cc4818a43113e) (w 0xa657a802900fa 0x2992029c65715f1 0x16a408b407d934a 0x1f40144431801e))) (q (q (w 0xefc1c4893c80fb 0xdba22ac00f077a 0x17b42f183890f42 0x1cda239c3310cd6) (w 0x12c2272c72f0bda 0x174442780ad1556 0xc9409a8ac5001e 0xa41f88a650252)) (q (w 0x2ac37e891f0712 0x299203ec07d0ba2 0xa403e83f1142a 0x1c6c56386a080fb) (w 0x572258c00f0db6 0x19640b8852d03da 0x17e44018851111a 0xcc414d83c9057e)))) (q (q (q (w 0x261a0aec00f0912 0xe240f6c3ed07e2 0x1cfc39c873d02ba 0x174420d872f0e6e) (w 0x1d642b5871a82bb 0xaaa14dc00f0eba 0x77c06b82ad033a 0x204440f811b05ae)) (q (w 0x1c413a81f10b82 0x1e143e0866b0cda 0x17b43c486e30e46 0xe242e882cf0536) (w 0x2b4166800f09ba 0x29940f68307077e 0x46c2088a648237 0xa403e815d059a))) (q (q (w 0xfb4174411b8182 0x7b61e9865c82bb 0x1b9435580b5176d 0x46a174c00f0e4a) (w 0x1c7208dc02902ba 0x3c3b582cd0ad6 0x46c0ae87310ece 0x46e03e80290182)) (q (w 0x1d521e9c0ef09c9 0x1d745f8875910b2 0x7c43c244118ebe 0x10442f683fd87fa) (w 0x3bc16687c10c5e 0x247c1c483d3059e 0x1f408d80ab0dfa 0x1c721e9c00f0182)))))) (q (q (q (q (q (w 0xb3403881f11032 0x1d9c07782cf0dba 0x1d44398800f0ec6 0x46c03e80c107a6) (w 0x1cdc2a0829081df 0xa4639f87390e5e 0x81c1358abb1555 0x157427085230a3e)) (q (w 0x1c6c478866909d2 0x2fc42a182cd001e 0x2eda1e9c0ab0ebe 0x17f422a87d3015a) (w 0x3c19283c900e2 0x139c09980528823 0xff419884110712 0x29941e980ab059e))) (q (q (w 0x46c07780c10522 0xb3456d802900fa 0x3be03e80c10522 0xb3c40c80710db9) (w 0x7c400782cd0e3a 0x1d8c06087310ea2 0x3bc3b3876d0a82 0x30d203ec07d0236)) (q (w 0x1f0434e867d0b82 0x3c39e8133026a 0x1cfc39e853f0052 0x244c1e440ef8182) (w 0xaac029838909ba 0x2cec224411b801e 0x295435b86750cf6 0x204408d819d03c6)))) (q (q (q (w 0x23bc33584b11052 0x4cc09a800f158a 0x147456e85d1021e 0x1f41668a65059e) (w 0xa41f883ed01de 0x46e13a88c681df 0xa460b48b3b0dc1 0x19a42ae85cd04a6)) (q (w 0x2ed429243d3801e 0x30021fec45716e2 0x1ce40f888190252 0x150c29e85cb07fa) (w 0x1cfc39a800f0e2e 0xa4532815d0182 0x4d4250885a87fb 0x115c55f8b710a4a))) (q (q (w 0x9ac5d582c88823 0x1ef44a085c105ba 0x6740d781df069e 0x4d41558899158a) (w 0x2b6c1f8810f0216 0xff45328411059e 0x14a085c02900fa 0x42c26d83bd0706)) (q (w 0x3bc1fe8a65059e 0x2d7a085c02900fa 0x9845718455035a 0x18cc21b8525121a) (w 0x43409a867d00f6 0x150c208873915ba 0x1cbc4ea83f107da 0x299411c86f30e7e))))) (q (q (q (q (w 0xa4168807d1802 0x304077810b1152 0x1ee08582cd001e 0x3be3be81690e49) (w 0x1a8c34180b516a9 0x4a409981350dba 0x1db429f8029001e 0x1dac03d871d04ea)) (q (w 0x23f4351410b80f6 0x7843de85c10266 0x1d9c36e81f100e2 0x1d8c2088169059e) (w 0x1f4014815d14ca 0x1c7406087310ea2 0x1cc4166807b0216 0x17b2014c07b0182))) (q (q (w 0x1cc40bb873d0a8e 0xfac08383890e6e 0x156c27b407d87de 0xaf415c865102ca) (w 0x2d42a6857509e6 0x3c13a854713c6 0x42e23f82d2820f 0x7c408d85c505b9)) (q (w 0x1ce4087c439021b 0x147439a81690216 0x1c5c39e854704ea 0x21c3d28be48217) (w 0x9406f89e30336 0x4e436b8af116a6 0x484558828f019e 0xe8c2a483830d3a)))) (q (q (q (w 0x2aac193823f0e72 0x234428f826b08ae 0x42c27d89e70b0e 0x1aec40787170e62) (w 0xa4397807d07e6 0x1b6a03ec00f0182 0x4bc12b86a1016a 0x14f434085b3026e)) (q (w 0x1c6c2318b2d0d6e 0x3c2b5410b801e 0x203c085875902bb 0x1d740d18bf30e36) (w 0x118c407410b8052 0x3c35b868682cb 0x6b600786688337 0x8e60f788131611))) (q (q (w 0x2ac327822d07a5 0x13844cb83be845b 0x1fac12b8207015a 0x66c0d681690aba) (w 0x9d4055822d026e 0x3c2d88bb68337 0x4dc11c8682845b 0x5a411680b50d46)) (q (w 0x66c36e876300e2 0x1c4218419b84ea 0x1e24374823981be 0xb3c0cd876b0d9a) (w 0x1f40b2880f0216 0x2b42cd419b8052 0xcc40f7845503c2 0x1e2459f868f183a))))))) (q (q (q (q (q (q (w 0x4b409785b70a8e 0x1b345e38788864f 0x20ac1e9c0710a8e 0x42c0cd8309064e) (w 0x1b520b2c02902ca 0xe243dd83bd0242 0x151c47785ed1052 0x1c7439486b90e46)) (q (w 0x596007810b02ca 0x66e0078acd0f09 0x66c2f68acd0ecd 0xb3c192827500e2) (w 0xc1c1df80ad16ae 0x17b43c4419b801e 0x261c1c4819b0ed6 0x42c1f583ef101e))) (q (q (w 0xa403e816516ae 0xb3c5db86d48337 0x2b41e485fd0fa6 0xc1c4c383bf0712) (w 0x1c743918331101e 0xfac1f7807d0336 0x66e007810b0052 0x139c2d980ad1329)) (q (w 0x17b41c4853d077a 0x7f43054327801e 0x1aa409b868907db 0x1e1406f8439020e) (w 0x1dc436386e30ef6 0x132c13a83270e06 0x18fc37443278156 0xc9c00786cd0f12)))) (q (q (q (w 0x3c495432796ae 0x1b45e4856c87e3 0x14f442785cd0b96 0x2d4083800f01b6) (w 0x9d437c87610d46 0x1a0a083c76b0872 0x10e4083813707da 0x1b743b1876704ea)) (q (w 0xb3c19386c10ed6 0x1f429480c10996 0x42c0b28b571796 0x1b52083c0290336) (w 0x20a408e87bb025e 0x10e433588ef10a2 0x1ae439187210e4a 0x42c083871d0e52))) (q (q (w 0x3c0cd816516ae 0xfbc28e82f6820f 0x42e014840b12ee 0xb1c3fb845b156d) (w 0x88c2b287ad058a 0xa41f583ef093a 0x1c6c596810c82cb 0x2fcc3ac87550872)) (q (w 0x1a2a086cb570eba 0x17620cdc77d155e 0xccc17f81a90b1a 0xdb40ef81b902ce) (w 0x18c25e81e106d6 0x88e007868706fe 0x78208dc4390235 0x88c0b4811b183a))))) (q (q (q (q (w 0x1ef441388510336 0xb742e085c50b8e 0x4b409785b71132 0x66a111c31516ae) (w 0x1aac40881371132 0x8b453880b50aee 0x1b9413a816900e2 0x66e3c786c90efa)) (q (w 0xbfe3628c030dc1 0x1e9417f81690235 0x9d43ed85c10b8a 0x2cfc03885608237) (w 0x7c408d86cd0dd2 0x46e5ab82230336 0x1d9c13a8169021d 0x203c08d876b0ec6))) (q (q (w 0x4345ab84650182 0x41c085807d02ca 0x182c33d410f8052 0x46e096812f14aa) (w 0x170408e81370af5 0x29c42bb87a510a2 0x7c408d86d500e2 0x1ae439087250872)) (q (w 0x2d5c087871d0e52 0x42c03e8165021a 0x41e01483f3020e 0x2362086c00f08e5) (w 0x2c14371410f801e 0x59627d81988237 0x41a0cccab71819 0xaaa0bbc02902ee)))) (q (q (q (w 0x2bc406784750206 0x136c1c18ab10242 0x147c11f8aab0746 0x42c27d807d101e) (w 0xa408381771582 0x139203ec02907e6 0xe4a081c73d0a8e 0x1cdc39e854707fe)) (q (w 0x117460041078e5e 0x40c0558389021a 0x1cdc39e854708c6 0xe2432d41038e5e) (w 0x2fea085c00f130e 0x41c274810b0f96 0x151c198869d0506 0x1ce439787370e7a))) (q (q (w 0xbba083c00f0206 0x40c0838137025a 0xa41f783eb101e 0xa41f980c10e62) (w 0x40c166807c8207 0x102c0ba84348207 0xab42f44107860e 0x7941658aab1802)) (q (w 0x288c3fb847f0aca 0xa0c34e410b801e 0x170404b82dd026e 0x45c2bb87a510a2) (w 0xb4436b8c0101be 0x42c39c81f10872 0xfac40781070e6a 0x151c398802907de)))))) (q (q (q (q (q (w 0x1f408186bb0e7a 0xa41f9800f0182 0x172204bc07d059a 0x15240f886d71802) (w 0x2aac39c80ad0196 0x161c28f826b08ae 0x30400784fb101e 0xb34014809700fa)) (q (w 0x290c189402980fa 0x299203ec0291206 0x3c08a409792be 0x40e00781188183) (w 0xf32083c00f022d 0x3c1e5410b801e 0x45600783c8821b 0xdaa08bc00f07a1))) (q (q (w 0x3c1b64119801e 0x66e007836e82ef 0x1722111c00f109d 0x3c41d42ef801e) (w 0xc4e00787c285ff 0x1732193c00f11c5 0x3c29e4333801e 0xdb600788ee86d7)) (q (w 0x19aa1b7c00f0cd9 0x3c0264383801e 0xe4e0078900809b 0x194a1e4c00f11e9) (w 0x3c49443cb801e 0xf460078a4a879b 0x273a11dc00f0475 0x3c4a743ed801e)))) (q (q (q (w 0xffe00787be87fb 0x2cca208c00f11e1 0x3c58e4431801e 0x115600788fe886b) (w 0x224222ec00f1695 0x3c5cd4463801e 0x11d60078aa288e7 0x292223fc00f1031)) (q (w 0x3c2de44b1801e 0x13760078b5489b7 0x1fea272c00f1771 0x3c3f744f7801e) (w 0x14b600789208a3b 0x305a0a2c00f0289 0x3c568453b801e 0x157e00786b68a7b))) (q (q (w 0xdba007c00f176d 0x1f4c060456197b6 0x228408580ad0bfa 0x1e522b2c32b06b6) (w 0x26f22b5c80f0a86 0x15ac55f8457148a 0x1f645a807c8ad7 0x1e0a2b8c5430e55)) (q (w 0x2e14262458d8a86 0x150c375459b8942 0x130427e890e8b53 0x5e440545b18a3e) (w 0x242455b4179840a 0x1bf427e83b10b36 0x314c06f83f90aca 0x11643e781790b52))))) (q (q (q (q (w 0x1ec0828af50b62 0x42a0bcc56b0c3e 0x20a4307851d08d2 0x16a42b9857501be) (w 0xbe402c8123184a 0xdc41ba81e5010a 0x1bf417b835b0cf2 0x10dc0bc80ab0f16)) (q (w 0x2bd42d88831089a 0x15ac30f807b020a 0xca082c543096a 0x4d409984570602) (w 0x227c1dc403394ca 0x414367417986e2 0x1ec3e780330a86 0x15e2019c61f0ad6))) (q (q (w 0x2afc0c881cd0a86 0x147c29284ff16e2 0x15ac01988b508ae 0x13ec416851e8067) (w 0x416195811480f7 0x40a0c8c67907f1 0x269c08b420580be 0x25e1ef809688d3)) (q (w 0x1cea2b2c245051d 0x1e9c083456b859a 0x15e606e891d0aeb 0x21222d4c07306ed) (w 0xb3405045b18192 0x117a050c52304d2 0x37408342699556 0x16f60bf81dc88bf)))) (q (q (q (w 0x2a1a2b5c2b10ad5 0x22c01f801702fe 0x40c08381e103be 0x171611b87d30b42) (w 0x2822e4c3a111c9 0xfc2ac402b8056 0x7840ef808b002e 0x1e943de800f020e)) (q (w 0xac1de45cd80e2 0x7340cb402b877e 0x128426145e9924a 0x17b60c38a5a8987) (w 0x9a22c2c5bd0b09 0xef429280a1031e 0xb742e282da8143 0xa24050418f8b96))) (q (q (w 0x17163e9836a8143 0x98c2e586591345 0x182e2a182b506d6 0xdaa30fc81d06d9) (w 0x6941c946338b96 0x18e61608b4e8727 0x1ba20f9c1f30f45 0x100c3c4463f9606)) (q (w 0x193e1ad834e8c87 0x202a329c3b112c5 0x26ec03e87cf0a86 0x2b6c01984cb137a) (w 0x16c4142800b0ba2 0x5e400f89b908b2 0x194c09c89bb00fa 0x148c1d883bd01a6)))))))) (q (q (q (q (q (q (q (w 0x132c4de8a65076a 0x2e56d85d10066 0x9ac00588b90ae1 0xed41de8523015a) (w 0x26e421b858d0762 0x26ec03e817905f2 0x174401984cb137a 0x56c42d400b95b6)) (q (w 0x4b403c401f810a 0x7e042801f051e 0x148c287815b0405 0xb4409c4179810a) (w 0x2140bc801f0512 0x64417b835b06ea 0x1f3c53288b50016 0x26e422c89bb00fa))) (q (q (w 0x174401984cb137a 0x34c4e1401f95b6 0x4e410183bd02b6 0x7c0048077074e) (w 0x6441ad8375010a 0x1f422c800b05ee 0x29944dd88b51372 0x174401984cb137a)) (q (w 0x2c64386400b95b6 0x27dc51888ab0602 0x1f3c1ee83ef101e 0x1ec51e401f8016) (w 0x7c005803387ba 0x1242a48602803f 0x2743e7837706e2 0x7c30283b9077e)))) (q (q (q (w 0x151c39e401f8016 0x5e62a387928093 0x1ce2147c5490f19 0x1642cc450f8426) (w 0x16362a387888ae3 0x20ac09485470d99 0x1ce22ccc0e301da 0x152436445d18a92)) (q (w 0x195e2a487668ca7 0x2bf232dc5490dc9 0x151c3c0465d8bf6 0x199e2a4877c8cc7) (w 0x19a600f85490eb1 0x1b42c7838702ed 0x178c08585cf065a 0x15cc2bb807f1052))) (q (q (w 0x2b406980c10272 0x1c1c1c4838b077a 0x195c18a87730e92 0xc8c29282f9051e) (w 0x7c01483eb12ba 0x196c5e28b57101e 0x2c1f9854907ba 0x100c3d68784865b)) (q (w 0x4342fb863d09a2 0xfbc32d8bc5065a 0x199c14783f30cae 0x14dc274895f081e) (w 0xa44ae83230a3e 0x203c1f583dd003e 0x4360058b570a92 0x77c0cd819d0905))))) (q (q (q (q (w 0x100c3c2889900c6 0x16842f1863d09a2 0x1a2c2fe85f90bee 0xf4416785d0865b) (w 0xfcc3298657065a 0x257c2078667051e 0x147c29b84e905f2 0x7c014895d0646)) (q (w 0x2d5c40783eb07ba 0x2c2a4810d025e 0xcb61c48962851f 0x147a086c10d051e) (w 0xe1e48d828f847e 0x1262cc82cf0091 0x2c086882d1489 0xf46416810d0982))) (q (q (w 0x80a241c00b021a 0x13042628a6d08b6 0x100c23584870a72 0x2234005812f021a) (w 0xcb419881150bf2 0x80c4af86628407 0x7c40789170b1a 0xc24265800b021a)) (q (w 0x12408b42038906 0x100c26886410bf6 0x103c08f858d0662 0xfbc196801f0836) (w 0xc24005810d0996 0x12610184e90906 0x14dc196c893101d 0x43424180490cc6)))) (q (q (q (w 0x2c1ee82030016 0x7c1ee80288093 0x120c02481790016 0xa448b83d28093) (w 0xf741f9880f0612 0x434024882b003e 0x116414640498016 0x6344d7840c82f3)) (q (w 0x122101c459106a 0x126005810d07a2 0x7c0d18a470015 0x2492005c0490cd2) (w 0x98c4ce401f8956 0x43602f81068093 0x193a0d1c00b0c31 0x127423d804f07ba))) (q (q (w 0x21441c1404f910e 0xc2626a836c851b 0xe0a1e8c32b0215 0x1e9c06043d39186) (w 0x27e04f815488b7 0x1492241c42b0a3d 0xe0a26ac51f0aca 0x76412b4537911a)) (q (w 0x163606f83c88acb 0x15522ccc08d0aa9 0x142425745d18466 0x2e3440744af82b6) (w 0x15f60c2857c8bfb 0x1eda320c24b16ed 0x131426081e5086e 0xf4e19883d28c9f)))))) (q (q (q (q (q (w 0x87420385910b49 0x94c12b8425011a 0x183c28c84f502d2 0xdaa10ec6510aba) (w 0x187c299440796ba 0x440d088648b23 0xf2408382a10076 0xdb4402836f103e)) (q (w 0x194e00585968c3f 0xad42c846578566 0x196e27584108b23 0xb640fa81f90315) (w 0x334301418b85b6 0x2c1b641f58192 0x14de29b847083f3 0x122331c2750e79))) (q (q (w 0x3b439c46678016 0x12ac26246698ece 0x19b62a0836e8cd7 0xb8c173846b0e8d) (w 0x1ebc07684688d6f 0xd409582d288d3 0x11d237bc4c7010e 0x1bdc0f287058016)) (q (w 0x11a237bc72702d2 0x7e41b588290fa6 0x1bdc16886e70016 0xcac5b080430ed2) (w 0x1dfc39d830d06ea 0x208a021c3770616 0x58c03282370562 0x77c024859702d6)))) (q (q (q (w 0x131421b81e5084e 0x14dc23784870982 0x20440d6860f034a 0x11a43b446f78706) (w 0x1f4c37b87871816 0x7e41b588290c42 0xcac16886e70016 0x1cec20782f906ea)) (q (w 0x17fc044830b0efe 0x1e52186c377061a 0x3413587931482 0x7fc02483f10652) (w 0x10dc26381e50402 0x2c0d6860f084e 0xbe4186872702d2 0xddc185877f0e76))) (q (q (w 0x27ec62480428403 0xddc185840f0402 0xfd43ca40438e76 0x1cec2728473107e) (w 0xddc18080430f1a 0x9cc319866e8087 0x4b409486ad0d96 0xb3c39d82d10e4e)) (q (w 0x16ec37342018016 0x1e541f487690402 0x2c39d883f056a 0x53a186c00b0b2e) (w 0x7a43b44469855e 0x16ee10086e701da 0x1f8a186c1f10619 0x10c02c85ff8b8a))))) (q (q (q (q (w 0x2c39d82010dce 0x9ac06e80a48087 0x23e4365821f0b86 0x121c3ca83e7048e) (w 0x13043fb800d03ca 0x10ac2cd8be7098e 0x233c1a3840f0606 0x1cec10086e71816)) (q (w 0x2e22006cb610016 0x5c5b18a61055e 0x78c08381e703d6 0x17040d287e50446) (w 0x158c3e985a104c6 0x1b2a052c00b06d6 0x25ac0f283fd07ce 0xcac2378487098a))) (q (q (w 0x29402c837506ee 0x1e1c0d2836d0c42 0x9240218769001a 0x1c2c3ba874b05a6) (w 0x2c39d82010dce 0x292006c30d0f1a 0xb4c02f80438492 0xac45bd8106814b)) (q (w 0x1f4c05c826d04e2 0xdac11180490b2e 0x2b4547421f8016 0xa7c157855287fb) (w 0x2eba319c11316d6 0x18cc1e4833316c6 0x2c1b585630412 0x18ce0af8a948413)))) (q (q (q (w 0x1dd43a580a50f0d 0x1cec10086e70e16 0x14ca052c00d0d1a 0x25ac3ca8487056a) (w 0x1b2c1f383e906e2 0x41c3b480dd068e 0x2c10086e70fc6 0x170c40e85c10f4a)) (q (w 0x1bde10086e700be 0x1c26100805f0dcd 0x1c242e2c5c5020d 0x2c10086e70b76) (w 0x1cec006868d014a 0x224c2078c3e8b77 0x1b2c24e83f5157e 0x7bc46b85790f2a))) (q (q (w 0x2c39d82010dce 0x29437b85bb00b2 0x1e3439d800d0d1a 0x121c2c8400d861a) (w 0x2c51184c50f2a 0x1c41b5818f03ca 0x1b9c38587750e96 0x1d6c3c6800b0402)) (q (w 0x1c402182d2814b 0x19c03682088087 0xb7410f82b104e2 0x2c13185c105b6) (w 0x294021878680cf 0x1d2c186800d0eb6 0x804373870b0eea 0x15d416d400d8e76))))))) (q (q (q (q (q (q (w 0x1b61a389f88087 0x29613980b505dd 0x66a10fc37b0675 0x87e10f830d80e2) (w 0x95a19dc28b1481 0x2b2433a437b84e6 0x7c428245758dca 0x1a1c16084da8a0b)) (q (w 0x136e00587830d8a 0xdba070c0e10d8d 0xecc1d345798016 0x16ee0f887908767) (w 0x148a37bc1f10eb1 0xd1424043b38766 0x3c41b830c868b 0x1c3603886e08e13))) (q (q (w 0x19ca39dc8990b2d 0x117c37547698582 0x5da3bfc73f0d9e 0xc7c2f6479386fe) (w 0xa1427f8520863f 0xe8c06483c0850b 0x16a42d643c18616 0x16b60f88bfc8b53)) (q (w 0x2b522f6c4fb09bd 0x150c4e3479f8356 0x1ea62a48b4e8f47 0x2ea231cc5490c71) (w 0xbcc62f47ab8a8e 0x178617885e08f5b 0x15f20f6c54103d9 0xc2d4457d882a)))) (q (q (q (w 0x14ee2a0853a8007 0x193a0a9c1530a59 0x2c16d452d8a8e 0x40c3d285c105b7) (w 0x5162a281448a8f 0x16422d4c53f0cb5 0x31405045918a86 0x54e28981528143)) (q (w 0x10e02f81ef0085 0x193e16382c5156d 0x1baa32dc2750da9 0xbec27143818702) (w 0x1ebe065896c85f7 0x1ec635180b50e39 0x1ece34e82830e79 0x1b6c3a880ed0e5d))) (q (q (w 0x10c452781068f6b 0xe8c11384e68863 0x1ee632d86e88f6f 0x1e3a331c6630e2d) (w 0x101a3dfc72504ea 0x101e353869b02d2 0x1dac3e0c2750f45 0x1b9403887588f87)) (q (w 0x28e05f80a28f97 0x20e435d82c10e7d 0x181630283b88f9b 0x11ee23d8b230909) (w 0x11ec27f891915b1 0x1a5414186e889ff 0x32e0658a5e8fa3 0x1f5e1808c5b1155))))) (q (q (q (q (w 0xe8c1e080ab09cd 0xfcc3754225844a 0x1f6646e86b28783 0x1b94017881d03f1) (w 0x2994359880f0dd6 0x17a44868ae4805f 0x8c0178285089a 0x20741e582ca8fc7)) (q (w 0x17042e185b51006 0x1b9c4dd86e50f52 0x2c45a86dd0fc6 0x1bac53286b30582) (w 0xa0c3ec45b5901e 0x7bc40047e38d2a 0x1f8c37481370cea 0xb0431b86610b96))) (q (q (w 0x198637486eb0d66 0x7e44028a6f0595 0x8c37586b30dba 0x29942da86610dce) (w 0x1482165c8b5101e 0x9ac3dc853109d2 0xbc0fc81a3103a 0x203c37585430582)) (q (w 0x8c1658a650d66 0xc9426681708047 0x1b8c2a086dd0db6 0xec451483a682e3) (w 0xdb431081711246 0x1b9c45a86e30a76 0x1bac37285410046 0xb0421a4171901e)))) (q (q (q (w 0x1bac37386e9064b 0x29943598023101e 0x203c16086ea874f 0xb5a266ca650d66) (w 0x135c61681f10496 0x25042408401033a 0x170436a81150656 0xdb4414863b0b42)) (q (w 0x1b9c1b588b50dba 0x19642668533090e 0xb2c011817104c6 0x203c37586e50a82) (w 0x148c5be83bc82e3 0x13a40b88389099e 0x16cc1d384cd0a62 0x1b54131836b0cb2))) (q (q (w 0x150416580230dce 0x5c640786eb0dca 0x26ec37484350dcd 0x203c37581710046) (w 0x1acc40786eb0582 0xc94375402394ca 0x203c3748a650d66 0x13a446041718dce)) (q (w 0x98c32c82c10a62 0x1bac0b886e50a82 0x29943598023101e 0xbfc32c893a82e3) (w 0x203c37582c104c6 0xb2e0058a650d66 0xb040d1417182e2 0x13a4160853085af)))))) (q (q (q (q (q (w 0x98c32c8a650d66 0x203c37586e50a82 0x5a421243258596 0xb3421c84010daa) (w 0x844374865f0dae 0x1acc45a86dd1182 0x1f1c01186e114ca 0x1bac37285410706)) (q (w 0x5c419282cb101e 0x8c01786e28047 0x220c3c440238596 0xc8c4ae402f8e46) (w 0x73457883eb101e 0x199a0b8c3dd0392 0x5c4108c52504d6 0x143429c417183ca))) (q (q (w 0x7340e483eb02e2 0x11f450f417182b6 0xa429c860509b2 0x7240e6880f02e2) (w 0x5c61ee83ef0386 0x1e4c21b802d1749 0x15a42f183690106 0xb60fe837f10a2)) (q (w 0x1cc406f8b370d75 0x114c40740839662 0xc9615986be839b 0x1c721b4c1a50961) (w 0x5940cc43a797be 0x2c44c818e8333 0x133638387730e92 0x1b2436683ff0d89)))) (q (q (q (w 0x13661bf88ca899f 0x14363e787c51019 0x148607182b30961 0x11aa2a0c4cb1379) (w 0x10921aac35506b2 0xbda2a1c18702fe 0x100c39a45b596e2 0x2bcc39146058e6e)) (q (w 0x19860d287d48cbf 0x112a3e2c00b06d5 0x16540d447e38c3a 0x1fbe40f85788fdb) (w 0x1fc624e8957023d 0x18c370812f0d0d 0x29437047fb80e2 0x1a1c09b812f0d4e))) (q (q (w 0x7c42a487fb005a 0x29451b8754814b 0xb3442640a58e42 0x1e940528549820e) (w 0x7b42e085c70ef6 0x1b143c182c10c72 0x28dc50b47fd8dc2 0x1df23fec7fd0efa)) (q (w 0x7a43bd826703da 0x48c3fe47ff8f06 0x22d41ec87ff00b2 0xf743c182c107b6) (w 0x1b82091c3df0d8a 0x294343812f0a92 0x171c3bd87a5005a 0xb0431c81ed0b82))))) (q (q (q (q (w 0xf743fd86c50f06 0x22d4091875507be 0x14d42438abe805b 0x13a416c85c3103a) (w 0x115c292851f04d6 0x1b14160802d0efa 0xf741ef88b50f06 0x10dc502402d8016)) (q (w 0x48e0768116814b 0x63a146c28d097d 0x1b9c34683d980be 0x7bc1ec45358e96) (w 0x1e0c16086c487b3 0x171e44c80488a93 0x1d8a3fdc3d906d5 0x74a3fec6e10a2a))) (q (q (w 0x74e16e82d903ca 0x1ffe1a580470901 0xd0402a804700a1 0x122023c073008a) (w 0xa0457d405183e2 0x8cc5c0405584fa 0x146458884451136 0x15424a84eb0a8a)) (q (w 0x196431e84930baa 0x98c0d684350b52 0x151435e86b50d86 0x261a02ac4eb0a76) (w 0xe241c586c107b6 0xea4304840507da 0x8dc24a889b0ab6 0x1ad436184350b52)))) (q (q (q (w 0x13ac29d85450d7a 0x151428d8517030e 0x1932039c4eb07fe 0x12d4267807304c6) (w 0x1ce36684eb0a8a 0xc7428c82d5097d 0x19ca18ec5450886 0x4b409b86b307b2)) (q (w 0xc7402a83c30d26 0xdac21a862f0c9a 0x1ad4361807304c6 0x1b3427585450d7a) (w 0x2a341db8a8080ab 0x1c55b8ab880e7 0xc2e185850c863b 0xbec29143418052))) (q (q (w 0xbee1cb84fd077a 0x166c0d8438b85ee 0x14920d8cb67067e 0x180a1d4c4591436) (w 0xee21e1c80b08e6 0x10b417b43ff8906 0x50c5538702885b 0x12242c84443827e)) (q (w 0x1b60368c0a888b 0xe0c111888d10a5 0x133e00580508907 0x32286c0b5001d) (w 0x165a006c727059a 0x145e00581e70ad6 0x9fe0f5827f0091 0x1a3429dc00b0abd))))))))) (q (q (q (q (q (q (q (q (w 0x157e139800c8a8b 0x1e322a2c6ad0a8a 0x2c131456b80a2 0x1b2a304c5c10bab) (w 0x288c3ca813505ae 0x15ac2a2866703ca 0xb5e356855f0016 0x298413d82b90c31)) (q (w 0x4d436580db0a96 0x63c08380af0166 0x1a343e980710892 0x1dd410086e707b2) (w 0x2c1b5870b0e96 0x2d4400645458d5a 0x1ab4005836b0b96 0x36409a86ca8abf))) (q (q (w 0x154c2a580af0792 0x63c28b806500d6 0x9cc13d82d50e4e 0x1b9c1ec868d04fe) (w 0x1c2c3a587750402 0x157c356800b06d6 0x88c0eb84828a2f 0x120c05a800c8907)) (q (w 0x1e340f284c5090e 0x1d6c28b80510092 0x1e1c10086e70a8a 0x3600586ad05ae) (w 0x1260f781370d19 0x14d2028c1370019 0x1dd43858051025a 0x124006800b06d6)))) (q (q (q (w 0xc4040400d801a 0xf2404781168063 0x1261b785fb01ce 0x952028c3590931) (w 0x16cc05a83c90532 0xbc4254408186d6 0x806168869a822f 0x163c107838d09ad)) (q (w 0x236c31286270a96 0x6f40c284b70936 0x11d418d803d002a 0xdac2d089ab03c6) (w 0xdb431d83830f8e 0x83e201853706ae 0x101a12ac1350ce1 0x23a4270820714aa))) (q (q (w 0x14fc27484eb001a 0x1a5216bc0ab0d5e 0x1a7c34b81290ff6 0x1a4c09a86710d4a) (w 0x98c32c85310582 0x1ac4357853f05ae 0x1a4c0f7825485af 0x2e422082c11692)) (q (w 0x1464298808d0466 0x193432c87eb04ae 0xdac13185a10b66 0x14fc352869f0d2e) (w 0xb3c52a869502d2 0x1abc166869b0d62 0x79c15f859684ab 0x95c220808d0aaa))))) (q (q (q (q (w 0x6b42d9821d0fd6 0x13ac27a8a5506d6 0x1a9434b816904aa 0xa5435786b10a7e) (w 0xb5c166869b08ca 0x29543d1421d8d4e 0x1ac429f836b0b96 0x95610e869d0d5e)) (q (w 0x98e51887d70d31 0x192c3d78c310271 0x299445a835f07f2 0x22a434c87d7032a) (w 0x3212ac255188a 0xad43578255086a 0x95610e869d0d62 0xa40f28b430991))) (q (q (w 0x10d4243800d0b2e 0x14fc12a807d0b22 0x1a7435882b50d5e 0x48434a421d843a) (w 0x1a845e6800e84ab 0xf7c34988c9015a 0x9ac46482550052 0x115c4de85250052)) (q (w 0x95610e86b100fa 0x4e216bc2631379 0x37c22d407780ee 0x2b4090869511ba) (w 0xed41de852304d6 0x11fc100436d8762 0x164042807700f2 0x6441ad81e506ea)))) (q (q (q (w 0x1a8c349836d05ee 0x2c16b88b514ca 0x1a9c10e82550f9e 0x1e641a040778d62) (w 0x22d422783fa810b 0xee41d8808512ba 0x64624385a8810b 0x1312100c1e51001)) (q (w 0x26ec35782010322 0x22d43498341001a 0x1ac4042830714ca 0xf741a0407780ee) (w 0xa43e78262810b 0x64603b880f07ba 0x48434a800b0b19 0xfcc34986a3015a))) (q (q (w 0x10fa100c07707ba 0xd540dc823509da 0x108c23584d70d5e 0x223431e851f06c2) (w 0x17dc27485e30f8e 0x45402686230bf2 0xcc410083bd0712 0x1a8448b86a90806)) (q (w 0x25744fb82f90646 0x1a9c006869f0d2e 0x1dc1ee86a3101e 0x13603b83eb0322) (w 0x203a08ac3dd00ed 0x454026807712be 0x195c349404d8322 0x11cc0f886b107e6)))))) (q (q (q (q (q (w 0x1de34e804d0d56 0x73441a4115859e 0x80609786708323 0x1aaa10ec1f10cad) (w 0x3c211ac04d09ca 0x17043d440f1856a 0x95605680c10f4a 0x942fd8105162d)) (q (w 0xee406783890cda 0xc04518889d059a 0xf7c53286a30052 0x1dc08a804d0d56) (w 0x8d416086930d62 0x298c2e741058d62 0x7840b1816b029e 0x17ec2d081f100e2))) (q (q (w 0x1a9c350866d06d6 0x414006809713ee 0xf7c53286a3062a 0xb0415f82bb0d26) (w 0x1a7c34b86b1046a 0x2c02686ab0d4a 0x173a026c1150d2a 0xdbc1e480110bf6)) (q (w 0x344fb86a10ac2 0xc5400586a50d2e 0xf7435180df101e 0xfcc34981150d2a) (w 0x945174097809a 0x28c444e82cd019e 0x203c1ee80970052 0x9603b8115009a)))) (q (q (q (w 0x32026cae70019 0x2ab455240779582 0x2a0c00640978426 0x4562c3800c820b) (w 0x203a11ac0b50049 0xbe45c7426385e2 0xbc606f84f285af 0x32191c4e70019)) (q (w 0x1f740864085810a 0xd8631e8b7e8683 0xdae0148b431169 0x321b6c98b0019) (w 0x2864006436f8ff2 0x1ce43ef8596871b 0xe6418e43b58016 0x1c42e243998bd2))) (q (q (w 0x145439743eb8016 0xf3a1fcc75f0ea2 0x2c14643cf8016 0xfee53f8784851b) (w 0x101e00584930821 0x32211c9d10a49 0x137c006439f873e 0x116e271800c889f)) (q (w 0x32205c40b0019 0x132c20644758fce 0xb7600582dc881b 0x32115c4cb0455) (w 0x1404006448389f6 0x1266005851a8927 0x3224dc00b0a31 0xe6c0064397872e))))) (q (q (q (q (w 0xe761ce800c8737 0x321d2c3a50019 0x2c25e43a38746 0x12de00584b88953) (w 0x12ea25cc00b0a65 0x2c29744bb8016 0x137e0058530897b 0x32270c4fd0019)) (q (w 0x2c16c4227844e 0x12fe00584be85b3 0xbba111c00b0445 0x228c00642ef8016) (w 0x103e265840e89c7 0x32273c4cb1161 0x247c00644ed919a 0xcce005833289e7))) (q (q (w 0x3227ac4cb12b9 0x2c0d644fb92ee 0xe0e0058382835b 0x3227ec6fd0019) (w 0x2c1e445018e02 0xf2e00583ca8793 0x26ea28bca0d0019 0x25cc00645198996)) (q (w 0x14be265895e8a37 0x32298c7990019 0x275400645339152 0x14fe507800c8a6b) (w 0x21c22a2ca3b0019 0x2a24006455f8016 0x161e542800c8ad7 0x322c6cad90019)))) (q (q (q (w 0x29ac00642218442 0x8ee005823a8b1f 0x321f6c00b07d9 0x256c00645919042) (w 0x1716589800c8b2f 0x27922e7cacf0019 0x2bc400645f78996 0x906120800c8bf3)) (q (w 0x2baa30cc9790019 0x132c51646238996 0x104600584108c97 0x1152025c04b0019) (w 0x2c5a844558016 0x19c65a2800c8cdb 0x32346c8c90019 0x2c56546999332))) (q (q (w 0x118e00584628d3f 0xb7a0a6c00b0299 0x2c14942df8016 0x11fe005847e8527) (w 0x12c2224c00b0891 0x2c5de44b18016 0x137600584dc8d5b 0x13da35ec00b1049)) (q (w 0x132c0a944f78016 0x1b060058a5882a7 0x3229ec00b0a79 0x277c00646cb8f5a) (w 0x1bf661c800c8dcf 0x32380c4cb187d 0x310c006470b9882 0x1536005854c8e4f))))))) (q (q (q (q (q (q (w 0x1672014c0290019 0x2c2bd459d8016 0x64e0c9800c8af7 0x1832087c00b021d) (w 0x2c0c7460d8996 0x17b62f6800c831f 0x323a5c8350019 0x132c56b407b80f6)) (q (w 0x19be005866e8eb7 0x2f0230fc00b0c3d 0x2ba400647758016 0x62e005818a8f0f) (w 0x14da2b0c00b0ac1 0x2c1e945378016 0xa16142800c87a7 0x15d21d9c4cb0765))) (q (q (w 0x2c18444cb8016 0x10e00580428613 0x322baca0b0019 0x2c39d41998332) (w 0x148600585208e77 0xe4a26cc00b09b1 0x2c2ff43938016 0x5960b2800c8bff)) (q (w 0x3207cc0f90019 0x1edc0064225844a 0xbe005802e8f1b 0x9fa27fc4ff0019) (w 0x2c3fd427f8016 0xda600583688f2b 0x322e3c00b0b8d 0x1cc006442d885a)))) (q (q (q (w 0xbee17d800c80e7 0xf623ccc96d0019 0x2c0e943d98016 0x206005808083a7) (w 0x1fd2024c00b0091 0x2c10747ad8016 0x6460c8800c841f 0x32005c00b01e1)) (q (w 0xdac00640f18716 0xe2e1cc800c86d7 0x1ce2006cbed0019 0x19742bc43998fbe) (w 0x1ebe275849a8cbb 0x280a3dbc2730345 0x1cc23eec3830806 0x2c2a1e9c72f07a6))) (q (q (w 0x1f7e37086e3108e 0x12ea3f3c4391355 0x1c5a18fc4a9063e 0x12a639b873517ee) (w 0xcca3fac64509f1 0x1aac39282730426 0x1fee10983928ff3 0x41a15bc2b70b3d)) (q (w 0x1e522cfc0d70fde 0x1b5438c86ed0e3e 0x200609a81290cf6 0x201e2e1881d0979) (w 0x188a404c3df0051 0x2782163c15b058e 0x19843c0480d88ae 0x7fc26248138e7a))))) (q (q (q (q (w 0x205e3e38382902b 0x191430e864109f1 0x9b413885810ab6 0x19160f58b988c83) (w 0x47e2f98033023d 0xb1c33182ad0345 0x92452384ab0bee 0x1b1415984f6858f)) (q (w 0x2af432045f3984e 0x4fc0ce8761110e 0x223c14e827501c6 0x14a425a82b30cde) (w 0x172c109840f0366 0x18f430787c50ac6 0xfcc16385f3035a 0x100c36340e387ba))) (q (q (w 0x13a408f80e0853b 0x38625585390bee 0x221c13a829d0c81 0x38415681c50346) (w 0x17cc07186b50d86 0x84c0d6860f0c7a 0x14a425a840f058e 0x3861ee83f30366)) (q (w 0x7c2fb81c90bf9 0x794329401f81c2 0x38e135811481c3 0x1322070c0e10cd5) (w 0x47e24d843702e2 0x47c40a853b0d1d 0x14e427481ad0ca2 0x12ac07082ad0bf2)))) (q (q (q (w 0x37c1a0411f803e 0x2e8c3b58b3f03c2 0x17c124827505aa 0x4dc0968bbf0f72) (w 0x203c449811f0b6e 0x17e41f983dd0492 0x12ac07082ad003e 0x38606f83ea803f)) (q (w 0x15ac082809b0d19 0x2be415b885c8137 0x13cc292826b01a6 0x20041ee86b90e56) (w 0x13a41cf867109da 0x26c08282270b9e 0x64c37786010156 0xe7c34688d50b8a))) (q (q (w 0x47e04d8105044e 0x26c08085c50b1d 0x5c427e811e82e3 0x5c62a288b4823f) (w 0x207436083dd0e55 0x120419384870ae6 0x12c38b86d50d72 0x1bbc30080fd01f2)) (q (w 0x2b42e283d50132 0x137a025c39f0d1a 0x1c2436a4099903a 0xcac1a6814b018e) (w 0x171408f804b09c6 0x1a34056853105f2 0x22d2025c1710e36 0x47c05580fd860e)))))) (q (q (q (q (q (w 0x6b2025c04b0a62 0x16cc3e2411f8c7a 0x7261588b7e838b 0x1352113c82903f1) (w 0x9d416c429d8406 0xb1e24487dc856f 0xe0a193c1b90351 0x2c1e043418bc6)) (q (w 0x43c2e086591846 0xf0636e83890baa 0x43c37583f31845 0x1b4436c86df0c16) (w 0x1b940a283c50dba 0xf563eb82ca828b 0xf0437487d10289 0xe24166839f0dae))) (q (q (w 0xc2c37080cb018a 0x27462285dd07aa 0x13d41a48370828b 0x31142ee83b7028a) (w 0x1ce20a2c3b1013a 0x2d6c1114371899e 0xb6a0a2c145015a 0xedc0a243c19132)) (q (w 0xf562058a8c828b 0x230226aca55099d 0x30540f944ed8906 0x4dc03c41f38f22) (w 0x2741bb8021019e 0x133a010c3b7028a 0xa04ec6e50f72 0xe0908021076e)))) (q (q (q (w 0xc1dc40219472 0x5160e282568243 0x1c620e2c24f0ccd 0x69429b43b7859a) (w 0x13d639682e705c6 0x9d416e81e51445 0x15ae18587408a8b 0x163e17282e71111)) (q (w 0x48a1a0c3410619 0xd02091c2e505c6 0x163a1a0c2e305c2 0x205c214411f823e) (w 0x1d1417382e102d2 0x177627082f68b1f 0x17ce17382e110f5 0x1d042f9830b0e89))) (q (q (w 0x1b640d683410c1e 0x2b434645f7859e 0x182e0db8a528bfb 0x19fa328c1730099) (w 0xd8c014466b825e 0x1b64031866a8cff 0x184c2f2830d0336 0x26c20587450be6)) (q (w 0x92417182e10cfe 0x47c2fb84f50e8e 0x163a08fc5f70e5a 0x47e08f87410616) (w 0x1d0c091c2270245 0x14c20b8c72d02e2 0x91c3a740fd81fa 0x91e16886d8844f))))) (q (q (q (q (w 0x5c405687090e81 0xb3416886d90d1a 0x47c38c82e305c2 0xb8e08f83b682e3) (w 0x1cb416881230db1 0x1d0c08f871905c6 0xacc4f5412382e2 0x1c641a0824682e3)) (q (w 0x1cb2123c56b023e 0x1adc16687f7044e 0x131c26081e5090e 0x1d3208fc11f0e32) (w 0x47c3a489110a3e 0x172c307879d086e 0x1f140d6862109d2 0xb9c17081f907da))) (q (q (w 0x91c3a2812305ca 0x134013898c823f 0x5d4026412387aa 0x102c12e41238246) (w 0x5d620584fd0246 0x48c1b6830313d9 0x89e20584fd0a36 0x102c28082a70481)) (q (w 0x243c113417582ea 0xc1c091417582ea 0x1e9c16c412382ea 0x7f433341758182) (w 0x41c3d382dc844f 0x14343d3866c8483 0x9763868b2c848f 0x1722153c34709c5)))) (q (q (q (w 0x3260028a990192 0x6f40f881eb11b5 0x1e3c3e0873885c3 0x48a171c7910e4a) (w 0x1efc0d142e58d1a 0xb9e2ea85c10f52 0x4f40e2871f031d 0x1f14224807103c2)) (q (w 0xd0608f83831022 0x1c8421c81370239 0x21440f08b3f07e2 0x29540f883831022) (w 0x4dc52a411d899e 0x133c08e8063177e 0x1a42a5411d8536 0x2daa1b6c11f00de))) (q (q (w 0xede08f83eb007e 0xedc1eac2cf0dc9 0xdb40f182970e72 0xfc4046823314c2) (w 0x1e3c3df825704a6 0x1dcc383872501de 0x6b42ae829b023a 0x47617383831022)) (q (w 0xe6214dc2cf0e71 0x171c09383b7859e 0x41a260c2e70f7e 0x2dac5c181e3007e) (w 0x298453384c1013a 0x62412b808d0466 0xfc42ae8811103e 0x6b41c1857905ce)))))))) (q (q (q (q (q (q (q (w 0x1c94383877301de 0x62608f87bf0f1e 0x154a260c3fd0445 0x95c1298b6b0466) (w 0x7ac26081d900ca 0xb9c1f8855d03ce 0x1c943838773035a 0x47c0c487bf0f1e)) (q (w 0x40c5d880c08983 0x2ac04d44f5823e 0x9c188804c8a1b 0x2d41ea4027931a) (w 0x3fc0808602809b 0x7042ab849681ff 0x23c0088357007a 0x1f2408581090972))) (q (q (w 0x200c2b7881d0182 0x47c2e085c30f4a 0x7061cc81a28213 0x117a188c3990a99) (w 0x12c440f83d583ae 0x1ce43728579076a 0x117a24bc3990d92 0x8340da818317de)) (q (w 0x12c40e083b5103e 0x1c1c2bc83c908aa 0x1b2439c86e50ee6 0xef21dac11f0732) (w 0x60c5c344b983ea 0x172c2b182db05b2 0xf7c56983108a37 0x31c05f86ab0dca)))) (q (q (q (w 0x13a426f43118d1a 0x1c9c18887248a9b 0x1af409b88988623 0x1f2c15682470d56) (w 0x1d6437280ef0556 0x225c167840b08f2 0x11d419182cd0e4a 0xe941eb8311000a)) (q (w 0xd42123c0091866 0xc8c12380ab1452 0x241888475074a 0x111a123cc33000a) (w 0x103406443118c3a 0x3266198247112e 0x14da1a8cad30769 0x1e143be840317fa))) (q (q (w 0x3241238c33112e 0x30cc1eb832b059a 0x21b45cf87048193 0xe9608f83831022) (w 0x1e42064c3a10191 0x118c1cc83e9079a 0x2ff406487250426 0xe8444b8785048e)) (q (w 0xef2064c7391866 0xab433643b5817e 0x1aac2ea85c10e4a 0x3bc11d82f90776) (w 0x141668a990efa 0x225c3c28247081a 0xeee1d08c330192 0x6741dd8b4d0555))))) (q (q (q (q (w 0x2a643be84030a6e 0x32416683d70656 0xe8444b8785081a 0x91c6198009000a) (w 0xef405684488193 0x1d6416786e50742 0x100c3c240c98192 0xe8400484b88777)) (q (w 0x1e3c16483e6888f 0xccc364826b04f2 0x1b9435580b508ba 0x1c941098579103e) (w 0x28c054835084f3 0x30cc044844704f2 0x2c3c12380c90e72 0x2f438a40a38742))) (q (q (w 0x9cc33340a38146 0x111c60c87f88153 0x91c06487390146 0x4941db83c08147) (w 0x2f62ea85c10256 0xa4a063c0c705c9 0x49c36440c984e6 0x9cc064866f0d16)) (q (w 0xb4439285d50b82 0x2f614d80bd0d56 0x1e52064c0bf0719 0x1dcc3838125823e) (w 0x49e34580bd0dca 0x2f141e4412b826a 0x28c05e86e50256 0x9e609b8234848f)))) (q (q (q (w 0x91c11a8137024d 0x1d9a093c0bd0dca 0x1b940958bc5021e 0xef41c480a3017a) (w 0x49c392800903ea 0xcc44ac8aa6824f 0x7d608f88668257 0x2123c11f0aa1)) (q (w 0x47c2ab4001823e 0xa6e08f85588527 0x152a164c11f0bad 0x47c2a74351823e) (w 0xede08f8a62871b 0x10fa1e0c11f1149 0x47c5a4443f823e 0x11e608f8b8288bb))) (q (q (w 0x2d8a25cc11f16d5 0x47c079454b823e 0x153e08f856c81e7 0x63a2a8c11f17e9) (w 0x47c2e6418f823e 0x156608f861e8aaf 0x19a104c11f0411 0x47c1ec4067823e)) (q (w 0x15ae08f8a2487b3 0x51208fc11f041d 0x9cc0a2c72501de 0x136392804d0e4a) (w 0x132107c5c105b1 0xbe4384404d859a 0xb3c37283b90adb 0x2b419583490eb2)))))) (q (q (q (q (q (w 0x3fc346860307ae 0x3fe051839f0b8a 0x15e440f82cf05d1 0x13418582cd0eb2) (w 0x3fc014404d8d56 0x1b24096837c85d3 0x13b453284e90f22 0x227416681891182)) (q (w 0x3fc3b382e90616 0x13602683bd0712 0xee419182f917d5 0x15743078259040e) (w 0x2b43be80ef035a 0xb34392804d0006 0x20a026c2e90616 0x44429e40838222))) (q (q (w 0x41c5ea82da81ff 0x1f1440f85cb0b42 0x7b439b41898af2 0x1a220f6c7390e7e) (w 0x12c2174c6e30086 0x18e4359437d81ba 0x1f043c443d78dd6 0x12c63c587230e6e)) (q (w 0xd261a488ab1169 0x1e2a29ec21504b1 0x156638987790ab2 0x15be0f7806303bd) (w 0x3c22c7c8171355 0x1ffc0d845c797c2 0x17fc37541b1893e 0x1d7c1c085c98eda)))) (q (q (q (w 0x1cac03f82cd0e7e 0xa0c2e3879680ff 0x9ac09981b10d62 0x2b8412087cd0f16) (w 0x1fc0f7805f0086 0xb34608876d0e7e 0x1cfa03fc6eb0e56 0x1bac166876d0bfe)) (q (w 0x60c0da8a008703 0x68c024852108aa 0x4d436787cd0ca6 0xe0402c83750656) (w 0x1db439f82490ef2 0xe0637582cd1822 0x1bac39f80710b91 0x1a441c0875f059a))) (q (q (w 0x1fe168824900fe 0x199c15f82810aa5 0x17542e087f30ca6 0x125e56984968703) (w 0x93622a824d0791 0x171e3a5816504d1 0xc722e4c3510aa5 0x142e48d81790a16)) (q (w 0x1f7223dcab708f5 0x143c392411f823e 0x2f64122891a8a1f 0x173611982d8848b) (w 0x2ea2ebc21904f6 0xe342ec40bb871a 0x1b3c02a86c88be7 0x17de0618a5080ab))))) (q (q (q (q (w 0x165e0a581490b2d 0x13da279c0ab09e5 0x138422d44f79846 0x227230ec3970c27) (w 0x187e53280218042 0xaaa31cc23f0a49 0x5542cb422b8456 0x19ae13585248b2f)) (q (w 0x1ade0f8818f0f89 0x43e1e489a7021d 0x64e21682f30325 0xf22216c2ad056d) (w 0x5411d46c181ce 0x10429b40138026 0x60c2de46d9807e 0x16f615a87b68307))) (q (q (w 0x15d2384c2b10b09 0xcfc2ee439b8736 0x162e149858a8aeb 0x78a223c4470c05) (w 0xb7a2eec13f027a 0x146a386c6eb056a 0xa642a7451b83ce 0x16b40f047158466)) (q (w 0xa0c33745ad83c6 0x1cb63e681a28e33 0x1a7a3a0c49d1729 0xcc411781f50032) (w 0x12ac39b8ae307a6 0x13145118ba7090e 0x19f21e9c73306c6 0x7941e9469f826a)))) (q (q (q (w 0x11240c781eb01ce 0x1bc4399807107d6 0xf142be40e78f8a 0x199c189849b057e) (w 0x1bc434e87b30346 0x1cf427585d50c9a 0x4cc3e68636878b 0x39c39f87f3078a)) (q (w 0x1f140fc85cb103a 0x39e25a841b0e7a 0x39c1e2c0ed07d5 0x49434f843081cf) (w 0x15e440f873300e2 0x48c0fc86210886 0x15e440f8b9d01ce 0x10c409a868281cf))) (q (q (w 0x1d8437c8071024a 0x39e0738579103e 0x199a1e9c49d0659 0x11e40a78a670502) (w 0xda410b820d0562 0x1f142ff85630546 0x1cbc3da875d0eae 0x39c08887530dea)) (q (w 0xfe2151c3d30616 0x4dc34e43d381ce 0xc2c1e943f98cfa 0x1f043af42a38546) (w 0xf4e397875d0e36 0x62c3d582b108d1 0x1bf20c5c3510526 0xa2221c39711e6))))))) (q (q (q (q (w 0x11e42d342a38546 0x76183801c88d3 0x153a151c30b0545 0xccc02d805d0466) (w 0x1760d182230792 0x39c151830b0ea1 0xa8e19c804881cf 0x1ada19cc4b90aa5)) (q (w 0x15f61f584490226 0x1ccc378872f0e72 0x2b1234fc0e70c6f 0x1ea419286f9826a) (w 0x4443e285ff0b96 0x39c34f83c50eb2 0x20c1f9876c878b 0x1cc43d483eb056a))) (q (q (w 0x1d443e285cb0ece 0xf22073c0e7078a 0x49433e43c587fa 0x39e18580e687fb) (w 0x1a7e20a84170975 0xb4a2c2c1a50b09 0xa4c2ca47438222 0x1d1e1f5875c8e8b)) (q (w 0x1ca43c781f100cd 0x19c2033c7770e1e 0x99453e878710fe 0x102c1728027020a) (w 0x282445a426581ce 0xefc06e82548ce3 0xf7418386cd0f9a 0x1cf407388b507be)))) (q (q (q (w 0x95607386710f1e 0xf743e684350e7d 0xa0c0ba474987be 0xefc06e8025015a) (w 0xc1c02a87cd12ce 0x39c45a83df07ba 0x39c12a86710e92 0x39c00e88b482eb)) (q (w 0x19c39e401d82ea 0x1d2407340678eba 0x19e0ba801d00ce 0xefc06e80ad0791) (w 0xf7c1ee830700aa 0x19ca02ac0e7116a 0x1540334175826e 0x26c132801d803a))) (w 0xc2c073801d0816 0xacc126866e80ab 0x19e2ea85c101ba 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805962143481282566),(1,14161666199),(3,98967590600871),(5,1711543796972363835),(6,136901345615986),(7,157235464626198),(9,517972787932028935),(14,9150625505336041037855),(15,139104395567159),(16,1695945),(17,13423067166),(18,1245208),(19,129208119517298),(20,14631420018),(21,9187514477789003972758),(22,136904634490982),(23,11807033228536776048688),(24,45199106591100377962499118894051065862),(25,139104932995279),(26,128103306305670),(33,32987429421073),(34,13892804747),(35,113813211979915),(36,50032745373715),(37,120408737988662),(38,131953945624688),(39,1139543212648317134),(40,2515288693821595278891962281033762),(41,945855989319712920),(42,1117021915707818015),(43,1121528813870399670),(46,34456525933561299570180113),(51,32439284260893),(54,1058470171944542394),(57,571996609321662447126827810930),(58,127007485730951),(59,9335174026812032729202),(61,139104932995186),(62,15436726472),(63,9298244500518859669618),(64,2250768520160596975641),(65,981886983817388059),(66,16980435058),(75,777520040665260331767880409137),(76,229256563949628),(77,1017933924792713330),(78,1117024661198323742),(79,950359037580492934),(80,1121528264047124633),(81,131956093378672),(82,1612416773058781282),(83,9298240006262598221958),(84,3691380761),(85,15705358563),(93,16321753051493542756696070),(94,16107430000),(96,157232243359766),(99,1058472916696588402),(100,10268860530),(101,100615447625752),(106,166033839407118),(112,50033080918045),(113,139104931954745),(115,1117019715812147231),(119,1080990366620844071),(120,1121508470824583282),(121,222846737750257574251306500102),(124,1058466319492538482),(126,15503941746),(127,927843788288942102),(129,157232243326990),(130,124259512238194),(131,157232243359758),(132,436943330585811472800078864689168600219663),(133,190221619118106),(134,157232243359761),(135,6107160602),(138,139104932528242),(139,1139547061341700301),(140,1504246261309063182),(141,8634058098081557733406),(142,1117024664419942582),(143,2515303549404408924402198767779874),(144,13893157015),(145,129208120197234),(146,54977863344145),(147,16107331696),(149,7383693401798483610300884095459404),(157,80273610948643),(162,8855473083357954768918),(163,94018043199622),(164,98416089710726),(165,124804368777350),(166,111234457600773039487164461),(167,14905419600110310195234),(168,92918531571846),(169,76171182108771461058199608),(170,99515601338502),(174,8121098295),(178,139104932405362),(182,138549002207248),(183,10847144912192706764806),(184,1414162721943052317),(186,85772174852112),(187,1504246261309030414),(188,136905372278937),(192,7302553858654636807934968194465862),(193,166030081343529),(196,32438814498830),(197,6490670684883363956988357170511878),(198,136904701657257),(199,15975330754185769771022),(200,139104932913266),(201,9187519000631897063538),(202,1117025214578606280),(203,136905372786864),(204,1139547607003398258),(205,1504245711217672206),(209,491576),(212,10994736881380184383498),(214,420),(216,1085496716705767610),(224,1080966175620202552),(226,30239791308823),(228,33798608172834084806772845579677294219875745857570),(230,139104932929767),(233,11806979151805337927736),(244,129207314800782),(246,9298240005715526123578),(249,747791954910496507633370128401),(250,32342455257716895141478406),(251,15089945614031377539106),(252,416),(256,87421375152144),(257,1139547611097522345),(258,157232243326993),(260,16616546745664767841152857628687286278),(263,27649343544),(264,16712007728),(268,11289668611578937106450),(269,11289920813158069854226),(270,7583784989),(271,55501962298995931478468345432904032266),(272,1121520564580032626),(273,2080555022),(274,1053956124540297330),(275,7583760401),(276,837769598330101906),(277,465521978768795551508016021619),(278,2914837795464362057750),(282,83566574952471),(284,481935193209561117),(285,517972787932479526),(287,128108541395150),(288,252227969492402190),(289,139104060121269),(290,136905372786869),(291,1787947744971800582),(301,1058472916629209118),(302,69520835506141546326319119),(305,2072781),(307,9298244509316563935374),(308,1080992019109970070),(311,136905372336297),(315,136902688170168),(316,79718284255255),(319,335897),(322,9187564043223428407410),(323,1035927979517337616),(326,62129386946608),(327,1121530463070601422),(328,8486213926214093299735),(329,1823976541990764550),(333,1841990940500246534),(334,76473745654669071705620632),(337,817072465820229513076147380234),(339,1058466322848104562),(347,175929981108279),(353,2515266397298923014271456770277404),(355,4612203994514123972650),(356,1837523629186318408),(357,132504574214174),(363,113808983547975),(364,21475328056),(365,21475328048),(366,21475295280),(367,1116992773749702686),(368,4575283464424284102690),(369,96723363845208145057464432),(370,129208119640178),(371,136355549462588),(372,8633787874409145925658),(375,252227969492369422),(376,27505128679287941501263894),(381,136903493369970),(382,1468216364308684806),(383,8389001245),(388,63779392602162),(389,1892559),(390,1504245711217672223),(392,15053047625036465766440),(393,563016481593032760),(398,9187564043223227007144),(399,61146921975065661993044060364001869858),(401,124258908258418),(402,927827290380279867),(403,10994750418568285085706),(404,8389091376),(406,139104396083431),(409,30790016974870),(412,2028377149487147582856308617043978),(413,1139547610493132953),(416,100060860121119),(418,1062978718434410635),(420,14698537099),(424,1751918947952836614),(426,1630361895557537869),(430,74962293200719308108980422),(432,4694475664285441633123424192337446827991564322),(436,58827899101210),(437,15638052978),(438,1751943688038268943),(439,1139547609016713330),(440,131953878057016),(445,1396146123604959254),(446,270248416054075421),(448,14315236417679198126114),(449,424),(451,1121530463808798926),(453,1121528813869924466),(454,1769933346462318598),(456,1522266157712302098),(457,58827831918618),(459,14295916658),(460,1080966175620202557),(461,1121520566727778418),(462,117112149532786),(463,14698569842),(465,14161174642),(466,2170465433432160301288859185176594),(467,8043618185727237677083),(468,16712081577),(473,9187460449436949430387),(474,14094114963),(475,14942272545964605792262),(477,8855491060922825105507),(480,31133529438102815655477258),(481,9298239957333793882171),(482,127007484796954),(484,2080587798),(485,940939013525403965817992208413),(486,68723436568618),(487,175929444237368),(488,190229135450138),(489,96723363845189453359792206),(490,10551803349480799199261),(491,11807051201152098902046),(492,1950113616514768913),(499,14698479773),(501,5301854234),(502,63779392733266),(504,8120623152),(506,16980181149),(507,8855491084563197567006),(508,102258473893904),(509,9150666053128802877545),(510,6862837368745768534047),(511,1121530463137849554),(514,194620672491619),(515,68727262289997),(516,1441220604195176496),(517,129208120270962),(518,15705333875),(519,15436898419),(520,8389558380),(529,13208990254245236752422),(534,175934545010743),(536,10552519497145680912398),(538,68727597850684),(543,299613227610234533879222730786),(545,139102516600946),(546,68727060914235),(547,8855423544313554976880),(548,5301854230),(549,13282196226605859799080),(551,134155586912370),(554,32989308665882),(557,134154512908402),(558,50180385232885341968700090921890496518),(559,1288061931101593614),(560,76171477306278366437531848),(561,58827899101234),(564,1382623779380936719),(569,8389533755),(570,842271545871089778),(571,1067482318196007054),(572,1823976542863245327),(573,1058456975187476648),(575,56628540211214),(577,139104933027954),(585,139104664330354),(587,1080966175754780784),(588,1693419988130136120),(589,1693419988130267192),(593,9335110971468507898056),(595,1058458625931436205),(596,886435798775119776134854410298),(598,1121528812594897041),(599,9335174029561348718773),(600,96723363845204846522581098),(601,9298240006267967209642),(603,1657386792527921232),(604,14351814606019314769930),(605,1657386792527921200),(606,1711436585663037500),(607,1657386792259289136),(608,9150666038282174726175),(609,9187564045425672847533),(613,911196410293036462894704099358),(614,15975961310915394265102),(615,925752),(618,136351656902769),(620,1657386792527716369),(621,76170812840636257952587798),(622,30788406132753),(623,208915598835772),(624,136905641074802),(625,120410080493682),(626,925756),(627,1135044010866016371),(630,9335174029561080381554),(633,76171477274750968814780530),(634,14943150779228225789974),(635,65892287042749350055206967),(636,921139219441970303187357696050),(637,139103389261938),(638,15168348274),(639,9187537018878160076914),(640,124259109585010),(641,927841589400092687),(642,1657393389933256784),(645,9187564043225441599641),(646,8634112174819372351602),(647,8855274924974552252467),(650,68725584125983),(651,136904366006386),(652,1135044011470151795),(653,1072090532096617398152890556458),(654,216195873938554894),(656,50031738830877),(662,1085497260689489976),(663,127008224387187),(664,14698463346),(665,12282126450),(666,136901480063090),(667,58830449360938),(669,458769),(670,11437499269896189689875),(671,986399381619105906),(672,1135044011469906035),(673,1612345298024603689),(674,11807055750386760491063),(675,270242368001851406),(676,1135033560404377661),(677,14351832620417824284678),(678,208923651973180),(679,34456525915544701768908806),(680,14942272559708702466054),(681,14315123789751604543522),(682,2312442300355490579888528234397714),(683,15238852620565614968863),(684,41875428258099370294367663538898681874),(685,15089887040847405711394),(686,3449143),(687,32988570402830),(688,50029859676174),(689,3547451),(690,11437233557518913028111),(691,3318025),(692,3481873),(693,143617366974359995321851920390),(694,896259761522335766),(695,166031557738513),(696,5276250723230369054746),(698,75264672234066509316030578),(700,428),(701,1441288232415461424),(702,508961738776133663),(703,14647165183078376472610),(704,14794739135668052885538),(705,3187043),(706,411078879733990672527643084857760322781218),(707,124259512262770),(708,3186987),(709,1328580582980009990),(710,9187577556224219463794),(711,517972787999858726),(712,1139547610090455154),(715,9298275986130812846194),(716,2312442300355490579888528234397719),(717,132506923385005),(718,56628540162062),(719,10402127886),(720,3547439),(721,3186995),(724,68727597850732),(725,616564261504849560192244039702),(726,11142914413086481104910),(727,98968060395688),(728,14295687315),(729,3547447),(730,1121528812595151024),(731,136349642858551),(732,75264524660099074420359198),(733,138554572242993),(734,68723436609561),(735,80273610948709),(738,14697947250),(739,9335174029561079971954),(740,247603725516224686323537100806),(741,3547457),(742,175925618974771),(743,134155586986098),(744,2312442301262406305528384630046738),(745,3318099),(746,413),(747,96725355237781912846278674),(750,20267163662),(752,136355616964813),(753,3481935),(754,3514703),(756,136905372786861),(758,1139547610090717298),(760,1035908187906162790),(761,1472695771055865862),(762,136905372393641),(763,13892788359),(764,1139547610761625714),(765,3514715),(766,14697775127),(767,50031738740750),(768,1058466323049701515),(769,1080944184179867760),(770,8634112156672665083962),(772,321),(773,2150183024433192946639856491315210),(774,9298280541413661278323),(775,3449191),(776,139103926173903),(777,1121513419297931378),(778,136351656960057),(780,1139534962686836850),(782,136903493304434),(783,1695901),(784,3416427),(785,9335169523759611019379),(788,15089999657227509891106),(790,1116972981198831736),(792,13651153631026661179442),(793,127008761307175),(794,1053922586415644778),(795,1080977172749303839),(796,1121522765146996920),(797,3416435),(798,3449203),(799,9335137963375833579550),(800,33801217365467661710479232388333880489371964375074),(801,9150638968851158327395),(802,487304290122605574901487157185215698616354),(805,626472622134709627167352127603),(807,1139535512979595432),(808,8671010155020405497970),(809,491568),(810,1135020366264647741),(811,3959816221),(813,819742001720664094),(814,58829979639834),(815,8634112154473641828406),(816,11142315362309506523184),(817,1116994974383554617),(818,11437526324480443850790),(819,458800),(820,8855419042361449373723),(821,16712007737),(822,175925887426585),(823,175925820325917),(828,16174915760),(831,14630666319),(838,14698070130),(844,1139534963089514610),(847,202317723639856),(854,43434736173073),(859,508961735756210190),(862,32988570370062),(864,50029859618835),(869,1121528264047370354),(873,113813010628679),(876,58830448975883),(883,1017933924591100018),(887,819735405792378934),(889,837749804301860922),(891,131955220398129),(892,113260302147599),(893,981864992377716826),(894,139102516559986),(896,76473708761182573218447475),(898,3221569574),(900,411078048925831928424854919469011013287970),(901,74962293205176722878677106),(902,9298276005923363708958),(904,91284894117785883143143462),(906,4206132396422405898246),(908,1441218405171699737),(915,120408805367922),(918,138550948626488),(925,16107307068),(928,1139543212648358045),(929,12483739679),(930,1346594981489491974),(931,1117005965338861594),(933,139104932921458),(941,1135041810433212531),(948,702640715096104976),(954,1441288232415395900),(959,86447494099215538185011214),(966,124257364500594),(969,12322933991431280402446),(972,14295416946),(973,13429788191944845393964),(975,1085496717980688557),(976,1720391),(977,175930249535544),(978,3383583),(980,21475762236),(982,270248416456818714),(983,13872514559911175979064),(984,8043600154838469697559),(985,1116994972370288697),(986,8043708259925788049435),(987,4026982425),(988,1116992773749678110),(989,12765628834200219279389),(990,3383599),(992,1441220608355950647),(993,96723216136084338197880887),(994,432),(995,3481959),(997,1080977170870697999),(998,138550948626493),(999,1695879),(1000,1116979579207491614),(1001,3547423),(1002,1360143716006101034),(1003,13893181579),(1004,11806627861685533605918),(1005,21475762232),(1006,517973337956999210),(1007,896339319089276680710371368990),(1008,15503401095),(1009,15053083657681976754216),(1010,1360145915297792014),(1011,108203325485551235583762470),(1012,282280554095039643588122443794),(1013,1396182408629731366),(1014,14905446625006609326090),(1015,287),(1016,9335137998015014060238),(1017,175930250043445),(1018,990463861641951598581708652594),(1019,139104396075240),(1021,517972784979566618),(1022,8486484145494968549435),(1023,129758144356491),(1024,12215099446),(1026,3416379),(1027,1445724207648178236),(1028,13825712242),(1029,1134987379708313724),(1030,9187564045973415370897),(1031,2072776),(1032,3481903),(1033,747790745615525802462866235440),(1037,16980336840),(1038,3416445),(1039,3514655),(1041,29922832695026112912244742),(1047,139104932995256),(1049,13893181582),(1054,1035930179346415677),(1057,13208413754460270542886),(1059,8633787858466026315806),(1064,3481969),(1068,1657391190910009447),(1071,1035947773277192231),(1076,9298275992726473170974),(1079,1117021357562339383),(1084,1117021362931564587),(1085,1612345298024710199),(1087,129207784136843),(1090,13577348635934797389872),(1091,1139543212648317098),(1093,120410080764051),(1094,3481963),(1099,1058466323049865370),(1100,16107307057),(1102,13893181590),(1104,13893206166),(1110,14698111123),(1111,115462614106247),(1113,10403102867),(1114,1794248),(1118,16710967353),(1120,1121530463741853896),(1129,819734300642762767),(1130,120410617782426),(1131,175930249535505),(1133,307042983687456028022492430370),(1134,175930249510941),(1135,138554640253160),(1136,13356005721448725102666),(1139,1139539913509298381),(1150,175929444196377),(1155,129207314800775),(1160,13208413754460270772294),(1165,136905574195431),(1170,136905372827879),(1184,1135039063265132746),(1186,9298240006267967471818),(1189,16711614581),(1192,14094033031),(1202,136904701657289),(1203,13289054361),(1204,15503794326),(1205,132506990485703),(1213,1378133375638200343),(1214,111838108835827811588194388),(1215,1085496717980950733),(1218,13318999609771288756258),(1220,127008761258150),(1222,15503376519),(1225,1139543212648186057),(1234,1135039612953878729),(1236,1666466566462398514),(1238,136901546647657),(1240,1044962122311057576),(1241,16174678121),(1242,1085496717980852429),(1243,11585690271164783878194),(1252,9298276032309361516649),(1253,828762947891413043),(1254,1139547610493149365),(1257,13208990287230585585702),(1261,129758144053347),(1268,1085497818096500936),(1270,1058462474557808840),(1271,1035948325114331336),(1272,136903493353653),(1273,1139547611030405333),(1274,13651153627726985224245),(1277,129207784562827),(1279,13208413748962376736809),(1288,129206509478030),(1289,1135039612953886923),(1291,9298280541963685626060),(1297,139104396075184),(1301,136904701190297),(1303,113812943519879),(1305,119860660609139),(1311,139104932528309),(1315,16980582641),(1318,16980238486),(1320,13892763783),(1322,136351656902713),(1326,8043600130098720235574),(1328,1747451634491203618),(1330,1638557),(1331,1819509228529131554),(1332,819754099772031030),(1336,1288079523287638030),(1338,13892722823),(1342,98416425255046),(1350,1040455772025569414),(1351,15503843478),(1353,138554573168812),(1355,127007821758663),(1356,1040455772629549190),(1357,1058470171944542378),(1358,1116991675178483832),(1360,11031603344631304355874),(1362,11437499272096421175334),(1365,15638012054),(1371,124806650757288),(1377,129207784546474),(1378,113260302041103),(1394,810742502202261534),(1398,1139539913509134509),(1402,138553096478876),(1404,945855987910377618),(1407,9150404784419448447030),(1408,8892141388778314014750),(1409,9335174030106943537182),(1411,1139544862318485692),(1412,175929981067281),(1413,1630362445917470779),(1421,120410617364555),(1424,1040418382992457758),(1425,130304208887976),(1427,98967590625448),(1429,927840490828922958),(1430,1035941176207327271),(1431,136905372401833),(1434,9187564043226314096808),(1437,8486186851288941322263),(1439,1117019163639873575),(1440,1035926881885814886),(1453,13893156879),(1458,1139539912234213546),(1459,1085496716705767594),(1460,1085496717511073962),(1464,136905372541104),(1465,13872496542763753201720),(1466,1612416773058781222),(1468,767614100285683726121861111835),(1471,4125806661722910743014263376384913609589063714),(1472,549957784193497929607120731413282958934050),(1477,13429788193594314154028),(1478,132506654941360),(1479,113812742193227),(1480,15053101672080754696236),(1481,8276139231400080858972935762116627),(1483,1010267275345448851108805279782),(1484,487304290122605574901487157182466651111458),(1489,1116992773615460380),(1497,136905372278929),(1501,113813011087375),(1503,1116992772810154000),(1516,136905372786872),(1521,481935191867383825),(1523,132506654679185),(1529,1117005969499996217),(1531,13208386729564038815799),(1534,1080992565912535083),(1535,86447494243346119557873678),(1536,927843788423381007),(1539,9298240005716868702286),(1543,9335137998015013798060),(1544,9298140900131283918875),(1546,1135035761441079339),(1553,981871590654828571),(1554,86447494243330726261031036),(1557,14698340499),(1558,166033839439910),(1560,129206508986507),(1566,9335169526511208923336),(1570,13893034119)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9360a4814b0209 0x95609e8c2d0e0d 0x44408186f901fd 0x1d7a07fc579103e) (w 0x4443e5807108e6 0x39c00e80fc84cb 0xca415a851a803b 0x1ce43b9879117fa)) (q (w 0xc2c00e40e78f8a 0xdf6159837c803b 0x146e00e840f0e01 0x1612338c6090a89) (w 0x16163bd876f0dfe 0x1be628a84730ecd 0x8341d2c3c10749 0xda423180e901ca))) (q (q (w 0x1e24387877710f2 0x1c061f986cc841b 0x103c443819d06fa 0x11b45c585368e93) (w 0x18ac32484f9052e 0x18f415782b10ab6 0x6f4236462b835a 0x18ac329820d0342)) (q (w 0x12d438787770a86 0x183c3c087890806 0x1cf43cb8749035a 0x6140be858e8343) (w 0x100c0d186670c56 0x7e431081a102fb 0x1ddc25a87490f12 0x1cf400e87810e1e)))) (q (q (q (w 0xacc38041a18f2e 0xa4a0dec4e50e7a 0x14dc008820d807a 0xa6414b83c9020e) (w 0x53c32484f9042e 0x207c15782b10ab6 0xa660d6863d0af2 0x1e5c0d081bd0f1d)) (q (w 0x1f34092816c8343 0xdf20dec7130ef2 0x4cc367877f03ae 0x68c32982830d62) (w 0x4442bc881f037a 0xcfc45046498e7e 0x68428d8648867f 0x1841ee84308a37))) (q (q (w 0xf7430840618266 0x19f4030872f0c23 0x19262bc881f026e 0x121c2c781d50fb9) (w 0x79426384c5086e 0x19243d986670e03 0xff2324c7350e6e 0x19221fec7b3026e)) (q (w 0x1afa324c01d0a36 0x4dc33980610c22 0x15e440f80250266 0x14da030c2b30506) (w 0x6942ad8b0b1722 0x1b1435a86c30806 0x7ac1f986118d8e 0xabc15880610cce))))) (q (q (q (q (w 0x146c25a81a10566 0x192400e81f90c42 0xdf61ea837c80c3 0x207c25a81e70c22) (w 0xa0413e86530af2 0x192403083f30346 0x68400e81f90c42 0x85c2ac40618a36)) (q (w 0x4cc36780dd02e2 0x9f414182810d62 0x1f142b181bd0346 0x68428d80610e7e) (w 0x12fc0df805080c3 0x9f414082d5110a 0x1ccc1fe40518872 0x5c603083710de2))) (q (q (w 0x17041f987db0731 0x7c435541bd8baa 0x7f40ba43998506 0x207c1be41758d92) (w 0xfcc0ba41fd8af2 0x68c329839903fa 0x4dc092867282eb 0xa0c01286b50d86)) (q (w 0x5d40de82b307e6 0x5c603081a102e2 0x1f34028822702d9 0x1de43c185d50c5e) (w 0x139423287910e26 0x5c43c8801d0342 0x7cc1c2416d80c2 0x152c245831707d6)))) (q (q (q (w 0x154c44284bf0bd6 0x18bc14082d50ab6 0x1de43e285a10baa 0x6c3c587910e26) (w 0x6e39f82b1055e 0x5d61aa848b096d 0x7dc1d783190591 0x6c333815316e6)) (q (w 0x1cfc2ea864d055e 0x24443f387130ef2 0x183c3c1878b0806 0x5d42728791035a) (w 0x27240b6878b0806 0x18840b887830f22 0x742ea81f90c5e 0x1daa00dc0610342))) (q (q (w 0x7f4366851507be 0x26ca030c73d0652 0x199c0a9c49b03ca 0x1754275864d0f66) (w 0x1f3421a416d8036 0x184294816d0266 0xad421a416d8036 0x6c030816d02e3)) (q (w 0x121c40382d880c3 0x12f4248858082db 0x4cc10c87cd0b4a 0x14a43d982750502) (w 0x16a20bac6f10e66 0xafc1d5843f091e 0x5d40d183130936 0x18f43f984d3012a)))))) (q (q (q (q (q (w 0xfb42e0864d0cb2 0x1cdc30285d5035a 0x5d627586f10e6a 0x6863c784730e79) (w 0x210c318815f1395 0x259c1de82f90712 0x9ac33187b3018a 0x1934307863d0936)) (q (w 0x1ce42ea81ad0872 0x6840b884eb0e6a 0x6e00d801d00c2 0x20a030c89d14c9) (w 0x1cfa0b8cc1107e6 0xf7c36741a187ba 0x5c40d080dd07ba 0x30041e8837482e3))) (q (q (w 0x41c02c85fb0222 0x5c43988579103e 0x6f641982f68343 0x13ec1ae83011879) (w 0x8440741f38156 0x5c43cb874703ef 0xac404683a483fb 0xda41c98065055e)) (q (w 0x1d4c37a8107034a 0xfac40f87550eae 0xbda113c5790792 0x3114221870b0fae) (w 0xb260f981b10a66 0xc6635381370d0d 0x6c3a182c90051 0x1e6417b42c9803a)))) (q (q (q (w 0x16c0c543558602 0x1d4c37a805080b7 0xfac3d487db0eaa 0x18bc2e081110f96) (w 0x11943f781070baa 0x7f4164801d044e 0x1a2a0c5c1710342 0x2932113c72504f2)) (q (w 0x62c0b883c9015a 0x9e609b86b08317 0x49426786910506 0x1fc3c887130ef2) (w 0x1fe0c5801b03fa 0x16c35881310d21 0x19c05b80b50d9e 0x442e0807f0e56))) (q (q (w 0x1db42ff85d50792 0x7f40c587790e26 0x30f202dc1a102e2 0x65203fc493145e) (w 0xf220c5c49d1326 0x1fc0a441a18bfa 0x68203fc323089e 0x16e02d81710036)) (q (w 0x29920a4c01b0cfd 0x1820b8c0831066 0x5c402c8103015a 0xcfc1ba40618106) (w 0x15e440f806082e3 0x186088867f0f6a 0x2b4083805902e1 0x1cbc2bc83c9103e))))) (q (q (q (q (w 0x1d843f4411180c2 0x7ac0f3808d0462 0xf2422a81a30a2a 0xad403082490652) (w 0x6c02d81490222 0xf4c05681708223 0xf2408380590292 0x15e42e0881f00c2)) (q (w 0x16c29481110baa 0xafc32941118036 0x5c623083748293 0x5c439c848910b1) (w 0x16432e872f113a 0x1841e48107015a 0x17542bc862f103e 0x1cf439a87310e6e))) (q (q (w 0x44402d8529003a 0x4cc04140618036 0x1dac0d182830d46 0x41a0d0c2b501da) (w 0x8c40fec21b08d2 0x115440f8141011a 0x6842bc81a30792 0x92402d8061056a)) (q (w 0x99c0b841a18036 0xe9c07687c282e3 0x12c403082b506d2 0x16c29485d50b82) (w 0x1cb2030c1a10222 0x1a3406287b307be 0x6c030805b0a52 0xd44533838081db)))) (q (q (q (w 0x17043f9806508f2 0x299c16d41118baa 0xf8c1a684f28343 0x68a10dc6cd0c5a) (w 0x33410d80250506 0x1c9c34684e3018a 0x7406e80d7073e 0xad4030801b0a52)) (q (w 0x116a062c05b01da 0x207414f82070a9a 0x302066c39f100a 0xad406685730bfa) (w 0x16c00d80ed018a 0x15b429840c580c2 0x2b419582a70e5e 0x26c34684e30156))) (q (q (w 0x31400d8061003a 0x6c2fe83c901ae 0x2fc31640cd80c2 0x2e8c07c868d0186) (w 0x26c03387c10156 0x170415a81a30096 0xad40d18a550baa 0x16c03080c5019a)) (q (w 0x27b200dc01d0036 0x761ba83770602 0xbda02dc355077d 0x91418e4061913a) (w 0x1d2a05fc5e917ce 0xea41c540c3889a 0x33628382f6818b 0x3762d085dd031d))))))) (q (q (q (q (q (q (w 0x3b613881fb05b9 0x3a607480e50781 0xef2015cb2f0055 0x288a07cc91b0eb6) (w 0x70e4438c0f0386 0x7ee1cf8483070d 0x86e1cf8483051d 0x3e2071c0e3099d)) (q (w 0x1e0a07cc245015a 0xe242d54245879a 0x10cc1dc80ad02be 0x99e229830712d2) (w 0x1092141c9651035 0x50c37f8aa5117a 0x6b4307855d027a 0xe7c1ed8192851f))) (q (q (w 0xa7e183881a8327 0xef41df8395152d 0x5ce0b98006854f 0xb260018a7d0645) (w 0x8a216ec4e90611 0x8a62f685910746 0x135c26983ad0721 0x11245968258860f)) (q (w 0x23411981fc8647 0xe4c1b483c9103e 0x115c4f441fd8af2 0xd3618d82fc867f) (w 0x2e405b85f305f9 0x85410581f486ab 0x1574111825900d6 0x8c42a7435d835a)))) (q (q (q (w 0x5a4035825904ae 0xa4c3f6437d8072 0x167423f803f036a 0x6d605b80b90226) (w 0xbdc180812100c1 0x3041be810280c3 0xed2081c7d30b66 0x1e8443d41218742)) (q (w 0x183c04d839f0802 0xf2c351409b835a 0x2c6c29b437d8d26 0x6b431e84d70712) (w 0x22d422b88de8703 0x114c0668522870b 0xe1e1f986b2819b 0x9243dc81a30566))) (q (q (w 0x92400d86d70e1a 0xe46097867c8717 0xfcc13a815d0381 0xe562ea85c10a8a) (w 0x68c1ccc1290f99 0xe541c582750747 0x7c4096857a872b 0x1e3c00d86e90492)) (q (w 0xe961ca85d50b82 0x100421284370fed 0x1e8a1d3c7810386 0xe9c3cb83a98c2a) (w 0x17540d685c10c1e 0x1ba439e8249167e 0xe561d283950036 0x239c1d2c9f300c1))))) (q (q (q (q (w 0x148c4d4823e874f 0x86c014423f8a4a 0xeae035845c8437 0xbda1d6c24905a5) (w 0x182a1d7ca3313e6 0x1cd423f87d50076 0x239c1d743b58de2 0xee61ca840f00da)) (q (w 0xeb41dc80e30179 0x9ac11f40bd872a 0x134a1dcc253047f 0x15fa1e5c4190826) (w 0x1e6c1da8627051e 0x12ec20b81bf06b2 0x14a43358437051a 0x1f142d085d50c5e))) (q (q (w 0x3b4267823703e2 0x6fe2ea85c109ca 0x3bc287823f1549 0x16cc12481bf0e72) (w 0x86c0d6863d0f8a 0x2f61ca8465017a 0x6dc0d4808d0e89 0x95c01d8011027e)) (q (w 0x11fc3ea8aa504a6 0x5845bf41bf82d2 0x84c1588aa5055e 0xf3c0df87350dfe) (w 0x26b418441bf83e2 0xef417c8389084e 0x16cc12c80ad077e 0x86e0d6860f0f8a)))) (q (q (q (w 0x8fe1df83011181 0x822147c3471281 0x1baa104c06500d6 0x86a1acc6e508e6) (w 0x9ac3c183b582d2 0xf3e10984cf08e6 0x2a9410dc26b0435 0x4dc35543d382d2)) (q (w 0x1f34272873b0f6e 0xeb405e83d58252 0x1f34097873a817b 0x1e0a1f1c3ad0252) (w 0x84c3e285b307a6 0x6c417d806087a7 0x8d41bd869c85f7 0x1f1433e85b3026e))) (q (q (w 0x1cd436b8169024a 0x29921bdc6f10e66 0xad40f284f716e2 0xcc1bd83d30652) (w 0x103c0368395017a 0x1edc0f783f886f7 0x1f3439f86bb05fe 0x17ec2de837c87db)) (q (w 0x1f142bc86590ac6 0xfb41e9812d0baa 0xcc036837b0252 0xbec1ca80bd081e) (w 0xbda17dc395017a 0x19b21bdc54113de 0x1bac35882730102 0x26a040c5d50b82)))))) (q (q (q (q (q (w 0xcfc263409b8492 0x150403e433f898a 0x13e207804f06fb 0x2f21e9c7cd0f6d) (w 0x13e1ca82fb009e 0x4b409483d30d61 0x26e04d8028817b 0x13c04d802d0051)) (q (w 0x1ce2016c2fb072a 0xd82027c73d02ba 0x6b4138826d0562 0x1e3c267847309ca) (w 0xb8a04dc70f0eee 0x17540e085c107e6 0x26c124827502ba 0x106c232804f0426))) (q (q (w 0x25c204404f805a 0xad42e585b30ac6 0x1cf4338804e812f 0x92433186d70746) (w 0x1baa04dc02d00aa 0x1542a287c1017a 0x4bc3ba40bd805a 0x1e5c3a086cd0566)) (q (w 0x170405e86e90752 0x154124809b0baa 0x1ca027c04f005a 0x102c01382e5018e) (w 0x924016805504b6 0x99c40d404f809e 0xffa02ac02d009e 0x14bc17b85070762)))) (q (q (q (w 0x26e066852480e7 0x13c141840100a9 0x7c425d4055805a 0x31e1218a3e817b) (w 0x1e0038989101d 0x1c28481cd0a3d 0x7344d84007831a 0x13c039800702ae)) (q (w 0xfbc02a8249005a 0x3b413681c8800f 0x139a02ac4cf09ca 0xc72039c44d0a16) (w 0x3365ec8a2b0516 0x14641d6800707a9 0x1e0278007005a 0x55e2c6857509fd))) (q (q (w 0x13c0c6c1930245 0x1df2003c007005a 0x8543fa402d8776 0x4c027c1f50b02) (w 0x9b42d68c2d036e 0x5a421c843d0f52 0x12a439b873906e2 0x1bc439987350c0a)) (q (w 0x16842ea85c10492 0x6b431e860f0f8a 0x5a410d4193800e 0x17043c2877b037e) (w 0x84c1e585b30baa 0x16840d681930c7a 0x1e2428980070f8a 0x6fe003878502ba))))) (q (q (q (q (w 0x5a433082d51549 0x217a0e0c21308c6 0x53c0b3855107d2 0x1df441e80ed185a) (w 0x95415782b10382 0x6fc0d287fb08c6 0x9240c982130796 0x16cc2d085d50b82)) (q (w 0x14a40d6863d0f8a 0x1641b9872e8327 0x16b417c832b06ce 0x1cfc0b4887b11c2) (w 0x1cd430287370e72 0x6b430787c50b42 0x64c00381f90c42 0x1e141e784b0837f))) (q (q (w 0x1c2ea85c10492 0x9120e4c1bf0326 0x70610981a50382 0x16cc0c981bf0392) (w 0x9520c9c7c50b42 0xafc18f41bf827e 0x4b434e41c98912 0x17542e0873911fa)) (q (w 0x7c401741cd875a 0x1543c242438f0a 0x84c1e585d50b82 0x16840df81ad0c7a) (w 0xb7429c40558f8a 0xe424383510126 0x1f942a9831f02ce 0x7c407687db185a)))) (q (q (q (w 0xf2c2ea862f0b82 0x16840df81ad0c7a 0xab43fd81a50f8a 0x84c23182b1055e) (w 0xfcc364403982ba 0x90c01cc2b30072 0x17542e0824905ce 0x15401c8462848b)) (q (w 0x106c29482450a26 0x73410980070326 0x1e14239878a8073 0x15441ef876c80ab) (w 0x3b4616814f02ce 0xf3415782b10f22 0x6943fd8463136e 0xf2c01c81bf00aa))) (q (q (w 0x17542e081cd0426 0x18f43e285630b42 0x12ba01cc007035a 0x9242c88229047a) (w 0xc7a02ac039000e 0x175413682bf0c5e 0x5740f884cf09ca 0xdfc23381188327)) (q (w 0x18e2b784d900c6 0x15405580390321 0x1aaa02ac0070073 0x4662de86a9088a) (w 0x154124801b0139 0x1b2422286ce80ab 0x46404042298d8e 0xd6403382290266)))))))) (q (q (q (q (q (q (q (w 0x15600381cd00aa 0x133c44c81350d91 0xacc0968a550af6 0x9242ea85c105ce) (w 0x1c01c8055039a 0x924286403987c6 0x7945c683f480ab 0xe441d640678cce)) (q (w 0xfcc09786728103 0x14ec1d680810cde 0x2062ea85c104ea 0x204c0f7812f0d1d) (w 0x1e243e285a1075a 0x4cc2db4119800e 0x4dc2db406780ce 0x1b34159866f0eea))) (q (q (w 0x17542e0811900ce 0xe412480810e7a 0x20610582c280cf 0x20208cc9850895) (w 0x199c12981bb03d6 0x2063e285b30346 0x6ee0cf81e70fa9 0x199c04082b90c89)) (q (w 0x12d430286410346 0x1bc428985290072 0x18f430781690e66 0x1f142d081bb035a) (w 0x1c39b873500ce 0x80e1018b34839b 0x65a0fdc1fb0051 0xed2114c66703ca)))) (q (q (q (w 0x20f2109c26b0426 0x2a940b481a307e6 0x7360e687c50b66 0x734135882f0071) (w 0x19c01c807b00ce 0x1134066829c80f7 0xe400f824900f6 0xaec322406780ce)) (q (w 0x17542e082d90cce 0x2e6203dc1ad0c1e 0x1ec13680cd84e2 0x1cd439f81690376) (w 0x1bc439987370c0a 0x1f142d08039096a 0x1c03381ad0c1e 0x1dec1098096839b))) (q (q (w 0x84e4a584bc812f 0x5d211ec083021d 0x19c39f81cd0a26 0x25c2584175800e) (w 0x9240ba81c10f16 0x16cc2d085d50b82 0x25e00380670f8a 0x4d411a805d0cf9)) (q (w 0x25c16c87cd0266 0x17603385d50b82 0x4cc29187cd0a99 0x17413582730d3a) (w 0x1cfc2ea86590036 0x7ac2cc405d80ce 0x199c12982570576 0x16cc2ea85c105b2))))) (q (q (q (q (w 0x4b436b41758f8a 0x5d4139869d00ba 0x1cd439f81690376 0x25c37887330e6e) (w 0x1c03387c50b42 0x92400d870c80bb 0x121c10941c180ce 0x25c02a41cd898a)) (q (w 0x7ac1044055800e 0x1bac3ea859d0376 0x1c4c3bc8c150f06 0x19c3e285a10f16) (w 0xe204bc05d000e 0xad40e08659039a 0x1e8c135832903ca 0x1742ea85c1012e))) (q (q (w 0x1db429086ce812f 0x19c60a80550252 0x15604b805d000e 0x16f446b812d0401) (w 0x170402e809700aa 0xe6415b40558baa 0x19c2ea85c10e7a 0x29943e6405d8716)) (q (w 0x1741d48797056e 0x154124838b134a 0x19c01c85d50b82 0x18a41884007800e) (w 0x154114803880bb 0xe4226866b000e 0x171a003c00700aa 0x4cc35940398006)))) (q (q (q (w 0x19e519880e80ab 0x25e30a866f0d71 0x4b62a089f105ed 0x7062a085b105ed) (w 0x1420e6c39d0c25 0x175417384cf0c5e 0x1b5430a84ce8403 0x82600d80070e4a)) (q (w 0x7c41ac8657070d 0xb4400d86e50dae 0x4d433a42098412 0x6c09987d10a76) (w 0x8a609b86748427 0x1c6416d869503de 0x1ba410986b30566 0x6c2ea85c10dae))) (q (q (w 0x6c40080968037 0x1c2ea85c10e2e 0x1c2204bc01b05a2 0x139426785a1055e) (w 0xeca109c1f10f8a 0x28440de83bd0b62 0x133c1e4826b015a 0x2ffc3c88c1100b2)) (q (w 0xb4c2bc86f9103e 0x916207806d012e 0x926207806d00cd 0x194c33e81350f99) (w 0x1b5c0f887c507b2 0x95637887330e72 0x9541ac8249048a 0x98444e42458492)))))) (q (q (q (q (q (w 0x25c169811509da 0xd7c3ff4115848a 0x14cc01080a701e2 0xb4c6228245022a) (w 0x13e208ac30b012e 0x19423c856b0c8e 0x18ec11b824580d6 0x2240fc84e50d6e)) (q (w 0x1ccc30283710de6 0x45428980070de2 0xb4c04b8c45088e 0x9dc17b42498692) (w 0x1641ba8377067a 0x7c4267818904d6 0xb4c1a48c45088e 0x14a4124809707c2))) (q (q (w 0xacc1f486b28493 0x111c27282490dae 0x9261a482d3188a 0xb1c044806b03e9) (w 0x1cfc37986b70a86 0x1ccc39b87350c0a 0x139411b81ad0c1e 0xf043824261899e)) (q (w 0x2240328779182a 0x62415884730b0a 0x8dc0df82610786 0x1f1427284cf0b42) (w 0x1b5a130c1f1000e 0x454124826106b2 0xd241698c45088e 0xe3c04684d68493)))) (q (q (q (w 0x18ec11b82450d82 0x1cc40fc84e50d6e 0x1ce436b860506e2 0x144c00386f10e66) (w 0xbf2130c115012e 0x10f4213828d062e 0x6b430783c1029e 0x1ac23c838d0bb2)) (q (w 0x1754317869f00ca 0x2bc05086a884cf 0x85c07283930792 0x99c2c240a1812e) (w 0x133c0c482370562 0xd8c00381f109ca 0xa82072c7c50b42 0x19a40be81830532))) (q (q (w 0x1df45fe8785005a 0x6fc05080e50ee6 0x1f1440286210b42 0xb4c04b851303f2) (w 0x14a41248261022a 0x156c5c983c08143 0xac40b1863b066e 0x1c140fc8537046e)) (q (w 0x7c40d286670ca6 0x1b8442386dd0dc6 0x28436886df0dca 0x25c289852904c2) (w 0x3a2050c249022a 0x7f438282af0562 0x16fc0f884e5034a 0x18d437985f10276))))) (q (q (q (q (w 0x1c1a486e7088e 0x722072c0ab188a 0x60c14c40e9846e 0x1f142d081a50806) (w 0x58e18580a08277 0x2f8c3458135092d 0x1e1430183490ece 0xb4c6228739024e)) (q (w 0x11cc4054127822a 0xb4c62283491856 0x49e093816304aa 0x49c04b8a330c19) (w 0x8fa093c30b02c6 0x120c05585ed0006 0x39416941638616 0x3052072c115024e))) (q (q (w 0x1ea43d685c30132 0x13a43e6808303da 0x25c01088c10c3e 0x454093816303e2) (w 0x1c07380e5012e 0x25c08a812702c6 0x2841ac40998616 0x28604c86d70616)) (q (w 0x1b5c050816306b1 0x26608a80970132 0x103c01989b50381 0x49433e8c310de6) (w 0xb4c62286f10e66 0x202a050c0970132 0x1646188a110382 0x1db409285ff0d22)))) (q (q (q (w 0xb4c62287130ef2 0x103c04c803300da 0x127c0e040e5812e 0x1a0c61884c50df6) (w 0xca428a81e503de 0x25c04c82d3188a 0x1b401980a101ca 0x1b620780970132)) (q (w 0x28604b8a470131 0x1e0c0be813b06d1 0x144c38987791822 0x16406e40e5812e) (w 0x284c0f2837501cf 0x45639987c5098e 0xc040a582c9077d 0x311407885330fae))) (q (q (w 0x2640d8809705a6 0xe5c12f83bc81e3 0x285c27085230c3a 0x18d402382e8824f) (w 0x4ee5098374808f 0x52e45a8a470a81 0x299438082ff0d75 0x1cd439f811508ae)) (q (w 0x2640a580670e6e 0x1e2a0b1c06d012e 0x1c043b240e581ca 0x3943fe85150652) (w 0x19c25a81f90c42 0x1b404b80990296 0x8f2033c30b02c6 0x1cc408a845714ca))))))) (q (q (q (q (q (q (w 0x28404b80f1070a 0x11a036c09900ce 0x20c1ba81e50ae2 0x29941ad86790f9a) (w 0x1b411281270042 0x311405080f1070a 0x19c04c809705a6 0x860108022808f)) (q (w 0x87435c4023808e 0x11e38b87251002 0x194c0f7812f0cf5 0x1c38b86b90566) (w 0xb44011812900cf 0xbe41bb40238046 0x20e09a86b280db 0x1b5a023c007008d))) (q (q (w 0x1aca04bc0230c6e 0x1a7c19282b30afa 0x6fc04b81f109ca 0x214440883df092e) (w 0x62204cc0230706 0x25c0118899158a 0xfac19284e48143 0x28409a8c23092e)) (q (w 0x26604c8023012e 0x132c06a841f0f25 0x1acc09a8ac50cea 0x1b940f884e50566) (w 0x25c04c86e10db6 0xe0c42888110bc6 0x26602382d10046 0x2b1409a81370d25)))) (q (q (q (w 0x8c13f817f03c2 0x133c0f883831022 0x17e413286b68143 0x121c0508b7f1642) (w 0xac40d28297063e 0x84c15682af0566 0x139426783290d3e 0x1c0f88097037e)) (q (w 0x214428980990836 0x6b431e83831022 0x11c16880230412 0x125c09a84cc812f) (w 0x8c3e286e50f96 0x11e023809705a2 0x1d7a015c2890055 0x8c3978a470016))) (q (q (w 0x175432c85c1008e 0x20241f985408017 0x25e023802300fa 0x8c03e83dd0a81) (w 0x25c2184099808e 0x15e440f800b00e2 0x2641cf400b8036 0x3fc05683bd0016)) (q (w 0x236a005c0230036 0x18ac19784630462 0x6940be854308e2 0x6cc37188470fbe) (w 0x12d42948b030386 0x1b4436b8513008e 0x188437086db0dbe 0x8c1c187c703f2))))) (q (q (q (q (w 0x32c0154099881e 0x2641be402b8d2a 0x5b204cc023008e 0x147c406826b09d2) (w 0x2b9415a81390a4a 0x1bac03e809706d6 0x17d404c81fb0a6a 0x11c011802b01a2)) (q (w 0x1c00586d50dae 0x9ac107400b8036 0xacc22f8bd90f4a 0x1c5c40085030d72) (w 0xae0238023000e 0x17d449284ab0639 0xac28c844d139a 0x314023801b0016))) (q (q (w 0xae023800b0036 0x146402385e91605 0xac00d800b008e 0x19d4580819680fb) (w 0x30c37582b50d5a 0x1f45908285034a 0xac36a86d70db6 0x11c01180070016)) (q (w 0x9f417040078036 0x6e09480068017 0xb4400d8067000d 0x6e14a8007800e) (w 0x1e5a011c04d000d 0x1eba015c781058e 0x1e243c583fb10de 0x11e2ea864d0e46)))) (q (q (q (w 0x1baa015c02b0f1d 0xb14003404d858e 0x1f60d5800680cf 0x1a04bc1af000d) (w 0x404003409988ea 0x30e07d80068143 0x1a062c0f7000d 0xaac00340cb81ea)) (q (w 0x39600d81a881ab 0x1a078c01b0431 0xb3c00340f5859a 0x3ee154800681ef) (w 0x1a07fc2a5000d 0x88400341018a7e 0x49e00d897a822b 0x1c42094c601000d))) (q (q (w 0x1a64003412f8036 0x52e00d82c28273 0x3ca0b1c4a7000d 0x193c00340f38036) (w 0x5f6576800682db 0x1a0c1c01b0aa9 0x1e3400341898f3e 0x69600d856a832f)) (q (w 0x1a0d4c01b064d 0x8ac00341ab9116 0x6be00d85d6800f 0x17420d8c01b0369) (w 0x6c08141b58036 0x20600d80808207 0x9120bac01b02e9 0x197c26b401b8036)))))) (q (q (q (q (q (w 0x23605b808d011e 0x161c2e784fd0a21 0x1cac57f84d08383 0x190c3c041c38cbe) (w 0x1c84163872a8393 0x7ee1f886d483db 0x12e41aa86170301 0x31406581548303)) (q (w 0x4ec0528376818b 0x1b8a065c403014b 0xb6a026c6e1009a 0x200435c872b0582) (w 0x8260fd86e883fb 0x1c8c35c87bb0e35 0x1c92107c71d1002 0x1b920f6c72303da))) (q (q (w 0x18240fe404d809a 0x196c3ec86ea8427 0xe7c31c42178dd2 0x86406980528433) (w 0x34e1cf868d020a 0x86632a87b70d41 0x207c08380110791 0x8e435c421d8af2)) (q (w 0x1b54391871b0e3a 0x22b405081548443 0x1e2c4e48bf68143 0xcca112c72b0f06) (w 0x6b42ae82530522 0x7a434f80e68457 0x27408e862f03e2 0x1c82073c5d50f8a)))) (q (q (q (w 0x1a7c59f82750402 0x7c461681bf099e 0xe0c40885d50c5e 0x1194294819d0403) (w 0x8f6260811c8473 0x192a11cc09d0472 0x8e407f8623038e 0x77c3ea825c838f)) (q (w 0x47211cc1f1185a 0x208a11fc40f051e 0x101c15142458d82 0x19427585df08f2) (w 0x2cfc42f855b029e 0xafc15d869f03be 0x6fc10081f1185a 0x20442ea862f05ce))) (q (q (w 0x4741b184c10706 0x2c9c0bd823f013a 0x8fe0ce846500fa 0x7b408e815d0981) (w 0xae023802b009a 0x1360e3819d047e 0x27408e80e70981 0x6c60d8810681cf)) (q (w 0x71e08e82010981 0x80604e84650a52 0xeaa0d8c1b10445 0x7c435b823703b6) (w 0x5ec26083cb099e 0x5f410385af0112 0x47415680d5000e 0x2044100813f05ce))))) (q (q (q (q (w 0x7e41c1809d0c76 0x2f2100c04d081e 0x121c0a7823f830e 0x192c31182498366) (w 0x1ac03280890526 0x8dc34f86b7000e 0x133c0f881bf055a 0x20442ea862f05ce)) (q (w 0x80404e823d0706 0x9242594201809a 0x9260f8869f08fa 0x894244823f03e9) (w 0x11e412480470056 0x63c003806b0112 0x6fc15682370d3e 0x1f1c17384cf03e2))) (q (q (w 0x1f1404e862f1022 0x13420785d50706 0x13604e823d0402 0xab404ec20701a9) (w 0x103c1d382388403 0x1c044845c844b 0x8fe0ce81db047b 0x170402680ed044a)) (q (w 0x13942678237055a 0x6fc3e2818f00d6 0x7c434f83831022 0xeba112c5d50c5e) (w 0x1c6c124c8e703d2 0xd040c78059044a 0x6fc3e2804d081e 0x7c434f83831022)))) (q (q (q (w 0x4ba112c5d50c5e 0x9760db82559542 0x1b540b487d501da 0x170423282250dc2) (w 0x8dc1c18811037e 0x7c434f84e5099e 0x912112c5d50c5e 0x2f43b184d3091a)) (q (w 0x148c21b83e509d2 0x8dc1358525074a 0x19403584e5099e 0x20440df87c5031e) (w 0x18bc0f8869f0706 0x1dec0e2824b0baa 0x6743ea8c2d0472 0x7c41c18811099e))) (q (q (w 0x9162ea85c101da 0x186c0a781690299 0x1c044829308ba 0x13428980ed048a) (w 0xab42e081f90c76 0x89427284cf046e 0x1f140c7806500d6 0x1a7c1c18811037e)) (q (w 0x9162ea862f03e2 0x1c740ce80910701 0x23436080070792 0x197c391801b0112) (w 0x134289818f048a 0x7e431d87c50a52 0xab41c18811037e 0x1a7c27284cf046e))))))))) (q (q (q (q (q (q (q (q (w 0x8942ea862f03e2 0x674009823c8037 0x5a43ea847f01da 0x6c37086d50dc6) (w 0xab411b869f044a 0x139426781f1037e 0xe0c2e0862f1022 0x87c0bb401b8baa)) (q (w 0x155c1df85df05f2 0x9042e080ad007e 0x5de0f887db05de 0x6a60dc8aa10351) (w 0x1f2a0dcc45d0ca5 0x207c0d880590492 0x1c1c026840f0af2 0x6c3be87250dca))) (q (q (w 0xae40fa421f88ca 0x68c0f5808d0172 0x19040408667028a 0x20443e3811f0376) (w 0x7e41c1823b0c76 0x3bc10f802d0f0a 0x1dcc37287250efa 0x144c294801b0e0e)) (q (w 0x86c129401b809a 0x1d8c1db814e8103 0xa3c1e482bf028b 0x1f5411c81c50f06) (w 0x170407684e50e0a 0x1adc03584cf04da 0x175431781f10d3e 0x86e1c18811037e)))) (q (q (q (w 0x9b435b806b047e 0x6fc076869f055a 0x103c0f884e5099e 0x20442ea862f0b82) (w 0x7c40fe421f8706 0x17542e0821f044b 0x8e62c480e4843f 0xafc15d85530076)) (q (w 0x13940768c2d03c2 0x1b54375816903e2 0x87c36886df0dc2 0x17541c185c11022) (w 0x3a43c1421f88ca 0x22400340e98ef6 0x1f5411ec45d033a 0x9b403580e902d2))) (q (q (w 0x3b434f818f055a 0x7c427284cf037e 0x175431785c10f8a 0x140a11fc3831022) (w 0x76c11d805905ae 0x7b439186b711c2 0x1c7c390872b0cbe 0x7e4310823f0dda)) (q (w 0x9165dd86da847f 0xbe41b281e10656 0x8ec28281f111c2 0x1b8c3758169108e) (w 0x204411f86e10daa 0x17541c186210c5e 0x87e289821f03f2 0x8fe105826d04a5))))) (q (q (q (q (w 0x299c32982bf025d 0x12412384790b26 0x28443b389450656 0x1f2c0358065051e) (w 0x1e4423281b100b2 0x20443b986e50e0e 0x33403d412f8706 0x1ee01687850376)) (q (w 0x1f1c2ae823f025e 0xe0c0d6881f1022 0x1df43c880ef0af2 0x87c38387730e4a) (w 0x134289840f0036 0x127407f86228037 0x13600d840f110e 0x76411180b50631))) (q (q (w 0x2cfc0b48b0907e2 0x11e2066c5d50b82 0x1dc453387eb042a 0x1bd2077c7030f12) (w 0x1054195811f06f2 0x8ec2c7853705f2 0x16403880ef0806 0xe0c408859d0faa)) (q (w 0x3be0d6855d047e 0x7ac2c7841503e9 0x11fc0d8808d0172 0x18f42bc881f0446) (w 0x4fc0d6855d047e 0x1ddc0e4864081ff 0x199c32983f1036e 0x3bc09f80ff03ae)))) (q (q (q (w 0x18f41c187c7096a 0x11e40f140ef835a 0x85453380b903ea 0x1fac1f8817b04ae) (w 0x1e043bd8b4104ea 0x8fc07786ff0ede 0x2044294801f019a 0x3360d6855d0706)) (q (w 0xab4329800b05b1 0x14dc24383570c46 0x17542e085290fba 0x76c0ea80dc8017) (w 0x16940d784d2843f 0x7d400080bb09de 0x75c111808d0032 0x6b431e85d50b82))) (q (q (w 0x10a439181a70dda 0x1c7c10f84250882 0xe0c3e3865f0f8a 0x2d6c38d40bb8e42) (w 0xbe405d8341031e 0x1c8c005821f0852 0x1c7c390865f0e52 0x1f1c3e280cd0dda)) (q (w 0x67404e40bb8706 0x5a40058253055a 0x1b8c32d82df108e 0x1b4437086d50dd2) (w 0x1340d6855d0176 0x5e4353400b8036 0x2765d98686809b 0x2e00d8a470015)))))) (q (q (q (q (q (w 0x95c03284b914c1 0x9d41f881b1047e 0x207c3cb87130ef2 0x5a40d6855d0af2) (w 0x207c2ee81b0819b 0x6be1c188110af2 0x2c9c2d7842d01a9 0x10540a181108363)) (q (w 0xefc17c84270852 0xe0c3e380ad016e 0x9d412b806b02d2 0x15740b48465035e) (w 0x12e412b4249835a 0x1bd411f83f114c2 0x6b42ae8bf30ea6 0x33212fc06500e2))) (q (q (w 0x926232800b0492 0x11e44118a670291 0xcac17c80490852 0x7a43b5837506ee) (w 0x2a743ae823f02f6 0x19412487770e1e 0x6bc02c806b00e2 0x11940058169019a)) (q (w 0x1f1c00d840f0312 0x5260d6855d0706 0x126c02ec32100b9 0x9d415b817b0626) (w 0x1e043c18b4109d6 0x19340a486ff0ede 0x2c25a85d50b82 0x526207801b0312)))) (q (q (q (w 0xadc24d805d0931 0x17613a85c10c9a 0x79432689b30935 0x1ba432d81fb0baa) (w 0x6c005814910d2 0xc3444b8bf28293 0xedc020849b0e3a 0x5ac1e0841d0842)) (q (w 0x926394871f0dda 0x9860f1803f01c9 0xc2426983890492 0x29842c485a301e2) (w 0x37404581e714ce 0x1bb42328223020e 0x179440f87c50e3e 0x20442ea864d0af2))) (q (q (w 0x3c60d6863d0706 0x1c741ba832b0091 0x140c088824983d2 0x1fcc078805900d6) (w 0x1ca457f85d50b82 0x1c7c39086d50e56 0x52600581490dda 0x69c0cf833906b9)) (q (w 0x100c11d89ff023e 0x1f1c38987790f16 0x15740b486650706 0x10540a74265835a) (w 0x100c5fb829313fe 0x23405c81a7033e 0x88c2ee859d035e 0x18f41c187c71022))))) (q (q (q (q (w 0x6b42ae81690cca 0x69c14d8b9684cf 0x167404680b9030a 0x6b431e822308fe) (w 0xe0c3e38169084a 0xa0e20a849a84ef 0x193404682750222 0x13ac0d6863d0baa)) (q (w 0x94c0a0826700d6 0x1574132827504ae 0x1d72132c169035a 0xbe402c807106ee) (w 0x7243c4887b04ee 0x1f1c25a82650e1e 0x7ac02e41c98706 0x1e043c184eb07e2))) (q (q (w 0x12d40e486ff0ede 0xf42e442658baa 0x1f7429b80130922 0x794263403d8b3a) (w 0xf40fa801508fe 0x134c3328437042a 0x5a45fb89ff10f6 0x1ba437186eb108e)) (q (w 0x1b4436f86e110d2 0x15741c187c704ca 0x10d200ac1ad0c7a 0x25604a81a50466) (w 0x2540b580190475 0x207c11181070db2 0x6b431e84d30af2 0x1640b88502812b)))) (q (q (q (w 0x1ca457f8723012a 0x1b540e1872b0cbe 0x18f400a86ed0e42 0x2c00d8149035a) (w 0x15740b480808293 0xd342124081835a 0x274a0d2c16910f6 0xef41df875b05f2)) (q (w 0x108a119c169015a 0x6e2132c3830f8e 0x694209827114c2 0x1ac14d83510bb6) (w 0x6bc038881100ca 0x204105821508ca 0xe0c3e3823304ae 0x5040b481ad0aba))) (q (q (w 0x2d402641b98102 0x17c04e404d8446 0x6e45a0804d013b 0x6c0a481890016) (w 0x7942dc404d881e 0x8f20dcc6e108fe 0x7bc16d8705055a 0x20442ea85c1047e)) (q (w 0x19d40d6855d0706 0x5ec36f86d11766 0x5a40c48ae50022 0x52402686e10372) (w 0x95a0dcc40f0036 0x6b42ae81b90cd6 0x1b84572816908b2 0x5242078189009a))))))) (q (q (q (q (q (q (w 0x100c13b404d8036 0xe0c40885dd035e 0x9ac03682648373 0xe0c3e3823304ae) (w 0x1640b481ad0aba 0x150c0fa803c80db 0x95c12c80910462 0x8ec18d81810792)) (q (w 0x1d4c37a840317ee 0x19403687570ebe 0x5a40dc806b00e2 0xe0c3e38513096a) (w 0x152201ec1ad0aba 0x4940d186870262 0xef43ad852304d6 0x88c05680b50d4e))) (q (q (w 0x1b601e876f0dfe 0x2401a812106a5 0x7440038087000a 0x131417a81cf1646) (w 0x7fc25683750276 0x2743aa86871682 0x1b402c807100be 0x67c08c4005807a)) (q (w 0x1e23f859d030a 0x1b8c1c187c70195 0x1322004c0590dc2 0x2c041b3846b090e) (w 0x1c0048ac50db6 0x21ec21b831b13ea 0x1b8c375884717ee 0x1436886df0dc2)))) (q (q (q (w 0x6b43e3888d0c7a 0x2c25a804d0706 0x1600d81490a26 0x29a40928bb30cf5) (w 0x1b5438f86ed0312 0x134c09385cc8013 0x1c7c0d983c109e2 0x6b431e85d50b82)) (q (w 0x1bb40b580010b4a 0x9bc0f2818e806b 0x13638f86ed14d2 0xc6c0c2829b0fc5) (w 0x8ec2c781e10032 0x1b401a804c80db 0x88c083808d0db2 0x1cac3768513096a))) (q (q (w 0x20442bc881f0f8a 0x1c840d6863d0706 0x140a01ac7230cbe 0xd4026c0590196) (w 0xe0c3e380090e46 0x52400287210daa 0x1600d840f0016 0x14a423281d7038d)) (q (w 0x53c1db810e8013 0x6dc34f80ed0ed6 0xb9c08e84c107e2 0x24382813f01ce) (w 0x175431785c1045e 0x6bc0358169000a 0x1ddc22e400988ca 0x5743c0400b837e))))) (q (q (q (q (w 0x9a2004c0090efa 0x9ac28f8257015a 0x5a42848159147e 0xcea00dc1ad0aba) (w 0x23f405e86a7086e 0x31c243801b0efa 0x18bc2e080050012 0x56c25940098baa)) (q (w 0xd6207821a8037 0x15e440f8169025d 0x6c0ce80350efa 0x14117840f0012) (w 0xd611c85528013 0x1f6c138825d1859 0x5a4043c1f109ca 0x1b4436f86e10dca))) (q (q (w 0x1704002822f0012 0x11941c188110baa 0x149c21b84ba8013 0x1ca40638509090e) (w 0x1c7c376852900a2 0x1241e0409184d6 0xafc0ce832b185a 0x244395801b128a)) (q (w 0x140c0f48a110e3a 0x1adc3ed805900ca 0x1b5439281f109ca 0x24376871f0e42) (w 0x14117840f08ca 0x20442ea862f0b82 0xc6c1aa40098706 0x2fdc11d81a70037)))) (q (q (q (w 0xb541b1869f06ba 0x6fc1388243185a 0xb9c08e84c10fb6 0x18bc2e08067095e) (w 0xe0c3e388110baa 0xd541ae404982d2 0x69c09f843d0afa 0x1f1c5fb831b082a)) (q (w 0x2460b4823b0706 0x1e3c13384c104bd 0x5a4023802b0122 0x24403280348057) (w 0x30b407f869f036e 0x13943ed81bf04e2 0x175431785c103e2 0xd60b483831022))) (q (q (w 0x1c1c3b9807b0f21 0x1240158513006a 0x1f1c408822f02d2 0x12bc3c0402b8706) (w 0x1f6c13a82ad01d2 0x1bfc3be81f109ca 0x175431785c10056 0x96404784d68057)) (q (w 0x11fc00981f5042a 0x2fdc21e81f1185a 0x1b94371884702d2 0x8bc01586df0dc2) (w 0x15741c187c71022 0x14da015c1ad0c7a 0x24440ed82f9171e 0x1641c187c70fce)))))) (q (q (q (q (q (w 0xcac369823a808f 0x1cac0f688e1043e 0x140c0238729095e 0x139435b82ad00b2) (w 0x1b54392865f0e46 0xac376871f0e42 0xe0c3e2888d0012 0x5a43824009800a)) (q (w 0xe0c40881de8057 0x1ee145812c8093 0x1d5406081e90289 0x5840e28059057e) (w 0x194c1a0881f02ce 0x8bc2bc87050092 0x1b843b786ff000a 0xedc183408f8f06))) (q (q (w 0x88c08380b704a2 0x207c2e9816703b2 0x2460d6863d0af2 0x19423c84b90a79) (w 0x20442ae809103c6 0x160c2028383035a 0x8bc0478a6714c2 0x1dbc37f8465000a)) (q (w 0x75c111408f8dc2 0x1ec35380b50152 0x103c047819d1586 0x23e3708009000a) (w 0x14047849d018d 0xfc43c0408f8012 0x172054c08f0123 0x13ac05481eb0baa)))) (q (q (q (w 0x1bfc00484b50f06 0x2a604787810ede 0x127458384e90a59 0x1e0413a80a900ce) (w 0x23e0048005011e 0x81c06a82ad05b5 0x1704015819d0102 0x2dd45ad40a98baa)) (q (w 0x208c43d40c1898e 0x2d6c04082f9042a 0x1940358005045e 0x11940d781e703d6) (w 0x23c05483830f8e 0x12e410a83228103 0x1d4c5338a6108f2 0x8bc05480810dea))) (q (q (w 0x1c40d6855d000a 0x119404781af00ca 0xafc3bb82548103 0x199c32983f104e2) (w 0x20440b4802b027e 0x2a623280cd0706 0x1d72063c0b70a79 0x10a417c8b5b04be)) (q (w 0x7ac0f380c71046 0x1c403280810152 0x1411781af00d6 0xe0c3e3816908ca) (w 0x20604781ad0aba 0x9cc561807b0d29 0x2a60158667033a 0x9cc3db82010455))))) (q (q (q (q (w 0x103c561807b0d2a 0x39e23b84c48197 0x1b6c1b682150771 0x6742ce805901ce) (w 0x2a40f28a610196 0x24002822f081e 0x6b431e855d02d2 0x20436f86d1011e)) (q (w 0x21a40a982088153 0x20405486e90f72 0x2062ea864d0012 0x288c0ce81e50055) (w 0x103c0478081110e 0xbcc1f340818012 0x1c7435c897f0b6a 0x5ac1e083b701b6))) (q (q (w 0x1c8438f86ed081e 0x88c083808b04c2 0x20442bc881f08ca 0x764060408f8706) (w 0x79c2c4808f0a06 0x84c0f28a6714c2 0x1bb40048005045e 0xe0c3e386d50e3e)) (q (w 0x11e2047c0810e42 0x299c02c85030492 0x23c57f821301e2 0x1bb4002822f0e56) (w 0x20439086d50e3e 0x140c4b58376811f 0x7940ef880f00b2 0x221c24e8a23033a)))) (q (q (q (w 0x2041c18811011e 0xce2040c009081e 0x88c0cf81a702c2 0xe0c408804903c2) (w 0x1b1409886a6811f 0x1a1c33382ff04e6 0x1bfc117808f00be 0x1b12047c7830ede)) (q (w 0x12e435380db0262 0x207c1118107016a 0x11e2054c6ff0af2 0x1a1c05481d9018e) (w 0x2a60928a6714c2 0x1574002822f011e 0x1b843b786ff035a 0x242047c0810ef6))) (q (q (w 0x1b8404780a9148e 0x1411786ff0ede 0x23e0d6855d0012 0x100c07281b705b5) (w 0xa6c2c985db034a 0x31c0358071048e 0xee01d813f02d2 0x1b8c5fb84370421)) (q (w 0x1704015847f0076 0x15741c187c70baa 0x20400a808f035a 0x26cc21240918012) (w 0x1940f581e71046 0x8bc06381b900d6 0x15741c187c7096a 0x2a60f28169035a)))))))) (q (q (q (q (q (w 0x211c0f581e71731 0x24405486d10dbe 0x1411780150a26 0xe0c3e38009096a) (w 0x5604781690102 0x2460ad803b1605 0x94c04880ef0f71 0x11fc0ce80d5040e)) (q (w 0x1f1c2ea85c10056 0x5a40d6855d0706 0x7d2033c0670a52 0x95c08f82150032) (w 0x18fc3dc823b0fd6 0x3bc36886df0dc6 0x14a40338a4703d6 0x56c0478169002a))) (q (q (w 0x15740048005045e 0xf0200ac081035a 0x88c0d3819f011a 0xe0c408804903c2) (w 0x132033c1ad0c7a 0x13639183830f8e 0x144c03681e70781 0x1c7c37684b5045e)) (q (w 0x70c57f809480db 0x23436c806d0e52 0x134111810700ce 0x15e440f822f0e56) (w 0x6b431e83831022 0x1b54390871f0dda 0x8ea026c7230cbe 0xcac17c8471043e)))) (q (q (q (w 0x164281837506ee 0x22343e2822f00ce 0x1b54390871f0706 0x10a2033c7230cbe) (w 0x1b6414983c10032 0x207c1118107011a 0x18f41c187c70af2 0x47c214406d835a)) (q (w 0x299c03681d903ae 0x134294806703ce 0x1c8436a865f0e46 0x1f1c00a86ed0e3e) (w 0x8bc00480810706 0x262cf8005800a 0x152423c81090341 0x17c406280890d8a))) (q (q (w 0x1a1c0f4876314ea 0x8bc004805900be 0x103c43f84b508ca 0x1d543c1876f0dfe) (w 0x2600280d707d6 0x175400ac4eb00b9 0x5ec2cf809d0f02 0x1dbc3c180091682)) (q (w 0x103c0c484b50dfe 0x27c1de4009800a 0x444347404d94a2 0x17602f86770d0a) (w 0xf24056887f0099 0x3ec561404d81ae 0x1bd4088875d00f6 0x1343af87530d42))))) (q (w 0x87423281af07d6 0x35c1e480b7016a 0x44409b86ae809b 0xbe443d81430826) (w 0x8cc066805d06ee 0x11940d78059043a 0x2dc05a83830f8e 0x5d8792)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805962143481282566),(1,14161666199),(2,1035927980457803891),(3,163354147484469277417148658267033759399950),(4,41875570509840668463125138866690252831),(5,411102310176438425179683363511296392839174),(6,136901345615986),(7,157235464626198),(9,517972787932028935),(10,68457777383739874170255098777413419042),(13,259990984923097718137762799626),(14,129206845038734),(15,139104395567159),(16,13892829214),(17,16107061360),(18,1245208),(19,129208119517298),(20,14631420018),(21,56628540211242),(22,8855491124144945102947),(23,11807033228536776048688),(24,45199106591100377962499118894051065862),(25,139104932995279),(26,39881586526902159117320907885887520799),(28,76473745650164371224649842),(29,59489443950005738621507723649024778255),(30,343046002966314916616013918821083513282591),(33,32987429421073),(34,13892804747),(35,512543750513450878882647130127),(36,3221569550),(37,120408737988662),(38,41875570509839459500398525291281440799),(39,276878198151856822903196080689049770859957377495744518),(40,61147003124512628533347503399548428322),(41,945855989319712920),(42,86871686496284),(43,1121528813870399670),(45,113813144911986),(46,5111749114507237586458090829766682),(48,14228775116),(49,111233499189736339107602449),(57,76171514199764860696469619),(58,127007485730951),(59,9335174026812032729202),(62,15772000427),(63,344406966280489292627176340900462405435506),(65,86871149625372),(66,16980435058),(67,6491118823108328469596262889734178),(70,916146359717950851494646571027),(75,15771984011),(76,98415552807026),(77,1139547610426212536),(80,120408671215750),(81,131956093378672),(82,886441239347352598115571785826),(83,9298240006262598221958),(84,328071086296066261290480707958914968592415),(85,15705358563),(93,5132063720829772909810890321059871),(94,202317723697256),(95,136905372786833),(97,14698127515),(99,11437499269896189763603),(100,10268860530),(105,616563661137661940974333706354),(110,1950113617454293006),(112,50033080918045),(113,139104931954801),(114,1342130966025822218),(115,8892389103251701981326),(118,175929444196393),(119,337600155725597331029601094856608514883615),(121,27202085446041802861789190),(122,183),(123,159),(124,9298280541963483504663),(125,1400987),(126,15503941746),(128,120410080436338),(129,15975393834818532007958),(130,124259512238194),(131,157232243359758),(133,190221619118106),(134,157232243359761),(136,309521583516890365430195150854),(138,136904365744242),(139,1139547061341700301),(141,8634058098081557733406),(143,2515303549404408924402198767779874),(144,14698094739),(145,129208120197234),(146,54977863344145),(147,168229104672791),(148,129207314825355),(149,7383693401798483610300884095459404),(156,139103388999794),(163,94018043199622),(165,307039355139001662269479469084),(166,111234457600773039487164461),(167,14905419600110310195234),(168,92918531571846),(170,99515601338502),(171,616565172294882412766738841714),(174,8121098295),(177,129206375235757),(178,139104932405362),(182,139103456174248),(183,10847144912192706764806),(184,76171477306278366437564558),(185,1040430481513177223),(186,309519467896805132216826118178),(187,55497560998775942406771587108168785934),(188,136905372278937),(190,139103993348269),(193,282280554021248159845097685010),(196,132506923581613),(197,9335169526511544615122),(198,136904970133618),(199,15975330754185769771022),(200,139104932913266),(201,4612194984565754224674),(202,1117025214578606280),(203,15167807602),(204,1139547607003398258),(205,1504245711217672206),(209,491576),(212,269902968788015713165857013770),(213,14698496147),(214,420),(215,477438189041344526),(216,96720707171748374635290679),(218,282280554353289553171869614098),(221,1360145918250639405),(222,116562125750414),(223,20268843043),(224,1135043460707606642),(226,30239791308823),(228,41875712501564385193057801892654407711),(230,1121513417150193778),(233,11806979151805337927736),(244,129207314800782),(246,623994323983120690773282439210),(249,626472622171603138407065837682),(250,32342455257716895141478406),(251,2072783),(252,416),(253,819742001720590366),(254,1441290431437914160),(257,9335174030110903517366),(258,157232243326993),(260,1116992773749604382),(262,14942200488369695350790),(263,104580717454789900360925215),(264,16712007728),(265,138550679355440),(267,96723363845176257340997662),(268,9298086840444960489527),(269,343044507463115296234506677757334287368223),(270,2080587783),(272,70730204155713533485744182),(273,2080555022),(274,1441290431438397494),(275,8855256872087497924624),(276,86871686496272),(277,8486213926214160539698),(278,2914837795464362057750),(282,83566574952471),(285,517972787932479526),(287,1396179110094872614),(288,252227969492402190),(290,7453376405371531542543),(294,986368592005087346),(298,6125550173816197136596717717995554),(301,1058472916629209118),(303,5030547668012389264287838186496015),(305,2072781),(316,138548196900888),(319,335897),(321,1693419988130242616),(323,1035927979517337616),(329,1823976541990764550),(335,139103724855495),(339,127008291520662),(347,175929981108279),(357,132504574214174),(364,21475328056),(367,1116992773749702686),(370,129208119640178),(371,136355549462588),(376,27505128679287941501263894),(388,63779392602162),(389,1892559),(390,1504245711217672223),(396,126450682494992),(406,139104396083431),(409,30790016974870),(415,1121528814138720432),(418,1062978718434410635),(420,14698537099),(426,193140409412957761349448032266),(439,1139547609016713330),(445,623997044324469261067932500083),(449,424),(459,14295916658),(461,1121520566727778418),(463,14698569842),(471,626472924366146532920622940275),(475,14942272545964605792262),(480,31133529438102815655477258),(482,127007484796954),(484,2080587798),(485,203417369485362),(488,190229135450138),(491,11807051201152098902046),(492,1950113616514768913),(501,5301854234),(504,8120623152),(506,16980181149),(507,8855491084563197567006),(514,194620672491619),(517,129208120270962),(518,15705333875),(519,15436898419),(520,8389558380),(548,5301854230),(558,50180385232885341968700090921890496518),(572,1823976542863245327),(573,1058456975187476648),(575,56628540211214),(593,9335110971468507898056),(598,1121528812594897041),(604,14351814606019314769930),(608,9150666038282174726175),(609,9187564045425672847533),(615,925752),(618,136351656902769),(621,76170812840636257952587798),(622,30788406132753),(623,208915598835772),(626,925756),(634,14943150779228225789974),(636,921139219441970303187357696050),(640,124259109585010),(641,927841589400092687),(651,136904366006386),(654,216195873938554894),(669,458769),(674,11807055750386760491063),(675,270242368001851406),(676,1135033560404377661),(681,14315123789751604543522),(686,3449143),(687,32988570402830),(688,50029859676174),(690,11437233557518913028111),(691,3318025),(692,3481873),(700,428),(708,3186987),(709,1328580582980009990),(715,9298275986130812846194),(717,132506923385005),(718,56628540162062),(720,3547439),(727,98968060395688),(729,3547447),(733,138554572242993),(738,14697947250),(741,3547457),(746,413),(750,20267163662),(752,136355616964813),(754,3514703),(758,1139547610090717298),(763,13892788359),(764,1139547610761625714),(765,3514715),(766,14697775127),(769,1080944184179867760),(775,3449191),(780,1139534962686836850),(782,136903493304434),(784,3416427),(793,127008761307175),(798,3449203),(799,9335137963375833579550),(808,8671010155020405497970),(809,491568),(813,819742001720664094),(815,8634112154473641828406),(819,458800),(824,1139543212647456823),(859,508961735756210190),(862,32988570370062),(864,50029859618835),(869,1121528264047370354),(873,113813010628679),(887,819735405792378934),(891,131955220398129),(894,139102516559986),(901,74962293205176722878677106),(906,4206132396422405898246),(948,702640715096104976),(978,3383583),(980,21475762236),(984,8043600154838469697559),(987,4026982425),(988,1116992773749678110),(990,3383599),(994,432),(995,3481959),(997,1080977170870697999),(999,1695879),(1001,3547423),(1005,21475762232),(1008,15503401095),(1013,1396182408629731366),(1016,9335137998015014060238),(1019,139104396075240),(1023,129758144356491),(1024,12215099446),(1031,2072776),(1032,3481903),(1037,16980336840),(1038,3416445),(1039,3514655),(1041,29922832695026112912244742),(1059,8633787858466026315806),(1079,1117021357562339383),(1085,1612345298024710199),(1087,129207784136843),(1091,1139543212648317098),(1094,3481963),(1110,14698111123),(1111,115462614106247),(1113,10403102867),(1114,1794248),(1129,819734300642762767),(1130,120410617782426),(1134,175930249510941),(1136,13356005721448725102666),(1139,1139539913509298381),(1150,175929444196377),(1155,129207314800775),(1192,14094033031),(1214,111838108835827811588194388),(1215,1085496717980950733),(1220,127008761258150),(1222,15503376519),(1234,1135039612953878729),(1261,129758144053347),(1274,13651153627726985224245),(1277,129207784562827),(1279,13208413748962376736809),(1288,129206509478030),(1315,16980582641),(1320,13892763783),(1322,136351656902713),(1326,8043600130098720235574),(1328,1747451634491203618),(1331,1819509228529131554),(1332,819754099772031030),(1336,1288079523287638030),(1338,13892722823),(1350,1040455772025569414),(1351,15503843478),(1353,138554573168812),(1356,1040455772629549190),(1357,1058470171944542378),(1358,1116991675178483832),(1365,15638012054),(1371,124806650757288),(1377,129207784546474),(1378,113260302041103),(1402,138553096478876),(1404,945855987910377618),(1412,175929981067281),(1429,927840490828922958),(1430,1035941176207327271),(1437,8486186851288941322263),(1458,1139539912234213546),(1459,1085496716705767594),(1460,1085496717511073962),(1468,767614100285683726121861111835),(1471,4125806661722910743014263376384913609589063714),(1472,549957784193497929607120731413282958934050),(1478,132506654941360),(1497,136905372278929),(1503,1116992772810154000),(1531,13208386729564038815799),(1539,9298240005716868702286),(1554,86447494243330726261031036),(1558,166033839439910),(1560,129206508986507)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x2cac08881790eb9 0x1d7c3a986a10dea 0x2d405b804d00ba 0x240d783c9043a) (w 0x119400280d707d6 0x1b72004c40f0312 0x121454d832b0216 0x136207800501ae)) (q (w 0x16740f2805901cd 0x1b84026819d0056 0x30c1bd8216809b 0x6745618485069e) (w 0x103c002887f0b3a 0x17ec02685d50b82 0x17600486e10af2 0x2b0c242837b069d))) (q (q (w 0x19e207887f01f6 0x299c12982150525 0x1bc03382090f72 0x13436d805d00d2) (w 0x6b42fd855d047e 0x1b7c37081690af2 0x2600280090da2 0x7a41ba83d10e39)) (q (w 0x207c2fd810700b2 0x1b541f585790e36 0x2600280d70012 0x86c07682bb0351) (w 0x1e0c3be84e50326 0x170423286ff0ede 0x22cc053404d8baa 0xf24056887f14a2)))) (q (q (q (w 0x3b422e405d81ae 0x1bd411f87a903e2 0x5a402e87cb0ea6 0x41c05b8065009a) (w 0x103c1f583c9043a 0x15e440f800501ae 0xe0c40885d50b82 0x13600481ad0aba)) (q (w 0x7c407682bf04a9 0x1b940b4823f0f52 0x1b4436f86e10dd6 0x17542e08465009a) (w 0x6b42ae83831022 0x894392404d8012 0x242ea85c1009a 0x103c07d88868013))) (q (q (w 0x9b4127845c809b 0x1ea40f8805d81da 0x1bfc3b7877d0fb6 0x2a6c528814680cf) (w 0x21fc47383af115a 0x3b40054069881e 0xb9c11f815d03e2 0x19c0b480690982)) (q (w 0x20442ea85c1043a 0x2b40d6855d0706 0x2402683c9016e 0x392005c00501ae) (w 0x165461687a9036e 0x2cb43e586f508f2 0x2dc08380650016 0xf2440f85c11022))))) (q (q (q (q (w 0x1342bc85d50706 0x119400280d707d6 0x151431f400b8012 0x8fc04386e50312) (w 0x6b42e088110aba 0x1b4423285d50706 0x2c37081690dbe 0x1ca2005c009081e)) (q (w 0x133c272805100d2 0xf2438d862f015a 0x119406b83eb0baa 0x1b5438f86ed0a52) (w 0x2402687250e42 0xd52004c00b000a 0x2e5fb823b0876 0xb443d801b0849))) (q (q (w 0x5a41c187c70e0e 0x207c08683188037 0x35c1e480b50af2 0x2a401d802a805b) (w 0x17040e48513007a 0x15741c187c70baa 0x15e440f802d020e 0x1400481ad01ae)) (q (w 0x6c11f80348057 0x19401681690056 0x35c1f583c9020e 0x15742bc881f000a) (w 0x7d2015c009035a 0x13ac4ff84d3042a 0x18f44fa859d000e 0x5a411d831b035a)))) (q (q (q (w 0xb61c187c717ee 0xb432d801904ad 0x1b7c368855d000e 0xc6c0d6863d13ea) (w 0x1f1c5fb81690476 0x844104402d8706 0x1b6c1b3847103ae 0x12d4016805906ee)) (q (w 0x10dc3758847111a 0xbe41c187c717ee 0x1b840b486e30476 0xcac1b38244805b) (w 0x1b940f888e108fe 0x5a411d82f9005a 0x1b8437188470dd6 0x241c1888d0056))) (q (q (w 0xb608f823a8057 0x5a42948a4701dd 0x2e0b4800a806b 0x2c3b8823f010d) (w 0x5a401a801b037e 0x41c05a80650632 0x35c1e4810d07d6 0x1f4c2d085d50b82)) (q (w 0x6b430787c50b66 0x199c0c3804e8017 0x18f400981d707e2 0x67c0d6860f17ee) (w 0x16cc0b4823f005a 0x6414940138f8a 0x9d43f58257042a 0x7840f88a67000e)))))) (q (q (q (q (q (w 0x16cc2d0823f0026 0xc6c01681a70f8a 0x8ec0d6860f17ee 0x1b7c371884702d2) (w 0x14a400586e10da2 0x1e00480050056 0x49c11b804709f1 0x17542e087db09ca)) (q (w 0x282005c1ad0c7a 0xdd41a9881b060a 0x2ec022811706ee 0x197c0058725148e) (w 0xfac38d87230e42 0x11e432385a700b2 0x6b431e83c9011a 0x1f4c00280d7020e))) (q (q (w 0x1b5437680090f8a 0x10a2005c529000e 0x23840ed832b0da6 0x6b4307872503da) (w 0x1c8432f81f90c42 0x29439580590e46 0x41c38d80590016 0x197c36a872107d6)) (q (w 0x6b43e9860f000e 0x1400480d70f8a 0x1f6c02e84e4800b 0x2a3c3a987590dee) (w 0x1ac1e480ad016e 0x6fc2ea85c100e2 0x53a003c7c50b42 0x1afa004c61b029a)))) (q (q (q (w 0x13d406c875107d2 0x3b4136800908f2 0x1d643ed815d09ca 0x18bc2e080710ea6) (w 0x16840df87d30baa 0x1c18581130f8a 0x772005c0050836 0x9c43bb81f514ce)) (q (w 0x18cc12b823f04ea 0x16cc2d0806b08f2 0x44c20682030f8a 0x4c31980c68027) (w 0x4e20687c50b66 0x4fc0a0813d16f1 0x16cc2d083c50026 0x7641f840138f8a))) (q (q (w 0x6e038875d04be 0x44c017886f0ac9 0x80c00d83c50026 0x1f142e085b30016) (w 0x2e20680050baa 0x7c411f877314cd 0x78c0f081a70526 0x88c05c80b70b66)) (q (w 0x4e3e285a10bba 0xf2c09287db044d 0x17040098251049e 0x17740d6863d0baa) (w 0x4e11187c50b42 0x4c3c287710d6d 0x4e3e285a10bba 0x2a72015c1c503c1))))) (q (q (q (q (w 0x104411822f0362 0x1314243846d08de 0x57c0ea842f08a2 0x79c0f280d7003e) (w 0x4ac4be402d83d6 0xbb43a986250bde 0x4411841905d6 0x8fc0d381f50972)) (q (w 0x79c0f5802d03c6 0x80c25a85290056 0x17542e0840d0026 0x18840d6863d0b66) (w 0x177405c80b703f2 0x1f143e981070b42 0x4dc34440018446 0x4e3b886a9024a))) (q (q (w 0x17740098a8f0001 0x88c2d080ad016a 0x6002800b0f8a 0x23f403182290d29) (w 0x16842ea862f0b82 0x1b8c2bc85e50f8a 0x1b6a005c0010dca 0x4002800b0616)) (q (w 0x11bc40d811a8017 0x131424386e303aa 0xa9c08d401383ca 0x8540fa80190336) (w 0xae400981e304a6 0x168436f83f50d66 0x15e42f287c50b66 0x7ac37181f90c42)))) (q (q (q (w 0xb7c3dc80ad04c6 0x80c10481e5171a 0x2c0028001081a 0x6400982568033) (w 0x7e431087c50b66 0x8240f28b8d0f72 0x14000840d0406 0x1d454c40138016)) (q (w 0x2c2433a80130db6 0x14005801f0c7e 0x42ea85c1081a 0x854106846e8017) (w 0x94c243801114ce 0x75c2628257047e 0x1ee410481e503b2 0x1b4420680050406))) (q (q (w 0x18843e285b30dbe 0x2c00086e303f2 0x23f409b86948023 0x2b1437285d50b82) (w 0x4008800b0027 0xc32000c0050616 0xefc17c829f14ba 0x1c6a005c223015a)) (q (w 0x15e42f2800b0616 0x439186d5000a 0x2c18585028017 0x18fa000c0050002) (w 0x2e000801f0ce2 0x6dc043824b16fd 0x9b42e085a10c7a 0x13940d6804904e2))))))) (q (q (q (q (q (q (w 0xfc433385d50f8a 0x1194294841b03e2 0x1400086df0da2 0x4a008c00b0dca) (w 0x1418580110016 0x461f282a68017 0x424e832d0009 0x7c40f782268027)) (q (w 0x1f1411185a10056 0x6c00cc00b0026 0xf943a8401f8016 0x9b400484f50136) (w 0x1f4c089826b04e2 0x1c26784e50c5e 0x144c20d85d50f8a 0x1f2c03886f50ea6))) (q (q (w 0x14009801f0032 0xc2c00240098016 0x16cc2b240098012 0x1bb435b87248017) (w 0x10ac3fb40138e3e 0x2b41df80110fe2 0x1c6c28180130892 0x2400280010daa)) (q (w 0xd12000c0050616 0x58c5498009812e 0x1f8415386030686 0xac0f880a30d56) (w 0x88c2d080ad016a 0x10144fa40118f8a 0x661db860714ce 0x16ec0f887730ece)))) (q (q (q (w 0x2e40df802b020e 0x88c2d087d30c7a 0x106c00887c5035a 0x46002800108ca) (w 0x92c0ce89db09a5 0x121c295804903c2 0x64c0f884cf09ca 0x6b431e87c50b42)) (q (w 0x4436886eb0dca 0x4600280010836 0x74a00fc0f90445 0x1f425084c30396) (w 0xb6292807304d6 0xe240f1825109ad 0x2da446a8401033a 0x18f43e285a112fe))) (q (q (w 0xbe05682a7035a 0xadc0a5820b1701 0x1db43cb80e1076e 0x643b540358ef2) (w 0xa0c00a40198eee 0x6401dc27509d6 0x1d7a00cc1eb0c9a 0x7ac0178019006a)) (q (w 0xac2ee80d703ce 0x172c2d0863d020e 0x17540d680b9103e 0x106c11185790f8a) (w 0x6600f84b508ca 0x1200ac1eb0029 0x6600880010032 0x14ec46e80830ce9))))) (q (q (q (q (w 0x7e3e285cb04e6 0x1a52016c44d0059 0x1f142e5802d003e 0x7e00280010dd6) (w 0x822016c0190022 0x175436f86d1002a 0x1bac01680158dd2 0x106c00884b50032)) (q (w 0xc22008c001000a 0x21c23c824b0126 0x9c4136852b029e 0x13942e585a1092a) (w 0x1f140038193099e 0x1bd43a9841b0f96 0x2fc002400780e2 0x1c43af8007158a))) (q (q (w 0x1423280110002 0xf5a003c0110036 0x172c3e58ac5026a 0x7c00cc0010f8a) (w 0x12d400a8011000e 0x4400386eb0032 0x1e00080050836 0x463bc86b70f21)) (q (w 0x3cc530826d11b9 0xc3419a83310972 0x1dcc3c283bf05f2 0x2b42ee802b03e2) (w 0x172c2f280b9016e 0x15e440f8011020e 0x1f142d085dd0446 0x1d62008c001000e)))) (q (q (q (w 0x177400887530d6e 0x64a008c7c50b42 0x1f2c37a875f180e 0x1420d801100e2) (w 0x9e2008c0070002 0x172c5848691016a 0x6611187970f8a 0x172c46e81310d99)) (q (w 0x7d40f1401f8f8a 0x1a3c00f826d049e 0x2dc3c487770d5e 0x7ac0f780b9016a) (w 0x1f142d082230056 0x106c01581eb0076 0x177411185d50c9a 0x12d400c87c50b42))) (q (q (w 0x15c00d840d00ae 0x103400080050022 0xfdc0c94011800e 0x1b44002841b0dca) (w 0x4400086eb000e 0x12d402b80148033 0x1034002841b0032 0x4400086eb000e)) (q (w 0x162a003c0050616 0x5c0bf816f0116 0x151c0838177007e 0xb043d2855f0d7a) (w 0x20040fe86b90b82 0x179c39586ed078e 0x4638f81f101ba 0x1ae42e087a514e1)))))) (q (q (q (q (q (w 0x4438e880103fa 0x1c6c20d872503e2 0x24377401188ca 0x263415383a1093e) (w 0x1c6c22480ad077a 0x20042b086b88013 0x2600880090e3a 0x17ec4d288b5041d)) (q (w 0x140c00480130af2 0x400386d5000a 0xb62000c0050616 0x2002c27d0572) (w 0x3940f1400181ea 0x260358110800f 0x29841e08589000d 0x16842ee818f03ce))) (q (q (w 0x105c05e8772800f 0xd1c0d54011882a 0x68c3b486908027 0x3dc00040158a76) (w 0xb940cb80ce8003 0xa200bc0270816 0x1c6a00cc00107ba 0x5a00dc6a104e6)) (q (w 0x9cc36a40178002 0x79419f401f8d2a 0xb608187c4804f 0x1cac40088dd0d71) (w 0xa1c09a8548805f 0xb64017822d02d2 0x3c26e87a50b82 0x1ae4070871c801f)))) (q (q (q (w 0xd611a88010096 0xb2007c001001e 0x3c38d8755046a 0x3e00b80190002) (w 0x199c01dc1e702e9 0x1b843758169007b 0x3c36886df0daa 0x3e00b80190002)) (q (w 0x5e00080350891 0x3c00f800f0036 0x4042400f81ea 0x6401687548033) (w 0x400b871b046a 0x6e11a8448802f 0x7e02588010441 0x137434081350431))) (q (q (w 0x7c11a82730036 0x5c012800f0002 0x6d40588256801f 0x64370822b02d2) (w 0x199c3db85b303ce 0x1b4400087c504fe 0x1b5434a82730dbe 0x19d41608082802f)) (q (w 0x5c375853b0f6e 0x3c36a869504e6 0x133a007c0f701ea 0x407e401784e6) (w 0x7e00080288037 0x96000830b0071 0x3d4012805306dd 0x2d9403040258002))))) (q (q (q (q (w 0x7402c81df033a 0xe5c02986fc806b 0x1f6c2e087bd006a 0x8c0128a5503e2) (w 0x96000800f01ea 0xc0c4c481731519 0x1864280817d0946 0xd600080f50816)) (q (w 0x2642d7830f0ca1 0xd409c89fb02fa 0x2aaa01ac0010816 0x6543fb818b0006) (w 0x9401a8033093a 0xc2c0074003801e 0x40718022804b 0x407a802309aa))) (q (q (w 0x1fc4a88098806b 0x7cc1a4839f020a 0x9405581970066 0xc0078001006a) (w 0x18bc00880dc8007 0x22ba019c5d50f8a 0x241c0534035873e 0x401fc3470202)) (q (w 0xfa020c00f0692 0x3c1a480010006 0xe7c0cb8af8807f 0x116055800101ea) (w 0x11ea01fc025007e 0x404483815502a2 0x41a483470b36 0x94007803f008a)))) (q (q (q (w 0x11601686a6807f 0x1172023c001002e 0x19413d82bf0782 0x139436085a100d6) (w 0x1f14111827f099e 0x1a6c390871d0e56 0x7c402386ed0e3e 0xe5c029861c808f)) (q (w 0x3d402c8a11037a 0x5c36a40498002 0x9c422e40178d2a 0x84c11b8b3b016e) (w 0x16840358011037e 0x133c27280330c5e 0x3d402385d50f8a 0x3d4011801703e2))) (q (q (w 0xfc01280030002 0x1ac03287148023 0x1edc11183c90666 0x4022800104e6) (w 0x12b45344017846a 0xfe00081150a2e 0x1bbc04c81cd004d 0x2ac0248c31031e)) (q (w 0x19ec53a8bb3007e 0x1bb438f87c5024a 0x4400080f5002e 0x3c010800f004a) (w 0x10401a870a8023 0x41a483470026 0x2c1114013801e 0x22005c7c50cce)))))))) (q (q (q (q (q (w 0x1ca439582230d82 0x2c376871f0e3a 0x4452a80030026 0x3ac003400981ea) (w 0x68c3e982bb020e 0x2cc05781110f8a 0x1a6c39087290e56 0x1ec411a86ed0e3e)) (q (w 0xc23280090bfa 0x3d4008802514aa 0x1640b840078002 0x3d426784c10446) (w 0x1a9434b81b48013 0x405a80b70456 0x79c0f58009005e 0x175433381a30b82))) (q (q (w 0x9452a8003000e 0x1e00780f50022 0x1b7c368803b03f5 0x1bac0b486d50002) (w 0x1c36a86e10dd2 0x3d40088a55004a 0x702001c0f70006 0x401640078002)) (q (w 0x5b425285f88013 0x400681650332 0x4a4126400b8006 0xc2e2839f0242) (w 0xf6433d400f8002 0x400580768023 0x4e61880a68017 0x1841a580990c39)))) (q (q (q (w 0x12845b384810bee 0x5e000800300fa 0x1e2010c0010319 0x1f3c1af81370ffe) (w 0x1b2c00f8061003a 0x7600180210002 0x2bd40ab8017156d 0x740998179003e)) (q (w 0xc0058001001a 0x4a42cb400d801e 0x42e2839f0242 0x3e00683dd0006) (w 0xbc43394017803e 0x763418287177e 0x7e00080c90005 0x4e00f8a750025))) (q (q (w 0xca00fc15d0d1d 0x7c4009801f00be 0x136a009c0010046 0x178402d80ad0012) (w 0xc0098133026e 0x5c0fb80010246 0xc2004c00d001e 0x5ac0728315006e)) (q (w 0x7842b38589101e 0x15a4408814f0aa6 0x15dc15e82b90502 0x29c402182410a3a) (w 0x4dc33d88d303de 0x1bb4232800301a2 0x37c39087290e3e 0x19ea009c8010d72))))) (q (q (q (q (w 0x84c0f78017826e 0x48c004871d0026 0xc000800d001e 0x7bc00582088013) (w 0x2400181370cea 0x1b9422b82ca8017 0x1ee413680870a4a 0xf42e0881104d6)) (q (w 0x2c37585d50706 0x1b5412d86e102d2 0x400486d10dbe 0xa2004c0f508ca) (w 0x2e00085ed0072 0x2a006c0010321 0x42005ca4707ba 0x60a007c6ed0e3e))) (q (q (w 0x6ec05b87eb03d6 0x1a2433983f1000a 0x7414386770d0a 0x1704000868f0d0e) (w 0x20440d6855d0baa 0xac10240058706 0x2044002805f03de 0x162bc881f0706)) (q (w 0x2c3e283dd001e 0x4dc00480190156 0x2a007c3f30006 0x7bc104800d0156) (w 0xc09b800f0cea 0x4dc001400b8012 0x6c1858028801b 0x184069400f8002)))) (q (q (q (w 0x2ac000839b07b6 0x63a000c009001e 0xb5433986b500be 0x104426f84170582) (w 0x3094135852309d2 0x1f140018133002a 0x7e42bc881d103e 0x6000800d0016)) (q (w 0x24055800b000d 0x12003c00f0002 0x1c0018133026e 0x600780010012) (w 0x1bb438f8125002d 0x152000c0030002 0x19d40f786530582 0x2c00086eb026e))) (q (w 0x7b80f50006 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h23 h32 h55 h59 h61 h95 h96 h97 h104 h107 h108 h112 h114
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u110 := (R (R u112 (R (R (R Z2482 u104 104) u108 108) u111 111) 112) u128 128)
  have u80 := (R (R u112 (R (R (R Z2486 u104 104) u108 108) u111 111) 112) u128 128)
  have u16 := (R u80 Z777 80)
  have u46 := (R u110 Z2329 110)
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1227,Z2488,Z3763⟩,⟨(R Z374 u16 16),(R u32 Z1412 32),(R (R Z2750 u119 119) u125 125),Z3906⟩,⟨Z664,(R u107 Z1777 107),Z2997,Z4006⟩,⟨(R u18 Z974 18),Z2027,Z3491,Z4156⟩⟩,⟨⟨(R u65 Z125 65),Z1268,Z2610,Z3803⟩,⟨(R u65 Z452 65),(R (R Z1471 u31 31) u61 61),Z2783,Z3928⟩,⟨(R u95 (R u80 Z756 80) 95),(R u34 Z1813 34),(R (R Z3119 u123 123) u128 128),Z4044⟩,⟨Z1032,(R u107 Z2103 107),Z3543,Z1032⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1323 82),Z2656,Z3840⟩,⟨(R u107 Z545 107),(R u32 Z1516 32),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3951⟩,⟨(R u18 (R u1 Z838 1) 18),Z1882,(R u63 Z3266 63),Z4079⟩,⟨(R u18 Z1095 18),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3614,(R u18 Z1095 18)⟩⟩,⟨⟨Z309,(R u95 Z1373 95),(R Z2697 u114 114),Z3879⟩,⟨Z625,(R u34 (R u1 Z1663 1) 34),(R (R Z2960 u123 123) u125 125),Z3975⟩,⟨(R u23 Z922 23),(R u98 Z1950 98),Z3337,Z4125⟩,⟨(R (R (R u23 Z1154 23) u31 31) u55 55),(R u110 Z2361 110),Z3680,(R (R (R u23 Z1154 23) u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1236,Z2513,Z3774⟩,⟨Z406,Z1430,Z2755,Z3913⟩,⟨(R (R Z695 u16 16) u46 46),(R u107 Z1781 107),Z3004,Z4010⟩,⟨Z995,Z2064,Z3498,Z4160⟩⟩,⟨⟨(R u65 Z129 65),Z1282,(R (R Z2620 u55 55) u59 59),Z3816⟩,⟨Z486,(R u95 Z1487 95),Z2793,Z3935⟩,⟨(R u112 (R u80 Z807 80) 112),(R (R Z1850 u104 104) u108 108),Z3177,Z4048⟩,⟨Z1048,Z2117,Z3572,Z1048⟩⟩,⟨⟨(R u65 Z233 65),Z1341,Z2671,Z3849⟩,⟨(R u107 Z554 107),(R Z1549 u96 96),(R (R Z2911 u104 104) u128 128),Z3957⟩,⟨(R u82 (R u65 Z864 65) 82),Z1893,(R u63 (R u32 Z3273 32) 63),Z4095⟩,⟨(R u82 Z1113 82),(R (R Z2297 u46 46) u61 61),Z3618,(R u82 Z1113 82)⟩⟩,⟨⟨(R u23 Z316 23),(R Z1391 u123 123),Z2719,Z3883⟩,⟨Z632,(R u34 Z1719 34),Z2965,Z3979⟩,⟨(R u23 Z935 23),(R Z1979 u55 55),Z3395,Z4130⟩,⟨(R u23 Z1186 23),(R u110 Z2365 110),Z3691,(R u23 Z1186 23)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1247,(R (R Z2539 u97 97) u114 114),Z3789⟩,⟨(R u1 Z423 1),(R Z1443 u96 96),Z2762,Z3917⟩,⟨Z724,(R u107 Z1792 107),(R Z3017 u114 114),Z4014⟩,⟨(R u82 Z1007 82),(R Z2086 u43 43),Z3519,Z4164⟩⟩,⟨⟨(R Z165 u2 2),(R u18 Z1290 18),(R Z2643 u119 119),Z3827⟩,⟨Z515,(R u32 Z1502 32),(R Z2804 u114 114),Z3939⟩,⟨(R u80 Z814 80),Z1866,(R (R Z3200 u46 46) u61 61),Z4055⟩,⟨(R Z1070 u87 87),(R u110 (R u98 Z2148 98) 110),Z3578,(R Z1070 u87 87)⟩⟩,⟨⟨Z244,Z1355,Z2680,Z3860⟩,⟨Z565,(R u127 (R u95 Z1598 95) 127),(R (R Z2933 u59 59) u61 61),Z3961⟩,⟨(R u82 Z901 82),(R Z1901 u97 97),Z3321,Z4104⟩,⟨(R u82 Z1121 82),(R Z2302 u61 61),Z3633,(R u82 Z1121 82)⟩⟩,⟨⟨(R u23 Z320 23),(R u32 Z1399 32),(R (R Z2726 u55 55) u61 61),Z3895⟩,⟨Z638,(R u98 Z1735 98),Z2972,Z3985⟩,⟨Z952,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3460,Z4143⟩,⟨(R u32 (R u23 Z1191 23) 32),(R u112 (R u110 Z2370 110) 112),Z3704,(R u32 (R u23 Z1191 23) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1256,(R u34 (R u18 Z2561 18) 34),Z3794⟩,⟨(R u65 Z443 65),Z1453,Z2778,Z3921⟩,⟨(R (R Z749 u16 16) u31 31),(R u34 Z1801 34),(R Z3093 u59 59),Z4036⟩,⟨(R u82 Z1011 82),(R u107 Z2094 107),Z3538,(R u82 Z1011 82)⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1302 18),Z2652,Z3833⟩,⟨Z529,(R u32 Z1512 32),(R Z2880 u55 55),Z3944⟩,⟨(R (R u80 Z824 80) u96 96),Z1875,(R (R Z3225 u125 125) u128 128),Z4061⟩,⟨(R u18 Z1083 18),(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3595,(R u18 Z1083 18)⟩⟩,⟨⟨Z300,(R (R Z1367 u31 31) u59 59),Z2691,Z3873⟩,⟨Z619,(R u32 (R (R Z1629 u16 16) u31 31) 32),Z2946,Z3967⟩,⟨(R u82 Z907 82),(R u34 Z1917 34),Z3327,Z4110⟩,⟨(R u23 Z1135 23),(R u112 (R u110 Z2356 110) 112),Z3644,(R u23 Z1135 23)⟩⟩,⟨⟨(R Z347 u87 87),Z1404,Z2745,Z3899⟩,⟨Z653,Z1746,Z2991,Z3997⟩,⟨(R Z966 u87 87),(R (R Z2010 u111 111) u119 119),Z3465,Z4151⟩,⟨(R u32 Z1199 32),(R u110 Z2380 110),Z3738,(R u32 Z1199 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1229 u87 87) u96 96),Z2499,Z3765⟩,⟨(R Z378 u16 16),(R u32 Z1413 32),(R Z2751 u125 125),Z3908⟩,⟨Z666,Z1778,Z2998,Z4007⟩,⟨(R u18 Z981 18),Z2030,Z3493,Z4157⟩⟩,⟨⟨(R u65 Z126 65),Z1274,(R (R Z2615 u55 55) u59 59),Z3806⟩,⟨Z455,(R (R Z1473 u31 31) u61 61),Z2787,Z3930⟩,⟨(R u95 (R u80 Z758 80) 95),(R u98 Z1828 98),(R (R (R Z3120 u108 108) u123 123) u128 128),Z4045⟩,⟨(R u23 Z1037 23),(R u107 Z2106 107),Z3553,(R u23 Z1037 23)⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1325 82),Z2664,Z3841⟩,⟨(R u107 Z547 107),Z1525,(R (R Z2907 u119 119) u128 128),Z3953⟩,⟨(R u18 (R u1 Z840 1) 18),Z1886,(R u63 (R u32 Z3268 32) 63),Z4083⟩,⟨(R u82 Z1103 82),Z2239,Z3615,(R u82 Z1103 82)⟩⟩,⟨⟨(R u23 Z310 23),(R u95 Z1379 95),(R Z2699 u114 114),Z3880⟩,⟨Z628,(R u34 (R u1 Z1666 1) 34),(R (R Z2961 u123 123) u125 125),Z3976⟩,⟨(R u23 Z924 23),Z1958,Z3339,Z4127⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),(R u110 Z2362 110),Z3684,(R (R (R u23 Z1155 23) u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1239,Z2525,Z3784⟩,⟨(R u1 Z417 1),Z1436,Z2756,Z3914⟩,⟨(R u110 (R u80 Z701 80) 110),(R u107 Z1789 107),Z3007,Z4011⟩,⟨(R u82 Z997 82),Z2070,Z3505,Z4161⟩⟩,⟨⟨(R u65 Z130 65),Z1285,Z2623,Z3817⟩,⟨(R Z510 u66 66),(R Z1498 u125 125),Z2794,Z3936⟩,⟨(R u80 Z808 80),Z1852,Z3195,Z4049⟩,⟨Z1058,(R u34 Z2119 34),Z3574,Z1058⟩⟩,⟨⟨(R u65 Z237 65),Z1343,Z2673,Z3854⟩,⟨(R u107 Z557 107),(R Z1550 u96 96),Z2912,Z3958⟩,⟨(R u82 (R u65 Z866 65) 82),Z1894,Z3317,Z4097⟩,⟨(R u82 Z1114 82),(R (R Z2299 u46 46) u61 61),Z3619,(R u82 Z1114 82)⟩⟩,⟨⟨(R u23 Z317 23),Z1394,(R (R Z2721 u55 55) u61 61),Z3884⟩,⟨Z633,(R u34 Z1724 34),Z2966,Z3980⟩,⟨(R u23 Z936 23),(R Z1982 u55 55),Z3424,Z4131⟩,⟨(R u32 (R u23 Z1187 23) 32),(R u112 (R u110 Z2367 110) 112),Z3696,(R u32 (R u23 Z1187 23) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1248,(R u34 (R u18 Z2551 18) 34),Z3791⟩,⟨(R u1 Z424 1),(R Z1445 u96 96),Z2767,Z3918⟩,⟨Z735,(R Z1795 u97 97),Z3071,Z4015⟩,⟨(R u82 Z1008 82),(R Z2088 u43 43),Z3521,Z4165⟩⟩,⟨⟨(R Z188 u66 66),(R u18 Z1293 18),(R (R Z2645 u119 119) u123 123),Z3829⟩,⟨Z517,(R u32 Z1503 32),(R Z2805 u114 114),Z3940⟩,⟨(R u112 (R u80 Z816 80) 112),Z1867,(R (R Z3201 u46 46) u61 61),Z4057⟩,⟨Z1076,(R u98 Z2151 98),Z3579,Z1076⟩⟩,⟨⟨Z276,(R (R Z1363 u31 31) u59 59),Z2681,Z3861⟩,⟨(R u80 Z597 80),(R (R u95 (R Z1600 u87 87) 95) u96 96),(R (R Z2934 u59 59) u61 61),Z3962⟩,⟨(R u82 Z902 82),(R Z1903 u97 97),Z3323,Z4106⟩,⟨Z1126,(R u110 Z2307 110),Z3635,Z1126⟩⟩,⟨⟨Z330,(R u32 Z1400 32),Z2732,Z3896⟩,⟨Z643,(R u98 Z1736 98),Z2977,Z3986⟩,⟨Z953,(R (R Z2006 u104 104) u111 111),Z3462,Z4145⟩,⟨(R u23 Z1192 23),(R u112 (R u110 Z2371 110) 112),Z3733,(R u23 Z1192 23)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1259,Z2594,Z3799⟩,⟨(R u65 Z446 65),Z1455,Z2779,Z3923⟩,⟨(R Z750 u31 31),(R u34 Z1802 34),(R Z3094 u59 59),Z4038⟩,⟨(R u82 Z1012 82),Z2096,Z3539,(R u82 Z1012 82)⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1316 82),Z2653,Z3835⟩,⟨(R Z536 u43 43),(R u32 Z1513 32),(R Z2881 u55 55),Z3945⟩,⟨Z830,Z1877,(R u63 Z3235 63),Z4062⟩,⟨(R u18 Z1087 18),(R (R (R u107 Z2218 107) u108 108) u111 111),Z3596,(R u18 Z1087 18)⟩⟩,⟨⟨Z302,(R u95 Z1368 95),Z2692,Z3874⟩,⟨Z620,(R u32 (R (R Z1630 u16 16) u31 31) 32),Z2948,Z3969⟩,⟨(R u82 Z910 82),(R u110 (R u98 Z1936 98) 110),Z3328,Z4111⟩,⟨(R u23 Z1141 23),(R u112 (R u110 Z2357 110) 112),Z3651,(R u23 Z1141 23)⟩⟩,⟨⟨(R Z350 u87 87),(R u32 Z1406 32),(R (R Z2747 u119 119) u125 125),Z3901⟩,⟨Z654,Z1752,Z2992,Z3998⟩,⟨Z970,Z2014,Z3467,Z4153⟩,⟨(R u32 Z1200 32),(R u63 Z2396 63),Z3739,(R u32 Z1200 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1230 u87 87) u96 96),Z2511,Z3771⟩,⟨(R u80 Z387 80),Z1424,(R (R Z2752 u119 119) u125 125),Z3910⟩,⟨Z671,Z1779,Z3001,Z4008⟩,⟨(R u18 Z983 18),(R Z2033 u48 48),Z3495,Z4158⟩⟩,⟨⟨(R u65 Z127 65),Z1277,(R (R Z2616 u55 55) u59 59),Z3810⟩,⟨Z459,(R u95 Z1475 95),Z2788,Z3932⟩,⟨(R u80 Z804 80),(R u98 Z1829 98),(R (R (R Z3122 u108 108) u123 123) u128 128),Z4046⟩,⟨(R u23 Z1038 23),Z2109,Z3559,(R u23 Z1038 23)⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1329 82),Z2665,Z3847⟩,⟨(R u107 Z548 107),Z1533,(R (R (R Z2909 u104 104) u119 119) u128 128),Z3955⟩,⟨(R u82 (R u65 Z859 65) 82),Z1888,(R u63 Z3269 63),Z4091⟩,⟨(R u82 Z1107 82),Z2243,Z3616,(R u82 Z1107 82)⟩⟩,⟨⟨(R u23 Z314 23),Z1381,Z2700,Z3881⟩,⟨Z630,(R u34 (R u1 Z1668 1) 34),(R Z2962 u123 123),Z3977⟩,⟨Z926,Z1959,Z3341,Z4128⟩,⟨Z1182,(R u110 Z2363 110),Z3686,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1242,(R (R Z2537 u97 97) u114 114),Z3786⟩,⟨(R u1 Z420 1),Z1440,Z2757,Z3915⟩,⟨(R u110 (R u80 Z712 80) 110),(R u107 Z1790 107),(R Z3015 u114 114),Z4012⟩,⟨(R u82 Z998 82),Z2074,Z3510,Z4162⟩⟩,⟨⟨Z141,Z1286,(R (R Z2641 u119 119) u123 123),Z3823⟩,⟨Z512,Z1500,Z2795,Z3937⟩,⟨(R u112 (R u80 Z810 80) 112),Z1854,(R (R Z3198 u46 46) u61 61),Z4051⟩,⟨Z1059,(R u34 Z2125 34),Z3575,Z1059⟩⟩,⟨⟨(R u65 Z238 65),Z1344,Z2678,Z3858⟩,⟨(R u107 Z558 107),(R u127 (R u95 Z1592 95) 127),Z2920,Z3959⟩,⟨(R u18 Z890 18),Z1898,Z3318,Z4099⟩,⟨(R u82 Z1115 82),(R (R Z2300 u46 46) u61 61),Z3620,(R u82 Z1115 82)⟩⟩,⟨⟨Z318,(R u32 Z1395 32),(R (R Z2722 u55 55) u61 61),Z3885⟩,⟨Z634,(R u34 Z1726 34),Z2968,Z3983⟩,⟨Z937,(R Z1983 u55 55),Z3445,Z4132⟩,⟨(R u23 Z1189 23),(R u112 (R u110 Z2368 110) 112),Z3697,(R u23 Z1189 23)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1251,(R u34 (R u18 Z2557 18) 34),Z3792⟩,⟨(R u1 Z426 1),Z1447,Z2768,Z3919⟩,⟨(R (R Z747 u16 16) u31 31),Z1799,Z3085,Z4016⟩,⟨(R u82 Z1009 82),(R u107 Z2091 107),Z3524,Z4166⟩⟩,⟨⟨(R Z191 u66 66),(R u18 Z1297 18),(R (R Z2646 u119 119) u123 123),Z3830⟩,⟨Z518,(R u32 Z1504 32),Z2859,Z3941⟩,⟨(R u112 (R u80 Z818 80) 112),Z1868,(R Z3203 u46 46),Z4059⟩,⟨(R u18 Z1077 18),(R u110 (R u98 Z2160 98) 110),Z3589,(R u18 Z1077 18)⟩⟩,⟨⟨Z277,(R (R Z1364 u31 31) u59 59),Z2682,Z3866⟩,⟨(R Z615 u108 108),(R u32 Z1617 32),(R (R Z2935 u59 59) u61 61),Z3964⟩,⟨(R u82 Z903 82),(R u34 Z1906 34),Z3324,Z4108⟩,⟨(R u23 Z1130 23),(R u110 Z2311 110),Z3639,(R u23 Z1130 23)⟩⟩,⟨⟨Z333,(R u32 Z1401 32),Z2733,Z3897⟩,⟨Z650,(R u98 Z1739 98),Z2978,Z3993⟩,⟨Z963,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3463,Z4147⟩,⟨(R u32 Z1196 32),(R u110 Z2374 110),Z3735,(R u32 Z1196 32)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1260,Z2598,Z3800⟩,⟨(R u65 Z447 65),(R (R Z1469 u31 31) u61 61),Z2781,Z3924⟩,⟨(R u95 (R u80 Z753 80) 95),(R u34 Z1810 34),(R Z3096 u59 59),Z4040⟩,⟨Z1023,Z2100,Z3540,Z1023⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1319 82),Z2654,Z3837⟩,⟨Z539,(R u32 Z1514 32),(R Z2883 u55 55),Z3947⟩,⟨(R u18 (R u1 Z833 1) 18),Z1880,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4063⟩,⟨(R u18 Z1089 18),(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3602,(R u18 Z1089 18)⟩⟩,⟨⟨Z305,Z1369,Z2693,Z3875⟩,⟨Z621,(R u32 (R (R Z1631 u16 16) u31 31) 32),Z2958,Z3971⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u98 Z1937 98),Z3333,Z4112⟩,⟨(R (R (R u23 Z1151 23) u31 31) u55 55),(R u112 (R u110 Z2358 110) 112),Z3668,(R (R (R u23 Z1151 23) u31 31) u55 55)⟩⟩,⟨⟨(R Z351 u87 87),(R u32 Z1407 32),(R (R Z2748 u119 119) u125 125),Z3902⟩,⟨Z659,(R Z1768 u43 43),Z2994,Z4003⟩,⟨(R u18 Z971 18),Z2017,Z3488,Z4154⟩,⟨(R u32 Z1202 32),(R u63 Z2398 63),Z3741,(R u32 Z1202 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1235,Z2512,Z3773⟩,⟨(R Z402 u104 104),Z1429,Z2753,Z3912⟩,⟨(R (R Z694 u16 16) u46 46),(R u107 Z1780 107),Z3003,Z4009⟩,⟨(R u18 Z985 18),(R Z2037 u48 48),Z3496,Z4159⟩⟩,⟨⟨(R u65 Z128 65),Z1280,(R (R Z2619 u55 55) u59 59),Z3813⟩,⟨Z460,(R u95 Z1484 95),Z2789,Z3934⟩,⟨(R u80 Z805 80),(R u98 Z1841 98),(R (R Z3123 u108 108) u128 128),Z4047⟩,⟨(R u23 Z1039 23),(R Z2115 u97 97),Z3560,(R u23 Z1039 23)⟩⟩,⟨⟨(R u65 Z232 65),Z1337,Z2670,Z3848⟩,⟨(R u107 Z551 107),Z1535,(R (R (R Z2910 u104 104) u119 119) u128 128),Z3956⟩,⟨(R u82 (R u65 Z862 65) 82),Z1892,(R u63 (R u32 Z3271 32) 63),Z4093⟩,⟨(R u82 Z1109 82),Z2276,Z3617,(R u82 Z1109 82)⟩⟩,⟨⟨Z315,(R u95 Z1384 95),Z2710,Z3882⟩,⟨Z631,(R u34 (R u1 Z1669 1) 34),(R (R Z2964 u123 123) u125 125),Z3978⟩,⟨(R u23 Z934 23),Z1971,Z3357,Z4129⟩,⟨(R u32 (R u23 Z1184 23) 32),(R u110 Z2364 110),Z3688,(R u32 (R u23 Z1184 23) 32)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1245,(R (R Z2538 u97 97) u114 114),Z3787⟩,⟨(R u1 Z421 1),(R Z1441 u96 96),Z2761,Z3916⟩,⟨(R u110 (R u80 Z713 80) 110),Z1791,(R Z3016 u114 114),Z4013⟩,⟨(R u82 Z1000 82),Z2083,Z3517,Z4163⟩⟩,⟨⟨Z158,Z1288,(R (R Z2642 u119 119) u123 123),Z3826⟩,⟨Z513,(R u32 Z1501 32),(R Z2802 u114 114),Z3938⟩,⟨(R u112 (R u80 Z812 80) 112),Z1855,(R Z3199 u61 61),Z4053⟩,⟨Z1069,(R u34 Z2131 34),Z3577,Z1069⟩⟩,⟨⟨(R u65 Z239 65),Z1349,Z2679,Z3859⟩,⟨Z559,(R u127 (R u95 Z1595 95) 127),Z2922,Z3960⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1900 u97 97),Z3319,Z4101⟩,⟨(R u82 Z1120 82),(R (R Z2301 u46 46) u61 61),Z3632,(R u82 Z1120 82)⟩⟩,⟨⟨(R u23 Z319 23),Z1398,(R (R Z2724 u55 55) u61 61),Z3886⟩,⟨Z637,(R u34 (R Z1729 u2 2) 34),Z2969,Z3984⟩,⟨Z941,(R Z1984 u55 55),Z3452,Z4141⟩,⟨(R u32 (R u23 Z1190 23) 32),(R u112 (R u110 Z2369 110) 112),Z3703,(R u32 (R u23 Z1190 23) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1254,(R u34 (R u18 Z2560 18) 34),Z3793⟩,⟨(R u65 Z440 65),Z1452,Z2776,Z3920⟩,⟨(R (R Z748 u16 16) u31 31),(R u34 Z1800 34),(R Z3092 u59 59),Z4034⟩,⟨(R u82 Z1010 82),(R u107 Z2093 107),Z3536,Z4167⟩⟩,⟨⟨(R u1 Z200 1),(R u18 Z1299 18),Z2647,Z3832⟩,⟨Z524,Z1510,Z2872,Z3942⟩,⟨(R u112 (R u80 Z821 80) 112),Z1872,(R u110 Z3220 110),Z4060⟩,⟨(R u18 Z1081 18),(R u107 Z2211 107),Z3591,(R u18 Z1081 18)⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1366 u31 31) u59 59),Z2690,Z3868⟩,⟨Z618,(R u32 (R Z1628 u31 31) 32),(R (R Z2938 u59 59) u61 61),Z3965⟩,⟨(R u82 Z906 82),(R u34 Z1911 34),Z3325,Z4109⟩,⟨(R u23 Z1132 23),(R (R Z2328 u111 111) u125 125),Z3641,(R u23 Z1132 23)⟩⟩,⟨⟨Z341,Z1403,Z2736,Z3898⟩,⟨Z652,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2990,Z3994⟩,⟨(R Z964 u87 87),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3464,Z4149⟩,⟨(R u32 Z1197 32),(R u110 Z2375 110),Z3737,(R u32 Z1197 32)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1265,Z2604,Z3801⟩,⟨(R u65 Z450 65),(R (R Z1470 u31 31) u61 61),Z2782,Z3926⟩,⟨(R u80 Z755 80),(R u34 Z1811 34),(R (R (R Z3118 u108 108) u123 123) u128 128),Z4042⟩,⟨(R u23 Z1027 23),(R u107 Z2102 107),Z3542,(R u23 Z1027 23)⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1322 82),Z2655,Z3839⟩,⟨(R u107 Z542 107),(R u32 Z1515 32),(R Z2884 u55 55),Z3949⟩,⟨(R u18 (R u1 Z836 1) 18),Z1881,(R u63 Z3265 63),Z4064⟩,⟨(R u18 Z1094 18),(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3613,(R u18 Z1094 18)⟩⟩,⟨⟨(R u23 Z308 23),Z1370,(R Z2696 u114 114),Z3876⟩,⟨Z622,(R u32 (R Z1632 u16 16) 32),(R (R Z2959 u123 123) u125 125),Z3973⟩,⟨Z917,(R u110 (R u98 Z1948 98) 110),Z3335,Z4113⟩,⟨(R (R (R u23 Z1153 23) u31 31) u55 55),(R u112 (R u110 Z2359 110) 112),Z3670,(R (R (R u23 Z1153 23) u31 31) u55 55)⟩⟩,⟨⟨Z353,(R u32 Z1411 32),(R Z2749 u119 119),Z3904⟩,⟨Z663,(R Z1770 u43 43),Z2995,Z4005⟩,⟨(R u18 Z972 18),Z2021,Z3489,Z4155⟩,⟨Z1224,(R u63 Z2402 63),Z3756,Z1224⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
