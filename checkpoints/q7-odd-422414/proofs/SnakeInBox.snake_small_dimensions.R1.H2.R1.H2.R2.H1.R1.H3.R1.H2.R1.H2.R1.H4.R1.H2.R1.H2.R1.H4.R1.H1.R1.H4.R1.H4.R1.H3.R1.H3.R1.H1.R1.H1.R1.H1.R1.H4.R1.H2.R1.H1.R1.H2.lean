import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s2577352 : Store4 := (node (node (node (node (node (lf 548871) (lf 11745452199) (lf 531476438915366934) (lf 102264245534736)) (node (lf 96216999387275) (lf 101717107957927) (lf 893029) (lf 16107044899)) (node (lf 10268893333) (lf 106115557187765) (lf 62129722499121) (lf 827459)) (node (lf 56628540203047) (lf 1908937) (lf 8255135803) (lf 56628540203047))) (node (node (lf 4764917767) (lf 106114751766673) (lf 16711868569) (lf 102264782405656)) (node (lf 936845489248256136) (lf 66524279136281) (lf 66528037642281) (lf 128654538260526)) (node (lf 102265051635858) (lf 7084401006900703232156) (lf 134156727894226) (lf 13825253454)) (node (lf 12416524455) (lf 15906611405) (lf 1056891) (lf 12416524455))) (node (node (lf 1138699) (lf 100617462112403) (lf 4501428942933745811482) (lf 100066027552796)) (node (lf 7748434236364146507923) (lf 136902151184537) (lf 130307900334251) (lf 136351656640566)) (node (lf 51679194202134) (lf 1597507) (lf 1117027414004367540) (lf 15435874394)) (node (lf 90068884532266470469812234) (lf 14027448465) (lf 3293443) (lf 90068884532266470469812234))) (node (node (lf 112710479093899) (lf 12416622771) (lf 778331) (lf 12482723875)) (node (lf 84023517546404981246148614) (lf 102816351084699) (lf 1135039063399416012) (lf 13087801408)) (node (lf 811043) (lf 1745097) (lf 576527280676700216) (lf 131957099724906)) (node (lf 12684992683) (lf 133605092909203) (lf 3342667) (lf 12684992683)))) (node (node (node (lf 1204359) (lf 35737416622097) (lf 14430134423) (lf 117657408552976)) (node (lf 927820697673220230) (lf 101167352135846) (lf 531481937547378726) (lf 16643981347)) (node (lf 12416393353) (lf 103916399665309) (lf 132507057660081) (lf 15704342595)) (node (lf 100617059377319) (lf 99740291179273090748661770) (lf 4722929499901061333052) (lf 100617059377319))) (node (node (lf 11208351879) (lf 132504104607913) (lf 2040009) (lf 113259898847256)) (node (lf 3422740499) (lf 101717107974297) (lf 136905372803241) (lf 138550143057966)) (node (lf 121506572230805) (lf 35738222010401) (lf 133605831098546) (lf 133054732320846)) (node (lf 11879653513) (lf 44535523139655) (lf 1007711) (lf 11879653513))) (node (node (lf 5033385995) (lf 102816619585683) (lf 51133398229021) (lf 113260167282716)) (node (lf 99516339626131) (lf 1531963) (lf 68727060930667) (lf 13087752250)) (node (lf 2214830105) (lf 811075) (lf 8121147495) (lf 16643981402)) (node (lf 129205167038635) (lf 16174948553) (lf 3178785) (lf 129205167038635))) (node (node (lf 112711552966797) (lf 12416622741) (lf 1810641) (lf 1597475)) (node (lf 118207768879239) (lf 103366643761306) (lf 1974503) (lf 126456722931776)) (node (lf 1859747) (lf 56630687948871) (lf 16712114361) (lf 133057014022256)) (node (lf 11879686285) (lf 1745107) (lf 3260771) (lf 11879686285)))) (node (node (node (lf 1335435) (lf 62126769446953) (lf 1761493) (lf 131951059927056)) (node (lf 114908697059469) (lf 100617260679318) (lf 128108608643239) (lf 102266258800686)) (node (lf 6107144219) (lf 139100906021021) (lf 4501537042520553046098) (lf 16241279043)) (node (lf 127005875364007) (lf 1679437) (lf 139104664527037) (lf 127005875364007))) (node (node (lf 7305658333200028598407) (lf 1466419) (lf 1117010369560772760) (lf 126454038577176)) (node (lf 10403094675) (lf 136902151184567) (lf 1117024664621220008) (lf 13087719478)) (node (lf 121508719730829) (lf 576496490458251296) (lf 139104933028083) (lf 14362124374)) (node (lf 15637749897) (lf 14027448523) (lf 8658067569) (lf 15637749897))) (node (node (lf 10403045515) (lf 6863008549520194945170) (lf 16980353229) (lf 128653330300956)) (node (lf 954862087519248530) (lf 32439015923739) (lf 139104396091627) (lf 12483076154)) (node (lf 4362346521) (lf 1859779) (lf 7986896983) (lf 16241279077)) (node (lf 6862972516324592599178) (lf 8855378520966094717072) (lf 3326245) (lf 6862972516324592599178))) (node (node (lf 25839664226311) (lf 1499191) (lf 106994141352965631956762658) (lf 13825761358)) (node (lf 819738705199775878) (lf 35738222026781) (lf 1925327) (lf 136352327729216)) (node (lf 1417385) (lf 118211393151111) (lf 8389615723) (lf 138554706460786)) (node (lf 1433647) (lf 2007253) (lf 3285391) (lf 1433647)))) (node (node (node (lf 873787397950750854) (lf 106114751783081) (lf 2040023) (lf 85772107743256)) (node (lf 792713258540826760) (lf 35737953558553) (lf 1044962122311188646) (lf 113261375242286)) (node (lf 50031738707979) (lf 139101174472877) (lf 134706483716307) (lf 16912449603)) (node (lf 1384489) (lf 15906480331) (lf 139104597409980) (lf 1384489))) (node (node (lf 92919001391241) (lf 63225610002451) (lf 67626072694811) (lf 136349643374616)) (node (lf 14161207443) (lf 106115288703129) (lf 549498535348355114) (lf 126456051843126)) (node (lf 990895282651873420) (lf 106115490054320) (lf 139104664576181) (lf 133055269191766)) (node (lf 58827026571307) (lf 62127843434513) (lf 8657969217) (lf 58827026571307))) (node (node (lf 13624500363) (lf 8929061901273685835922) (lf 139103053652125) (lf 138548935098396)) (node (lf 47832447000599) (lf 549471593488007194) (lf 139104396091597) (lf 133053390143546)) (node (lf 10625612834976674545680) (lf 1646787) (lf 7986667575) (lf 131956831289446)) (node (lf 3288703019) (lf 50033618214931) (lf 3277107) (lf 3288703019))) (node (node (lf 3154239499) (lf 531455546046693414) (lf 1089997568896155810) (lf 1335386)) (node (lf 1253401) (lf 68723570860061) (lf 1695919) (lf 14362001475)) (node (lf 1368103) (lf 8486466154191170060422) (lf 8255332443) (lf 1368103)) (node (lf 26391433494542) (lf 1761367) (lf 85771570872336) (lf 26391433494542))))) (node (node (node (node (lf 548875) (lf 792729753094504590) (lf 531476438915268630) (lf 105562780467216)) (node (lf 113809185431691) (lf 101717107957911) (lf 958565) (lf 16107462768)) (node (lf 101715094462601) (lf 106115557187757) (lf 16175177937) (lf 1597541)) (node (lf 56628540137479) (lf 1646729) (lf 2072701) (lf 56628540137479))) (node (node (lf 9597689991) (lf 132504104607917) (lf 2040021) (lf 105563317338136)) (node (lf 936845489248239752) (lf 35737953542169) (lf 136905372803303) (lf 131953073193006)) (node (lf 102265051635850) (lf 9298010295745849426076) (lf 134156727894194) (lf 126457662455886)) (node (lf 11342766217) (lf 14832738445) (lf 1056887) (lf 11342766217))) (node (node (lf 1812062219) (lf 133602945179827) (lf 4501428942383386017818) (lf 102265050841116)) (node (lf 15944596496403) (lf 136901614182553) (lf 15772442795) (lf 138550679928886)) (node (lf 51679194202126) (lf 581699) (lf 1135041812513849524) (lf 15704342618)) (node (lf 102816082665643) (lf 16174948557) (lf 3326211) (lf 102816082665643))) (node (node (lf 112711552835723) (lf 12685058227) (lf 6376054863) (lf 12483584058)) (node (lf 100615582834835) (lf 846779546229620890) (lf 1080994218401956012) (lf 113262583201856)) (node (lf 1368227) (lf 1745101) (lf 576527280676601912) (lf 133056611369066)) (node (lf 11611234445) (lf 1089988771796639938) (lf 3277139) (lf 11611234445)))) (node (node (node (lf 1335431) (lf 62126769446959) (lf 14430036119) (lf 9664413712)) (node (lf 927837190347636870) (lf 101167352135830) (lf 531481937547149350) (lf 16644333688)) (node (lf 828746454143238280) (lf 139100906021045) (lf 1085497268139327664) (lf 15705071722)) (node (lf 100616656707719) (lf 113813212455051) (lf 4722929499901061201980) (lf 100616656707719))) (node (node (lf 11208417415) (lf 132503030800529) (lf 1646745) (lf 117657945423896)) (node (lf 5570224147) (lf 136901614297269) (lf 132506789159081) (lf 102266795671606)) (node (lf 103914386186381) (lf 35737953509409) (lf 2007157) (lf 136353267253326)) (node (lf 15637815465) (lf 423382350740144142) (lf 974943) (lf 15637815465))) (node (node (lf 9597722763) (lf 133603213631667) (lf 68725718605853) (lf 117658213859356)) (node (lf 99516339658901) (lf 33539064422427) (lf 62129722712109) (lf 113262180548666)) (node (lf 2214830097) (lf 1630403) (lf 8121147479) (lf 16912449626)) (node (lf 102816082649227) (lf 14027399313) (lf 3178789) (lf 102816082649227))) (node (node (lf 918828891648401546) (lf 16443187381) (lf 1802448) (lf 1335363)) (node (lf 118209782161559) (lf 102816283967642) (lf 1974479) (lf 128655746220096)) (node (lf 10773348927599370633250) (lf 56630687883271) (lf 16712016057) (lf 136355548954736)) (node (lf 15906250925) (lf 14832804051) (lf 3309923) (lf 15906250925)))) (node (node (node (lf 1597579) (lf 62126769446929) (lf 16711868629) (lf 133050571571216)) (node (lf 97316511015049) (lf 1515577) (lf 15638257831) (lf 105564793733166)) (node (lf 50031738724379) (lf 106115557138589) (lf 4501537042520553046066) (lf 16241942642)) (node (lf 127005875298439) (lf 7315497035) (lf 139104664395965) (lf 127005875298439))) (node (node (lf 13745036271623) (lf 32439284441139) (lf 51133398278219) (lf 128653061865496)) (node (lf 12013707411) (lf 101717107875993) (lf 1925227) (lf 113261912113206)) (node (lf 846763051944411276) (lf 576496490189815840) (lf 136905641320661) (lf 126458199326806)) (node (lf 8560118009301034123400) (lf 13893198023) (lf 8658067521) (lf 8560118009301034123400))) (node (node (lf 11476787339) (lf 8929061901273753084066) (lf 14832738461) (lf 131951865233436)) (node (lf 1237015) (lf 549472143847866410) (lf 132507057873101) (lf 126456320278586)) (node (lf 4362346513) (lf 598083) (lf 7986896951) (lf 16643981413)) (node (lf 8633859947400709554314) (lf 1728595) (lf 3162407) (lf 8633859947400709554314))) (node (node (lf 3154255887) (lf 31339772796967) (lf 106994141370980030466244642) (lf 14362001443)) (node (lf 963853893275631750) (lf 68723839311931) (lf 1925295) (lf 138551351017536)) (node (lf 1482921) (lf 127008023044231) (lf 8389615707) (lf 138555109113976)) (node (lf 26941189316623) (lf 1745045) (lf 3187075) (lf 26941189316623)))) (node (node (node (lf 1543626759) (lf 97318524493969) (lf 1761433) (lf 10939990040)) (node (lf 936828446616682632) (lf 66524816023607) (lf 1908841) (lf 117659421818926)) (node (lf 102814874558611) (lf 139101174472861) (lf 134706483716275) (lf 16913031292)) (node (lf 3288670247) (lf 14832771277) (lf 139104597278908) (lf 3288670247))) (node (node (lf 110512261177481) (lf 92487031301390908245950482) (lf 67626072629275) (lf 138548666662936)) (node (lf 12013756563) (lf 136902151184565) (lf 549497984988561450) (lf 128655075131446)) (node (lf 990895282651824268) (lf 12953551032) (lf 139104933028053) (lf 136353804124246)) (node (lf 32438747488267) (lf 14027448525) (lf 3162371) (lf 32438747488267))) (node (node (lf 7453250302387237781643) (lf 3825639475) (lf 1135028616360984732) (lf 11678277678)) (node (lf 3691175955) (lf 103916399648939) (lf 139104396091565) (lf 136351925076026)) (node (lf 319523) (lf 1679555) (lf 2039929) (lf 133056342933606)) (node (lf 4094009387) (lf 102158438002440724053245970) (lf 3309875) (lf 4094009387))) (node (node (lf 3154239495) (lf 531455546046693398) (lf 1089999767919411362) (lf 15435874339)) (node (lf 31337759301641) (lf 35738221977629) (lf 1080992568866095278) (lf 14362894422)) (node (lf 30239724216359) (lf 1646791) (lf 8255332411) (lf 30239724216359)) (node (lf 25841342136334) (lf 47834326425623) (lf 10939924496) (lf 25841342136334))))) (node (node (node (node (lf 9518817198302440800262) (lf 1450033) (lf 4353854987594686316566) (lf 13087408144)) (node (lf 96216999387271) (lf 101717107859607) (lf 1892455) (lf 16241279011)) (node (lf 10268876937) (lf 106115557187741) (lf 16175145169) (lf 15435874371)) (node (lf 88859811084653856798556166) (lf 15638012041) (lf 68727329235005) (lf 88859811084653856798556166))) (node (node (lf 13355786375) (lf 132503030833297) (lf 1745049) (lf 10201096216)) (node (lf 1204243) (lf 66524816023577) (lf 136904835915977) (lf 133052584837166)) (node (lf 102264984453258) (lf 9298023808193998979228) (lf 134156727763122) (lf 128656685744206)) (node (lf 15637749927) (lf 8707854109071898132620) (lf 1056863) (lf 15637749927))) (node (node (lf 5033287691) (lf 102816485367955) (lf 1810525) (lf 105563585773596)) (node (lf 46731190542357) (lf 9150418326558640242840) (lf 1062978719843958954) (lf 105565599039546)) (node (lf 51679194169358) (lf 614467) (lf 1135043461982617780) (lf 16107044954)) (node (lf 96218878664843) (lf 14027432081) (lf 3350935) (lf 96218878664843))) (node (node (lf 95118293082253) (lf 16443154611) (lf 778327) (lf 12886237248)) (node (lf 118207768879251) (lf 103366643826858) (lf 1135037413930401964) (lf 117660629778496)) (node (lf 1400995) (lf 116561924391106) (lf 576527280542384184) (lf 136355146301546)) (node (lf 15906218155) (lf 963886882651390098) (lf 3318163) (lf 15906218155)))) (node (node (node (lf 1597575) (lf 62125695688721) (lf 118211661586583) (lf 126453501706256)) (node (lf 2951695242168969052168) (lf 828762948696850582) (lf 531481387455791142) (lf 16912769148)) (node (lf 1269787) (lf 103916399599773) (lf 1990771) (lf 16107044931)) (node (lf 127005875314855) (lf 927853687049044106) (lf 4722929499900524331068) (lf 127005875314855))) (node (node (lf 13355901063) (lf 132504104607889) (lf 2039961) (lf 10201284632)) (node (lf 3422773267) (lf 106115288719529) (lf 1080992019110232232) (lf 105565330604086)) (node (lf 121506572230797) (lf 576496490458316848) (lf 68727597867123) (lf 138552290541646)) (node (lf 12416524425) (lf 423382350740111374) (lf 70376932425822) (lf 12416524425))) (node (node (lf 10403029131) (lf 133602945163411) (lf 16980353237) (lf 10469720092)) (node (lf 117108525703317) (lf 67624059232299) (lf 68726792478765) (lf 117660227125306)) (node (lf 4362346525) (lf 1663171) (lf 8121147447) (lf 15435874405)) (node (lf 129205167055019) (lf 132505178546321) (lf 3195173) (lf 129205167055019))) (node (node (lf 918828892453707914) (lf 12685058197) (lf 1859683) (lf 1597603)) (node (lf 118209782145171) (lf 1548349) (lf 1974447) (lf 131954281152576)) (node (lf 1384611) (lf 118211393167559) (lf 136905574121656) (lf 138554572243056)) (node (lf 12684992653) (lf 16443416787) (lf 3342691) (lf 12684992653)))) (node (node (node (lf 1335443) (lf 106114751783085) (lf 14430150809) (lf 136349106503696)) (node (lf 114908697043081) (lf 31339772813337) (lf 15504007367) (lf 11677491246)) (node (lf 6107389979) (lf 139101174472885) (lf 4501537042520552914994) (lf 16643981379)) (node (lf 6715398561535624495238) (lf 14027432139) (lf 139104127525053) (lf 6715398561535624495238))) (node (node (lf 40133852274697) (lf 32439284424723) (lf 51133398278171) (lf 131951596797976)) (node (lf 10403111059) (lf 136901614297257) (lf 549498535348551754) (lf 117659958689846)) (node (lf 990878240020267148) (lf 106115557171377) (lf 136905641320629) (lf 128657222615126)) (node (lf 1400875) (lf 936862535504150670) (lf 8658034801) (lf 1400875))) (node (node (lf 11476885643) (lf 8929043885775664726162) (lf 16980353181) (lf 133051376877596)) (node (lf 3691192343) (lf 549472143847866394) (lf 139104127639757) (lf 128655343566906)) (node (lf 18143888220177) (lf 630851) (lf 7986798679) (lf 16912449637)) (node (lf 8633913990596238000266) (lf 50033618231379) (lf 3211559) (lf 8633913990596238000266))) (node (node (lf 5301739535) (lf 31339772796951) (lf 133606435250403) (lf 14362632278)) (node (lf 963870386017198226) (lf 68723570860085) (lf 1892559) (lf 13825065027)) (node (lf 1482925) (lf 7896134315035445444742) (lf 8389615675) (lf 1482925)) (node (lf 26391433527334) (lf 16443482325) (lf 3219847) (lf 26391433527334)))) (node (node (node (lf 2617368583) (lf 106114751783057) (lf 16711868617) (lf 95667712540696)) (node (lf 7674638247921714299016) (lf 31339772715033) (lf 66528037642343) (lf 11677679662)) (node (lf 102814874558603) (lf 139100905971869) (lf 134706483585203) (lf 117661569302606)) (node (lf 3825541159) (lf 15906513101) (lf 139104060407996) (lf 3825541159))) (node (node (lf 900812294115631238) (lf 92487031319405306755432466) (lf 4501428942933745877066) (lf 10940022812)) (node (lf 14161240211) (lf 106115288604825) (lf 15906726115) (lf 131953610063926)) (node (lf 1812127759) (lf 12953551024) (lf 139104933028021) (lf 138552827412566)) (node (lf 58827831894059) (lf 14027448521) (lf 3260675) (lf 58827831894059))) (node (node (lf 86321394720907) (lf 7852171315) (lf 6376087639) (lf 12214255651)) (node (lf 3691175943) (lf 103916399648923) (lf 132507057627309) (lf 138550948364346)) (node (lf 352291) (lf 1745091) (lf 576527280676700264) (lf 136354877866086)) (node (lf 7315234859) (lf 133605092925651) (lf 3350935) (lf 7315234859))) (node (node (lf 43433863536647) (lf 531455546046595094) (lf 827491) (lf 15436374118)) (node (lf 252219172996694036) (lf 35738221912093) (lf 1974385) (lf 737347)) (node (lf 56628540153895) (lf 1712329) (lf 8255266907) (lf 56628540153895)) (node (lf 97318524510375) (lf 65426780905495) (lf 95667175669776) (lf 97318524510375))))) (node (node (node (node (lf 1138823) (lf 35737416622121) (lf 14430134471) (lf 113259361976336)) (node (lf 113809185431687) (lf 100617327796375) (lf 531481937547378758) (lf 16241680498)) (node (lf 12416393365) (lf 139101174472891) (lf 16174948529) (lf 15436636262)) (node (lf 88859811120682653817520134) (lf 58829979639883) (lf 4722929499901061333084) (lf 88859811120682653817520134))) (node (node (lf 10134610055) (lf 106114751733905) (lf 16711852185) (lf 13087473688)) (node (lf 1812127763) (lf 106115288719541) (lf 136904835915945) (lf 136351119769646)) (node (lf 1286173) (lf 1581121) (lf 1099011914909499570) (lf 131955220676686)) (node (lf 12416589993) (lf 1695823) (lf 1007735) (lf 12416589993))) (node (node (lf 2885902347) (lf 133603213615283) (lf 51133398294557) (lf 13087506460)) (node (lf 86321931657363) (lf 9150449853405299277976) (lf 1941613) (lf 12482797626)) (node (lf 51678791516174) (lf 680003) (lf 8121147507) (lf 16241279066)) (node (lf 102815948431499) (lf 132505178579089) (lf 3277079) (lf 102815948431499))) (node (node (lf 112710479126669) (lf 12685090997) (lf 778319) (lf 548899)) (node (lf 100615582834823) (lf 103366643826842) (lf 1974507) (lf 12885639232)) (node (lf 1466531) (lf 1630279) (lf 16712114409) (lf 138554169589866)) (node (lf 12685025453) (lf 1089987672217763986) (lf 3162467) (lf 12685025453)))) (node (node (node (lf 1204363) (lf 62126769446957) (lf 118211594469526) (lf 128652524994576)) (node (lf 97316511015053) (lf 101167352037526) (lf 15638257891) (lf 100067235512366)) (node (lf 3959660571) (lf 139100906021037) (lf 67627817787443) (lf 16107724912)) (node (lf 100617059360903) (lf 1053954476615417994) (lf 139104664527069) (lf 100617059360903))) (node (node (lf 13356032135) (lf 8855234388183685070992) (lf 16711753881) (lf 10201374744)) (node (lf 5570453523) (lf 106115288719513) (lf 1117020816129196200) (lf 12214362166)) (node (lf 121508719730837) (lf 576496490458316832) (lf 68727597867061) (lf 14362034262)) (node (lf 15637881001) (lf 423381800648753166) (lf 8658067577) (lf 15637881001))) (node (node (lf 11476770955) (lf 133603213598867) (lf 14832803997) (lf 126454307012636)) (node (lf 954862087250813074) (lf 67624059232283) (lf 110016824881924623227781164) (lf 12482986042)) (node (lf 2214797329) (lf 1728707) (lf 7986896999) (lf 16107044965)) (node (lf 129205167022219) (lf 16174948497) (lf 3260709) (lf 129205167022219))) (node (node (lf 1171471) (lf 16443220149) (lf 63229100089443) (lf 13825064995)) (node (lf 118209782145159) (lf 35738222026805) (lf 1925351) (lf 133053792796736)) (node (lf 1417379) (lf 127008023109831) (lf 8389615731) (lf 136355683172466)) (node (lf 15906349229) (lf 1810645) (lf 3260781) (lf 15906349229)))) (node (node (node (lf 1597587) (lf 97318524526737) (lf 1761481) (lf 138548129792016)) (node (lf 114910844559501) (lf 66524279136309) (lf 15504007335) (lf 13087653934)) (node (lf 50031738707987) (lf 106115557073053) (lf 4501537041969656250418) (lf 16644595832)) (node (lf 8486285992611741450374) (lf 14832738507) (lf 139104597410012) (lf 8486285992611741450374))) (node (node (lf 84122371432583) (lf 63225878470707) (lf 51133398212635) (lf 133051108442136)) (node (lf 12013723795) (lf 136901614297241) (lf 549498535348551722) (lf 12214550582)) (node (lf 990895282651873428) (lf 106115490054320) (lf 139104664576213) (lf 131955757547606)) (node (lf 32438747504683) (lf 1712209) (lf 8658034753) (lf 32438747504683))) (node (node (lf 13624369291) (lf 8929061900174174208146) (lf 139103053717661) (lf 136349911810076)) (node (lf 5838675991) (lf 549472143847800858) (lf 139104127639725) (lf 131953878499386)) (node (lf 35736342732825) (lf 11953940565911115726914) (lf 7986798647) (lf 128658296356966)) (node (lf 8633913991695749628042) (lf 63228026216531) (lf 3309867) (lf 8633913991695749628042))) (node (node (lf 43433863553039) (lf 30239992635415) (lf 1053968771877191842) (lf 737315)) (node (lf 963870386017198214) (lf 68723570860077) (lf 1892527) (lf 13826023502)) (node (lf 98967590600866) (lf 8486430125394151096454) (lf 8255332459) (lf 98967590600866)) (node (lf 26391433527310) (lf 14832803989) (lf 83572547584016) (lf 26391433527310)))) (node (node (node (lf 2617434119) (lf 132504104607919) (lf 14430052505) (lf 100065759117336)) (node (lf 936845489248256140) (lf 66524279136297) (lf 66527500754985) (lf 126455514972206)) (node (lf 85772310036618) (lf 139100905906333) (lf 133605898215603) (lf 13825163342)) (node (lf 11879653543) (lf 14027432077) (lf 1139544861982818492) (lf 11879653543))) (node (node (lf 900812294652502150) (lf 102816619602099) (lf 4501428942933745877018) (lf 95667980976156)) (node (lf 14161436819) (lf 136902151184553) (lf 15906726059) (lf 133053121708086)) (node (lf 423355958903881742) (lf 12953518256) (lf 1135043461982863540) (lf 827482)) (node (lf 58827026554891) (lf 16174948559) (lf 3285391) (lf 58827026554891))) (node (node (lf 112709673787531) (lf 4094107701) (lf 6376087631) (lf 12215148598)) (node (lf 5838921751) (lf 103916399583387) (lf 139104127393965) (lf 12885450816)) (node (lf 417827) (lf 1679561) (lf 4722911483303528562744) (lf 138553901154406)) (node (lf 11879686315) (lf 118211795902611) (lf 3178821) (lf 11879686315))) (node (node (lf 5301985295) (lf 531454995955236886) (lf 860261) (lf 15704809578)) (node (lf 252219172996694024) (lf 68723839311901) (lf 62129722695729) (lf 1597530)) (node (lf 30239724199943) (lf 14027399305) (lf 8255266875) (lf 30239724199943)) (node (lf 11879702699) (lf 531476438915366982) (lf 100065222246416) (lf 11879702699))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1dd610682130d25 0x1dd42fe820b0c05 0x1dde1be83648eeb 0x7da243c549090d) (w 0x824199477980e6 0x1df60c0848c8ef7 0xb9a3bfc1150281 0x107c1b24781821a)) (q (w 0x12742a4855c883f 0x1d0408a86d28f07 0x1e1e0d0828a8f0b 0x9e23c4c5490b59) (w 0xe543bb478b8536 0x1e360c081f4872b 0xa2a3c7c20b0665 0x15fc367479181a6))) (q (q (w 0x152c39947938afa 0x155439d47958a92 0x50a3cbc7950eba 0x152c34d4799822a) (w 0x1564360479b8d4e 0x153435a479d8a96 0x1ae23cec79d0e76 0x1d723cfc5490a9a)) (q (w 0x1e7e3cf86c10aae 0x1e863ac818d0d79 0x623d1c1bd03ed 0xcb23d2c167049e) (w 0x9ac2a247a785e6 0x1eae10581f48f53 0x16bc29782f50b11 0x1eb624e85628a5f)))) (q (q (q (w 0x16623d7c26104a1 0xcba3d8c1e103ca 0x14c429247b385e6 0x1ede15c81768f6b) (w 0x1ee637d86750031 0x1b723ddc229067d 0x623dec6cf0ae6 0x47433cc6ff0cf2)) (q (w 0x623dfc6cf0236 0x623e0c68d0e36 0x62332c6e10cca 0xc8a331c6c90cc6) (w 0x1f0e19d833f03ce 0x11443e2c3bb08d5 0x1f1e215842506ca 0x1f26228844d06c9))) (q (q (w 0xc642ce81eb0679 0x1ede15e87b68f97 0x1cba20fc415083d 0x9f23e6c45f08c6) (w 0x3c09047cf8526 0x13e434941218246 0xeec1b241238dc6 0x1f34232871c8fa3)) (q (w 0x1cf42a587728f9b 0x15041ce85968fa7 0x153435947d586ca 0x197c00c47d78e56) (w 0x85419e465f8d62 0x1cea3edc3190fb3 0x1f7637286b50536 0x1b2436587c70db9))))) (q (q (q (q (w 0x1acc3e386c28fbf 0x1a343db47e18d62 0x5da3f1c303060e 0x1f9634686a9042a) (w 0x173c11e85bf0bb1 0x1f9410c86a88b7f 0x19d633a81768b9f 0x1edc0b2816705c9)) (q (w 0x1a3634681768f6f 0x1f96366854b0db5 0x1f9e20d842d0f39 0x17160b585c50ba1) (w 0xc0c19c81df05c9 0x1fa618382e68ba3 0xa423f5c05505c9 0x103a3f6c16302ce))) (q (q (w 0x1bba3f7c34b069e 0x1bc23f8c6f10a8e 0x1bba3f9c6ad0a9a 0xce23fac6e50aa2) (w 0x14c429147f7843e 0x16cc2d786f08ff3 0x1ff61eb843e8ff7 0x1db23ffc5b70e75)) (q (w 0x1f22400c72d077e 0x200e1df83c90dee 0x20162da85b90de1 0xd943e483c308d5) (w 0x201e37086f30dda 0xcf2404c39708d5 0x203618c880b8446 0x203e31d85b10c69)))) (q (q (q (w 0xde2408c4650d35 0x16043a143798696 0x16a3c9c7930daa 0x1a6202dc3970242) (w 0x1184397481388ce 0x15bc2d6481588ca 0x20662308748902f 0x196e32d86970031)) (q (w 0x1fb63f787ed0031 0x2c41fb812901a1 0x1bdc338801881a3 0x65e0b181968253) (w 0x19c62aa854f0e71 0x1b4c40dc10f0c9d 0xc0411f82e4903b 0x38c124828a903f))) (q (q (w 0x208e17f832e9043 0xbe4412c1bd05ad 0x5c40ba82c4904f 0x20ae11b82d49053) (w 0x1d02416c3710061 0x161a417c6b70302 0x99c19148318992 0x20d610281f69067)) (q (w 0x132425c4837867a 0x20ee17c82d69073 0x20f6130826705cd 0x19d241fc2f90b19) (w 0x6f40fd4841834e 0x16ee2f985ba9087 0x21160b580050b96 0x9fa0dcc1b9037e)))))) (q (q (q (q (q (w 0x13242c648478462 0x212e29585889093 0x9f2426c52d0a29 0x77c0ea484f8542) (w 0x214e3ee832e90a3 0xcba42ac23104f5 0xa6c31c485785da 0x11bc25d48598532)) (q (w 0x1b6c0de86a690b7 0x217e0c0827c90bb 0x11e2430c18103f5 0x6040fc447982d2) (w 0x2196178832e90c7 0x7da433c2ed0b35 0xfc42a04869841a 0x21b606a827a90d7))) (q (q (w 0xce2437c23704f5 0x89c04c4871855a 0x142628484e290e7 0x167243ac23104f1) (w 0xe0c051487787ea 0x21ee183859a90f3 0x82c35182090c21 0xa84378487d83e2)) (q (w 0xdb4208836490ff 0x1184373436d881e 0x1e1e3c381969103 0xd92441c49d0abd) (w 0xbc1da488587de 0x16a441d48878052 0x20ee1f883648b53 0x2226208841706c9)))) (q (q (q (w 0xd921b8c371081d 0x5c4163488b8852 0x223e1f58364911b 0xc822d4c1bd0b51) (w 0x604244432184c6 0x224e11b85149123 0x12d244ac29304f5 0xef43e8489788da)) (q (w 0x1f463c38290877b 0x186e313861b0031 0x226619f82670679 0x226e0b98175045e) (w 0xd5c00285bb0bbd 0x30c01a803306af 0x55407e80ff018a 0x944131833a8067))) (q (q (w 0x13cc23b40358f5e 0x8d442240c389ee 0x9bc2a240c58466 0x116a07fc59301fb) (w 0x622ddc307060a 0x69c162416d82da 0xd922efc33d0676 0x92c148489d8792)) (q (w 0xd7c1b18430913f 0xe3c1d888089143 0x8340fc43b189e2 0x11aa451c6091013) (w 0x92c1754395872a 0x229e156833a914b 0xcea454c30305d1 0x11aa455c33f03ce))))) (q (q (q (q (w 0xfc42cb48ad86fa 0xf0c2818365115f 0x1a64231869a8a07 0x1cbc089864a9163) (w 0x22d6225858c9167 0x22de2c9826f0649 0xdd201dc03b06c9 0xfd429048b986f6)) (q (w 0x22f62d0832e9177 0x22fe34780730bfd 0x143c2dfc5bf02d5 0x16043a2425d84ba) (w 0x23062be87448a1f 0x230e1cd83a30139 0x231623280d70281 0x11aa463c24b0a51))) (q (q (w 0x151c2d648c9878a 0x208e2d988229197 0x2336132851d0a81 0x1392467c5b7065d) (w 0x16e42d644e58742 0x15c426484b491a3 0x235608a844091a7 0xd5e1ec83d506ad)) (q (w 0xf56215842506c9 0x22721ecc4231115 0x444220488b8786 0x12ea44ec57d070e) (w 0x9bc17248d7870e 0x1d40a148d984ca 0x2376087814091b7 0x237e2fb814b0c31)))) (q (q (q (w 0x28c04f8023007d 0x238e1b7840e91c3 0xe242e185dd0bc1 0x92c2914389800a) (w 0x23962b9869c8bc3 0x512473c3690805 0x134435448e980ea 0x23ae2da85af0d46)) (q (w 0x502476c0df0805 0x73c45248ef81be 0x23ce0cf819691e3 0xa3a47ac10d1189) (w 0xcea47bc18b0566 0x15d42d648f9860a 0x1e0e3c186a291f7 0x1a8c243c49d090d))) (q (q (w 0xa842b148fd8d3e 0x240625e852091ff 0x16b2481c5730b59 0xfc4480490588be) (w 0x24262aa85ac920f 0x1a7a485c0df0289 0x12f429447838f06 0x24361b48698897b)) (q (w 0xa4c2af48fd91fa 0x24460d7833e921f 0x151420c89090d35 0x1aa42b985b104ca) (w 0x1a7c351890108be 0x135426984f10d32 0x134e483869706ca 0xa2c480c02b032d))))))) (q (q (q (q (q (q (w 0x134c25e49078512 0xa2c0b98900897b 0x12f434e44d38512 0xbcc16944bd89de) (w 0x244e1b483fe9203 0x24561e983ff0d35 0x13c448684f11162 0x12f420c869b0aaa)) (q (w 0x241434e490d8d3e 0x1a9c2a488e5122f 0x23ac27886990d52 0x16b2475c4d50d4e) (w 0x2434475491988c2 0xfa41b248eb8d3e 0x12f625e869711d6 0xa2a475c2ad0511))) (q (q (w 0x13bc25e490d8172 0x246e158828e897b 0x165a057c0af087d 0x45416c491d8a62) (w 0x248606a8140923f 0x16c435487c91239 0x242434f49238d2e 0x13c4458869b0ae6)) (q (w 0x12f435189230832 0x114448e49258d3a 0x1a5c1b289250d52 0x6942564925897a) (w 0x24a61db846a924f 0x151248cc5731231 0x24ae290852904ca 0x1a9c2a485b51231)))) (q (q (q (w 0x249434e869f0d46 0x24be0ab832e925b 0x12742a485b50ab9 0x165c499c52b1263) (w 0x12f449686a90f92 0x249435386970d3e 0x1d41d549258d46 0x24962738924925b)) (q (w 0x24941b1869707b1 0x23562c088d4926b 0x24de2c081130881 0x249249cc3f11249) (w 0x139c47e49258822 0x1484236869f09e2 0x24d435389250d36 0x11342cb48fd9272))) (q (q (w 0x11aa49ac537124b 0xc14173493987de 0x24f63e485969277 0x1a6247ec4ef11f9) (w 0x13c434f8549122e 0x1aa42d8869d0ae6 0x1a5c25e8519127a 0x146647e84e70d46)) (q (w 0x244a48bc5b10b59 0x106434d88b10aaa 0x23f41e985190d4e 0x146627886990d3e) (w 0x1a7422f891511f9 0x1a6434d83690aaa 0x233a458c69f09e2 0x1e0c3534915854a))))) (q (q (q (q (w 0x24124a0c419127f 0x1aa435385730a92 0x1a7c28e893d0832 0xcca482c6970d3a) (w 0x14ac4a049438532 0x12f445889050a46 0x13c434c84e711fa 0x16d435345198a32)) (q (w 0x1a8c28c88b19246 0x17f225ec4bd09ce 0xd4423c451980ea 0x11de0b4847688f3) (w 0x65212bc16704ad 0xd3c1f2419582c6 0x11ee0b4847a87cb 0x9521bac34b06e9))) (q (q (w 0xd3c1f3425582ce 0x7460b281d087cf 0x74a0eac16503a9 0xd341c641d382ca) (w 0xf8e1a783e2871b 0xdda12cc16704b1 0x59c12943778696 0x9460b3825084a7)) (q (w 0xe3a0ebc16503ad 0x59c3d7438f869a 0x21460b288508f5f 0x22e2061c1690185) (w 0xfd407f48b98696 0x14be2ba852e81ff 0x8f20e0c15d0381 0x57c11d423d82be)))) (q (q (q (w 0x120624084ce8477 0x61a1edc34707b5 0x56c0c2418782b6 0x11c60b08470830b) (w 0x1dfa0b0c16108e5 0x39c47b447388c2 0x1f8e3f187b6899f 0xe5201ac1670069)) (q (w 0x15d44134395869a 0x976241825c91ef 0x16a1c4c3450711 0x1fbc1b6405b88a6) (w 0x6e60ae81b886db 0x236a281c4690a05 0xd1c1ab48db88ce 0x23b62ac88ec86af))) (q (q (w 0x16b240bc5b3102d 0x1f340a248fd8ab2 0x248e0a78472920b 0x122e0c5c10009) (w 0x16f400245c38b86 0x16f62e5816a800b 0x179a0b5c5cd02d5 0x17cc2e945cb8be6)) (q (w 0x5ae2fa816a8b9b 0x17ba2e9c5f10bd1 0x17c400245e78be2 0x17062f285c0800b) (w 0x622e1c5dd0b85 0x5a400c416382c6 0x5960b2801882d3 0x620b3c1670031)))))) (q (q (q (q (q (w 0x19ac00c416f82de 0x179633e80188bbb 0x622f4c6870031 0x18f400c45ef8d06) (w 0x17ce34580188be3 0x622fac67f0031 0x2c0bb40198bf6 0x4600881768017)) (q (w 0x5da00ac01502ed 0xd2423841778cda 0x5861a4816088e3 0x582238c47d08e1) (w 0xd4423b416188fa 0x17ee1f688cc88fb 0x17720b4c35102d1 0xe7428443418682))) (q (q (w 0x177638385e48a13 0x17ba2f2c7130bd1 0x191c2f845e98e1e 0x17c638b85f28bdf) (w 0x622f9c70b0be9 0x16cc3d340198c0a 0x18f62a6878a8beb 0x23ba335c3070f6d)) (q (w 0xd341d8466d88ca 0x9760af825c8763 0x16a33ec46111a9 0xf24281405b8746) (w 0x19fe23288ec8a07 0x148225ec4ef0979 0x12f434b847707e2 0x1a1e2be85ac8d07)))) (q (q (q (w 0x1a0a345c4bd0d42 0x1a0e34b836507d2 0x59a3c5c2830f5d 0x23123d3c0110016) (w 0x152434547af822a 0x1a2e34f869d08c2 0x1a1a3dbc4610d39 0x44c31f48cd88c2)) (q (w 0x23562228453087e 0x1482345c68b0d4d 0x23b625e869708ee 0x100406c87d10d1d) (w 0x155400480b9017e 0x1a6c40883e50c3a 0x23b41e98419085a 0x1a0c1b1869f0d16))) (q (q (w 0x1a8c26c893c91db 0x1a5c2d785b50d52 0xf9405f852291df 0x23bc35384191283) (w 0x1a5c23b88ed0a42 0x23b625e868306c6 0x106434d88111211 0x1a8434e857d0d3e)) (q (w 0x74a345c68b097a 0x2e43e8481180aa 0x15408f48ef8012 0x7840e9490985ce) (w 0x2f44a2c2eb05ce 0xbcc1984947801e 0x252e08a82d49293 0x8c417683070d22))))) (q (q (q (q (w 0x114426c85290b3a 0x16d435486930d46 0x11dc35385af0b6e 0x1a842be86830d2e) (w 0x111444e494d897a 0x13ac34c84530c7e 0xf0c25e86a108d6 0x1aa42d886a30d06)) (q (w 0x25362d2894d0a62 0x4544a7c3870885 0x13ac18386990d22 0x1a8c22884d90b3a) (w 0x16dc2da86a90d26 0x16942be86a70b5e 0x251c20c83e492a3 0x17042ed494786c6))) (q (q (w 0x1a742be88d48bb7 0x1a4423583d30d42 0x16c435183c3128e 0x14744a885310d52) (w 0x1a2c2d2894d07a6 0x1a0c25e86a111da 0x22c435146838d3a 0x19b2345c39d0786)) (q (w 0xfac45d48d58222 0x148c1f685289177 0x1aa42d786a687db 0x9ea299c5370a66) (w 0x13d434c48ed81be 0x25363cd85ac928f 0x15f434b841107b2 0x1a5c1b286a10d3a)))) (q (q (q (w 0x234c3514951897a 0x35c46e49538d42 0x166c0f784e292ab 0x204a4acc92512af) (w 0x204e341895109ea 0x22d2236c46d11a5 0xc5c19e48b585f2 0x256e225889c92a3)) (q (w 0x1a8228cc5190755 0x13a4351495d913a 0x258605c83e492bf 0x23224b1c3b91259) (w 0x24a428c896588a6 0xe1c4ad863f08a6 0x251c25e88130d42 0x153448c45198d06))) (q (q (w 0x54005865a928f 0xf4c292465b8022 0x131c44b49678462 0x1a641c3892c92d3) (w 0xedc1e283bb0bfa 0x11ac40984bd0d42 0x204c28c86a908a2 0x17f608888c48a33)) (q (w 0x2312409c1491189 0x68c01e492d82a2 0x25b6183859c92d7 0x1a724b7c19f0511) (w 0xdcc20745198a32 0x14663db851886e7 0x1a8c4ac84e11161 0xd941f78533097a)))))))) (q (q (q (q (q (q (q (w 0x1a0c27485190d2e 0x13861df846a897b 0x1a0c1d088b112bd 0x1a2c2358519097a) (w 0x236a25ec519097a 0x15e43fe45198296 0x1a0e089843e8a67 0xc1409c80970679)) (q (w 0x1ff606b84008d17 0x1a94458c5791195 0x34c0a0495f897a 0x25ce188859a92e3) (w 0x1e424afc95f0d4d 0xa943d647918462 0x14ac28849758d3e 0x244e1eb891292ef))) (q (q (w 0x16b24bcc52d1261 0x15bc465497b8aee 0x25fe2bd85ac92fb 0x257e3db895f0d39) (w 0xe2209fc111027d 0x79c11743898726 0x24521c9c33f0676 0xc0c19e491585fe)) (q (w 0x108c4af49818446 0x260e06b814492bf 0x1a7c4c2c54f0b59 0x261e352857909ea) (w 0x255e29d89570b2d 0x10fa4c4c10d0cd9 0x23ba4c5c1110896 0x9bc2a048ef817e)))) (q (q (q (w 0x263e2bc843c931b 0xcea4aec4e712b9 0x2c40674991855e 0x26342ce49938272) (w 0x774240498d8b2e 0x10cc28841dd896a 0x115c22c83648867 0x1446458869c8903)) (q (w 0x22ba21ec3d30879 0x22c64c688af87de 0xa2a4cac22d0679 0xf7429049978552) (w 0x14e429149998a6e 0xdca4cec2431337 0x14b4418437381de 0x267e18382e89063))) (q (q (w 0x134e2a287a909a5 0xba24d0c26304a9 0x26960e789a3823a 0x20424d3c88b08d5) (w 0x25324d4c2e703be 0xba2472c6a911ca 0x269a4a6c3030392 0x25f435249ab8822)) (q (w 0x12f24bec6a70d52 0x2396472897d082e 0x144635385110d49 0x115431f844512b9) (w 0x144425e88ad0d3a 0x92c14448e591ca 0x25d64ba86a292bb 0xcec4bec2930ac5))))) (q (q (q (q (w 0x12744ba86930b76 0x10ac30e84ef0d3e 0x16042be86910d42 0xd841af86a70b5a) (w 0x144425e88ad0d3a 0x1e6a2ddc8e50d46 0x144425e85bb082e 0x16ee1c383aa8a23)) (q (w 0xce23cdc293065d 0x104c1b248e58562 0x109c1b24413883a 0xb0419f441d885e) (w 0xfbc1cd8776884f 0x25d608782d68eef 0x26b629e82ab0ad9 0x26be26b830f0b39))) (q (q (w 0xb9417480bb04a9 0x11e627784789363 0xa424c2c9850d49 0x9bc2a149b38492) (w 0x135c18f859c936b 0x257e1b0895e936f 0x244a4dcc4df0b39 0x1ff430e49bb8a9e)) (q (w 0x1a6c1eb8551085a 0x1a7435285110832 0x92c0e482e4937b 0x1374112850a937f) (w 0x13760f7859a844b 0x16624e0c24b05cd 0x250429049c389b6 0x271618183389283)))) (q (q (q (w 0x12f24e3c24b120d 0x14444de89c98852 0x26f60d584ac8a23 0x261e28889870d31) (w 0xd924e5c4d70b31 0x261c34e495792ae 0xcfc0d4803c930f 0xd9426a898c939b)) (q (w 0x127c0be8488939f 0x127e158833a82fb 0x25024e8c3971109 0x8a432d49d38a56) (w 0x275e131825093ab 0xf2447c397111d 0x13644c6403d8126 0x11c425d409386c6))) (q (q (w 0x14ac298893e93b3 0x276e1b184e2927f 0x16b24eec3d70801 0x35c4ee49df8f2e) (w 0x112c2c549e18aa2 0x13d44c2869e93c7 0x1a6427886a10ae2 0x26164e486a90a22)) (q (w 0x14b4418843312a5 0x1a7427586a308de 0x1a7c4c286a70a92 0x13c4350857109ea) (w 0x10ce35485110d32 0x257c20b89d30f05 0x1a5c27a847709d6 0x1a9c288869909e2)))))) (q (q (q (q (q (w 0x10cc35284bd130a 0x1e0e3e489ce8867 0x2502418c2310511 0x13c427a8477127e) (w 0x144434c8697082e 0x261c25e843312be 0x10ce288869909d6 0x1f22288c9130d49)) (q (w 0x24fe23589138852 0x166a4a9c9bb0d3d 0x144434d495f8a72 0x168c2148419097a) (w 0x13a434f85af0d4e 0x144621985b10d46 0x1a6c30e89e10d49 0x10a420c842d097a))) (q (q (w 0xe1c1eb898e8d3f 0x142c11189d4930b 0x1a944a085390b1e 0x105c1c0869b130a) (w 0x11ac222844d0f92 0x13a427386a108ee 0x16dc2da86930d46 0x1aa434b869f0d4e)) (q (w 0x1a7434c84330a22 0x1a9c211888a88ef 0x1a5c2d885af0d46 0x13bc4a945118866) (w 0x253c350469f8d4a 0x1a4431f81130d3e 0x16741eb83070636 0xf6420c839d0d36)))) (q (q (q (w 0x16d42dc86a70d26 0x140c25e86a30d4a 0x168434b837d0eee 0x11dc28886a90866) (w 0x1a8a23bc69d0d32 0x11dc2d8851189d6 0x1f1231fc4330d52 0x1a4621483d90f92)) (q (w 0x18fe31f84770d2e 0x1a9c23b85b50a21 0xf62219c4330c7e 0x7ac2cc44778776) (w 0x150e1f885428a23 0x9bc2b6463f8ada 0x1a66083813a8d27 0x1a7e01580b902c5))) (q (q (w 0x1aea350c5730d6d 0x72c17446a98afa 0x254e15286c08f8b 0x1aaa4c2c2ff0d85) (w 0x15c442449878aea 0x263e10583309093 0x2726229844f06c9 0xa8e17782a3065d)) (q (w 0x197a177c54f12fd 0x19024e7c0150022 0x26162298451130a 0x14824e7c00b139d) (w 0xf924e9c3f107d2 0xfa44b049d587d2 0x279612382e492c3 0xcfa4f3c3c108d5))))) (q (q (q (q (w 0x27ae11389e9857a 0xc4c4f6c2b90675 0x2546110895093df 0xf524f8c24f05cd) (w 0x46c09b49f392ca 0x27de189833a93eb 0x27e618b8313139d 0x4ea064c0c913e9)) (q (w 0x2382058c1390162 0x6c605181b1070a 0x27d612385350a45 0x27ee1818301139d) (w 0x27f617480bb05c9 0x1aea4eec55113b9 0x44c47b49ff89de 0x280e1c384409403))) (q (q (w 0x281615c82bd139d 0x281e08884610285 0x7e225bc1bd096d 0x6f425d4a0982f2) (w 0x282e14c827a8977 0x942506c0b702cd 0x283e294852104ca 0xdde207837b06ed)) (q (w 0x282a0edc1db1089 0x6441474a0b8b56 0x284e1f483709423 0x285611781a70675) (w 0x250a50bc20d0c01 0x8140fa4a198416 0x287611189c49437 0xb4a50fc07703f1)))) (q (q (q (w 0x82c0fb4a21837a 0xb4c0bc88309447 0xbd4169483183ea 0x36442742338466) (w 0x213e104833085eb 0x249629889251281 0x233a1bcc37b06f1 0x11bc2894a2585e2)) (q (w 0x131416d82508a27 0x165c2cc839704c6 0x104c4a04a2789aa 0x148405f8a27069e) (w 0x289e4e985310a46 0x181a514c5b111f5 0x2502515c07f00e6 0x512516c9d30832))) (q (q (w 0x16e44c74a2f80fe 0x37c2ac84009463 0x28d606c827e9467 0x1b2c51bc10f0c91) (w 0x1b5c08786529473 0x28f62dc876c9477 0x1b8a480c5751201 0x8743774a3f80fe)) (q (w 0x2c2f24a418c26 0x8540054a438022 0x8543d34a458432 0x2c3314a478432) (w 0x2c33c4a498022 0x545244a4b8022 0x14561eb85149493 0x1502526c3b90b75))))))) (q (q (q (q (q (q (w 0x5821fac59907ea 0x543324a4f8b96 0x1ea2528c00b0022 0x1b92529c52307da) (w 0xb9252ac6e906d2 0xfd44d74a5784ce 0x26c21fac30f09ae 0xfac1f24a59861e)) (q (w 0x150252ec52514b7 0x13b4271487790ee 0x166c2cc81d30742 0x98452b4a5f8f62) (w 0x69c0d0820294af 0x14fe43b853e94c3 0xdda43bc0c30a45 0xe7c09d4a6389ee))) (q (q (w 0xdda532c45308d6 0xf4c4a74a6787c2 0x29a60c78290929f 0x29ae15d82bf0015) (w 0xb9a1efc3df06c9 0x11f2536c83d04aa 0x29c62738a6f89d2 0x1aca539c5310b31)) (q (w 0xe7c0364a7586d2 0x15b253bc0990142 0xc0419d49b5936a 0x29ee1d084e294f3) (w 0x295c2cd8599039a 0xc2c1724a7d84d6 0x2a0610c817694ff 0x116a541c3870971)))) (q (q (q (w 0x22b4542c35f06c2 0x2a2615f833e950f 0x2a2e4f880bd0a49 0x29ee2cc8a7b0b35) (w 0x29f61808a7d0675 0x2a361e283cb06c9 0x249e2b68381124d 0xc1c19c4a8f8a86)) (q (w 0x2a4e3e4859c9523 0x1a0a54ac45f0b75 0x13a425746838b02 0xafc5484a978a16) (w 0x2a6e1eb85169533 0x15b254eca2b03ed 0xf341b24a9f857e 0x2a8618e859a879b))) (q (q (w 0x12c2551c41313a9 0x2a962b581af0702 0xa22553c2b11389 0x13d42564aa98562) (w 0xab419f4aab89d6 0x95a557c219155b 0x2ac6132851d017e 0x1ee2559c3870ecd)) (q (w 0xc6419c4ab58fda 0x2dc12b4ab7842a 0x167a55cc28f0512 0x167e1b1844d09c6) (w 0x28aa55dc35f07a9 0x248255ec3bf079e 0xb0419d49218292 0x4400a85f2957f))))) (q (q (q (q (w 0x29ae15f82bb14d6 0x2b061148223139d 0x2b0e08781490285 0x2b1623584110779) (w 0xb52563c10f11ed 0x2b2e17c8ac9821e 0x11ea566c07f0d65 0xd44061447b86a2)) (q (w 0x14260f585088187 0x258234fc34f0d3d 0xabc50244098812 0xd361a689d092c3) (w 0x2522447c34f111d 0xf1c11249498b66 0x32618480c8844b 0x8ca3d3c0150f4d))) (q (q (w 0x16c442442338aea 0x27462328a329093 0x29a24eec45d13b9 0x117c44e4a0581de) (w 0x262e230898a913b 0x1e624adc45f12b5 0x117c4dd4a3388c2 0x5f62a6817c9377)) (q (w 0x242a2fec1490bf9 0xd3c551490b88ca 0xfd60ba83f494d3 0x107a25bc57f096d) (w 0x11742994aa3801a 0x14ce2ba88b488bb 0x232a45ac17514f9 0x16c42c34a7d8b5e)))) (q (q (q (w 0x258e23389628b0f 0x162a3fec4650ff9 0x11844f04acf8b66 0x1196232898293c3) (w 0x16b24c1c4670b59 0x2407b4ad18b5e 0x5dc3d340f581ea 0x1e9e2b9898a81ef)) (q (w 0x2a2a4c5c4f914c5 0x16e450c4a63849e 0x29f62b78a7c9433 0x1ff2343c45f0d0d) (w 0x15c448b47fd8a96 0x25ee2a7897a922f 0x1e3a4a3c5af128d 0x7942714a8b8b72))) (q (q (w 0xc1c180854489c7 0xe3e02b838e95a7 0x2b561f685450a45 0x208a567c2ff159d) (w 0xc5419c4ad78526 0xa9c19c4ad9854e 0x4c00b866495b7 0x2b7e2f6816095bb)) (q (w 0x65a570c2630515 0x1d7a12bc2570012 0x249a571c72d06d2 0x2f42944ae58322) (w 0x29440e2816e95cf 0x71656e8243049a 0x2b76008817702c5 0x1482574cae5051d)))))) (q (q (q (q (q (w 0xd3423549339266 0x1d7c24e8772869b 0x2bb624b852295d7 0x15b2577c19f1571) (w 0x542ee4af18946 0x86410a8a450022 0x4400a85f0948b 0xa9c1588af38016)) (q (w 0x47a57ac1a7042a 0x88c5534af7816a 0x2be605a82e6954f 0x5d440f881105cd) (w 0x8a44384afb8602 0x2bf6075828a90e3 0x11f257fc24b14a5 0x270a580cad5031a))) (q (q (w 0x2222581c4db0a7e 0x112c22e4b0588a6 0x67c4ae445d8222 0xa041724b07938e) (w 0x47a585c2031613 0x540b44b0d8012 0x3da587c00b0022 0x540b14b11847e)) (q (w 0x2c560bb80111627 0x1ca24e2c2151389 0x1da258bc6130772 0x1d8258cc76d0a5a) (w 0x1d14393865312b6 0x112c3a44b1b8eda 0x7f419c4b1d8cae 0x207e180881f163f)))) (q (q (q (w 0x2c8615f82190671 0x27f41748057023d 0x2c9622588489647 0x2c42593c2ff1091) (w 0x2ca617582e9061a 0xb9223cc4790989 0x46c1714b2b8496 0xac1454b2d860a)) (q (w 0xa2a597c24b12ba 0x2cc6015818b1622 0x1662599c26b0a45 0xdec4424b358a7e) (w 0xfd21bdc40f0fde 0xfd618181c91656 0x1502442c455023d 0x276e53d8b3513b6))) (q (q (w 0x10b40794b3784d6 0x2d41754b398832 0xb8c05a828a9677 0x7ac59a40b58492) (w 0x3b414542e393b6 0xa3c0c68b10967b 0x12a431f4b3f8516 0xafc253863e9683)) (q (w 0x2a7c15d8b0e9687 0xad45874a9f8ada 0xc2c1734b458556 0x2d26230862c968f) (w 0x2c00880150c35 0xff61fe81449697 0x54008800b0be5 0x2d3e03a8a32969b))))) (q (q (q (q (w 0x5925a8c1c313f9 0x2b525a9c0150016 0x2d5615882ad161e 0x54008800b0251) (w 0x1c8c0c086b296af 0x2d6e087864c96b3 0x2d325aec1431466 0x13b4273865b1442)) (q (w 0x292417682370af6 0x3dc3fc8a43060e 0xc5418c8015161e 0xa244e7465b8676) (w 0x5400581630cb6 0xc640bb801101ee 0x7e232dc33b062a 0x14c42b64b5f80e6))) (q (q (w 0x15fc0de84b896c3 0x2d962bf82d696c7 0x18c2415c57b1055 0x4545ad4b67918a) (w 0x2da61148a8896b7 0x11a42cb465b8cb6 0x2dac29d888a96d7 0xcd40bb856b0a16)) (q (w 0x196c15f82bb0632 0x14ec2b485988a77 0x5dc1ec453b8cb6 0xaec29d84db09b2) (w 0x19f229dc65b057e 0xc1c172465b870e 0x2dae27684328cfb 0x1b525b6c0770e51)))) (q (q (q (w 0x18aa5b7c57b0aee 0x1aea5b8c0df01aa 0x1aa5b9c6ab037a 0x1ae09d8137009a) (w 0x1b325bac1110c85 0x1ad25bbc62101ae 0x2de65b8861f01ae 0x2dee35d85bb0d65)) (q (w 0x17725bec0110031 0x2dfe00880150016 0xcea5c0c7b70865 0x545214b83862a) (w 0x2e1603988629487 0x2e1e3218073140d 0x2e2636081810eb9 0xeba5c5c1bd0ef1))) (q (q (w 0x1fc1d74b8d88ce 0x37c13e4b8f86d2 0x248608789209723 0x266a5c9c20b0659) (w 0xda45c64b95848e 0x2e660c082f4972f 0xcba018c3670061 0x2e7614c8b9b82a2)) (q (w 0x2e7e053823504fd 0x39607280e902c9 0x224a074c07f03f1 0x156439c489387ae) (w 0x1dd43764ba18aa6 0x6043ab477590fa 0x21f60fc87a30d76 0x17d63b385f50dd5))))))))) (q (q (q (q (q (q (q (q (w 0x2e8e2dc85b70ed5 0x192c22986fb07a9 0x5443184ba58836 0x2ea610e833c974f) (w 0xd441a7835d1255 0xc0c0e38b2a9757 0x2ebe1f88430975b 0x2ec606184c303a5)) (q (w 0xeb25d9c2210679 0x5d44464bb586d2 0x2ede2c08440911b 0x50a5dccb790281) (w 0x61a5ddc11500e6 0x61e0fa81f7003a 0x171614f82970b89 0x61e2de85cd030d))) (q (q (w 0x17364ae82930659 0x1cba5dec1150e5d 0x16cc1974bbf8ae6 0x2e743154bc185e6) (w 0x23ea5e1c6b5173b 0x1cd25e2c8150b66 0x252c3974bc789e6 0x1ccc2ab8bc49793)) (q (w 0x192a5e2c6e50d6a 0x2f125e5c60913e6 0x2f2a5e2c6cd09ee 0x18ac37d8153029a) (w 0xfb41f24bcb82a2 0x253c39a4bcd8a52 0x1c7406184f30a52 0x253e08a857509f2)))) (q (q (q (w 0x253a5e7c3170ce9 0x19d24a7c72f102a 0xcfc18b8bd1857a 0x1b325e9c9ef067a) (w 0x2a245e7494f929e 0x192a5eac33d1132 0x2f5e2ba8bd31592 0x19d25ecc5751791)) (q (w 0x2f4c4f78219042a 0x2f6417c864b1772 0x8dc3978815022a 0x5e41014bd38d6a) (w 0x2f4c39c4bd980de 0xc4c5e74bd38d9a 0x2f144a78bd2979f 0x18ac4f7864a929f))) (q (q (w 0x182433a814f0296 0x2f4e10c821d042a 0x2b525edcb7910dd 0x22645eec5830186) (w 0x253c5e28bd3084e 0x192c5ea8bdc97bf 0x22645ef862b0292 0x2f564a78bc517a6)) (q (w 0xcf41768bd70d99 0x1ce45d0823717b6 0x2f4c19f829317aa 0x2f1436686b5129e) (w 0x2c9617c8b24929f 0x2b2a5eac3bb07a9 0x1e742d64bd78aea 0x854130867497b7))))) (q (q (q (q (w 0x2f7619e833b0432 0x15d45ee82ed1791 0x2f144a782310d9a 0xc7418f8674929f) (w 0x1cf448e8852978b 0x2f7637285b9129e 0x21da5efc5810e5d 0xbb437d8bdd0b22)) (q (w 0x13b439b894f0e7a 0x2f742c9887697bb 0x2f764a7873d0df6 0x1f7427b88830e65) (w 0x14ac298873b0f3a 0x16e44a7873d0b36 0x2f6a441c6e50e6e 0x2f8637285b914e6))) (q (q (w 0x16045f0858f10ed 0x1cdc441872f102a 0x1b3437d8bdd09da 0x11f2441c94f0e7a) (w 0x16e41994bdd89aa 0x15ec5d085ac97c3 0x1f1c3e64be38e72 0x15ec5e44be58df6)) (q (w 0x2f8c35a4be7846e 0x1ad45f3873897c7 0x13dc3994be78d9a 0x13b439b4be988de) (w 0x1b945f185b917d7 0x253c39e8be50d9a 0x7942ce4be39106 0x8dc2bd8ac897cb)))) (q (q (q (w 0x1b9417886b50e72 0x214e42986e49593 0x107429084a717b9 0x94416180bf16c2) (w 0x24742cd831d178a 0x1bec5f388530a62 0x10764a78be30e7a 0x24742cd81ef0641)) (q (w 0x192c56488530a62 0x253c5f1873d083a 0x10b439d43218d9a 0xc8637283210b6e) (w 0x107605d80b3026d 0x1074507425984b2 0x10762cd851b1562 0xbb4178864b04b2))) (q (q (w 0x1cf43668be30642 0x1ce212cc6e5129e 0x1b3411882371106 0x168c13d43218d6a) (w 0x1ad45bc82991786 0x2e8443748538c56 0x10744414ac98e72 0xbc432582ed0e7a)) (q (w 0xc8412c86e510a6 0xa6456486cd129e 0x1b3412c862b16f2 0x252a12cc6e50d6a) (w 0x192a20ec72f0b02 0x1074178885388aa 0x1b3419082590dca 0x1b945e5894f0e7a)))))) (q (q (q (q (q (w 0xc8621189a684b3 0x25c20ec3f30275 0x2a3204bc46b151a 0x166a441c46b084a) (w 0x1f342d6494b8a62 0x2f0e135833a9593 0x2f1618a859b062a 0x19d25eec2930675)) (q (w 0x2f1610a8219178a 0x115445989ed1771 0xc545e98bc5102a 0x1b3410a82190cea) (w 0x2ee612c894f0e7a 0xc6c32589210d99 0xc6433a89e90c56 0x2ee44a7873d062a))) (q (q (w 0x1f324a7c6b504b2 0x2ee419e894f09f2 0xaec19d425984b2 0x2ee618c8674929f) (w 0x1cda5e2c20b1291 0xe1c5b14bd389d2 0xb525f1c4c916c7 0x142a5cfc235173e)) (q (w 0x2de413e41b18362 0x2fb60bd827897cf 0x2fb25f7c23705a5 0x15d45ed4bed853e) (w 0x7ec13b814697b7 0x2fc6277873284ef 0x16bc5ed4bf38aae 0x2054366873d0e76)))) (q (q (q (w 0x2fd6111867497b7 0xf6213bc2770d69 0x2fe63048bf792ca 0xbe4325827700e6) (w 0x15d437d82d905ae 0x31213bc815177a 0x6dc0dd817f02f6 0x2ff6273873697f7)) (q (w 0x1cd42ba85ad0b62 0x1cf45ed8277037a 0x2ffe12c869b0d9a 0x2ffa5f9cbf30d69) (w 0x6f439a8bf3102a 0x1cf434d8bdb04ee 0x19d213bc6cd04b2 0x2b7c0be4bdb929e))) (q (q (w 0x170e11a80c50b86 0x11ac56fc45307b1 0x2ffe03f81fa97e7 0x289a600c1190e5d) (w 0x60431e4c0388ea 0xce418d88b2980b 0x81409e827d0526 0xb5c459c1f503f6)) (q (w 0x12745fe4c078302 0x86010848b1813 0x17b40b08c090911 0x170c010827d0b8a) (w 0x1cd460381bb036e 0x60433987310df2 0x6f44598b648917 0xa5c01088448b87))))) (q (q (q (q (w 0x9e413f81bb036e 0x1cc437c82d317da 0x122a010c1810ce6 0x170c39a8021046e) (w 0x2ee2010c181173e 0x132c5e94297862a 0x3142f58471096e 0xb5c39a8c010b82)) (q (w 0x1be411a8bfb09de 0x1ccc28686730e62 0x2a7a11ac17b02fe 0x22ec4ab448b894e) (w 0x9421b0c36106c6 0x14dc2cd4251817e 0x170e1058bfc8997 0x16dc2e2c8150b59))) (q (q (w 0x17b63ce873b0dca 0x7ec16b813d04f9 0x1ad40108bf0908b 0x6f442240218e6a) (w 0x8dc11a8738908b 0x1ad401088450302 0x1f343e38b788043 0x21165f386b4846b)) (q (w 0x27b419e82bd17e9 0x1e7442248b38676 0x1cca422c2ed1166 0x1cdc422818109d2) (w 0x1cec01085c50b6a 0xcfa010c6b50f3a 0x51a2e2c2931436 0xb44062807d0f9a)))) (q (q (q (w 0x1be42e281bb036e 0x9cc14f86730e62 0x18ac3e3871d04ea 0x1b3401086fb0542) (w 0x9dc12c869b0d6a 0x8d2010c5ed0e76 0x1ad413d85ad0df6 0x1ad45bc827a80fb)) (q (w 0x1f42da87371166 0xbb45ee8bc905da 0x1cec13b86cd1792 0x8601085ed0f3a) (w 0xb640de84e70e69 0x1ad42168b9c80fb 0xbc4429894a846b 0x50211ac23505da))) (q (q (w 0x10b43158b7902a2 0x1b945de82350b4a 0x1bec3e38ac8846b 0x2de450585ac84e7) (w 0x1ad411b82730c56 0x1cdc5de807c84e7 0x1ad411b82730b72 0x1b3411a87391742)) (q (w 0x9dc12c869b0d6a 0xf6203ec6e50042 0xa5c33a8a7309be 0x8d637d82bb057e) (w 0xa5c253847d1281 0x114449e894b09aa 0x2d841ec84290846 0x9dc37d8531046a))))))) (q (q (q (q (q (q (w 0x1ad211ac07d0042 0x21ba12ccbbd1056 0xbb455f8b7917ba 0x126212cc6b504b2) (w 0x20aa139c4ef08f6 0x2e8412c427585da 0x8403e82350e72 0x1b345ef86b50d9a)) (q (w 0x1f65e287368043 0xf3211ac387176d 0x90c4834259878e 0xa7e5e2869a84ef) (w 0xb464938265151d 0xf1e13582670b31 0x1ce21e6c6710b59 0xe044de45c58a8e))) (q (q (w 0xe0425645ed96c2 0xd844a047cd935a 0x20ae03f87a286c3 0x211613182670511) (w 0x1c74429c07f1465 0x1bec5dd8bf890df 0x134426a83d09167 0x1f1c23588ad13e6)) (q (w 0x192c31584550b3a 0xccc17682f1054a 0x170c2db86fb0662 0x1bec26c83d88b87) (w 0x249653789249177 0x249249ec7971591 0x1bec1b0492589ce 0x1f1c31543618a62)))) (q (q (q (w 0x26b637d878f054a 0x13e4275807d0d35 0x26f6274893c80fb 0x1b3403e85b30aea) (w 0x13dc4c7869a9417 0x24f436682f30b66 0x15d403e8a0b0e6e 0x1cf437286cd0b66)) (q (w 0x6f408a8b6480fb 0x13b4273869b0e6a 0x84c5fc4a0b85e6 0x1324299864b1292) (w 0x16cc37d84f30e6a 0x1cdc14f8a0b0e6e 0x1b3439e872f1416 0x26f203ec07d0dca))) (q (q (w 0x1b34397858109d6 0x24f214fc73b0b6e 0x1cbc2c084f709f2 0x26f639d85b7127b) (w 0x26b22e1c5c30e75 0x2d8a4d6c73b0b6e 0x192c22a859d098e 0x1c744c782ed05e2)) (q (w 0x1a6c2e18735135a 0x16dc14f8737137a 0x1cbc03e86e50e76 0x16e41e6429f8d9a) (w 0x13cc39b83610e66 0x160427680c309ee 0x216c39c43cd8e5e 0x1cd44928387037a))))) (q (q (q (q (w 0x139c45d871d0e66 0x160403e84eb09d2 0x1f222e1c6cd0e5e 0x16e419843cb8796) (w 0xbc4459864a9177 0x1a6c2e187371176 0x1b94366829f079a 0x1b3214fc72f00fa)) (q (w 0x1b9439d85b7127a 0x1cdc27489de879b 0x16dc1e6869b0416 0x1cbc2c086e50e76) (w 0x12221e6c29f0d9a 0x140427f83ab17b2 0x2fa442d81b5096a 0x1cd439c8671070e))) (q (q (w 0x1cdc1b087330e3a 0x30c27b84f909e6 0xd86102872f09da 0x82c39b84eb10dd) (w 0xa7c1e683610d36 0x1b94366872f0b02 0x2fca03ec81500fa 0x1b9214fc44f1116)) (q (w 0x1f603e83619796 0xab45e78bb30ce9 0xf36010807d054e 0xcec19f8227179d) (w 0x241a1e6c07d079a 0x12d615884a3043e 0xab433a82971765 0x13fe010807d054e)))) (q (q (q (w 0xcec19f8227052d 0x1d0a14bc07d09fe 0x1d1a27fc5710ae6 0x15443b745018ade) (w 0x176c11e45c38a96 0x216e0e589a28bb7 0xc92437c0d313b9 0x22ce17382eb03c2)) (q (w 0x22ee1a183470809 0x2b60af80ad0bb5 0x14022edc0730c15 0x15bc3b145018ae6) (w 0xbfc32449258ae2 0x268e1b4877c927b 0x8c44d6c55911d9 0x1dc42bc874a937b))) (q (q (w 0x176e2ed890a9417 0x235448580730bf1 0x281c35b45db8bb6 0x14045054a1b917e) (w 0x282e2b886c28a03 0x29be2ac85550d71 0x254e42c89530c3d 0x216642c887f0c45)) (q (w 0x21fe0bb801116a5 0x47a547c5311281 0x1d8a54fc0150022 0x23b2564c5790afa) (w 0xa6c3c748ed8536 0x1c7c2be87248f1f 0x2d8e0b1828896a7 0x2e7637180770c05)))))) (q (q (q (q (q (w 0x1db25cfc07f140d 0x47a5dbc65305fe 0x4443a24bb980a2 0x21fc1754bbd8ca6) (w 0xa6c4114bc981ee 0x2f4e3438650979f 0x2f6617489fd023d 0x5140698a09051d)) (q (w 0x2f725efc07f17bb 0x15d43a54bdd80e6 0x2fa60c68ab897cf 0x15725f6c7930b59) (w 0xa3a23fc48308fe 0xccc241c1790526 0x153432b4bf183f2 0x28cc3734bf58c82))) (q (q (w 0x2f325fcc6c5147e 0x15dc3a34bfd82d2 0x241a564cac90e86 0x14042d64c019622) (w 0x2c360038b0c980f 0x2df6005801516f9 0x302632b82ff0ee5 0x2e2a605c0670269)) (q (w 0x59c5b14c0d8412 0x18045c386ce82cf 0x2e1e2c08be696c7 0x1d925f3c1150e91) (w 0x151c394485d90ba 0x304618789be981f 0x304e154824315f9 0x23b23c7c5b70f1d)))) (q (q (q (w 0x262417348ed8a96 0x20c60de88309313 0x281a3c8c79105a9 0xe40854c15829a) (w 0x170c2e2873a8073 0x161e26485868b87 0x17163b685710ec1 0x13fc3a5857d0ecd)) (q (w 0x305e460876089ff 0x268a354c6a90d6d 0x91c17349a38ab2 0x4c00b85dc9833) (w 0x1db42b987449837 0x1c942648726983b 0x240e4818744983f 0x29bc39985570d69))) (q (q (w 0x2c00a85ee9843 0x15443ad4c238022 0x17a2338c6710e66 0x3096008800b002a) (w 0x268a08cc1190b81 0x12a45b049a388de 0x45e08b8118984f 0x16b208cc57d0dcd)) (q (w 0x14d42b64c298fe6 0x30b62bc86e69857 0x247a617c51b0ad9 0x11bc54d491f837a) (w 0x30c60ef887e9537 0x30ce2a9854f0d71 0x2d32421c1811085 0x1d8a61aca490afe))))) (q (q (q (q (w 0x2dbe5b786d90afe 0x30de39c85770e69 0x2c0a61cca2b03f1 0x1fc3924c3b8632) (w 0x30fe2bb8766987b 0x258a433c86705ad 0x545e64c41870e 0x2eec3074c4381ee)) (q (w 0x1e7c2d64bbb8daa 0xc6418a8b0e988b 0x1d242a686b6988f 0x312e08681469893) (w 0x313618c83151869 0x313e0ba831514f5 0x31463b2857d0e91 0x314e3ab857d0e81))) (q (q (w 0x148a62ac0f71799 0x28043a44c5784de 0x1b6c3b287730cae 0x316e2ba86d498b3) (w 0x31762bf85710db9 0x317e36b81bd0ec1 0x3186361854d0ee5 0x318e0b98175045d)) (q (w 0x1b5a632c07f0d95 0x8343034a17942e 0x8143d14c678e4e 0x190c50386ce98d3) (w 0x1ef65c387bc98d7 0x2e1e2bd85750ee1 0x2e1c36e856f0db1 0x31b62b9860a970f)))) (q (q (q (w 0x185a637c5730e81 0x2efc39e4c6d98da 0x31c62a5872a977f 0x834300810f0bf1) (w 0x2eec3a14a3b9476 0x1a8635086c29777 0x281a639c3031765 0x1b6263ac0730296)) (q (w 0x1d1a63bc5790b02 0x31de63b86cf0af6 0x31e631685810c41 0x31ee35e854d0ed5) (w 0x31f630f85570c61 0x31fe31685790c6d 0x320635b85810d55 0x88411382a715e5))) (q (q (w 0x3152641c33d0676 0x292a62ac015161e 0x28e40a04a4b802a 0x321e1b48758990b) (w 0x16b2644c07f08c9 0x15f45014c8b8b86 0x323642987449407 0x2c44647c87f0cf9)) (q (w 0x18a451c88c49923 0x8841168c249473 0x32562a586749927 0x67c0d5895d0c7d) (w 0x1cb264bc2ad02e6 0x1eea64cc659173e 0x31c438e47bb855a 0x1cbc2aa874098e3)))))))) (q (q (q (q (q (q (q (w 0x1d242a5872e9937 0x195c2a5864a993b 0x192c5008734993f 0x1f4c3f28c590a96) (w 0x29f452147d3993a 0x1cdc2a5876a9403 0x32764228ab898b3 0x4cc09c83f7019d)) (q (w 0x3286110833687ef 0x119262dcc5d18b5 0x11cc38f4ca380e6 0xc6c19d4ca58d96) (w 0x32a607b87f8994f 0x32ae5b083811555 0x3292656c4f50f2d 0x28bc6424ca5945e))) (q (q (w 0x1d842bf86d6990b 0x30ee0ba8c3a995f 0x13a44e38a7115fd 0x32c618189be938f) (w 0x1dc2659c027113d 0x1d9a492c925187e 0xdda61fcc5d18b6 0xbe147840f005e)) (q (w 0x1e8a617c48f185d 0x31760398c5b841a 0x2d5265ac5490d0d 0x328265bc2a701ee) (w 0xc4c56e4cb9862e 0x1b6a56eccb90676 0x180265cc6d30a92 0x504039860b022a)))) (q (q (q (w 0x2c044754cbb828a 0xa9c5aa4b0182e6 0x2bfc24b847c96ab 0x92c145889f0562) (w 0x3b40778168997b 0x330620488c6997f 0x28063468a0115e5 0x330e2a385490eb5)) (q (w 0x1dba662c9511401 0x151c30a4cc78a9e 0x2f5c32b4cc98c26 0x1da25ebc6db0ee6) (w 0x1d9a665c76d14fa 0x2fa2666c6dd037a 0x2a9c6004be982e6 0x331c3ae4c018562))) (q (q (w 0x8fc57d4cc39986 0x331e552849895f7 0x16b2665cccb0ed5 0x24942d64ccf9986) (w 0xab40b98b4099a3 0x33562a3876a99a7 0x303c3954cd78ed2 0x33662a78758981f)) (q (w 0x2c3e84cdb8ed2 0x2c5894cdd81ee 0x1482589c01102ee 0x144453d4cdf8812) (w 0x337e2988cde8a23 0x1c7a4e5c3191395 0x1b5a670c6cb0b02 0x14c4493450f8a1e))))) (q (q (q (q (w 0x241c0cf833899c7 0x102c6634ce58512 0x135c29f89ca998f 0x2cbc0b2453f8632) (w 0x21fc1a788ef055a 0x32c4261899d118e 0x92c173805509f6 0xcf2673c3071656)) (q (w 0x33a61838b2b03be 0x33ae00a81631551 0x22e247bc8f70bf1 0x8ba45cc02d0816) (w 0x2e1c2d64ced83d6 0x182c62e86ce99df 0x33ce2ba878899e3 0xc8a577caef067d))) (q (q (w 0xcfc455822704ee 0x95c55c42778676 0x2c642894257920e 0x3da67ac7690ec2) (w 0x2bf4609828f031a 0x11cc3264cf781d6 0x125c56a4cf991ba 0x13bc125895d15f6)) (q (w 0x71c08e88a899f7 0x32861818ca099fb 0x1cda67fc8490e89 0x16b2680c7590aaa) (w 0x125c5294d03987e 0x15243b24d058522 0x2eac0b78cb69a0f 0xfa684c2ad0562)))) (q (q (q (w 0xfe04c809f06fe 0x1caa1bfc3171015 0x184a405c61500ee 0xe5c1c74b6d96da) (w 0xe5e0f88774871f 0x2ed23bac2271925 0xc1c6264bb588c6 0x30ee29d8c3a989b)) (q (w 0x235a29fc1750a7d 0x2dc57c48d78afa 0x2aee1ac8aba95f3 0x2e42231c463171d) (w 0x152c2b04b8f8ab2 0x2d0e0b98b428ac3 0x12d21fec5ab07f9 0x14ec66944b58952))) (q (q (w 0x20fe2ba883e9723 0x2b824acc44d12b1 0x5d45814ae184ce 0xbd62a682f49607) (w 0x2882449c5791125 0x57c5fd4a218afe 0x213e0a9884e97f7 0x31248fc57d123d)) (q (w 0x119c51740c582be 0x324e158863e945f 0x280a669c54919e9 0x14dc4ac445f88be) (w 0x224e2ac889292b3 0x334a40fc2a7103d 0x17163b587590b8a 0x21fa501ccc3180d)))))) (q (q (q (q (q (w 0x3dc6474c0783ca 0x29244bf8a42991f 0xc546318ada92ff 0x1dc2a5860899a7) (w 0x1852638cc711016 0x2bca67ac6090a96 0x316c39b4c95992a 0x316c3b24d0b8e6a)) (q (w 0x33d4685854b0ed6 0x74a67ac7e518e2 0x89c5564d0b83be 0x2e0e1538b82955b) (w 0x288416a81130ca1 0x343e03b8bb49a1b 0x3446319857f0c41 0x344e30085810c15))) (q (q (w 0x148268ac4f519e9 0xa9c53c4d17869e 0x346e57585629a33 0xf4449cc9390861) (w 0x13c41c64d1d9142 0x2fa41c9438d88f2 0x348608986589a3f 0x1072596c2491659)) (q (w 0x1404645441d889e 0x182c0a7862c889f 0x34960a785f89a47 0x185c3a58c750cb1) (w 0x349e0a4865898eb 0x2bca694c1490ca5 0x290a695c3030602 0x2372696c3030602)))) (q (q (q (w 0xc4c57948dd8292 0x3492698c9511a5f 0x269a46fc8df0292 0x446754d25884a) (w 0x33ae0bb80f70016 0x325e0f38301192e 0x34ce0b981ab1925 0x2ae4005801515b9)) (q (w 0x124c2b64add8646 0x98c1378845120e 0x79c0f8839315ba 0xcfc699849f192e) (w 0x15b2249c44f0562 0xac4131826f096a 0x324c2518256896b 0x325c6998493096a))) (q (q (w 0x113c158849f067e 0x2e0c577444f83e2 0x124e227833b060e 0x128e3e487d508d5) (w 0xc1c18c849312fd 0x170c2278b830676 0x301c588867c8927 0x1f5659a82e309ae)) (q (w 0x322a577c86b0b35 0xab419e87d518ee 0x324e2278b830926 0x324c183831912fd) (w 0x113c5c18493055a 0x1a0c52444938b86 0x292c61183d71922 0x290c577844508aa))))) (q (q (q (q (w 0x324e5c187bb101a 0x34d616b81131495 0x2dbc5a68d37837a 0xc6c2738a491846) (w 0x19d464982ed060e 0x2e0c249880d0f76 0x67c5894493889e 0xcfc18383191572)) (q (w 0x2e0c24982b1093e 0x77c5aa444f889e 0x2922249c24b1656 0x1b4a649cc251452) (w 0x1b6c36b87ad8f5a 0x34ee1dc8bb49a73 0x16b42ba8d1b0ee5 0x34f647d876c9a37))) (q (q (w 0x340c2778d391a36 0xcf419d82930926 0x31c43d14d3f889e 0x1f9439a8cad18e3) (w 0x31c26a0c79709de 0x35042a5876509ea 0x8843cb84ef0fca 0xa9c4538d3f192a)) (q (w 0xcec19e8493040a 0x32542d64493889e 0xcf461f82a70446 0x124c27389c70676) (w 0x124e22781f1114e 0x340c3f2ccfb160d 0x124c0f8844f066a 0x1b5c5108760914f)))) (q (q (q (w 0x1e5c5568d14960f 0x325418987d298e3 0x79c4538c711a2b 0x113c24983350fca) (w 0x1dc69d48a783e2 0x180436986cb18e3 0x1be269fc6cd0dae 0x1e5c51448bb9176)) (q (w 0x31c43964d4189de 0x350439e86170ebe 0x13bc2788aad1a7e 0x124c19a87e5114e) (w 0x34fc69e81f1089e 0x124c19a87e5155a 0x13bc3cb84f103e2 0x3da69ec44f114e))) (q (q (w 0x34f44838d418486 0xcd40f388a709de 0x229e249844f03e2 0x34f6125830316a9) (w 0x124c453833f1a06 0xc5c3e94d43889e 0xab444c8d43192a 0x124c453833f1a7a)) (q (w 0x1eb436d4d43889e 0x21e447047ad8f2e 0xa4c68d87ac90f3 0x124c453833f1a7a) (w 0x113c6a184ef0f2e 0x1db447d86d68f5b 0x350c27787970f5a 0x113c453833f1a7a))))))) (q (q (q (q (q (q (w 0x345468147ad8926 0x139c249833f03ce 0x113c3d687bb138e 0x271c681449383e2) (w 0x1eb427381f10f76 0xdfc3e948a7889e 0x124c15388a7192a 0x1eb43dd89c709ce)) (q (w 0x2502249c1f1089e 0x274c1b288ad01fe 0x1b243ef87ad9142 0x1eb23e9c3a70b06) (w 0x1f4c510870b0f8e 0xbb40f8847d09f6 0x16ec36747ad860e 0x180436580770daa))) (q (q (w 0x1f4e62086ce8b77 0x180436583b90b75 0x1eb427a8b07155a 0x23ac11882ed060e) (w 0xab419d833f033e 0x1d0a2ddc44f0926 0x1eb651087931a1a 0x23ac118831b0b76)) (q (w 0xbb4183833f033e 0x16ee24982ad0676 0x2cac19e81df1921 0x2fb43efcb83060e) (w 0x2286249844f0b76 0x325427a822119e9 0x2e0c19e88a10f2e 0x113c24985bb0fbe)))) (q (q (q (w 0x2d3469b8c229143 0xc6418d8c4d1492 0x16ec3ef88a105da 0x16ee22784931706) (w 0x1cbc3a088e70e3d 0x34fc3cb85ad0b02 0xcfc0cf828f01a6 0x13c467382ad155a)) (q (w 0x124c22785bb09de 0x1e5c69c48a183e2 0x1cbc2b08748914f 0x272c29589df0b02) (w 0x31522b0c1f1045e 0xa4c45385610442 0x339c5c1833b067a 0x113c2dd84ef09e2))) (q (q (w 0x158645081f10926 0x164407f83950989 0x21fc07b83ed0a46 0x22842b08319188e) (w 0x124c5c1844f0b76 0x1eec5388c42898b 0x124c5c184c5101a 0x2494645444f889e)) (q (w 0x1316296863a8927 0x124c296c4f30865 0x25543294493889e 0x13dc21945618c6a) (w 0x22860a4864e8b77 0x207e56a881f12b9 0x92c21980c315fe 0x23862798c3e914f))))) (q (q (q (q (w 0x158639b85610dad 0x229c21988e10b59 0x13dc2498797089e 0x34ba249c44f0866) (w 0xcfc19d8219042a 0x1f6618b87d8914f 0x241a2e7cc930b9d 0x92c57f84ed1602)) (q (w 0x1842473c4e708fa 0x249466748fb97ba 0x8143ba88fa92ab 0x271e694863491f7) (w 0x51404680fb0ac5 0x53c30a408d8772 0x11f457d8ad481f7 0x1f9419f45638496))) (q (q (w 0x92c2b18cb116aa 0x12742ae47e59406 0x2bfc125881e8abb 0x1f94279847d12aa) (w 0x2ae40cf82568fcb 0x8640f885ce903f 0x330c68145cf842a 0x1f9468149558fca)) (q (w 0x20fc225874093bf 0x2c1e41884329407 0xcec1768313148a 0x15243698a030c9e) (w 0x15243ab82050992 0x277c2a4875f067e 0x248a5aac7e5187e 0xa2c3a2863501a6)))) (q (q (q (w 0x8741218c130c22 0x1d642a486d70b9e 0x20c4176833a8b9f 0x1d8410285cf0866) (w 0x2d5419f8c3f0dae 0x173e4aa87e50926 0x1d0408b80af05b1 0x1594382867b0b0a)) (q (w 0x11c402285eb0b82 0x61c25084b70972 0x14343d181f5003a 0x6f43a687050cf6) (w 0x11617b84c90a5e 0x1d045b284370971 0x13242a480451092 0x1d5c5228433037a))) (q (q (w 0x277c2a4875f0da6 0x1f9461f8271040a 0x173c153829312aa 0xc5c501864e808b) (w 0x1d5c264833d16fe 0x277c2a4875f0da6 0xab415387e5008a 0x1e243ac40458b9e)) (q (w 0x1163f28c3f008a 0x1b6c32b8b1d107d 0x1dcc3b587650992 0xbb41028b06815f) (w 0x1b6c19d833f114e 0x2bd45c58432822f 0x254430a833d040a 0xa9c1568af3062e)))))) (q (q (q (q (q (w 0x1b6c3b280af022e 0x1163f28c3f008a 0x2be66187e519dd 0x9dc455889b0645) (w 0x1e2208bc4f30676 0x9de36981878f7a 0xb6616a89670d05 0xbe42ba89e30e81)) (q (w 0x14ac16c42f78c9e 0x206c3a082f70896 0x28a42a4864f05f2 0x1f9405782770aea) (w 0x1d642a4890285b3 0x61c3af42d985b2 0xce20c3c7e505b2 0x51216cc317042a))) (q (q (w 0x180417bc0d3029e 0x31940cf8227051e 0x28a217cc6211492 0xbdc30644378a92) (w 0x1fc0cf8227051e 0x10dc318872316fe 0xcec189843305f2 0x53c47d44a1867e)) (q (w 0x12843ba86350c22 0xcfc45583130836 0x2992250c4330676 0x107444484531326) (w 0x2dfc18b833d03d2 0xa9c5d58277086e 0x9de24982ad055e 0x9dc3ac8cf30dad)))) (q (q (q (w 0x124c27881870942 0x1f9402280af09e6 0xa3c17b861684ef 0x106c0cf82270c76) (w 0x22ac189807f0d1a 0x15244be833b067e 0x1db43af8aeb0e5a 0x13cc278843304ee)) (q (w 0x61e0228493030e 0x1f9436d8575199d 0x214a13bc1870ee6 0xabc31c87490292) (w 0x1cac36d8657022e 0x9dc279843309e2 0x45e0c387e5008a 0x18e430a814f17b9))) (q (q (w 0x814579841b044e 0xcec19f88ab0626 0x53c5a7874885ef 0x32dc31c89510c2a) (w 0x45c17b82af055a 0x13cc27884330e56 0x1140c386db04ee 0x1d1a022c4930fca)) (q (w 0x332460787631882 0x1b6208bccd10a8e 0x151c664876318b6 0x61e27a8a2b19de) (w 0x342213bc2ad17d1 0x3b456a8b0f175a 0x2c0457d8cfb01de 0x13bc12584f7197a))))) (q (q (q (q (w 0x18043e986ca85ef 0x8343bc44378daa 0x2cfc20584988943 0x79c1c9818d0356) (w 0x290a25bc33b067e 0x12dc556852f9196 0xcec180833f03ce 0x114277847b124a)) (q (w 0x30f40fc45658926 0x52432a45859062 0x321446585cf8c6e 0x2b8457e80d309ea) (w 0x2e1c219832304c6 0xcec19f81e70aca 0x332a2b2c0450926 0x11427784f5022e))) (q (q (w 0x45c6398a00822f 0x45e2b282ad054e 0x29220c3c1871995 0x17ae5a68b571056) (w 0x222233dc2050442 0x331a341c3c50fde 0x7b443c8683050a 0xa9c33d833d1066)) (q (w 0x13d421982ad055e 0x1594022818708f6 0x13bc08b84330926 0x3a43654117808a) (w 0x18cc4158628830f 0x61e0c38c850292 0x13d40c385850c85 0x2114145817901a6)))) (q (q (q (w 0x79c19182431826 0xcec19f82ed040a 0x61e21984ef187e 0x237c5158b5d16c5) (w 0x1b3c0a4813e8acb 0x51a09fc6430c42 0xfc037813f16b6 0x21e434180d301de)) (q (w 0x19ec19e883303da 0x10cc15682af054e 0xabc27a8565027f 0x13bc17b8433030e) (w 0x13dc0228493022e 0x151c48b4117808a 0x17942f985e90acb 0xdce20e83e706e6))) (q (q (w 0x18ec30b814f11b5 0x43408e83730e5a 0x7a40ef8b2d07ee 0xab41538991045e) (w 0xc14277833b067a 0xcec15382ad198a 0x124c17b830509ea 0x232a1b9c117008a)) (q (w 0x159436a45858aea 0x16143b145658db2 0x159651585650f46 0x159453e820d0c25) (w 0x316c30b45658866 0x15942c2c7670dba 0x10cc27a8a2b1996 0x114277804506e6)))))))))) (q (q (q (q (q (q (w 0xcec1898adc8acb 0x14ba33dc95104ee 0x15944a8867b054e 0x45c0228b8704ee) (w 0x312c09a452f86e6 0x2224067845300c2 0x28ac5d580d30822 0x3bc5d584f502ce)) (q (w 0x23ac67b828f049a 0xe4c18b8313031a 0x1b3a030c4330676 0x1b5430086cb149a) (w 0x33c53288888acb 0x1ea45d5852107c2 0x3b462583f68cf7 0x147c68243f781a6))) (q (q (w 0x19ec24a83f7081e 0xcd411781e9083a 0x13d451582af054e 0x1e8c5a641e9855a) (w 0x7a419e43f7862e 0x28ac153856507ee 0x124c03082ad09ea 0x7a6219804509de)) (q (w 0x8343078be30c15 0x13d40f48a1718ce 0x1614219804509de 0x11427784f51456) (w 0x8145c541e98866 0x184418b83f7867a 0x7a436b8761184a 0x10cc03082a7055a)))) (q (q (q (w 0x186249804509de 0xcfc18982050bd5 0x292a0f4c9510676 0x1a345a68b5717c6) (w 0x7a41538a49184a 0x184556895109ea 0xdcc219852f09de 0x11427b8117008a)) (q (w 0x236c08688a880c3 0x34ac0a7833d03be 0xabc156863915e6 0x1cac30a84b7054e) (w 0x320c5568d2a822f 0x13bc23d84f5022e 0x4540a78142822f 0x185415780730c72))) (q (q (w 0x1d2408b86db1a3e 0x18424980450d4e 0x52420d863883d3 0x13d4395807f0f32) (w 0x1143a486db0cae 0x320c69880610926 0x124c08b827703d2 0x45e03086a7008a)) (q (w 0x18540c384f5027d 0x13bc3b286db18ba 0xbdc03086a70ed6 0x34c42498045022e) (w 0x317430a8c83155a 0x13bc17b87650db6 0x11424986a7022e 0x11427b80610ed6))))) (q (q (q (q (w 0x18615389f6808b 0x195436c8ac70ec5 0x4fe275872c822f 0x2ba0c3c2051411) (w 0x28aa057c04509d2 0x4f447b41e989d6 0x32ec5b18b5d00e6 0xdce46f8c751776)) (q (w 0xcfc54b81ef1065 0xdcc4ca822d079e 0x1eec2198a870836 0x2bc02288e709ce) (w 0x8c456a43738926 0x29245a68a4b123e 0x1eec1b9837f00c2 0x139c473847d0866))) (q (q (w 0x1142748045015e 0x1f52022c04509da 0xcf468c833b055a 0x74a057c045060e) (w 0x154278837399d2 0x92c5958ce705ce 0x2be0228307015e 0x21c45818b831921)) (q (w 0x1541b9447b860e 0x139c1258b2b05ce 0x11418380af08f6 0xcf468c82e2815f) (w 0x11405784f3060e 0x70c4758c9086e7 0x2cac23e899b0402 0x13b41b984f30496)))) (q (q (q (w 0x2be0228307015e 0xdce0578b6f199d 0x29245bf82ef1485 0x2bc5c1833b055a) (w 0x11ee02283730a7e 0x25fa249c81f067d 0x11ec18a8493055a 0x11466183730a7e)) (q (w 0x25bc4834373815e 0x124e20b87c888f7 0x1256290859b069e 0xecc26f80630749) (w 0xdb41de87c90fda 0x1fbc20b8371081e 0xa0c126851d01ee 0x1b6c2ae86d680c7))) (q (q (w 0x1b4c2c08740874b 0x2c3c07b85228767 0x2d741d244b79396 0x207446d860c874b) (w 0xe9651583a50e46 0x1804365849d0119 0x1b5c3698621142e 0x2d72046ca2b0db6)) (q (w 0x13c4046851f9456 0x5241138b62811b 0x1eb431086431492 0x14fe2a48b7e8a5f) (w 0x14ba2aecb5b05a9 0xc6c23d841b0462 0xcec19f88ab05da 0x2e0c0578433089e)))))) (q (q (w 0x1f24235452f808a 0xef42c2c4170acb 0x26640318529069e 0x2d345108a4880c7) (w 0x148c17683190462 0x14bc1568063092a 0x10cc227847d09f6 0x1145c18373015e)) (q (w 0x89c5ef8b5680c7 0xcec18d8205011a 0x13c419f88ab0836 0x113c0228b8300c6) (w 0x46c0af0866 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,98967590600839),(8,98967590600843),(10,98967590600851),(12,657604719695413264),(16,117660227911766),(23,69521167673662056447795350),(24,6124994650490130194503),(25,16616891573866337339903824486547464202),(26,869296994879168658),(28,6789163011584847675537),(29,7822338328240803946633),(30,7379494858986439647366),(31,53198934853679317580349574),(34,9298276011972355948638),(45,8154384220769223819403),(48,106115154485405),(49,5030631863655118066695928087052382),(53,66498447197157976588845200),(62,117660630597718),(70,337599989490876612544243073378732892471328),(73,9335169527061703000269),(75,8117441194125885153425),(86,282270278373146871828672757766),(87,74961887187678459927199838),(88,990895282651816076),(90,6936818046012461760659),(97,1859759),(98,2028404386284037923462673126735878),(100,990894734506696851),(104,121508115734677),(114,7932973744041330139274),(116,43433930907686),(122,117659959230615),(123,98968060395688),(125,1116971880478416921),(126,1135043461982617789),(127,136355885326525),(139,73148646000666862127300655),(140,105561371533376),(144,12483526811),(145,105558351282222),(148,927821796849270862),(159,138554639351886),(176,194621209395299),(177,873790146729820294),(178,873792345753075846),(179,7158165463545855164550),(180,124804368777350),(181,14499591230488700059682),(182,873791246241448070),(183,873793445264703622),(187,107214464712872),(190,544992186337779753),(194,10847144907794660253702),(195,97317986623502),(202,819750800968704134),(203,1035923583082487942),(216,72846488431829688402452620),(220,2170465435547780508135207559380998),(224,10994736881380184383498),(226,4929100957977402469016370397888576),(232,837765199746654346),(233,1053937981860438154),(234,1053944578930204810),(235,1053944579064422538),(237,16616688737389691836617105506075492358),(238,7383104141735320859482716518301739),(244,132500815208463),(274,1085495067303846033),(281,562982392705753130),(282,32342234076958386618327066),(285,11289920813158069854226),(286,11289920815357093109778),(296,950361788171845811),(297,1089973376620331187),(298,1089971177462849682),(299,599232499111769452597506064552),(300,1085484072456175761),(302,37178785752499914044407826),(313,1089998668676251814),(314,851243555451494426),(315,8929264569304701395113),(331,1139528365952344150),(335,1121528813199048861),(337,4722659249284574347289),(360,623997044361407791257462661287),(364,869295894897729693),(369,626472622208523650349258932401),(375,576523981135003707),(378,544983387358937113),(379,623996742166805835105208590519),(380,2297239484344200466578801230905182730152525871),(400,136905372696770),(416,80273610948675),(422,13960306888),(427,2028466291749516060052333485178886),(432,117660629778465),(438,968389382498779286),(440,968389382498336903),(441,614091407984006870666503520350),(442,963883583378350214),(443,8486470663288824971398),(444,126458200121478),(445,995413729243398294),(447,132504104575133),(452,269902967976462551764787347462),(454,8929287110393790283914),(455,128657693171867),(457,8855306451275415355536),(458,14765686987),(459,1080969473349263407),(466,22655951781146827868003414260847158075087858819104),(472,13893197962),(473,126456320450662),(478,116562259992770),(483,139104060121269),(485,1139532215786946705),(486,963872585375948886),(490,13691797657),(492,16711778498),(493,12470512451469814947858),(495,7933050323380091764883),(497,133055269994707),(498,117661972979858),(499,133055135768722),(502,133605831123122),(506,76473708734137883092770989),(507,7121289948009664471057),(510,535976189177888782),(516,1728663),(521,136903627735234),(526,117110606110860),(527,118211191783577),(531,136902151110809),(537,11677712430),(539,8634004070283554463802),(542,7785075489943191248970),(551,74961296891865898507026479),(558,563013181447528477),(559,481935743771074586),(561,463918595677175855),(562,47830903496718),(566,1022385842474016842),(568,194621209362531),(569,50031738748950),(571,136903225106626),(572,1090000867967975594),(573,8486331036855090684078),(574,15705358563),(575,70376865316965),(576,1139532215182966941),(577,100615380738087),(579,544997684231815238),(581,75264635322574957832405161),(585,139103053734082),(586,9335151513211942658236),(591,136902151209143),(592,62125561430033),(593,76473708765673526717333684),(602,75264524470952838343073969),(603,76473561196237180582133928),(605,4501487493026295537711),(606,133604085973038),(610,9297843626821280489496),(613,1139544311153205436),(615,100616656593031),(617,623996742240588306150480822446),(622,1139544862049927341),(624,16175038671),(625,1080994218401956011),(626,1135037413930541228),(639,16913350779),(640,16913416315),(641,139104395862210),(644,130307833077937),(647,131953878589552),(648,9335151511563211866289),(649,36876591452328371157786674),(650,36876591452328370083913778),(652,43432655667217),(655,62265435742874427225137184),(662,15771353134),(665,4722929492202801815581),(669,139104932995265),(671,8486313016408595701879),(673,138554908754100),(686,702628616106106930),(688,594275903251223355144650080288),(689,5111781311830584149200305441398958),(690,139102181195970),(706,139102651023554),(707,4612235521361185693788),(719,76473561182725833286451372),(724,37782879894063338901184538),(733,15502917678),(734,14315123789751604543522),(735,2312442300355490579888528234397714),(736,14942159955973048975366),(737,136355683942519),(738,623996742129952889802278699058),(741,3187043),(742,601695383127017796403838025776),(743,1089956881932107809),(744,869297544769192109),(745,3285347),(749,5756032717176168636448),(750,1035908187906162790),(751,9150454358654328406168),(752,1099011914909311159),(754,1089951383434608754),(755,3285357),(756,1080944184179867760),(758,76473745663680668939780273),(759,702641815480746012),(760,1116972981198831736),(761,1053922586415644778),(762,76170960576697540607934512),(765,136355885244595),(766,50033617772569),(781,684627416971264024),(798,544971292731129894),(799,9298280542513306992820),(813,481935743771074619),(815,819735405792378934),(817,837749804301860922),(818,864771402066083904),(821,9334921798841869369497),(822,47832447057946),(824,133056343752823),(826,963869287847886934),(828,80273610948698),(830,1139516821147631786),(831,5839044663),(835,576525630670856271),(837,66498631687124958158471313),(838,1135006073687965820),(840,139104932716738),(841,1121523863249158325),(844,8117414170877511278732),(847,116009685147786),(848,138550679920694),(852,128655075270710),(954,869293696008462448),(955,14832771266),(956,26391433527313),(957,4722659247634904252433),(958,4353895526037841174575),(959,423388396711575574),(960,103366643826715),(961,76473708765686171906408642),(962,126456320278555),(963,69519986937908557633470598),(964,576527830633734238),(965,837771247530205330),(966,463901001410535466),(967,4464621008333423632416),(968,55617339760076063580045335),(969,15704998011),(970,126458199482487),(971,136354878636151),(973,833236304170287136),(974,136353804632183),(975,136354878374007),(976,8855198355534348337206),(977,481917598943272974),(978,8965991420966902775942),(979,68725584314397),(981,508942495175229478),(983,409875398806208537),(984,139104596893867),(985,4722929468561154310176),(986,1139547611231568050),(987,11677720622),(988,963850593868234838),(989,132504104657065),(990,16912957563),(991,707150362641645626),(992,1134987379708313724),(993,9298028310144627409052),(994,846779546028163211),(995,139102114037913),(996,139103053611202),(997,139102986444973),(998,76473745650164369345388712),(999,833230805940879382),(1000,8486326530506415587462),(1003,1117005969500332110),(1004,106114617548957),(1005,139101174358189),(1006,9150548936445525671993),(1007,9335146982121907085480),(1008,819739253143093302),(1009,7121285487298574753916),(1011,12215066743),(1012,1139516821147631770),(1013,846779546229497995),(1015,14430003350),(1016,1117025761380720704),(1017,1116998272918937664),(1018,1089988770453708864),(1019,1085473625686343855),(1020,1139547611231699122),(1021,136352327803005),(1022,66526292623385),(1023,1117010363989803073),(1024,1135022013384884302),(1025,1139543211708653646),(1026,136352327802993),(1027,7822320312739762667584),(1028,508932598966394894),(1029,9150512881256066572303),(1030,139104395731117),(1031,1135039057694302232),(1032,1053937981860438171),(1033,47830702178329),(1034,1753183),(1035,563014832325640257),(1036,16643981407),(1040,842274297670213779),(1041,562985691307573277),(1042,4501487472134567878682),(1043,37783433350428745716178970),(1044,1116994424628682904),(1046,64987400504012844940984455),(1047,1035927975893524519),(1050,97309933518862),(1051,869298085329977358),(1052,4612235519711515328554),(1053,134703866249410),(1054,102816753819802),(1056,7896039728446677811286),(1057,3948067134974747598862),(1058,103916131229862),(1059,806209208176656406),(1060,563012083009683516),(1061,9039481125597648617532),(1062,37783433413511580656222258),(1063,576496490458243089),(1064,1053944579265749130),(1065,409871000759820320),(1066,806209208243904534),(1067,851250702679736352),(1068,1116998270905163831),(1069,846779546028187787),(1070,9150639005139001606187),(1071,4353895502947090292758),(1072,463901001343385614),(1073,463901001410535438),(1074,4722659249284775673885),(1075,76473561092592257751924762),(1076,508932599234830350),(1077,136355885498548),(1078,531455546046693401),(1079,83020846162007),(1080,1085473625686335657),(1081,7121204400513036157064),(1082,806209208243904550),(1083,1099011912761753775),(1084,7674638260566769148044),(1085,1139544860908855483),(1086,70730646769417284110114830),(1087,98967590625448),(1088,12885680192),(1089,120959299428497),(1090,1139532212162674826),(1091,936862535503896711),(1092,14430077122),(1093,132505379938498),(1094,1116998273120706712),(1095,121510196502728),(1096,4353900032388126662703),(1097,4280162589091381600311),(1098,833230805940977686),(1099,1022384192871030858),(1100,12953493680),(1101,1080970025589129360),(1102,481935743771074589),(1103,1094477526070509718),(1104,1035913683047555097),(1105,64682844520629929244934158),(1106,1094477526070542490),(1109,12953518253),(1110,1802441),(1111,16980476117),(1112,1139547061408858332),(1113,76169411027718040785748122),(1114,9335133471323024957615),(1115,9039899997201130422428),(1116,13826056343),(1117,963835197752107030),(1118,553978492321464352),(1119,819750799357165583),(1120,131949650641003),(1121,8154384215269987958920),(1122,47830903504921),(1123,1094498968359362743),(1124,14765629585),(1126,70376663900251),(1127,544971293066723360),(1128,549504033309311041),(1129,563012083009732682),(1130,409875398537773085),(1131,481939042305957930),(1132,134702725243050),(1133,43432856993809),(1134,423370802512207894),(1135,85772108693537),(1136,138550948782203),(1137,1040449725517127830),(1138,1121502422705299632),(1140,423381797829787665),(1142,544983388030165042),(1143,1035943925054292115),(1144,8966176068551893532811),(1145,1035925232752582790),(1146,85217989885977),(1148,106115422945437),(1150,576527828821663799),(1151,4722911483302722854937),(1152,562985691509047338),(1154,963883572102610958),(1155,8486331036855090659496),(1156,6936818042713121456274),(1157,47832447057934),(1158,950360688727310483),(1159,6825871834553210798184),(1160,128106058088617),(1161,139104932831426),(1162,4612230989718575357977),(1163,563014832191529054),(1164,70377133752411),(1165,1121502422369616022),(1166,1139547611231781084),(1168,423370804257071129),(1169,409860003361636369),(1170,138554707361915),(1171,9187577558973266985127),(1172,1802321),(1173,9298276039463033012434),(1174,47833118097433),(1175,4722659249834531463193),(1176,66528239034471),(1177,8966135548795469832295),(1178,139104530301141),(1179,3468402267055859392541),(1180,1117010369292337304),(1181,869297544366366874),(1182,7600761188634916823101),(1183,139104932724930),(1184,1099011914909532372),(1185,4722659247085215547417),(1186,8633918497494601515146),(1187,68727597654071),(1188,562985691509030944),(1189,1139547611231649980),(1190,1058452027854921882),(1191,136902151209141),(1192,106114483200145),(1193,1116992773347090489),(1195,626472924366164548418442690754),(1196,9335147007963584700620),(1197,563008783400951837),(1198,1094477526137757862),(1199,1139544311153000629),(1200,869296444452053046),(1201,62127709175825),(1202,13758603409),(1204,1067477914444718154),(1205,900811744359817350),(1206,1139540462862344379),(1208,83019436392474),(1209,1139544860908806301),(1210,549472143847800861),(1211,9039454100151123853394),(1212,563016481593237607),(1213,576523981403512926),(1216,132504104689837),(1217,70376932425807),(1218,8154384218563153469494),(1219,837769594638655542),(1220,6936818042707483484192),(1221,968389380350853254),(1222,9335169527061367455956),(1223,4722875425365692899360),(1226,132504104698001),(1227,824258249557745814),(1228,1139544311555875029),(1229,1139544311555596466),(1230,1139544311555612853),(1231,1139516821147566234),(1232,1089975025887764626),(1233,34760565381070958293868591),(1234,1058449279075721355),(1235,132505916833986),(1236,70729097265498520244568235),(1237,132505916858562),(1238,47832514355250),(1239,1139539913106481325),(1240,8929070911221921120426),(1241,842273746773524627),(1242,76171514204269012764303544),(1243,1139539913106366621),(1244,1139531665762648237),(1245,517970588104056911),(1246,98412129615927),(1247,8966176069101918019757),(1248,1094478076094898330),(1249,1139544862318100653),(1250,869297544769167533),(1251,1080949682677350433),(1252,121509458231453),(1254,7379566925376637706374),(1255,819754099772031030),(1256,5839142967),(1257,16309305557),(1258,14363025554),(1259,851282596369686674),(1260,106994436554917855330123818),(1261,626472622208523650349258932396),(1262,63228026216470),(1264,63228026216473),(1266,1094478076094881962),(1267,14765645969),(1268,106114684625049),(1269,106114214731921),(1270,106115490029721),(1271,106115020071065),(1272,1094478076094660755),(1273,106663165239441),(1274,1121529913046163637),(1276,7121294492848293650486),(1277,7121294495598012334134),(1278,103366643761299),(1279,127005807689782),(1282,968374537145409671),(1283,50029926785038),(1285,1135007169910759478),(1286,873796744135131270),(1287,8966135548799832473746),(1288,1040432681274695830),(1289,968391031765778567),(1290,72542670466864250772357264),(1292,4169256924873861890073),(1293,6715398548333900595229),(1294,1085473625619234989),(1295,355810761995763729),(1296,481918149437308975),(1297,508942495175229454),(1298,4464404832252841951261),(1299,9335174031210683580598),(1300,563014832191422523),(1301,113259361722383),(1302,136905574211810),(1303,43433863675926),(1304,508942496047685664),(1305,50031738748942),(1306,4353823444802960932889),(1307,927827290380263451),(1308,62266542601593933043187744),(1309,72542412068313880431288347),(1310,1135039056150757441),(1311,927847080649941007),(1312,8929021365024385925136),(1313,1089970077414260850),(1315,58640023505268317957251218),(1316,837768498281513018),(1317,98967590600794),(1319,213862662881379),(1320,864790096045736000),(1321,9298276039463032791218),(1322,8486466149785069477952),(1323,102816753819818),(1324,76473487157030168680571050),(1325,121510397894802),(1326,9003105604190109843602),(1327,9335151508261589835914),(1328,833262149740863630),(1329,1099011912359174291),(1330,112712559599764),(1331,73450730012249808406995078),(1332,136903359299730),(1333,9187532497135450030186),(1334,73146948904731627220058258),(1335,126456051982423),(1336,1974499),(1337,1139547611231781052),(1338,7600878270131204579382),(1339,53199082445646305766228104),(1340,106115422945461),(1341,9335151511563211866284),(1342,68727597850718),(1343,1139513522210095274),(1344,7195099482442733838508),(1345,4501492001574866247722),(1346,138553297805468),(1347,16913080476),(1348,136902151110825),(1349,508942495779250208),(1350,116562259886225),(1351,9335174031210079502548),(1352,1139516821147680944),(1353,1139540461520175292),(1354,481935193277063182),(1355,74962293209714411527602344),(1356,9335174003719671251113),(1357,302093037140544497380322107442),(1358,927820691297132586),(1359,810742502202245275),(1360,1139544860908757149),(1361,118211191447687),(1362,16108036281),(1363,9187564022332975931565),(1364,1121502422369714342),(1365,128106997809320),(1366,106115154387089),(1367,106115154436265),(1368,134704335896755),(1369,9298212923638247186507),(1370,6752183951195412414550),(1371,1139516820946280621),(1372,8929061902373466046630),(1373,1646745),(1374,132505177284623),(1375,136902151209113),(1376,8892199938323725557814),(1377,423370802512207886),(1378,120960709157058),(1380,16242262139),(1381,563017027590438941),(1382,927841582420713487),(1383,4612235521359776063517),(1384,563017031751745630),(1385,9150688559029829476539),(1386,9298276039463032750258),(1387,833234654902616093),(1388,1139516820879220912),(1389,869298094457921712),(1391,136904030306461),(1392,103916131229846),(1393,9298194954321929101383),(1394,75264635363083714307678375),(1395,1094498966211616915),(1396,75264635363083714307678358),(1398,1099011915244781735),(1399,9335169527060293451956),(1400,1121530463808970936),(1401,1116991675178483832),(1403,85772310077578),(1404,103366643605651),(1405,8633945524040772264110),(1406,968375087236792473),(1407,76171477315281164759933111),(1409,9335169527061702738093),(1410,121510464864413),(1412,6936818046562217574567),(1413,465521978879489530049099808910),(1414,10470252679),(1415,124806650757288),(1416,842273747646120104),(1417,98967590600871),(1418,810742502202335366),(1419,8929151952371149840465),(1420,9298249016208954138736),(1421,9298240005716869087344),(1423,7121289990348647784615),(1424,1121502422705234089),(1425,914334090999971996),(1426,4612194984015260246045),(1427,4612194984015327404061),(1428,6899906535768945041562),(1429,1094478076094898346),(1431,1094477526137757831),(1432,6899911046515666509959),(1433,1094498966681591986),(1434,9335169527061367193780),(1435,5132063722038993922395282962063532),(1436,136899332292742),(1437,842270998262898835),(1438,968375087236792467),(1439,8523238036351483216022),(1440,76171514204273958687506601),(1441,9298280542513239957673),(1442,1121521114201645228),(1443,1139513522210095258),(1444,10201325592),(1445,810742502202212376),(1446,1053941280395296874),(1447,409871000759697425),(1448,846779546028318867),(1449,128656685883470),(1451,927840490828922958),(1452,8486430115490425069607),(1453,10469466139),(1454,702613222875987982),(1455,26391433494545),(1456,1139547611231748280),(1459,8486186877130685808666),(1460,136905372475561),(1461,16174006318),(1462,8929151952371149299727),(1464,117657945169943),(1465,8633913996085943459883),(1466,837755298705260571),(1467,963872585039691799),(1468,117659959230487),(1469,579418204780306353283685335054),(1470,810742502202146832),(1471,1035926881885814886),(1472,1425454),(1473,139101174423733),(1474,463901001410535441),(1475,138554706968699),(1476,9150620988537844391975),(1478,43435675926542),(1479,47832514355238),(1480,9187568552321285021865),(1481,4722875425365692973103),(1482,1139544311555645621),(1483,463918595677175822),(1484,36574359938862522055385113),(1485,576496490458316825),(1486,7600923328665922953231),(1487,409870999954391069),(1488,133055269232695),(1489,136355549028417),(1490,121506303229980),(1491,1035911484024561697),(1492,106115489980561),(1493,138555110088899),(1495,1117027412125221016),(1496,124806113878154),(1497,106115489964177),(1498,463918595744325646),(1499,9298239962829606625341),(1500,85772310036623),(1501,70729023284827853439754272),(1502,131951865233435),(1503,138552827404374),(1504,562985691509096480),(1505,134703127953589),(1506,4612194960923368480800),(1507,117659489091670),(1508,842272097908883610),(1509,117653516066849),(1510,1094498968627724434),(1511,4612230989720118886429),(1512,64684652625860011387723862),(1513,70727916408132433697431580),(1514,114912858226841),(1515,9298276008122253246514),(1516,846779545692635274),(1517,75263528346772307533168726),(1520,508942495779258400),(1522,1139531664621674667),(1523,136347495391259),(1525,117659489140822),(1527,4501523500931586908202),(1528,453131393819343972443988688910),(1529,136903157891229),(1530,1116992773615968284),(1531,136902218064017),(1532,7600923351755667136544),(1533,247607957310063223079140941863),(1534,8966081488009433268358),(1535,43433863757862),(1536,616566985831122729758635704488),(1537,9335174031210683621558),(1538,4464575972337149952047),(1539,130304208887976),(1540,9298275991627162460221),(1541,8117490716677812420753),(1542,481920898216353809),(1543,1117025762320244814),(1544,9335147005211651268781),(1546,50032141377550),(1547,131957099815024),(1548,1094478076094881946),(1549,126456924520550),(1550,138554572234864),(1551,8855491110951476633678),(1552,126458199982199),(1553,810742502202245148),(1554,1080962878159519856),(1555,9335174031211085889705),(1556,74960485185556822413262912),(1557,1121529913448792245),(1558,105561371598912),(1559,9187573050425635963059),(1560,98967926169768),(1561,126456051982451),(1562,8633913994994351669371),(1563,1089999767046414422),(1564,927820691297132582),(1565,1139543762806513837),(1567,138554170097787),(1568,508965587872505873),(1569,8966135550998452994216),(1570,9150620988538381877342),(1571,1139535513248047272),(1572,136351656632410),(1575,9335151511563211907253),(1576,136355146326136),(1577,128658296496230),(1578,1094492369276207272),(1579,1094498966950027442),(1580,1117024663345487984),(1581,4169446078257234583566),(1583,8855491099955487432747),(1584,1135043457754038391),(1585,1080963428250927248),(1586,927843781712404495),(1587,8855364976073895190575),(1588,797195961876471822),(1589,837755296490455054),(1590,138548129783824),(1591,126452226809958),(1592,4169428079254035619857),(1593,106115422855313),(1595,16241868923),(1596,102264782938136),(1597,1117024661198004336),(1598,1035927980054863896),(1599,133051108515864),(1600,102266796204086),(1601,9150454358654395228280),(1603,8855473044873370263623),(1604,391856601444909081),(1606,8854941601973519376416),(1607,9334921798841533825192),(1611,76171513983568989845381297),(1612,76169927396909724039766048),(1613,126458199466074),(1614,8929075414271926919334),(1615,1117010365802012700),(1616,869297544769151121),(1617,391839008252174353),(1618,7600896279579227062294),(1619,139101174431901),(1620,76473745663672969002844328),(1621,9335174031208804188328),(1622,136353804836983),(1623,1080992565912625264),(1625,8965959893569615552647),(1626,4722911477255342088271),(1628,1117019163908300858),(1631,1022435325195247754),(1632,1094498966815826071),(1633,136355684073591),(1637,9298276038914215903326),(1638,9298212957725321977899),(1641,76473413397076021429518480),(1642,1117024656970113136),(1643,1117025764601946224),(1644,1080990362393010288),(1645,1090003066655006832),(1646,69519986946915757223903382),(1647,1139547611231699095),(1648,113262180917326),(1649,76473745663680668939780263),(1650,69520355917831526730317998),(1653,9187347844052834156712),(1654,8855504605810728960144),(1656,6862837375895882907695),(1660,702613222875987990),(1662,869297544030822539),(1663,8855000164164052926524),(1664,1080990368768385136),(1667,1117021358435156071),(1669,1053939631262097546),(1671,3800421136337515962385),(1672,1053944577587634200),(1673,102264246067216),(1675,134156727894211),(1676,106115422937269),(1678,74962256217145972794523792),(1680,9297861642867312123931),(1681,83572548124705),(1682,132505916686489),(1683,1134992876326101017),(1685,9150454359204419666040),(1686,8929093430319905046642),(1689,76171514204247570341306537),(1690,445710404151635808928454230045),(1693,4169428079254035374094),(1696,1094475326778867880)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577352,get4 s2577352 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577352 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14be5a581491845 0x15722f5c8df044e 0xbe42f5808d0b4e 0xc6c23d841b0462) (w 0xcec19f88ab05da 0x18c27880451706 0x2360578433089e 0x308c66e810f12e1)) (q (w 0x10cc1d282211492 0x33b40bb8a8c85f3 0x11542ce846b136e 0x237c110852e874b) (w 0x320c110853e8a5f 0x14bc17c8cb90a3e 0x12dc2958537074a 0x18c2788b83067a))) (q (q (w 0xdcc04682ad055e 0xbe602280af0866 0x2d2c611807f1585 0xc645ab8a4906e7) (w 0xabc15682f90636 0x2e0c03184f1011a 0x18e05780450866 0xcfa046c57b0dad)) (q (w 0x1e2457942f98432 0x1f6c5578c3516fe 0x1d430a43a59706 0x147e089845e896f) (w 0x18c27980af0749 0x13ac5ab4063808a 0xc6c5ad82d6874b 0x1e8c102833d05da)))) (q (q (q (w 0x6f42758b5700fe 0x203461a8b4d1492 0x10cc27387bb1706 0x13b403180af008a) (w 0xab43ef406380c6 0xc1c19e833b05c6 0x10dc36b40af9706 0x50c51d81f6886f)) (q (w 0x2bba297ca2b037a 0x2eca29fc4550636 0x2ab452485eb8632 0x13d45c184ef086e) (w 0x237c2978bba886f 0x10cc22784370836 0x18c27a84ef015e 0x14242ce452f808a))) (q (q (w 0x115418d846b067a 0x17ac1b98b568cf7 0x19ec20d852f155a 0x10cc22784f5086e) (w 0x18c2778b83015e 0x13a403184f7008a 0x92459e437380c6 0x113e06b8634886f)) (q (w 0x2362297c2a51515 0x2bfc56a895d0402 0x2eac12580c310ee 0x92c3c3889e8d07) (w 0x92407687d08d4f 0x5a457f81668e9b 0x1e1c4d941679756 0x11f45e647878492))))) (q (q (q (q (w 0x624530895c8f33 0xc2c1878051153e 0x92c0e58b2b05d6 0x46608c86ea8f47) (w 0xba4173824902c9 0x1eb61258bcc8f53 0x1f4e39485790e3d 0x1f56365877f0e3d)) (q (w 0x19e23efc4f10f25 0x1b9a3f2c6630b02 0x13cc56447ed8b02 0x207608e87a31037) (w 0x1b1240fc0ed1365 0xc443d447ed8fda 0x20c642e82d69057 0x1d22419c8a51985))) (q (q (w 0x14a241fc6db0b02 0x2b22453c24d11de 0x139c3c948a989ce 0x1ea63e287a89197) (w 0xb5a3e2c0bf1219 0x295437148e785e2 0x23be05d8ae691d7 0x23de2f9857f0cc5)) (q (w 0x119e23084670e3d 0x2cba47dc4191029 0x544314490395fe 0x33c18b8a64921b) (w 0x247e1b1806119ba 0x12524aac00d1111 0x2d6c2d444958632 0x1d0c367864d0e96)))) (q (q (q (w 0x11843a045a988c2 0x247c24a85a892cf 0x90c2fd82ad19ba 0x11f40048291051e) (w 0x12f420d837111f6 0x2054077895506be 0x167418c8cdc892b 0x11843a545fb933a)) (q (w 0x223c2fd85a892df 0x62c443891f0732 0xdc423e8009092a 0xd7c25e841b0776) (w 0xe6640a80ef12aa 0x11843a28d231515 0xb1c0d6882d010e 0xa4414782430526))) (q (q (w 0xd7c25e841b11f6 0x220440a80ef12aa 0x12541d88886892b 0x25541dd80070732) (w 0x240a1ccc4f9102a 0x11f447d83990aca 0x241b883e7082e 0x119c509800d077a)) (q (w 0x119a1b8c81501de 0xdc61b8839989e2 0xdc41d8c4eb08cd 0xdc427a846686e3) (w 0x1256230867886e3 0x24ca2b2c4610e89 0x33c434e45fb8812 0x206234ec4610e86)))))) (q (q (q (q (q (w 0x13c423e8cdf0bf6 0x17ee2b2846712ce 0x106420884091255 0x11f22fdc5fb102a) (w 0x17ee2fd882d8732 0x106429589311031 0x9341f085251103 0x1a7634e8564910f)) (q (w 0x1edc23584530b51 0x20c353869c8b53 0xe2c20383b509f2 0x105c3f783dd06ca) (w 0x259c2b28887092a 0xe2e1b888150bf6 0x13c41c588810a41 0xe2e40a89670aca))) (q (q (w 0xeec1de83dd06d9 0x101c416838a880f 0x119c40a85fb0fde 0x90420884a28717) (w 0x105c1b884f90fa2 0x101e00b846701da 0x105c00b83df06d9 0x20541c5840686db)) (q (w 0x20541b884950832 0x25e4230874687bf 0x16a2203c56512ce 0xdb41dd84f90f0e) (w 0x2054076837108ce 0xe641b8849507be 0xdc61de846a86db 0x119c1b680131589)))) (q (q (q (w 0xdb400987c9102a 0x101a1b6c815082e 0xdb44b788190716 0x121a1b6c8150832) (w 0x13ac1b6438b88de 0xdb623384f508ce 0x1064444839d1161 0xdb423086b68733)) (q (w 0xf7e20b878286db 0xef2203c89713a5 0xefe1df83bb12b2 0x106420b871706c9) (w 0x106c47f8b4888c3 0xdb440a85ab0b4a 0x259c40c8565093a 0x106423383b109ea))) (q (q (w 0x1dc62d436d902a 0x119e0ab88228763 0x1a8c35e8c050eb1 0x1b5c59386dc892b) (w 0xd92251c6430daa 0x5c50745658e1e 0xcb22d2c351069e 0x153435d45a985da)) (q (w 0x17ee1b685ac8b57 0x1db234ec8590d59 0x1d2a351c5b50b5e 0x1e1e3b3872d08be) (w 0x1d0a3dbcd210e95 0x218c369481599fe 0x256c32148198d56 0x1b3c36586d50dba))))) (q (q (q (q (w 0x1e1e3db87869047 0x1b9c3758b250de5 0x33e23dbc6ed0c8a 0x254c197482d86da) (w 0x16bc2d8876a90b3 0x54c0a685f89103 0x18b42648532910f 0x14ce0a489c70c66)) (q (w 0x1dfc0a280750c15 0x1dfe1b687d506da 0x1c8a3eac54d0d0d 0x1ba2447c72b0a92) (w 0x30a244bc6ad0aae 0xc4c4a748b186da 0x247e15287b291f7 0x106c2d9872b0c52))) (q (q (w 0x24ce39686e30832 0x272431481570c91 0x2556371841b082e 0x16b4624851f17e9) (w 0x25be0a6864c92cf 0x25c632281490c45 0x14cc4bcc1510c31 0x192451b88268a67)) (q (w 0x24da413c7250e5a 0x31242d6493786da 0x259e1b689668b5b 0x16bc3a4851f0cad) (w 0xdb4514496792ce 0xdcc2d5876492fb 0x54437045ab86da 0x1fc0a68b5c92ff)))) (q (q (q (w 0x26461b6865b0ca2 0x1d942d785ab1231 0x35423949938cb6 0x26de32d86ea9367) (w 0x16ea4e5c5491231 0x152437445bb9322 0x83443149d38de2 0x1bb442486ea93bf)) (q (w 0x1c8c2ab86b293c7 0x1e2e05b878a93ef 0x1bb2500c2b715f9 0x1af2501c5b10b66) (w 0x1dca504c7590aae 0x25544994a138d46 0x13a42dd87b69267 0xdb42778933088a))) (q (q (w 0x193415284668b77 0x16ec3a4862d0dce 0x119e582841b0832 0x13b42198991136d) (w 0x2f022ddc36d09ce 0x18d432982a502ae 0x1ba23dbc6ed0ed6 0x25563fd86f11396)) (q (w 0x14cc3b2891f0c65 0x247e0a689788a67 0x247c4a4820b0a59 0x255417988490a66) (w 0x1fec20d85bb0f6e 0x1eca296c36d0832 0x1b9c32682a502ae 0x24cc29687490c5a))))))) (q (q (q (q (q (q (w 0x10643fd841b088a 0x209a233cb0508ce 0x259a296c2c90f7a 0x1d243a185af06e6) (w 0x1114277852d1326 0x13dc21984190f7a 0x14b61b682c908ce 0x1cac44785af1231)) (q (w 0xdcc62245338e3e 0x147c3b245bb86da 0x22042d784e70cae 0x1e22299c5330b76) (w 0x14cc3a487410b5e 0x10642338b050a5a 0xdb416487bd088a 0x14b62a4875888cf))) (q (q (w 0xbe2299c2191511 0x1a8c3c442f9857a 0x1e1c27784e70ebe 0x111420c8b050ee6) (w 0xdb423382c90f7a 0x1dcc65a875e88cf 0x341c3ab45bb8ece 0x1b8c0a986068f0f)) (q (w 0x1b8c2db872a8f67 0x1d9408982348f6f 0x8d61b685b70cae 0x209e3a485b70dcd) (w 0x20164028ba30dd9 0x10ce1b688530865 0x5023cdc79b1421 0x14b43b5414186da)))) (q (q (q (w 0x212606981408a5b 0x24ce39585b50e4d 0x25263b285b50ec1 0x25563a485b50e89) (w 0x259e3ae85b50eb1 0x25e62da83b90c29 0x119a4c8c0d50281 0x122c23e44678926)) (q (w 0x264e1138a888917 0x106c06988dd0c4d 0x3400985ef0fde 0x2eaa46ec36d002e) (w 0x237422a89b78832 0x16dc379446788ce 0x1a1a3fdc7fb0ee6 0x1b2c36a84e91972))) (q (q (w 0x92c26948dd8ff6 0x1a1c3ab49cb8bc2 0x261413c8b590302 0x1baa50bc79f12a6) (w 0x8c450b86e30d0e 0x1e7c21f810d05ce 0x285e1b682ed088a 0x1b8c375889d0c89)) (q (w 0x254c48f832e9453 0x12f44e58a171452 0x11f449584ed07a6 0x106c22d88dd09d2) (w 0x2a14233844507de 0x1b1246ec4ff0ff6 0x216461444a38946 0x302242cc36d0ff6))))) (q (q (q (q (w 0x26165db89850f1e 0x1dac32989150c69 0x32643fd89e3131e 0x21644c28a28922b) (w 0x223421b4859888a 0x2c3402a816503a6 0x24541768b2b05ce 0x116c27f88590496)) (q (w 0x119c25184f7097a 0x216646e8a85088a 0x216448ac91f12e1 0x247e5e9864890b3) (w 0xdb43cf843f0222 0x25c634189ca887f 0x11f449583d3087e 0x128c27f87fb10b2))) (q (q (w 0x10fe222846711ba 0x10fa251c93d0e59 0x17ea21fc4110836 0x1fec2338cb90f7a) (w 0x311242cc43f09de 0x1f4246ec36d0ff6 0x14944528409161a 0x92c4e584d30986)) (q (w 0x104442c84f311ba 0x18ea269c43f09de 0x1dcc379841b0a5e 0x139c2698573183a) (w 0x2a1421f84f3097a 0x19640a686f2887f 0x14be20d891489a7 0x2f3c35b443f887e)))) (q (q (q (w 0x13a423e841112e2 0x1d2423386cf0e96 0x216621f86e70c9a 0x55c46ec41b0c59) (w 0x10fc373864d10b2 0x193417f8445102a 0x205621f86e70e96 0x13cc25e814d131d)) (q (w 0xbfc40a84e70e8a 0x10fc3a5864d0dce 0x208a21fca850ff6 0x1e9c48f481588ce) (w 0x142a42ccc991047 0x7e2488ca971222 0x216464c85af1712 0x8b451588df0f3e))) (q (q (w 0xf4c20d8911040a 0x116c495839b0742 0x29c425e85630822 0x205454284ed09d2) (w 0x13fc2fd439b887e 0x10f4236892a8ac7 0x16ac63d87d7070e 0x13fc222856318c2)) (q (w 0xbde1b682f70822 0xbdc21ec8811425 0x208c2dd872c85ef 0x10443cf892b07a6) (w 0x10f417b804508fa 0xdb421f88150736 0x16bc02285ac85ef 0x13fc17b874b0e92)))))) (q (q (q (q (q (w 0x311217bc36d087e 0x10f4022836d087a 0x5244c8439b86da 0x44420d863b08db) (w 0xe6c2b986590d86 0x10fc273843d008a 0xe6e1b682f709de 0x127420d88ff0c59)) (q (w 0x1d243a087450d6e 0x10f4022879f0736 0x10fc17b84ef09ce 0x1dc1d742f786da) (w 0x1b8c3758603070e 0x16cc373439b86da 0x1e9c32443af8e96 0xbde20c82f6887f))) (q (q (w 0x17fa2b1ca3f03ed 0x3da2d5c60d0302 0xba417382470386 0x50e1b681428b5b) (w 0x16ee0c980ef113d 0xbda40ac11b02d1 0x47440a42f7960a 0x4a2411c2e7102b)) (q (w 0x1bca42cc11d0236 0x592440ca03147a 0x54c46d48ff8396 0x1d640c086bc923f) (w 0x24f627387449257 0x50a4b8c49305ed 0xdb4474498580fe 0x180c1cb8a1e91d3)))) (q (q (q (w 0x278e06a8a2e9397 0x280e319857d0c59 0x19f244dc89b0bbd 0x17fa509c3071212) (w 0x69c2f64a1791b6 0x28de5878ca89453 0x2caa0a2c36d0289 0x50251dc9c100aa)) (q (w 0x10241454a3d922a 0x306c60286968813 0x1f5438584ef09e6 0x231c32f86e10b6e) (w 0x8c40068013002e 0x1c5c1a8834f0a52 0x291620d85de8fab 0x14842c985310faa))) (q (q (w 0x1b244db8b95118e 0xd441a786ff0dee 0x1dba233c46712e2 0x1b023eac54d0aa6) (w 0x25c63ea86bf0a8e 0xa4450280ed02c9 0xffe1b683fe936f 0x11020a3c36d028d)) (q (w 0xdb4201444186da 0x10161b684048807 0x110a200c36d0801 0xdb41d5444386da) (w 0xeb61b683ac8757 0x29f240bc36d102d 0xdb447e4a4d86da 0x29561b68ad091fb))))) (q (q (q (q (w 0x245a177c36d05dd 0xdb44bd491786da 0x29f61b68b7a92f7 0x2482542c36d16b9) (w 0xdb4468492186da 0x1e261b6878891a3 0x158254bc36d1995 0xdb45b5456186da)) (q (w 0x2b1e1b68ca49587 0xdca45dc36d1175 0xdb4022437386da 0x18e1b68062808b) (w 0x5021b6c10d0885 0x23ec5214ad18222 0x50a47dcb6906fe 0x278c35f4add821e))) (q (q (w 0x2bae3528c0115cf 0x5cc25482bf0c7d 0x2bae57584a98a76 0x18dc57588fb0b9d) (w 0x13ac3948d2d157e 0x12a625484ed09d2 0x1a9427388fb022d 0x12a429d877109da)) (q (w 0x140e281893e8953 0x12a437785b30ee2 0xd4468b44a98e26 0x14c426c836511f7) (w 0x168c2004aeb923a 0x1cf42d986e495df 0x1ab406c840095eb 0x2c065bc840095fb)))) (q (q (q (w 0x2c1e31185b30c75 0x2c763af85b30dd1 0x1064592ca711281 0x10262048526964f) (w 0x149e38d85b30dc1 0x100a49bc44b126d 0x2d262d18b2d81b2 0xcfa5aac18104fd)) (q (w 0x141e293846b0a0e 0x24da5accb790289 0x28fc2324937870e 0x2bac28389a696bb) (w 0x141e59385690852 0x2bae39685b30dc5 0x141e25484230a0d 0x16cc32c81571931))) (q (q (w 0x310a0abcb81075e 0x55c1cd82250456 0xda429a85670a16 0x13b457589411702) (w 0xebc27584e714e2 0xe842748b1d15ea 0x10b41ec89c9160e 0x141c25484230852)) (q (w 0x44c16b41578a4e 0x55c27582f6844b 0x11a429385070952 0x139428541578a0e) (w 0x512115c171034e 0x113459242f781a6 0x31aa1cdc4190a62 0x22ac6214527950a)))))))) (q (q (q (q (q (q (q (w 0x2da44a085350ad2 0x12a41cd815714e2 0xe6e28384190846 0x2d22283c5a30805) (w 0xda420145b386d2 0x5042398b7495d7 0x2c960398144963b 0x1822593c8630e65)) (q (w 0x2a7c5e44b4980e6 0x30942d8868c953f 0x2d9615f82bb16c7 0x26c222ec45d0e6d) (w 0x2dae54883070576 0x2dac15d81c30ce9 0x2dae39e8a911532 0x2e025b7c9f30ca9))) (q (q (w 0x4442364b7589ee 0x2e8420c87d496f7 0x2e2e20c86708fab 0x4340a04ba189d2) (w 0x2eae27c8b809747 0x5125d6c20d16e9 0x263c5ba4bb380de 0x2f2627a86709777)) (q (w 0xff41d64bcf8832 0x1fc5d08769162e 0x18da1d6cbcf0e52 0x1ca464483fd885a) (w 0x18da5e9c739179e 0x2f4c0a8814d16de 0x54c1d64bd38e26 0x106439c8bd30c26)))) (q (q (q (w 0x2f4e06988e8875b 0x3a21d6c3ad16e9 0xcfc422820502f2 0x13dc35282b1093e) (w 0xeb43ea86bf0dde 0x290a5eecbcf0e52 0x2ab424f833f03ce 0xc1c64b4bdf8562)) (q (w 0x5e45e9828e97c7 0x2eb40a7807f03f2 0x1a945ee8bdf0c26 0x2f3c39482b109ee) (w 0x10b431b8ba10ed2 0x1f5435f83ad0dde 0x106c2e143ad9716 0x13a466145c3875a))) (q (q (w 0x2a2c5ba4b8b875a 0x1bbc15281511986 0x1f5435f85a306e6 0x170c31b83ad0ede) (w 0x2cf21d6cb8b0ed2 0x13b43b442418482 0x1c00780f28b87 0x7c0ce81da8fab)) (q (w 0x7e40fb80a7008e 0xcc412f81450286 0x29e03f801f8666 0x290a0cec3ad0bf5) (w 0xc5c189812b10e6 0x97e1138a4283b7 0x21ce15e82b91485 0x28a59ec7770269))))) (q (q (q (q (w 0x1bc0a34b8b8eee 0xe601c8a429743 0x4ca12fc25f067d 0x17ea047c08f066a) (w 0x4b404d41338b6a 0x4b64e4838308d2 0x1a945d6c07f028d 0x2ea64f387291752)) (q (w 0xc4c0ed81ad1485 0x1c4c086812d1752 0x19fc01885e4825b 0x290c12981a10182) (w 0x4dc02e80950626 0x1a2c1f983e9026a 0x222439c846b151a 0x1dbc2da83730d7e))) (q (q (w 0xc6389896507b2 0x115402ec5010bf5 0x3d4414812d0062 0x35c1d685b506e6) (w 0x1dbc31b88890e72 0xc6389896507b2 0xf3c05083831271 0x22240188769045a)) (q (w 0xc6389896507b2 0x139c285895109c9 0x24e4235838108aa 0xcf204ac22d079e) (w 0x51a07ac0a30262 0x9a4047812d821a 0xe0c07a82271486 0x1ce406b893908d6)))) (q (q (q (w 0x20a4018806f0c6e 0x2543b485b506e6 0x25941ec876f1112 0x4b409a408f8e26) (w 0x2a34048877707e6 0x35c018806f011e 0x259444486370e72 0x16d40ce40318e26)) (q (w 0x329c280876f0ed2 0xc4389896507b2 0x259444483d9012a 0x53c30940318e26) (w 0x142a018c6370062 0x7b443c408f8b2a 0xc601885ce8123 0xb5416b8bfb03f1))) (q (q (w 0x256388875116da 0x2444116814b0c25 0xf544e483a10caa 0x2aec389846b085a) (w 0x52c32a40f58062 0x3d4212888a825b 0xf207ac0310e26 0x290c136810b0046)) (q (w 0x25408a87468047 0x2e1c23586bf0776 0x14fc09783730db2 0x1dbc32a85b511f2) (w 0xf54352810b0296 0x8640d48613085a 0xc43898173044e 0xcfc10280f50ed2)))))) (q (q (q (q (q (w 0x179201ec33b05da 0xb5c06081b500b6 0x220c01b83e30242 0x10ac21286130046) (w 0x43c0a5841b07aa 0x1b6432a8b870216 0xc4c18a826304da 0x79c01e8a431a5a)) (q (w 0x1c4c19f833b05da 0x4b430940238062 0x21cc19a822114ca 0xc4083871307aa) (w 0x184c5c58882807b 0x7b418b86550296 0x1c4c084803d067a 0x8e018802310e6))) (q (q (w 0x52c3098ba10131 0xc5c36c8655021e 0xf419e830303da 0x34c01888730206) (w 0x13c4394403d8046 0x43c0a3811700fe 0x34b418a86d90ee2 0x290411386a51486)) (q (w 0xc9c32a814b0c26 0xcec0f3802301a6 0x25202dc03d067e 0xeec1cf8b3d021a) (w 0xdcc22986bf08d6 0x10b41ea81010d4a 0x290c3b882190b62 0x27bc18d86d9170e)))) (q (q (q (w 0x79c02d89f311f2 0xcfc19d820505da 0xc43898023007a 0x1bba011c0f50ed2) (w 0xc6309802302a6 0x8c377814d16dd 0x25a018c0310e26 0x18da01ec455063a)) (q (w 0x8c377803102a2 0xc62798b808047 0x474174804f0271 0x16e03f8b8c809f) (w 0x1044389841907bd 0x25e56485fa812b 0x1da2022c42d0089 0x3d6564820b09ce))) (q (q (w 0x11e2080c2250ca9 0x92459d41039646 0x63c1248162822f 0xe3a096c28f0516) (w 0x17ea097c3b509e2 0x7b405141318af2 0x111422041a983ce 0x8964c28b8083b7)) (q (w 0x55a136c3870885 0x2c1c20c8af513c2 0xebc44087fb085a 0x1064275880482af) (w 0x1b6c2db86c4863b 0x1bbc2db876e871f 0x1da42dc86ee875f 0xfce52b89b087bf))))) (q (q (q (q (w 0x14fe61285b914a1 0x110a2e7c8d50d79 0x10a440245e58b42 0x1d942db86ea8cff) (w 0x1fee275867e8d17 0x20a62f885b70cc9 0x15942dc86e106c9 0x14fc15a8afc9103)) (q (w 0x14fe40285a304ce 0xa3a448c5a31121 0x126c44886ad10de 0x137c29f89270ada) (w 0x1144402859b0b2e 0x25dc1eb86e902ae 0x2a3c1ef83d708de 0x1ba409186eb08fa))) (q (q (w 0xe9c2d185a109e2 0x1fec211888102ae 0x188c373831d0dca 0x13ac402842d0b72) (w 0x27841ef449b89ea 0x13d4278847d151e 0x126c39b87450c6a 0x13ac4028423085a)) (q (w 0x1d1218ec31d02ae 0x188a24dc6e70b72 0x1cda26fc6350b72 0x1b9229fc6e50b72) (w 0xf6434547fb8ffe 0xf643db468b8e16 0xeba3ffc31d0dee 0x1c1c1ec43af8952)))) (q (q (q (w 0x12a637485b70eba 0x3400980171051 0x16dc40583aa9053 0x21bc5ce83aa90df) (w 0x139c3458827070e 0xedc18e84230ffe 0x13b45c083cf0786 0x13a45da84a890df)) (q (w 0x5c37d801900ee 0x1ffc445800d0026 0x13b45c083cf076e 0x201c2db83c308c2) (w 0x13f41e481570b06 0x1684203446190de 0x1a2c3ff8827070e 0xd8c2738935098e))) (q (q (w 0x1ab2203c42302ae 0x1b02403c62301b2 0x201c2db863901b2 0x26ec27484a8900f) (w 0xebc20887fb0ffe 0xd8c2118827080e 0x1a764a9869c880f 0x12a43fd89bb104d)) (q (w 0x20a418e87b71112 0x24e22880928953 0x55c04984e90951 0x26ec60d4093875e) (w 0x3437d84e90dfe 0x10641d787ff07b2 0xd6c49f43af8126 0x24c2308157075e))))))) (q (q (q (q (q (q (w 0xebe230846a8127 0x12a63ae85b70dd1 0x158a3ffcb5d0c45 0x8d4285831d040a) (w 0x201c463838f037a 0x2e041ff840307a6 0xda44a0858f09da 0x1fec274847d0952)) (q (w 0x139c1c088270d16 0x114422a84930856 0x20a41d784450f92 0x24c286839b0f6e) (w 0x55c2d18461080e 0x25a45474093863a 0x16e43ac4235923a 0x35c26f438f8dd2))) (q (q (w 0x201420c853f085a 0x54464443af8126 0xf5c1d78400880f 0x201420c853f0b46) (w 0x8d41ef43af8126 0x114420c85a1075e 0x19fc40284231102 0x8d61c381570126)) (q (w 0x126a1d7c48f08f9 0x1c9a11ac093046a 0xc7618e86e30b72 0x126c4dd84ef071d) (w 0x1d8426a891d07be 0x114420c853f0b72 0x19fc40284231102 0x24c18e823502ae)))) (q (q (q (w 0xf7c4f086e6871f 0xe3c37584d5123a 0x2204228831d046a 0x10b4211853f09be) (w 0x24c402867f0832 0x1dc1d5409382ae 0x1c2a11ac38702af 0x5c00c431d89ce)) (q (w 0x1cc0a140198026 0xf7e43e8818871f 0x17ea230c0930bf5 0x2c74367448f8aee) (w 0x15ec2fd449b905a 0x137e0a889428953 0x1cb229fcc6f0ebd 0xc3c4dc45638b62))) (q (q (w 0x51c1fd8b8c8af7 0x19fe4778bcc87f7 0x2ba345c8850b39 0x15cc4c140af893e) (w 0x1fee3ce85fa8f6f 0x21604280370141 0xabc402c1490c55 0xf34116864b067e)) (q (w 0x2012403c07d0042 0x19d4402c64b057a 0x265444c833f060a 0xd84403822d18e6) (w 0x524022862a900f 0x1cf42d8864b0042 0x201c1e682970e6e 0x2ab468c8674808b))))) (q (q (q (q (w 0x1cf214bc04518e6 0x1cec37d803d128e 0x1ad40a4864b0e5e 0xaec15c862b1132) (w 0xa5c02283010676 0xcfc1828804807b 0xf433a8227067a 0x302a01ec04518e6)) (q (w 0xf41b0404588a6 0xc1434c88f8807b 0x1cdc2da83730042 0x1cec23589a7073e) (w 0x10b421283d5174a 0x54c37281270df6 0x192a14bc03d0c12 0xf430482970296))) (q (q (w 0xa5c0a7862a852f 0x29ca01ec03d0c12 0x19d461889b103d6 0x16c439d873d0576) (w 0xa5e0d380210b6a 0xd8655d89c91a49 0xf3601e806f0285 0x1be43398731003d)) (q (w 0x99c3494673807a 0x1a6627a871c8d27 0x1cc637d89131295 0x28ba402c2bb1855) (w 0x13d438e842d16f2 0x308427b8b81007a 0x28bc38e48078f3a 0xc0418186749033)))) (q (q (q (w 0x20a62b885fa904f 0x1cf2416c5b10bf5 0x21f6183886f922e 0x21f4049898f0dc9) (w 0x13dc34d84ef0e6a 0x84403803d05da 0x245c398873c9103 0x220440384ef0e6a)) (q (w 0x220640385fa8e63 0x1cba442c03d16b1 0x1cd439d81330afa 0x1cba398c731100e) (w 0x2f41f24891919a 0x19fe33f82e6919b 0x137a398c4ef0e61 0x209c19d44df8416))) (q (q (w 0x1f745454913844e 0x250e01e8a8a926b 0x2d24489c913067d 0x10b449a49478d36) (w 0x24c37284df0c56 0x1ad401e8021128e 0x82c43149358d36 0x244c34d86b50dca)) (q (w 0x24d445189350042 0x228e34d86b50302 0x23e43258a070e5d 0x1a6c5a48021007a) (w 0x19ca49ac0211226 0x24d4372820b0126 0x1fc34c46738d36 0x228c399869b0ce6)))))) (q (q (q (q (q (w 0x220c21587c88ce7 0xa4c4a1869a8d33 0x31cc3f148a38ce6 0x504086883c926b) (w 0xcf463982270cea 0x24d45bc8307007a 0x19cc2c188a30dca 0xf40a249358042)) (q (w 0x2cd24a1c69b1692 0x2c9a4a3c3f303ca 0xae43f189470e62 0x8344a18b790582) (w 0x1ad449a86091692 0xc1c2c186730d36 0x19ce01088a30dca 0x77c0f58a7307e5))) (q (q (w 0xae615c8bd09147 0x220249ac673177d 0x24d4339873d0b62 0x83c12e855e8ce7) (w 0x1cec24e83330422 0xf411880a90ff2 0x11f42b8873d0e72 0x9f427987330e6a)) (q (w 0x83e16485fb04f2 0x1f7414c842d0c55 0x1ad439c8731041e 0x24c0108673100e) (w 0x30dc2fd420f8dca 0x19cc40384f304bb 0x83e107850d0126 0xc1c5b582970675)))) (q (q (q (w 0x16c42da873d0e76 0x210214bc0210ce6 0xcec19e87db116a 0x1cd4403887c8abf) (w 0x21ba420c20f0042 0x201c39a88410abe 0x83c010867309fa 0xf3608683cc841f)) (q (w 0x83e33984f3041d 0xce22afc4f30ce5 0x127443f8219121e 0x1cec29585390b6a) (w 0x13f440387f914f6 0x157c398847d0e66 0x19cc01082e50386 0x157c39a880710de))) (q (q (w 0x91c52382028e63 0x1bec39882e10176 0x83c0bc80210ce6 0xa5c12e420f879a) (w 0x157c403820f052f 0xae4436862a841f 0x16b410c83390526 0xb9c11888070d6a)) (q (w 0x19cc10782e90386 0x157c40382970042 0x201c2af873510fa 0x14f453d420f8042) (w 0x201c448429782ea 0x19cc5e3820f0126 0xae61e38b34841f 0x2bc21e6c20f17d5))))) (q (q (q (q (w 0xa6c46745438a86 0x1cdc273825c8abf 0x2f6a12ec807041e 0x1cec4c08b69104e) (w 0x20422d6c0930b5e 0xf1c52b883d09a2 0x244c5a488848c57 0xf3434d89ed0c56)) (q (w 0x16b439e83071876 0x24c10787370042 0x154536462b84ba 0x8a40e98339001e) (w 0x2cd433a89b109a2 0x14ec61d83070c56 0x97404985ad0e7a 0x83c39b8021079a))) (q (q (w 0x1346183833c84bb 0x83c39b82290042 0x2604010462b8cea 0x296a339c20f0e6e) (w 0x1cc643d852514c6 0x19cc31582470a72 0x18ae010825d060e 0x19ce531824714b9)) (q (w 0x1cee1498c270fb9 0x2046173881105c9 0x974107873b0e6d 0x21d4408473b8c56) (w 0x215c01088070d6a 0x2e540c086750e76 0x13a42738a710e66 0x1ad401e83cd0d36)))) (q (q (q (w 0x8412e820f0e6e 0xf3631586e50126 0xb9c29488ef07c9 0x96612c850a87cb) (w 0x1ccc0c0887507c9 0x1a6c3ee84e914e2 0x270c2768a730a6e 0x1ad41e6830f09b6)) (q (w 0x9741078737100e 0x233212ec62b0042 0x20a439a43cd87d6 0x1cf42d6880709ce) (w 0x84107873704ba 0x29c462b88108043 0x83e123817509ce 0xcba12ecc2d0ddd))) (q (q (w 0x277435b43e58d3a 0xcec0d38c308b5b 0x44c473462b867a 0x1ad619384608ceb) (w 0xffa399c39f0269 0xea4220435786ae 0x10a439b89550a0e 0xea622285a1082e)) (q (w 0x1c3c22a8bf30879 0x113c1d4450788d6 0x231431a43a98856 0x10f4216844f938e) (w 0x1c3c1d487c90e77 0x124c21e43a9977a 0x1cda3eec70f0832 0x1cee5de87dd0e76))))))))) (q (q (q (q (q (q (q (q (w 0x1c9c39d87c7089d 0x1cdc3878bbd0752 0xedc23585070fba 0x113e45580928753) (w 0x219239dc2ed05ad 0x262c39b47dd829a 0x11bc28b83d307ae 0x207427987450ec2)) (q (w 0x17a4118876919b6 0x1d644fe82e51656 0x63c38787a90322 0x14b460b85fa8a2f) (w 0x21fc56c82970126 0x145c0e681c303fa 0x309228bc1910312 0x145c403c30b061e))) (q (q (w 0x99c14545178312 0x20760c48b11184a 0xb740a68ad70515 0xc0c37685170eda) (w 0x209e40e830d0ca6 0x336c3b488170ed9 0x7843768827114a 0x145c0c8881d0606)) (q (w 0x63c38787a8902f 0xb4421e47a9902e 0xa04279876112f6 0x2cac0c887690eb2) (w 0x10f2140c517102e 0x17a240ec0930562 0x2c22413c11b023a 0x70c14048418386)))) (q (q (q (w 0xa0640b88410516 0x298c3b58b19159d 0xa9c13582ab0dda 0x112c09686530eda) (w 0x1fac2f48745183a 0x1c3c1408b11184a 0x205c28b876d0312 0x63c3d488270ca6)) (q (w 0xa0658f80b4825b 0x13cc66d848f0ec1 0xdca28bc76909ee 0xc1c40e47a98562) (w 0x134421e47eb8126 0x8fc1248a4706e6 0x1346096891b0e1e 0x145a171c2e30b89))) (q (q (w 0x4b444f84d10126 0xaa41598c2489a3 0x4b426882908b8b 0x305c1568460825b) (w 0x309427984f70a5a 0x205e0a8814489a3 0x20f240ec1cb14ad 0x26dc39b815111ea)) (q (w 0xa9c376881d14ae 0xa0c142870f09a2 0xa162e28635025a 0xa1415582b51849) (w 0xb941768b9a850b 0x70c09682830526 0xac43768093050a 0x145a268c2b70c6a))))) (q (q (q (q (w 0x13443f5830f0d06 0xa0c14281c305ca 0x13461448285825a 0x1bb428bc14d0281) (w 0xc042e88c248fd7 0x63c41386530fd6 0xbac08684d10312 0x1346096828501a6)) (q (w 0x18e03183070879 0x1d842bb8cd70bf5 0x18c049876909e6 0x18e268824b09ee) (w 0x194c1018a470fd5 0xb94387885b00a2 0x80a268c2e9021a 0x1344506802705c6))) (q (q (w 0x8fc14384f709e6 0x18c1728b2b0462 0x4b4069870f022e 0x1a7c23e88c680c7) (w 0x72c0e6895d0322 0x10f43db874485c7 0x8fc16d89db0eda 0x13e410082890e4e)) (q (w 0x7340e182e319ae 0x18e142812d00c6 0x2cbc17181170bd1 0x1da22e8c285025a) (w 0x123e2e88761091e 0x1fae07680ef0bd1 0x15442798093091d 0x1da409687eb0e6e)))) (q (q (q (w 0x9bc612448f8ba2 0xa240c48ae50502 0x4b43878a0d0bd2 0xa061428063138a) (w 0x291c59082db0405 0x9c144823f1622 0x271414080090056 0x18c142812d0e1e)) (q (w 0x15dc2894027891e 0x1d6466d84f30ec2 0x14ac14482310ed2 0x512140c28512ba) (w 0x184454486ed02a6 0x6ac101806f0102 0x34c27b82810ada 0x18c01381cb025a))) (q (q (w 0x5345d94081850a 0x79c32986ed0406 0x2045888b29138a 0x72c09680d305ba) (w 0x2061428289004e 0x2040e5800f09a1 0x8fc013812d01a6 0x194a040c2850512)) (q (w 0xbac086811d0a2e 0xa1c01381cb01a6 0x4b63768081025a 0x271457288d91849) (w 0x72c0408189025a 0x9e1428063004e 0x1b12031c96f0dcd 0xd32040c6db0536)))))) (q (q (q (q (q (w 0x195a096c3c10856 0x1182140c6f1029a 0x13fc216841b195a 0xde2142c7c709e2) (w 0x26c1da84f5006e 0x2a7c18089ec8137 0xdcc5c084f107be 0x1bc27a842d087a)) (q (w 0x106c1ea83a30136 0x279c1138221045a 0x13e409689f3050a 0x26e3e383c1040a) (w 0x4b63a281150dad 0xa160f7859509c9 0x297a1a6c5530bf5 0x325c19f4379897e))) (q (q (w 0x277a1efc2b1093e 0xeb435a448f80e6 0x1da41cd876e89a3 0xcc2272c5b10b5e) (w 0x168403f81f7059a 0x28c025806c859b 0x82c166404b8142 0x88c1148a4280db)) (q (w 0x69c1358a42859b 0x292a289c33d0676 0x1f4a2bbca430af2 0x2b2403f859589e2) (w 0x115432a814d140e 0x1a922e8c5790a02 0x1154235481d89e6 0x1afc06c81449083)))) (q (q (q (w 0x2541ec873906e6 0x2b2422880230b42 0x140438987d300fe 0x2542e8825c812b) (w 0x13c456440958e8e 0x1a142d080a68ba3 0x1f4c01187510e22 0x1cc00f40a781ea)) (q (w 0x9742e880a681eb 0x11ac2788094814f 0x2b24389869918fe 0x10ec0a140958a02) (w 0x1f4c58b8b6d0756 0x8c3a380950ba2 0x25656484e70ed2 0x29c389877712d9))) (q (q (w 0x174604a850118ee 0x11345468a150679 0x1a14289887a8d0b 0x139c04a85d109ae) (w 0x31dc0f880a7060e 0x207428087131592 0x13d43ad40959592 0x144e05d8bb8814f)) (q (w 0xc1c2d087a907e5 0x1e0a2e8c50118ee 0x292a342c4250856 0xae2388c2ad054e) (w 0xc1c2bb82bf097e 0x2b2463b81c90a02 0x15dc25f83c68aef 0xc1c19d8ac90a02))))) (q (q (q (q (w 0xcec2e8850118ee 0x15de2808c77060e 0x1a64305815301e9 0x1bf439f86ff0b42) (w 0x1d1410585010cee 0x97404a85791152 0x140640d8b810aee 0x1fc2d086fd003d)) (q (w 0x15dc12e81510416 0x1cfc33b881b1702 0x2542bc850118fe 0x15e449e8ac90b2a) (w 0x17ea04acac9012a 0x92459c425d8ce2 0x15de04a85fa8a03 0x1c7c39485150e39))) (q (q (w 0x1c8c54d871c8af3 0x25438f87290e4a 0x15441d645958ce2 0x24c04a825c8ba3) (w 0x1d46141833e8e73 0x1d463a88be3093d 0x13d434d8bcb1031 0x1fd433885d109ee)) (q (w 0x245234dc0930bf6 0x34c34d47a997e6 0x249428080ef0ea2 0x15ec4ab469b8496) (w 0x129c252800b0f92 0x15ea3e9c00d04e6 0x1f4c39c457b88a2 0xa1c11f824b0d36)))) (q (q (q (w 0x14043a8802d01de 0x1a6e00683d8805b 0x167416d839508f1 0x1a6c1b1845109aa) (w 0x19c4049805c872b 0x1d4401684ef072a 0xb6125850101de 0x2e043d48a2f0b29)) (q (w 0x150c27684eb0a0a 0x8fc12582310c7e 0x3bc073800d01a6 0x139c28087510506) (w 0x340168503005a 0x10b448a402d8a02 0x1da446886ee80bb 0x40e0e781028507))) (q (q (w 0x2d021cac5d10e39 0x2cfc1684479856a 0x3dc15a8479051e 0xb46016823f0496) (w 0x265a23cc5d10d0d 0x330c2fd42438486 0x67c5148ab88a03 0x14161de8bf28a07)) (q (w 0x1aca2a1c6b10d66 0x20f443f459589d6 0x87419f463f8342 0x4542168b668d0f) (w 0x1a6e1fc87970aaa 0xf7e24f830707bd 0xa2c4e281891621 0x15544164739851e))))))) (q (q (q (q (q (q (w 0x1c8c1bb872d0e3a 0x2adc47084f90e4e 0x63c1328ab101ee 0xa2c5748a110312) (w 0x1d461b982b1051e 0x2b923d4c2311595 0x307c3d48aa91096 0x1cb432482ed09e6)) (q (w 0x2adc16c833911c2 0x1b2c1b982b1042a 0x2d5c137849e85b3 0xdcc158818915ca) (w 0x13dc25642d985b2 0x291c132856d0702 0x2dc37b82b10432 0xb6419f83731552))) (q (q (w 0xb663a883730562 0xb623a8c69b1935 0x23cc19f42d989f2 0xac1b982b109ea) (w 0xcfc0f38b148f53 0x79c6a047d3955a 0x2ab424f833f193a 0xdcc3facaa90562)) (q (w 0x206e29885109033 0x11dc38784c90e15 0x162c2c4844508d6 0x1b7451087668993) (w 0x2d842958c3f0992 0x32740d584f10ada 0x127c19f839305da 0x1ea455482311032)))) (q (q (q (w 0x13265c083730562 0x67c2c4c1e701ed 0x328c325458b867e 0x162a2fcc5f90c32) (w 0xa2c147849f04c6 0x132626483730562 0x3da2c5c31b093d 0x192e55685eb1706)) (q (w 0x1ea619f819f0725 0xcfc55682630b11 0x4d22c4c2b1093e 0x2fcc1cf82d5021a) (w 0x1cb419189c90aea 0x108c21483d9019e 0x79c0d5824d16c2 0xe4c3d482ed193a))) (q (q (w 0x1b2c37b82b1093e 0xdcc16c84c9085a 0xac419f40cf8462 0xc8c63180ce8647) (w 0x30e2067c2d906e6 0x319c0678aa902f2 0xb645c084c906e6 0x1744098871e819f)) (q (w 0x102420c87290e3a 0x2d5c13786930922 0x2ab42c481e708f6 0x33c24f833f0fea) (w 0xdcc15882d90992 0x2e0c3e9849e819f 0x1c9c2d8872d05b3 0x13d423d44098562))))) (q (q (q (q (w 0x11ee1588687067e 0x102216cc2b105b1 0x2aa4145802b08f6 0x2bca015c0cf0562) (w 0x17ac204cc250b6a 0x11ee21e8aad1706 0x124618c822111c9 0x33c23d85890055)) (q (w 0xac0c487a88057 0x6ac19f44c9855a 0x132455c8b610b13 0x1c9a264c2ad02e6) (w 0xef428345638ac6 0x1c6c28245078e1e 0x108c2b185070b62 0x5cc06784c90f86))) (q (q (w 0x217425044c9855a 0x13c427c84a19702 0xcfa282c5b50c2a 0x2e040de8073106a) (w 0x184427884f91292 0x132449985050dae 0x132601580cf055a 0x317c18c8073106d)) (q (w 0x2e042788c250c22 0x1852282c43d19a6 0x13c428285b50942 0xac067893309f2) (w 0xe3c5c044a18992 0x13e41c9438f8c22 0x13d465582568a0b 0x95a283c2b119a6)))) (q (q (q (w 0x6f4539872509de 0x28ac47281f719da 0x1b2c5ab8c670632 0xac5c08cd30a0e) (w 0x141e25082b10992 0x2d5c343c53d189d 0x13cc27c82b1156e 0x141e25084c90a0e)) (q (w 0xac428385050ac5 0x33c01584c90942 0xa9c422833a8057 0x12862d7868c819f) (w 0x2b742fc44c995e6 0x139627287708a0b 0x14160a2850516ed 0x2d5a283c4eb0055))) (q (q (w 0xac3dd880d1706 0x16bc39545f98a0e 0x2d5a3e9c3730f53 0x127c19f84b50446) (w 0x1cb43e982b10f76 0xae283802b0bf2 0x2ce2283c7910281 0xc0456d81fd016a)) (q (w 0xa240c4818f162a 0xac44e28739005a 0xdcc27c8932816b 0x47a05ac02b016a) (w 0x79415c89c1114e 0xfd405741c7838e 0x334c18382ad0812 0xcec1b9843d08f6)))))) (q (q (q (q (q (w 0xdcc21e8307016a 0xb414740af8056 0x2d61588aa9005b 0x2be01583df015d) (w 0xb441458a711981 0xac0578aa70a76 0x1fdc57d41fd8562 0x2e4458a830109ce)) (q (w 0x2d45538b3103fa 0x7f6057802b0562 0xae618084a11a55 0x1f4a168c4e7015d) (w 0x4fc05781fd09d6 0x2c44408413f815e 0xb4409f830710e2 0x13b4057802b143a))) (q (q (w 0x30ec1d2413f815e 0x4fc15682a7015e 0x13ac3e9872c827f 0x4fe0fe80af027e) (w 0x19f467281c71021 0xfb456a867b15a6 0x13b45388afb0a46 0x4fc12584e709d2)) (q (w 0xae01580af03fa 0x204445b8bf301fd 0x2b542bd83d4815f 0x5c44838569111a) (w 0xfb444589a7015e 0x29c410786f70a46 0x139c27684e909d6 0x103a057c24b0056)))) (q (q (q (w 0x4fe1b783e101da 0x2be2014c0291965 0x19220e3c11703c2 0x263c5c041fd8a2e) (w 0x22940f0863e854f 0x5a41a788c685a3 0x2cac57c83a582ca 0x71c5d888c687eb)) (q (w 0x128600781170172 0xa2c14882d11381 0x125c35342d18496 0xa4416888ef0186) (w 0x128612580090942 0x1b8c595820b0b51 0x11f427884c30e4e 0x24c06184971702))) (q (q (w 0xa2c14980af0056 0x240a28bc24b0522 0x9ac005830f0ad2 0xa4414581a10a46) (w 0x116458645a98496 0xb1c56a8aa30b3a 0x2cac60387ad0ad2 0x68416884a10b52)) (q (w 0xa2c291826b0522 0x10fc39644598496 0x13d421fc30f0e3e 0x1a9c58a8a3b023a) (w 0x1284015845902c6 0xd3c14881a105a2 0x148c13588c707a6 0x1166125828b0a2e))))) (q (q (q (q (w 0x2cac58a8859087d 0x1164100818f09f2 0x231c29183d304d6 0xa2c16881a10a2e) (w 0x1b8a21fc24b0522 0xc34459810d03fa 0xac0ba830f0496 0x10341de83b483fb)) (q (w 0x3cc02b8051076b 0xd3c15b8b0d02de 0x241c46383ed15fe 0x13e427884f508fa) (w 0x5c406984a103fa 0xc3c125830d1166 0x65a02bc02b02ea 0x211447d887715da))) (q (q (w 0x2ff20b7c17304de 0x181a0fec4a10496 0x13c4371884f0d32 0x2f34061847d1702) (w 0x7f4009811d064a 0x1284015809301e6 0x5bc21f805705da 0x47451e41fd8496)) (q (w 0x3ac08680d30056 0xa9a1dec43f03fa 0x4a430d84f902a2 0x3ac1de86650bd2) (w 0x2bc015809303fa 0x7f6176843f0942 0x2f32079c3b501e5 0x231c1f680f301d6)))) (q (q (q (w 0x23c40e5847d09f6 0xe9402980590026 0x10fc25081fd114a 0x1732029c24b015e) (w 0x1b8c5ab820b031a 0x13dc27a8b810e4e 0xac049816f00a6 0x10fc02b82ed0496)) (q (w 0x2e4c3714053815e 0xa4c01580930e4e 0x3ce27a879880b3 0x92c5c0805909e2) (w 0x1caa02ccb2f0942 0x18a415a8151119e 0x7c427c812316ae 0x3bc149826700b2))) (q (q (w 0x15c0298b2f01ce 0x10fc057802b05da 0x18a4496871c80a7 0x7c427c812300af) (w 0x39c4e0810d0056 0x14c51d83f501de 0x2ec433f4059887e 0x2cac51d824b02e2)) (q (w 0xb1c5d88b32815f 0x13c45ab4123911a 0x92c079416f9022 0x1b8a079c0ef0942) (w 0x5bc4df80f300ae 0x16405781230556 0xfd459780e701de 0x270451d8b2b021a)))))))) (q (q (q (q (q (q (w 0xac125843f00a6 0x15e462873680a7 0xa2202cc17514b1 0x964307402d805a) (w 0x1c2c10582090ec2 0x62c15a802c815f 0x13fc339859a81e7 0x298c23e81690b76)) (q (w 0x2b2451d826b0bc2 0x7f6171828a82df 0x2b24595881102de 0xc2c27f416f82ea) (w 0xc1c27f416f82de 0xacc497863284b3 0x14a153c5a10526 0xfb42c880af01d2))) (q (q (w 0x6340d2847d0a46 0xa9c4ae8179033e 0xc443758b4d0ca2 0x2e0427f8307061e) (w 0x2be176816f1592 0x6245a6830f09fd 0x2bc0b78ac912ba 0x4743d184fe834b)) (q (w 0x30c47742a79592 0x79c5a643b59592 0xa40c78a610406 0x69415383b50be6) (w 0x2bc0b78ac905be 0x1bac5cd8632834b 0x2d3414982ad0566 0xb4445281c305c6)))) (q (q (q (w 0x168417680af034a 0x1cd2057c16f1592 0x1bac4db8633125a 0x2d3415681890566) (w 0x5bc38581c303fa 0x27040868b2b1476 0x1baa0d2cac9015e 0x18ac319810d125a)) (q (w 0xfd407780e70e6a 0x2b245958a3b1382 0x1fc275872483fb 0x1bac3d581fb0ec2) (w 0x227c0bc81b50c56 0x6945c08b2b03fa 0x2be564816f015e 0x74a0b7ca3b07e9))) (q (q (w 0x5a40c88117038e 0x2b2434f88c708fa 0x6960a68a2e822f 0x2b24597825902dd) (w 0x1b9c0d28052838f 0x71c27f83110c9a 0x2bc2be81cb1702 0xa2c08b816f01a6)) (q (w 0x6965648b2f12ba 0x182c1f68a8d0139 0x68c0c6884f08fa 0x443738b81033e) (w 0xc2c183830f0f46 0x1efc028804d09fe 0x45c00981a5114a 0x2574145816f05da))))) (q (q (q (q (w 0xb2456485a1165e 0xcba026c0af0afa 0xc1c2d086e700c6 0xb243df82ed09fe) (w 0x45e1838a3c813b 0x196439e88130c75 0x45e0578571022e 0x39c08b831109fd)) (q (w 0x2294086809d01de 0x2bc2be8ac91656 0x276069804d0526 0x5d44cd80c303a5) (w 0x2f3208bcac9000e 0x1c0e981a38186 0x2740778ac90012 0x694315888c834b))) (q (q (w 0x13fc08b80e7009a 0x29ca0d2c09d05be 0x45c0d280f3180e 0x27456482df09fe) (w 0x45c0d18944822f 0x2b24003800901de 0x280c49786e6822f 0xc1c18885a10c9a)) (q (w 0xbb414980af0afa 0x99c0f0887f0566 0x2b2404e811702de 0x292a04ec4ff009a) (w 0x45e5958a57061e 0x5e45c08bff00a5 0x68427f8117036a 0x2b2404e804d113e)))) (q (q (q (w 0x266a0d1c0af0afa 0x70c0c8887f08fa 0x2b2404e889f0342 0x45c0d184ff009a) (w 0x27444f81a109fe 0x2b24057857d009a 0x1b142bf86ea809b 0x1360268792813b)) (q (w 0x2be11382bd066d 0x221c322814b0c05 0x18cc34c860e822f 0x1bac385815102a6) (w 0x204410d80848323 0x301c501860b151a 0x14e429b87bf03ca 0xb9c172815102a6))) (q (q (w 0xc4422a859d0b36 0x15f437f86e700c6 0x1e4c1648ac90322 0x18ac10f88b4810b) (w 0xcf417380551a16 0x1e4c04283070cfa 0x14c4290408589fe 0x68e276820e8323)) (q (w 0x25620d2c47b0125 0x243a641c786c6 0x83e5b2809283fb 0x2a8a12cc5471099) (w 0xf7c3fa42a786be 0xae618382b88567 0x8aa15ec9c70ac1 0x154409841af835e)))))) (q (q (q (q (q (w 0x8ae2aa8aea8263 0x228a16fc5b909bd 0x10b434242e383ce 0xed62da8788866f) (w 0x22c21dec5b91775 0x269408143f58126 0x103635185fa8207 0xcc221fc5b70bf5)) (q (w 0x1262193c3270126 0x13d415a828f1172 0x10f222cc4a7031a 0x15bc12c420f841e) (w 0xae615c809284b3 0xe62159c2d90565 0x15443db42d988d2 0x11ee33680208733))) (q (q (w 0x11f226fca0b0d75 0x15fc3634517894e 0x87c62745378e12 0x77c31588110a72) (w 0x1e4c183867d067a 0x1cc22b0c4ff1592 0x77c5d845a9860e 0x1bfc2be870a83bf)) (q (w 0xc3c1858b0e8b6f 0x1344e886c08b73 0xe8453945cd87a6 0x12942dc83650b36) (w 0xb9a252c531094e 0x14c41fc859b079a 0xf3656484ff0f26 0xf342dc82c31601)))) (q (q (q (w 0x11f41f484a516c2 0xd3c1e985cd0ff2 0x13fc0268ac90b4e 0x3142161c79307f2) (w 0x13fc56482c30f6a 0x84e1098be08587 0xbec021801d0159 0x242c3368b8f135a)) (q (w 0xc444c4401d865e 0x21446a8651079b 0x134354879309fe 0x1bf400e43e98afa) (w 0x2b2428685a10536 0x1aa43c982c9010a 0xb0c2b08119009a 0xf34326401d87d2))) (q (q (w 0x1e4c27f8085003a 0x761f4804d0d52 0x1e4c1f0890905c9 0x614242847d0a52) (w 0x16fc2ea827903e6 0x8428685a702d6 0x5ae564804d003a 0x5f40b084ed1181)) (q (w 0x314a0b0cac90a1a 0x17642e9816109ee 0x81c31e8b81047a 0x3740b5819b0422) (w 0xbf40a0814301b6 0xcbc19982ed05f6 0x2b24042850d0b42 0x169c2d0847f024e))))) (q (q (q (q (w 0x5ae0428a2482c3 0x1340b581610d51 0x56c31e865c82c3 0x57e026816102be) (w 0x57c026829b0d51 0x19442be864c82bf 0xc44411852882c3 0x5ae3c98ac909fe)) (q (w 0xf842f9811d05cd 0x13400e802102d6 0x13fc3c983111592 0xc445f281d282d7) (w 0x183a0bec79302c2 0x13b4271891f12ca 0x5f42ce84f916a6 0x1c27f87930622))) (q (q (w 0x57c0b0857d02d6 0x13fc3c9831105ca 0x280a0bec15f02c2 0x120415381859322) (w 0x15f4385816b02fa 0x7401084ff010a 0x57c0b0804d0d52 0xb940f2881082d7)) (q (w 0xc4422a84f90b3a 0x13fc0af879302c2 0x86c0658c3082fb 0x107a065c0990276) (w 0xdc17280cb00ce 0x1bc03f860b1702 0x119c37f814311b6 0x74010817d16a6)))) (q (q (q (w 0x280c0b083111592 0x1aa43c9816b1322 0x21427f815f009a 0x5f43df82e682fb) (w 0xb240b0831102d6 0x57e27f815f0f26 0x7943f1846d1405 0x77c2338a9112da)) (q (w 0xf84477847d11c6 0x1efc33c864d15ee 0x2b2400e80210b06 0x154164804d0d52) (w 0x1e4c33e830705ce 0x5860af811909fe 0x284c0b5c9ef0c55 0x2140b08009030a))) (q (q (w 0xc1c33e804d0d52 0x1e4c27f815f0232 0xc1c0b58b0c82c3 0x25b40f287e282d7) (w 0x238c0ef84671522 0x17cc1f088ef08fa 0x842c180e502d6 0x154564804d003a)) (q (w 0x1e4c33e830705ce 0x2642072c70b09fe 0x280c02686a9010a 0x4640b0857d01ca) (w 0x106462840e582be 0x13400e802101ca 0x72c7930f02 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14794586003383372562438),(5,98967590600839),(8,98967590600843),(10,98967590600851),(12,107212048482320),(14,128654806835287),(15,2596396037224945206889814532816910),(16,14362787926),(17,16241279009),(19,1080966727188471920),(20,1094477526070321287),(21,12953509966),(22,1121499123901980838),(23,69521167673662056447795350),(24,1925166),(25,16616891573866337339903824486547464202),(26,869296994879168658),(28,4908798740426169514289282929533042),(29,7822338328240803946633),(30,14362001441),(31,53198934853679317580349574),(34,923324245609709713),(37,62871669684270893469147272),(38,128655142830203),(39,990895284665163915),(41,133603213631566),(43,8855400987275640913945),(44,9335142475223409205418),(45,43435675926575),(46,136902083837985),(48,106115154485405),(49,105563585986593),(53,66498447197157976588845200),(54,37178638273130614130860064),(62,117660630597718),(64,9150449853946866901047),(66,128654806835233),(70,1080966173405634672),(71,76473450466225446849061040),(72,62871116281949232743776401),(73,1572993),(74,1982587),(75,133056611483766),(77,932351787373109393),(78,1053947878404218944),(83,133054799429734),(86,282270278373146871828672757766),(87,869298093518168209),(88,990895282651816076),(90,1121502422638190758),(97,1859759),(98,2028404386284037923462673126735878),(100,990894734506696851),(101,36557583410421374140532787464773927048),(103,106115154485414),(104,121508115734677),(114,128655478374523),(116,43433930907686),(121,1121499123834757255),(122,2596396037224945206889814532816913),(123,98968060395688),(125,1116971880478416921),(126,1135043461982617789),(127,136355885326525),(128,599210131622608037963446575146),(129,8929287110392716681355),(139,105563586428961),(140,128655746359360),(144,12483526811),(145,5030639278599972398496745404956810),(148,927821796849270862),(150,131953878499355),(151,8154397743114857177230),(152,70376462442583),(153,67078330433649),(159,8966158069548157690003),(160,2147696662),(161,2147696654),(162,2147663886),(163,1745010702),(171,360331405865377809),(177,873790146729820294),(178,873792345753075846),(179,623996742166607659126263726214),(180,124804368777350),(182,873791246241448070),(183,8965964399369407094918),(187,107214464712872),(195,97317986623502),(200,1139547611231699154),(202,819750800968704134),(203,1035923583082487942),(206,133049497895026),(209,133606837543093),(210,1117024661265326209),(212,936852637952909448),(215,76171219020328988810092713),(216,72846488431829688402452620),(220,2170465435547780508135207559380998),(224,10994736881380184383498),(226,4929100957977402469016370397888576),(227,1139544312495554773),(232,837765199746654346),(233,1053937981860438154),(234,1053944578930204810),(235,1053944579064422538),(237,995362593965686810),(238,7383104141735320859482716518301739),(244,132500815208463),(254,8486470650642897944723),(263,1135039059909247105),(265,508942495779127313),(274,95662813478938),(277,56630687948822),(281,562982392705753130),(282,3948013103325701857297),(285,11289920813158069854226),(288,968375087236817043),(289,1094475326912929942),(296,950361788171845811),(297,1089973376620331187),(298,1089971177462849682),(299,599232499111769452597506064552),(300,563016481592983602),(302,1089997568023199866),(303,73147133358658815983231090),(310,4501487489178541875226),(313,1089998668676251814),(314,851243555451494426),(315,8929264569304701395113),(320,1116998271174115361),(321,8929305101147296415858),(322,130307833176253),(331,9335174029561348718773),(335,1121528813199048861),(337,4722659249284574347289),(339,118210990121095),(345,9335174003719402561670),(348,9150436343705391923329),(350,8855401027965893673072),(358,8929309605300572397682),(360,1094477526070411414),(364,1139543761061814466),(367,508942495712141337),(369,76473745411448850015985837),(375,70376462540859),(378,544983387358937113),(379,10133700622),(380,106114617516185),(398,16174833770),(400,136905372696770),(401,136902151168176),(403,35738154827808),(411,1139543762403868825),(416,80273610948675),(422,70376932401207),(427,19608141404119258383118773942665428998),(432,132504171552921),(438,698125018559299658),(440,120960507830466),(441,136352395354240),(442,963883583378350214),(443,8486470663288824971398),(444,9335151509910857277578),(445,995413729243398294),(447,132504104575133),(452,269902967976462551764787347462),(453,4464630041924447559750),(454,8929287110393790283914),(455,8855220860888100896794),(457,8855306451275415355536),(458,1089988771393232974),(459,1080969473349263407),(460,4722929496051092742223),(461,136905371951218),(466,73449143448125039587704966),(468,131950053294161),(469,43985767317518),(470,16241320050),(471,15705383139),(472,4169446089253156413457),(473,126456320450662),(474,67078330392679),(478,1040393640692121632),(479,9335147004663372046530),(483,139104060121269),(485,1139532215786946705),(490,13691797657),(492,16711778498),(493,12470512451469814947858),(495,136902151200951),(497,133055269994707),(498,614076294640189578897095360544),(499,133055135768722),(502,133605831123122),(505,8929070911222122463402),(506,1116998272918962240),(507,7121289948009664471057),(509,3210107311030209298446),(510,136905438937112),(511,64877025181766),(512,64877025181718),(513,64877025083414),(514,531472590289027094),(515,391856602652991513),(516,9150666023438097121409),(518,1135039055680970870),(521,136903627735234),(526,117110606110860),(527,118211191783577),(531,136902151110809),(537,783676368243613728),(539,968376736571383955),(542,138555110064257),(543,67078330433601),(544,549489738181591066),(545,549489187821797402),(551,12349448321),(556,1121523315976364201),(558,72543444946354481027309597),(559,481935743771074586),(560,12885901430),(561,463918595677175855),(562,47830903496718),(563,133605495595214),(568,194621209362531),(569,50031738748950),(571,136903225106626),(572,8928800651257706111055),(573,963870379506663450),(574,15705358563),(577,100615380738087),(579,544997684231815238),(581,75264635336085756714516649),(583,508963386433069073),(584,9335174003719402791057),(585,139103053734082),(586,594280738807008908822534692914),(589,102265050628118),(591,136902151209143),(592,133603213631635),(593,9298086840439994327101),(596,70376663965755),(602,75264524470952838343073969),(603,1116971880478793743),(605,4501487493026295537711),(606,133604085973038),(610,9297843626821280489496),(612,9298276004824792498305),(613,1139544311153205436),(615,100616656593031),(616,133049095176257),(617,1135012669683630113),(622,1139544862049927341),(623,1135035761172635702),(624,16175038671),(625,1080994218401956011),(626,138554706501746),(639,16913350779),(640,1117025763930931322),(641,42041886280970012701146392644845707433),(642,529894557620823615222181003278),(643,55617339760076063580094490),(644,130307833077937),(647,131953878589552),(648,9335151511563211866289),(649,98416760938639),(650,36876591452328370083913778),(651,1121524965713928361),(652,43432655667217),(655,3948017612972643278877),(659,102265050628110),(662,1117024664419229808),(663,118210386165793),(665,136902151102633),(667,128655343706179),(669,139104932995265),(671,138553901146214),(673,9187433411894454108214),(686,702628616106106930),(687,544971293066715168),(689,1135039061318180942),(690,1080980472493310064),(699,16241393782),(700,599227664146081498113868677170),(701,139101979762861),(706,139102651023554),(707,4612235521361185693788),(708,128106058154153),(709,1139547607875903645),(714,132503365599286),(719,76473561182725833286451372),(722,133603750527158),(724,76473561196225635710099634),(725,8486322008206566809616),(726,819718359938940950),(729,4759723889612741337113),(731,15705071739),(732,1139535512979595432),(733,8966158069546815512711),(734,14315123789751604543522),(736,14942159955973048975366),(737,133052651946096),(738,8855270421928506237040),(741,3187043),(743,72542264296173772642451485),(744,16241320023),(745,3285347),(749,5756032717176168636448),(750,1035908187906162790),(751,9150454358654328406168),(754,581014385213390874),(755,3285357),(756,1080944184179867760),(757,139101174341777),(758,76473745663680668939780273),(759,702641815480746012),(760,1116972981198831736),(761,1053922586415644778),(762,76170960576697540607934512),(765,8590934134),(766,50033617772569),(781,684627416971264024),(789,106115490021547),(805,1139516820879204497),(813,481935743771074619),(815,819735405792378934),(817,837749804301860922),(818,864771402066083904),(821,9334921798841869369497),(822,47832447057946),(824,133056343752823),(826,4501415417289308979229),(828,80273610948698),(829,139103925969053),(830,1139516821147631786),(833,9298276039460415529135),(835,9335174029561348759733),(837,9335115454173588635786),(838,1135006073687965820),(840,139104932716738),(841,136904768463029),(844,139101241286801),(845,8486038252295668850720),(846,1116998272919207993),(848,138550679920694),(852,128655075270710),(858,8188248129),(904,869296445190406234),(921,8117508757464802345108),(925,851247403742085146),(936,8486466109653431836704),(954,869293696008462448),(955,14832771266),(956,26391433527313),(957,4722659247634904252433),(958,4353895526037841174575),(959,7600896307067823063062),(961,76473708765686171906408642),(962,126456320278555),(963,1117021365884346474),(964,70376932450407),(965,102266997989527),(966,463901001410535466),(967,4464621008333423632416),(969,15704998011),(970,126458199482487),(971,136354878636151),(973,571983612963129092403693584416),(974,136353804632183),(975,136354878374007),(976,8855198355534348337206),(977,76473524050518865519804555),(978,8965991420966902775942),(979,68725584314397),(980,1117005965943611470),(983,409875398806208537),(984,139104596893867),(985,927847086018904097),(988,963850593868234838),(989,132504104657065),(990,16912957563),(992,1134987379708313724),(993,9298028310144627409052),(994,116010826260627),(995,139102114037913),(996,139103053611202),(997,139102986444973),(998,76473745650164369345388712),(999,833230805940879382),(1000,8486326530506415587462),(1002,117657945956491),(1003,1117005969500332110),(1004,106114617548957),(1005,139101174358189),(1006,576496490391207965),(1007,13893058683),(1008,819739253143093302),(1010,837749804301860987),(1011,12215066743),(1012,1139516821147631770),(1013,8855405529915917942896),(1014,105565599522880),(1015,14430003350),(1016,1117025761380720704),(1017,1116998272918937664),(1020,1139547611231699122),(1021,1117010367546916986),(1022,66526292623385),(1023,62266763944472683376664608),(1024,1135022013384884302),(1025,1139543211708653646),(1026,1121529913448865973),(1027,9335133469124001595504),(1028,508932598966394894),(1029,9150512881256066572303),(1030,139104395731117),(1031,1135039057694302232),(1032,8633923006042299809964),(1034,1022419930287661190),(1035,35735805804558),(1037,76473745663680669208248497),(1039,968376736504135827),(1040,842274297670213779),(1042,4501487472134567878682),(1043,8855279414832968810608),(1044,70377133752427),(1045,626456299680560257235109888134),(1047,1035927975893524519),(1048,5030616993865470451630607920750618),(1049,74961887160654662267519095),(1050,97309933518862),(1052,4612235519711515328554),(1053,134703866249410),(1054,102816753819802),(1055,136351925100664),(1056,16980246685),(1057,3948067134974747598862),(1058,103916131229862),(1059,806209208176656406),(1060,10133700634),(1064,1053944579265749130),(1065,409871000759820320),(1066,806209208243904534),(1070,9150639005139001606187),(1071,4353895502947090292758),(1072,463901001343385614),(1073,463901001410535438),(1075,76473561092592257751924762),(1076,508932599234830350),(1077,136355885498548),(1078,531455546046693401),(1081,8929093428119875035250),(1084,7674638260566769148044),(1085,1139544860908855483),(1087,98967590625448),(1089,120959299428497),(1092,14430077122),(1093,132505379938498),(1094,1116998273120706712),(1095,1117019165250478158),(1097,4280162589091381600311),(1098,833230805940977686),(1099,1035933479626268736),(1100,12953493680),(1101,614090802156015483349516877968),(1102,481935743771074589),(1103,1094477526070509718),(1104,1035913683047555097),(1106,1094477526070542490),(1110,1802441),(1111,16980476117),(1117,117655663566870),(1118,553978492321464352),(1119,819750799357165583),(1121,8154384215269987958920),(1122,47830903504921),(1123,1094498968359362743),(1124,14765629585),(1125,16174760059),(1128,67078129066049),(1129,563012083009732682),(1131,481939042305957930),(1132,134702725243050),(1134,14429143064),(1135,85772108693537),(1138,1121502422705299632),(1140,43432856961041),(1141,8486466157489234174016),(1142,544983388030165042),(1143,133605830647955),(1144,8966176068551893532811),(1145,1035925232752582790),(1147,8633913976300372017275),(1148,106115422945437),(1149,16376553667),(1150,70376932171831),(1151,7158178969948368552070),(1152,562985691509047338),(1154,963883572102610958),(1155,8486331036855090659496),(1157,47832447057934),(1158,927825091357057057),(1160,74962293209714411527741616),(1162,105563586494497),(1163,68727396507755),(1164,70377133752411),(1166,1139547611231781084),(1167,43435071586321),(1168,32439284244505),(1169,409860003361636369),(1171,9187577558973266985127),(1172,1802321),(1173,8855473083357954695207),(1174,47833118097433),(1176,66528239034471),(1177,1117024662808698958),(1179,4612167953620597694493),(1180,1117010369292337304),(1181,869297544366366874),(1183,139104932724930),(1184,1099011914909532372),(1186,8633918497494601515146),(1188,1117024664687747178),(1189,1139547611231649980),(1190,1058452027854921882),(1191,136902151209141),(1194,136355549028442),(1195,626472924366164548418442690754),(1197,563008783400951837),(1198,1094477526137757862),(1199,1139544311153000629),(1200,869296444452053046),(1201,62127709175825),(1202,13758603409),(1203,1117024664419311718),(1205,900811744359817350),(1206,1139540462862344379),(1208,136355683680375),(1209,1139544860908806301),(1210,549472143847800861),(1212,9150233649832362909775),(1213,70376462573671),(1214,68727396507707),(1215,107215268880409),(1216,132504104689837),(1218,43433863675930),(1219,837769594638655542),(1221,968389380350853254),(1222,9335169527061367455956),(1224,30238717460505),(1225,136902151053457),(1226,132504104698001),(1228,1139544311555875029),(1230,1139544311555612853),(1231,1139516821147566234),(1232,1089975025887764626),(1233,34760565381070958293868591),(1235,132505916833986),(1236,70729097265498520244568235),(1237,132505916858562),(1239,1139539913106481325),(1240,8929070911221921120426),(1241,409860005374984217),(1242,76171514204269012764303544),(1243,532372856547274895651708911754),(1246,98412129615927),(1248,1094478076094898330),(1249,1139544862318100653),(1251,1080949682677350433),(1252,121509458231453),(1253,72542633375163836296192038),(1254,7379566925376637706374),(1255,819754099772031030),(1256,5839142967),(1257,1117019164310954048),(1258,14363025554),(1259,851282596369686674),(1260,106994436554917855330123818),(1261,626472622208523650349258932396),(1262,63228026216470),(1265,355814610286411801),(1266,1094478076094881962),(1267,14765645969),(1268,106114684625049),(1269,106114214731921),(1270,106115490029721),(1272,1094478076094660755),(1273,106663165239441),(1274,1121529913046163637),(1275,1035941176207663182),(1276,7121294492848293650486),(1277,7121294495598012334134),(1278,103366643761299),(1279,127005807689782),(1280,1121514516997619865),(1281,128653062004760),(1282,968374537145409671),(1283,50029926785038),(1284,1080990366620901488),(1287,8966135548799832473746),(1291,6715263404610951577626),(1292,4169256924873861890073),(1293,6715398548333900595229),(1295,355810761995763729),(1297,508942495175229454),(1299,9335174031210683580598),(1300,76473745663680668939722921),(1301,113259361722383),(1302,136905574211810),(1303,43433863675926),(1304,508942496047685664),(1305,50031738748942),(1306,4353823444802960932889),(1307,9335174031206992150696),(1308,62266542601593933043187744),(1309,1094478076094898315),(1311,927847080649941007),(1313,1089970077414260850),(1314,9150553440595312296116),(1315,58640023505268317957251218),(1316,837768498281513018),(1317,98967590600794),(1318,8389599347),(1319,213862662881379),(1321,9298276039463032791218),(1322,68727665008758),(1323,102816753819818),(1328,833262149740863630),(1330,112712559599764),(1331,73450730012249808406995078),(1332,136903359299730),(1333,9187532497135450030186),(1335,126456051982423),(1336,1974499),(1337,1139547611231781052),(1338,7600878270131204579382),(1339,53199082445646305766228104),(1340,106115422945461),(1341,9335151511563211866284),(1342,70729761325719340385222670),(1343,1139513522210095274),(1344,7195099482442733838508),(1345,4501492001574866247722),(1346,85765866651662),(1347,16913080476),(1348,136902151110825),(1349,508942495779250208),(1350,116562259886225),(1351,9335174031210079502548),(1352,1139516821147680944),(1353,1139540461520175292),(1354,481935193277063182),(1355,1135043461781520496),(1356,9335174003719671251113),(1358,927820691297132586),(1359,842272097908883612),(1360,1139544860908757149),(1362,16108036281),(1364,1121502422369714342),(1365,128106997809320),(1366,106115154387089),(1367,106115154436265),(1369,9298212923638247186507),(1370,6752183951195412414550),(1371,1139516820946280621),(1372,8929061902373466046630),(1373,1646745),(1374,132505177284623),(1375,136902151209113),(1376,8892199938323725557814),(1377,1974318),(1378,120960709157058),(1379,927843780974084118),(1380,16242262139),(1382,927841582420713487),(1384,50029926785046),(1386,9298276039463032750258),(1388,1139516820879220912),(1390,32437740740622),(1391,136904030306461),(1392,103916131229846),(1393,9298194954321929101383),(1394,75264635363083714307678375),(1395,73146727214981686730424345),(1399,70924339134486),(1407,76171477315281164759933111),(1409,9335169527061702738093),(1410,121510464864413),(1413,465521978879489530049099808910),(1414,10470252679),(1416,842273747646120104),(1417,98967590600871),(1419,8929151952371149840465),(1421,9298240005716869087344),(1424,1121502422705234089),(1426,25840670916625),(1429,1094478076094898346),(1430,531472589483597849),(1431,1094477526137757831),(1432,6899911046515666509959),(1434,9335169527061367193780),(1435,5132063722038993922395282962063532),(1439,8523238036351483216022),(1441,9298280542513239957673),(1442,1121521114201645228),(1443,1139513522210095258),(1445,810742502202212376),(1446,1053941280395296874),(1447,409871000759697425),(1448,846779546028318867),(1449,128656685883470),(1450,4353895502396998934550),(1451,927840490828922958),(1452,963870386016223246),(1453,10469466139),(1455,26391433494545),(1456,1139547611231748280),(1457,9298239976027773534337),(1460,136905372475561),(1462,8929151952371149299727),(1464,117657945169943),(1465,8633913996085943459883),(1466,1892398),(1468,117659959230487),(1469,50031470288921),(1470,810742502202146832),(1471,1035926881885814886),(1472,1425454),(1473,139101174423733),(1474,463901001410535441),(1476,9150620988537844391975),(1479,47832514355238),(1483,463918595677175822),(1484,36574359938862522055385113),(1487,409870999954391069),(1489,10402136086),(1491,1035911484024561697),(1493,1695790),(1494,43433863626774),(1495,1117027412125221016),(1496,124806113878154),(1498,463918595744325646),(1499,9298239962829606625341),(1502,131951865233435),(1504,562985691509096480),(1505,134703127953589),(1506,4612194960923368480800),(1508,133055269953655),(1510,1094498968627724434),(1514,114912858226841),(1515,9298276008122253246514),(1516,846779545692635274),(1520,508942495779258400),(1523,136347495391259),(1527,4501523500931586908202),(1528,453131393819343972443988688910),(1529,136903157891229),(1530,1116992773615968284),(1531,136902218064017),(1532,7600923351755667136544),(1537,9335174031210683621558),(1542,481920898216353809),(1543,1117025762320244814),(1544,9335147005211651268781),(1546,50032141377550),(1547,131957099815024),(1548,1094478076094881946),(1550,138554572234864),(1552,126458199982199),(1553,810742502202245148),(1554,1080962878159519856),(1559,9187573050425635963059),(1560,98967926169768),(1561,126456051982451),(1565,1139543762806513837),(1568,508965587872505873),(1571,1139535513248047272),(1575,9335151511563211907253),(1576,136355146326136),(1578,1094492369276207272),(1580,1117024663345487984),(1585,1080963428250927248),(1586,927843781712404495),(1588,797195961876471822),(1589,837755296490455054),(1590,138548129783824),(1592,4169428079254035619857),(1593,106115422855313),(1596,102264782938136),(1597,1117024661198004336),(1598,1035927980054863896),(1600,102266796204086),(1603,8855473044873370263623),(1604,391856601444909081),(1606,8854941601973519376416),(1607,9334921798841533825192),(1615,1117010365802012700),(1616,869297544769151121),(1617,391839008252174353),(1623,1080992565912625264),(1631,1022435325195247754),(1633,136355684073591),(1638,9298212957725321977899),(1642,1117024656970113136),(1644,1080990362393010288),(1648,113262180917326),(1649,76473745663680668939780263),(1653,9187347844052834156712),(1654,8855504605810728960144),(1662,869297544030822539),(1664,1080990368768385136),(1671,3800421136337515962385),(1672,1053944577587634200),(1673,102264246067216),(1676,106115422937269),(1678,74962256217145972794523792),(1681,83572548124705),(1682,132505916686489),(1683,1134992876326101017),(1689,76171514204247570341306537),(1690,445710404151635808928454230045),(1693,4169428079254035374094)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577352 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa6462884211405 0x1aa400e80210536 0x3941838119009a 0x168419784ff0f26) (w 0xc1c08c82ed010a 0x7627f879301ca 0x142a042c07703f5 0x25e41d440e58956)) (q (w 0x18542da861082bf 0x1d242d7874a82c3 0x185c2d7861482d7 0x61654a876082fb) (w 0x136026824b0f25 0x5820cdc31512bd 0x13b40d241df9586 0x1fc03a8b8103be))) (q (q (w 0x2d320efc3730056 0x111452484e70cb6 0xac1b9846b0572 0x265444c83cf0f76) (w 0x7ce116833f0e22 0x6c60f681ef0361 0x265419f82af03e6 0x24420f9c3cf045a)) (q (w 0x7bc406837f150e 0x1b72103c223067a 0xaa108c6db0b5e 0x81c1db81df0756) (w 0x16bc2738764840f 0xdcc0b58207070e 0x1d9a10dc02b101a 0x81c1c3821b09ce)))) (q (q (q (w 0x2034015837302d6 0x22640c380ce82d7 0x1eec0ef83730992 0xb5a0c3c16b1586) (w 0xcf2103c1130b02 0x6f410382ed18d2 0x323c52484e7169a 0x61c5c18a4b1846)) (q (w 0x5ac56187bb03be 0x6f439d83f6830f 0x16040f98b7d1586 0x1eec0c380611496) (w 0x139c5a6811502d6 0x61c0308a4b1492 0xdca0efc16b0f76 0x1840ef8c8f0992))) (q (q (w 0x1863dd816b030e 0x5ae030840906e5 0x2cd40c3c43d06e5 0x18ac19e8b2b03d6) (w 0x77e68c80610606 0xab419d8307030d 0x18468c81df02d6 0x1b3401e8b4e82d7)) (q (w 0x194a0c3c72f0c12 0x2a120efc6570b6a 0x1f2c20441f38296 0x115419e833b034e) (w 0xdcc21e8b830636 0x16d436d420780c2 0x14640b0421b8dae 0x86c10381df0226))))) (q (q (q (q (w 0x25540b5802b034a 0x140a030c37300c2 0x5ae0b980610562 0x9da0c4c1891701) (w 0x18415884a716c2 0x81e6758060834b 0x23ca0b5c1a502d5 0x13dc3e64223961a)) (q (w 0x19642d88652847b 0xce46768a7284ef 0xc6455b84911572 0x2d4158817502e2) (w 0x5cc11e40b580c2 0x31c43af423d80c2 0x9e62d886170e7a 0xea439b8d0f0eb1))) (q (q (w 0xaa13cc2790c22 0x33c5728b8100fe 0xcfc0f3820704de 0x7e4030849f0562) (w 0x5e41378ae51702 0x127c0f38207019e 0x184158833f040a 0x1cdc1158758819f)) (q (w 0x25f40a7869a84df 0x1d7c30686310e82 0xac030842d0456 0x11641378aad030e) (w 0x2aa40d5856d0a36 0x67c14780d31a66 0x33c20c82b1067e 0x61e015806107be)))) (q (q (q (w 0x18043698c710d99 0x146c22c826f030e 0x2aa4147856d01a6 0x34cc0d58b810832) (w 0x33c5568aaf033e 0xac401583df067e 0xc8c030402b80c2 0x81c55b8256819f)) (q (w 0xac42f6816b0f9a 0x88c4cf418780c2 0x14f41038c31156e 0x61c0168927033e) (w 0xac2c582b1019e 0xf7c03040cf80c2 0x64c1598392830f 0x5ac06780610562))) (q (q (w 0x8ba0cfc02b030e 0x67c55480b50c96 0xac0c3816b00c2 0x2adc11e8206816b) (w 0xac40c3816b016a 0x81a05ac02b00c2 0x2b645488319034a 0xac06780b511ca)) (q (w 0x2a02015c0610562 0x43c0a340b5842a 0x12d410340cf80fe 0x127c5b4833f03ce) (w 0xae01580610562 0x1862aa87510da5 0x1b0a087c09304b9 0x15342fd416b8ae6)))))) (q (q (q (q (q (w 0x1c7c08a86ca830f 0x69608a826c833f 0x14a2103c4dd0b2d 0x18a2111c3e1049e) (w 0x444320422f9366 0x95e559874a847b 0x1daa040c0810d55 0x97635e86ed0536)) (q (w 0x1b4a136c3f10a89 0x1b2a137c6ab0aae 0x8be38f86b3045e 0x20ba156c07f0e4d) (w 0x5ae29f818102d6 0x4ba157c5391541 0x169c436412f8a26 0x106c50182a10462))) (q (q (w 0x25400e824b0d52 0xac620c8c510f26 0xcec19e81a701ed 0x321c39342b38f96) (w 0xbee06f86b88587 0x8217ec9870d85 0x1f2203ec07d0056 0x10a404a853111f6)) (q (w 0x14d451643238f7a 0x18042ba86168667 0x14c447d83d886e7 0x1ef448e879309aa) (w 0xbea191c323012a 0x10041ff89d114ea 0xdfe191883e85f7 0xe4e374822b0dc5)))) (q (q (q (w 0xf3618383111229 0x20ea1efc02b0bbd 0x22221f4c455115a 0x11f429443f192ca) (w 0xf8612683e1027e 0x181a1fbc31513d9 0x5821ffc60d176a 0x117c39a445980e6)) (q (w 0xda61b4838a88db 0x44608881150c85 0xe2e22a86470f91 0x11fe2f5880d02c1) (w 0x4465ad81110d9d 0x1206307814b0ca1 0xee113803b0095 0x12e32482f10dc5))) (q (q (w 0x1aca248c2930a0d 0x127e0a080df142e 0x177a252c8df0a09 0x17fa255c02b0636) (w 0x182a25ac6ad02a6 0x7a26ec6e702a6 0x24c1cb861102a6 0x1bb4340874f0e1a)) (q (w 0x140e03f8c14872f 0x141639a81310ec5 0x194a283c0950af1 0xfec2214513829a) (w 0xfee03f857d070e 0x255c496842f0c59 0xac39786ff0dce 0x14664568956885f))))) (q (q (q (q (w 0x146437d85150e25 0x2b24118842f885e 0x89627b82248a2b 0x14542e88671007a) (w 0xe561ca85068a2b 0xe5427a8671085d 0x10641188ac90a2a 0x26bc103852b0af6)) (q (w 0xb94174810d09b6 0x21ac187859d03ca 0x43a103c20702ea 0x43e27a80950056) (w 0x43c1bd840b025d 0xb9422683e70af6 0x79418789fd05d2 0x81c234820708aa))) (q (q (w 0x340cb802c821f 0x4be0b883d90ad2 0x43c59a859909f2 0x15ec27a830f02ea) (w 0x724081838c821f 0x40e187857b09ae 0x47c2bd801307b1 0x13ec5a881c305d2)) (q (w 0x11541878175166a 0x65e0878103040e 0x1d0c39783690e81 0x14121b4c7470e92) (w 0xbc572836908be 0x9c1018b0b050e 0xb94222809309f6 0x2f641748051021a)))) (q (q (q (w 0x79422689fd07ce 0x43c0cb858f03d6 0xc3c10384550206 0x34c1bd402f8056) (w 0x53409881410e3a 0x192438f87290dc6 0xba41f3810d005e 0x24c0cb81e513fa)) (q (w 0x1154187857b0056 0xbe0878207089a 0x1bdc44481310e39 0x1462bd871f0e52) (w 0x15ec0ba83d90a81 0x11b20cbc207089a 0x1ec4174810d0262 0x144222830f032e))) (q (q (w 0xac049810f0206 0xeb41414197840e 0x65e0158095032e 0x65c39785d10bf5) (w 0x65e0158093012a 0x1bfc38584790df5 0x43c0818051032e 0x28ba081c02b0126)) (q (w 0x1a5c20d80d3122a 0x40c444802b0fde 0x43c01784f700a2 0x11542bd802b0126) (w 0x13b4097402f840e 0xbc58189c309d2 0x1a2a017c30f0af6 0x28ec4e084a103ca))))))) (q (q (q (q (q (q (w 0xbe187802f1656 0x1232028c90d0dc5 0x40e2d1836b0306 0x43e6618a670f2d) (w 0x18aa097c00914cd 0x60e17382e9048e 0x720cbc2bb14f1 0x132a0f5cac9048e)) (q (w 0x11bc369420788ae 0x175c0e042838daa 0xa1e56e86448383 0x27921b4c3011831) (w 0x28a454c436b8602 0x14c42d4836b01ee 0x1bb40a9861086f7 0x155427a86e8871b))) (q (q (w 0x25a1cac02b0dca 0xac1ca809309e2 0x13c404e85fa812f 0xac04983a700a6) (w 0x110a04bc395012e 0xac230409d822a 0x3d610480f4872b 0x102e1d380531791)) (q (w 0xe9c02980950729 0x13404a440b8816 0x4b44968634809b 0x186030807c885f) (w 0x13222bc4e70099 0x2e4168445f89e2 0x92c4638bcd017a 0x18b42b9863a8173)))) (q (q (q (w 0x11be015852e88db 0xa2a12cc23104b1 0xf541d180a30212 0x26c07183c1049a) (w 0xac48a8117002e 0x304410812088f3 0xf5c082810904b2 0xf8c14080630146)) (q (w 0xf54212842d0746 0x38c1e0846f007a 0x5c34c84d30136 0x8c0158117122a) (w 0x245400b888308f2 0x17ba051c02b022e 0x28204bc097029a 0x3404380370136))) (q (q (w 0x17c1ea40878782 0x4c041809b013e 0xf040518087012e 0x11bc0158117122a) (w 0x18e48c806280bf 0x15bc32b85470265 0x21e5ea846a8107 0x5204bc3d715dd)) (q (w 0x2caa00ac313062e 0x54c5f0409b8622 0x81407b82170c2a 0x984378820314c2) (w 0x54c109409f8526 0x32c5eb40a18de2 0x185401b88c30b3a 0xa9c20a83650142))))) (q (q (q (q (w 0x7840f281e3111a 0x1dac04f885103aa 0x227c118829309da 0x63c0778a05051e) (w 0xde0158717000e 0xddc1e981a50e91 0x1cac03f8b81006e 0x27e03787650afe)) (q (w 0x176407082a30475 0x1a2405480050b8e 0x24c13883f90e2a 0xb54020802b0de2) (w 0x6c286857f0be2 0x1401b8830800b 0x1bc069809f07c2 0x15fc16481430282))) (q (q (w 0xac04985010eca 0x12da002c7650afe 0x195c27c872b07e2 0xac378871705e2) (w 0x165f380050286 0xfa420e80650b3d 0x11542358965151a 0xde54a87468037)) (q (w 0xac35f8863014d 0x18da020c20d00e6 0xcfc149887310da 0x1043b482cd1302) (w 0x10601586bf075a 0x2732037c02b15cd 0xda04fc10b0706 0x25343b48763162e)))) (q (q (q (w 0x18dc04f88731302 0x104394802300de 0x8c4352861300e6 0x91405b80bb0012) (w 0x2b2420640378166 0x17ac4c0894d0ede 0x1061d688730582 0xe60208ca10071)) (q (w 0xeb444a8ca104bd 0xac35f863701aa 0x91405980370072 0xde11880bb016e) (w 0x95413089a10675 0x15da01bc02b006e 0x23241ec4039875a 0x1be4a7862a8083))) (q (q (w 0x1dbc3b8867d060e 0xdc01c85b50b62 0x1a443b8409f8ed2 0x1c4c2da85b10ede) (w 0x30ec27388108143 0x27c01c84e5060e 0x8c4294037806e 0x1b6427587290e8e)) (q (w 0x1afa04fc0370d4a 0x2afc31b802b1322 0x167422a86550226 0x8e01b80230db2) (w 0xcec15f82bb1485 0x33a011c02309ae 0x1ca401586bf01aa 0x1a9401b86d909e2)))))) (q (q (q (q (q (w 0x8c1fe831b0caa 0xbb418d81008047 0x8c3b181bd012a 0x1dbc35286d90e8e) (w 0xdc04f87690b6a 0x2db463440a389ca 0x290c050833d0bd6 0x28c19d82bf0576)) (q (w 0x16d43b780230ec6 0x1a94272809f0ed2 0xe43a380370db2 0x8c049819c8047) (w 0xde564819c8047 0x17ea011c0950045 0x13dc011403989ca 0x2860e688d8813f))) (q (q (w 0x2a4a051c8ad1a39 0x290c48b8771062a 0x87c10c82150ed2 0x1c4c28484d10dde) (w 0x1d8c5648023075a 0x1dbc1da8768814f 0x1f6c5218a8909da 0x8c44c809f0eb6)) (q (w 0x29c56483ad0072 0x27e56483ad08c2 0xeb438987c90071 0xe604f846b1592) (w 0x170a04fc4551159 0x1c4c49f876f0b6a 0xdc1be84e50046 0x13cc01140378072)))) (q (q (q (w 0x152c2014023806e 0x1e0c2628930806f 0x29e27886288073 0x18a427583b50c69) (w 0xac431884190c72 0x29e053862909ea 0x18e426a846d0769 0x167423685fa8153)) (q (w 0x2de2da854905da 0x11ac54681530bed 0x2e0410580b70662 0x189c44480a909e6) (w 0x106431c85b50822 0x188c05383a708ce 0x6041068a1e8153 0x232430f84bd0bee))) (q (q (w 0x119c054802b09e6 0xe9c3138889082e 0x8a054c631014e 0x2a431c86270072) (w 0x10643188411082e 0xe427386348073 0x1534414403989de 0x2a6015861f0b6a)) (q (w 0x1dc1d583870c59 0x1f2446485f70772 0x18cc31380a90c76 0x2a631c86350c3a) (w 0x2e7a05bc3b902ad 0x17dc4b28619122a 0x18cc3168387016e 0x13a405486350c3a))))) (q (q (q (q (w 0x2224053803909ee 0x2a620c84170c4e 0x17ec05bc0390561 0x18e431a85b50a92) (w 0x32e05486310832 0x152401c8d1114a9 0x106431c80a90c62 0x28ac42140cf8c76)) (q (w 0x24c01588c90c3e 0x1f24276861d0bf6 0x105c3108d11019e 0x29c31983a71112) (w 0x2a431885490072 0x189c06584190c72 0x25b405b8460814f 0x222420b87c909b2))) (q (q (w 0x18e405486310a92 0x29c31380cb0832 0x15c43c48630814f 0x18e431d85af0c66) (w 0x106405380390152 0x29e10485f68073 0x29ea05bc09307c9 0x1d435940cb966e)) (q (w 0x18ac02c40cf8bfe 0x1660ba83070056 0xcec19e82e30bbd 0x3860ba83070056) (w 0x27f408f801307a9 0x60c3e5862b08aa 0x15ec02c8175060e 0x13041bd405981c2)))) (q (q (q (w 0x29cc53d8c03144e 0x164183802b0a62 0x18ac4d841018a76 0x40618381010056) (w 0xc1c08082610675 0x40403782e48203 0xac44d406f860e 0x18d406c86bc8203)) (q (w 0x20f402a8378820b 0x177c13583c714ae 0xc1c19d806f0056 0x154335833a80ab) (w 0x1d0a02ac30700b2 0x252202cc147022a 0x183c1e0893f09d6 0x1c2c03f80730e4a))) (q (q (w 0x9fc06c802080df 0x18cc3ab81810832 0xe6c11b842d09d2 0x24c01586bb0b46) (w 0x124c4d541098ec2 0x13a442f87568243 0xa84090802101b2 0x24c01586bb0b46)) (q (w 0x1f2469241338e16 0x333409986331576 0x1b54084885d0b5e 0x4ce3b0870b03e2) (w 0x1d84385812100a9 0x29ac53c41578126 0x1d945b48981169a 0x4cc0ab87670b5e)))))))) (q (q (q (q (q (q (q (w 0x152099c0930ec2 0x35402c41578832 0x1b5401586bb00de 0x25242d8876702ae) (w 0x18cc049813309fa 0x4cc27e8949085a 0x31ac0a4864280b3 0x8d4300406f88aa)) (q (w 0x1b2c23583b7079e 0x23a099c6cf09d6 0x1ba047c995045a 0x1884047860100ee) (w 0x1f2423483d50702 0x13ac365813308a2 0x6f436480930436 0x2a54367406f80b2))) (q (q (w 0x11a4020860100ee 0x1a4449f86cb076e 0x1640de86c900de 0x323c20d80e080df) (w 0xcf41f98247034e 0xc1c02a867d0676 0x6d4049802b00de 0x1c6c2d7871680df)) (q (w 0x38652b833a811f 0x244411484c90572 0x222444589ab0742 0x104421e8981011e) (w 0x6d40498419082e 0xc04070413380de 0x6bc19f40e18126 0x260407084c90452)))) (q (q (q (w 0x60e2348093087a 0x2d2c06c89dd1495 0xac1cd8b691582 0x14344da418f8126) (w 0xf4c4238528833b 0x24ac0ce802315de 0x1af401085a308fa 0x13d42d880930056)) (q (w 0x842d881051636 0x60c21683ef0056 0xc140da806f0266 0x1d7a0cec0930676) (w 0xac3618617170a 0x31042b141a58126 0x185c3a581a509ea 0x6ac113819d0eda))) (q (q (w 0x113c102818f16c6 0xac0108059067e 0x4cc0c1842d0126 0x185a0cec1b500de) (w 0x36432c83910066 0x18ec5f983d918e6 0x1c6438d86c30d1a 0x10b4234802b0eaa)) (q (w 0x6ae04982bf0526 0x3442b28a651635 0x16c417484f509d2 0x1640df815d0356) (w 0x10a41f7802b0042 0x6d403781330306 0x346049819d066a 0x1844082803304ed))))) (q (q (q (q (w 0xac3a7870d0c6a 0x26040c740338126 0xe442298033031f 0x8402c81bf02ba) (w 0x4cc0c1842d0056 0x67414981b500de 0x1592019c0930eea 0xac0108033031e)) (q (w 0x10a421683ef0126 0x6d403781330306 0x2d8c63981a48067 0x34401984fd0b62) (w 0x60c049819d057e 0xce10281b500de 0xc0c142850b041d 0x6742b58033067a))) (q (q (w 0x1bc0c184690126 0x24c0c18197036a 0x1d72019c06f036a 0x346395880b176a) (w 0x16bc4008d0f0ebd 0xedc1e7817d01a2 0x13f427484eb08d6 0x24c0158021087a)) (q (w 0x36442f8b7e81a3 0x26045a589cf09d2 0x10b4049802b0b46 0x15942d8871a8307) (w 0x158c23583bb08ee 0xb920c7c4230852 0x1af4082819d90aa 0xa4c049802b0b46)))) (q (q (q (w 0x18ec06c819c834b 0xc0c0d285b10d86 0x10b415f818316c6 0x3842d1829301a2) (w 0xac09980210066 0x60e0da806f0126 0x1dc1dc8a950e95 0x1d120cec5b10c2e)) (q (w 0xea43088077152a 0x2d8c113818f033a 0x13845ab418f8126 0x2d2c2748b7f0b66) (w 0x10b40c78b691582 0x8401980e100b2 0x6d4037802b0266 0x24c0c1833f089e))) (q (q (w 0x10f411484c88067 0x60c19f844f0066 0x1bc0da809301c2 0x3863d4872c8067) (w 0xaec4e789a316fd 0x2d8a099c0930056 0x16c430841838606 0x16c435e418f8c2e)) (q (w 0x676049802b0d86 0xa7411c81030371 0x36413e827f052a 0x6f436386d10b46) (w 0x10b431041038302 0x1b4c108839b0206 0x10640104103837a 0x13a41418103034b)))))) (q (q (q (q (q (w 0x8442d886d70736 0x1bc0198b73199a 0x1640de80930056 0x1c6c2d8870e8067) (w 0x1d3c2d8875480b3 0x40e06a803880df 0x16d436041ab96f2 0x6e6049802b0d7a)) (q (w 0x7da0dec1ab1649 0x24c116820503d2 0x1e345bf41bf8066 0x1b020f1cac109d2) (w 0x63a0f2c6c30b5e 0x16c431d41e98ef2 0x83c11081e88413 0x24c01982050676))) (q (q (w 0x253c12941e9837e 0x84e049802b1036 0x11fa10bc77902c1 0x9840d384090ef2) (w 0xcc04982130676 0x84e0f481bf040a 0x24c02a802b1489 0x15428882650832)) (q (w 0x7a40df80930426 0x7a619e8092837f 0x1ccc1b241bf837e 0x84e5f9837d1392) (w 0x8d60c7814b0289 0x2a3423584510075 0x16c43ac403b8126 0x5413b42398ebe)))) (q (q (q (w 0xac4eb82351512 0xdd200ac43d0126 0x1264012c1b3004a 0x2d8c61784a70852) (w 0x6ce27a843d041e 0x3c213808b007d 0x7b44eb80150012 0x5e40d981710606)) (q (w 0x168c01080df04fe 0x8c40f880930056 0x1fc0ce843d04c6 0x10f200ac4f50ac6) (w 0x60a00ac0150832 0xac00a82531686 0x5621e82630126 0x106401080df04fd))) (q (q (w 0x67400a82390302 0x24c01585a3087a 0x64200ac1bf0462 0x86a01fcb610a2e) (w 0xc6407b8a8905a6 0x24c2d08015060e 0x98c17682310066 0xfc10b4015837e)) (q (w 0x94c05f80f7044e 0xcc015830713ae 0x24c19a820504c6 0x60e0df801503ce) (w 0x2cc109836307b1 0xac4eb87c30176 0x2d62059c2630126 0x24c01580730296))))) (q (q (q (q (w 0x63c21e8419085a 0x89c059830504ee 0x60c21e805916c6 0x24c00a833503ce) (w 0x2b4200ac1bf04c6 0x308c52581ab0292 0x2da421389fb1696 0x143412983050606)) (q (w 0x98c049802b0736 0x842059c015037e 0x1684264830305a6 0xbb411880330126) (w 0x2ee05981bf04c6 0x60e049802b03c9 0xcfc14981ab04f5 0x27a40c1802b0b46))) (q (q (w 0x2cc05d82310126 0x79c11481e28167 0x24c01580b3040a 0x540df82630066) (w 0x109444484a48167 0x2ee1e783c31116 0x14840d9c59308d5 0x5c05d84e908fa)) (q (w 0x94c4eb80bf0636 0x2cc00a802b060e 0x2ee0df82630126 0x11f42908abd0365) (w 0x94c05f80bb09d2 0x54059830713ae 0x6fc13180930056 0x2ce5f78022802b)))) (q (q (q (w 0x1e3205dc5a117dd 0x294c01141b3840a 0x60c10881bf8176 0xcc049833f084e) (w 0x121423e82ed002a 0xcc0df818283c7 0x6fe242847d002a 0x190435b89370b29)) (q (w 0x42405d86c313f2 0xac0df839b057e 0x24c17684fd0066 0x1b2c03b8c6a8177) (w 0xc5c321815509d6 0x180431082bf1492 0x24c13380bb0422 0x2ee049833f03c6))) (q (q (w 0x554049802b0379 0x27ec6118b7d1696 0xc1401582c1057e 0x2ec19f83010606) (w 0x21407040bb8126 0x60c0be818109d6 0x1d72042c0330176 0x2ee274875f0b5e)) (q (w 0x2ec5b484e916fd 0x38604983030602 0x13a43698bef0d71 0x24c01585a10736) (w 0x21407082ed0066 0x342042c0850176 0x69205dc1af1356 0x13a419f8b570266))))))) (q (q (q (q (q (q (w 0x13245a6839b09d6 0x24a068c0930056 0x109c25740e19132 0x6a4285838509d2) (w 0x24c06881ef0362 0x34604280e1079e 0xcfc5b4808f0175 0x34404283cf0126)) (q (w 0x8143bc408583d2 0x13a42d58033010a 0x24c042822d0056 0xcc042820503ea) (w 0x23e5da8020810b 0x1bda05dc5290045 0x163c29140d189d6 0x181a084c50b14e2))) (q (q (w 0x424102822d0ef2 0x8406c89dd0046 0x1c7c31484930702 0x1f241ea84eb0d66) (w 0x5401980930056 0x214401845101a2 0x67c43386ca8213 0x48402a83d5175e)) (q (w 0x24c29d80d10b42 0x13ac23583c90786 0x34604281090066 0x12e2084c3071021) (w 0x168454141218b42 0x5f601988348267 0x74c33e851f0d91 0x4c38586ff0c8e)))) (q (q (q (w 0x21400a81f10126 0xcc54e418381a2 0x8b410280d1074e 0x34d20d4c09303d2) (w 0xc546118a490b42 0xbb4183831b0632 0x24c04280330352 0x1f2444580e4835f)) (q (w 0x111422682850306 0xc6c0d7822902e2 0x1b3a072c093010a 0x34401986d50266) (w 0x60e2408a848267 0xe1c30581f30c99 0x11ac1e781830242 0x344019813300fe))) (q (q (w 0x131c049831b060e 0x34604280e50b2e 0xac1ae85a51319 0x16444d380930a76) (w 0x394049830701a2 0x3442c888af010a 0x19f2042c1a9010a 0x5f40f440d19352)) (q (w 0x1d9c2d8876081cb 0x12e41c387448243 0x158c09080330b42 0xc1458d4133810a) (w 0x60411c84f50126 0x27620c1c085033a 0x31411b85cb0092 0x8cc16b82d30b7a))))) (q (q (q (q (w 0x4cc26681830dae 0xcc2d0870d0eda 0x48403780e505da 0x13d40bf817b02b6) (w 0x2140ce81810472 0x2140c7803310d2 0x1be2d887448093 0xeac090838704ae)) (q (w 0x83c0f68879076e 0x1240be833f1512 0x60411c84f50ac6 0x67421e80e50126) (w 0x3641044049810a 0x674049802b020a 0xcc02481fa820b 0x126042843d085a))) (q (q (w 0x4863fc83af16c1 0x5e4102802504e5 0x106421481fb03ee 0x5401982bf0242) (w 0x9627a80930092 0x311c4e787f90165 0xac2d080251492 0xc1c17680150066)) (q (w 0x39402483150632 0x210c5bf40258126 0x2ce52489cf169a 0x7dc2d5820d1255) (w 0xcc049802b03f6 0x15b42c989e7010a 0x9427d80b3057e 0xc1c04281f10056)))) (q (q (q (w 0x39402483150632 0xafc2c440258126 0xc64183802b0166 0x24c0728049062a) (w 0x25d461140b3804a 0x9405984a71492 0xc1c17680330b42 0x12418a83190636)) (q (w 0x2552012c09301ca 0x44e16b80b38226 0xc6c012821b03be 0x3941768049060e) (w 0x21401980930b42 0x1684089821a804b 0x10f433d81df0066 0x7a2019c0850126))) (q (q (w 0x126049830701a2 0x24c0f4822108b1 0x12401982ed004a 0x21421e81f1002a) (w 0x24c5e1840881a3 0x24c113845881cb 0x34453d80e5067a 0x10f4024803305da)) (q (w 0x21400a81f10126 0x18143484015804a 0xce5158073031e 0x24c0128085044e) (w 0x1cc0c74049802a 0xafc024833e81a3 0x2d5a024c0150126 0x1a1c0bb807f0d22)))))) (q (q (q (q (q (w 0x5401280850126 0x10a455540e58092 0xcec03f86930ac6 0x24c072820f16c6) (w 0x12400a8025010a 0x109c1e080908093 0x1fc1108563067a 0x2460b8809301a2)) (q (w 0x24404985eb0065 0x5401280850092 0x24fc1e58040802b 0x14c42458a36804b) (w 0xc5420440498ff2 0x1b72042c0930632 0x28d2048c6d70b62 0x8dc0c081a50b46))) (q (q (w 0x14a427780230e0e 0xd4400a86c9006a 0xac3588017069e 0x55c02c40358126) (w 0x54049803509ce 0x1bc3a540358c4e 0x1be082809680b3 0xa4c277885f0471)) (q (w 0x54082819d0b46 0x10a423a84ac812f 0x24c0b988050666 0x89c277827881a3) (w 0x113c19f80d116c6 0x8c2788563012e 0x5404983f900de 0xac20c802100b2)))) (q (q (q (w 0x237c48240598126 0x2a4c18d8b790066 0x9401584190852 0xd402c86910126) (w 0xcc26a83d88067 0x139c01a8059002a 0x139c00a4033802a 0x1662778014806b)) (q (w 0x5401984e70879 0x25e2da863480df 0x54019863909ce 0x168c3e7833a81a3) (w 0x222401080d90126 0x34418a802b08a2 0x1bc01a80330372 0x22245d740d18126))) (q (q (w 0x34446488ad0b36 0xd463183150066 0x24c03780e103e2 0x1c5c2da870e81a3) (w 0x346019803501a2 0x1c5c2da831d0e1d 0x13bc4b340d98966 0x5406881b90302)) (q (w 0x582068c033006a 0x814110818116be 0x1024277833912ce 0x34416281b9010a) (w 0x54049802b0066 0x10f2068c01509ce 0x34601980d1006a 0x24a04bc0970c71))))) (q (q (q (q (w 0x1c40fc40e18956 0x81411380c502c2 0xa8419f87150ea6 0x24c2d1827d0526) (w 0x6ec0dc81810332 0x168413f82d7036e 0x1644b381810b46 0x86c05982ed0372)) (q (w 0x24c01585df060e 0x3440b980e103be 0x6e406a806f0066 0xcc27380970066) (w 0x106c0474033802a 0x57c0b080770056 0x1a6404987c71266 0x5406c8033087a))) (q (q (w 0xd400a84ef12ce 0xd611489e8802b 0x56019842d0029 0x236428840339586) (w 0x86420484f303fe 0x2e040f48215043e 0x248a02cc093002a 0x16410d895501aa)) (q (w 0x58420483f7012e 0x86410a821d0372 0x545c081e9043e 0x40c5b840598126) (w 0x10644ee802080df 0x206c011802b00de 0x24c02c8abf0a76 0xac14b89ce80e3)))) (q (q (q (w 0x16429d82151642 0x1c404980151702 0x2e02038c093067a 0x292c04980150fb6) (w 0x14ec34380711642 0x24c00a8b8100b2 0x16600a8b8109e6 0x82038c0150061)) (q (w 0x14ac20c8a4b1126 0xdf428487c90b2e 0x13dc2f6893f0046 0x86419a80b5010a) (w 0x545c0802b043e 0x24c02c83150632 0x224101408f80e2 0x2c4c008800b004a))) (q (q (w 0x545c084f910fe 0xc5418c8177011e 0x162008c09300b2 0xc6c0118b5b04ea) (w 0x275a012c09300b2 0x9401f8049017e 0xc640158011057e 0x24c02c8307062a)) (q (w 0xe1c2f2401180e2 0x2d6c4aa89491266 0x16418d84f909da 0x2e041e980710022) (w 0x212012c093002a 0x16400a8b8109da 0x1e2c09780a2807f 0x14a4507803b01fe))))))))) (q (q (q (q (q (q (q (q (w 0x71c27c85a50a42 0xc6c18c802b09da 0x13dc23e8059060e 0x1c404980151702) (w 0xfc4f48025067e 0x46049808f0022 0x4401182370ab9 0x16418d82ed0b42)) (q (w 0x2a240dc40118126 0x545c082190066 0x4418a8319139e 0x4604980590056) (w 0x2e02012c01516e9 0xc6452480150a66 0x1641838011062a 0x13b410d403b8126))) (q (q (w 0x16418380110076 0x4604980151702 0x2e0400884ed0879 0x2484048403b802a) (w 0x203c3ec830304ee 0xcfc19e8427041e 0xec04980151702 0xfe0088033033a)) (q (w 0x12b410a869316c5 0x86401d80110852 0x545c08093007e 0x83c19d8033004a) (w 0x2e04049803f042a 0x460088033002a 0x442fd40158ff6 0x1a0a019c79f004b)))) (q (q (q (w 0x13dc3cf8cc30f46 0x3b4087403b823a 0x1e5c1258a050be2 0xec27b879f1986) (w 0x3ac163403b89f2 0x13dc419879e807f 0x31442fd403b8076 0xee00884f30076)) (q (w 0x2400e87a51591 0x4bc0114049801e 0x106c2168c9e80b3 0xa02038c915029a) (w 0x1fca042c03d0a96 0x1c4216808508de 0x18c2694071922a 0x1c437080638d32))) (q (q (w 0x2160088117122a 0x18a044c0111231 0x1c4042814d0c8e 0x18e0088117122a) (w 0x1c631985710c75 0x21639685710e49 0x1bb2047c5710ead 0x2dec3294091885e)) (q (w 0xf42049c7450d7a 0x17da032c06900ca 0xd3204bc15302a2 0x4425440a38022) (w 0x2d603f86f68167 0x8a062c011030d 0x148c01140d1848e 0x386290802281b3))))) (q (q (q (q (w 0x8a072c5250045 0x4419640ff8f4a 0x41628682548207 0x8a087c50d07cd) (w 0xf7401141138a62 0x48628683e2822f 0x1632097c51d0045 0x92c01141338022)) (q (w 0x55e1278022829b 0xcba0afc24d0045 0x14343f841618022 0x5f6286886a82f7) (w 0x8a0bfc8c70045 0x2474011418391e2 0x63e44f8022830f 0x8a0ccc01111f9))) (q (q (w 0x2664011419d838e 0x6a61f68022834b 0xbba0d7c9410045 0x27d401141b18022) (w 0x6e64f88022836f 0x8a0ddc7f90045 0x2b5401141bd95fe 0x7160e28022837f)) (q (w 0x8a0e3cb2f0045 0x257401141df9656 0x796539802283c7 0x25ea0f3c50d13b5) (w 0x252c01141e98022 0x7be4ce802283db 0x1dea0f9cbcd0045 0x143433841f58022)))) (q (q (q (w 0x80e008878883ff 0x330a104c50d152d 0x1434607420d8a1a 0x8466718022841f) (w 0x8a0b3c1670045 0x143416c42138f46 0x85e4778022842b 0x25c210dc0110f35)) (q (w 0x119c011421d8a1a 0x8a62dd8022843f 0x8a116ca3b0045 0x169401142339822) (w 0x7e008801e846b 0x8a098c0110261 0x31540114237914a 0x8ee0088bf08473))) (q (q (w 0x8a122ca8f0045 0x443ee41918322 0x92e0088398848f 0x8a126c8050045) (w 0x68c011424f9382 0x94e00888288347 0x252029c0530045 0x48c01140958a1a)) (q (w 0x9561d280228247 0x8a12bc2d10045 0x1434564416f82de 0x97e286833684b3) (w 0x8a130c4a10045 0x4fc01140298052 0x66e0cd8022827f 0x8a133c2af0045)))))) (q (q (q (q (q (w 0x81c01142238446 0x4600880f4840f 0x8a04dc09b0045 0xdac01140f586d2) (w 0x9ce1df802284d7 0x32a05cc0b90045 0x90c01140cb8a1a 0x320414d837e8047)) (q (w 0x9d62aa80248487 0x58213bc54f0049 0x25401242798532 0x2c409281388503) (w 0x49652686c28163 0x124a09cc1310d6d 0x106436081250d62 0x9dc27b86b88507))) (q (q (w 0x21ec0be80a103d6 0x2863608283024a 0x1ab421f84f304b1 0x1064360821d0142) (w 0x55446485fe8143 0x4944648a1a824b 0x1ac4444841b0072 0x28605082830c82)) (q (w 0x1aac20c821d0165 0x2de411540a18142 0x28409c80208167 0x49634c85fe8143) (w 0x16b209cc5510501 0x10b40aac02116f2 0x5f652686c10832 0x11aa0f5c4f9117d)))) (q (q (q (w 0x1ac40aa8455042a 0x556050817d0d86 0x33c1db8a950d6d 0x21c42087e10d76) (w 0x11540aa825f0d32 0x284358817d0d86 0x5560a785fe8143 0x11540bec1490c81)) (q (w 0x52c09242838c3e 0x1902092c2830d62 0x1a62092c12508aa 0x5f430f42838d62) (w 0xfa42cd417d8506 0x54435689650636 0x1ac4141861f02fa 0x41c5324125824a))) (q (q (w 0xc6c30f833b07aa 0x17fc35884b5029e 0x52c320417d824a 0x49609285ff02fa) (w 0x1b0a0bec6a10049 0x4940be42838112 0x1f9c01242858f3a 0x187c35b8573051f)) (q (w 0x49436186410292 0xa5435889f2852b 0x11602283d4853b 0xa3a033c06707a9) (w 0xa5409288f905fa 0x4ec03483d4824b 0x1ac40928961062e 0x1a614e84b5052a))))) (q (q (q (q (w 0x1a4092c45307a9 0x27fa034c2950d62 0x34ec34786b90762 0x23e44fc86ab05f2) (w 0x106c08380210676 0x12d406783610d7a 0xa742ff86b10d66 0xdc2083c29500d2)) (q (w 0xa5403480cd0d62 0xa543588125020e 0xfc45fb828480d3 0x187c0aa82950d62) (w 0x3084012406980d2 0x1e744b9817c819b 0x27cc1be8baf0eee 0x41e35883f117ee))) (q (q (w 0x1aac35e897d0d85 0xc6c05b86ac8277 0x41c09d820705da 0x27cc03483cf151a) (w 0x2841f88bf70f3a 0x15cc00a40b78d62 0x11ac35b84550d86 0x1ac41f88bf7016e)) (q (w 0x1a40f58144816f 0x2b12083c0b716f2 0x1ac4083813b960a 0x1ab434e81f4820f) (w 0xbf20aac68f00d2 0x4041da83050636 0x13cc0aa89ab0d7a 0x17fc35883630862)))) (q (q (q (w 0x40635c86c1016e 0x1ac458280b30041 0x8406784648167 0x55605b8069082e) (w 0x2224010806908c9 0x2cc30f81550202 0x1acc27786b90d62 0x13cc34740b3820e)) (q (w 0x41c35980b300ee 0x24a203bc0b70bfe 0x5145bc8a7d160a 0x1adc08386b100ee) (w 0x2dc2ff807500d2 0x87a03bc1070d66 0xa02059c79d043a 0x11dc5f941019866))) (q (q (w 0x21e092808682ab 0x33a083c6b1020e 0x1aac0348a33016e 0xf52067c6b7020e) (w 0x19ec2ef859d09aa 0x1672092c4550636 0x7ae1888841073a 0x1adc3f383d50506)) (q (w 0x2b7a067c0cf0d62 0x2cc01241f58d62 0x1b0c2b981f5020e 0x2ce35b80cf08aa) (w 0x23a42a1407780ee 0x1dc20c842316f2 0x2cc05b85ff00d2 0x2ce20c8c2080ef))))))) (q (q (q (q (q (q (w 0xc8c01240b78f3e 0x41e04a80a2819f 0x4820fac7930049 0x34c11d412187d6) (w 0x8ee1c38748843b 0xcf2141c2930205 0x117c0124285860a 0xa5627f8024851f)) (q (w 0x9214ec181171d 0xdc37842a38562 0x43e087821e806f 0xb9a153c281043d) (w 0xabe1768329137a 0x5d41558b310059 0xafe46987188573 0xd241a284bb1701))) (q (q (w 0xb0636384b30a6e 0xb161a2834300b5 0xb3637c80df1175 0x272168c4e70e11) (w 0x1bd204ec347068a 0x160404e42d5858a 0xd241a1877c813b 0x1bd427a87050aae)) (q (w 0x121c38242c5858a 0xb16162869485af 0xb1216cc5810049 0xb3401282b109e6) (w 0x155c27b8704859b 0x6f2162c2c5059a 0xd0c1ab42cd8186 0x4333870106aa)))) (q (q (q (w 0x1c142aa83530006 0x637e86f909d2 0xe27682c105a1 0xb0616284570d5d) (w 0x6ec38a8549087d 0xac36f814d14e2 0x1c1416286af0582 0x6fa160c00309d2)) (q (w 0x139c23e81a30832 0x41608003029a 0x616286af09d2 0x78c5a2802f057d) (w 0x106405c847d092e 0x1c341a483450e12 0xe16286af0002 0x1abc01582830dbd))) (q (q (w 0xc920d1c2ed058a 0x5cc0b88211102a 0x68c4838289038e 0x2e426181df046e) (w 0x1a5410584ef029a 0xac36f800309e6 0x438682c50d5e 0xdb412b40038832)) (q (w 0x152c20280d302e7 0x1abc1a383450686 0x15cc0018715058a 0xd140b941a38dfa) (w 0x15cc16286af068e 0x5820b9c6fd0e32 0x189417682a502a2 0x5cc07580ef02de))))) (q (q (q (q (w 0x1b7c38c81a30df2 0x1c5416286af0056 0x28bc34a41738006 0xd0418883cd0426) (w 0x3ac07780ed02de 0x34c0b982c50d5e 0x1be42a5840481db 0x1c541a3834301da)) (q (w 0x1aba076c0d30006 0x3b607682c500a6 0x8b20b7c497031d 0x7bc1a08b13061e) (w 0x5cc0c9816f0446 0x63c0a6828b0342 0xb5c16286af01da 0xc38a83490686))) (q (q (w 0x2ec2000c0010e1a 0x16e40ef822d005e 0x6840b980010172 0x3b40c7814d0516) (w 0x1b1a000c2c50d5e 0x637e8001013a 0x153c16283950d5d 0x404a87050002)) (q (w 0xe16a84f50003 0x400184f70d29 0xae4079887e8003 0x11ac1b083d08007) (w 0x22b434c87c703d6 0x13bc2db409d88aa 0x3ce079800a81db 0x25402684c30171)))) (q (q (q (w 0xa440c5812282df 0x71c0a6816f01de 0x72404a82550006 0x21fa077c02b009a) (w 0x71c07784cf0552 0x25402682550392 0x102c515814681df 0x63c04c80d3197e)) (q (w 0x62c0d381ad1702 0x3cc00582cd037a 0x2122014c029038e 0xfe430d8ab502a2) (w 0x19940b381f31402 0x47408d810d102a 0xc34014814d0056 0x77c04d812b0612))) (q (q (w 0x28ba014c11d021a 0x5444f1409982a2 0x13040d283648137 0x7f407740f389aa) (w 0x48e1af841e81df 0x1bb41e6819b0c55 0xab410f8099028a 0x18d460e80950e4e)) (q (w 0x48c31a80d509e2 0x7345c086bd0e1e 0x7340e784ef01de 0x3be0318a068133) (w 0x194c0e68b81055a 0x1d144b6859d0622 0x25460e80f3043e 0x266278870f0132)))))) (q (q (q (q (q (w 0x25c311814f0c05 0x3ce4bf8626812f 0x349c0a783f10c2d 0x13bc27f41238e36) (w 0x59e0ce82448257 0x5820b7c5550911 0x2c4453f41738922 0x2e8c0c141938016)) (q (w 0x5443f580d30a1e 0x3ac31a802b0dda 0x5346574183812a 0x64a0d1c259003a) (w 0x62c60e80990466 0x534013818f0fa2 0x143c0d1818309de 0xc4408f4183812a))) (q (q (w 0x13c4156411f85ca 0x18c2798b81140e 0x19f417588270ca6 0x62e60e87450132) (w 0x47a0c9c09905d5 0x30740c58009000e 0x305a003c0990326 0x3bc329411f89e2)) (q (w 0x3be4cf82e90622 0x1c11881830929 0xacc37681ed0ed6 0x13cc068821f183a) (w 0x305c04a811f000e 0x34416e80ee81a3 0x2e0460e8745055a 0x26408f800709e6)))) (q (q (q (w 0x1e60b84ef182e 0x26620c8c7b0049 0xe22068c229000e 0x112c3d384410156) (w 0x1e40a0844b0266 0x13cc5c0807f00f6 0x1db45db8c1d0286 0x1d1432984b30d02)) (q (w 0x236046802480f3 0x92055c2ad1215 0xb643a240ef8a1e 0x4ce60e8024823f) (w 0x6e40a882ed04f1 0x46c07f893b0dda 0x3bc00780170012 0x31ec20c87368307))) (q (q (w 0x1cda0c5c2710ab2 0x209c36b41938836 0x11ac1cf8135023e 0x31c00483d508a6) (w 0x5c0c581830c6a 0xeec4448056823f 0x1bb40a8801708d6 0xe9c029812d0056)) (q (w 0x15a0c1c11f0d7a 0x54400b8183160a 0x14c096802b0dda 0x15e08f86bd074e) (w 0x60e1f887af0e6d 0x4b40c1891f0c21 0x15c39382610dae 0x1bb40a88745002e))))) (q (q (q (q (w 0x18d408f86bd0056 0x1d4043872680af 0x27cc36b86111466 0x1af43a2801704c2) (w 0x25aa0c1c057023e 0x42c14689f30856 0x31c0af80170012 0x2f4022410b81c6)) (q (w 0x31c00b838d01ca 0x1af40af802b0306 0x2c2022c057023e 0x115404f831f00ca) (w 0x5c04e88410f8e 0xaa41364065801e 0x42c2e28065008a 0xadc02b811f0d7a))) (q (q (w 0x47c35e80570216 0x11404a8172808b 0x1b5c096802b0dda 0xac37686d705e6) (w 0x34c4ee874480af 0x48409a4065808a 0x18d406380670182 0x18445fb876b0ffa)) (q (w 0xfe41eb80650022 0x1d143a78681002e 0x9c5c0802b0dda 0x11402b811b0492) (w 0xc3409b40658002 0x19e08d80c70b8a 0x19c0648419058d 0x1f4421b818d160a)))) (q (q (q (w 0x19439b87eb103e 0x2402b8249004e 0x15e015800f002e 0x5c004811b1055) (w 0x13dc1c74065801e 0x445c04067825a 0x7a43b0409f8002 0x19c3ac809f09e6)) (q (w 0x1bb4022874f0d02 0x15c3b680650056 0x24439b83f10c22 0x1db4032802b002e) (w 0x1d40c2406580ae 0xedc308872704be 0x19442086990f8e 0x1d1400b80570eda))) (q (q (w 0x5c4f94057808a 0x15c0a88635071a 0x1af202bc02b0dda 0x1160228057020e) (w 0x2c6a02bc4f3013d 0x1e40fe806589ea 0x1bb42898bbd004e 0x336404640678056)) (q (w 0x41c35e806709ea 0x1f141bb4075808a 0x2e045e0821b0526 0x2ef40048143055a) (w 0xac3768bb70a26 0x1d400787eb0eda 0x1af402280670dae 0x1d143b6845d020e)))))))) (q (q (q (q (q (q (w 0x232004c0450ca6 0x9c04f40678aa2 0x18d434c861100ce 0x1d3c340801701ae) (w 0x1af401586ed0a26 0x5040048045020e 0xac3768513177a 0x2602281070d7a)) (q (w 0x25420c8cd50049 0x173a004c0090e6e 0x98407740678296 0x3164441861100ce) (w 0x5c20d842d0e6e 0x2402286530e8a 0x3164228813280cf 0x5c1fc842d07aa))) (q (q (w 0x1af2033c19300ce 0x77446b407596f6 0x174c2f38471070e 0x23141ed40798bc6) (w 0x110c223844900f2 0x194c052895b113a 0x1144e38635177a 0x1d841c38c17090a)) (q (w 0x1c9c3a2800909de 0x1cdc069805880f3 0x194c3a285fd0282 0x271c31a8009177a) (w 0x1660338079008a 0x1e629684191a01 0x1d403c828f00b1 0x194c03386350e8a)))) (q (q (q (w 0x4fc15e4075808a 0x16403a809304c2 0x2402280670c6a 0x1e003850e8013) (w 0x2b2022c0010b81 0x400f40598002 0x60008010803f 0x1af45c0892b04f9)) (q (w 0xa411b40119412 0xe1c02d8b748053 0x1d8439383670e8a 0x3c202dc4ef06de) (w 0xac00780678836 0x1e600485e880eb 0x1c012407580ea 0xac048ca09011b))) (q (q (w 0x13c08b810e8127 0xc1402d840f09ea 0x1d403c8093001e 0x87c43d8b1a801f) (w 0x4bc00784ef09ea 0x1d4049805b081e 0x13c3f48064809f 0x3e04984ef001e)) (q (w 0x1af431a89c71321 0x434413841b0056 0x344048400f801e 0x232007c02b001e) (w 0x2b84163404f8a5a 0xa44116828b0f42 0x3c63d854d029a 0x3442f480250ed6))))) (q (q (q (q (w 0x24003804f090a 0x18d2004c41b0832 0x4414c825d0842 0x34c00786ed09f2) (w 0xe9c02986bd0012 0x1c04c404f89ea 0x18d41568816800f 0x1c01380eb1702)) (q (w 0x1bb400480d3009e 0xb2403e4007801e 0x3e2a58b2c8013 0xc82013c55904fd) (w 0x15245cc404f853e 0x19601581c480b7 0xbea004c7510011 0xb243bf407594de))) (q (q (w 0x23666c802480f3 0x7da048c5510049 0x24e0a183270596 0x9204cc20d0049) (w 0x1ef4012409f84b2 0x2b604a8276814b 0x92058c2ed02c1 0x101c31040bd8f2e)) (q (w 0x7fc01240c18d96 0x2963cb80a4818f 0xe340a889f30c69 0x326376870f0a26) (w 0x34618b831316f9 0x39627b84ef03ad 0xb2075c17903f5 0x126427484b1154a)))) (q (q (q (w 0x2d4075834b06b2 0x3940da817109ea 0x5a40b284f71702 0x3ac27781d281d7) (w 0x13dc0e940eb89ee 0x1262077c17509de 0x74c0b881950962 0x13bc083c4f709d2)) (q (w 0x5941a5835902d2 0x76c2ce410b81d6 0x25141c381e1021a 0x13d427b812903a6) (w 0x25427785f309c6 0x42c2748191020a 0xd6c1a781690cf2 0x3bc07280eb02ca))) (q (q (w 0x3be03387ee81cb 0x17cc32f8553122d 0x159c07041058f82 0x5c40ca8499020a) (w 0x13a408381d30bd2 0x3ac07284ef09ee 0xd2c1a7835902d2 0x37c3dc40e182ca)) (q (w 0x60413f80d30fde 0x16dc01240e58aae 0x95432f855709e6 0x3ae0b280e10bba) (w 0x8c407580e51701 0x5a412a80bb0cbe 0x3842ee8165069e 0x2b607085dd015a)))))) (q (q (q (q (q (w 0x198c07081b10bb9 0xbc41c540e5815a 0x240438d82d30b3a 0xd3c05d823106b2) (w 0x39411a80bb00ca 0x23dc271817103c2 0x6d427984ed03aa 0x5941ad834f02d2)) (q (w 0x19d2032c0ad0cc6 0x16741c586790fca 0x8c433289010e36 0x5a411a80bb0056) (w 0x6c4331834f06b2 0x75c0e884bf03c2 0x6d4056866300ca 0x19607085dd02ca))) (q (q (w 0x1c5a056c7e50049 0x15243dc80e18832 0x16da072c5dd0aaa 0x5c03240eb89e6) (w 0x7a032c9b7140a 0x41e03f81058416 0x454362410b9702 0x1064041410f8dce)) (q (w 0x16142358659043e 0x20c1e288888107 0x52427684f9138e 0x262a041c3f10072) (w 0x341a7801701e2 0x1812041c02b0106 0x31430a40f1829e 0xc6c10c8a8906e6)))) (q (q (q (w 0x1aa068c0d1060a 0x1854532854d054e 0x8645be82bb04d2 0x53c068833d0676) (w 0x4ec3ec802b00d2 0x20c46f803901e2 0x3400b80ee80d7 0x193a041c02b07e2)) (q (w 0x2fd413e818109de 0xac034814901aa 0x1ac5c080830072 0xac5fa82a280d7) (w 0x20c03580390292 0x1a420c86570542 0xe404181490056 0xe40788b0480d7))) (q (q (w 0x66a041c06b11be 0x10640158125042a 0x48c2b98d2281a3 0x106407d80c501a2) (w 0x237c078808308d6 0xac034803900d6 0xfc404b406b8836 0x54c3074083922a)) (q (w 0x20e0798082818b 0x20a068c17b0049 0x61a035c06b0836 0x15427f408389aa) (w 0x94077c2b10f26 0x28e12c80a281e3 0x1d0207dc1c31701 0x152c01241178456))))) (q (w 0x4863f68024823f 0x50208cc0ef0231 0x48e03b86b7047a 0x4a60ae815b03f5) (w 0x1b6a096c0770c81 0x97c6d30406 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,3689641574558494621713),(1,9187320822454533054599),(2,5030617007165167375155390891647008),(3,1080982120619196528),(4,1035945570025824288),(5,98967590600839),(7,544983388365709337),(8,72544035498902454085812246),(10,136353804632186),(12,107212048482320),(13,76473413581729653935284369),(14,15704932475),(15,30225543783293934528364558),(16,14362787926),(17,824258247879999602),(18,999542),(19,391843407506751510),(20,842273747042017394),(21,1581239),(22,1121499123901980838),(23,139100771770541),(24,1925166),(25,136354878374010),(26,132504104542361),(27,9150449799521846689814),(28,14429650968),(29,1116995523670524024),(30,14362001441),(31,614083246332735893521032347799),(32,136903963197585),(34,1823976541990764550),(36,1053948977983152251),(37,7600923335263932358715),(38,15704973435),(39,136905372483741),(40,927847086555775009),(41,102816619053134),(42,139102583791803),(43,8670420110342636175377),(44,34456525915544701768908806),(45,4464575984431777832985),(46,136902083837985),(47,113811735674913),(48,1035945574522609696),(49,12886179873),(50,64986515114354248252702858),(51,968373985577418886),(52,12214255649),(53,1761313),(54,37178638273130614130860064),(55,10200997911),(56,1135035759159369752),(58,1035941176207401042),(59,12215099446),(60,927820692035207190),(62,14362820694),(64,9150449853955188408377),(65,9335174026811630264434),(66,1135035762783248462),(67,113812473880729),(68,8389574747),(70,1080990362594336880),(71,1053968765031506022),(72,8188223575),(73,2398342468351690014734),(74,1007731),(75,105563317993505),(76,136354877882483),(77,355820108381544473),(78,1139517370903273625),(79,15704440947),(80,12214755382),(81,15704416311),(82,1135043460976001210),(83,5608458752491461664792),(84,127008022659096),(85,72543149739887109530312736),(86,837749804301860982),(87,869298093518168209),(88,103908211359776),(89,136904634187895),(90,113262784274447),(91,15436529783),(92,1017931176080760946),(93,124258908258418),(94,136354878636154),(96,62266542583543798929244207),(97,1859759),(98,1053921484755968033),(99,126458199490675),(100,131954281152545),(101,626472622134709627167687671923),(102,126458199982202),(103,16711630966),(104,1116998268892373056),(108,134155586650226),(112,14430003320),(114,8486380556107341938807),(116,43433930907686),(117,13087662203),(118,15503745147),(119,15705055355),(120,15705055350),(121,107215269855265),(122,869297544567668850),(123,98968060395688),(125,102815948431406),(126,1135043461982617789),(127,7158178972145177116786),(128,15436529779),(129,35738154893360),(130,34155844045687832680071182),(131,34155844108748123940339744),(132,76473192036149335736828076),(133,52592442567800425267085344),(135,105565599039515),(136,12483526683),(137,139104933027954),(139,1035877398157582358),(140,15704481856),(143,8188272727),(144,105565599481920),(145,100059182268438),(146,76473708549490298035011741),(148,3154403342),(149,16913326203),(150,12214255644),(151,1117019163908325434),(152,7718264919),(156,942167),(160,2147696662),(161,2147696654),(162,2147663886),(163,1745010702),(166,102816619585650),(170,136903090782365),(171,102816350888050),(176,35738154893344),(177,873790146729820294),(178,873792345753075846),(179,76473745650166571254595698),(181,9298194941127722131495),(182,873791246241448070),(183,468430992672743462),(185,55312857545690234961002522),(187,107214464712872),(190,138550679879734),(191,1017928977057505394),(196,100616656707630),(199,842273746773524594),(200,1139547610090717298),(203,136902151200949),(204,8187994167),(205,1139531664957284466),(206,1139542662825287794),(207,113262180548635),(210,1139534964968824946),(212,124259109585010),(213,100065759125527),(215,1099002568255373426),(217,797193762584780842),(219,1121520564580032626),(221,1139547610090455154),(224,14905446625006609326090),(239,846779546565165170),(242,1139547610761625714),(243,626472622134709627167352127603),(246,1139547609687883890),(250,15704998006),(255,126458199466099),(257,8188272743),(259,1139527816330846322),(260,1135043461646278768),(262,136354877857907),(263,1117005965272440910),(265,76471457997163812218822770),(267,124255217016946),(270,55310754540297489769226254),(271,121510464962674),(273,1017931725836279922),(274,126998894870554),(277,56630687948822),(279,7600896327964785492000),(283,842273747041992818),(284,963869287847886962),(285,1116958685466845259),(288,968375087236817043),(289,837769594503962681),(291,35738087784477),(293,563013181447528527),(294,1121523863517569138),(295,846779546565034098),(296,950361788171845811),(297,8389574763),(298,56524034345510701504708722),(299,842273745968218226),(300,15704481907),(304,102816619323506),(307,1139531664151781490),(309,869297544567799922),(311,1035930181091385402),(313,9335106458522696040562),(314,8188125271),(320,966771),(322,106115422879901),(323,7084252321034669391886),(327,13893034102),(330,16913350774),(331,9335174029561348718773),(334,463918594133516335),(342,1080977167783157775),(343,56522964056007522262638625),(344,15705235579),(353,8855473096552094556231),(367,508942495712141337),(378,544983387358937113),(379,10133700622),(401,16711630971),(403,35738154827808),(432,132504171552921),(447,12483256440),(457,8486430120988587327510),(459,8855301925681393688590),(473,126456320450662),(474,67078330392679),(478,1040393640692121632),(486,1139514622124163105),(492,16711778498),(495,1116998823077904536),(504,118210520391825),(506,1116998272918962240),(509,3948013107173992554522),(511,69520835334965726346870798),(512,64877025181718),(513,64877025083414),(521,136903627735234),(537,783676368243613728),(559,13893034107),(561,463918595677175855),(566,138548666654744),(569,50031738748950),(573,963870379506663450),(574,15705358563),(577,100615380738087),(583,508963386433069073),(589,102265050628118),(591,7600878292671192629274),(593,9298086840439994327101),(622,105562780680225),(623,1135035761172635702),(639,16913350779),(641,409871001162473501),(659,102265050628110),(662,1117024664419229808),(671,138553901146214),(687,544971293066715168),(706,139102651023554),(707,4612235521361185693788),(731,15705071739),(749,5756032717176168636448),(756,1080944184179867760),(762,76170960576697540607934512),(822,47832447057946),(844,139101241286801),(846,1116998272919207993),(852,128655075270710),(858,8188248129),(962,126456320278555),(963,1117021365884346474),(967,4464621008333423632416),(969,15704998011),(970,126458199482487),(971,136354878636151),(974,136353804632183),(975,136354878374007),(985,927847086018904097),(990,16912957563),(995,139102114037913),(999,833230805940879382),(1002,117657945956491),(1003,1117005969500332110),(1007,13893058683),(1010,837749804301860987),(1014,105565599522880),(1023,62266763944472683376664608),(1027,9335133469124001595504),(1028,508932598966394894),(1032,8633923006042299809964),(1042,4501487472134567878682),(1052,4612235519711515328554),(1058,103916131229862),(1065,409871000759820320),(1071,4353895502947090292758),(1072,463901001343385614),(1073,463901001410535438),(1084,7674638260566769148044),(1087,98967590625448),(1092,14430077122),(1095,1117019165250478158),(1099,1035933479626268736),(1100,12953493680),(1104,1035913683047555097),(1110,1802441),(1118,553978492321464352),(1125,16174760059),(1128,67078129066049),(1134,14429143064),(1135,85772108693537),(1141,8486466157489234174016),(1142,544983388030165042),(1151,7158178969948368552070),(1162,105563586494497),(1163,68727396507755),(1173,8855473083357954695207),(1180,1117010369292337304),(1181,869297544366366874),(1186,8633918497494601515146),(1197,563008783400951837),(1201,62127709175825),(1202,13758603409),(1206,1139540462862344379),(1216,132504104689837),(1218,43433863675930),(1225,136902151053457),(1253,72542633375163836296192038),(1257,1117019164310954048),(1258,14363025554),(1265,355814610286411801),(1267,14765645969),(1269,106114214731921),(1270,106115490029721),(1273,106663165239441),(1275,1035941176207663182),(1282,968374537145409671),(1283,50029926785038),(1292,4169256924873861890073),(1297,508942495175229454),(1301,113259361722383),(1303,43433863675926),(1304,508942496047685664),(1308,62266542601593933043187744),(1311,927847080649941007),(1315,58640023505268317957251218),(1319,213862662881379),(1332,136903359299730),(1339,53199082445646305766228104),(1347,16913080476),(1349,508942495779250208),(1350,116562259886225),(1359,842272097908883612),(1377,1974318),(1379,927843780974084118),(1382,927841582420713487),(1390,32437740740622),(1391,136904030306461),(1393,9298194954321929101383),(1416,842273747646120104),(1417,98967590600871),(1439,8523238036351483216022),(1443,1139513522210095258),(1449,128656685883470),(1450,4353895502396998934550),(1451,927840490828922958),(1453,10469466139),(1460,136905372475561),(1466,1892398),(1468,117659959230487),(1469,50031470288921),(1472,1425454),(1476,9150620988537844391975),(1479,47832514355238),(1483,463918595677175822),(1491,1035911484024561697),(1493,1695790),(1494,43433863626774),(1506,4612194960923368480800),(1529,136903157891229),(1531,136902218064017),(1532,7600923351755667136544),(1542,481920898216353809),(1550,138554572234864),(1552,126458199982199),(1554,1080962878159519856),(1561,126456051982451),(1575,9335151511563211907253),(1576,136355146326136),(1580,1117024663345487984),(1586,927843781712404495),(1590,138548129783824),(1592,4169428079254035619857),(1593,106115422855313),(1596,102264782938136),(1598,1035927980054863896),(1604,391856601444909081),(1606,8854941601973519376416),(1617,391839008252174353),(1648,113262180917326),(1662,869297544030822539),(1673,102264246067216)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577352 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x4ce431832b171d 0xf2095c12b0049 0x9208fc06b023e 0x13bc00d4135841e) (w 0x4ee08a8224826f 0x4fe26e89f30c59 0x52630089f30c41 0x13a43a2813b0dad)) (q (w 0xc20a5c4e90e4e 0x3194082406d80da 0x198427b8b8102b7 0x57609d814b0da2) (w 0x13dc3038c0d1701 0xbcc025872d026e 0x1c941de86f705da 0x52c274815d0d96))) (q (q (w 0x13dc085413789de 0x4dc33b873f0e3e 0x892085c4f50296 0x13d408586e3021e) (w 0x18c36481488217 0x43e085815102a6 0x7e406984830be9 0x18cc03f8bad0d32)) (q (w 0x54406287250e16 0xbcc34c872c818b 0x209437b80510f66 0x2e0410580c507f6) (w 0x45427780c909ee 0xf4274810f0b02 0x4fa028c10b00d6 0x54403180510dfe)))) (q (q (q (w 0x1e740fa40518216 0x42c02884ef00d6 0x1fb408f405189ea 0x14608580510de2) (w 0x1daa007c00f0c45 0x1d4c344872b020e 0x19840ad86d6818b 0x279c04b40c98da2)) (q (w 0x8341404087810e 0x27a085c051020f 0x19b403e409f89ce 0x47e20d807c821f) (w 0x24e2097c051025d 0x1a641f88a8d115a 0x80c3a0413788aa 0x14409781150e92))) (q (q (w 0x1b4402b8792827f 0x1b241f886010cc2 0x1b2c2318b8080af 0x10020a4c45f09e6) (w 0x1f40a486ab01be 0x1b3c21c843b00ae 0xecc08887930b4e 0x22f202bc051027e)) (q (w 0x1b43a241498486 0x52422f88cb033e 0x1e4c02b8581059e 0x31940a14057827e) (w 0x1e4c22f84f31702 0x167426a888880db 0x1e4c10f816105da 0x1aac36e86c9021e))))) (q (q (q (q (w 0x1b404087df00da 0x1b6097810b00ae 0x13ac5c089850e55 0x13cc002408189da) (w 0x13c4002c0c51702 0x9cc2c240c58102 0x1c5c00280c5021f 0x1dcc01980bd0102)) (q (w 0x1b402b810b00a2 0x223c4298740800b 0x13b45c080250a92 0x18c434c860c8103) (w 0x1442758080818b 0x4fe03f80308103 0x5260a18025111e 0x4dc15282470c9d))) (q (q (w 0xe1c4b1860d018a 0x223c3c387070e82 0x11f40d285490a5a 0x2040288149004a) (w 0x42c02b806d000a 0x43a036c051017a 0x1e542a4870709e2 0x140858051004a)) (q (w 0x80c3af406d80da 0x16028800500da 0x50c3c9813f19c1 0x143ef8057000a) (w 0x160c3de812e800b 0xa9446e4057800a 0xbcc08a874902c2 0x1ef402b82f302e6)))) (q (q (q (w 0x29202bc0050b06 0x1402880570b06 0x160c02887bd0066 0x274c0904005800a) (w 0x2f2002c051000a 0x1a6436e405780d6 0x1b636486010c42 0x15e02880570009)) (q (w 0x27cc03685810dfd 0x1ef46898c790b06 0x5440a9806300ae 0x1e5c0904057800a) (w 0x14035805700a2 0x7e094801e800b 0x10ca028c2ab0481 0x20c209405789e6))) (q (q (w 0x20613a807c80db 0x2a411789e316e9 0x2dd2041c02b0836 0x20c03e80df158e) (w 0x1acc09d86aa8107 0x13d401580830d6e 0x1ac09c803c8107 0xf42ac81f4814b)) (q (w 0xac041806900d6 0xac066408389de 0x3382054c08300d6 0x96c02c40c5975a) (w 0x3361da86da80b3 0x1ec13f805904f9 0x702021c0430302 0x218c02381d9008a)))))) (q (q (q (q (q (w 0x36c06e813d10c2 0x512022cb81130a 0x2e04021c1410086 0x37c08f806e808f) (w 0x1be01586ab00b3 0x1bc24d81550199 0x1ee04186d30d92 0x198425984f30089)) (q (w 0xac35580830da6 0x1145178030808b 0x11a022c07b0d96 0x1aac137809509e6) (w 0x11403786d30056 0x1aca022c0830dae 0xac02c86b700ae 0x1f2023c4f1008a))) (q (q (w 0x67c37f83f10456 0x11cc03c81110f0a 0x13c402380830282 0x99c0924045808a) (w 0x112023c02b08aa 0x15e054804589ce 0xbd463c87c70189 0x4442798b810302)) (q (w 0x2543de837f008e 0xf406f80830766 0xac022806900d6 0x1f92022c0570646) (w 0x1140068013002e 0xac05b81f500ae 0x9440c840458106 0x88443c40478376)))) (q (q (q (w 0x116c12683a30472 0x87c1f784ad151a 0x2fdc0208993150e 0x7345c04041885a) (w 0x1660e58b8080af 0x13ea037c1f10115 0x8045c0407983e2 0x20e0618b8080f7)) (q (w 0x2e02045ca471701 0x7c44a240a9940a 0x1960328b808187 0x2e02062c1f11021) (w 0x84c5c0403b8076 0x36e0f88108819b 0x4206ec8ff1701 0x3ac5c0401183e2))) (q (q (w 0xf6035803c81d7 0x4262e48a4f02dd 0x12085c1990df5 0x23ac007410f808a) (w 0x1b610f806c801f 0xf6404b89651229 0x3ca08ac42d0223 0x45608a811f885a)) (q (w 0x1bfa043cadf010d 0x68458941218262 0x11c1318296824b 0x33c08740478376) (w 0x4a620c810e819f 0x9c406785590042 0x4c60228bf8825f 0x1bca09ccadd0c31))))) (q (q (q (q (w 0x234209dc6eb04a6 0xc8c23e80471866 0x1af402286ad021e 0x2f1427a812f0d86) (w 0x1a435586ad09e2 0x2eac09786bd008a 0x10640d7404789d6 0x44e089819d08fa)) (q (w 0xc8c09480610049 0x21a030c4f5021e 0x11c022805f023e 0xc9a023c061021e) (w 0x11c02286cb0096 0x17e05f89d48097 0x31c030c419020d 0x20205fc1070646))) (q (q (w 0x20608783230832 0x59c00489170ebd 0x1064018847d0eae 0x2043ac86d3000a) (w 0xa1a040c0bf008a 0x11c02286c5147e 0x20402380c8817f 0x47e02381308193)) (q (w 0x22040c0c90102 0x33c08780810832 0xe5a040cb750013 0x2fdc05f40c997ee) (w 0x11c6328526817f 0x33c5ad8984819f 0x2fdc05f820b0096 0x4e2025c10f0102)))) (q (q (q (w 0x181a05fcc8900fe 0x33e02386291946 0x33c644862f003d 0x12c21680471456) (w 0x4a403e811f0416 0x20200fc10f0102 0x7c36b8727191a 0xbcc38d401f808e)) (q (w 0x23442a88a310322 0x156c19180e100fa 0x1b243878b75021e 0x7c1a8834f0dc2) (w 0x172004c0450012 0x10b404b401f97ee 0x7c004810f008a 0x7e004810f008a))) (q (q (w 0x114079842d0009 0x2b0c002c01f0012 0x7e216810e8013 0x12e02380450ffd) (w 0x32240498bf7014d 0x181a040c07f017e 0x1c8451c800117ee 0x12c06080810cde)) (q (w 0x7c004810f008e 0x18a004c12900fa 0x1140878009009e 0x27540c84009800a) (w 0x3407280ac803f 0x13a40048013002e 0x261648005800a 0x12022c23f0009))))))) (q (q (q (q (q (q (w 0xc2c00240478602 0x1f60e480048097 0x12040c1cf0009 0x3fc002405780ae) (w 0x29e17080048127 0x12056c11d0009 0x46c00240bf860a 0x33e17280048183)) (q (w 0x12070c2e90009 0x53400240e58622 0x3ee07d800481e7 0x1202cc0590009) (w 0x55c00240ff860e 0x46e16d8004821f 0x1208ec17f0009 0x2604002411f831e))) (q (q (w 0x4be4b680048253 0x12098c1b70009 0x77c00241399622 0x4fe59f8004827b) (w 0x120a4cb470009 0x30c002414b98e6 0x53611b80048187 0x120abca9f0009)) (q (w 0x314002415b9276 0x5761278004818b 0x12029c0530009 0x954002402d805a) (w 0x58612b800482bf 0x12017c02f0009 0x88c0024169879a 0x3d607a800482df)))) (q (q (q (w 0x120b8c26b0009 0x15400240b98172 0x126024800480ab 0x120b9c1970009) (w 0x334002403b8076 0x36e06d8004819b 0x1206ec0dd0009 0xabc0024179850a)) (q (w 0xe001800482f7 0x1204ec09d0009 0x201c00240298052 0x60e130800482ff) (w 0x12003c0070009 0x24021400599fa 0x1d9441c87728013 0xad40c4802c8087))) (q (q (w 0x61e0268024830b 0x4620c5c04d0131 0x1d920c7c6a90abe 0x10e021872b0476) (w 0x9435482b108f5 0x12400f41938062 0x1c7a00fc0950562 0xc40c34049822e)) (q (w 0x45e018818a812b 0xe07d800301b9 0x79a00fc01f09fd 0x11c4f640dd8236) (w 0x8411888ec808f 0x314400e81190d52 0x15e02b80330562 0x190436182ff064d))))) (q (q (q (q (w 0x36208cc6ad00ee 0x3f608d80d981fa 0x1904361895b0d65 0x46e35b80770d76) (w 0x384176818f0049 0x15c01d879f0062 0x2de434c811a8077 0x8424f81410cda)) (q (w 0x36606c80ce80af 0x1e7c01d810d0325 0x1ac02a82948077 0x39400d809681c3) (w 0x18c5618295013a 0xc401d879f01c2 0x2dc01880f08037 0x106403a80208077))) (q (q (w 0x161c14c863280eb 0x124118843504f6 0x2b8c05d80570246 0x1d420183d30586) (w 0x6bc5bc852b0726 0x10b405b802102ce 0x20c00f84190846 0x4045618bab0062)) (q (w 0xa0200fc01b0076 0xee00f806b1842 0x43c088808b067d 0x6bc1e985690176) (w 0x4c4211842d00ea 0x1ac01d8bab0106 0x1bc200dc01b003e 0x374079400f801e)))) (q (q (q (w 0x19405e401f808a 0x7c0a4887f0312 0x3ec018801b009a 0x45c00d401f80b2) (w 0x5740d480fc8077 0x11f400d803b01e6 0x53200fc01f0062 0xc4026801f0132)) (q (w 0x144063401f8036 0x3ec001887f0306 0x6c0c28031009a 0x53420c80c68007) (w 0x6c026801f0006 0x211401f40038062 0x7e01582890522 0x192001cac30005))) (q (q (w 0x6c01d80b900f6 0x29c02c803108fa 0x5b400f403f8006 0x33405e80a902c6) (w 0x3cc09e8029042e 0xc026847d0076 0xe018801b007e 0xec07981a901b1)) (q (w 0xc423e801b0006 0x25400d4003807e 0xee20c81fe803f 0x2e200fc003003e) (w 0xc423e801f0832 0xa02001c01b0006 0x92c371401b83fe 0xa00fc6f30dce)))))) (q (q (q (q (q (w 0x3a4395400396ea 0x99462740319712 0x6ca01fc17501b6 0x52c5ab4045836a) (w 0x28c05040499326 0xa028c10109de 0x5cc0244057945e 0x1adc503812c8093)) (q (w 0xb2032cacd00b3 0x28ba016c2b5031a 0x1d6105807f043a 0x6a030c4ef00c1) (w 0x4d200dc06109de 0xbdc148406180ea 0x12c5ab8b1300fe 0x12e0178139018a))) (q (q (w 0xac20c801f0dc9 0x14400d802d0096 0xc02880750006 0x181c5fb84a2803f) (w 0x19bc3718001077a 0xb4025801f0e42 0x14400d80030056 0x600d800300f2)) (q (w 0x6c12c802b01a1 0x14403080510002 0x400d82590006 0x5fc14b8c248003) (w 0x324329401f805e 0x7c3b6874512b6 0x1c9c001802b005a 0x2c4065401f8ec2)))) (q (q (q (w 0x824017813f0526 0x1bb400f814501a6 0x4156808d0056 0x6c12c800300a2) (w 0x27a00dc4e90003 0x41c000801b0076 0x14414780018036 0x7e27a80008037)) (q (w 0x26200dc01b0076 0x144000845f003e 0x172000c0a50036 0x31c4376401b810e) (w 0x7e37186e90c06 0x188c35689e30dc5 0x5a41038136805b 0xbe0008063012e))) (q (q (w 0x50c069810d02c1 0x40298003145e 0x4029800300fe 0x12e00487228077) (w 0x1ada016c02d0005 0x6ac03b86410a06 0x22028c003145e 0x1acc39189f70356)) (q (w 0xb4001800100a2 0x217c5d3405d89de 0x30845fb869d001e 0x18c034809716f2) (w 0x13bc02e806b007a 0x17601d800f8006 0x188c47580d7006d 0x2fdc01e806b09de))))) (q (q (q (q (w 0xde02e809700c6 0x1fc0a88a230c69 0xa40da800300a6 0x17403180370002) (w 0x512007c00f09ce 0x1762ac8037959a 0x22030c0850049 0x1c4012407581aa)) (q (w 0x20e0d5805680f7 0x12a042c5030c81 0x6ac50c800709d2 0xc00080510d66) (w 0xa028c02d0072 0xc03f80590136 0x16420c87d680b3 0x14601c802d00a2))) (q (q (w 0x1ad202cc1ab145d 0x3c016805716a6 0x2de402e805116f2 0xb600180510042) (w 0x1ea028c5590275 0x1564017805102a2 0x18c034809717ee 0xb6007802d007a)) (q (w 0x146016806b0075 0xc0b087d50185 0x2eb202ec00101e6 0xc31186e501ae) (w 0x174086800100a6 0x1ee007802d00a2 0x402989850005 0x18cc1fd862c810f)))) (q (q (q (w 0xc043803d02a2 0x174086800100a6 0x1ec007802d00a2 0xb626f8024801f) (w 0x1ba406a85570011 0x3a028c6230d5a 0x1d4374405d89e2 0x24ac17a40758d5a)) (q (w 0x1ee35e86350ed6 0x1ab4374805b0de1 0x1a74545805b8c46 0x13d400740878042) (w 0x14c02880028117 0x146000800f074e 0x402e808b0225 0xc03a8622811b))) (q (q (w 0x3c1d380530f3e 0x1a740018a8b0002 0x400783a700a6 0x4003808b011a) (w 0x64203ac00f09d6 0x17423e81bb00be 0x17e03a80010116 0x22c02f808700f5)) (q (w 0x14c03a80210006 0x17e000800f074e 0x17e02f84eb001d 0xbe02f8115005d) (w 0x18c2028c08b00a1 0x400182df0012 0xa64008400982fa 0x308400486bd0c6a)))))))) (q (q (q (q (q (q (w 0xa004c00316f2 0x82c08c40119432 0xa5463e80110006 0x400783a700a6) (w 0x144004800700ba 0x400783a700a6 0x3c275808b005e 0x13bc12986ea800f)) (q (w 0xe9c029806b0f3a 0xbc3798001001e 0xc02d80070222 0x3c1d38053007a) (w 0x2600381110002 0xc045829d174d 0x44434e8069007a 0x3c1d38053000e))) (q (q (w 0xf7a003c0090002 0x1b407f821f0336 0x26003800100aa 0x3e000821f03d9) (w 0x13a4007803f07bd 0x1c02a80ff0006 0x1e426c8888801f 0x2410f812f001e)) (q (w 0x1c000800300aa 0x4517804a8013 0x1e7c06a800f8006 0xe420c80650056) (w 0x13bc003802b0006 0xbe0248a2a8023 0x446108b79001d 0xdc00384ef0056)))) (q (q (q (w 0xac0088b790006 0x35402b400f800e 0x4401781448023 0x46003800301aa) (w 0xac00880590c51 0xac08d80070006 0x46003800f0012 0x20a017c08f0ebd)) (q (w 0x18201bc0070056 0x2401580370fae 0x46c0038011001e 0x1c00780090056) (w 0x29a2007c4f50013 0x7b40f281910742 0x13c423e816f01fe 0x46000800700aa))) (q (q (w 0x1c00484f101dd 0xac3cf8025006f 0x24003800f0022 0x8c45aa802e8023) (w 0x169c00e807101aa 0x13c4008800f0006 0x1d0201cc0250012 0x31f42ab864f16f6)) (q (w 0x2401581550072 0xac016800f000e 0x1c008800909e2 0x3c003802b0166) (w 0x1c015800f0066 0x264c11c4009806e 0xffc0a7846c801f 0x28ac5f983b7004a))))) (q (q (q (q (w 0x13c4273804111be 0x156402a800309de 0x240358069007a 0x4600080070056) (w 0x3e0b9814b001d 0xf42ac80550255 0xac004806b00d2 0x13c0ab402d800e)) (q (w 0x1c0b98b690252 0x3c0aa88de8067 0x44016803300f2 0x2403580010006) (w 0x2284318400f800e 0x89c3e7833e8023 0x22640228170805b 0xac00480690002))) (q (q (w 0x55a019c003000e 0x52c0c08033005a 0x156400188df0022 0x1ac5bc8069007a) (w 0x1c277802b0012 0xcc29f80248023 0x13bc00880bf07be 0xf42ac806b00aa)) (q (w 0x1c015800900d2 0xf42ac80f1001e 0x1c015800900d2 0x260558002800f) (w 0x3e105878f0061 0x1b9c44b80890de5 0xb621680068023 0x26001800f0011)))) (q (q (q (w 0x1b8c34c84e71395 0x1ba40c080070022 0x13c400186ad09de 0x4620d8006801f) (w 0x4401084e70011 0x26007802d09de 0x1adc03b80850d65 0x13c400780030012)) (q (w 0x39c0af40098076 0x3e003800101c6 0x47c14580230249 0xa4040807d001e) (w 0x3e003800101e6 0x7c1db815307fd 0x2fdc5f987b300fe 0xf4001801b09de))) (q (q (w 0x24031800706c2 0x127408481588037 0x1ba4378848f0302 0x3e400080030dda) (w 0x5ea00fc03d000e 0x82c0a38103021a 0x1c8c3ac829b00fe 0x7c01e80df0eba)) (q (w 0xd8400d84ef0006 0x49c0078069000e 0x8e259800900c6 0x60401e807f0265) (w 0xc44f987b28063 0x13bc001801f0046 0x1a400383610036 0x240318127001e)))))) (q (q (q (q (q (w 0x1a004c4f10966 0x176c010400f813a 0x1a6400782b10d52 0x13fc00480070006) (w 0xb41fa800f8012 0x6c00786b48037 0x3e01680110f3a 0x18c04e85590255)) (q (w 0x3c01e8069000e 0x8c40c080268023 0x24001801d005e 0x37c0038063013a) (w 0x44007803d00d2 0xf40348559004a 0x4601d800f801e 0x6e0078009030d))) (q (q (w 0x6c62c854b0085 0x18c04e8029036a 0x13a4008806b007a 0xb41d3804d000e) (w 0x400780530012 0x1ac3cb801a8013 0x2601680090022 0x27ac0a5804702ad)) (q (w 0x2022007c0070012 0xac0018c6d02d6 0x11c00340118012 0x27ac0a5800b0012) (w 0x56a005c0070012 0x2b400280f501ee 0x592002c0090002 0x24c0ad80cf0182)))) (q (q (q (w 0x2c00480bf0002 0x3c05f80af000a 0x3072000c009000e 0x1cc07784ef0022) (w 0x420d805518da 0x60018009000e 0xd8401a812902ad 0x40038009008e)) (q (w 0x421680148003 0x2401580070836 0x2001c3510003 0xd3c0004005801a) (w 0x261a58000800f 0x2005c0130001 0x19a4000400d802e 0x463818000801f))) (q (q (w 0x103a009c0ed0001 0x1c002800d00ce 0x4c138810b0012 0xf408240158002) (w 0x244007c00f0022 0x1ac4015811d0dc2 0x4c2f480b5002a 0x2c0068001000a)) (q (w 0x465ba80070006 0x153c2ab811d0d61 0x4e0008003000e 0xcfc53b81ad02ed) (w 0x1b840a581791132 0x218c00c82050416 0x140058001091e 0x1b84090800e802b))))) (q (q (q (w 0x54358802b023a 0x1c1c2f480b500de 0xc00380010022 0xe00680050016) (w 0x4c01280eb0001 0x400180110e0e 0x514069840e8007 0x2400386fb007a)) (q (w 0x2b0c00140058002 0x405a8004800f 0x2e5c2748706800b 0x2d400286ff070e) (w 0x1bdc00184e70e16 0x13c4001c0070002 0x4c01280010b6e 0xc00084f50e0e))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  intro h15 h31 h79 h80 h95 h108 h109 h112 h114 h119 h123 h128 h184
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u48 := (R u112 Z2435 112)
  have u55 := (R u119 Z2806 119)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u206 := (R u184 Z3826 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u140 := (R Z3434 u209 209)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2577352 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R u119 Z1168 119),(R (R Z2193 u44 44) u171 171),Z3902⟩,⟨Z329,Z1369,(R u34 (R u18 Z2560 18) 34),Z4009⟩,⟨(R u108 Z595 108),Z1527,Z2875,Z4087⟩,⟨Z935,(R u108 (R u98 Z1839 98) 108),(R u63 Z3140 63),Z935⟩⟩,⟨⟨(R u1 Z103 1),Z1222,(R u108 Z2259 108),Z3924⟩,⟨(R Z404 u80 80),Z1404,Z2665,Z4029⟩,⟨(R (R Z667 u79 79) u109 109),Z1547,(R (R Z2959 u123 123) u125 125),Z4106⟩,⟨(R u82 Z998 82),(R u98 Z1948 98),(R u63 Z3232 63),(R u82 Z998 82)⟩⟩,⟨⟨Z194,Z1264,(R Z2300 u173 173),Z3944⟩,⟨Z455,Z1439,Z2733,Z4048⟩,⟨(R (R (R u15 Z747 15) u31 31) u143 143),Z1659,(R Z3015 u114 114),(R Z4127 u109 109)⟩,⟨Z1048,(R u112 Z2046 112),Z3325,Z1048⟩⟩,⟨⟨Z282,(R u82 Z1316 82),(R u63 (R u15 Z2398 15) 63),Z3985⟩,⟨Z536,Z1490,(R Z2800 u114 114),Z4066⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1736 98),(R (R Z3094 u44 44) u188 188),Z4158⟩,⟨(R u82 Z1107 82),Z2106,Z3670,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1190,(R u108 Z2200 108),Z3907⟩,⟨(R Z348 u79 79),(R (R Z1389 u95 95) u123 123),(R (R Z2616 u55 55) u179 179),Z4013⟩,⟨(R u108 Z611 108),Z1532,Z2901,Z4093⟩,⟨Z948,Z1875,(R Z3199 u190 190),Z948⟩⟩,⟨⟨(R u65 Z126 65),Z1226,(R u112 (R u108 Z2266 108) 112),Z3928⟩,⟨(R u1 Z420 1),Z1423,Z2691,Z4033⟩,⟨Z704,Z1618,(R (R Z2964 u123 123) u125 125),Z4111⟩,⟨(R u82 Z1008 82),Z1959,(R u63 Z3239 63),(R u82 Z1008 82)⟩⟩,⟨⟨(R u1 Z212 1),Z1273,Z2338,Z3949⟩,⟨Z491,Z1447,Z2755,Z4052⟩,⟨(R u15 Z778 15),(R u34 (R u1 Z1669 1) 34),(R u63 Z3023 63),(R Z4131 u109 109)⟩,⟨Z1058,(R u112 Z2054 112),Z3469,Z1058⟩⟩,⟨⟨Z293,(R u82 Z1328 82),(R u112 (R u108 Z2472 108) 112),Z3990⟩,⟨Z547,(R (R Z1497 u95 95) u125 125),(R u127 (R u119 Z2837 119) 127),Z4073⟩,⟨(R u82 (R u65 Z866 65) 82),Z1763,(R u108 Z3113 108),Z4162⟩,⟨(R u82 Z1114 82),(R u108 (R u98 Z2145 98) 108),Z3771,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1200,(R u112 (R u108 Z2250 108) 112),Z3914⟩,⟨Z383,(R (R Z1393 u95 95) u123 123),Z2624,Z4018⟩,⟨(R u15 Z622 15),Z1536,(R Z2933 u185 185),Z4097⟩,⟨Z961,Z1905,Z3221,Z961⟩⟩,⟨⟨Z139,Z1235,(R u108 Z2273 108),Z3934⟩,⟨(R u65 Z437 65),Z1427,(R Z2699 u114 114),Z4037⟩,⟨Z717,(R (R Z1630 u31 31) u160 160),Z2992,Z4116⟩,⟨(R u82 Z1012 82),(R u119 Z1987 119),(R u63 Z3266 63),(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1282,(R u112 Z2369 112),Z3956⟩,⟨(R Z510 u66 66),Z1464,Z2781,Z4057⟩,⟨(R u15 Z783 15),(R u98 (R u65 Z1695 65) 98),(R u63 Z3030 63),Z4147⟩,⟨Z1070,Z2060,Z3496,Z1070⟩⟩,⟨⟨Z306,Z1341,Z2512,Z3994⟩,⟨(R Z559 u79 79),Z1503,(R u127 (R u119 Z2846 119) 127),Z4077⟩,⟨(R u82 Z906 82),Z1790,(R u63 Z3126 63),Z4166⟩,⟨Z1129,(R u108 (R u98 Z2157 98) 108),Z3823,Z1129⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1213,(R u112 (R u108 Z2255 108) 112),Z3918⟩,⟨(R Z400 u80 80),Z1400,(R Z2644 u123 123),Z4022⟩,⟨Z638,Z1541,Z2946,Z4101⟩,⟨Z970,(R u98 Z1937 98),(R (R Z3225 u125 125) u128 128),Z970⟩⟩,⟨⟨Z184,Z1251,Z2295,Z3938⟩,⟨(R u65 Z447 65),Z1432,(R (R Z2724 u55 55) u181 181),Z4044⟩,⟨(R Z721 u80 80),(R (R Z1654 u95 95) u128 128),Z2998,Z4121⟩,⟨Z1027,Z2021,(R u63 Z3273 63),Z1027⟩⟩,⟨⟨(R u65 Z239 65),Z1287,Z2375,Z3960⟩,⟨Z522,(R (R Z1473 u31 31) u157 157),Z2793,Z4062⟩,⟨(R Z803 u48 48),(R u98 Z1730 98),(R u63 Z3037 63),Z4154⟩,⟨(R u18 Z1077 18),Z2077,Z3559,(R u18 Z1077 18)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z1363 u31 31) u155 155),(R Z2538 u114 114),(R Z3998 u109 109)⟩,⟨Z565,Z1510,(R u127 (R u119 Z2852 119) 127),Z4081⟩,⟨Z917,Z1796,(R u63 Z3136 63),Z917⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),Z2170,Z3896,(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z1176 u95 95),(R (R Z2195 u44 44) u171 171),Z3903⟩,⟨Z330,Z1370,(R u34 (R u18 Z2561 18) 34),Z4010⟩,⟨Z599,Z1528,(R u119 Z2888 119),Z4089⟩,⟨Z937,(R u108 (R u98 Z1840 98) 108),Z3177,Z937⟩⟩,⟨⟨(R u65 Z115 65),Z1223,(R u112 (R u108 Z2261 108) 112),Z3925⟩,⟨(R Z405 u80 80),Z1406,Z2678,Z4030⟩,⟨(R (R Z668 u79 79) u109 109),Z1551,(R (R Z2960 u123 123) u125 125),Z4108⟩,⟨(R u82 Z999 82),(R u98 Z1949 98),(R u63 Z3233 63),(R u82 Z999 82)⟩⟩,⟨⟨(R u1 Z205 1),Z1265,(R Z2302 u173 173),Z3945⟩,⟨Z460,Z1440,(R u119 Z2739 119),Z4049⟩,⟨(R (R (R u15 Z748 15) u31 31) u143 143),(R u34 (R u1 Z1663 1) 34),(R Z3016 u114 114),(R Z4128 u109 109)⟩,⟨Z1051,(R u112 Z2051 112),Z3327,Z1051⟩⟩,⟨⟨Z283,(R u82 Z1319 82),(R u63 Z2399 63),Z3986⟩,⟨Z541,(R Z1494 u95 95),(R Z2802 u114 114),Z4067⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1739 98),(R (R Z3096 u44 44) u188 188),Z4159⟩,⟨(R u82 Z1108 82),(R Z2111 u109 109),Z3703,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1191,(R u108 Z2205 108),(R Z3908 u109 109)⟩,⟨(R Z352 u79 79),(R (R Z1390 u95 95) u123 123),(R (R Z2619 u55 55) u179 179),Z4014⟩,⟨(R Z612 u80 80),Z1533,(R Z2911 u128 128),Z4094⟩,⟨Z951,Z1882,(R Z3200 u190 190),Z951⟩⟩,⟨⟨(R u65 Z128 65),Z1227,(R u112 (R u108 Z2267 108) 112),Z3929⟩,⟨(R u1 Z421 1),Z1424,Z2692,Z4034⟩,⟨Z705,Z1623,Z2965,Z4112⟩,⟨(R u82 Z1009 82),(R (R Z1982 u55 55) u167 167),(R u63 Z3242 63),(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z221 65),Z1274,Z2339,Z3950⟩,⟨Z497,Z1455,Z2757,Z4053⟩,⟨(R u15 Z779 15),(R u98 (R u65 Z1689 65) 98),(R u63 Z3024 63),(R Z4132 u109 109)⟩,⟨Z1063,(R u112 Z2055 112),Z3488,Z1063⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1329 82),(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128),Z3991⟩,⟨Z548,(R (R Z1499 u95 95) u125 125),(R u127 (R u119 Z2840 119) 127),Z4074⟩,⟨(R u18 (R Z900 u2 2) 18),Z1766,(R u108 Z3117 108),Z4163⟩,⟨(R u82 Z1115 82),(R u98 Z2148 98),Z3773,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1202,(R u108 Z2252 108),Z3915⟩,⟨Z385,Z1394,(R u119 Z2627 119),Z4019⟩,⟨Z628,Z1538,(R Z2934 u185 185),Z4098⟩,⟨Z963,(R u34 Z1911 34),Z3222,Z963⟩⟩,⟨⟨Z146,Z1236,Z2281,Z3935⟩,⟨(R u65 Z440 65),Z1428,Z2700,Z4038⟩,⟨(R Z718 u80 80),(R (R Z1631 u31 31) u160 160),Z2994,Z4118⟩,⟨Z1021,(R u119 Z1996 119),(R u63 Z3268 63),Z1021⟩⟩,⟨⟨(R u65 Z232 65),Z1283,(R u112 Z2370 112),Z3957⟩,⟨Z512,(R (R Z1469 u31 31) u157 157),Z2782,Z4059⟩,⟨(R u15 Z785 15),(R u34 Z1714 34),(R u63 Z3031 63),Z4149⟩,⟨Z1072,Z2064,Z3498,Z1072⟩⟩,⟨⟨(R u15 Z308 15),Z1343,Z2513,Z3995⟩,⟨(R Z560 u79 79),Z1504,(R u127 (R u119 Z2847 119) 127),Z4078⟩,⟨(R u82 Z907 82),Z1792,(R u63 Z3127 63),Z4167⟩,⟨Z1135,(R u108 (R u98 Z2158 98) 108),Z3866,Z1135⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1214,(R u112 (R u108 Z2256 108) 112),Z3921⟩,⟨(R Z401 u80 80),Z1401,Z2647,Z4023⟩,⟨Z650,Z1542,Z2947,Z4102⟩,⟨(R u18 Z971 18),(R u98 Z1942 98),(R (R Z3226 u125 125) u128 128),(R u18 Z971 18)⟩⟩,⟨⟨Z186,Z1259,Z2296,Z3939⟩,⟨(R u65 Z449 65),Z1433,(R (R Z2726 u55 55) u181 181),Z4045⟩,⟨(R Z723 u80 80),(R (R (R Z1655 u80 80) u95 95) u128 128),Z3003,Z4122⟩,⟨Z1037,(R u112 Z2039 112),Z3317,Z1037⟩⟩,⟨⟨Z244,(R u18 Z1290 18),(R Z2380 u109 109),Z3982⟩,⟨(R u15 Z524 15),Z1478,Z2794,Z4063⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1731 98),Z3071,Z4155⟩,⟨(R u18 Z1081 18),Z2088,Z3560,(R u18 Z1081 18)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z1364 u31 31) u155 155),(R Z2539 u114 114),Z4005⟩,⟨Z573,Z1512,(R u119 Z2855 119),Z4082⟩,⟨Z922,(R u108 (R u98 Z1827 98) 108),(R u63 Z3137 63),Z922⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),Z2185,Z3899,(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1182,(R Z2196 u171 171),Z3905⟩,⟨Z332,Z1375,Z2594,Z4011⟩,⟨(R u108 Z606 108),Z1529,(R u119 Z2891 119),Z4091⟩,⟨Z940,(R u98 Z1841 98),Z3196,Z940⟩⟩,⟨⟨(R u65 Z118 65),Z1224,(R u112 (R u108 Z2262 108) 112),Z3926⟩,⟨Z406,Z1413,Z2681,Z4031⟩,⟨(R (R Z670 u79 79) u109 109),Z1552,(R (R Z2961 u123 123) u125 125),Z4109⟩,⟨(R u82 Z1000 82),Z1955,(R u63 Z3235 63),(R u82 Z1000 82)⟩⟩,⟨⟨(R u1 Z207 1),Z1267,Z2329,Z3946⟩,⟨Z472,Z1444,(R Z2751 u125 125),Z4050⟩,⟨(R (R (R u15 Z749 15) u31 31) u143 143),(R u34 (R u1 Z1666 1) 34),(R Z3017 u114 114),(R Z4129 u109 109)⟩,⟨Z1052,(R u112 Z2052 112),Z3328,Z1052⟩⟩,⟨⟨Z287,(R u82 Z1323 82),(R u63 (R u15 Z2401 15) 63),Z3988⟩,⟨Z542,(R (R Z1495 u95 95) u125 125),(R Z2804 u114 114),Z4068⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R Z3097 u44 44) u188 188),Z4160⟩,⟨(R u82 Z1109 82),(R Z2112 u109 109),Z3756,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1192,Z2211,Z3912⟩,⟨(R Z378 u136 136),(R Z1391 u123 123),(R (R Z2620 u55 55) u179 179),Z4016⟩,⟨Z618,Z1534,Z2912,Z4095⟩,⟨Z952,(R Z1900 u109 109),(R Z3201 u190 190),Z952⟩⟩,⟨⟨(R u65 Z129 65),Z1228,(R u112 (R u108 Z2268 108) 112),(R Z3930 u109 109)⟩,⟨(R u1 Z423 1),Z1425,(R Z2696 u114 114),Z4035⟩,⟨Z706,(R (R Z1628 u31 31) u160 160),Z2966,Z4113⟩,⟨(R u82 Z1010 82),(R (R Z1983 u55 55) u167 167),(R (R u63 (R (R Z3247 u31 31) u55 55) 63) u191 191),(R u82 Z1010 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1277,(R u112 Z2367 112),(R Z3951 u109 109)⟩,⟨Z498,Z1456,Z2762,Z4054⟩,⟨(R u15 Z780 15),(R u98 (R u65 Z1692 65) 98),(R u63 Z3025 63),Z4141⟩,⟨Z1064,Z2056,Z3489,Z1064⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1331 82),Z2488,Z3992⟩,⟨Z554,Z1500,(R u127 (R u119 Z2841 119) 127),Z4075⟩,⟨(R u82 Z901 82),Z1777,(R (R Z3119 u123 123) u128 128),Z4164⟩,⟨(R u82 Z1119 82),(R u98 Z2151 98),Z3774,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1210,(R u108 Z2253 108),Z3916⟩,⟨Z392,Z1397,(R u119 Z2632 119),Z4020⟩,⟨(R u15 Z634 15),Z1539,(R Z2935 u185 185),Z4099⟩,⟨Z964,(R u98 Z1932 98),Z3223,Z964⟩⟩,⟨⟨Z159,Z1247,Z2283,Z3936⟩,⟨(R u65 Z443 65),Z1429,(R (R Z2721 u55 55) u181 181),Z4039⟩,⟨(R Z719 u80 80),Z1643,Z2995,Z4119⟩,⟨Z1023,(R Z2006 u111 111),(R u63 Z3269 63),Z1023⟩⟩,⟨⟨(R u65 Z237 65),Z1285,(R u112 Z2371 112),Z3958⟩,⟨(R u15 Z518 15),(R (R Z1470 u31 31) u157 157),Z2787,Z4060⟩,⟨Z788,(R u34 Z1715 34),(R u63 Z3035 63),Z4151⟩,⟨Z1074,Z2065,Z3500,Z1074⟩⟩,⟨⟨(R u15 Z309 15),Z1344,Z2525,Z3996⟩,⟨(R Z561 u79 79),Z1507,(R u127 (R u119 Z2849 119) 127),Z4079⟩,⟨(R u82 Z910 82),Z1794,(R u63 Z3128 63),(R u82 Z910 82)⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),(R u98 Z2160 98),Z3868,(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1216,(R u108 Z2257 108),Z3922⟩,⟨Z402,Z1402,Z2652,(R Z4024 u109 109)⟩,⟨Z652,Z1545,Z2948,Z4103⟩,⟨(R u18 Z972 18),(R u98 Z1943 98),(R (R Z3227 u125 125) u128 128),(R u18 Z972 18)⟩⟩,⟨⟨(R Z190 u66 66),Z1260,(R Z2297 u173 173),Z3942⟩,⟨(R u65 Z450 65),Z1437,(R u119 Z2727 119),Z4046⟩,⟨(R u15 Z735 15),(R (R (R Z1656 u80 80) u95 95) u128 128),Z3004,Z4123⟩,⟨Z1038,(R u112 Z2042 112),Z3323,Z1038⟩⟩,⟨⟨Z275,(R u18 Z1297 18),(R u63 Z2394 63),Z3983⟩,⟨(R u15 Z529 15),Z1479,Z2795,Z4064⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1732 98),(R (R Z3092 u44 44) u188 188),Z4156⟩,⟨(R u18 Z1083 18),Z2093,Z3613,(R u18 Z1083 18)⟩⟩,⟨⟨Z319,(R (R Z1366 u31 31) u155 155),(R u34 (R u18 Z2551 18) 34),Z4006⟩,⟨(R (R Z588 u44 44) u140 140),Z1514,Z2859,(R Z4083 u109 109)⟩,⟨Z926,(R u108 (R u98 Z1836 98) 108),(R u63 Z3138 63),Z926⟩,⟨Z1156,Z2190,Z3900,Z1156⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1187,(R u108 Z2198 108),Z3906⟩,⟨Z333,Z1381,(R (R Z2615 u55 55) u179 179),Z4012⟩,⟨(R u108 Z607 108),Z1530,(R u119 Z2895 119),Z4092⟩,⟨Z941,Z1866,(R Z3198 u190 190),Z941⟩⟩,⟨⟨(R u65 Z125 65),Z1225,(R u108 Z2265 108),Z3927⟩,⟨(R u1 Z417 1),Z1421,Z2682,Z4032⟩,⟨Z671,Z1606,(R Z2962 u123 123),Z4110⟩,⟨(R u82 Z1007 82),Z1958,(R u63 Z3237 63),(R u82 Z1007 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1268,Z2336,Z3948⟩,⟨Z486,Z1446,Z2753,Z4051⟩,⟨(R (R (R u15 Z750 15) u31 31) u143 143),(R u34 (R u1 Z1668 1) 34),(R u63 Z3019 63),(R Z4130 u109 109)⟩,⟨Z1057,Z2053,Z3427,Z1057⟩⟩,⟨⟨Z288,(R u82 Z1325 82),(R u63 (R u15 Z2402 15) 63),Z3989⟩,⟨Z546,(R (R Z1496 u95 95) u125 125),(R u127 (R u119 Z2834 119) 127),(R Z4069 u109 109)⟩,⟨(R u82 (R u65 Z864 65) 82),Z1746,(R u108 Z3111 108),Z4161⟩,⟨(R u82 Z1113 82),(R Z2115 u109 109),Z3765,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1197,(R (R Z2222 u111 111) u123 123),Z3913⟩,⟨Z382,(R (R Z1392 u95 95) u123 123),(R u119 Z2621 119),Z4017⟩,⟨(R u15 Z621 15),Z1535,Z2919,Z4096⟩,⟨Z960,(R Z1903 u109 109),Z3220,Z960⟩⟩,⟨⟨(R u65 Z130 65),Z1231,(R u108 Z2269 108),Z3932⟩,⟨(R u1 Z426 1),Z1426,(R Z2697 u114 114),Z4036⟩,⟨Z716,(R (R Z1629 u31 31) u160 160),Z2978,(R Z4114 u109 109)⟩,⟨(R u82 Z1011 82),(R (R Z1984 u55 55) u167 167),(R u63 Z3265 63),(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z226 65),Z1280,(R u112 Z2368 112),Z3955⟩,⟨(R Z509 u66 66),Z1457,Z2779,(R Z4055 u109 109)⟩,⟨(R u15 Z782 15),(R u98 (R u65 Z1694 65) 98),(R u63 Z3029 63),Z4145⟩,⟨Z1069,(R u112 Z2057 112),Z3493,Z1069⟩⟩,⟨⟨Z300,(R u82 Z1332 82),Z2499,Z3993⟩,⟨Z558,Z1501,(R u127 (R u119 Z2843 119) 127),Z4076⟩,⟨(R u82 Z902 82),Z1789,(R u63 Z3125 63),Z4165⟩,⟨(R u82 Z1120 82),(R u108 (R u98 Z2154 98) 108),Z3814,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1211,(R u112 (R u108 Z2254 108) 112),Z3917⟩,⟨Z395,Z1398,(R u119 Z2633 119),Z4021⟩,⟨Z637,Z1540,(R Z2938 u185 185),Z4100⟩,⟨Z966,(R u98 Z1936 98),(R (R Z3224 u125 125) u128 128),Z966⟩⟩,⟨⟨Z172,Z1248,Z2285,Z3937⟩,⟨(R u65 Z446 65),Z1430,(R (R Z2722 u55 55) u181 181),(R Z4040 u109 109)⟩,⟨(R Z720 u80 80),(R (R Z1653 u80 80) u95 95),Z2997,Z4120⟩,⟨Z1025,Z2011,(R u63 Z3271 63),Z1025⟩⟩,⟨⟨(R u65 Z238 65),Z1286,Z2374,Z3959⟩,⟨(R u15 Z519 15),(R (R Z1471 u31 31) u157 157),Z2788,Z4061⟩,⟨Z789,(R u34 (R Z1729 u2 2) 34),(R u63 Z3036 63),Z4153⟩,⟨Z1075,Z2076,Z3524,Z1075⟩⟩,⟨⟨Z310,Z1355,(R Z2537 u114 114),(R Z3997 u109 109)⟩,⟨(R Z563 u79 79),Z1509,(R u127 (R u119 Z2850 119) 127),Z4080⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z1795,(R u63 Z3135 63),(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),(R u98 Z2161 98),Z3895,(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1217,(R u108 Z2258 108),Z3923⟩,⟨(R Z403 u80 80),Z1403,Z2656,Z4028⟩,⟨(R (R Z666 u79 79) u109 109),Z1546,Z2958,(R Z4104 u109 109)⟩,⟨(R u82 Z997 82),(R u98 Z1944 98),(R Z3229 u128 128),(R u82 Z997 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1262,(R Z2299 u173 173),Z3943⟩,⟨(R u65 Z452 65),Z1438,(R u119 Z2730 119),Z4047⟩,⟨(R (R u15 Z746 15) u143 143),(R (R (R Z1657 u80 80) u95 95) u128 128),(R Z3013 u114 114),(R Z4125 u109 109)⟩,⟨Z1039,(R u112 Z2045 112),Z3324,Z1039⟩⟩,⟨⟨Z277,(R u18 Z1299 18),(R u63 Z2396 63),Z3984⟩,⟨(R u15 Z531 15),Z1481,Z2799,Z4065⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1735 98),(R Z3093 u188 188),Z4157⟩,⟨(R u82 Z1103 82),Z2094,Z3632,(R u82 Z1103 82)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z1367 u31 31) u155 155),(R u34 (R u18 Z2557 18) 34),Z4008⟩,⟨(R (R Z590 u44 44) u140 140),Z1516,Z2872,(R Z4084 u109 109)⟩,⟨Z934,(R u98 Z1838 98),(R u63 Z3139 63),Z934⟩,⟨(R u119 Z1159 119),(R (R Z2191 u44 44) u171 171),Z3901,(R u119 Z1159 119)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
