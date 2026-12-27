import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2575020 : Store4 := (node (node (node (node (node (lf 90119) (lf 1360121175480811534) (lf 139103053717661) (lf 3375457)) (node (lf 96217938927759) (lf 68723570860085) (lf 1062978719843958954) (lf 9664503824)) (node (lf 14563877015) (lf 15906611405) (lf 9298276040562678857908) (lf 15033172003)) (node (lf 53328528793625) (lf 8120901717) (lf 3440927) (lf 16913031292))) (node (node (lf 9597689991) (lf 63225610018867) (lf 123709823844560) (lf 3359083)) (node (lf 5570224147) (lf 1663171) (lf 139104396091597) (lf 15369175064)) (node (lf 87421711769747) (lf 7583965201) (lf 68727329366109) (lf 102266258800686)) (node (lf 10773348927599370633250) (lf 136903761928345) (lf 3522863) (lf 15704342629))) (node (node (lf 5033517067) (lf 7852171315) (lf 1908965) (lf 3178869)) (node (lf 99516339626131) (lf 7047094345) (lf 64329148424243) (lf 15369207836)) (node (lf 8043492070650799079562) (lf 6107586579) (lf 25636634686) (lf 15033172022)) (node (lf 7046766631) (lf 120960977617098) (lf 3227973) (lf 136355683172466))) (node (node (lf 1171471) (lf 1531963) (lf 136905372803273) (lf 3408255)) (node (lf 3691241495) (lf 981896882577490058) (lf 68727597867123) (lf 15369224222)) (node (lf 17044242358287) (lf 14832804051) (lf 3514795) (lf 133053390143546)) (node (lf 129204361715851) (lf 53332555702301) (lf 3342675) (lf 129204361715851)))) (node (node (node (lf 1335431) (lf 96218677297294) (lf 9298154428528259072156) (lf 3514795)) (node (lf 783705509597364358) (lf 68723570810909) (lf 68727060930667) (lf 133050571571216)) (node (lf 17044376608787) (lf 183623811153934) (lf 66528306077785) (lf 1876131)) (node (lf 53328528777233) (lf 8120901705) (lf 3244321) (lf 128657491050586))) (node (node (lf 13745036271623) (lf 63225610002451) (lf 15101264080) (lf 3309933)) (node (lf 10403094675) (lf 1646787) (lf 9298240007367613317292) (lf 136349643374616)) (node (lf 102814874558611) (lf 132506252353741) (lf 14020102025498824900700) (lf 123156980039726)) (node (lf 1876141) (lf 1117012018828214424) (lf 3408183) (lf 16241279077))) (node (node (lf 10403045515) (lf 16443154611) (lf 196819561496614) (lf 3408249)) (node (lf 954862087519248530) (lf 14027399305) (lf 1666395641519685682) (lf 136349911810076)) (node (lf 121506572230805) (lf 133605361344659) (lf 8658034801) (lf 16107044918)) (node (lf 58827831877675) (lf 120410617757850) (lf 3375433) (lf 58827831877675))) (node (node (lf 3154255887) (lf 11584834534455804051498) (lf 59930565173291) (lf 3539327)) (node (lf 87421443301511) (lf 6241755211) (lf 68727597867061) (lf 136350046027806)) (node (lf 10551816850382935736334) (lf 14564368533) (lf 3227913) (lf 14631329882)) (node (lf 8633913990596238000266) (lf 123709890977997) (lf 3473751) (lf 8633913990596238000266)))) (node (node (node (lf 1597579) (lf 1974447) (lf 53332555735073) (lf 3342691)) (node (lf 9731956877) (lf 4228341807) (lf 68727060930605) (lf 86871619387416)) (node (lf 50029725442059) (lf 6510223437) (lf 1693423836756508760) (lf 16107462768)) (node (lf 319523) (lf 66526963769369) (lf 3522857) (lf 138553095848026))) (node (node (lf 110510650499207) (lf 102816485367955) (lf 1053967672365564066) (lf 3457393)) (node (lf 14161207443) (lf 1745097) (lf 1657395039200706664) (lf 10940022812)) (node (lf 102815008776339) (lf 132505178546321) (lf 139104664527069) (lf 131953073193006)) (node (lf 30239724216359) (lf 51133398212635) (lf 3522871) (lf 16913309820))) (node (node (lf 13624369291) (lf 1396149973036711974) (lf 8121098345) (lf 3219847)) (node (lf 30238247673863) (lf 6107537483) (lf 16443662515) (lf 95668115193886)) (node (lf 990878240020267148) (lf 1744981) (lf 3187075) (lf 12482797626)) (node (lf 90067113590792198824411146) (lf 68725987057755) (lf 3408207) (lf 90067113590792198824411146))) (node (node (lf 25840603750407) (lf 102816351084699) (lf 1630362445917470762) (lf 10939924496)) (node (lf 86871553228934) (lf 7315529805) (lf 139104664576213) (lf 442403)) (node (lf 10671571094) (lf 9003002018649834406036) (lf 3227925) (lf 1597541)) (node (lf 7315365933) (lf 121510733455517) (lf 3359067) (lf 7315365933)))) (node (node (node (lf 1105927) (lf 1974417) (lf 12987084341976316444704) (lf 3457383)) (node (lf 936828446616682632) (lf 4228243487) (lf 132507057873101) (lf 102264782405656)) (node (lf 32437673615371) (lf 7583965257) (lf 2040025) (lf 16644333688)) (node (lf 1368227) (lf 123709622493337) (lf 3408175) (lf 131956428636256))) (node (node (lf 2885804043) (lf 1089973376486105250) (lf 860261) (lf 3359091)) (node (lf 7748434236364146507923) (lf 1876181) (lf 16175177937) (lf 13087506460)) (node (lf 120409073901723) (lf 1728595) (lf 16980476124) (lf 12482723894)) (node (lf 3691372583) (lf 1558296054712582170) (lf 3309885) (lf 138554169589866))) (node (node (lf 86321394720907) (lf 1482905) (lf 8121032745) (lf 3473789)) (node (lf 2080563219) (lf 7181262859) (lf 16309313715) (lf 13087522846)) (node (lf 120956816359564) (lf 6241853525) (lf 3326211) (lf 12483076154)) (node (lf 102815948431499) (lf 68725718605853) (lf 3539279) (lf 102815948431499))) (node (node (lf 87420906365067) (lf 12550750362) (lf 130307900334251) (lf 9664225296)) (node (lf 10330573011789929414664) (lf 15906480331) (lf 139104664330421) (lf 1597475)) (node (lf 18144022470681) (lf 22951952406) (lf 3490073) (lf 16107724912)) (node (lf 1941677) (lf 123709890928797) (lf 3490139) (lf 1941677))))) (node (node (node (node (lf 9518817198302440800262) (lf 1360121175480778766) (lf 9298167940976811344076) (lf 3440993)) (node (lf 96217938911371) (lf 33539064438813) (lf 129758144315562) (lf 15369109520)) (node (lf 14563877013) (lf 14832738445) (lf 2040051) (lf 15033720928)) (node (lf 53328528793617) (lf 6510288969) (lf 3473695) (lf 123159932829786))) (node (node (lf 10134560903) (lf 63225878454323) (lf 123709823844560) (lf 3391851)) (node (lf 3422773267) (lf 1728707) (lf 139104396091565) (lf 128653061865496)) (node (lf 87421711769739) (lf 62128917192781) (lf 68727329366077) (lf 11677491246)) (node (lf 1417379) (lf 1117015867454554312) (lf 3162419) (lf 15705350250))) (node (node (lf 9597722763) (lf 7852236853) (lf 1941733) (lf 3309941)) (node (lf 99516339658901) (lf 7047159881) (lf 63228563054643) (lf 128653330300956)) (node (lf 8043618171440365453450) (lf 7718199315) (lf 8658067577) (lf 827446)) (node (lf 1333122667058085896) (lf 990912328639266970) (lf 3260741) (lf 138554706460786))) (node (node (lf 1140973575) (lf 33539064487963) (lf 136355080077512) (lf 3441023)) (node (lf 3691175943) (lf 1053954476615417994) (lf 66528306159701) (lf 128653464518686)) (node (lf 10551816850933027127318) (lf 14295916693) (lf 3547567) (lf 136351925076026)) (node (lf 129205167022219) (lf 68725987057693) (lf 3359063) (lf 129205167022219)))) (node (node (node (lf 1597575) (lf 1433773) (lf 9298167940976408625308) (lf 3539297)) (node (lf 1187857) (lf 68723570745373) (lf 62129722712141) (lf 136349106503696)) (node (lf 17044376608779) (lf 22415015950) (lf 13872528070710125199448) (lf 15704342563)) (node (lf 53328528744465) (lf 8120901657) (lf 3178789) (lf 131956025983066))) (node (node (lf 22541666230281) (lf 63225878437907) (lf 1859683) (lf 3285391)) (node (lf 12013707411) (lf 1679555) (lf 1974385) (lf 138548666662936)) (node (lf 120407060603027) (lf 123709085556881) (lf 14020102025498824900668) (lf 11677769774)) (node (lf 1876149) (lf 1117015867454455960) (lf 3424567) (lf 16242221170))) (node (node (lf 11476787339) (lf 1482901) (lf 24025825318) (lf 3424633)) (node (lf 1237015) (lf 15638143177) (lf 1666395090623021106) (lf 138548935098396)) (node (lf 121506572230797) (lf 1089990970819895490) (lf 8658034785) (lf 16241279030)) (node (lf 32438747488267) (lf 1810525) (lf 3162443) (lf 32438747488267))) (node (node (lf 25840603750411) (lf 11584834534455804051482) (lf 59930564976683) (lf 83572547584016)) (node (lf 86871620378770) (lf 7315497035) (lf 112434528969722038816768052) (lf 138549069316126)) (node (lf 87421577519247) (lf 16443482325) (lf 3457297) (lf 15033172035)) (node (lf 1417261) (lf 139103322218715) (lf 3490135) (lf 1417261)))) (node (node (node (lf 1335443) (lf 16174669969) (lf 53332287299617) (lf 3359079)) (node (lf 114908697059465) (lf 4228341791) (lf 110016382146554406048989228) (lf 10939990040)) (node (lf 50031738724379) (lf 7583965261) (lf 16712114393) (lf 16241279011)) (node (lf 352291) (lf 66526426767385) (lf 3162411) (lf 15033213024))) (node (node (lf 109960827576454) (lf 133603213615283) (lf 1089996469384528034) (lf 3482023)) (node (lf 12013756563) (lf 1876169) (lf 1657395039200706640) (lf 95667980976156)) (node (lf 120407194820755) (lf 132506252353681) (lf 139104597410012) (lf 133052584837166)) (node (lf 3154452519) (lf 50033349713947) (lf 3391803) (lf 131957099724906))) (node (node (lf 13624500363) (lf 1396149973036711958) (lf 7584161865) (lf 3375485)) (node (lf 1677910023) (lf 7181279307) (lf 134706483716307) (lf 10603642910)) (node (lf 120956816408724) (lf 5973385299) (lf 3195139) (lf 13087752250)) (node (lf 90068884478223274941366282) (lf 53332555816989) (lf 3440975) (lf 90068884478223274941366282))) (node (node (lf 2080497671) (lf 102816283967642) (lf 1630362445917274154) (lf 95667175669776)) (node (lf 1253401) (lf 7315628109) (lf 139104664576181) (lf 1335350)) (node (lf 10671571086) (lf 5973368855) (lf 3293461) (lf 1876163)) (node (lf 1417387) (lf 139103053766861) (lf 3391835) (lf 1417387)))) (node (node (node (lf 1543626759) (lf 131953073684624) (lf 12987084341976316379168) (lf 3506535)) (node (lf 1204243) (lf 614467) (lf 132507057873069) (lf 13087473688)) (node (lf 50029859659787) (lf 5436416017) (lf 136905641238745) (lf 16912449571)) (node (lf 1400995) (lf 136904298930377) (lf 3440943) (lf 133055940280416))) (node (node (lf 5033287691) (lf 1089970077883973778) (lf 893029) (lf 3391859)) (node (lf 15944596496403) (lf 1026937276964864194) (lf 132506990739664) (lf 119857237147676)) (node (lf 120409073868947) (lf 6107603027) (lf 139104597410012) (lf 548918)) (node (lf 3154436103) (lf 1558295504352788506) (lf 3350935) (lf 133057014022256))) (node (node (lf 95118293082253) (lf 2039989) (lf 66528037642313) (lf 3506557)) (node (lf 3691175955) (lf 99740291233316286277107722) (lf 16309182643) (lf 119857371365406)) (node (lf 1302559) (lf 7852466261) (lf 3350935) (lf 15369453626)) (node (lf 129205167038635) (lf 68725987057749) (lf 3162451) (lf 129205167038635))) (node (node (lf 96216999387275) (lf 102816283967642) (lf 129207851638955) (lf 13087408144)) (node (lf 10330573015638421454856) (lf 14832771277) (lf 9298276040563618513108) (lf 1597603)) (node (lf 18144022470673) (lf 22951903254) (lf 3522841) (lf 16241279043)) (node (lf 1433647) (lf 139103322218701) (lf 3539291) (lf 1433647))))) (node (node (node (node (lf 1138823) (lf 11142112669538808283150) (lf 9298167940976811344028) (lf 3473761)) (node (lf 96217938911367) (lf 68723570860077) (lf 129207784521898) (lf 128652524994576)) (node (lf 972861642219094152) (lf 5436432399) (lf 2031858) (lf 1876003)) (node (lf 18143888220177) (lf 8120967257) (lf 3490079) (lf 14630559834))) (node (node (lf 10134610055) (lf 32439284424723) (lf 15101296856) (lf 3457387)) (node (lf 5570256915) (lf 1859779) (lf 8855504637150434525356) (lf 131951596797976)) (node (lf 102815008792731) (lf 62128917192777) (lf 68727329235005) (lf 13087653934)) (node (lf 1482915) (lf 1008925627771322520) (lf 3309875) (lf 16107044965))) (node (node (lf 10403029131) (lf 1482931) (lf 2007269) (lf 3252619)) (node (lf 117108525703317) (lf 12101532535098593320968) (lf 1666395641519816786) (lf 131951865233436)) (node (lf 1286173) (lf 102158438020455122562727954) (lf 8658067569) (lf 1876022)) (node (lf 1400875) (lf 120960977617050) (lf 3293509) (lf 138555109113976))) (node (node (lf 25840603766799) (lf 33539064422427) (lf 1925227) (lf 3473791)) (node (lf 84022336846697872777953286) (lf 1679437) (lf 68727329415221) (lf 131951999451166)) (node (lf 10551816850933027127310) (lf 14832836821) (lf 3383707) (lf 138550948364346)) (node (lf 6862972516324592599178) (lf 105181121517887267174711324) (lf 3408215) (lf 6862972516324592599178)))) (node (node (node (lf 1204363) (lf 16174669997) (lf 1843297) (lf 3162467)) (node (lf 10035389081661512728588) (lf 11658900734476825231388) (lf 68726792478765) (lf 138548129792016)) (node (lf 32437673631771) (lf 22414966798) (lf 1693423836756607080) (lf 15704809578)) (node (lf 10625756950164884652048) (lf 66526963769429) (lf 3309861) (lf 133055537627226))) (node (node (lf 40133852274697) (lf 92487031301390908245950482) (lf 7718396003) (lf 3375473)) (node (lf 10403111059) (lf 1745091) (lf 62129722695761) (lf 86871887822876)) (node (lf 120407060603019) (lf 132506252353737) (lf 14020102025498824769596) (lf 15369355310)) (node (lf 125356406571170) (lf 1794139) (lf 3473719) (lf 16643981413))) (node (node (lf 13624270987) (lf 2007221) (lf 24025776166) (lf 3449251)) (node (lf 30238650343447) (lf 14564270217) (lf 16443662563) (lf 10603487262)) (node (lf 121506572181645) (lf 981901281160872082) (lf 8657969249) (lf 16643981366)) (node (lf 58827831894059) (lf 53332555817045) (lf 3342667) (lf 58827831894059))) (node (node (lf 2080497675) (lf 11584834534455803985946) (lf 58830516477995) (lf 85771570872336)) (node (lf 83573018345606) (lf 5167996941) (lf 112434676557187076642734132) (lf 11677319203)) (node (lf 87421510402190) (lf 14832803989) (lf 3522833) (lf 15033983072)) (node (lf 4094009387) (lf 123709890977949) (lf 3539287) (lf 4094009387)))) (node (node (node (lf 1597587) (lf 1417361) (lf 12987084341976316444752) (lf 3408231)) (node (lf 14026940559) (lf 4228309039) (lf 110016824881924623227781164) (lf 95667712540696)) (node (lf 32437673615379) (lf 5436448785) (lf 2040053) (lf 16241680498)) (node (lf 417827) (lf 103972048137830297449857048) (lf 3309867) (lf 15369764960))) (node (node (lf 1138699) (lf 133603213598867) (lf 1876069) (lf 3506545)) (node (lf 14161240211) (lf 1745101) (lf 1657395039200673872) (lf 10469425180)) (node (lf 102815008776331) (lf 1008921229187940496) (lf 16980541676) (lf 136351119769646)) (node (lf 3691323431) (lf 1558296054712647754) (lf 3506491) (lf 133056611369066))) (node (node (lf 15944059559947) (lf 1396149973036613654) (lf 7584161833) (lf 3391869)) (node (lf 3691192343) (lf 7181393995) (lf 134706483716275) (lf 102265185058846)) (node (lf 120956816408716) (lf 6241820755) (lf 3260675) (lf 119859250413626)) (node (lf 102816082665643) (lf 68725718605909) (lf 3457359) (lf 102816082665643))) (node (node (lf 3154239495) (lf 12550815914) (lf 1630361895557480490) (lf 9664118800)) (node (lf 48929945346057) (lf 14027432139) (lf 134706483601589) (lf 12482723875)) (node (lf 10671538318) (lf 22951952466) (lf 3277079) (lf 15705071722)) (node (lf 15906218155) (lf 139103053766813) (lf 3440987) (lf 15906218155)))) (node (node (node (lf 2617368583) (lf 1466419) (lf 12987084341976047943712) (lf 3228009)) (node (lf 1812127763) (lf 680003) (lf 139104127639757) (lf 119856968712216)) (node (lf 50031738740763) (lf 7584096337) (lf 16712114393) (lf 16912769148)) (node (lf 1466531) (lf 123709622395033) (lf 3457327) (lf 136354475212896))) (node (node (lf 2885902347) (lf 1482805) (lf 958565) (lf 3424627)) (node (lf 46731190542357) (lf 1646665) (lf 1990771) (lf 123155772080156)) (node (lf 120409073868939) (lf 7718215763) (lf 139104597410012) (lf 1597494)) (node (lf 3691307015) (lf 121510733439131) (lf 3547567) (lf 136355548954736))) (node (node (lf 918828891648401546) (lf 2039961) (lf 66528037642281) (lf 3359103)) (node (lf 30238650327047) (lf 129207314784459) (lf 1099011914909499570) (lf 123155906297886)) (node (lf 18144022454287) (lf 7852499029) (lf 3449251) (lf 128655343566906)) (node (lf 102816082649227) (lf 53332555767837) (lf 3277139) (lf 102816082649227))) (node (node (lf 87420906365063) (lf 102816283967642) (lf 129758144512202) (lf 119856431841296)) (node (lf 10268893333) (lf 15906513101) (lf 9298276040563618513076) (lf 14630469667)) (node (lf 53328528793629) (lf 1777753) (lf 3359007) (lf 16241942642)) (node (lf 25841409253391) (lf 123709890863261) (lf 3244381) (lf 25841409253391))))) (node (node (node (node (lf 1204359) (lf 11745452175) (lf 9298167940976811278492) (lf 3490145)) (node (lf 711647915559436422) (lf 68723570860061) (lf 1941613) (lf 131951059927056)) (node (lf 1269787) (lf 22415016010) (lf 2039929) (lf 1335397)) (node (lf 53328528777241) (lf 6510288921) (lf 3522847) (lf 15369715802))) (node (node (lf 11208417415) (lf 63225878470707) (lf 15101296848) (lf 3244397)) (node (lf 10134659219) (lf 11953940565911115726914) (lf 9298226494919463764140) (lf 133051108442136)) (node (lf 120407194837147) (lf 62128917192721) (lf 68726792364093) (lf 119858445107246)) (node (lf 1482925) (lf 1117015867454554264) (lf 3359031) (lf 16108003440))) (node (node (lf 13624254603) (lf 12148170901) (lf 24025825378) (lf 3375481)) (node (lf 954862087250813074) (lf 14564335817) (lf 1666395641519816754) (lf 133051376877596)) (node (lf 33537319477275) (lf 133605361361107) (lf 8658067553) (lf 15704342582)) (node (lf 32438747504683) (lf 120960977551514) (lf 3342661) (lf 32438747504683))) (node (node (lf 2080514063) (lf 32439015923739) (lf 59930565173323) (lf 3506559)) (node (lf 87421443301523) (lf 5436448843) (lf 68727597867093) (lf 133051511095326)) (node (lf 10551816850933027094542) (lf 16443449557) (lf 3211529) (lf 14630469699)) (node (lf 8633859947400709554314) (lf 123709890978005) (lf 3424599) (lf 8633859947400709554314)))) (node (node (node (lf 1335435) (lf 1433745) (lf 53332555800657) (lf 3309923)) (node (lf 10035389081661512728584) (lf 4228341815) (lf 68727060930637) (lf 85772107743256)) (node (lf 50029859676187) (lf 1712209) (lf 1693423836756607064) (lf 16107044899)) (node (lf 1335331) (lf 66526963769417) (lf 3326245) (lf 136354072559706))) (node (node (lf 9740205152083120300038) (lf 92487031319405306755432466) (lf 106994141370980030466244642) (lf 3441009)) (node (lf 12013723795) (lf 1679561) (lf 13577380161132188991568) (lf 10469269532)) (node (lf 120409073885339) (lf 123709085524113) (lf 14020102025498287898684) (lf 128654538260526)) (node (lf 1368103) (lf 51133398278219) (lf 3506487) (lf 16644874360))) (node (node (lf 11476885643) (lf 34638307581975) (lf 1908841) (lf 3187075)) (node (lf 2080579607) (lf 1663051) (lf 16443662547) (lf 10940039198)) (node (lf 86321998758028) (lf 1089987672217763986) (lf 3162371) (lf 16912449590)) (node (lf 58827831861259) (lf 53332555817037) (lf 3359055) (lf 58827831861259))) (node (node (lf 3154239499) (lf 11584834533905444192282) (lf 1630362445917470794) (lf 86871082516496)) (node (lf 86871620378758) (lf 6241787981) (lf 139104933028083) (lf 11678277678)) (node (lf 87421510402190) (lf 16443416725) (lf 3178773) (lf 1876035)) (node (lf 7315234859) (lf 139103053766869) (lf 3178841) (lf 7315234859)))) (node (node (node (lf 873787397950750854) (lf 1974445) (lf 12986944727638820388896) (lf 3424615)) (node (lf 14026940557) (lf 4228309023) (lf 139104396091627) (lf 10200989720)) (node (lf 50029859659795) (lf 6510223433) (lf 16712016089) (lf 16643981347)) (node (lf 811043) (lf 136904298930389) (lf 3359023) (lf 128657893703776))) (node (node (lf 1812062219) (lf 837768498751226002) (lf 827491) (lf 3539313)) (node (lf 14161436819) (lf 1876173) (lf 16175177961) (lf 102265050841116)) (node (lf 120407194820747) (lf 1080978823225868432) (lf 16980541660) (lf 138550143057966)) (node (lf 30239724199943) (lf 1558296054712647706) (lf 3522875) (lf 136355146301546))) (node (node (lf 24740957921293) (lf 11437260579116744491030) (lf 8121032777) (lf 3416479)) (node (lf 30238650327059) (lf 6107521035) (lf 16309313747) (lf 10603749406)) (node (lf 990878240020267148) (lf 7852433491) (lf 3293443) (lf 123157785346106)) (node (lf 129204361732267) (lf 68725718605901) (lf 3490127) (lf 129204361732267))) (node (node (lf 3154370575) (lf 12550815898) (lf 130307900334283) (lf 102264245534736)) (node (lf 10330573015638421454868) (lf 14832738507) (lf 139104933028021) (lf 12483584058)) (node (lf 87421510402190) (lf 188022394601494) (lf 3375385) (lf 16107044931)) (node (lf 1417357) (lf 139103322218709) (lf 3473755) (lf 1417357)))) (node (node (node (lf 2617434119) (lf 32439284441139) (lf 123709890961617) (lf 3309929)) (node (lf 3422740499) (lf 811075) (lf 139104127639725) (lf 123155503644696)) (node (lf 50031738707979) (lf 6510223377) (lf 2072701) (lf 11677384750)) (node (lf 1859747) (lf 136904298930329) (lf 3506479) (lf 138553498501216))) (node (node (lf 5033385995) (lf 4094074931) (lf 1876195) (lf 3506547)) (node (lf 10182981059645553156114) (lf 5973352521) (lf 64329148555347) (lf 10469810204)) (node (lf 6862900449933387776138) (lf 7718264915) (lf 1056831) (lf 14630469686)) (node (lf 11208507526) (lf 121510733373595) (lf 3178821) (lf 138554572243056))) (node (node (lf 918828892453707914) (lf 16644472984) (lf 108807751488355205353373736) (lf 3383707)) (node (lf 2080563207) (lf 129207314768011) (lf 2007157) (lf 10604027934)) (node (lf 18144022421519) (lf 14564368595) (lf 3482023) (lf 131953878499386)) (node (lf 129205167055019) (lf 68725987057741) (lf 3293523) (lf 129205167055019))) (node (node (lf 96216999387271) (lf 33539064504349) (lf 129758144512170) (lf 123154966773776)) (node (lf 119307280507029) (lf 14027432077) (lf 9150688575524852891828) (lf 14631067738)) (node (lf 18144022437905) (lf 6510288981) (lf 3408159) (lf 16644595832)) (node (lf 1360121175480811558) (lf 139103322218653) (lf 3318163) (lf 1360121175480811558))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11223e3c31d060d 0xaea3e4c191032e 0x197c30947cb858e 0x15f632f857c8f9b) (w 0x1e723e7c64d0b35 0x41c13b47d188a2 0x1f56326864a8fa7 0x192c317c64d0c5d)) (q (w 0x1f6608e87568faf 0x180a2cbc65f0b2d 0x1f7632587db8c9a 0x114428547df883a) (w 0x15f62be86008fc3 0x15962b2865d0a81 0x18023f1c65f0c8d 0x197c32e47e58cbe))) (q (q (w 0x1fa62a086010fcf 0x1f3432347eb883a 0x1fbe2af86188fdb 0x1f9c32347f1889a) (w 0x169a3f9c5410fcf 0xbd43e545a78fc6 0x1fd632f862c8fc7 0x150425a87f78cba)) (q (w 0x1fee2b185868ff3 0x7fa3fec1df0411 0x165c31647ff8372 0x1e2c1e986c48b2f) (w 0x200e33385409003 0x19a2402c5850ac2 0x160a403c5410ac6 0x1b52404c59d0c66)))) (q (q (q (w 0x11f2405c6d103be 0x592406c2a1054a 0x734100480f823a 0x204e36886d51023) (w 0x20560ce8235002d 0x162c2d1c64f0b45 0x140240bc1a1045a 0xa042954501849a)) (q (w 0x184a40cc54309d2 0x1f5c258481b8fea 0x150c24484510a22 0x207e4048164903b) (w 0x14d2410c245046d 0x125c25d482383ea 0x15c63228570904b 0x1094213835f0fc5))) (q (q (w 0x11f2413c3c7078a 0x9640d64829892e 0x20b61ce84289057 0x1bcc417c083002d) (w 0x1cda418c71f0e7a 0x20be38e8781105e 0x1752419c6090c0d 0xc2c33288358c66)) (q (w 0x20e61968428906f 0x167c41dc6090bad 0x15762ae85aa907b 0x5a41fc28f0da9) (w 0x17c2420c12b025a 0x210e30085f18cbe 0x16ca2dac5610b69 0x16d42fc48458cae))))) (q (q (q (q (w 0x1da437f80168b6b 0x211e2f886528dff 0x212638e8781002d 0x212e381876d002d) (w 0x21363a986f7002d 0x163c153855b0b8d 0x21463318540909f 0xaea403c8070b61)) (q (w 0x14e2429c3fb07ee 0x157c2ce485583f2 0x4400a813e90af 0x1c263848016827f) (w 0x4cc42cc137002d 0xa8415183c090b7 0x217e2b085ae90bb 0x14ca430c58504aa))) (q (q (w 0x1f8c431c443088a 0x21961f584270782 0x1604433c64d0bcd 0x178a435c37910d3) (w 0x21be323886d8cbe 0x5a438c55d0b01 0x1992379c73d0de6 0x15042ce88738c66)) (q (w 0x168243ac2030b3b 0x17b410185a18ac6 0x21e643385d290ef 0xfcc15d487b86f2) (w 0x1d041c2874c87e7 0x21fe436860090fb 0x195c32a488186f2 0x15862b085849107)))) (q (q (q (w 0x1c82442c20b0359 0x1ce441582950416 0xa9a37bc6f70eb6 0x67413a48878b7e) (w 0x111429a48898336 0x2224415888b8886 0x1ec438e81ac9113 0x1ec612c88890e3b)) (q (w 0x156e0d0855b0b1d 0x5c22c7c08302e5 0x223e098888d81ce 0x1bfa448c13902ed) (w 0x224e09c81350262 0x225609a808302ed 0x225e09a8131002d 0x16a244cc1df0905))) (q (q (w 0x226e12b826b108a 0x180444ec65f0b9d 0x228632b85f2913f 0x22961db88a38bca) (w 0x160a453c5430dd5 0x22ae18588a9906a 0x22b62a385430f39 0x22be2a4854d0f39)) (q (w 0x22c63a0854b0e99 0x1c0c3ca88850e51 0x16ae3e785aa8e07 0x1c823e7c86b02cd) (w 0x1b52435c6d10526 0x21ae43582990522 0x5a442c4510895 0x322459c6ef0e4a)))))) (q (q (q (q (q (w 0x22d6054836d0292 0x1b9c45bc42d0dc5 0x22ee21687969173 0x59a333c6090ccd) (w 0x152c3de48bd900a 0x18c2457c8af0f32 0xe1439a46318abe 0x1e7c1ec8782917f)) (q (w 0xbf425448c18d7a 0x145412f48c38886 0x39c42c48c5849a 0x21660ba817301d2) (w 0x231e14381cd04d9 0x18f2464c1a704bd 0x1fd4310463d8c9a 0x18e632f86388c43))) (q (q (w 0x1cfa465c04b02e5 0x195c2d448cd8372 0x23463238510919f 0x1886259862108e5) (w 0x153a469c24504ed 0xc2c588d58c9e 0x138c28748d78342 0x23661c8850e89c7)) (q (w 0x18ea46dc4e10dd1 0x236c37548dd8cae 0x15442a7800291b7 0x154609381728a9f) (w 0x144246fc1331095 0x7a22d3c2550b4e 0x195c2cc41e983e6 0x7a60f4820891c3)))) (q (q (q (w 0x238e0cc819b0411 0x73439a41e983d2 0x158c2db48e58ec6 0x239e06581768ac7) (w 0x10ca474c1b90899 0x14a2475c19f087e 0x157c2d648ed87c6 0x13c02884848abf)) (q (w 0x12c026848491df 0x23ce228851091e3 0x173a47ac49708fd 0x137c29947f58fea) (w 0x23e6113875691ef 0x232a47dc4df0a6d 0x140c21948cb809e 0xfce1f783f28867))) (q (q (w 0x13fa47ec0b102e1 0x238431d48ff86ce 0x131424388f68c77 0x1896319862491ef) (w 0x24061048027037d 0x240e0f4804f0411 0x11ca2afc55f0c31 0x195c3114905839a)) (q (w 0xf022d4c5a9120f 0x1292484c3ef068e 0x39c00b490b8972 0x121c29c490d81d2) (w 0x24462b18268921f 0x188a2cbc5970401 0x4e413e462391c2 0x244e09c827891c3))))) (q (q (q (q (w 0xf2248ac36b0a71 0x5c248bc2a10546 0x193c2ed4919820e 0x172a48dc5bf0bb7) (w 0x122429745cb8c9e 0x247e436862c923b 0x185a490c4890965 0xfa415d49238c9a)) (q (w 0x249e0278172924b 0xaea231c4630975 0x16ac0ff492986ce 0x24b61cd82ba9257) (w 0x109a467c8cf0be5 0xf9c492492f85ea 0x24c61c5850e924b 0x95247bc8f708dd))) (q (q (w 0x8222afc44b0abe 0x1894239493383c2 0x230e0fc88c2926b 0x1a4e34d8693002d) (w 0x16fa49bc1a70435 0x2356153800311aa 0x2f405d802d0052 0x2ee0c280f701f6)) (q (w 0x2f610f822511ad 0x5ca49cc32d0575 0xbec212493b80f2 0xad41d4893d8852) (w 0x2b40ba493f855e 0x213c0d0494182e6 0x109c1638424909f 0x25161b385329287)))) (q (q (q (w 0x101a218c43f0861 0x1072202c405056a 0x182431a4407864e 0x25261f58536928f) (w 0xf124a5c5370e6d 0x15fa4a6c3c905ee 0xcac213494f8cae 0x15043f3850e92a3)) (q (w 0x10624a9c4e10fcf 0x228433049558fd2 0x25662a083b512af 0x94a4adc02b01f5) (w 0xcfc11383b7119e 0xb5c46a48cf851e 0x144171495d85a2 0x59a4afc3c50782))) (q (q (w 0x129a438c25310e2 0x4e413b44a78602 0x11ee23d827c92c3 0x11ba4b1c89f0829) (w 0x21fc20e49658912 0xa4c0b1496786f2 0x253c2f94969823a 0x4741dc8969129f)) (q (w 0x5a418283b892d7 0x16f432b85870be6 0x23522c3c6690cc2 0xaea4b6c3410676) (w 0x24b24b7c39d0732 0xca449c492d872e 0xb5408783b89273 0x12ec0fc84a692e3))))))) (q (q (q (q (q (q (w 0xa4c086816292e7 0xe443ef851092eb 0x5ec34747df88a2 0xf441dc49778cd6) (w 0xedc421841892f3 0x25f624e847c92f7 0x12ba4a3c9470c0d 0x12ca192c453064a)) (q (w 0xc7420d497f863a 0x201e40382529303 0xc1a0b6c07902d9 0x260e20e889f913e) (w 0x94c42fc85f0bd5 0x261e3328540930b 0xc344c4c5d50c66 0x263640281629317))) (q (q (w 0x22f24c7c4970e6d 0x263c398499180ce 0x264e2a48543131f 0x1f6e2f387db0831) (w 0x10724cac31d095d 0x5f43594997862e 0x183c21784469333 0xf640ab86b29337)) (q (w 0x199c2f541578a52 0x354333c3790a82 0x267e3308540933b 0x7924d0c3e312a9) (w 0x252a4d1c81503ea 0xf444aa49a587a2 0x26961e589a4934f 0x26a632a86570cc1)))) (q (q (q (w 0x26b629489ab8a82 0x143a2e3c5c7054d 0x14a432a86570c92 0x13c439b89af87a2) (w 0xc744c749b189be 0x263e20c841d07a2 0x26ce226824f06f1 0x182432f861b0bc6)) (q (w 0x58a4dac6070c02 0x26de083812f1332 0xf2c1f889990831 0x38414b86669333) (w 0x1c7a4ddc6d11373 0x10ac24249bd852e 0x15044398618937f 0x21ce3988451088e))) (q (q (w 0x14424dfc1f5137d 0x11443f6c4470fda 0x182432d49c18e62 0x121402589a29387) (w 0x1f9420a49a389b2 0x206c22347e58cba 0x206e228831d095e 0x14ba4e2c6090bd5)) (q (w 0xde24d4c5411352 0x5d42f389c78196 0x27262a086630c9a 0x1c844e5c1e31029) (w 0x12144d189c9051e 0x1b4439286ef09ba 0x25b24e6c71f1372 0xc4418b82d701c6))))) (q (q (q (q (w 0xc2c186837906ea 0x18430485d70bd6 0x1bb439189c91006 0x27264dc86d10e56) (w 0xa3c390889704f9 0x136423c89c9139f 0x1c7c4dc86d1139a 0x1c9437788bf1362)) (q (w 0x1aca4d8c735090e 0xc3c21449cd87b2 0x197c31684af13a3 0xdf422884470c26) (w 0xd9c1b5842493a7 0x275e429853693ab 0x276624281f50952 0x1cb44ec842b1381))) (q (q (w 0x5ca4edc2b50e4a 0x268c4e581e511de 0xc1a4d1c4dd090a 0x277621489cb861e) (w 0x1a5422b839912ba 0x36c06a80e3088e 0x17ac32683790c2e 0x150430486630bae)) (q (w 0x1cac37687231006 0x11e44e789df86a2 0x1b444d1842b09b2 0x27544ed849b1372) (w 0x140c4d887290e6a 0x1bbc38f87270e4a 0x276421589d29347 0x121c392872d0e62)))) (q (q (q (w 0x158c33449cf856a 0x25724e9c54104de 0xdec03989d98682 0x175c2f58169060e) (w 0x200c2c386090b0a 0x38414b810f0a82 0x161639586ed0e46 0xdac4e784b90851)) (q (w 0x1ca44d1837d084a 0x1c9c28187351362 0x26642be81628b0f 0x1c7c45f80e1052e) (w 0x1acc394817d0a06 0x41c42086d107ce 0x161c1e4885b0782 0x26ba2c3c7250dde))) (q (q (w 0x13c439b84df090e 0x1f843eb84ae9083 0x55a3ebc73108a2 0x23bc02385d71386) (w 0x108418782e1060e 0x121c39288410e52 0x1cd423b82cf056a 0xd9c26f87270a06)) (q (w 0x13c439b836b06de 0x55e2128728808f 0xdac023836f917e 0x25e2023c50306ce) (w 0x5c42f986d1023a 0xa3c2a086610cae 0x205405980af0e42 0x1c7c39286ef002e)))))) (q (q (q (q (q (w 0x26e40b986d08baf 0x175c420c8ef009a 0x175e38f8477059e 0x25e639483651296) (w 0x11c26e85d70e4d 0x1b422ebc72908ee 0x2554359817d02e2 0xdc414783cb0802)) (q (w 0x2cc05580af0e42 0x1c943778017102a 0x1cdc26e871f1082 0x1c9c39489790bae) (w 0x161c23b804709ba 0x16c62de85b08803 0x225c40a804d02e5 0xa5c14786d10e42))) (q (q (w 0x175e38f87250dde 0x26e41bc88e70da1 0x201a420c8ef009a 0xa1c35948e781aa) (w 0xf2c1fc852f12f3 0x239c34a839906e2 0x5c40a80ab0e42 0x193432985e71082)) (q (w 0x150432e86630cbe 0x87438f87250dde 0x1cda420c4dd0bae 0x1cb4200884113ae) (w 0x11dc0238725090e 0x17544ee44018b0e 0xb3c2a086650c66 0xdf445f87290bae)))) (q (q (q (w 0x11dc02384dd0802 0x26ea023c5030b0e 0x100639286ef10b6 0x1c8414782871351) (w 0xdac35984dd102a 0x175e39283cb07e2 0x10041b7c37d06dd 0x1372200c5d7078a)) (q (w 0xfbc27883c50166 0xb7c00b84010e6e 0x11dc281871f008e 0x121c39286ef0b0e) (w 0x1ca440d8730808f 0x1006143826a87df 0x161e398831d0fad 0x1cb42ebc6ef0359))) (q (q (w 0x22fc2c3849b0faf 0xdac0ab8735090e 0x140c26f84f506ce 0x12bc4a3841489eb) (w 0x11444d28587863a 0x206e39484870e62 0x6b2420c0e902e1 0x12140f2885b8466)) (q (w 0x1439686ef09b2 0x9d439049a38936 0x11e44e4828f134b 0x206c38f89a309ba) (w 0x140c39a84f5117e 0xb843938729008e 0x11c00282b50e4a 0x140c4ed87349037))))) (q (q (q (q (w 0x5c24d1c81b09ea 0x216c26e49af8196 0x26ca4d8c72d0dde 0x9d230ac5e50c2a) (w 0x26c426c89b388f2 0x10ac4ef49b18936 0x1c840f2828f090a 0x1bbc4d1849b1362)) (q (w 0x140c39a871f000a 0x206c393804709ea 0x5d401081049347 0x1acc2c286d101d2) (w 0x10941e5836d07f2 0xdf41c583890d2a 0x1cd438f83511346 0x206c39380470a06))) (q (q (w 0x1415a872505c2 0x26fc2544585808e 0xfbe243872d07de 0x1364242827103c9) (w 0x268e14389a49037 0x195c33086150a81 0x11e44d1852f0caa 0x126c40d84dd0856)) (q (w 0x1acc39488bf07de 0xf2c1f883e70e6e 0x1bbc1e483c11212 0x1c7c00282b5090e) (w 0x11c27a85030e6a 0x1fd425743ef8b0a 0x109a32ac31d0f8e 0x18b42578661861e)))) (q (q (q (w 0x109240dc5e30cbe 0x206c1bc490986fa 0x69c254481b81c2 0x1b4409c82370a6e) (w 0xf9c1e289091036 0x1cc422886550e52 0xad4243872d0dde 0x137428187350e3e)) (q (w 0x26644db83c48cab 0x197c32686010b02 0x3841bc85e30bce 0x1f6c1bc481b852e) (w 0x1a5406a81870fb7 0xf2c1f888410d66 0x206c3688139078a 0x18442c481b8e3e))) (q (q (w 0x199431985d5061a 0x239c2a086d10d2a 0x206c390828f1372 0x1c7c39286ef117e) (w 0x1cb4377885a9037 0xdc41cc86949083 0x8dc147824711ce 0x1ca41f388410e42)) (q (w 0x87432a849b1036 0xfbc167847709ba 0x140c38f84f50b0a 0x11e3778047000e) (w 0x1cd21b8c5b104ad 0x11e02389930a06 0x15141e888bf0b0d 0xfbc213872887df)))))))) (q (q (q (q (q (q (q (w 0xf0439a872708a2 0xc0417c84870a06 0x1cdc24c873105fa 0x1c9402382bb093a) (w 0x210c20d40478e5a 0x12bc48f837487df 0x13d645f854d063a 0x41c0a381530d65)) (q (w 0x17d44c7852f076e 0x197c32686010ca6 0x51e1ba85e30bce 0x1b422c2c0e102c5) (w 0x15022c3c7210272 0x1f444b46558fee 0x183432785be8fef 0x139c21785bf854e))) (q (q (w 0x12bc3f084470632 0x182431686470c36 0xdd42f185eb0cbe 0x114422345eb88a2) (w 0x179c31784ae9083 0x11442f583750626 0x18be10c86728bd7 0xc7420a48438306)) (q (w 0x17062e082a690b3 0x16ce2d98657133d 0xdbc2f5485b84da 0x1c8c24e83010e6e) (w 0x121c232872b0dda 0xdbe39887351326 0x1cc4228848709e9 0xd7c1b081570e6a)))) (q (q (q (w 0x1c94396836f0576 0x140c0238339097a 0x22fc1e8814686df 0x55c39a8993090e) (w 0xd8c1af83610e4e 0x126439b82bb068e 0xce4281836f092e 0x11e392872d008e)) (q (w 0x120a0a3c4ef0a65 0x161a0abc1c5059e 0x9ba1b1c28f052e 0x214c0a3426f823a) (w 0x15142a687370e52 0xdea1b7c7250e5a 0x13d64b6895d01b6 0x161e0b887f702e9))) (q (q (w 0x17ae16e83e90781 0x155c22985ff1335 0xd0400d800312da 0xc2c1ba837905ae) (w 0x186c2e785e30f8e 0x181c30086090cbe 0x5d23fbc31d082a 0x4741dc48978196)) (q (w 0xde443f8414923f 0x17162e282a690ff 0x111c22681c108bd 0x1f963f2854088bf) (w 0x7c1a0833b12b9 0x1134183837508ae 0x186c2e785e3088e 0x181c30086090cbe))))) (q (q (q (q (w 0x178e2a5841510fe 0xd14303c91b054d 0x17e630485f89237 0x1f1a4c7c13d0791) (w 0x384129496392c6 0x26664de86d09327 0x11fc23e805305c1 0x16ce2d9826a9337)) (q (w 0x246a4d1c8410e61 0xc1c05084570622 0x17541bc8375088e 0x193431985e70c2e) (w 0x108a48dc6630cca 0xfdc2994423861e 0x1ca44d8c4f1134b 0x26de2a1854b0e6e))) (q (q (w 0xf2c1e885330e6d 0x1bb439185e31377 0x1fa420d45e38e56 0x243449384828fd3) (w 0xc2c2c382cf00c2 0x1a54187833713ba 0x1bbc1be838b0852 0x174c28882b50e4a)) (q (w 0x193436887210c8e 0x185c14b828f0cbe 0x10ac4d188730c26 0x1c7c39283ad1336) (w 0x161e3988451056a 0x16dc0e2821d04d1 0x10ac2de847f09ba 0xa1c2a088730cd2)))) (q (q (q (w 0x49c09c86b30e42 0x24241b189b90da2 0x161c39383e7078a 0x1cdc28187350e3e) (w 0x20da2c3c047134a 0x16de14b854100ce 0x5cc309c107076d 0xb44030806312da)) (q (w 0x174c183830b05ae 0x185c319864d0bee 0x85c41546198c32 0x1cb4377838b0d2a) (w 0xee44ec83b69057 0x186630c844d037a 0x41c30c81251399 0x17cc3f6845704ee))) (q (q (w 0x1c8441586150cae 0x1cac3768723051e 0x1c7c2db86d106a2 0xb5c16884f48b6f) (w 0x11341838457037a 0x179c30b85d5088e 0x198c332864d0c66 0x10ac26c85b70a82)) (q (w 0x1bb439183ad1336 0x1cd438f87250e56 0x1cdc1a882b50a06 0x262418344f5934a) (w 0xf041e282cf06c6 0x19cc27a872707ce 0x161c2318333061e 0x11c281871f0e5a)))))) (q (q (q (q (q (w 0x15044ab83b689eb 0x109c1b284288b0f 0x175621585e28b6f 0xeb4392899b063a) (w 0xad439a80470e62 0x140c27a8729117e 0x1c942ea899a8bcf 0x49413b45d5875a)) (q (w 0x118c18785d48be7 0x1cd4023872d0bce 0x13d439488bf056a 0xc744b145d58a06) (w 0xf241e282cf0796 0x140c43987348bcf 0x2cc40d80168c2b 0x137447782cf043a))) (q (q (w 0x1bbc30a842b08fa 0x1cc42f383630e4a 0x11c38f8503117e 0x175439384f50e52) (w 0xf2c44f84148bcf 0xd8c1e483c5059e 0xf041e584148c2b 0x246c32f82cf0c02)) (q (w 0x1c8c21585410cba 0xd4439a84bd0e56 0x140c45f87270c2a 0x2bc0b846158e3e) (w 0x210c00b86d10166 0xb3c10e89831036 0x11fc23e84dd00a6 0x22fc39286ef0c2a)))) (q (q (q (w 0x118c18787270a06 0x13d439485d50bce 0x13d628180470e5a 0xdf448482fb0851) (w 0x11f417b892e8bab 0x14ca2f3c9c10856 0x17542f3461590a6 0x185e49c84628bab)) (q (w 0x140c39a80470baa 0x1cb439284f50576 0x1c8c4dd87f68c33 0xb94232872b0dda) (w 0x10ac43946578e62 0xb744a6847d06c6 0x1c9a32bc6570e4e 0x11f41e0842b0bc6))) (q (q (w 0x118c18782f505f6 0x186439488bf0cae 0x1c9439684f50576 0x1cd438f8047097a) (w 0x175415d44f58a06 0x1cd4392872d13aa 0x175602384f50a06 0x175423189d51271)) (q (w 0x13d428187250e5a 0x174c3e345d5808e 0x137c3f0864b0c9a 0xf8c20a45e3859e) (w 0x197c09386010d66 0xc1c4dc85cf0da2 0xb3c39282e1078a 0xaec278836b0e6e))))) (q (q (q (q (w 0x1cc4231830f05ea 0x175439488bf0bc6 0x133423f847d00a6 0x11c392872d09ea) (w 0x13d628187350e3e 0x26dc39886170e51 0x1cd427a85490a96 0x11c392872d0a06)) (q (w 0x5c4024817489eb 0x17561b1871e8b9f 0x5922f1c06702c9 0x1cd230bc0671156) (w 0x23aa1b7c36f0a92 0x67c2184619854a 0x13ee22284fa8863 0x13fa1a6c2a30699))) (q (q (w 0x67411d44ff888a 0x7960cd81e48477 0xb820f3c19b03cd 0xa8c1a542e18542) (w 0xd3e151834e8697 0x13f20dfc199037d 0x67411c44fd888a 0x8de0ce82368473)) (q (w 0x1292280c4450a01 0xa8417144a58886 0x192e15087e285c7 0x2082254c4430951) (w 0x111447f464d833a 0x10ce0cf84328caf 0x74a1b1c29506c5 0x15243f041d38326)))) (q (q (q (w 0xb6e14d82da8cbb 0x13aa276c43d09d9 0x65411744eb887a 0x8b60ca822c845f) (w 0x124a24ac43b0929 0xa741a244938876 0x7460c981d0868b 0x2362217c197085d)) (q (w 0x110c485465f8a96 0x199604189328cc7 0x101a377c8e31201 0xa5c2c244078a9a) (w 0x1f860ca88168b0b 0x226a3f1c86b1025 0xa5c43847ed851e 0x204e14d895c8fef))) (q (q (w 0x1f7a40bc29d12d9 0x155c00147df8a96 0x15662ac80028aaf 0xa2a9c5530005) (w 0x162c0d040038aaa 0x6862c681a08aab 0xa9a0e1c5910385 0x172416242a78b86)) (q (w 0x15063348540858b 0x15e22b5c6330ad5 0x16f42b645798c12 0x15ee2de857a8adb) (w 0x18320e1c5bd0385 0x193c2c9458b8c9e 0x154e32885528b1b 0x18722b4c6450ad1))))))) (q (q (q (q (q (q (w 0x19142e045918c8a 0xe31580028b27 0x15ca153c62b054d 0x17fc2ef45738bfe) (w 0x155e2ff85568b7b 0x15622e0c5ff0b89 0x66400b45598b76 0x6960d280168333)) (q (w 0x5a0cfc19f002d 0x66c00b418f831e 0x6760ce80168337 0x5a0d1c1a3002d) (w 0x1b3c00b45bb8e0e 0x171638a80168b87 0x5a2e4c711002d 0x1c6400b45df8d62))) (q (q (w 0x182638680168bff 0x6b200bc671002d 0x3c0d640098012 0x4e00981ac801f) (w 0x10ba0d6c6fb0359 0x1c22217c437053e 0xa94218460d8ee6 0x10ce15284328c3b)) (q (w 0x63a0cfc2a5033d 0x1dc42dd418f8df2 0x6b63b981ac8b77 0x170a315c2fd0cc5) (w 0x1df42e245c38db2 0x17263bc85c88b8b 0x17fa2efc6b90bbd 0x1dd430445ff8efe)))) (q (q (q (w 0x5e33d80168c13 0x269a319c291118d 0x135c4cd46458a8e 0x1cb439282bb068e) (w 0x1702327c4f5008e 0xc32328c3890702 0x20d41dd837b02c2 0x21444c388a110ce)) (q (w 0x183c2174663933e 0x118c48485e68cd3 0x1cdc2a182f505ee 0x135c30a873508fa) (w 0x1c9432784cf0a06 0x11e27a80470e5a 0x1cda2f3c2d5060d 0x12bc24384890c2a))) (q (q (w 0x1cbc396872508a2 0x22842e8464f808e 0xb542f383b90ce3 0x10a4023872f061e) (w 0xd941fc86b30226 0xc3c2f346b18796 0x1be6147871e8d9f 0x1b3a37dc1130801)) (q (w 0x150c3938987106a 0x672383c4210e6e 0x1cc2384c00f0012 0x1c3618783290c9e) (w 0x2562388c3cb084d 0x1164427471585aa 0x25e4296471988ae 0x206e02781e68ee3))))) (q (q (q (q (w 0xeda410c0b504ed 0x195425947d38fa6 0x99613284729057 0xdda2d2c5570b49) (w 0x1cc241bc50f10de 0xdbe17e832906de 0x224025c04b04f1 0x5c40b98333004a)) (q (w 0xee432781070e62 0x174444e88a10c5a 0x140c39a82d50bce 0xc3c023872f0e4e) (w 0x1cb415d89990b6e 0x1b3c397464f8e4a 0x16dc435c727008e 0x1c843278987106a))) (q (q (w 0xaec1e5836b0d62 0x1ac639387250e5a 0x193a437c12502a5 0xa3c390872707b2) (w 0x21bc359894b0e3e 0x1b44390836906ce 0x1c7c14b828f084a 0x1ac4392872d0576)) (q (w 0xd9c27887068c9f 0x140c39a80470e5e 0x1a5410e88e68e0f 0x10841af839909ba) (w 0x261c41a870710d6 0x1c7c21886b10c9e 0x11c392872d0576 0x214c27885368c9f)))) (q (q (q (w 0x1cd432785430e6e 0x1c9439682bb0a06 0x1ac63ea85108c9f 0xf9c1a3804712bd) (w 0x193c392872d0576 0xee435885f48c9f 0x21e418646b1820e 0x5cc065806106f2)) (q (w 0x1b441be86b102e2 0xf2c38f8297127a 0xc04231873108a2 0xb5428187350e5a) (w 0xbec023872f0e4e 0xdc40b46b18c9e 0xee41da81bd0632 0x17e422584af061a))) (q (q (w 0x200c491862d106a 0x1ac44288565130e 0x1cc4244845105aa 0x214c17d84630e6e) (w 0x1cb439283cb0602 0x1cd438f86ed0e56 0x1c9c32782e50a06 0x112a358c0470e5e)) (q (w 0x219c4918379049e 0x1b3c39885d308a2 0x24f4213837d0652 0x1b3c213424f8e3e) (w 0x1ac41278987106a 0x1c9c32785030e6a 0x118a023c0470e5e 0x152439b87310942)))))) (q (q (q (q (q (w 0x1cd4396836f0a86 0x209a127c64f0a06 0x1c7c396872506c6 0x133c32a870c86df) (w 0x140c39a82f50782 0xfa421383e906de 0x11e327824f008e 0x261a127c8a902c9)) (q (w 0x1cbc39889650c4a 0x37c06c855886df 0x272c213464f82ce 0x1c1e32a84ae8d63) (w 0x12ca386c3d912e1 0x196632c83210c62 0xc22435c0b10699 0xff44a8486f9312))) (q (q (w 0x226e2ac85e090e3 0x1cb412c82170bad 0x93e1278308913f 0x5d2454c0070285) (w 0xc8412748ab80c2 0x12244d4424f80ce 0x1cc2463c72f0e62 0x241c23748d98912)) (q (w 0x23ae244882a91c7 0xed247fc2f50781 0xcfc36789018ce2 0x16dc15d46cf85aa) (w 0x211e42383b69217 0xedc486c8a306ed 0xcfc1c580cf1237 0x18fc2fc83b6924f)))) (q (q (q (w 0x10ac0b984c5020e 0x24ce19b899b012a 0x1b4408782970b0d 0x14a4244872f1266) (w 0xcfc38f86b30796 0x1cdc27087311186 0xfe41f387270e6a 0x1c9439682bb07ee)) (q (w 0x1c82499c0470e66 0x41c089821d04ee 0x17c431c83b70992 0x1acc1e589330ca6) (w 0x1cd439b84e1067e 0xf9c39383f707f2 0x1ccc392872d0576 0x26ac2964933808e))) (q (q (w 0x2566065837a92af 0x1cb415d89330b6d 0x35441b49338e4a 0x227c34a838b106f) (w 0x1c9c38f833f09c2 0xfdc39a89330e6e 0x1c9439682bb07ce 0x1742499c0470e66)) (q (w 0x12242f382d511c6 0x1c944cd872f085a 0x1cc439b88c30e4e 0x18642db830f0e66) (w 0x1cb415d83e707ee 0x18d2471c0470e4a 0x96c2eb46358bf2 0x266c24d895d8e5a))))) (q (q (q (q (w 0x1c9c39286cf0e5e 0x18641f383cb0b6e 0x1c9439682bb11c6 0x1b3e02387331266) (w 0xa1c08988470a59 0x238e1438956908f 0xed426284670a51 0x19242f886391106)) (q (w 0xc32233c4e10c8e 0x1be43904639906a 0x1bec26083b68df3 0x130429649338a5a) (w 0x14dc12685d692af 0x12a22ebc72d10aa 0x3541bb496383ea 0x25e6367842492db))) (q (q (w 0x1cda4c1c8370e3d 0x1b3c4c184e10bae 0xcfc1cc869506fa 0x1ccc392872d0576) (w 0x175e39a8979008e 0x5d22eac5d50789 0xd7c2ea498380fa 0x1c9439682bb12f2)) (q (w 0x17562eb87270d9e 0x1cda367c8050bc5 0xdf44d1c9531292 0x1c9c2ea897906ce) (w 0x1c9439682bb0bae 0x175602387330e6a 0x225a2ebc3d9108d 0x219c184837700c2)))) (q (q (q (w 0x211e2fb85f5106a 0x2696248848f109d 0x22ca4d3c107135d 0x12ba4d4c1370266) (w 0xe5c4bc49af8912 0x1c9439682bb0baa 0x26de08383c492f3 0xc1c19c82cf0781)) (q (w 0x200c433883b06f6 0xe5c21249bb90a2 0xf640898932937f 0x1cbc44f88d89267) (w 0x1314294842b08fa 0x17d42f8863d0ca6 0x138449383b70d2a 0x214c3598737021e))) (q (q (w 0xf2c18082f707fa 0xcfc4bc872d0e4a 0x25e2493c0470e66 0x87413b49c1927a) (w 0x3fc0a849c3820e 0x2a406340ff82e2 0x3fa054c15902aa 0x26f436886f9024a)) (q (w 0x5c42fc861281ff 0x66c26280e90c7e 0x11f4241842b03c6 0x2364294463f8e4a) (w 0x17e4227865b12e6 0xb5423383b50a16 0x1c84447863f0e5e 0xcfc49385d70da2))))))))) (q (q (q (q (q (q (q (q (w 0x138428f872d127e 0xf2c39a80470e66 0x1acc17d82f70602 0xed2233c97907fa) (w 0x18fc39782d5108e 0x1c8414b86d1111e 0x1acc1ec85d70e3e 0xdf449f833f01fe)) (q (w 0xbd4187873509c2 0x119c21382ff05fa 0xdf44bc80470e66 0x119e17e853881ff) (w 0x175e39b83fb084e 0x2704393897901fe 0x18fe22784ba81ff 0x12ec22787f30a15))) (q (q (w 0x1f9a32dc4e10932 0x1ccc270884786fa 0x3fc2eb8735008e 0x11f207fc9c112f2) (w 0xf2c29c45d785ee 0x2144433837491b3 0x1594316897e924f 0x2352487c3cb121e)) (q (w 0xc743f2497380e6 0x272e18f862e9393 0x5ba4e6c33f124d 0x12d24e7c10700c2) (w 0xd944a249d588a2 0x275e22e84b4928b 0x1f54286c4510a19 0x14a24ecc4e110a2)))) (q (q (q (w 0x22fc4e449db8912 0x1cd44ec8737121e 0xe4444f8694921f 0x7c424949df8e6a) (w 0x1cc2249c5290a5a 0x18ba487c90f13be 0xcfc1ba49df8316 0x243e48789cc93c3)) (q (w 0xee44f1c0370619 0x113400f88130a9e 0x221c307842f06f2 0x20cc20a83110b82) (w 0x219c49188a11076 0xd04428899f1006 0x279615e89270676 0x279e1bc801b0619))) (q (q (w 0x1cac23289e509e9 0xce439986ed0e46 0x278c2a749e5924e 0xc5c188888713ce) (w 0x20ec41983b9082a 0x267c40188671142 0x279439782d510a2 0x1cac49383410676)) (q (w 0x22fc48786ed0e46 0xdd41d787c6921f 0x214440188671076 0x125c239872e924f) (w 0x205c01c8539090e 0x279c183830d062e 0x241c41d8375075e 0x21444cf880310ce))))) (q (q (q (q (w 0x1bb439589270e62 0xf4439b83cf0796 0x257a487c8bf121e 0x249e39284970942) (w 0x1cac15384570a21 0xd12153c7d50e46 0xf7c15385dd12a6 0xf2c39389270e6e)) (q (w 0xde405083550672 0x278e428886706ea 0xbbe17782e9060d 0x19cc01d80630ab1) (w 0xc3c198830b060e 0xcc637687230976 0x2796396830f08c5 0xc1c01d801b0ab1))) (q (q (w 0xcc44f249e98616 0xde41ba80a113d2 0x171c39186ed117e 0x1384285844f08ae) (w 0x17741a285390e6e 0x2844f182ef054e 0x20ec1ba837906aa 0x214440188670faa)) (q (w 0x243c39a87230e56 0xd12153c8bf0796 0xcc61ba83790142 0x17822eec1890c5d) (w 0xde4050834513d2 0x181c198462f86ea 0x1f405888b28c0f 0xf141e38171009a)))) (q (q (q (w 0x248439749e382e6 0x164c2fe83e493cb 0xdd425f862e87cb 0x1bb4391865d10e6) (w 0xc7445f890f0e6a 0x20ec42887d510ce 0xa9e15387311006 0x22fc153835d0fcd)) (q (w 0xec16d42a78e6a 0x14e22c9c30b060e 0xba423745fd892e 0x1644313462f85e6) (w 0x1cdc47d850e8b23 0x1cd442887d512a6 0xfd42ee86b28c4f 0x25544a987370bbb))) (q (q (w 0x243c39387350c4e 0x189e15389c90e62 0x1cac3f384e70c0d 0x189c48787350e46) (w 0xc4418b885110ce 0xa9c4018833082a 0x137c49385328c0f 0x219c1ba83390fce)) (q (w 0x2724398873710a2 0x255430387370bba 0x1c9c39a89c90e62 0x14d2153c2a7121e) (w 0x18a424945dd8946 0x22fc15344938b82 0x181e27089da854f 0x111a313c2df078d)))))) (q (q (q (q (q (w 0x1b446a46298c7e 0xb1c16588248c7f 0xf1c05a834e8cbb 0xfa416e85eb121f) (w 0x25bc2124927856a 0xa9c4d1872893b7 0x108c18349a38e6a 0x200c41d89a306fa)) (q (w 0xa9c39483c1059e 0xfb447186b28847 0x1ca439a84e10796 0x1c9441348e3854e) (w 0x2d415387290e5a 0x238c21189a3869e 0x249c2ea82b109f6 0x1cdc39982a70e52))) (q (q (w 0x27041be865a8847 0x1ca44bc87350652 0x3fc39444fb854e 0x24e4213465b854e) (w 0x1ca44a1865a91c7 0x98c296465b854e 0x228444184c9076e 0xf2c428899f0c7a)) (q (w 0x108c393833f0cb6 0x1cd439b873309c2 0x1c9415a88e284c7 0xa9c39484238e5a) (w 0x257c15889a28cb7 0x1ca4392865b0baa 0xd3c1e045d5854e 0x25e417a812b056a)))) (q (q (q (w 0x1acc4a18427104e 0x1cc4244852b050e 0x138439687250baa 0x267c44187350e66) (w 0x175615387290e5e 0x17541e583ed0ee1 0x1ccc27082a70e52 0x17564cf88830e6a)) (q (w 0xb5438a83cb0d61 0x20ec2ea8727067e 0x1ca4131872f1006 0x1c8439b8733054e) (w 0x1ca44a1804684c7 0xb2c21445d5854e 0x14bc243865b8976 0x24e4143899f1106))) (q (q (w 0x11c158872d0e4a 0x17541f686b30796 0x1cdc153872904c6 0x10bc43946b18e42) (w 0x123c27385c10c1e 0x267c441852f0a5a 0x1ac439888c708ca 0xf2c1f686b3050e)) (q (w 0x1cd4391872b0baa 0xaf425e87210e6e 0xa9c3948263008e 0x1a5406a871e8bab) (w 0x10a41be839d06f2 0x1c9449c885110ce 0x1ca402382b10e5a 0x1dc613186b1854e))))) (q (q (q (q (w 0x10ac4cd84870961 0x1cd4392887308a2 0x1ca41318047055e 0x261c31885d5054e) (w 0xee24d1c7710e62 0x231c16a848904ca 0x1c8439b89a30e5e 0x241c45085d50e4e)) (q (w 0x9963b88731133e 0x11c13283cb1285 0x98e153872904c6 0x25e2132c4fb0e65) (w 0xcfc38a44238846 0xf2c1f4872709f7 0x25e4132872f0846 0x99639982a70e52))) (q (q (w 0x108e27088470851 0x1ca419687350e66 0x99639b8265054e 0x1c7a2eac0df1025) (w 0xdf41ce8695133a 0x9923b8c429008e 0x45c2ea42658d62 0x1ac61db837b076a)) (q (w 0xf041e3813b069d 0xad41f4842705ea 0xa9c39480ff12f2 0x108c39b40ff84c6) (w 0x208605b88208847 0x6844d2865109c5 0x1acc0f88289091e 0xf2c1f6852d0a52)))) (q (q (q (w 0x108c18789d71286 0x1cc437687230e56 0x267c44188510faa 0x1ccc27089870c62) (w 0x1f4a211c2bd0e6e 0x132410e89430796 0x3fc2118727067e 0x18f413182a70e52)) (q (w 0x9944cf88a110a2 0x1cd439b873309c2 0xa9c394877101ff 0x18c44f2873084c7) (w 0xbac3284423930e 0xc1c25788d10c1e 0x11944398451085e 0x1cac131830f0846))) (q (q (w 0x159439b87350e46 0x261c31888031076 0x3fc25e82650e62 0x98e23c84dc81ff) (w 0x12ba132c1db04f1 0x25e2211c313091e 0x138e210832d0652 0x25e23b8c2cf078d)) (q (w 0x119e4a1842708ce 0x5c23e9c65d1071 0x43c368884792b2 0x219c45083b7020e) (w 0x1c9c19f8851133e 0xf2c1ff83eb0d66 0xa9c39480ff08ce 0x128429c44678e66))))))) (q (q (q (q (q (q (w 0x2d417183c690e7 0x268e4af834f001a 0x270624b86191335 0x1b444e3c9c702e1) (w 0x22841dc8971020e 0xb54428899f10ce 0x20e43e9837d0e5e 0x1c9c1ff86b30796)) (q (w 0x119c023894307d6 0x3fe07f82a70e52 0x1cd4214830f13a9 0x261c31882a70e52) (w 0x1cd2153c0ff0e62 0x1cc442887d511e6 0x3fe07f82a706fa 0xf140b8833912b1))) (q (q (w 0x1acc1138400854f 0x41c09c81270e42 0x219c422871f054e 0x1ccc3688851133e) (w 0x1f44d442a78e6e 0xdec065817102ea 0x19cc30f845f097e 0xc4418f85c10926)) (q (w 0x20cc1bf83830836 0x255443389231106 0x12ac428899f1006 0x3fc28387230e56) (w 0x1fa2233c4650da2 0x119c3988493863a 0x12fe12e869488cf 0x104c1bc4959830e)))) (q (q (q (w 0x5c403080cb0616 0x2564359812702e6 0x21444c38867106a 0xf2c23386d101fe) (w 0x258a233c7330e6e 0x258e23e84850602 0xa9e3948467054d 0x119e2c985cb110d)) (q (w 0x172e07f885512b9 0xc7439884611049 0x256420d4461861e 0x1acc401883308c2) (w 0x172c1e583f307ea 0x3fc3968725054e 0x11ba153c7270e52 0x49c4f144618a42))) (q (q (w 0xb3c23084c48a43 0x49c1e283c70672 0x1cc2230c3e30d66 0x172e20d831d1396) (w 0x18f4483883308c2 0x10b4428899f1006 0x1cdc39786d10e4e 0x170430f845e9353)) (q (w 0xc5c391872b07b6 0x1a524e5c311063a 0x22cc07389d7870e 0x5c40b9802500f2) (w 0x141c4e5895513c7 0x2144491873701fe 0x5524e5c31f0ce6 0x278c01280890086))))) (q (q (q (q (w 0x1b44093817102e6 0x1ca44d4873293c7 0x148435949a9854e 0x3fc18f867312b2) (w 0x256435945218da2 0x20cc230841513c6 0x267c401863d120e 0x3fc290842d10a2)) (q (w 0x118639b872f0da2 0x26a2290c0610615 0x1ca4393873308c2 0xb3c47b4461854e) (w 0x23de1e283c70672 0x131a4d4c2270e3d 0x1c844d489e391f6 0x18f448388f70272))) (q (q (w 0x1ccc2168851133e 0x1b4423087270e5e 0x26a42004461854e 0x4e409387210d66) (w 0x106c4e58401820e 0x20cc4cf88450e6e 0x49c4e347219006 0x1b4420989590d66)) (q (w 0x1486290817291ef 0x1c8447b84010da2 0x261c4338845106a 0x1cdc2168851133e) (w 0xf2c39786d101fe 0x20cc1e585ca8803 0xfd435989591006 0x3fc15384610802)))) (q (q (q (w 0xa9e39387290e66 0xdea200c3390781 0x172e1a1846181b2 0xcf418b83110c7d) (w 0x172c1ba8307061a 0x26dc2c2463f93ce 0x26ec1bd84130672 0x1c9c38f80e11372)) (q (w 0x200c2b0885110ce 0x25ca390c2a70e52 0x18fc186837f00da 0x18fe18883170b96) (w 0x1f2e1b282fb0f95 0xde418284131179 0x1cac38f80e10c7e 0x219c39986ed0e46))) (q (q (w 0x104e4c3883510a2 0xf2c20988430835 0x12ea209c8031066 0x60425f44998932) (w 0xc7440188330836 0x1ca407f84130e62 0xa9e15387210796 0xf12209c90f0781)) (q (w 0xb744be44bf8256 0x18fe24f853885bb 0x8ea390c4f70a6d 0x9d4421c2790166) (w 0xac4167841291ef 0x20ec4938979060e 0x243e210830f1006 0x20aa4acc2a70e4e)))))) (q (q (q (q (q (w 0x1cbc2448421061e 0x138c398873712b2 0x15642e644e3854e 0xc2c2c9806d00e6) (w 0xb3c4ee45938b96 0x20ec30c883912c6 0x138c1f489791006 0x7422e5c2a70e4e)) (q (w 0x11c4415c5550b1a 0xa24143828b05b2 0x1cc4463836f0912 0x111c22681c11072) (w 0xf2c39b86ed0e56 0x214449183ed0d66 0x1cbc216899f120e 0x138c1f489790e66))) (q (q (w 0x7062e582a70e4e 0x1c9c0e083eb121d 0xbd420944e3854e 0xfac21082b50b97) (w 0x108615387270382 0x231e428863d0989 0x10844bc82b11345 0x1c940e083eb09c6)) (q (w 0x109a0e0c727054e 0xe5c210c4130c96 0x1c94396892d07d2 0xa9c07f81c10e4e) (w 0xedc08388468383 0xcfc40189c50bf2 0x1b4439981c107a2 0x27142fc86b0854f)))) (q (q (q (w 0x1bb43958803054e 0x27341bf8383067e 0x1ccc0e0873707a2 0x36c38f42a78e52) (w 0x103c1c185c713d2 0x1cac19f837506f6 0xf341e786ed0e46 0x200c4e2883b0e52)) (q (w 0x20921e6c7330382 0xc742258731089e 0x204c4f4801f061e 0xdfc04e82d10b8e) (w 0xedc1da837b0706 0x1c8c395833f139a 0x17e44e2883b0dda 0x70442889231006))) (q (q (w 0x13dc3eb409d8e66 0xa9c1e6809c881f 0xad44bc409d8e52 0xf2c30942a78562) (w 0x384368842502e2 0x27142fc837b0196 0x70419f871f1006 0x1cca04ec09d0e66)) (q (w 0x7041e8872f09f6 0xf3604e87290e6e 0x10b4237848711b1 0xb54399899f120e) (w 0xf340e0809d0e5e 0x274397873309f6 0x121c31443cd8382 0x248c483893908de))))) (q (q (q (q (w 0x10b4428899f06de 0x1ccc39687250e6e 0x70404e872f05aa 0x12521b7c3cd054e) (w 0x12b40f7845f0b22 0x11bc23a82c105e2 0x248c4838307088e 0x200c428899f1076)) (q (w 0xb541b7851f085a 0x141c395809d0e5e 0x27639981c101fe 0x1ccc0e0837d1399) (w 0x24e424c409d813a 0xdbe18e89ae8383 0x2721e6c5bf085d 0x24ca04ec0ff0a06))) (q (q (w 0x7d40f240ff850e 0x132c12084ec889f 0xe1c4b64241898a 0x594085864e892b) (w 0x12b64a384b28933 0x138e15d849d0a71 0x125c32e89450745 0x1646270852c89f7)) (q (w 0x11222dfc7dd0831 0x59a22cc459036a 0x190c275461381c2 0x8543d844eb8b82) (w 0x19744a282ba8c53 0xad41d14643892e 0x3844b4465d855e 0x1ec61c2841c8d63)))) (q (q (q (w 0x129225fc349097d 0xcfc1bb47dd856a 0x5be090816e908f 0x20de270833f106d) (w 0x104a2dac5b504d9 0x138a46cc92d07d2 0x146c29b44e390a6 0x128c39087d6921f)) (q (w 0x2572390c90f0976 0x24ce25d890f8946 0x103e29a8217081d 0x152c39a8933096e) (w 0x151c39b854d0e62 0x12dc25c840e896f 0x1534398854b0e6a 0x12de39485470e6e))) (q (q (w 0x2742a1895d0e69 0x2742a28731042e 0xe6c42949338e6e 0x1c944a3c429084e) (w 0x1cd449984b70e5a 0x14ca4acc09d0a92 0x24b43e582fd0a26 0x1092289c72d0e4a)) (q (w 0x1cb4392896d90a6 0x1cc42a487350a26 0x3343fb4973813a 0xb5448085e692f3) (w 0x266c24f895c9203 0x1ccc19f89010e5e 0x10941e585030866 0xc3c2898973055e)))))))) (q (q (q (q (q (q (q (w 0x1cc42a4873512b2 0x12dc393872d0e4a 0x109a289c933013a 0x1cb439282cb10a6) (w 0x256627985369203 0x1372486c90d0769 0xce419f87330862 0x91438f80d5121a)) (q (w 0x1a5421383cb0a62 0x128c16a896f0fae 0x209425d872f0942 0x1cb4392837d1202) (w 0x24062798534904b 0x12dc39388250851 0x20962898933013a 0x24e41fb83670a6d))) (q (q (w 0xfdc212872d0e4a 0x24cc28988251272 0x27425b872d0e4a 0x144e2d88254896f) (w 0x2202412c0d5119d 0xc7c38f841701aa 0x277c1be82190ce6 0x152c39a83a10d2a)) (q (w 0xf2c1f9854d0e62 0x1cd439687250e42 0x1cdc2a687310a96 0xd7c4af43a18a8e) (w 0xfce25084970576 0xe8416387cb081e 0x151c39a87310e6e 0x1cb4392854b0a9a)))) (q (q (q (w 0x238a1d0c4b7013a 0x1cd4496839707d2 0x1c942a285430e62 0xfcc29c44178e5a) (w 0xfce1f5872d0e4a 0x1cdc390c3eb084d 0x2741d08729082e 0xe5c2e54881896e)) (q (w 0x152439845cb925a 0x11c2e5873507e6 0x1cdc1f58881058e 0x1c941d08729082e) (w 0xe8625b809d0e5a 0x1534398890f081d 0xfce499809d0e52 0x24cc207c3eb0849))) (q (q (w 0xfce1f983a1096e 0x12dc2a1840f0e6d 0x1cd42a587290742 0x12ea04ec09d07e6) (w 0xe8625085330a36 0x14d21f9c1f90a69 0x12b4203440f849a 0xb3c3e34417864e)) (q (w 0x12de2178446895b 0x25fa28dc9bd0139 0x116c27484e7134a 0x1f54288850f08ba) (w 0x1cac30286030c62 0x27429f86ed0e46 0x13a427389a48a23 0x180e08983b68b97))))) (q (q (q (q (w 0x4c4302c5030475 0x1224397826504ea 0x19cc0c586d1082e 0x8540f98695052e) (w 0x257412d825d0e3e 0x19ce04e853f0df2 0x19cc39a851110b1 0x86a288c09d0a7e)) (q (w 0x15440aa81f70122 0x1acc28d86d1024e 0xf2c1e883e30e4e 0x275a288c7310a22) (w 0x1cdc28888bf04ba 0x48437945118e52 0x19ce0fd80888a37 0xee2368c2870a5d))) (q (q (w 0xc7c20d472f85aa 0x116c22e89a490b3 0x146e091851a9103 0x1a5a247c48f0965) (w 0x156245fc0e7070e 0xaea486c1150232 0xf22487c3fd07f2 0x3c37949338272)) (q (w 0x14e24b9c7450026 0x4bc13c497d87ee 0x25ee1e9897a92ff 0x3e24b9c00912e5) (w 0x77c13c40f9817e 0x26a625c88989337 0x24b23e7c0cf0f9d 0x5ca0e0c3970382)))) (q (q (q (w 0x20433a49af824a 0xd7c43549b782e6 0x26e616a847490d7 0x26ee21884dd0a09) (w 0x1d3a4dec86d11a1 0x4c40b849c78a6e 0xeec45183749397 0x2776119827493af)) (q (w 0x271e1e583d9138d 0x277e09a81310de5 0x121423f82f905c1 0xe9c15883aa93cb) (w 0xeae3a28972874f 0x9d211ac23504ed 0x19d24b9c2790166 0xeaa4f3c7490642))) (q (q (w 0x43c0b249eb84b2 0xdf443d830693db 0x21ee2138425061e 0x9524f7c1890d59) (w 0x92411d45a98b52 0x2bc012819c93e3 0x27d62d0820093e7 0x165e49081cd0b2d)) (q (w 0x14aa4fbc0af0339 0x77413c49f9891a 0x66c0cc820893f7 0x27f60e687968333) (w 0x1d5a46fc13711bd 0x113c23e49fd93fa 0x188c239444f890a 0x235a500c20113ff)))))) (q (q (q (q (q (w 0x13220ddc1bb0366 0x121c2414a03844e 0x1322503c2cf140b 0x16840ff44c991ba) (w 0x282e11382509413 0x283614f843711ad 0x2812507c0690405 0x340764a11838a)) (q (w 0x15c46b4a13800a 0x10b4263405580aa 0x7d41fd84a4942b 0x285e29a853704ea) (w 0x12940d388231085 0x1212411c535142e 0x185a421c47f05f2 0x1dc33746178642))) (q (q (w 0xc8425a4a1980d2 0x16762ce82049437 0x287614c82950da5 0x21d250fc0771179) (w 0x6e43a048758372 0x288e190867e9443 0x1b12512c0e106ed 0x289e3af86e5021a)) (q (w 0x1fda514c3e30831 0xc7418447f781c2 0x26562a689949457 0xee2488c9110a81) (w 0xfbe29f83d307de 0x7460e885570b29 0x1eac00780090b89 0x28be1058008945b)))) (q (q (q (w 0x2132518c20b0e11 0x28ce3ad800f0012 0x5d251ac28f1099 0x28e60748a37810a) (w 0x1cfa51aca350de5 0x1b4a51dc755051e 0x4cc446483f907e 0x19c63388308947b)) (q (w 0xa4c39c4a3f8772 0x4c5194a41852e 0x27ac105871e9487 0x9ca522c28f0522) (w 0x5cc1038083033a 0x291e44781ad1472 0x4d40cd819d04e9 0x292e16a83ee9493))) (q (q (w 0x223c5238a391491 0x170a523c20b035a 0x1b84517800f0026 0x82c1d58297148e) (w 0x291e52286f704b2 0x4124ccca1d1331 0x11c0648021073a 0x287607482a702ea)) (q (w 0x1444524c4d10a69 0x22cc13a823b143a 0x14fc13c8135024a 0x7e4447889f1332) (w 0x227e4cc87d703e6 0xf2c1ec85390e9d 0xb542418746943b 0xa540348a3f059e))))) (q (q (q (q (w 0x1cfc35a8a1d0642 0x9e40838139024a 0x85c10a87490cea 0xa544f581f303f2) (w 0x1bdc5238999113e 0x9e237bc259148a 0x290441f489f826a 0x2400785c2907f)) (q (w 0x1fd41844a458dc2 0x291e19082d51242 0x291637080131489 0xdae29a836b09fd) (w 0xc843374a4d8a72 0x291e29f8a46949f 0xfbe16a831f07dd 0x69604180850349))) (q (q (w 0x18fa2dfc5bf0a1d 0x9d21b5c49f06d6 0xd841a6463f8476 0xf244a682e294a3) (w 0x245648a84fe929b 0x294e10481d703d1 0x9d252ac08502ed 0x245427e4a57848a)) (q (w 0xf441e986ca89fb 0x4d4098884a922b 0x115c1e64a598eae 0x112c226833f0676) (w 0x174c4508923076e 0x28fc18582d10ba2 0x1acc0c38694879b 0xe4429f897a94b7)))) (q (q (q (w 0x1e3c1c8869c92f7 0x1acc4bd869494bb 0x1f7a4bdc7350e4e 0xac02a47df8642) (w 0x2140418a348057 0x28cc14783aa80ab 0xeac147875a9467 0x34405d4a358026)) (q (w 0x34616a83088177 0x56252fc2b1066d 0x29861fe842705fe 0x5a531c20f0ced) (w 0x299604280810106 0x1eca525c31d1495 0x1edc35187970fbe 0x17de31c85f68fbf))) (q (q (w 0x18e636083ef0f29 0x1072533c25b0011 0xa544ae4a69863e 0x9da535c25b0756) (w 0x1cfa536c8d30476 0x1d02393c727052a 0x1e42537c729052a 0x245648a86bb07c6)) (q (w 0x1b243db83ef0d15 0x4d4025817294e3 0x25ee52d897a8097 0x29ce212893d0811) (w 0x20de1c5853f106d 0x29bc52d89b50831 0x13d421582b114e6 0x1acc1ec853f09ba))))))) (q (q (q (q (q (w 0x1c7c41b87330716 0x1c9c34a87370e6a 0x25ec1538a6e906f 0x14fc41b8339069a) (w 0x1ccc14a874a906f 0x25ee19c833f09ba 0x204c41b887b074d 0xac415e85350812)) (q (w 0x11e439984f5055e 0x25ec19f833b0682 0x1bb439587270672 0xf2c1ec894a874f) (w 0x1cd41c583a71236 0xe9e39386950d66 0x111c1dc84571025 0x17a42f287ef1142))) (q (q (w 0xcec1a0842b06f2 0xe2c4e3891b12f6 0x1bc434b86b50e9a 0x79c1d382950e86) (w 0x4940838a130196 0x3b400c81390e4e 0x96c4698275015a 0x1bdc0d38245049a)) (q (w 0x5cc4f98272874f 0x5cc4f9827688f3 0x11c1cd8a7289eb 0x1f5c10b8511054e) (w 0xeb437b853f04be 0x1f5c27783f28a23 0x144637b851104be 0x8ec13a81f30fad)))) (q (q (q (w 0x13d405681250a22 0x1c9437b83a71426 0x1c9c09c84f48ddb 0x1bdc50987250dda) (w 0x9d405686048ddb 0x97c1d581f308f2 0xe9c37682950e7a 0x205a1d3c6f71426)) (q (w 0x228404783b7005a 0xb442ec85d10ada 0xc8451f830b05ae 0x85c0fc8749143a) (w 0x11e60c287430de2 0x115c185889d0589 0xee2016c31b005a 0x22941ba42c58bee))) (q (q (w 0xb1416b82d1102e 0x1d344e3838b005a 0x11e40048a67049a 0x1bc43a286f70d2e) (w 0x18fa162c0190e86 0x11e6533825b03e6 0x1ad44ef81070589 0x266409c873f024a)) (q (w 0x5d4030807d0cea 0xb164cc89df074e 0xb142fbc3a702e1 0x21b41bc42c59332) (w 0xe1c52d87da8c7f 0x1bdc34a80d50a7e 0x26641628295024a 0x14d424b81e68ddb))))) (q (q (q (q (w 0x69c1268a570436 0xe9c0ba807d0a22 0x11c15789430812 0x4c409a88b3024a) (w 0x14fc15383630e4e 0x11e4cc82c5052a 0x246c1c584790e69 0x1cb40238733067e)) (q (w 0x41c37b869501aa 0x4c414a81351166 0x29bc16283630e4e 0x195a153c9990dda) (w 0x1094023895d049a 0x1cdc53788550a6e 0xa9c1e583d907a6 0xd8c09287270d66))) (q (q (w 0x11e16282951332 0x11e02385f71331 0x1a92025c04b09e9 0x205a153c2110dee) (w 0x12ca162c2d705a2 0x122419083b90c6a 0x77c351836385aa 0x83c153866b0412)) (q (w 0x1a3c355802707b2 0x5d408381390d3a 0x21429f81731472 0xc0425242a7808e) (w 0x14dc29a81df074f 0x13d6126847994ae 0x1a84108820b145e 0xa9e02382a71472)))) (q (w 0x1a42288c6f70d2d 0x144628882970dee 0x4d40b942a7854e 0x4c11882728bef) (w 0x4c431ac2070416 0x11c04186930d42 0x1a5615385110dee 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,125356406571143),(7,125356406571147),(9,125356406571155),(11,657604719695413264),(21,136123913954110099019494177768791812939782),(22,4464508422738772369422),(35,12550783039),(37,873801142718644375),(42,6862977012775716511807),(78,11677450286),(84,8117522254519789093004),(93,3122240455364105195389047207106953556619509767),(94,16616688732438838669006218255830958086),(104,1504261105521393678),(124,46528578015425499687696590346813325320),(127,63145348290971402350547984298977746973),(159,878304192523108507),(163,1139547611231781084),(171,129758143275051),(182,716157013214765195),(183,716158662482223246),(199,80273610948643),(204,7158124910807975280774),(205,873792345753075846),(206,873796743799586950),(207,124804368777350),(208,14905419600110310195234),(209,873793445264703622),(210,7158151948349799022735),(214,13087703212),(221,2028404384168122559703946144923658),(223,1368198),(224,616566986015765833424005963970),(225,1950115816007843848),(232,1338782648789837784812605715595270),(233,10994736874783114616842),(242,837765199746654346),(243,1053937981860438154),(244,8633913992245169733770),(278,11289920813158069854226),(279,11289920815357093109778),(282,133603213394067),(283,102266662445202),(284,133053390684339),(285,133052988022930),(288,921139219441970303187357958226),(295,34154884801476954362691601),(305,73753441181594520896553131),(306,129205167038618),(311,94904034426425421198606367),(339,842258901285462040),(354,30226503171627150095958022),(365,12175328519691929477130),(366,1139539913509396685),(368,119860459298954),(369,128656552321162),(375,22415122509),(402,13577380161132188934217),(408,12619095225769587834964),(418,12470512453668838203410),(421,133055538430163),(422,119860996235410),(423,133055135768722),(433,316950433158366403938014674961),(437,9335169527061300019373),(439,111225898334040836727963745),(440,15975159621249294188566),(464,76473745654662473696542925),(467,1080994218402095276),(469,12081004598),(486,20106723619280656163329957317981716494),(498,2515266406971510306941989988876316),(503,264948488215788199371694358545),(505,16980541613),(512,120960977551443),(514,1135030266232520860),(515,12987016787981636993041),(519,16980476085),(521,1089992070801293514),(523,38689795678270883925065745),(528,73148424815413553761296596),(529,13577380167729594302541),(535,194621209395299),(536,15705333954),(537,16711975139),(551,8670987639222433071242),(556,1612355193629237289),(559,108816532174566936409817160),(560,188021991530515),(561,9150670557827808493768),(563,6774587281134452704862011895906370),(572,76473561182699992615608492),(573,8670992143371883397274),(583,13577380167729594105933),(585,4722875442960026550304),(586,1540284404378034201),(588,8296213649545568013958171039342606),(594,1080994218401956012),(595,9298226494919463903404),(596,1135039063399170220),(598,183632065863777),(603,1612483287808032872),(607,1094495670428213395),(612,1878064824006098994),(625,76473229087284363116740802),(629,2434178864865468816033824912195636),(630,13724936103172250435636),(634,9335133468024087371948),(637,9335169526511544565977),(638,1117027414004564148),(639,1117027414004367540),(640,138555110105300),(646,1693423836756607089),(648,10603716632),(649,1950092727203184662),(653,716158662817660982),(656,183629113409616),(672,28992077886),(679,14351864145614343323654),(680,120407194837134),(681,14499438098204019736582),(682,14315123789751604543522),(683,14942159955973048975366),(684,15089733908562725388294),(685,15089887040847405711394),(686,3449143),(687,468408449798291478),(688,3514655),(689,3547451),(690,27717009470),(692,3252489),(693,3481873),(694,3547409),(696,3252501),(697,3318037),(700,3514649),(701,3547417),(702,2892063),(706,1288059732145463322),(707,4722780864068645797914),(709,3187043),(710,3186987),(711,96217939001483),(712,114852675792889122835365948),(713,56831271429371022115190864132622794783),(715,2596457948433337527001079985070094),(718,4722645731887884320782),(720,3547439),(721,3186995),(722,11326598117525976858630),(723,316949223900419811094057762838),(724,1634840753287249942),(725,2548015),(728,3547447),(729,4722645739035850850330),(730,12802319643320634392602),(731,15101239504),(733,80273610948709),(734,3318099),(735,38690090862204860565749792),(736,14942313105852063088706),(737,711649014735487006),(738,1089951383434608754),(739,15052993570294320398402),(740,1080944184179867760),(741,20771641895413477735266988153133924386),(743,10671538315),(746,2028466290842526529400892819693586),(747,1062978719844114637),(749,3187027),(750,139104597450925),(751,702641815480746012),(753,10551816850933027127313),(755,183625623232592),(757,1058469622188753101),(760,3383643),(761,102816283877533),(763,102815008669835),(764,3514715),(766,139104396075228),(767,1116972981198831736),(769,12765561280206010277917),(770,136901278720146),(771,940873120095347694268727517276),(772,1053922586415644778),(774,125903880405126),(777,10551816863577477996558),(778,76473561164708137047490754),(779,4169243401429522268177),(780,1982691),(782,1917155),(784,38689795678276380946677802),(785,2973999),(786,3481963),(787,1058466873409224843),(788,102814606041212),(789,130307833077932),(791,1630361895557636173),(792,3481969),(793,94905289007684416478355482),(794,8412557566959477219471),(796,4645226443525887355511589864423441),(797,3039535),(798,3449203),(799,27716681750),(801,76473450479740094625972418),(802,4612122917624927993888),(805,1026940026280878283),(806,12483715218),(807,8296213649545568013958171039219722),(808,14942407690241203339330),(810,24764219454),(811,1117027414004408500),(812,1715941834356523025),(813,1085497267669565641),(814,136354476007629),(815,1693419988130209817),(816,15101296721),(817,4722776355520679231519),(818,1058442130840871051),(819,70374650265622),(820,222109000089699),(824,190770636734478),(825,648596970684858415),(841,684627416971264024),(842,842258901822332952),(856,10551947470167238508575),(871,4722645723640808816657),(872,114852675792881974466011165),(887,96218677174414),(889,80273610948662),(891,1253439),(892,102266258841646),(893,94905288935628472513347613),(895,981864992377716826),(897,123157382692910),(899,4722875449008145956926),(900,8412589094907325808786),(902,12765709907790410276893),(904,15101198429),(906,4722848418613416312894),(908,2454431559676346936835317847916578),(910,138550546104444),(912,139103322202320),(919,1558304301117038618),(952,120960977158219),(984,12987084355170791456800),(995,183626025934922),(996,24025825315),(997,1026942225639678146),(998,3383655),(999,3246906197744044679182),(1000,1117015860474355808),(1001,1139543212648308937),(1002,3449209),(1004,8264979067335235330075),(1006,1080994218402029740),(1007,614090803668810610483046645777),(1008,282280554095039643588122443794),(1009,91280762353413126405472270),(1010,4722803382616941264958),(1011,576527280542253118),(1012,4722803382616404246560),(1013,4722803380417380991008),(1014,18136064257745605194104854),(1015,3481959),(1016,28522070054),(1017,25301090366),(1018,3023183),(1019,247725469443809294),(1020,576522881690370110),(1021,3547423),(1022,1058448728514674830),(1023,1360121176017723434),(1024,8855419025868775497821),(1025,28723642430),(1026,19261292606),(1027,576494840855281686),(1028,2482463),(1029,8670739917045080899614),(1030,15839617219),(1031,86441553689123015767613454),(1032,11142315339769518088206),(1033,247615514018863101733507317766),(1034,8965991420966902775942),(1035,247615513981974117185715519494),(1036,14020088512500382261301),(1037,1053937981860438171),(1038,563016481458970712),(1039,11179006149439151882254),(1040,14161502355),(1041,626471413282704035722567450811),(1042,34760011924690156705234969),(1043,8412728728488691384474),(1044,1139543212648317130),(1045,2028384577127457100133599765872650),(1046,123709018415257),(1047,76168193357941247314985006),(1048,5866722219609307922478),(1049,3514721),(1050,3481935),(1052,132506252411081),(1053,3514703),(1054,2744623),(1055,12483543103),(1056,196820702470242),(1057,129207784546474),(1058,3416379),(1059,1540294300586934294),(1060,1134987379708313724),(1061,1008886590141939808),(1062,837749804301860922),(1063,2028448957264014187371642338213922),(1064,28186771518),(1065,9335079445721964413122),(1066,16980345005),(1067,3481903),(1068,12987084341976315985937),(1069,4722645739035850784794),(1070,14765744323),(1071,2810167),(1072,1292567181607092246),(1073,16980418780),(1074,76472860111866094232944834),(1075,3449175),(1076,2810143),(1077,119861331779735),(1078,3383639),(1079,576504737735098382),(1080,123708816728209),(1081,139104395952333),(1082,576494840855257102),(1083,1544768760202969102),(1084,2810191),(1086,136354474958902),(1087,4722803382616941264918),(1088,20771641885508748347590385332159676450),(1089,3416445),(1090,196820702470182),(1091,14315123807345938333762),(1092,139100771680409),(1093,2072805),(1094,87421510426771),(1095,102815008759955),(1096,986391133402873998),(1097,842260551895662682),(1098,842269348257251467),(1099,10671472663),(1100,1062978718233223343),(1101,12507189738243388162054),(1102,3383631),(1103,102815747006603),(1104,3416411),(1105,2842967),(1107,1134993976173994014),(1108,8043618171440365387911),(1109,10671538191),(1110,136354475286653),(1111,136355549806721),(1112,136354475286582),(1114,121508115734677),(1115,1053929181941620766),(1116,1089999763288121374),(1117,1053965465825337440),(1118,4722645723640808783886),(1119,5866744739803985289270),(1120,9298167939323382202461),(1121,138554573168849),(1122,2007192),(1123,4722888963654916128830),(1124,16644415640),(1125,11476918411),(1126,119852807610407),(1127,34760011924690156705234966),(1128,1855553423341846616),(1129,12550840474),(1130,2028448957264014187361744988487686),(1131,2028404384168011861222355525255174),(1132,5050919223205353798890578637308098),(1133,9298275992726473170974),(1134,3416435),(1135,8265127720761850642528),(1136,986391134678106271),(1137,8892357587952868163778),(1138,9150422825756194070571),(1139,576494840855281689),(1140,196819158491183),(1141,4722929494952654798910),(1142,114852675792886373586575389),(1143,129207784136843),(1144,129207784038539),(1145,1693423836756582488),(1146,1139543212648317098),(1147,133053457793194),(1148,8264979077780931534899),(1149,16980344949),(1150,116009148301459),(1151,990912328639324365),(1152,139104530301109),(1153,8633913992245169840270),(1154,13355929156954310008879),(1155,3416427),(1156,15101296729),(1157,8412728721890615034050),(1158,123615100291544634567647238),(1159,8412728729037172129949),(1160,4722645739035850850346),(1161,120409073991839),(1162,1135026963334570077),(1163,14698438810),(1164,10671538203),(1165,3394610785512662974486),(1166,114852675792884724251983932),(1167,12765561280205473407007),(1168,13577380167729594327120),(1169,3449191),(1170,8412728729038447247554),(1171,1090000317541212365),(1172,9039931536143424225474),(1173,1400653572127146022),(1174,9187505493132019597506),(1175,123709823754443),(1176,1693423836756607001),(1177,986403780672577695),(1178,1914089222441615402),(1179,131953543463056),(1180,8892357587952331268290),(1181,87421510361227),(1182,15101264077),(1183,136354543018136),(1184,10671513742),(1185,15101296841),(1186,139104060383445),(1187,9335174022963675136194),(1188,139104597319899),(1190,1053962723422060682),(1191,2842911),(1192,123709823754385),(1193,4722929499351238246462),(1194,4722803382616941117472),(1195,940873120095320660024565923891),(1196,139104530170037),(1197,84628054184646193696653329),(1198,136900876009518),(1199,8634067138824709439682),(1200,120409074057375),(1201,9298240006267967611082),(1202,13356005721448725102666),(1203,4722803380417380745238),(1204,10551947470165694996502),(1205,27808651491856696322809878),(1206,9335079445721628868802),(1207,8412728726838417309849),(1208,12765628834750780399645),(1209,12550750355),(1210,10551803340134145040406),(1211,5756068777307792465944),(1212,2029367045683685826574),(1214,139104060448981),(1215,120409073991837),(1216,12987084350772745044000),(1217,87421241925767),(1218,1544768760739938326),(1219,28455206974),(1220,22482518078),(1221,70373710741518),(1222,4722645723640808816662),(1223,986403780672577675),(1224,4722645723640808783889),(1225,1396149973036711967),(1226,1657386792527921249),(1227,12987084341976047886368),(1229,129205167055002),(1230,576509134976245785),(1231,27918336062),(1232,38690238350584107506073629),(1233,73148646153823889913381058),(1234,20771479616325677961960456857401491490),(1235,10670530583),(1236,8892389104352958570671),(1237,25569525822),(1238,4722929496601989447742),(1239,102815008792718),(1240,1139544312227045589),(1241,1067482319538315442),(1243,788217356299452432),(1244,1630361895557619754),(1245,9150684067525970903218),(1246,1544805049053282392),(1247,136904298954965),(1248,76473487400253688167104706),(1249,12549775387),(1250,3514711),(1252,4722875442960026763326),(1253,102815008735379),(1254,576523980329648190),(1255,87421240958991),(1256,15101263953),(1257,4722645738485490991130),(1258,1657395039737618512),(1259,409875950105870362),(1260,4722929499351238451262),(1261,8412728728487684751513),(1262,133603213615274),(1264,188024206614616),(1265,13651730146204790308914),(1266,1058470171877130378),(1267,131951059673142),(1268,123624987840961327449432082),(1269,11543978038),(1270,86441553689108172293513230),(1271,5829873742162616893457),(1272,134706416214162),(1274,1950092726666346510),(1275,873796744135131270),(1276,114852675792886373519163437),(1277,102816082509963),(1278,8634085135073625366571),(1279,1364650067902414890),(1280,32644945066127222001451022),(1281,13651113095329265180727),(1282,129206173646957),(1283,129204025663563),(1284,1950092726666346534),(1285,11437499273745889943590),(1286,245127845437653925773738852358),(1287,1360121175480778769),(1288,129206173147179),(1289,10201784459),(1290,1666395641519890482),(1291,76473561182725834091749554),(1292,86871082655759),(1293,1657395039200673809),(1295,4722645731887213174806),(1296,123151745146919),(1297,1008885488952279121),(1298,1540279456575709215),(1299,8855274911783164182555),(1300,106390195055573522660458525),(1301,1504264404458881038),(1302,1089970077414080626),(1303,125356406595719),(1304,8412589094907325833362),(1305,837768498281332799),(1306,837768498281340991),(1307,96217938968711),(1308,96217938993287),(1309,119859250413631),(1310,120407194804371),(1311,3394610781114079592462),(1312,12482764831),(1313,1026922981702860858),(1314,98967590518814),(1315,37783101309053012203937806),(1316,139104530301107),(1317,279806791223248845960133189658),(1318,1139547061408858292),(1319,711647913545703454),(1320,121510666330258),(1321,6862977020473640075402),(1322,788217356300238983),(1323,12550840490),(1324,8264857502583775559738),(1326,9150566928848098377817),(1327,1080981022584701072),(1328,123708816728212),(1329,102266325909520),(1330,788217355763310608),(1331,136904499888263),(1332,12987084341976047550481),(1333,136900876009535),(1334,133053457580178),(1335,123156980039743),(1336,41210814339460464565097471830462300186),(1337,9298172442927037055132)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2575020,get4 s2575020 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2575020 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a4a359c13102e5 0xa9c28886f70bee 0x144434a86b30d2a 0x20c31a8692854f) (w 0x1a440928173010a 0x11c34b86a1052e 0xa5c1d542a7854e 0x1bdc1534511948a)) (q (w 0x54c181805c854f 0x81c13c4303829e 0x21407681708c6b 0x11c09281730d2b) (w 0x2792376c2a701e6 0x1a54023472583be 0x1a560b982a701e6 0x2143fe802702e9))) (q (q (w 0x1c9c0cf89e48e4f 0x214104472783be 0x1cb620687de8e57 0xf6448d83391375) (w 0x1cb43cb8a170f72 0x231453387b70716 0x6143d1877501e6 0x83c1088685054e)) (q (w 0x9c39581d504e2 0x1e2404281750196 0x11c39386c30c12 0x4e409a81070dda) (w 0x23041b147278d2a 0x14fc3cc867f0f3e 0xfbe0c383ee86c7 0x121c24485350f21)))) (q (q (q (w 0x12cc31f862c8e5b 0x1e3c190838b0e5a 0x188231fc67d0f16 0x188629f82d50642) (w 0xb544dd833913ad 0x297c539472d88ca 0x1cd650b893f0852 0x26ea39bc39114e1)) (q (w 0xa9c079873510d6 0x1cd60238211041e 0xfbe36283ef0f31 0xa9c0c587370e59) (w 0x1cb6023820f08ca 0xd8c29a84870c41 0x83c15383ef0e5a 0x292a1b1c0470422))) (q (q (w 0x19b433f8687030e 0x71431f873506c6 0x5d406580270e56 0x41c37682a70a7e) (w 0x1c9c23286950272 0x84410780850016 0x934122820b14ce 0x1a0a1b1c047145e)) (q (w 0x3cc12f43ef8c72 0x109a31cc1ab054e 0x140c19b88230812 0x1e1c0c283ef0c72) (w 0xadc15c86c10d06 0x8441b182b3088a 0x41c37682a7041e 0x1c9c23286950272))))) (q (q (q (q (w 0x3cc0764363808e 0x14da1f7c363054e 0x20bc1e58639918a 0xb541908a47147e) (w 0x5c2e4817500c2 0x11c0fd820f0422 0x1c9c08382a701e6 0x4d409c83630dfe)) (q (w 0x18821b1c3ef0d2a 0x1acc1b143ef8912 0x3447e894c8c43 0xabc15884088c7f) (w 0x1ace24388988d2b 0x2302376c1310c69 0x1a544a14727922a 0x1cae28c84248d2b))) (q (q (w 0x11c1b186ed0c41 0x1d2414b86e486c7 0x13740ef84308c43 0x5411a80b512e6) (w 0x3409483028ddb 0xb3c35986e28e5b 0xf641dc86070a52 0x17c4083813b0db6)) (q (w 0x234c32488830c8e 0x236c39686ad1262 0x92c37486ed0dce 0x82c107825b049a) (w 0x1b8a294c6eb0462 0x14fc29445f18912 0x14441088621054e 0x14a61b180470416)))) (q (q (q (w 0xe9e29a83a70a6d 0x25cc0ef8649849a 0x1d1c1f7873e8d67 0x9dc0e281df0276) (w 0x188414b874f12e6 0x14a414b86750462 0x82c10885110d66 0xfbe0238363041e)) (q (w 0x77c3a3838b1039 0x96c3a682a714ae 0xd8c02382110c42 0x14a423c874e8a53) (w 0x69c14b80470422 0x82c2884479849a 0x11e61b1804708f2 0x14a626e83bd14a1))) (q (q (w 0xf2c30386e70862 0x10c637186d90a7e 0x105e1c8818b082d 0x109c4a1893f066d) (w 0x91407988d30862 0x1ba420b86dd049a 0xfbc32c82a704b6 0x1b8c27a86eb0912)) (q (w 0x844310820b0a22 0x11e4023820f0cde 0x9d2153c53f06c6 0x98412282a71016) (w 0x82c288847903f6 0x170a023c363008e 0xaea153c07f00f6 0x12c21b1c32b065e)))))) (q (q (q (q (q (w 0xb5443743ef88a2 0x10c624b8534882f 0x19ba258c4f70a65 0x228439745118432) (w 0xf12310c99f0c0f 0x12243834659825e 0x73423846b38a8a 0x1c1e1e886da8ddb)) (q (w 0x1f12396c83d0405 0x1cd6456879f0a96 0x1cde21687f1130d 0x1f5e3b1838b0d31) (w 0x1f6e3a6838b0d2d 0x294c53347df851e 0x284c0568199004e 0x1cf43a2817502e6))) (q (q (w 0x230c103847e8fe3 0xf9c1f5894d1272 0x2c41bd833f1476 0x1cf43a280cb02d6) (w 0x219c02a8083084a 0xa3c030830b0ba6 0x2c61878261107e 0x1ad439f833f0c05)) (q (w 0x2c40b881210266 0x15418585d11142 0xc3c1e587f100c2 0x1d2c3a08429084a) (w 0x186434b883f070e 0xdf438f87df0a06 0x2c6147829104c2 0x1f7e349838b0bfd)))) (q (q (q (w 0x1fc61c2838b0d3d 0x1fc435483870f39 0xac415a83368fe3 0x207616a87b89017) (w 0x1e5c411c3870d45 0x1a9c1c3879a905f 0x2c637b80b0906f 0x21ae157896f1071)) (q (w 0x2912437c2171489 0x4c304487b84b6 0x96c3d18a67001e 0x22b610b83aa914b) (w 0x1ad2459c31d0e91 0x8541d548c1821a 0x23f61f68826918b 0x24e448ac3630435))) (q (q (w 0x252e03b81669237 0x25ee07380e90de5 0x18aa219c43f0865 0x11e4520462b83f2) (w 0x129e22184a688f3 0x1c22490c5451241 0x150c2c847098026 0x24762a2891c8b23)) (q (w 0x20fa4c1c0e91305 0x28d4519405580aa 0x26d60cb8a0c9333 0xdaa4c0c54d1301) (w 0x21744af436b834e 0x13ae21e84ea938f 0x7421b7c54d06dd 0x69c27a41d18326))))) (q (q (q (q (w 0x18fe099863e89eb 0x27224a9c54312a5 0x10ec4d249c98a9a 0x270615489c0934b) (w 0x172a440c4391101 0x151424745cb8876 0x6ee0c881ba891f 0x268a38cc4390e31)) (q (w 0xe5c46c49a390ba 0x275e2a488d091b3 0x3ae075800701dd 0x11f423f805305c1) (w 0x1c260d6870881df 0x108a192c54d0649 0xa4c40744238a8a 0x184e14b8612901f))) (q (q (w 0xb24e0c2af1381 0x15142cb402d8726 0x165e2a489d48727 0xc7c4eac0690615) (w 0x27ce3ad8a4293bf 0xce451d81330791 0x283641f8377108e 0x39250bc45113ad)) (q (w 0xc40b8575005a 0xb541d783cd003e 0x4cc39f82d705a2 0x1bc439d8293020e) (w 0xde404d828f0e86 0xc2c2e9886706ea 0x140c3a681710162 0x174c43383790196)))) (q (q (q (w 0xa3c058874b0616 0x7e10887488007 0x1d341088a170e91 0xa4438f80b10a06) (w 0x13843a7402d851e 0x14fc126850f0a6a 0x396243828f0162 0x2664072825b0e99)) (q (w 0x18b429f820b0966 0x1c7c016874b0c8e 0x1d24130828f0522 0xa3c148871f0422) (w 0x1c7c1038482805b 0xc24167828f0522 0x396243802d113a 0x3406081210605))) (q (q (w 0x2c450680028183 0x227418482cf10da 0x98441f80cb005a 0xa4438f820f0cea) (w 0xa40154003851e 0x18dc2b6808f011a 0xb543a380e50966 0xc0b881330e7e)) (q (w 0x1bc439d853f0612 0x1d24016889d0e86 0x250404d823d0422 0x266406086b5030a) (w 0x83c33a883f0416 0xa3c148871f04c2 0x98441f894100c2 0x32c05883788007))))))) (q (q (q (q (q (q (w 0x154130883f02ea 0xb443686970006 0xa3c13082910e3e 0xf2c1e240038dee) (w 0xb621684488057 0x279a02ac0051151 0xc058c20f0422 0xe14782910e3e)) (q (w 0x19b2072c31f0d19 0x1844217428f863e 0xa4e17a82e08523 0x10fc15b844301dd) (w 0x11444de83788607 0xf2c33043cd8a7e 0x18de09181728aeb 0x14c0f246618106))) (q (q (w 0x23a029c47f08fa 0x5d2031c02900c6 0x210c254408f8102 0x11443e0484388fe) (w 0x227622887b690db 0x28bc00780130331 0x26f610588a9835a 0x2400780130bfd)) (q (w 0x186407749e78f5e 0x131619f84c4941b 0x13f625184fd0bb9 0x67a2eec1df08fd) (w 0x10fc004800f0026 0x28ce1908688943b 0x28d63df84e10f75 0xb8a51dc87b0dd1)))) (q (q (q (w 0x1440a042e385ea 0x1812028c97304f2 0x20fa302c27512e6 0x4242ac4a41808e) (w 0xb7c4c741098216 0x19260d386488217 0x263e00180470da9 0x13fa521c4e9109d)) (q (w 0x1f761d38a4d0fba 0x291e3ee81f91499 0x292e42181f908fd 0xf22526ca4f0969) (w 0xce40154a4f859e 0x150c4d585908057 0xe2c06a85a68b23 0x26ae11382528b4f))) (q (q (w 0x1a62528ca571439 0x1a4a52dc003008e 0x24350800f0026 0x243044a5f8d42) (w 0x29c63d18013001e 0x29d600980090335 0x1aea37cc6f90139 0x5944078a77821a)) (q (w 0x7344ff881094f3 0x18ec0ff49ff8006 0xb543c1463b898e 0xc14a873894f7) (w 0x29de08e8a7694fb 0x27cc37681b90b51 0x10b413a895d14d6 0x28b40cd80d50422))))) (q (q (q (q (w 0x29c41d58a5f035a 0x3c38480130012 0x110c24384970946 0x14d4281825d04b6) (w 0x6e42af45a98a2a 0x1ce40e687468abf 0x212c1e986fe8ddb 0x24425495d8bbe)) (q (w 0x5a535c00f0026 0x19aa53fc5df0312 0x172540c189030e 0x1160ac8153008a) (w 0x282a541c54b0fd5 0x4743564a0b8006 0x33c34b4a858226 0x3443a34a8781c2))) (q (q (w 0x5fc0c0867e9513 0x2a3600780169517 0x28b2535c79514d5 0x20f41844a2d8026) (w 0xb3c239483d8402 0x28242a04473890e 0x2a3e05284ca9413 0x2a460018545130d)) (q (w 0x16ca549c0e104a9 0x24ac12845b38006 0x24ae03b86dc84a3 0x94254ac02502e1) (w 0x89412b42518372 0x9ac01e81d2952f 0x280a134c00304d2 0x24c0194a03867e)))) (q (q (q (w 0x6e43a340338592 0xea2049c2031022 0xc844754a9986ce 0x16d41dc4a9b8a8a) (w 0x2a7622889948b6b 0x5c254fc3db0b81 0x2a86092804b8096 0x2a8e1ef83db0b8d)) (q (w 0x265a16fc2df0909 0xf7c54f438f871e 0x2a7e090888c932f 0x11c2552c08102e5) (w 0x48c49d4aa78c4a 0x2aae00185649553 0x2a42556c31d0fd5 0xd8a557c489154e))) (q (q (w 0x2ac6214842507f2 0x5ba559c87112de 0x11ac1dc416f81ce 0x3742a7446b8a5e) (w 0x2ade0598170956b 0x25c255cc1f7029d 0xbf44b74971929e 0x2af61e986029577)) (q (w 0xd8a4dfc9bf11c5 0x2afe21284270732 0x14da560c2270b65 0x15242864ac3849a) (w 0xc1e987e8958b 0x8140b08256958f 0x2ad606b8ab49593 0x72c0db81b10179)))))) (q (q (q (q (q (w 0x7344884acb838e 0x10bc22649118006 0x2b3e4968838959b 0x24b2568c92d0851) (w 0x2b4e213842907fa 0x10a256ac333084d 0x2b661878ad786fa 0x14a626e80b50a51)) (q (w 0x109c2128abb0a71 0x20241004abb87d6 0x7cc0fc84829013 0xb6c18b830695b7) (w 0x260216dc5cd0b8e 0x10b426545cd87a2 0x2b7e1e5898095bb 0x11d23fcc4510ff1))) (q (q (w 0x10b4570c99f120e 0x2b9603b880e95c7 0x1092482c2d51209 0x109c1958ae7925a) (w 0x2ba4197885295d3 0x24e45694aeb928e 0xcbc416493987f2 0x2bbe093817095db)) (q (w 0x8ba578c0690401 0xf443c7422f8b4a 0x26043de45a58f8a 0x2bd614e837a95e7) (w 0x28e0ca80a3045d 0x1a2a117c92311d1 0x216642c8419070a 0x2bde364828f0f61)))) (q (q (q (w 0xf8c3e280e50f61 0x1a1a3d8c85915ee 0x1e6242cc31f063a 0x1dc3694af78a8a) (w 0x2a1c06a869095f3 0x2bf6067894a95f7 0x29d60d6800f14e9 0x506009800f0281)) (q (w 0x28b257fc1b90e6d 0x1a43444a2d8f56 0x1a341e8867c9603 0x1c1e38386ea9607) (w 0x2c163848a7504f9 0x27b21f2c78507c9 0x4744c6497192e2 0x6e4396830a93db))) (q (q (w 0x10f421c850a8e5b 0x2c1e070873e8a17 0xee20edc1db11ed 0x267c3f488a105ce) (w 0x4c5464b09879e 0x9243844a8d8012 0x2c2e08e87388493 0x3161f880c502a1)) (q (w 0x12d20a8c8e50f6d 0x6e422543f19102 0xd941b6810491cb 0xdb6119827686cb) (w 0x3c00480130bbd 0x5b6091816c961b 0x3c00480130b91 0x89c19f84ca961f))))) (q (q (q (q (w 0x1e943bb884e9623 0xf443c44b138e1e 0x13cc4e04b158f72 0x2c6619e88d4962f) (w 0x29d2137c1cd04dd 0x6e40164b1b83e6 0x1ecc2d487b6805b 0x43c1274b1d8f72)) (q (w 0x277c33b424f85aa 0x2c8622888e4963f 0x2c8e0be81830cd9 0xa3a592c1a7074d) (w 0xa3e3f580e51342 0x2c9e2a685470f7d 0x2ca63af81cd0f65 0x27be59189ef0cdd))) (q (q (w 0x1be2591c0770da9 0x29e253ec04714fa 0x230439c4a79900a 0x2cae0bd86bc9183) (w 0x4c00780090dfd 0x6040be868e965b 0x1a440c386ac965f 0x1e9c5874b2f965e)) (q (w 0x1e3c08e8762961f 0x2cb63c38b2c9663 0xc7c34583910cd5 0x9d2599c4190836) (w 0x1a0c5464b3594ea 0x1a3c0c5866c966f 0xe443e24a819502 0xf8c3644b398d56)))) (q (q (q (w 0x10641e880e49677 0xf8c36240e5883a 0xf4459c4b3d8f7e 0x8645874b399666) (w 0x2cec3e24b3f842a 0x39659c80e49677 0x2ce60c1818b0d21 0x2ce433781810cd5)) (q (w 0x80c034867c9673 0x2d0e1e889c89683 0x2d1635281870d89 0x69c27e4b479392) (w 0x2d2624b805289fb 0x3945818a5d14d1 0x4743c840e59666 0x4b41e14a5d8eca))) (q (q (w 0x2c0e18f868894d3 0x2d2e3b281cd0f71 0xe9a468c56511a1 0x114446843f387e6) (w 0x2d3e18e86e4969b 0x2a3634182591519 0x7e410d4b518306 0xfc61f884b296a7)) (q (w 0x28525aac6551435 0x28563dd87b3146a 0x26024d6c4891359 0x207c1004b3b9676) (w 0x2c363608b0c903f 0x1a625abc3870d49 0x232c0f24b59870e 0x232e09b817283cb)))))))) (q (q (q (q (q (q (q (w 0x2d1c4aa4b5b80f2 0x2d760248088968f 0x9aa019c0210065 0xc136426b8006) (w 0x1bee00186fa84db 0x13f2408c0031021 0x69c0604b5f8b52 0x21ae154886a8183)) (q (w 0xfba476c54711d9 0xfdc29b43ef8a92 0x20ae0c9882a96c3 0x16d21c9c0030725) (w 0x65456545b58006 0x21d614a88749597 0x93a1f2c76707c9 0xc4e9424f82f6))) (q (q (w 0x24e00180928ecf 0x2f22afc2950abd 0xc42d40bd832a 0x3fe00180fe832b) (w 0xfc242dc2991591 0xacc43543f18a86 0x274e14b8a9290d7 0xe3a4d5c0031355)) (q (w 0xa5c4c9438f8a96 0x13c62788b609327 0x9ba549c29915f9 0x1514475426f8006) (w 0x287e14c8a1e91d7 0x1cb2564c29515fd 0xc7c184472d852a 0x2bfe18f830a95fb)))) (q (q (q (w 0x29d250aca150f79 0x1c2459a41f583ea 0x19dc0c58698966b 0x79e0f981e696c3) (w 0xc2a5b1c4890f2d 0x9da3fac4b50fea 0x20d41854b65825e 0x41c10e827296cf)) (q (w 0x10a42db83a884e7 0x2da649f83370753 0x5fc34e4b6b8d2a 0x19b25b6c6db0cfa) (w 0x25dc3484b6f82fe 0x1b940bc86c492ef 0x2dce325841296e3 0x10a25bac17912e9))) (q (q (w 0xfa41b18b7792de 0x2dba5bccabf07ce 0x238a5b7c97702f2 0x2df62128b7b8732) (w 0x2d760ba8b5d02e1 0x14da5bfc13f122d 0xfca32bc4250cae 0xc2a5c0c3f709fe)) (q (w 0xc841c94b838642 0x8fc1a087e08727 0x1f861c28756847f 0x1b7259dcb3b0f79) (w 0x2cae4f7867f1656 0x1a925c2c3850f3d 0x5e435e4b7196e2 0x20ae020882a970f))))) (q (q (q (q (w 0x18bc1ae84e5109d 0x139614386d10a56 0x14ae37580670d19 0x10a2427c1130e5d) (w 0x43430b4b89866e 0x2e2e2d088108c2f 0x1b8a5c6c5f90e5d 0x61433747e38fc6)) (q (w 0x25de5b789770d5a 0x29aa5b7c42d1081 0x1e625c7c9e7070a 0x1d8a5c8c7bd070a) (w 0xffc32b47e18fc2 0x109c31585389727 0x60c2034b9587fe 0x2e5e0d28636880f))) (q (q (w 0xc2a5ccc19b1085 0x4d449d4b9b863a 0x17de04185f6973b 0x2e7e09881250bbd) (w 0xf1216fc1e105bd 0x4d42ff4ba187ea 0xcfc56e4ba38262 0x13f627e8b4895bb)) (q (w 0x1b8a5d2c2f705c1 0x10b44dc4ba78e5e 0x2c661a18b189753 0x1856157849d0c29) (w 0x2eae22084430975 0x12125d6c0cb1355 0x1a41c9405180a2 0x600080ba8727)))) (q (q (q (w 0x271a05dc1390095 0x2e621a3c2b5068e 0x189a5ccc19f0346 0x7dc02f4627826e) (w 0x1ce25d8c099175f 0x2ece3a386b50c66 0x2ed609881350b91 0x2ede4a080ed02e9)) (q (w 0xd1a5dcc12702a9 0x23c40b94347924a 0x3ba5ddc8ef11e3 0x150c3df4bbd892e) (w 0x1cbc3c84bbf8a92 0x15143de4bc18f72 0x19c33e4bc38a86 0x1b8a5e2c9ed117a))) (q (q (w 0xeda5e3c6db0e2a 0x25a44a78bc9823a 0x1a7c54586dc929f 0xa1c2da49699672) (w 0x243a2dac2d50226 0xac42014a8b9072 0x6e42ce4b39855e 0x188631087968b3b)) (q (w 0x118a5e5c2190ce9 0x1aca17dc2fb0602 0xc744e489ad0a12 0x2f3e1978428979b) (w 0x18225e8c0790c11 0x2bc3264bd39552 0x17c62f886e497ab 0x1e625ebcbbf0f89)))))) (q (q (q (q (q (w 0x1a400b4b6396c6 0x2f6e244890497b3 0x28725eec31d0f15 0x25925efc2590416) (w 0x21840b14be185aa 0x1edc2a487b290c3 0x1e3c2a4878a97c7 0x29ac2a589e697cb)) (q (w 0x1b925f4c21717cf 0x5a5f5c6e90a92 0x152c3cb4bed82f6 0x98437c81cd02a2) (w 0x1e3c2a5878297df 0x1524190868a97e3 0x2fd6107896897e7 0x2f5a5fbca8504d5))) (q (q (w 0x6e433a4bc39786 0x2fe640a827697af 0x1bac3718be10dc9 0x2d8e5b1879e97f7) (w 0x22625fec1dd0335 0x1d2244cc30105ee 0x2bdc3cf4bff8372 0x19c33b4af7964e)) (q (w 0x300649b825e964f 0x19c616a86710769 0x151c3dd85a90f85 0x22841dc4c038a9a) (w 0xc0428b84ba980b 0x1eac2148427125a 0x96c5164c078efa 0x1cca605c2171813)))) (q (q (q (w 0xc3c3a582110e5a 0x84404e4c0d980e 0x3034608c069181f 0x14fc60383330d12) (w 0x30364e28378980f 0x2bec3694c138c36 0x26141bb4afb950e 0x21dc1bc49858a7e)) (q (w 0x21de29f80d50372 0x17b2603c503180d 0xdec0dc85138a26 0x1ada60ac53f0da6) (w 0x25c63aa875d12e2 0x249260bc85d137d 0x305c41c8217035a 0x1cb260bc51904b6))) (q (q (w 0x1a0c04e8c1980d2 0x1d1410c8211061e 0x305e29f8c171756 0xeda609cc1311d1) (w 0x2c1260dc57f1142 0x151438e41418282 0x307612d8b05961e 0x14260fc06702cd)) (q (w 0x15f420d405183be 0x1b1c2a8878c8afb 0x20f2610c3e307a2 0x12ca611c2d5039a) (w 0x1804316841b05e6 0x1dc37342f38646 0x309603b830a8647 0x28b2613c10d02c9))))) (q (q (q (q (w 0x20240b34c2983e6 0x1072615c0651013 0x4842e24c2d863a 0x5b60b6898302e2) (w 0x1e603e80790b89 0x1f92062c0c5069d 0x21d21a7c54b070a 0x1f961a787c11806)) (q (w 0x1d2c3f283cb02a9 0x10c3998b0314fa 0x18dc09180610106 0x39c2e247e59552) (w 0x2b0c12f4c2f81d2 0x1f0c10a8a671863 0x1a243d583cb1842 0x1eea610c6a70316))) (q (q (w 0x103441b82191392 0x5cc09287610006 0x1a2403c85c51842 0x1f9461786a70316) (w 0x246048814e9843 0x308405380ad02e6 0x30bc353818b0d12 0x96451647e58fca)) (q (w 0x1a24619c2151843 0x62461bc6a7186b 0x1f963f286c7030e 0x30da61cc07702d1) (w 0x1f9437381810306 0x30de0c18c348fcb 0x30ee3f281710dce 0xb3c0e28a050f69)))) (q (q (q (w 0x2bf410088110966 0x159441d85a10c5a 0x152c3dd88030a82 0x97461087c1042e) (w 0x21400187331606 0x5b42e287610d12 0x1240308121024a 0x62461a416d82ea)) (q (w 0x30dc373816d0d8e 0x5d20b6c7e51876 0x28160b8812100f2 0x61c37386890d8e) (w 0x5b435381810316 0x29c048416d8fca 0x3e20b5c16b00f2 0x116c1bb802f0676))) (q (q (w 0x15e44e2822508ba 0x1524401880711a2 0x97c1c587bb047a 0xc3a587c10432) (w 0x17143b0801914ce 0x15444a089af0f1a 0x15c450280cb02d6 0x2aa42c482150ad2)) (q (w 0x5b43d586e7031a 0x3e604581450d4e 0x52e20f814b0131 0x25e213809702b1) (w 0x52e48782cd0295 0x109c1b18369012d 0x1df40b6879b1562 0x1e6c558814b0f56))))))) (q (q (q (q (q (q (w 0x25e3d5877d02da 0xd8c0a5c36902a5 0x1eac3be8ab1084e 0x28a0b5c16d0f36) (w 0x5a400c811d0236 0x201c05c85610b8a 0x1dc11e82451006 0x5341078733145a)) (q (w 0x1e341a5809900b2 0x243c1fc83ed059a 0x232404b816b083e 0x15243a580eb08f2) (w 0x3e4067815b0ef6 0x2ac449687c10d4e 0x1df40b6879b10e2 0x8643dd40598f56))) (q (q (w 0x5a202cc059012f 0x200c0488561020e 0x1a9c0678a2d0496 0x16403080f908f2) (w 0x8643dd85491192 0x21c4558892d0f82 0x1eac3be816d0f36 0x28e402816880b3)) (q (w 0x161c2fc82c50771 0x1d8400c80031006 0x5cc4d785c5020e 0x24dc06081a5172e) (w 0x1e3438987a904be 0x2efc48782bd07da 0x2b4c3e083ff0956 0x109c1e587ab0efa)))) (q (q (q (w 0x164344817f0dce 0x2e60b6879b0d4e 0x1e6a075c20b1811 0xb1c255816d16d2) (w 0x1ed207cc0590172 0x31c530411b8906 0xe5c17f81550242 0x5b43cd825b125a)) (q (w 0x1f2c353817f0dce 0x1a243d5877d0172 0x95205cc0f900b2 0xda402240c79596) (w 0x1df43d588e3127e 0x2e43dd8c0b042e 0x3e602c816d0f36 0x150c0a6cb0110e9))) (q (q (w 0x1f0c3a582110e66 0x302c3e080f907fe 0x5b43cd80b90f76 0x55c10040b980b2) (w 0x24c207ccb010612 0x12cc50d845d0b96 0x243c15e87130ef6 0x1f0c2a2877d0f56)) (q (w 0x27407587c107fe 0x191c49087b501f2 0x159441d85a10c5a 0x151434488030a82) (w 0x5b43cd83ff0f86 0xc023876082d7 0x230c3dd816b031b 0x10a41ff8a8b061e))))) (q (q (q (q (w 0x1eac02c80b9084a 0x1a9c0b6879b0efa 0x248450687b480b3 0xc3c0c685650c5a) (w 0x147c25588c30656 0x1df41b1842507ce 0x16436381850d12 0x5b43cd87ab0d4e)) (q (w 0x5ae06a83788173 0x269425942258716 0x18b422e845b09d2 0x1dec2b288d10fce) (w 0xe5c3e0818d0e26 0xd8c1a880b906fa 0x1e6c3be87ab061e 0x1b1c0c2868902da))) (q (q (w 0x267205cc6a700b2 0xcae1be874b031a 0x1e6c05c834b8852 0x1e6a05cc6a702da) (w 0xd2e353816d0696 0xd8c1fb832b0849 0x1e6c3be87ab0696 0x1b1c0c2868902da)) (q (w 0x2e43e186a700b2 0x1f0457587c28173 0x1df43d585490a8a 0x1a2405c816d0f36) (w 0x1a9c02c86c7030a 0x1b1c0c28689012e 0x308202cc6a700b2 0xcae02c80b9842e)))) (q (q (q (w 0xd2e21288b50209 0x1eec3e188eb0235 0xe643e5864b0cae 0x1eac18780330696) (w 0x97437b81a70efa 0x1640f981f902e2 0xcac0b6879b02ea 0x117422d8a428067)) (q (w 0x1f0c46887e706ae 0x214c172878d0b0e 0xdf44b789250796 0xcc214882d084e) (w 0x1df43d58171020e 0x1e6c389877b0f52 0x152437b81eb02da 0x1eec02c825d0f82))) (q (q (w 0xdac52340338656 0x4d4132411b834e 0x6dc0d880bd0ec2 0x24843da86650e66) (w 0x9540d7811b0f86 0x15042b285b10c5a 0xd4214830f100e 0xcc0658c2f0202)) (q (w 0x9743a587c10a92 0x1e6c3bd87a90dee 0xcac3dd805902da 0xce02c8c2103d6) (w 0x2984344817b0d8d 0x1eac4b78c21042a 0x40c0b6879b0efa 0xd601986e700b2)))))) (q (q (q (q (q (w 0x1ed441d85a101f1 0x1f0c47588030a82 0x1a240bd86c71726 0x7e410582150e66) (w 0x152401a8429061e 0x97412c8c210f82 0x1640b6879b0dee 0xcc373832b0f76)) (q (w 0xd60e687668067 0x1662a58c030f81 0x161a07cc4e11261 0x295c47b4101867e) (w 0x5b6113875e8237 0x18ea195c2090139 0xd2e29f81b9044e 0x7c60f881ef04d9))) (q (q (w 0x21ca1b4c3eb1345 0x89c4c2436b87f6 0x107e1b1842687cf 0x25b22b4c3ff0849) (w 0x3240824571979e 0x162641c896c8193 0x1dd231dc0370a9d 0x5400b4657901a)) (q (w 0x21d439c46658022 0xcfc1db40938126 0x20b619f837a8fcb 0x21ce23e82f501dd) (w 0x267a45ac9c506f5 0x24d44c344c98992 0x21ac4878b7c9193 0x24d61e884189263)))) (q (q (q (w 0x32615882c70191 0x23aa158c07702c9 0xc9c20d42c7863a 0x2afc576885292db) (w 0x26760e2811a930b 0x46a4d2c25b1635 0xf4c1dc4a0d9636 0x291e4e182569487)) (q (w 0x13de0d384f7074d 0x295c46984971035 0xb544644aa9881e 0x32616480c89193) (w 0x5940b380dd0211 0x9dc40d82748213 0xef405a834c8593 0xf443f4434d86c2))) (q (q (w 0xef645386e886c3 0x17ec2d880e11355 0xfac58b88ac8bf7 0x195c29a853910a6) (w 0x1d243a28465092e 0x103c456481b8e9e 0x15243a485430e9e 0x2aa439c48a78e9a)) (q (w 0x1c7c33a806913fe 0x121c45682110432 0xfac39f82d50946 0x150c3a787471162) (w 0x2aa63a685490e92 0x2aa425cc4b9084d 0x22c43a685490e92 0x15242a1881b114e))))) (q (q (q (q (w 0x1ce240dc8b10e9a 0x2352453c003008e 0x247c05083530076 0x6c2fc8b090c06) (w 0x2634401856102ca 0x1fa44aa82bf021a 0xdfc1c185c69553 0x1d342a488f295fb)) (q (w 0x179e4c485e691e7 0x2c2618c83130b8d 0x1d3a58bc1130771 0x151c40d87490b52) (w 0x151c1f187e89727 0x290e0898a42972f 0x1bba5dfc1bf0411 0x1bcc0b98175009e))) (q (q (w 0x23ac3a7404f9282 0x229c3fe84f50e8e 0x15140ca48eb8e92 0x18e2601c107050e) (w 0x50c601874f07d6 0x2c43a488eb0e72 0x8240e28a2f0422 0x143a280e9004e)) (q (w 0x1ad40b9804f000e 0x96c40d404f82ea 0xc2450384b28c73 0x159441d862d1512) (w 0xeac3a486391006 0x81c10880b10416 0x1bcc099873f00c2 0x13c45380850106)))) (q (q (q (w 0x32c45386668c73 0x9f2475c81b02e2 0x1f6c475427d840e 0x20c31c817112f6) (w 0x27dc13e48eb809e 0x21404181710e7a 0x20d4058830a84fb 0x20d454840b18bd2)) (q (w 0xcb43a7830b0e92 0x1cfc1f58925061e 0xdf419f84250852 0x1ce4058837906f6) (w 0x23ac281874b04fa 0x1cf43a281710196 0x13e31c804f00c2 0xeaa058c3491299))) (q (q (w 0x1bcc552820b0182 0x13c0b980850b1e 0x206c3ed86668183 0x299c40d427d8a06) (w 0x1d2c416886710a2 0x32c0138a5304fa 0x21451c873f02ea 0x304091851b024e)) (q (w 0x2a8402788a70e8a 0x7a027c73d009e 0x200c02787410a9a 0x7e41689c5114e) (w 0x1d22060c54d1725 0x61c1c38213155a 0x15444bd86b50d2e 0x3040408b5b02ea))))))))) (q (q (q (q (q (q (q (q (w 0x9f6453804f0e82 0xc7c45380c10fd5 0x13c3a0827d0cea 0x28e441885508c73) (w 0x62434b86b5147a 0x13c3a081fb0316 0x20c446586f29037 0xe1c34b8a3d1472)) (q (w 0x9f433a881b0c72 0x9f6027874103f6 0x146c35a83d30201 0x5d40b88085020e) (w 0x9f439f801f0196 0x229c02787410182 0x1d2c0988234803f 0x84c3a4427d803e))) (q (q (w 0x1d0418f831d0cea 0x28dc3794639809e 0x2a8435a427d84fa 0x30439e887f07a6) (w 0x9f644a827c9063 0x1d0439f88310196 0x1d2c027850310fa 0x26da418c639003e)) (q (w 0x9f406589671036 0x30431c88310272 0x13c281887d0e82 0x199a13ec01f0e96) (w 0x140c43e87410182 0xc027801f0e96 0x23a40dc27d0e72 0x21fe40d88318196)))) (q (q (q (w 0x146a44ac0030fd5 0x5c40ba86b5010a 0x21fc33a88950312 0x1ce440d80cb0c72) (w 0x1d2c281887d04fa 0x13c3a080c1003e 0x13e1968924803f 0xde2060c81706e9)) (q (w 0x1e2c1dc85f510ce 0xf2c3d38779124a 0x30145f2427d86fa 0x2f0c1bc83eb0bca) (w 0xdf4182827d0736 0x10a406581070796 0xc3c0ba8173084e 0x83c398427d80c2))) (q (q (w 0x19c03b832d8d0e 0x12da13ec27d0dca 0xb142ab82c10c1e 0x12de1a082d505ae) (w 0x1de41ff8ad31785 0x2f0a28dc4270f4e 0x1de41f589250736 0x146421445f58f4e)) (q (w 0xc3425b83b68a33 0x20d43f788a10002 0x17b42f485e50af6 0x44c18a88cf06f2) (w 0x13d4107875f0d0e 0x1e94387877704be 0x1a943a480d51786 0x443b87308003))))) (q (q (q (q (w 0xfec4b786a50e92 0x1b143c585191786 0x146c1e585f506fa 0x1e9c3bc84270852) (w 0x63cc827d061e 0x1d7a13ec6490fb9 0x2c6a18ac78b023a 0x134413b43b78466)) (q (w 0xdc61b88540896f 0x13462818217115d 0x12f428cc1a711ed 0x166c491844c8a37) (w 0x7343a087ff0372 0x7cc3cb851b0eae 0x17963f788e88af7 0x1e6c2688741130e))) (q (q (w 0x85c3cc457b8af6 0x1e743ff846907de 0x215c216879b0a06 0x15ec3a089870c62) (w 0x11a63cb872914de 0x11a4268842d0f35 0x29bc39487970af6 0x89c3b344698416)) (q (w 0x15ee2a2880289a3 0x136430e89b30a69 0xd4c1a244d9899a 0x1f022f6c37906f6) (w 0x15142a187bb180e 0x18e614b898e8beb 0x3409d88211299 0x1f761268a2c8e63)))) (q (q (q (w 0x49413c88d31635 0x207e032881e9037 0x2452410c3ff084d 0x26c2ac487787ee) (w 0x21b643684b490ff 0x2c6a44ac43308fd 0x13414948cb848a 0xe641ce84e28527)) (q (w 0x78e0f1889e89c7 0x125c29c8ba508f9 0x2620f1c61903c6 0x83438440318062) (w 0x195e24b8656841b 0x1b92384c9f50a81 0xdbc375489f949a 0xdda1b7c6e30dca))) (q (q (w 0x214443389550056 0x243c4388ae68057 0x233e5ab879890e3 0x1e62475c7070db9) (w 0x16fa42cc8591446 0xe444e445bf8a96 0x2016402880e922b 0x5445f7854b0ead)) (q (w 0x259e0338674901f 0x28e0ad86390145 0xfca0b5c38702d5 0x15244f344ef89de) (w 0x150c38e49b3961e 0x17d43e149b793ce 0x19fc2a5868a8beb 0x207e086881e949b)))))) (q (q (q (q (q (w 0x1082529c3850831 0x7d21b3c42506ce 0x2d6c30441f58886 0x29be51e89830843) (w 0x28a2544c135173d 0xa644a54a298a8e 0x1ffe14a87fe9297 0x24d24b6c54d12d9)) (q (w 0xc61349358a8e 0x2d5e2a68c2c95cf 0x16d230ac2b70c29 0x150c07c45b587b2) (w 0xbce2a682f281f3 0x118a058c00d0161 0xc4f644639756 0x218614b886093db))) (q (q (w 0x308a157c2af05f5 0xa6461542fb8006 0xa6614c88089727 0x2682404c5451359) (w 0x15243fc49a18a8e 0x26b64c78bc68ff3 0x2c62084c2970211 0x152c5e64297853a)) (q (w 0x2aa60018aa89633 0x18525cfcc1d1785 0x15245a646158556 0x167614a859c969b) (w 0x2ab2157c2b7055d 0xc53c4aad8a9a 0x2eae12c800894f3 0x295225bc4b709b9)))) (q (q (q (w 0xa9426e4a5581d2 0x136429449bb9376 0x16fa26cc2770a6e 0x3841bd45bf870a) (w 0x27e614289f8978f 0x209a234c46914d5 0x2fcc0004bcd8272 0x1a2c2a486868003)) (q (w 0xd7c321895e97df 0x217443188e30652 0x150c3c8495f8e42 0x150c3454bf38f1e) (w 0x19c5224c038d1a 0x22143724c05966e 0x150c3b24c0b8dd2 0x1c443974c1d8ec6))) (q (q (w 0x204418785991142 0x222c59a471185f6 0x19f45c1878a9023 0x2e065c08854966b) (w 0x308e36485490d89 0x309e3af85490ec5 0x1b12615c0690d0d 0x19fa616c6cb0a8a)) (q (w 0x26245c14c2f941e 0x30de5b38986986b 0x1a7a4b8c9710da9 0x3ba597cb2f170e) (w 0x3344034b878952 0x30ee3a086dd0d3e 0x30f6003800d010d 0x1fa261fc10f0d69))))) (q (q (q (q (w 0x1e42620ca4111d6 0x2d8c464481d903a 0x310e57b87830f2e 0x31160c080cd1179) (w 0x2aa2286c50d0dd1 0x2a140ca4aa987a6 0x1fce3f9850c988f 0x31263ce8aad0f79)) (q (w 0xac640185610561 0x288e1848a2b1445 0x25a2620cc410db9 0x7d42424c4b84b2) (w 0x6e4195447d88fa 0xc743af432b835e 0xba414d8466989b 0x2a8a628c307189f))) (q (q (w 0x314e20c841d062e 0x199a62ac12f11f9 0x21c262bcafb0716 0x315a62ccad3065e) (w 0x24a262bc691131e 0x24a61ff85691286 0x21d262dcc070779 0x864108809d1432)) (q (w 0x1b4c42983bd131e 0x1b9262ec6e10db2 0xef44c78c5d0fe6 0x1b8436c885311b6) (w 0x96443743bd8dce 0x2bec52381008fe7 0x2740dc86d3131e 0x186412e85b100a2)))) (q (q (q (w 0x1b541e583bd0da6 0x1b9c2bd85f901fe 0x249436d85650ca6 0x15144c785410ac6) (w 0x1ab442986eb0dca 0x14637086d9121e 0x714080827315b9 0x1b8c2f888b908e2)) (q (w 0x237407f86d500a2 0x17e43298563120e 0x15ec2b28541133e 0xf2c4c786e50a8a) (w 0x214c37589250db6 0x1b8436c890f0d5a 0x85c43d40518dce 0x140c028c051077a))) (q (q (w 0x311c50886d084e7 0x2744d486d5050e 0x19bc3718069059e 0xccc2f3830b060e) (w 0xef6356898f061e 0x20d41de82af1215 0x263c2b28653130e 0x14425e8c5b04e6)) (q (w 0x249436d88530dd6 0xf2c37086d9121e 0x221428186e884e7 0x1fbc36981b9077b) (w 0x1bac3728545130e 0x263c37086d910a6 0xa9a2f8c05104e6 0x19bc58482d710fe))))))) (q (q (q (q (q (q (w 0xd4461a830b061a 0x22643fe82bb00c2 0x1b5c36c86e1131e 0x2f2153c6df0d9a) (w 0x1b440f883b90082 0xa1c5428c4717ee 0x6d40de82a70daa 0x27436983bd035e)) (q (w 0xf2c36f86d70be2 0x243c35689250db6 0x194c2bd85f91076 0x1fbc2a085630aca) (w 0x1bac3728545130e 0x263c37086d910a6 0x26d205ec05104e6 0x6d40de83410222))) (q (q (w 0x302c4d68ba71082 0xa2c36985030dd2 0x2f4371891d0512 0x1ab449286db0796) (w 0x194c2bd85f9121e 0x15144c387ef0aca 0x1b6442986eb0dca 0x144139898f0dc2)) (q (w 0x44622887f4817b 0x5436c8bed0bbd 0x2c32139c00b0022 0x3842af42a782f6) (w 0x157e3ed88f2877b 0x1ad433a824f0e8d 0x145429a424f8e92 0x2a1435b45f183f2)))) (q (q (q (w 0x1ae442946e1821e 0x214a3fac3ff0d82 0x2fba43fc75b0ea6 0x1d5244cc215042e) (w 0x97a370ca770dc2 0x58a45cc1a70be2 0x178c33a41639836 0x263440180e10ac2)) (q (w 0x242e0e6819491e7 0x26a60368073102d 0x23ee46e88fb1405 0x1cfa4d6c8c50ce9) (w 0x20b437349b59616 0x2b743d94a118db6 0x2dbc3c44a478f16 0x228c3014a778f1e))) (q (q (w 0x1212451c33f108e 0x2a160ef82a50542 0xede13b83b704f1 0x2c260e5806f0b39) (w 0x201a54bc0db152d 0x11ba4e1c98d1386 0x1d72178c2e705e2 0x10b43a34b0b885a)) (q (w 0x2fde1c287ea97db 0xc32605c1cd0ffd 0x11b41174c1b9076 0x2624186859d10a2) (w 0x125c2eb8bbc845f 0x175e41d80d088db 0x17ee19f85fb1791 0x1faa5dec3d1069d))))) (q (q (q (q (w 0x15425e4c31f0316 0x1ea254ac127152a 0x10f421b8785098a 0x143646d850c898b) (w 0x2c72623c9c506ed 0x172a62dc54b0a8e 0x15244ec4c5d8366 0xdf44a949d98d92)) (q (w 0x31860da888498bf 0x257a1f3c33f07cd 0x1acc372495f87d6 0x1a43424c638dd6) (w 0x319e10589f298cb 0x26f452589dd0c31 0x2662634c1df0422 0x31ae53e825b0416))) (q (q (w 0x1f5c10883cd0ebd 0x1d8c39c869901aa 0x31ac37b8a7d0006 0x169c3ce43cd808e) (w 0xd822d3c7410d3e 0x9640ed43618a8e 0x1e401841db9842 0x14dc49b885310ee)) (q (w 0x4c42e287ab03c6 0x24fc02f824d03be 0x2a840ed8c2904b6 0x46c0f981350efa) (w 0x17e32a83f08063 0x8640f1cb010e11 0xc3c1a8805f0f76 0x17d434a83a90576)))) (q (q (q (w 0x1f0449f80310f86 0x77c11e825b0e66 0x76c08d8c29038a 0x6343d5877b0e26) (w 0x292a018c77d1542 0x82c52841db83be 0x272a1f8c1db03be 0x2be122823b015e)) (q (w 0x1d2a2e2c0cd1725 0x175c3c6465592f2 0x1cc42a48a331006 0x9943e087bb0f6a) (w 0x1a9c610825d042e 0x1a2403280330caa 0x1b9c10e8733031a 0x28b2057c0b3015e))) (q (q (w 0x2be11880af042a 0x2be05782450475 0x1d2a2ebc3851451 0x634249465590ea) (w 0x195632a87328927 0x1f0437bc9a504e9 0x2bc3d586550a92 0x25843c646558f76)) (q (w 0x26bc363470987a6 0x16401984930e12 0x1f7429b449380c2 0x9d401881e68e13) (w 0x5cc09a8139015e 0x1eec05784930f36 0x1954191865500c2 0x26740f140318e66)))))) (q (q (q (q (q (w 0xc43998219031a 0xb2432185888647 0x1e6c2fa8b5f06d6 0x2bc018832300b2) (w 0x1c22018c77d0f56 0x1c42057c21707fe 0x1b1c08982191602 0x1643cd85f5015e)) (q (w 0x13f2057c78d0ec2 0x301c05787b50c32 0x1643cd85f50e66 0x17c402940af8062) (w 0x3022191c0310c32 0xbea191c323093e 0x28b410a8b011466 0x1f0419187b504b6))) (q (q (w 0x17d405787bb0a92 0x1d8439980590f36 0x2012057c78d0062 0x63437380650066) (w 0x1eea17dc6890f1a 0x35435389311706 0x1a243a5877d0f56 0x80c56588068647)) (q (w 0xdae2a085a10402 0x1d2c3d4877b0646 0x2c040c688031076 0x1ccc01880af0ec2) (w 0x5c402a8b5c8647 0xc8c580836b0196 0x6343d4877b05f6 0xc405787610e96)))) (q (q (q (w 0x8f446b42fb8e66 0x72c0e381b70362 0x8541008203145a 0x6343d4877b0e26) (w 0x50c030809b0e96 0x32c0b881750092 0x1d840c685410b42 0x28b412c80ec836f)) (q (w 0x25040ba8055042a 0x6dc1b5806102e6 0x1d2c0c687a90ef6 0xcc57241b78ec2) (w 0x1d840db86e7038f 0x63440185610f1a 0x71c50286e6836f 0x154c2b341c78196))) (q (q (w 0x116c22e8341005e 0x1a9c468837701f6 0x964019837d0f82 0x1eec5168ab104b6) (w 0xdac03a806f0432 0x1eac3d4877b0e26 0x15e4045874b0efa 0x15840e38215138a)) (q (w 0x1d840db818d1006 0xc439982fb0f1a 0x9743e0402f815e 0x5ac353406f870a) (w 0x63440189c50e96 0x30cc58141b78f36 0x71c03787ea838f 0xbc3cd8033036e))))) (q (q (q (q (w 0x3082017c18d015e 0x314534406f90aa 0x1e4044804d0086 0x1b1c2a88127152a) (w 0x28f403787c307c6 0x1fac41b83cb005e 0x164019840d0fd2 0x25c581404d831a)) (q (w 0x136026806f863a 0x1643a5818d1889 0xc74612407980ee 0x25c05c87ba812f) (w 0x1e435388031076 0x63402c804d0dce 0x24945be404d8e66 0x202c5b9407990d6))) (q (q (w 0x1e42138abf084a 0xc2204bc7ab0efa 0x20d43da81e302ae 0x28cc54883931186) (w 0x17d421486891602 0xfac4b78aed0f86 0x63404b83e9124a 0x1eac3be80790f76)) (q (w 0xd9c4a440978ec2 0x17a057c7ab07d6 0xdf43f384e909ce 0x1c4c2138425061e) (w 0x2bc2fa87c30ef6 0x1343cd87c1031a 0x95205cc7bb005e 0x6c446881c301ea)))) (q (q (q (w 0x13a427385cb1102 0x1b1c14386d10a5a 0xf2c49283ed057a 0x1dec38987bb0172) (w 0x220c2a085b10f86 0x1d8405785f5133e 0x1f043d5877d031a 0x1e6c04b86a70e96)) (q (w 0x1ccc018802f009a 0x239c06381e28173 0x1ea43bd821901aa 0x2bc2fa85410b62) (w 0x1a9c3a5818d0ec2 0x1343cd80970172 0x25e3998031005e 0x26fc1f48acf1249))) (q (q (w 0x24b45e7814c8173 0x1df42fa83e9124a 0xe4c3da40c58f56 0x2ba44968689124e) (w 0x2e43dd80c5084a 0x1eac05787c3012e 0x1e6c3b0874b0efa 0x1ccc018802f009a)) (q (w 0xc6066894a805f 0x1361e587711455 0x45c4c680a10775 0xde204bc8030bf2) (w 0x145df40a1870a 0x1ff2057c08303c2 0x2e5a013c027004a 0xebc18340c5863a)))))))) (q (q (q (q (q (q (q (w 0x3d61a08460818f 0x9a410f84550ab5 0x12441f8874b0ec2 0x1ea438984b30a4e) (w 0x1594316802f03f6 0x12ac0c6899f108a 0x1eea08bc7c308ca 0x18b4017821110da)) (q (w 0x53602c818d0aca 0x1f0c08b89210f69 0x221c2e384b10b1a 0x12cc17982c3090e) (w 0x82c3dd8a2d096a 0xbc3d4877b0422 0xd641e585650c5a 0x1640c687eb0fd2))) (q (q (w 0xce037814d0066 0x17b202cc211005d 0xc3c25a406f8bc2 0x18b4019879b0852) (w 0x11445a6856506fa 0x1eea019c18d0a92 0xba019c03300b2 0xbe01987c101d6)) (q (w 0x19aa019c17f183d 0xa1c2c8405980d2 0x45e2168be081d7 0x10520a6c2c506f5) (w 0xc4420a40c7818e 0x140c0174157879e 0x82c27a8810831b 0x2a0c36e41b18422)))) (q (q (q (w 0x1d020dbc6e9131e 0x14620e1c7490a9a 0x292413a41c783e6 0x69c4458b1b03f2) (w 0x60c3ce41c7838e 0x28320e5c6e90d16 0x1bdc122888b0a06 0x216460c41e19116)) (q (w 0x19fa0f1c7410cfe 0x216439487411832 0x91426c8504843f 0x9a60f0825f049a) (w 0x28843cc84510b4d 0x1d22161c8af0f3a 0x16ba179c6a501aa 0x107217dc255181a))) (q (q (w 0xf2c0b143238a96 0x71c444826882c7 0x2ca42a689fc838f 0x9a637c880f0b52) (w 0x1fb21e7c54d18b5 0x1b0c089828701aa 0x1a8c0dc89bf1272 0x89c05c825d0f12)) (q (w 0x1d1c2838c07163a 0xf3c3cb87a30eea 0x3541f343f18f66 0x1e8c3ba858906fa) (w 0xf9e3a383cf0f2e 0x1e24230c95f0b11 0x1e5c3d1877507ce 0x6e417d43e7879e))))) (q (q (q (q (w 0x14fc2c4837d01aa 0x1e5c3d187750e8e 0x214c5bd42fb879e 0xbec351886b0b12) (w 0xfc40a885431696 0x1e8c3ba81fb0eba 0x5463d983cf0f2e 0x150c3db82171149)) (q (w 0x1ecc0a881c70f72 0x2f8c45c88a482a3 0x5442a287b90956 0x5442558be304ba) (w 0x1d5c2a38b4a82a3 0x5440e681fb04d2 0x25c40bc86b684d3 0x1b541e583eb07fe))) (q (q (w 0x16c40dc825485f7 0x1a406a80d10bb2 0xccc1cc86770d32 0x14fc21388e3061e) (w 0x1d6c23087550b12 0x9404443998ea6 0xfc60b881731426 0x1545ae80ad01d9)) (q (w 0x1a417d405587e2 0x1a6410c867700aa 0xe641fd83ff12de 0x14fc61384610b12) (w 0x1d6c3a986ed03f6 0x19c217dc151039a 0x140c034802f067e 0xfdc3aa83630cee)))) (q (q (q (w 0x1d6c3a983cb07d6 0x21e44234399861e 0xbc209875501a2 0xbf434c814701aa) (w 0xdf41cf864b00d2 0x109433b880b066e 0xc3c1cc8ae91286 0x1d6c17d85a9128e)) (q (w 0x5440e686ed0ea6 0x150c3bf42fb838e 0x6ac4db43998f02 0x85c52b89b68923) (w 0x9542f285ac8927 0x1d2460c86868957 0x12ae06a84aa8963 0xeac52f842d0372))) (q (q (w 0x85c29f825b04ba 0x5440e28493180e 0x69c302449385f6 0x1a1a26ccbc3173e) (w 0x1d2228cc68d0a8a 0x1362293c74f0a8a 0x124e17d8493038a 0x12ae0dc853f0955)) (q (w 0x3074255825d0d31 0x1d7c6038b0b039a 0x1bb45a58c1d0a8a 0x5440e682fb0926) (w 0x29ac2a3871c82a3 0x124e2d4825b05f7 0x295c40844ab842e 0x12ae10b84ab0e6a)))))) (q (q (q (q (q (w 0x22bc27b84ef11ed 0x54413484ab15ee 0x15143bc4151838a 0x151437242698f02) (w 0x15243a644ab8dd6 0x150c35444d98e92 0xf3c3cb45478d56 0x248c216844c879f)) (q (w 0x154e0dc87ff0b36 0x22b2124c4450491 0x54429f824504a2 0x150c3a64251843a) (w 0x1514355455b8e9e 0x166c2ae89928acf 0x15e629f80650402 0x16365ea8ab70c99))) (q (q (w 0x2f04129854505e5 0x16642cd88a10aba 0x14fc1e580690402 0x16344898279020e) (w 0x14642bc84ab03e6 0x2f0c12e8b9f042a 0x9440a8821d0a4e 0x157417982528b23)) (q (w 0x80440e859b0a8a 0x109c1878069107a 0x12ac2c689130b22 0x7cc10a85190af2) (w 0x149c10e853f173e 0x2f0c57b815104ba 0x96c11c425384a2 0x5ec40f457989de)))) (q (q (q (w 0x2ae444c8c230b23 0x91405980ab1366 0x15e46138beb0c9a 0x94c12881510a7e) (w 0x1632128c253038e 0x9461298251038e 0x1d8a129c3eb0789 0x1cd22a5c7570a96)) (q (w 0x85c17d457984b6 0x16d439f42fb8af2 0x6e412d88ac8af3 0x96c4dc8b2c8b1b) (w 0x241c603842d182e 0x229429f81ff0b32 0x54417d82170b1a 0x1ee42a187b683ff))) (q (q (w 0x163616a830c8a87 0x109c2d3c30f0615 0x2494253865a8b5b 0x16345f985ad009e) (w 0x1ffc2cf883b00d2 0x156c1cc815105f6 0x86460182170922 0x11c2027c1ff0a86)) (q (w 0x6e421682050c46 0x9643f841ff8a7e 0x13cc26e833906ea 0x166c433821717ce) (w 0x6e40ff8205005e 0x9440a8853f0c3a 0x13c2d488b1079e 0x1a410c8a4c85f7))))) (q (q (q (q (w 0xb241a5854a8923 0x7ec216853509be 0x54445883cf04a2 0x85c5f38901005e) (w 0x16a424882fb090e 0x5cc52242fb809e 0x27cc04481430b22 0x4c004800f161a)) (q (w 0x71c10c8217166e 0x14e448083eb07fe 0x22644581fb0a7e 0x27fc16a84611659) (w 0x6b459b89f300d2 0xa6460a434b94e2 0xfc450c897715f6 0xa8c19c834d16ee))) (q (q (w 0x13cc4ac83ff1376 0x86431581c70696 0x222c2d4825103f6 0x22425084a3090e) (w 0x226027815105f6 0x54439e81ff0ee9 0xf9c35141ff805e 0x2db4018434d809e)) (q (w 0x241439f869d0db6 0x15840ff8b77069a 0x8042cc859f120e 0xbec0a8853f1432) (w 0x12842438443005e 0x96402a4031809e 0x18ac04480311042 0x7ec12882c90696)))) (q (q (q (w 0x86422184870946 0xda2018c04f05f6 0x28020ffc94909f2 0x1d5433b82d500d2) (w 0xd2c0ff80310eba 0x128c25082190592 0x7ec29f8443090e 0xbec027825102a2)) (q (w 0x103c27f40318112 0xbec2d4897d0a6a 0xc60448031009e 0xba027c3eb10b9) (w 0x15143d94089868e 0x15143c541ff8f72 0x7fc16a881d0593 0xbee261818c83ff))) (q (q (w 0x149c17980d50acd 0x2c3c2a68a6a868f 0xfac02788268697 0x22bc083811317ca) (w 0xda612689b2869b 0x19628c80650955 0xba1f3c5f10435 0xc40a884ef0aa6)) (q (w 0x24b45e783e68923 0x1dd40fd83fb10a6 0x12441e780310f46 0x128457483e68943) (w 0x12443ba87a3079e 0xf9a1e7c03103f6 0x1d1439e81c315d6 0x70e01881fb079e))))))) (q (q (q (q (q (q (w 0xf3e0d581a91365 0x16621f3c4f31649 0xfac5f287ff0c0e 0x5441a688550796) (w 0x26cc6138be309b2 0x22bc1e781c707ce 0x308a1a6c1c30062 0x70c457834d172a)) (q (w 0x2e021a6c02f0062 0xfcc4578369049a 0xc40e1834d097a 0xd3610a8b9e8387) (w 0x1940bd80e10531 0x149c0a8834d0a32 0x1960ad80310386 0x1a9214cc17f0b89))) (q (q (w 0x2f0c0a8829904ba 0x124601881c30a4e 0x1e9c2488c590a31 0x30b457b82691786) (w 0x1960e1803100ca 0x146414c825d0d55 0x5440328545069a 0xc40e185271786)) (q (w 0x7fc1f68bb880cb 0xc3c0fb8069107a 0x14fc5cf81a915a6 0x12ac1348bc302a2) (w 0xc40e18af700ca 0x2f0c3958af682a3 0x1520ffc0310386 0x2f0c0fd839b124a)))) (q (q (q (w 0xc40e18af704d2 0xc3c60c852680ab 0xc40e18af70852 0x22c03284ab00aa) (w 0x9740ff8b9f0352 0x70c01881511786 0x2e7c0d489a504ea 0xc40e18bc304a2)) (q (w 0x19649e8b8880ab 0x22e0d581a91609 0x54601881c3173d 0x50e4a0814302e5) (w 0x15428c821502a1 0x113a018c1c30062 0x2694242405583f6 0xc41508773054a))) (q (q (w 0x70e164879082a3 0x6e429f851306f5 0xbc19f83470a4e 0x10920e1c5030386) (w 0x127c24e892d10ee 0x18640fd894710e6 0x70c01881510a06 0x110c408805283ff)) (q (w 0x18640ff81ab0352 0xc40fd81c30a06 0x22c1f585328387 0x2362045c4450886) (w 0x2bac212880b0c96 0x22c28183eb0e42 0x1a45b385e883ff 0xdf4187851906f2))))) (q (q (q (q (w 0x946212842715d2 0x2b4428c830f1831 0x24941f4839b179e 0x7fc293834704a2) (w 0x22e0a881c30116 0x126c0fa800f13c9 0x305c49e80ef04b6 0x70e60384bd0c32)) (q (w 0xc0c0e185170381 0x544018808b182e 0x156c29f82548117 0x166c06a855d0116) (w 0x283c045855b0a8e 0x2f0c29f82191806 0x152435241518116 0x125c48086188383))) (q (q (w 0x15240e386a51692 0x69c04581fb0d52 0x270442941c38062 0x20340fac90107d6) (w 0xc40d584970bfa 0xce4623425182a2 0x91412a84dd0b5e 0x10ac60942698a7e)) (q (w 0x228c01784f304d2 0xdf40e380d5184e 0x214c5f28c23179e 0x6ac1e583eb07fe) (w 0x24dc04584d90386 0x70e0a881fb04a2 0x10944a18a990a6d 0x5460a8808b0386)))) (q (q (q (w 0x5443bf85490ef1 0x1de20a8c08b04a2 0x1dfc1cc85490cae 0x7d42fe41c388ca) (w 0x6ac04581c3092e 0x6e42ad41f58062 0x7d60a8808b03ea 0x7d40a881b909b1)) (q (w 0x20445a441518116 0x7d601881fb143a 0x22e045815104bd 0x13620a8c1c10d51) (w 0x45f780690e5a 0x22c1e78bc3130a 0x70620680310386 0x7d2128c259136d))) (q (q (w 0x70410b825104b2 0x22e045825d0116 0x124a0e0c25b0695 0x12c20fac2170116) (w 0x85442c821f0a9a 0x9460fa808b03f6 0x14fc19f816311f5 0x1ac42bf811d01c2)) (q (w 0x7d412881c082c7 0xee45f841f58116 0x9dc4508107077e 0x1ffc12480530b32) (w 0x14e421883cb042e 0x71424b88b103f6 0x22bc41482cf11ea 0xc404581f50e6a)))))) (w 0x18644808be880a7 0x22bc39a849700a6 0xc6018808b03ea 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,9150666003644001550417),(1,516155),(4,125356406571143),(7,125356406571147),(9,125356406571155),(11,657604719695413264),(15,11745353782),(19,1058448728514551943),(21,542264285573855104045215383574),(22,13208386729564038422575),(23,1982578),(24,1056815),(25,10551816850382868627473),(26,4722848400468722704410),(34,8117486221324723585168),(35,1531967),(37,106665178554522),(38,100953386305342292403920910),(39,139103322202307),(40,8929237563101039280158),(42,8670987639222432776239),(44,684626311351828495),(47,21270183533374755186143374812108980258),(49,10035389081662049624071),(50,1080987620124197008),(55,15054083457897757589522),(60,8892357587952800907417),(68,579424855459297241114852474994),(71,96217938968721),(72,707149813825806479),(73,11142887365096545574926),(75,38688983868390008162607123),(78,11677450286),(80,188024609316886),(81,4722614197893325832206),(84,8117522254519789093004),(87,129204361617547),(88,1094503367009583251),(92,9187564041576979849410),(93,120409543893151),(94,1013431425616298014),(96,6936831699963037726547882750853126),(98,4612194978515755728925),(99,871610737685648917132256895056),(100,63173790476715710720688274),(104,1504261105521393678),(114,7140032177226632102037444595818528),(117,37783396492987538264776733),(119,1062978719844090060),(122,188022595510291),(124,1693422187489157145),(127,7708172398800220013494626989596701),(128,4722884447410435112986),(132,8296213649545309759541139105619982),(133,1058466323049701515),(136,576527280340860942),(139,13356005722548639457371),(141,16241877162),(159,878304192523108507),(160,68916815340722098231558300),(161,8043618173089699971210),(163,1139547611231781084),(165,990911229328597146),(166,846781213374335704732260286470),(168,1117024659184820248),(171,12987084341976249335885),(177,626436651979245987848412987423),(181,188022998360089),(182,8855274888140710928435),(183,716158662683549838),(198,2039922),(199,80273610948643),(202,576493741612023834),(204,7158124910807975280774),(205,873792345753075846),(206,873796743799586950),(207,124804368777350),(208,14905419600110310195234),(209,873793445264703622),(210,7158151948349799022735),(214,13087703212),(216,16980074671),(219,74961665669069155716038686),(221,247607957051772773401360482314),(223,1368198),(224,1121528263644381313),(225,136355214024833),(227,2072763),(229,9150593953747551846433),(232,163425616307353245215308726278),(233,10994736874783114616842),(237,9298240006267967332527),(240,16980582587),(241,1080987065535692847),(242,837765199746654367),(243,128654538793098),(244,8633913992245169733770),(248,1414190210337841178),(255,76473745650161622982344833),(262,1085492866602918063),(271,1080987067549352032),(274,188024608972825),(278,11289920813158069854226),(279,4722848402118325690382),(282,133603213394067),(283,102266662445202),(284,133053390684339),(285,133052988022930),(287,2312442310330272334883283488047144),(288,921139219441970303187357958226),(295,594281946773462707133961650207),(297,1139534415481421978),(305,73753441181594520896553131),(306,129205167038618),(309,1414163272303001626),(310,1414163272302936090),(311,94904624852840169098043423),(313,878288799226003489),(318,9335169527061636006060),(327,623968933220035436399846473760),(328,224308023345251),(329,119860794843279),(331,284756435243629658348332335110),(339,6641602571435468120081),(343,136355616891085),(344,4722645731887213174810),(353,74962256262152275274219567),(354,30226503171627150095958022),(355,563012083009724478),(365,67797402372311844229080462914914631690),(366,1139539913509396685),(367,1058470171944280203),(368,119860459298954),(369,128656887865482),(375,22415122509),(376,1630361895557537869),(377,131951596797975),(381,136895842115635),(385,15772459226),(394,8855419042361449373723),(401,12987052816778656350240),(402,1657386792527863881),(405,765690006139756583),(406,131948911902736),(408,12619095225769587834964),(418,12470512453668838203410),(423,544988887400448062),(432,4612122917624391122976),(433,8412728724089973784721),(434,995412625906122888),(435,9039994592586930815195),(436,1117027413869822081),(437,2596396037224834575969367095427086),(438,133603213615258),(439,911200040096166688525550100510),(440,4722645736286467702806),(455,1585333595798052896),(457,4612194984013112664081),(464,76473745654662473696542925),(467,1139544862251368620),(468,1117016416606290072),(469,12081004598),(475,133605965127834),(478,57178296016927),(486,63),(487,136355549847681),(498,539779337260333621221463228444),(499,1139544312495554741),(503,202318260609132),(504,783713756672884880),(505,139104597442794),(512,120960977551443),(514,1135030266232520860),(515,12987016787981636984849),(519,16980476085),(521,1089992070801293514),(523,4722848418062922137614),(527,8412728728488221622417),(528,70730240837512706336538730),(529,1657393389933232205),(535,194621209395299),(536,139104597450987),(537,2040035),(551,8670987639222433071242),(556,1612355193629237289),(559,108816532174566936409817160),(560,9335137994166656262338),(561,1117025214578426056),(563,6774587281134452704862011895906370),(564,128657894309984),(565,63145347830456800377835441619514777626),(566,9335137998015014084826),(569,1630433370859986986),(572,516127),(573,8670992143371883397274),(574,129207784521908),(583,1657393389933035597),(586,1540284404378034201),(588,8296213649545568013958171039342606),(594,1080994218401956012),(596,1135039063399170220),(598,183632065863777),(603,8966135548799899549850),(604,132507057791196),(607,1094495670428213395),(610,203425893269605),(612,4722888963653842223154),(616,4722884429266077171738),(620,136355549028406),(625,76473229087284363452235929),(626,19084608424911073897227272737965378333444705984738815713230877),(629,297140974714950986839901093940),(630,13724936103172250435636),(632,139104530211029),(634,1139542659670909103),(635,1139547611030438069),(637,9335169526511544565977),(638,626472622208528154501192302766),(640,138555110105300),(645,1693423836756484184),(646,931007081019538388039672668190),(648,132501754593296),(653,102815948423283),(656,183629113409616),(660,9003105606939358675099),(661,1134993977180651535),(672,28992077886),(679,14351864145614343323654),(680,120407194837134),(682,14315123789751604543522),(683,14942159955973048975366),(684,15089733908562725388294),(686,3449143),(687,1693489809534623798),(688,3514655),(689,3547451),(690,27717009470),(692,139103322177693),(693,3481873),(694,3547409),(696,9335079445721628819601),(697,3318037),(698,15100256337),(700,65891069336933316755275805),(701,235303877877822),(702,10589007612394074669088),(706,1288059732145463322),(707,4722780864068645797914),(708,9335137994166656237762),(709,3187043),(711,96217939001483),(713,56831271429371022115190864132622794783),(715,202318260609104),(718,576490992027648014),(720,3547439),(721,3186995),(722,9298276025712023183453),(723,22416072718),(724,16980582641),(725,2548015),(726,183633543135246),(728,3547447),(729,576493741612089370),(731,15101239504),(733,80273610948709),(734,3318099),(735,544999333096554528),(736,14942313105852063088706),(737,711649014735487006),(739,15052993570294320398402),(740,1080944184179867760),(741,2535600817311215543840439949131810),(742,12987070839973862924320),(743,10671538315),(746,2028466290842526529400892819693586),(747,12987070844371908952093),(749,3187027),(750,1062978719843836079),(751,702641815480746012),(753,10551816850933027127313),(755,576519582283071550),(757,1058469622188753101),(761,102816283877533),(763,102816082550923),(764,3514715),(765,4243165518150653894687),(766,139104396075228),(767,1116972981198831736),(769,12765561280206010277917),(770,136901748490410),(772,1053922586415644778),(774,125903880405126),(777,1288059732145463310),(778,1139544861915750605),(779,34154442066108386451365905),(780,1982691),(782,1917155),(784,579423642954255266904088756250),(786,3481963),(787,1058466873409265803),(788,102814606041212),(789,15906717905),(791,1630361895557636173),(792,3481969),(793,94905289007684416478355482),(794,102816082509967),(795,87421711663243),(796,10603716663),(797,117570471080877648846643206),(798,3449203),(799,128657558593683),(801,76473450479740094625972418),(802,4612122917624927993888),(804,139104328958133),(805,1026940026280878283),(806,12483715218),(807,8296213649545568013958171039219722),(808,14942407690241203339330),(812,990912328639144093),(814,136354476007629),(815,1693419988130209817),(816,96217939026059),(817,4722776355520679231519),(818,107212048482320),(819,70374650265622),(820,222109000089699),(825,648596970684858415),(841,684627416971264024),(842,1135030815786868892),(857,4612194984016132833342),(871,4722645723640808816657),(872,114852675792881974466011165),(880,8043618172539943247899),(886,1053944571010342955),(887,96218677174414),(889,80273610948662),(893,11585118278274758623261),(895,981864992377716826),(897,123157382692910),(899,9298140884736309698590),(902,12765709907790410276893),(906,4722848418613416312894),(908,299613226909222224783682666530),(910,138550546104444),(912,139103322202320),(914,8670987648018593210506),(915,1135030266030686301),(919,1558304301117038618),(923,576523981403176998),(947,576493191252230170),(984,871585959133831136442225270816),(995,183626025934922),(996,24025825315),(997,1026942225639678146),(998,3383655),(999,3246906197744044679182),(1000,1117015860474355808),(1001,1139543212648308937),(1002,3449209),(1003,1116994972370542650),(1004,8264979067335235330075),(1005,136349643120694),(1007,9150269687976908865625),(1008,1117015865373171770),(1009,91282533294896197566447630),(1010,1558308699163549722),(1011,576527280542253118),(1012,4722803382616404246560),(1013,4722803380417380991008),(1015,3481959),(1016,136354475475033),(1017,132501755600926),(1018,1139534415615557660),(1019,247725469443809294),(1020,66528037437502),(1021,3547423),(1022,1058448728514674830),(1023,166029947166762),(1024,8855419025868775497821),(1025,28723642430),(1026,38688983814345163366719502),(1027,576494840855281686),(1028,4612208498113751253054),(1029,131955691233424),(1030,15839617219),(1032,139100771745964),(1033,247615514018863101733507317766),(1034,8965991420966902775942),(1035,247615513981974117185715519494),(1036,14020088512500382261301),(1037,125356876226717),(1038,1135035763588563019),(1040,139103322112157),(1041,1053925882802741337),(1042,34760011924690156705234969),(1043,8412728728488691384474),(1044,1139543212648317130),(1045,247610677356250354299502420008),(1046,188024206614550),(1047,1053965468308422745),(1048,96217938927639),(1049,3514721),(1050,3481935),(1052,132506252411081),(1053,3514703),(1055,12483543103),(1056,196820702470242),(1057,9298240006267967209642),(1059,1540294300586934294),(1060,1134987379708313724),(1061,1008886590141939808),(1062,837749804301860922),(1063,12765628834750780629021),(1064,28186771518),(1065,9335079445721964413122),(1066,16980345005),(1067,3481903),(1068,131956428898385),(1069,6288294709540321106910483858055195),(1070,14765744323),(1071,2810167),(1072,2029313002488157388822),(1073,16980418780),(1074,76472860111866094232944834),(1075,3449175),(1076,2810143),(1077,132506252288153),(1079,132503232036894),(1080,75264044999728158022541457),(1081,1062978719844090065),(1082,70372435550222),(1085,136900741677086),(1086,136354474958902),(1087,9335065932722649645114),(1089,3416445),(1090,196820702470182),(1091,14315123807345938333762),(1093,2072805),(1094,87421510426771),(1095,102815008759955),(1096,986391133402873998),(1097,842260551895662682),(1098,136905037275306),(1099,10671472663),(1101,12507189738243388162054),(1102,1117021358032502889),(1103,111230030553349179210268702),(1104,3416411),(1105,34760011924706099892297750),(1106,136904902541418),(1107,516150),(1108,1026919682832433294),(1109,10671538191),(1110,16174710838),(1111,136355549806721),(1113,131947905556534),(1114,28790374422),(1115,1053929181941620766),(1117,1053965465825337440),(1118,4722645723640808783886),(1119,5866744739803985289270),(1120,837755296222011419),(1121,138554573168849),(1122,12080783414),(1123,4722888963654916128830),(1124,4722852930459380727850),(1125,15302287531),(1126,119852807610407),(1127,1080987066072694873),(1128,576527279736946750),(1129,12550840474),(1130,2028448957264014187361744988487686),(1133,9298275992726473170974),(1134,3416435),(1135,8265127720761850642528),(1136,986391134678106271),(1137,8892357587952868163778),(1138,196819561144367),(1139,576494840855281689),(1140,196819158491183),(1141,9298167939323516395550),(1142,14020088509751603503133),(1143,129207784136843),(1144,1058470167917576331),(1145,5313238788067662487578),(1146,1139543212648317098),(1147,133053457793194),(1148,8264979077780931534899),(1150,8412728727937257545882),(1151,990912328639324365),(1152,139104530301109),(1153,8633913992245169840270),(1155,3416427),(1156,15101296729),(1157,4722848401019082498074),(1158,123615100291544634567647238),(1159,8412728729037172129949),(1160,4722848401019082522671),(1162,4464621025928092827673),(1163,14698438810),(1164,10671538203),(1165,68917073707745065244672172),(1166,14020088508102268911676),(1167,12765561280205473407007),(1168,1657393389933256784),(1169,3449191),(1170,8412728729038447247554),(1171,1090000317541212365),(1172,76473598022165836770853021),(1173,1008893184392421391),(1174,9187505493132019597506),(1175,123709823754443),(1176,8892357587951122882713),(1177,986403780672577695),(1178,12987070831177367224352),(1179,131953543463056),(1180,75264524628598619060584605),(1181,87421510361227),(1182,15101264077),(1183,136354543018136),(1185,15101296841),(1186,139104060383445),(1187,9335174022963675136194),(1188,139104597319899),(1189,1288055334098952214),(1190,1053962723422060682),(1191,27808651527885493341773846),(1192,123709823754385),(1193,563016481593032766),(1194,4722803382616941117472),(1195,940873120095320660024565923891),(1196,139104530170037),(1197,84628054184646193696653329),(1198,67707889381477186628796509),(1200,120409074057375),(1201,9298240006267967611082),(1202,13356005721448725102666),(1203,79168461332495),(1204,1008893188151312417),(1205,27808651491856696322809878),(1206,12987016787981905428497),(1207,8412728726838417309849),(1209,12550750355),(1210,10551803340134145040406),(1211,711654513233231905),(1213,716156463526002742),(1215,120409073991837),(1216,1585329197751697440),(1217,87421443252359),(1218,9335079445720152088721),(1219,28455206974),(1220,22482518078),(1221,70373710741518),(1222,4722645723640808816662),(1224,4722645723640808783889),(1225,170427993702431),(1226,1657386792527921249),(1227,122408351372412926619615298),(1228,102266662387775),(1229,129205167055002),(1231,27918336062),(1232,4612122915973915475997),(1233,8929278094949205311692),(1234,16711975083),(1235,10670530583),(1236,247615513981974117185715691535),(1237,1396179110363324438),(1238,12080037904),(1239,102815008792718),(1240,1139544312227045589),(1241,1117024661064220801),(1242,981886976972283931),(1244,1630361895557619754),(1245,9150684072475383972018),(1246,125356406595726),(1247,9187564041576979857602),(1249,56522004712720199177199638),(1250,3514711),(1251,1053963273782313164),(1252,508960090381549630),(1254,576523980329648190),(1255,87421240958991),(1256,15101263953),(1257,170427993604127),(1258,183623810932753),(1259,1855549574514278488),(1260,74959156763271189135605788),(1261,8412728728487684751513),(1262,133603213615274),(1263,183624951783441),(1264,188024206614616),(1265,13651730146204790308914),(1266,1058470171877130378),(1267,136351522848888),(1268,123624987840961327449432082),(1269,11543978038),(1270,4722776342873476685846),(1271,711654512695975969),(1272,134706416214162),(1273,102266662387770),(1274,1950092726666346510),(1275,873796744135131270),(1276,114852675792886373519155245),(1277,102816082509963),(1281,13651113095329869160503),(1283,129204025663563),(1284,576494840318345254),(1285,1396179110363324454),(1288,12618662937384527839254),(1289,10201784459),(1290,916151800548492188690219401266),(1291,226507516420184),(1292,86871082655759),(1293,1657395039200673809),(1294,15235186860),(1295,576486592974413846),(1296,123151745146919),(1297,12323433926726932578318),(1298,1540279456575709215),(1299,8855274911783164182555),(1300,12987070831177165439005),(1301,1504264404458881038),(1303,125356406595719),(1304,8412589094907325833362),(1306,9298249016208954138736),(1307,96217938968711),(1308,96217938993287),(1309,94568604172318),(1310,120407194804371),(1311,3394610781114079592462),(1312,1294399),(1313,12765583798203610259485),(1314,98967590518814),(1315,111834493805470746535657522),(1319,120410617364555),(1320,124807120519338),(1321,12987084355170791555104),(1322,788217356300263559),(1323,12550840490),(1324,8264857502583775559738),(1325,10201063448),(1326,9298140900131283918875),(1327,98967590469656),(1328,123708816728212),(1329,102266325909520),(1330,788217355763310608),(1331,136904499888263),(1333,123157383315552),(1334,133053457580178),(1335,8634062602235907547242),(1336,128654941454442),(1337,9298172442927037055132),(1338,125356406571179),(1339,108208011494532038364373082),(1340,65892213129641477445771278),(1341,1008926170479853643),(1342,1425471),(1343,47153494062834282639663137),(1344,702645114417979425),(1346,129205704024239),(1347,10200801303),(1348,842260551895662620),(1349,72846193360510446021918877),(1350,94568268824592),(1351,13651108582381641228307),(1352,233104854622267),(1353,1288055334098952217),(1354,120407194837127),(1355,11437260581316103290899),(1356,1117027412326547608),(1357,563012083009437713),(1358,1657391190910009441),(1359,87421711753363),(1360,106665178554525),(1361,123315045737123898500644930),(1362,96217939001489),(1363,1914089222441812010),(1364,21269676413706892252499262635289862173),(1365,27717009467),(1366,508960090112901152),(1367,4612194984015730008106),(1368,8412728726287990104209),(1369,8412728714190879137937),(1370,117570471175457090184601610),(1373,9335079445721830146201),(1374,12765583798204147130397),(1375,8412728728487013326993),(1376,4722884429816101527578),(1377,16980345013),(1378,206716307144817),(1379,38689205305889983759122461),(1380,576523981403119663),(1382,1612483287808032806),(1384,9187505493131415617730),(1385,9187505493131415535773),(1386,132506252443793),(1387,15101198425),(1388,15100223569),(1389,15772237997),(1390,1666395091227074610),(1391,1585388572453380128),(1392,4722848421910810181674),(1393,4722884455655631470634),(1395,10551803340134145040398),(1396,9187505493132220842129),(1397,9335174022963675021457),(1398,123708548259985),(1399,120407194837142),(1400,1360121175480811537),(1401,106394622792077815088644128),(1402,22951780374),(1404,86865042857999),(1405,10604445719),(1406,15052993577442018426946),(1407,183624951537678),(1411,119852807479319),(1412,576493191587815435),(1413,1053944575104409658),(1414,98967590502428),(1415,131953476337776),(1416,13651108582384392953911),(1417,594245071879327059109264850984),(1418,9298212975316300472413),(1419,12765561280205473407005),(1420,37783396483988587696324670),(1421,15302295723),(1423,12323262789940018626607),(1424,1612355194635870255),(1425,837756396002205711),(1427,837748699420680207),(1429,1008893188419747873),(1430,119858848432218),(1431,8264852999535111446559),(1432,9150566947541339070491),(1433,871584746666182607667114770464),(1434,12323506025004981239822),(1435,98967590404112),(1436,1135030266232520905),(1437,871585959134209445407457288224),(1438,9298239962829606887517),(1439,12080783472),(1440,91281942809888468580556838),(1441,4612194978517702344766),(1442,8855139800492855271457),(1443,594258372572334214981888966718),(1444,76473450479738993033724076),(1446,66528037503038),(1447,1080950778497736734),(1448,6346369091270420471839),(1449,131957301559440),(1450,576522881690222609),(1451,1585329197751664672),(1452,837753100084912186),(1453,120407194738827),(1456,6862873421734660751393),(1457,9298240005718076661856),(1458,120409074057373),(1460,9150666048178987663504),(1461,623996742056098350711971184784),(1462,8043492068451037167649),(1463,1612355194770563179),(1464,8855148809893817745441),(1466,10551803339584254976022),(1467,8412728721890614984857),(1468,8412728727937257513105),(1470,8892357587952868016281),(1471,986395533261389980),(1473,183626025279502),(1474,1135030259722166361),(1475,76171182131347190468673708),(1477,1950117466483318798),(1478,1932103070188789786),(1479,1117015864971198553),(1480,1117024664016519257),(1482,139103926231197),(1483,4612122911575868964893),(1484,76171182131329593450250374),(1485,183626025934862),(1486,102815008694411),(1487,138554572636289),(1488,1139531116342124698),(1489,9150427321111833264248),(1490,121510666264714),(1491,104580717184511244448808986),(1492,1630366294208110634),(1493,125355869544583),(1494,1396198905330753591),(1495,112160656171146),(1496,62871669594184056575180936),(1497,777497073694557694128294322202),(1498,8855279415932480438384),(1499,87421376118918),(1501,129207784169611),(1502,4612231007314721243198),(1504,104581381609640741120475162),(1506,539785383180577664990590525462),(1507,188021991727135),(1508,4722803380416172728337),(1509,16173678608),(1510,68917073743779359821881503),(1511,123709555286161),(1512,70728027169676516144496746),(1513,70728027219216661935603818),(1515,79167991635984),(1516,5387097863744825712655),(1517,109412398870107955571154991),(1518,1080983763846643793),(1519,15235145881),(1522,1117024663614005338),(1525,1117024659587473438),(1526,128650578780214),(1527,1117024658647949328),(1530,1008902534402867233),(1531,4722911471756240207904),(1532,8965991420965225054342),(1533,896344759624742125226357907486),(1534,7158178969948368552070),(1535,131948911910951),(1536,1117024660661403792),(1538,810742501531058191),(1541,1360145915297849391),(1543,16173744174),(1544,132495312035855),(1548,43984156483601),(1549,28790308878),(1551,10551816850933027094545),(1553,1117024659453255708),(1555,1117024661466521658),(1557,1080943082922696719),(1559,91282164170820651630059558),(1560,139104865714328),(1562,576522878871281678),(1563,70374113394702),(1564,10551816859179364335638),(1565,67705675754164044549308466),(1566,86871284777103),(1567,702611573272993819),(1568,623989487689222133035544346654),(1569,623994323983093688965452513322),(1571,235851150409750),(1572,74962256262134682551304224),(1573,1008905832937685025),(1574,1080966171660525626),(1575,6774587281134563412350251209154632),(1576,826975986466621510296661524552),(1577,8276094666767776804783863443767328),(1578,8412728727937257791645),(1579,711652312599175198),(1580,9187505493130475708561),(1582,20771641895413477735140884063757590562),(1583,977349846737248318),(1584,1612355194635870249),(1585,623994321178661605931961794590),(1586,1053921484755820559),(1587,102266662412346),(1588,9298217484418922438798)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2575020 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc404e8211115d 0x98c48040538a7e 0x13d44d9408b849a 0xc404e82110416) (w 0x19244d941f58a7e 0xc404e82110416 0x82c1b442498a7e 0x14fc018809d0422)) (q (w 0x15c5c18b1284a3 0x4046405785da 0xcec0308bef00ae 0xbc0458209036a) (w 0x6bc2b5883502c6 0x25ac43085830672 0x10340668b75129e 0xaf41e5823d09b2))) (q (q (w 0x9240e183cf10a6 0x2fbc12c8151030a 0xffc6118113041e 0x2f940fa8c270a6e) (w 0x91402982511292 0x27410582111366 0x205a02bc53f0062 0x180c22381910872)) (q (w 0x2284491806304aa 0x17442e9856d0b62 0xb4406a830b0bb2 0x42158a3f05ae) (w 0x50c030820713ca 0x44c02b8beb015e 0x214c61182bd030a 0x14dc5f283cb07fe)))) (q (q (q (w 0x9240e182511292 0x2fbc1e784d9081a 0x26cc12c8151041e 0x7d461380530416) (w 0x14fc018809d0422 0x14e2d484f68003 0x42d4851507e5 0x251c0ff829280af)) (q (w 0x6b44de8a75090a 0x16a412d81c1143a 0x14fc018809d0002 0x27410580571116) (w 0xba000c53f0062 0x19c5c14057899a 0x73c16c847480c7 0x14fc0188c0e8117))) (q (q (w 0x2341058b9e811b 0x429f8031013a 0xc609b858e8003 0x2cdc0ed8a9b14e1) (w 0x11c38e8a1d161e 0x9144b08b6a811b 0x82c107808d04b6 0x40dc8a08811b)) (q (w 0x17c3a44151838a 0x1bc439d874f0e9a 0x246c1a8827502a2 0xc3c04a8bb70016) (w 0x9144b086950752 0x6ac11e893704b6 0x3cc046809d034e 0x269204ac001008e))))) (q (q (q (q (w 0x284c13a81e70606 0x1f410d415184be 0x18144d281f30c1a 0x5c40ba81350262) (w 0x25412f808d02a2 0x97a046c0f3028a 0x51404a80f30c0a 0x9c43b9804a82a3)) (q (w 0x97c0468151134a 0x2360798145012a 0x23405d8139122d 0x2560008666811b) (w 0x1a2a0a8c3211831 0x105c3c74163841e 0x8320e0c0010f6e 0x76a0e1c7af048a))) (q (q (w 0x77c30c88f709ea 0x79c1198a3083cf 0x266c05987af0386 0x70e0ef82750efe) (w 0x79e31a80851745 0x7d60f3820f1879 0x1ee03f807b0bfd 0x72c0bd8c550d91)) (q (w 0x1a2c374877f0f5e 0x1d34070899080ff 0x1ec345807f0002 0x11c0f386e903ea) (w 0xc8410887bc80f7 0x70c02380610382 0x255a03dc16300f6 0x15942d985870ca6)))) (q (q (q (w 0x4158407f8002 0x7065a88a4482c7 0x2a20e1c0011005 0x436740a983ee) (w 0x79e0008c368397 0x307a0fac89d0f65 0x7fe000831f0afa 0x134411381fd06e1)) (q (w 0x2f5a104c001052a 0xf8c4e4420d80d2 0x1d2435a874f0e82 0x92603b86d88437) (w 0xba119c233005d 0x1374017425189e6 0x9a640a802e84c7 0xba149c4d5005d))) (q (q (w 0x134c017429989ae 0x8ee25e823a8563 0x1062164c0010839 0x428742ed8002) (w 0xd1e1a4802e8607 0x12ca1a4c4db005d 0x4257434b8002 0xda6000852e869b)) (q (w 0x10521b8c0010835 0x429643998002 0xfce25e8504879f 0x8e220ac4cf005d) (w 0x425a4239897a 0x106600088bc882f 0x255220dc4bd0c31 0x4403441d8002)))))) (q (q (q (q (q (w 0x51e0a3802e888b 0xba23ac00111cd 0x13c401744919362 0x126e00086628927) (w 0x1f9a250c0010ac9 0x42a044a38002 0x12ae0008850894f 0x261a257c001133d)) (q (w 0x438a44b18002 0x12d600087668967 0x3fa261c0011319 0x12f44d140ff8002) (w 0x104e25e8412899b 0x2732267c4bd124d 0x455544d38002 0x12fe25f802e89ab))) (q (q (w 0xba26bc0010fd5 0x439b44d98a52 0x8d611a802e89b7 0x231a26ec4bd14d9) (w 0x450d44ef8002 0x13ce00087e889e3 0x16ca27bc4bd1469 0x44c544f98002)) (q (w 0x11ae000846a89ff 0x2b1a281c0011221 0x457145058002 0x144e0008a088a1f) (w 0x21d2285c0010a15 0x450f45158002 0x65600081948a2f 0x2b2228cc0010f61)))) (q (q (q (w 0x459945278002 0x14b60008ac08a53 0x2d52272c00109c9 0x453c452f8002) (w 0x39600080e48a6b 0x234229fc4bd1429 0x436845418002 0x15160008b468a87)) (q (w 0x27b227ec4bd09f9 0x42ce45478002 0x152e00085868a93 0xba2a6c0011789) (w 0x4080455397f2 0x46e25e811a8203 0x24a2adc4bd11ed 0x26ec01740938002))) (q (q (w 0x159e25e89f08acb 0xba268c00109a1 0x457040b18162 0x15b600088c88ad7) (w 0x179a2bec0011551 0x4529457f8002 0xae000802a8b07 0x227a051c0010145)) (q (w 0x12f41b345878002 0xa3e000828e86cf 0xba264c0010991 0x461a44b7896e) (w 0x164600089f88b1b 0xba2ccc00111e5 0xedc017459b92b2 0x16760008c56876f))))) (q (q (q (q (w 0x270a088c0010221 0x401a459f8002 0x16be0008c3a806b 0x314a2d9c0011009) (w 0x12f402845b58002 0x17160008c4080a3 0x2c222e8c4bd1421 0xdb401745d38002)) (q (w 0x17664ee802e86db 0x18822f0c0011215 0x411745e58002 0x17e000805e845f) (w 0x1432262c4bd0989 0x41b5450d8002 0x179e0008bc886d7 0x2fda04bc001012d))) (q (q (w 0x44c445e98002 0x31e00080c68bdb 0x9f2000c00102ad 0x24040174157897a) (w 0xbe1f3802e84fb 0x17921f3c55d0955 0x128432944bd8e4e 0xf645c681c28bcb)) (q (w 0x84427a45f1879a 0x17d6243836889eb 0xf64143846b04d9 0x89c222426d8226) (w 0x12c42168aa688d7 0x15b62b687468c07 0xb63ae802d0e71 0x18163af8aad0ead)))) (q (q (q (w 0x181e3a48aad0e81 0x1836361817d0dc5 0x128a30cc2270069 0x5a22b2c56509be) (w 0x2f2c3a4462180e6 0x18d608981008c47 0x19d2324c1871341 0x27aa32ac18512a2)) (q (w 0x196e33a8657842a 0x13ec4e3835f0999 0x1cfc1e5840d0cba 0x117a266c6b507a6) (w 0x1d0c255892317da 0x190a22fc507114e 0x187c22f43a18742 0x1cec3a183170b82))) (q (q (w 0x13341d083dd07c2 0xdf4164830f0e92 0x1d1439e83cb0d6a 0x18021d0c37d16ae) (w 0xe8645383a10942 0x260c51e8b5b0de5 0x1b4c34b83dd8cea 0xf860be81870312)) (q (w 0x1ad41e9873f0742 0xdf41f0841c8743 0x117e1d088a70d6a 0x1cfc31a81c70e71) (w 0x229c35a83a108be 0xdf4269873e8743 0xd7c209445f914e 0xd9c4a444138782))))))) (q (q (q (q (q (q (w 0x117c1f58745099b 0x104a1d0c3a10e82 0x1cf449683e9125e 0x2714423873f0e8a) (w 0x13ee1be88a70386 0x5f40c483dd0da5 0x1d0432489a10d2e 0xdf4423873f09f6)) (q (w 0x1d3c0e189c50d6a 0x86a1eec8a70742 0x26840c486750432 0x1d3c35a837d0e82) (w 0x1bcc042809c8437 0x12408381331766 0x1d140ba8171179a 0x158c1f484cf0e7a))) (q (q (w 0x24640804049894e 0x2bec024873f07b2 0x32c10d892d073e 0x1ad439e874507ba) (w 0x12645383a10e9e 0x1cf414380bb0e71 0x1244a9874c8437 0xdf445383a10e9e)) (q (w 0xe865208c5e8093 0x158443880330ce9 0xe7c54386970386 0x29041d0874d0736) (w 0x1b4c024873d0e8a 0x211c266873e8067 0x2a1c52081c3138a 0xffc369837d0e8a)))) (q (q (q (w 0xe8602480330e9e 0xc3c41d80d10e7d 0x70c55d874712ce 0x229c27189851042) (w 0x1b4c019874f0742 0xce024873d0e8a 0x52c15d82ff02a9 0x49c1f68943084e)) (q (w 0x1d1439e845f01a3 0x12aa019c0330092 0x1d320a5c84710ce 0x23143a4825b122a) (w 0x229c0c586750432 0x191c2af42ff8796 0x2bac10c87490942 0xffc35a81850cea))) (q (q (w 0x1d1434b82ff0e82 0x1d3217fc8a70e7a 0x1d24187825d0ff2 0x214c1fd886b16ee) (w 0x195c33a81890e82 0xbfc453873d0e8a 0x1d24193834e8743 0x9744f5874d042e)) (q (w 0x1d0417f83cb114e 0x196c1d086b507fe 0x2b0c46242ff85fe 0x24a429b43a185fe) (w 0x934081825e87bb 0x109429b8a610a3a 0x1a5c42a89ea88bf 0x62c22f8740899b))))) (q (q (q (q (w 0xe8433a82ff099a 0x1d040c584cc88bf 0x1cf43a2845f07ba 0xf761d0867505fe) (w 0xf7435a81850999 0xbfe17f83a10cea 0xe7c1d0cb4d0e99 0x238c1be86970e92)) (q (w 0x1cf43a2893d0caa 0xad635a82b5114e 0x1d040c389eb0d2d 0x62433a83dd842a) (w 0xad635a82b50e82 0x1ad222fc6010731 0x1cf43a28abf07ba 0x231411e805e87bb))) (q (q (w 0xd443a4830f0e9a 0x107c56a842715d2 0xf7434b81870e82 0x1cf43a2873b0de2) (w 0x1ad417f874f114e 0x1a5c4ed874087bb 0xf7433a81850312 0xad435a873d0e8a)) (q (w 0x1d041f08404856b 0xf7635a82b505fe 0x24f4019818d127d 0x17a1f0c65707ba) (w 0x10241a885b7061e 0x1d3c453873b0de2 0xf841ee82b505fe 0x231411e82190e92)))) (q (q (q (w 0x31741e7405f8e9a 0x215c32982030a86 0x23439c8a910942 0x1d3410d873b0de2) (w 0x229c17f874f0e92 0x2ebc166809900c2 0x2d6c15e8bcf065e 0x1cf43a2805f124a)) (q (w 0xf7435a82b50796 0x8641f086570d2e 0x231412d820f0e3e 0x22b43fc874880bf) (w 0x1d341878259114e 0x61434b808d84ba 0x86e35a805f0cea 0x86c214837d0129))) (q (q (w 0xf7445381750196 0xd462c687488437 0x1cf43a28b77055e 0x61434b825d114e) (w 0xad41ee805f0cea 0xabe10d80610d6a 0xeb453982171015 0xabc3e589eb05fe)) (q (w 0x61434b87450e7a 0xad41ee805f0cea 0x4443a442b58d6a 0x1d3415a873f00f2) (w 0xf74187806104ba 0x1d1439e82af0436 0x17c33a81850d2e 0x5ec32d405f8d6a)))))) (q (q (q (q (q (w 0x1b4c35a81790d2e 0x1fec253405f80be 0x27ac0fb81588437 0xff45bb415980be) (w 0x18dc021814e83ef 0x1d040c186d30246 0x17c0ac808d03ee 0x195c33a87450e7a)) (q (w 0xd9412e83a28087 0x2bbc0108b39020a 0x10c4bd86f302ea 0x1d040c186d3153e) (w 0x1d140ac808d03ee 0x19d402f82ff0e7a 0x2ef43a040218cae 0x22b43a6842510b2))) (q (q (w 0x195c453825d0206 0x5c401081490186 0x2bbc39f82ff0e9e 0x5c2021c05f12f6) (w 0x17c021812301fa 0x229c2c640218042 0x1d04498874912ce 0x19d401086d30306)) (q (w 0x1d1439e805f0cae 0xeaa021c25f0043 0xe6c1cb890f0152 0x17c39e87450086) (w 0x2c6c44a40438042 0x2361d581f90e8a 0x229c0468a9b0e8d 0x2ac433a82ff0e9e)))) (q (q (q (w 0x10c3a2873d00be 0x23449c8748811b 0x17c39e8745084a 0x10e010825f0086) (w 0x26b2046ca8b0849 0x1a5c02187410316 0x229c5a140438042 0x96c3f882ff0e9e)) (q (w 0x19d410c87490086 0x1d0401086970316 0x49c04885508153 0x244054873e8123) (w 0x60433a86d30496 0x1a5c02f87410316 0x2d32048c0430042 0x8643a480a98fb6))) (q (q (w 0x96c3a68021114e 0xb9c18640fd8086 0xa1403487190616 0x12ec39c848706d2) (w 0x194c41d84e71542 0x150425081c30946 0x246c41c837d0596 0xfe400f871f1802)) (q (w 0x19d402283cb121e 0x1d341258a6101fa 0x1d1439d86f104b6 0x8402f88a70e7a) (w 0x244021823d034e 0x23f202fc2ff0e9e 0x229c0544091824e 0x8643a4825b0e9a))))) (q (q (q (q (w 0x17c369817f0cea 0x8602180210d2e 0x84549820f0139 0x1d2445383a08087) (w 0x316455987db0666 0xee202fc7450e7a 0x34c409830d139e 0x1b4c19d83410196)) (q (w 0x1d0c0218375012a 0x20ec2b086970de2 0x229c0e185f9138a 0xaf41f6873f0fb6) (w 0x17c21383cb0752 0x1d1439e8ab318b2 0x8b408f84f88087 0x2fc2b785a30a9e))) (q (q (w 0x3ec07b84e90052 0x8439d86f10946 0xa60a284a10aee 0x6842b980bf01ed) (w 0xd040148281050a 0x52c4ad83770676 0x51401086f10e86 0x70c4e284a10aee)) (q (w 0x184162830c8053 0x20ec4e2817506ea 0x70c0658afb01a6 0x243c1e682bd012a) (w 0x1cf43a286f10e86 0x17e39f837d0d2e 0x843698a410f9d 0x16b445385ec8153)))) (q (q (q (w 0x7c369405f80be 0x17c03480670e3e 0x2a202fc0430cea 0x86c0b240a986fa) (w 0x2a60548696817f 0x2a2069cafb0831 0x1cf43a2805f01a2 0x1b4c068805e8153)) (q (w 0x1cf43a280a900ce 0xa202fc0430cea 0x1ce40ba80cb0fb6 0x19d44538061135e) (w 0xfb439f874d0086 0x1a5c21285690e9e 0xc3c45381e68053 0x1bca014c0290852))) (q (q (w 0x1c7c51c866102de 0xc2c054c06100d2 0xc3c0e180291076 0x10c33a88a70852) (w 0x1d24054858c8053 0x1d14014805f1262 0x10c33a88a70e7a 0x163202fc18d0053)) (q (w 0x7c3a4871f00d2 0x17c01984251272 0x10c45386750052 0x19d2014c73d0e8a) (w 0xa4369804300c6 0x229c2bd883b0e92 0xcc2b4874f0e92 0xcc39e8745011a)))))))) (q (q (q (q (q (q (q (w 0x14e424e896e80bf 0xffc2128b9504be 0x19d44988350811b 0x1d1439e86d312ce) (w 0x2a60218029114e 0x1b4c010896701a5 0x2a40218029114e 0x10e3f784b08053)) (q (w 0x1b52054c0690a29 0x16cc36940d19416 0x4a069c7390e7e 0x96400740f784b2) (w 0x212c0be85de81f7 0x212c0c1801681fb 0x4161c28b4c8207 0x28a08fc1b91415))) (q (q (w 0x4745fa809d0412 0xffc1fa87830eae 0x17ec35b414982b6 0x228c34e41598d76) (w 0xdf40ac81790d32 0xbfc0708977179e 0x5660ad81c7165e 0x1fd442981790d35)) (q (w 0x2cbc1f583cb02b2 0x5e4360415982b6 0x152a0acc1590d42 0x1a7434c833f023a) (w 0x71c57d81490302 0x5641fa82ff08f2 0x11120a4c3cb02b6 0x296c34e8101134e)))) (q (q (q (w 0x206c17f8699044e 0x1d520acc6910d42 0x5be222814b044e 0x29f41078b610ead) (w 0xe1c3ab41798006 0x129c2d8816f1356 0x71c17f80d502f2 0x5241ff83f502b2)) (q (w 0x284c5d841598796 0x52a0bcc08f0102 0x5e453e8101134e 0x15c41b182cd06fa) (w 0xfdc0ac83cb10a6 0x44c41241f787f6 0xf2c0e3887f0413 0xaa435c869b05fe))) (q (q (w 0x7de0ac888b03ee 0x71c53e80d502dd 0xd8c166837d02f2 0x1da434e88530ae2) (w 0xbfc0ac81f70f0e 0x5be1fd83eb07ee 0x19f435d81850d39 0x71c104867682f3)) (q (w 0x5e41e5818505fe 0x11d20fbc15907d6 0x71c35b8003044e 0x5bc17f81f70437) (w 0x18d434c41f782b2 0x7dc52d868f038e 0x5641e5816f02f2 0x82436a416f87d6))))) (q (q (q (q (w 0x1a4436d86ad038e 0x5241e583eb02de 0x86a0a4c2ff02b2 0x5be0ac82ff030e) (w 0x1d5c0bcc00308d5 0x5bc17f81c701aa 0x106c4f2416f8292 0x96c3f8854483ef)) (q (w 0x296c34f821914be 0x5241e5821502de 0x61435e416f82b2 0x616540867f0d3e) (w 0x5260ac814902de 0x56659b81891619 0x26120b7c17b0d05 0x3f436c42099116))) (q (q (w 0x3f60058011002a 0x19d210dc51f0c51 0xa45bc86b50c2e 0xc3a2873d0042) (w 0xcc44348164845b 0x24342ac85db00da 0x37c00185c7110e 0x17a41c7831101b2)) (q (w 0x1bc43a1874d10fa 0x10341d680210e76 0x8f600181c31066 0x8f42c1835506e9) (w 0x1034010874d10fa 0xc0e18833138a 0x1e211ec739031a 0x56c57d87450e7a)))) (q (q (q (w 0xa141168748850b 0x2bec39c823d0e82 0xc7c311422d82b6 0x8426b823d863a) (w 0xa16019874106fa 0xabe19e835d09dd 0xa1215ac2c1088d 0x2ac11d4285914e)) (q (w 0x2ae13b8153048e 0x181a11dc3cd1885 0x3544d542478042 0x14a2160c7410eae) (w 0x16943ce42cb8796 0xbfe53e809c859b 0xd4609981371099 0x13221aec3d90fc9))) (q (q (w 0xcfc29681010a4a 0x179448e4363844e 0x1e541c3809486cb 0x15fc3d143a18d42) (w 0x110c15b843f01de 0xf341d1c30f0f0e 0x20ac30143dd8852 0xd9424489650516)) (q (w 0xa2e21684af120e 0x1e8c14582110f4d 0x6e40da809d0bba 0x11142d8822104aa) (w 0x1b04235875b094e 0x110c21a843f07da 0xf2c0d481ab0e3a 0x1a8406a818d0742)))))) (q (q (q (q (q (w 0x10941d0428b84ba 0x97435080d50516 0xe863a283dd0517 0x6a40d580471331) (w 0x18d40e3875a87bb 0x1fd41e583eb0f0e 0x63415983a110c6 0x52c3c343a187ba)) (q (w 0xfde1f5886287c3 0xe7c35080d50129 0x1d141ee83a106fa 0xdf41d184288743) (w 0xe8e1d087af0946 0x2b142cf8b3f02dd 0x1d6c05d8a4501c2 0xe8c1f686c1050e))) (q (q (w 0x1c741d087af0ee6 0x1f543a281ab0352 0x275404e416f8956 0xfe610886830747) (w 0xc3c1a687a7167e 0x20d431881ab0852 0xe843d7837d0a12 0xe8a1fdc5230962)) (q (w 0x118c1088683061e 0xacc5a687a7167e 0x6ac1d087af0886 0x1c740b783fb0747) (w 0x12c441a81ab0352 0x12c441a83a282df 0x1c1463085ca8747 0xccc1fc43fb8ede)))) (q (q (q (w 0xfec3d38429061e 0xf3c1d1837d0712 0x220c41a816f06d2 0x12ac25784b11246) (w 0xf2c38e83a10f5e 0x5be3a281ab0352 0x1ebc228890913ad 0x5be0b784a10742)) (q (w 0x12ec1878c110615 0x20d434184430882 0x110425d83330962 0xf740b787a70886) (w 0x44c408875a82df 0x6ac25788a10e5e 0xf2c15987f50352 0xfdc1ee878710c6))) (q (q (w 0x10fc07787a302de 0x5bc1fb8443056e 0x5be244860281df 0xacc25d82190669) (w 0x3bc2218441056e 0x3bc5c78540856f 0x6a415b87a708a2 0x9740d4c7af0356)) (q (w 0xe1c14583e08357 0x6ac35083a501aa 0x222c0d4818d0e8a 0x3bc3ca82b90566) (w 0xfb432c40ef87ba 0x4fc1f6885c8353 0x3bc5bb8976827f 0xa2e45a81c28357))))) (q (q (q (q (w 0xeda159cb850f89 0x40c2e142b781de 0x1b540c086988573 0x1ad41e9896c866b) (w 0x1d043a486750e7e 0x3bc10a80fa8743 0x286405187e28747 0x20fc25385a1013a)) (q (w 0x129c10689f4874b 0x3bc15d420d8a26 0xede077864a8577 0x209a1eec0ef10a5) (w 0x3bc49643e181de 0xfe6077896e87ef 0x3a009c0ef0025 0x3bc004400f81de))) (q (q (w 0xfee07786428013 0x251a1fec0ef11c5 0x3bc518440581de 0x107e0778a2e8813) (w 0x26f221ac0ef14cd 0x3bc48d443f81de 0x110e0778abe8883 0x2aca23ac0ef15a5)) (q (w 0x3bc53a447981de 0x133607789248977 0x502271c0ef1151 0x3bc558414181de) (w 0x13be077858889cf 0x24c227dc0ef1035 0x3bc58d451d81de 0x149607788fc8a47)))) (q (q (q (w 0x2eaa1b3c0ef06cd 0x3bc62a452981de 0x15be0778c588a87 0x31a203cc0ef00f1) (w 0x3bc465457181de 0x2e607780b88ae7 0x2ba22bbc0ef1349 0x3bc4df458981de)) (q (w 0x168e0778b7c8b3f 0x2de22d2c0ef15d5 0x3bc04445ad81de 0x118607784608113) (w 0x24e22dbc0ef15a1 0x3bc04845c181de 0x236077808c8123 0x3ea07bc0ef01ed))) (q (q (w 0x168457840ef81de 0x27433f81cd094e 0xc3cb82110432 0x35412a40fb8eae) (w 0x179631f8a7a8b97 0x2140408a231096 0x70c41d80610106 0x17b63ab80030f2e)) (q (w 0x282c0178a9b0f3d 0x19fc5358903035e 0x12ac107820b0aba 0x1d5c07d80030f32) (w 0x1e0a2fdc7410f2e 0x6c40928139097a 0x1e620d8c107008e 0x3ec2fd84bd8bda))))))) (q (q (q (q (q (q (w 0x3ec25e41b18362 0x20ec2f28a22897b 0x11c10881c30f32 0x214040884b097a) (w 0x5cc3cb80610106 0x82c53541b18362 0x23e22f2c25b097b 0x13d63a0802f09ea)) (q (w 0x2d8c3ce83ef0f31 0x12842d7862d09ea 0x6c43a0863904b2 0x6c610884690bca) (w 0xfbe33f80671445 0xd4c052889b0689 0xdc03980950516 0xde2052c4190986))) (q (q (w 0x152c1dc82c501c6 0x17e44e28411062e 0x96452243458386 0x82c43d44118416) (w 0x13d60708af488d3 0x11322d7c2110e45 0x84439181b90086 0xa542d74043853e)) (q (w 0x27443b540438086 0xdd43e3830706fa 0x12ac2588867106a 0x1c8c14a829d0536) (w 0x1b5a14ac0430eee 0xa5427a8af51062 0xc0238750852b 0xa5433c40038386)))) (q (q (q (w 0x1ddc14d83070642 0xc4e2883b0086 0x10e03085508007 0x271a001c0030e75) (w 0x156403740478816 0xa560df87fc80df 0x2f7214dc5b113a5 0xa7620e84d707a6)) (q (w 0x235214fc46d0bf9 0xed41dd803705de 0xe241c0881309fe 0xde1e68003067e) (w 0xc341dd863b0bdd 0xe060018813072a 0x11321cac3cd07cd 0x19ba1f3c191032e))) (q (q (w 0xe14191446d93be 0xf342f486e88647 0x13fe1e681c289eb 0xf3425345af8ac2) (w 0x17961e684a0894f 0x1a1a26bc3cd09ad 0x5f40bd87990412 0x17b636286e516e2)) (q (w 0x282a2f7c20f10b1 0xe42a78555036a 0x17b42618ae701ba 0xa0c143827f0f7e) (w 0x13e426885610aba 0x5411381c30956 0x41c3d2870f0136 0x4ec3af81330dca))))) (q (q (q (q (w 0xc3a4812b0d8a 0x1cc037427f879a 0x16142c0886700da 0xeb4387809b01c2) (w 0x1d2409986e5020e 0x41c05f800304fe 0x1be1e681330dca 0x5ec3cc85ad0d0d)) (q (w 0x1b143728b7102fa 0x4cc00a806f017f 0xfb43cc406f8256 0x4ae37280bf0302) (w 0x5ee12c8215161d 0x1b94070812b0055 0x60c0ff412b879a 0x4ac352817b0d0e))) (q (q (w 0x1bc1e283cb002a 0x1e6437280e1068e 0x130a095c3cd1722 0x3841f680bf144e) (w 0x5409583cd0dca 0x2fe1a3806f078a 0xe2c04ac3cd0129 0x32c3de8a3d0d4a)) (q (w 0x63405f806f02e2 0x11ec25b40bf8e92 0x2fc00a800704d2 0x3403783470792) (w 0xd1c037800d129a 0x4ae1e68444817f 0x8e20bdc3cd172d 0x2c3a0ffc0bf048a)))) (q (q (q (w 0x344a6823104ca 0x9dc0ff806f016e 0x233c2f340b780de 0x1eca0ffc6a50f32) (w 0x11ac3af4239885a 0x1b9407080bf016e 0x9645874245879a 0x916122874884ff)) (q (w 0x1bc0b880cb0889 0x2dc3af8749044e 0x1be1e68245017e 0x12ac2ae8bff04a9) (w 0x79a05bc3cd0e92 0xc3c45580bf879a 0xf2c4008799084e 0x2234090806f01ce))) (q (q (w 0x10ac26f826283cf 0x1efc4748287079e 0xf340478209013a 0x162c0de8acc848b) (w 0xc2c18d8887058a 0xb4412286871156 0x17e43f783b90e5e 0x12c419d86531076)) (q (w 0x18d42a584a10386 0x1e2c3d2870f002a 0x2d4059810701ce 0x1bc0038bb50ebe) (w 0x1d2444681210d8a 0x2ce1e6800303ce 0x40205ac25d1721 0xd1422f4101879a)))))) (q (q (q (q (q (w 0x1c3c05a829d0942 0x1b14083878b0f4a 0x48403783cd0f32 0x2cc0f38749111a) (w 0x27417980b68167 0xf340598121154a 0x2d61e681fe813b 0x1ef405f830f08e9)) (q (w 0x5cc03080950716 0xbcc04e8687016a 0x48405986a5002a 0x10a418780be813b) (w 0x50c030809506fa 0x984059800d05e6 0xa7205ac06f013a 0x2d141e68799119e))) (q (q (w 0x27436280b50f32 0x154a04ec0b300de 0x1c46782f30296 0x1bc3c5800d002a) (w 0x2743af81310166 0x6e42e5400d879a 0x4c411a40b3879a 0x10a205ac09d0ebe)) (q (w 0x2d4423837d0b4e 0x32c0e1883b138a 0x1e2c0b9817100c2 0x2743af813100de) (w 0x252006c3cd001a 0xf34261409d86fa 0x2de1e68202816b 0x81205fc3cd0401)))) (q (q (q (w 0xf340b341c3879a 0x5961e6816482cf 0x9520b4c3cd02d1 0xf3412b41e7879a) (w 0x8061e6841883ff 0x254a101c3cd0839 0xf343224205879a 0x9161e6849a846b)) (q (w 0x272212ac3cd0945 0xf342554257879a 0xa761e684ae8507 0x12ca168c3cd0961) (w 0xc32842f3879a 0xd1600185568637 0x193a1a3c0030ab1 0x221a20cc3cd0006))) (q (q (w 0xc2e3441d8006 0x117e001854e888b 0x178a235c00313d1 0xc275447b879a) (w 0x128600185928937 0x134a233c00308cd 0xc48644a3879a 0x74600181d08957)) (q (w 0x1f3a0ddc0030375 0xf3435944af879a 0x12ce1e684da8963 0x265a25bc3cd09e5) (w 0xc55144c38006 0x136e1e68a9a89a7 0x2ad216dc00305b5 0xf340e544eb8006))))) (q (q (q (q (w 0x13ce1e6850e8397 0x126227cc3cd0a25 0x2d0224cc003079a 0xf345a6450f879a) (w 0x139600184e48a27 0x14ba2a7c3cd1011 0xf342a0452f879a 0x155e1e689a08a83)) (q (w 0x2ab22a2c3cd0a89 0xf343fc4559879a 0x152e1e6854a8b03 0x15322c5c3cd1631) (w 0xf3460f454d879a 0xd3e1e6834e8b27 0x2bf2084c0030211 0xf342b545a78006))) (q (q (w 0x15f6001857c8ad7 0x15fa2bdc3cd0af5 0xf34015457f879a 0x171e1e68c2e8057) (w 0x1322147c3cd051d 0xf342c644c9879a 0x93e1e6824e8b1b 0x16622e5c3cd1891)) (q (w 0xf3454b4599879a 0x16ce1e685b28bc7 0xcaa2dac0030b69 0xf34117432b879a) (w 0x17b61e68bbc845f 0x27622fdc3cd18c5 0xf341b545fd879a 0xf342f3436b8006)))) (q (q (q (w 0x25e1e680968bcf 0x58a062c3cd0189 0xf3403f4163879a 0xb1e1e682c680ff) (w 0x17a2161c3cd0585 0xf3410645e9879a 0x4161e68104841b 0x34a0b7c3cd02dd)) (q (w 0xf3407540d3879a 0xa2e1e6828a81d7 0x18120a5c3cd0295 0xf341b04605879a) (w 0x181e1e68c3886c3 0x18d230bc3cd0c41 0xf341b2461f879a 0x180e1e6860286cb))) (q (q (w 0x15b22b2c3cd0ac9 0xf34123456d879a 0xd8e1e68362848f 0x292157c3cd055d) (w 0x79a001c003079a 0x2d2052c4a70b62 0x56c37043cd820e 0x118602784608c43)) (q (w 0x167a311c04f10c9 0x5f42be45c18b82 0x18c614381948afb 0x1efa31ac51705fd) (w 0x117c20e46378ab2 0x7460f781d08c73 0x7be16a89b908de 0x169a31dc10702c5))))))))) (q (q (q (q (q (q (q (q (w 0x36c235864385de 0x13fc2608c468c8b 0x95606a82550256 0x1e3a260c9c509fd) (w 0x16bc30346498a8e 0xc7c10c866a8b5f 0x1a9427f88330732 0x1aac34e83d104ae)) (q (w 0x85c12c81c08c97 0x2cda0e0c40d12d2 0x11f2327c2590416 0x38405a447d943a) (w 0x148c12c869a8ca3 0x195e0dc84f88cab 0x19660e286f305fe 0x1cf232dc1c50cad))) (q (q (w 0x7a232ec11d09a2 0x89432a41bf837e 0x2714379818d0efe 0x1bfc416819b09fe) (w 0x18444b84ff138a 0x19ec10786588cab 0x1954331c5c300ce 0x83c33d46558336)) (q (w 0x198e331819a8ccf 0x98a09fc13f122d 0x6fc268880d0a62 0x102c25a821d0de6) (w 0x245c42e8107024e 0xaac156819f038a 0x198c499884d00c2 0x196432a82a10546)))) (q (q (q (w 0x21220dfc40d0336 0x1db42ef804f0c62 0x245c0df8107024e 0x19543318933109a) (w 0x66c15082a3038a 0x65414385de837f 0x245c0cac107024e 0x21340e2804f1092)) (q (w 0x66c15082a31266 0x98c12885228a63 0x12d410e86f309a2 0x217408381270816) (w 0x24cc4268531122e 0xab4151819f038a 0x9460cd82ab0542 0x94442e83f516fd))) (q (q (w 0x162c304440b8336 0x15dc2e489630efe 0xf2c0b281030432 0x212448b885d020e) (w 0x67c27f85610816 0x212c2e181bf0542 0x40e0cd8251027e 0xa8c48b812f008d)) (q (w 0x103454282ab055a 0xc4424c85a6808f 0x177c07e83710406 0x11c42e83cb07ea) (w 0x6fc2dd818f081a 0x20cc2b082510b86 0x66c32c810309fe 0x5941078272808f))))) (q (q (q (q (w 0x1db40d48917020e 0xa8c27f8561008e 0x40c12885c3037e 0x13fa023c19b0cb2) (w 0x40e16a80fd9836 0x66c5428609037e 0x6a602386ff0cb2 0xc5c060c0e30181)) (q (w 0xe1405082e705ae 0x1bcc3bf80fd0616 0x20ec2dd818f031a 0x1bfc0df84ff138a) (w 0x170a0c7c19b008e 0x2a9402e42518cba 0x2a7202ec40302aa 0x20a440685c9090e))) (q (q (w 0x177c2bb877f00ba 0x1bcc26881070226 0xaac15082ad033e 0x75c2f2862d081a) (w 0xb443128ba90eea 0x6a4426818f04a2 0x66c02386ff0cb2 0x2b0c291405d838a)) (q (w 0x81c0a1415587fe 0x63e32c80470352 0x1344083820702e5 0x140413141d7838a) (w 0x63c0aa81d7031a 0xab4151819f0c9a 0x1db40d486f3109a 0x1760cd865900ba)))) (q (q (q (w 0x170c08e80e102d1 0x6a442686f300ba 0x11c37f84ff0ac2 0x894352405d837e) (w 0x63e1f5859a82ab 0x12da0b6c16d0e91 0x20ec188830905d2 0xec418341a989fe)) (q (w 0x3360668516837f 0x81e35481810dd1 0x1e62128c21510f5 0x1d5c3cb80fb0726) (w 0xab649580a284e7 0xba63ff85ab03cd 0x1b12052c1b90149 0xbfa1c9c6cb0bfa))) (q (q (w 0x5f453543b1841e 0x100e10a8b0d148a 0x1e64372817d0d89 0x85c0e08a6a82fb) (w 0x2400782b88383 0x102e26181a08573 0x1e5c3ab8b8b094d 0x12d6466850e8933)) (q (w 0xbfa280c05d13c9 0x12740a342138426 0x108654a8420828f 0x143e0b880e717a5) (w 0x143c09181210c11 0x2f44078450f9306 0x85453840f1804a 0x95c3d9453184b2)))))) (q (q (q (q (q (w 0x5c4053814e84af 0x1a8c0c086e30242 0x3c40b940a78a62 0x9f458a40f182e2) (w 0xc3c3158a710732 0x5d204cc099042a 0x182403e80990046 0x13fc41980f10246)) (q (w 0x29c21087890296 0x1d1c06a81810dc6 0x14c4351840d105e 0x87412a85648047) (w 0x354452812b0f6e 0xce4011805b0e8e 0x20bc27f89c5092a 0x1d1c20685310d46))) (q (q (w 0x16e274840a8047 0x1ee41058b530a79 0x11741cc83cb00b6 0x137c3d9832708b6) (w 0xc0c2a081eb042e 0x9643db8a71070a 0x1a8c419864704ba 0x1a140c584ff0bca)) (q (w 0x8e3d0870b0046 0x29bc3c483d304ad 0x62434281870d46 0x86401186c30c1a) (w 0x8c36181890d0a 0xe1412e87b680b7 0x61c351805b0133 0x12dc011c0230d86)))) (q (q (q (w 0x182202dc78907a6 0x29e4c1888f173a 0xbfc40980e306d5 0x39c0ba808f00c2) (w 0xd4c1d186090136 0x13fc2fc8a43157a 0x1e84385805b057e 0x29c3ae89830e8e)) (q (w 0x143c3618a6f0f12 0x143c36183d30406 0x16e0118a6f0f12 0x23e12c821714e1) (w 0x9743d985970f6d 0x18b404787b3064e 0x16e02d86850bca 0x1d1c07085470f11))) (q (q (w 0x26e02d86e30046 0x8443d9831d096d 0x26c3ae81c7162a 0x384011851705fe) (w 0x26e02d86e30e8e 0x1b8c07080230169 0x1d72053c74700b6 0x1b8c3a380e102f2)) (q (w 0x13842df40f180b6 0x1ee4011825d0f6e 0x1b0a090c0f1038e 0x4841e583e30156) (w 0x71c3dc80a7020e 0x82c53840a781e2 0x54c06186350157 0x1b8c3a380e10046))))) (q (q (q (q (w 0xf2c1f186c300b6 0x38401186348187 0x8c1e680c281e3 0x16c371874701c2) (w 0x1b8c07887468187 0x29c2cd80ab00b6 0x29e1e580c30f72 0x1fec2c281070055)) (q (w 0x8c176809b0c16 0x1b8c3a380e1014e 0x208c02dc09900b6 0x26e06a80948133) (w 0x26402d86a30e8e 0x26600e84b280b7 0xf601e803f0ad5 0x11aa053c22703fd))) (q (q (w 0x82c17f40ab81b2 0x3c60ea82fe8187 0x33e1c580cf0c91 0x6e447482fb03fd) (w 0x48e251873e8243 0x1af20a5c2070f39 0x266c17f414f87ea 0x1cfc61f80b482a7)) (q (w 0xa4415a418b8052 0x1b6a0eac2c5068e 0x176c20e41eb8946 0xbbc1ed83170662) (w 0x80c26b8867106a 0x48a103c28305a2 0xfc07e41238136 0xdd414b806d02ca)))) (q (q (q (w 0x219c41a82ef062e 0x80c26b80df0ff6 0x254253828305a2 0x9f63ec878284af) (w 0x29a148c5930ced 0xbbc25040a781c2 0x2bfa15ac981063a 0x313a162c67512ce)) (q (w 0x260418e837f0706 0x1d7c3ac86050f8e 0xa8402e848485db 0x4f413c42fb802a) (w 0x26020eec5ff03ba 0x291a181c0ab0c86 0x5b614e88dd02da 0x70a18bc4530889))) (q (q (w 0x1ad20e1c1930322 0x21f412343538052 0xae600982b88733 0x181a1d1c2970515) (w 0x1c9c10143cd8c42 0x1edc18e857e87a7 0xdd21edc78f0f7a 0x1e3c3de831d018e)) (q (w 0x8b6070822c818f 0x2541c287170005 0x2ae05585a687c7 0x18421f1c0e107c5) (w 0x1eb2205c42f068e 0x15f439f440d8a16 0x1d0c37887390d6a 0x17c35a441d8e82))))))) (q (q (q (q (q (q (w 0xc441ef83708843 0x74c1a2859486e3 0x12ac1b885a683a7 0x179405a80730c02) (w 0x2bca1efc201012a 0x169c2da445b8b06 0x10e421d899488d7 0x11141c685b48877)) (q (w 0x59a222c371071e 0x99c0ff416781ba 0xfac1b3853683ff 0x104c09682e286cf) (w 0xfb421384250a4a 0x7242468470825b 0xbc4245834c85c7 0xc740df898085e3))) (q (q (w 0xd360708002837f 0x94e1298ba10d79 0xbfa0a7c3eb029d 0x38439c44719646) (w 0xc6e18d86688917 0x3d441680df006d 0x17e44e2883b0946 0x281c1b4403789fe)) (q (w 0xe2440b43698772 0x57c039806d012a 0x17521ddc3bb01fa 0xebc1ba828b0712) (w 0x3d41eb83d50776 0xebe27f85f9138a 0x1cbc16a82ef0775 0x205c00e888487ab)))) (q (q (q (w 0x5a61b9838902d2 0xdce07e83b306f5 0x57c06f81d50615 0xf9c1ea809505ae) (w 0x248c27f85f91076 0x5a40afc3410506 0x1794316842305ae 0x248c22887c90ac2)) (q (w 0x17e41dc854b0506 0xac416e416989fe 0x57c1dd41d58c2a 0xe1401b800106ea) (w 0x17e44e285e50c02 0x7542f5400189fe 0x29c42bf8b2c82bf 0x1ce039816683ab))) (q (q (w 0x59e626857f0eb9 0x11aa158c963078d 0xf7c1b880df0956 0xb7638787a50f7e) (w 0x7ce47a81f31691 0x156212bc5a704ad 0x1d7c62680030606 0x20ec2f286010eb2)) (q (w 0xa0c49183e709fe 0x1c2c557871a8607 0x2aa1a0c193032e 0x91c45983df06e2) (w 0x1d0c39c86f10e9e 0x13fc41d85e50c02 0x1d3c5e783dc8157 0x5e21bdc967084a))))) (q (q (q (q (w 0x2f3c266438981c2 0x2b9c4b383b3884a 0x1ad408681628773 0x2f721ddc7390052) (w 0xbfa164c2c9126a 0xec44b343d58362 0x26d439f85b302c6 0xc7c5e543d78e72)) (q (w 0x11ae53182fe87bf 0x259a24ac64f0cd5 0x13843c744a1841e 0xae2255c4c70f22) (w 0xae61058259041e 0x1322259c3890041 0xe6c26644e989be 0xcda285c3b30b12))) (q (q (w 0x319a19bc4271286 0x5fe0bf869904b2 0x27ca011c0230f2d 0x1d3a287c21504b2) (w 0x1d1c3a486ed155e 0x16c3cb453197da 0x18640dc885a80b7 0x734298853d844e)) (q (w 0x129c2d082830aba 0x15961fa85388a63 0x180c57384870d6a 0x14f40e6815b15f2) (w 0x157427f8561039a 0x14c425385a10506 0xd142dc453d80b6 0x1ac04f8223051a)))) (q (q (q (w 0x9bc2f081f100e2 0x34c30181450a8e 0x1bc420e873f136a 0x129c2b181cd02b6) (w 0x233442d406b8966 0x1ac113861904de 0x14c428f84b30a7a 0x129c2ae85a10ac6)) (q (w 0x1ae02d81cd0506 0x1c6082818d0e99 0xbfc03587410e92 0x1684605805a80d7) (w 0x9be17f809f894e 0xfd42b28473078d 0x1ae137806a851b 0x129c137c5a11815))) (q (q (w 0x1ac05581b0868b 0x1076250806a8157 0x13240c6887d080d 0xce413384df0cea) (w 0x2e841468537041e 0x41c08686b507ea 0xa7448385e50c02 0xf2c2d3820284cf)) (q (w 0xbac01d8539068e 0xee30184f3090e 0xcf4121884109d9 0x90e13584cb098e) (w 0x155422a82f104ad 0xd1c32082430446 0xec0e781c908be 0x248c2f2862d01b2)))))) (q (q (q (q (q (w 0x129c2b182830c7a 0x6c28f829d120e 0x2d427f856102ca 0x1c4378874317da) (w 0x6c402d80ab04ce 0x34a01dc74900d6 0xee01d815b083a 0x38408e83410005)) (q (w 0x1ac0d8838905ba 0x1c601d85e50c02 0x2ae1a384d31301 0x13fc2b080710b09) (w 0x82c25240718076 0xfd42b283c705f2 0xce456f83c481a7 0x1804113842d0996))) (q (q (w 0x726141863d0bca 0x1aba0e7c11d0005 0x73a121c193051a 0x43412181c901c2) (w 0x72614e8907020e 0x56c0e480d3144d 0x10b40c640d3820e 0x2b141f2878f0c5e)) (q (w 0x14e426f8487064a 0x101c1e583590a6e 0xc54107867d12da 0x1804086811d01a6) (w 0x241c2f286470c5a 0x1c42c2851f053a 0x16c01d84ff0ac2 0x297a01dc06b0362)))) (q (q (q (w 0x1c612e825b0416 0x1c4069c2b90295 0x52e0c0815b020a 0x52c352820b04fd) (w 0x1ac01d81b10302 0x14dc19c84e88077 0x13fc41d87c680d7 0x106c08382b1059e)) (q (w 0x135430082dd0076 0xe0c00e80aa8297 0x2c1c04a8613014e 0xc5452e86fd0f0a) (w 0x45408c811d0296 0x13fc2b084d50c02 0xac200ec2830aba 0x743a489b5095a))) (q (q (w 0xec20d84ff1076 0x6341f1401d820e 0xe6400e811d014f 0xc2200ec01d031a) (w 0x19d4167832712ce 0x1ad41fa820f078e 0x43408383890e92 0x45600e84ff1076)) (q (w 0x25b41e58ac31659 0x45418a820f0cfa 0x1794300811d0416 0x29c1cc401d803a) (w 0x7608e801d031a 0xac4167820f07dd 0x94a053c799020e 0x89c053814f00d6))))) (q (q (q (q (w 0x4343a081070836 0x9f41a684ff1076 0xec00e87410e02 0x7b40e9401d823a) (w 0x134406b81930072 0x1d22035c01b0a5a 0x59403586f1056a 0x18042b0883b138a)) (q (w 0x119426a84ff016a 0xeb400e803b03f6 0x29c11680b4814f 0x19443a040a7803a) (w 0xf5a053c01d014e 0x13fc2b0816500d6 0xec23281fb016a 0x194201dc0a7003a))) (q (q (w 0x4143a6406b803a 0xec0c6806b0e92 0xec07087408077 0x282a00ec01d016a) (w 0x38428b403b919a 0x29e0cb840a80d7 0x74035c06b05fd 0x2be40268980822b)) (q (w 0xbfc0ad8107136a 0x13fc300883b02c6 0x1363a482ff09aa 0x52e4da822d0a2d) (w 0x45400e804d0e81 0x1365c88094803b 0x2714050815b01a5 0x63401080e109fe)))) (q (q (q (w 0x1522069c01d0966 0x57408ac1b903fe 0xbfc010814f81c2 0x34c0cbc2830aba) (w 0x3842d741c9803a 0x34c17f81c9039f 0x19fa069c01d0042 0x13fc41d8063041e)) (q (w 0xbfc0a782ac8393 0x1e64141855d0392 0x84070815b01a6 0x34e108801d803a) (w 0x72611182810a05 0x95a0e9c0d300d5 0x46457c81a90832 0x1584378874302b6))) (q (q (w 0xbfc0b182ff09fe 0x4640a582fe8233 0xbfc0b180d303a6 0x24ac28a40d381a6) (w 0x1d040ad821105fe 0x65a069c01d01a6 0x466069801d0422 0xbfc08c81cf0041)) (q (w 0x76069801d0422 0x34e253826f05fd 0x20ec3ab8c4d0615 0x74208cc16109fe) (w 0x132c2b5846f0452 0xf141e38339059e 0x59c4c087550796 0x179430087570e72)))))))) (q (q (q (q (q (q (q (w 0xa7448382830c7a 0x80404c8b0b0ebe 0xf408c801d0eba 0x7ec00e875d1616) (w 0x6fc181403d820e 0x13fc41d85e50c02 0x743ab803d0ebe 0x4660e58a62807b)) (q (w 0x122a01ec01d007a 0xbfc0dc81e7003a 0xa0c2ae8739007a 0x143c19a403d803a) (w 0xf40c1867702b6 0xbfa01ec01d0eae 0x2c8c28a414b8422 0x52c00e873902b6))) (q (q (w 0x6e40f3403d807a 0x29605282fe82cf 0x5920cbc1610a29 0x15840ad81971646) (w 0x72e00e873909fe 0xd6401f834705b5 0x260451581a9037e 0x1bd43ac81610c0a)) (q (w 0x1d7c01e84650eae 0x13fc41d85e50c02 0x7439c80d701ba 0x72c17f801d0232) (w 0x59401f8a2a807b 0x164c235403f80da 0xf41008b2301bb 0x7427f856102b6)))) (q (q (q (w 0x2e6c59183b0807b 0x20ec01e81830cee 0x1d5c0ad875f09fe 0x58a01ec211003a) (w 0x1ce401e82ff032e 0xf42384119803a 0x740ad81190402 0xae407080a4807b)) (q (w 0x1ce40ad803d066a 0x59a00ec01d0eae 0x145c06e403d8b62 0x29627f85610916) (w 0x2cc434e80cf0a25 0x33e05a8547062a 0xcc02f83b90d69 0x740ad813f01c2))) (q (q (w 0x3fc1bd40dd814a 0x17c39f86b50a6a 0x374070873d0066 0x194c2b085f90ac6) (w 0x7426a84ff094e 0x29c4204033814a 0x634491806d0e9a 0x37c06c82830b66)) (q (w 0x8b407087490e7e 0xce05284650066 0x2d408681790841 0x1abc001405f803a) (w 0x41c086852500db 0x7409f83ad016a 0x17a06cc05f02b6 0xa02fc0a50066))))) (q (q (q (q (w 0x36402f85470dfa 0x98a019c0a50066 0x166c046405f88ee 0x3340a5408d87fe) (w 0x4fc03c87390d32 0x296019815b003a 0x29406c8079150d 0x56c00e8033027e)) (q (w 0x3362c98a62814b 0x366005801105f5 0x129c070803d0295 0x8642cc403d8066) (w 0xf405289b50066 0xf615280d88067 0x18c1be83b30ced 0x38400e875f012a))) (q (q (w 0x18e27f883b0042 0x16c401080e11356 0x1d52052c033094e 0x2944d580d9905a) (w 0x13fc25389c50b62 0x296019802101c2 0x29400e80b907e5 0x37626080d8814b)) (q (w 0x8407080a50966 0xa9c54640a58066 0x10941f6897704b2 0xfb44bb40df82b6) (w 0xce42f5833707f2 0x83c06f837d06ee 0x38400e815b0416 0xcc27f89c50042)))) (q (q (q (w 0x7404e83b28233 0x28a09fc02101c2 0x56c09f8a19029e 0x16c4031802101c2) (w 0x46417f4063894e 0x149208cc03300c6 0x25dc051813f820e 0x84417f82191432)) (q (w 0x740ad811900f2 0x466019802101c2 0x210a0b0c17f0ced 0x59e5ef82590976) (w 0x19c19d86811025 0x28c30b854b123e 0x3d41f382bd0796 0x2db45b48337023a))) (q (q (w 0x1584070815b127e 0x248c27f85f9138a 0x2340b340f58506 0x96421f417f831a) (w 0x5fc31080a300c2 0x634107816101ea 0x84070801d0416 0x29608c80a50066)) (q (w 0x276070809d09cd 0x46401080e10799 0x5fe01984ff0ac2 0x286405183731669) (w 0x740ad817f013a 0x20ec08c802101c2 0x5fe01984ff138a 0x2960bf80a505fd)))))) (q (q (q (q (q (w 0x53c3aa417f8422 0x28c4e285b106e6 0xbfc50c84ff094e 0x464052821902fe) (w 0xcc01080e102b6 0x54433b4033807a 0x1ce407080cc814b 0x2d2066c4ff0ac2)) (q (w 0x7401480e1027e 0x25d40bc806c8233 0x13fc2b083ad01c2 0x2b9a036c119019a) (w 0x46403686b50942 0x1b627f8561019a 0xce410788ff066d 0x1094213837d144a))) (q (q (w 0x37a066c4ff138a 0x83c4bb83f90416 0x8406683e907da 0x1b600e815b00da) (w 0xbfc00e83bb00d6 0x1b417f806300da 0xbd4200837480c7 0x1094213833706fa)) (q (w 0xff4096808880d7 0x7403183ed1286 0x23040b2406d8066 0xbfc28b8a1901c2) (w 0x18c0ad82190422 0x22603684ff0ac2 0x1b4044821912ed 0x740ad806300f2)))) (q (q (q (w 0x1d7c289876280c7 0x2bec1be80cf00db 0x56c23c856f09ce 0xa2044c01d00c6) (w 0xa42066c01d01c2 0x18c04480cd0a9a 0xa2044c4ff0ac2 0xbfa04ec01d013a)) (q (w 0x3363af8161014a 0x9645878c050b19 0x33e079820b092a 0xbfc1d28a190229) (w 0x37e25385b102b6 0x33c07a83890319 0x38404e80cd01be 0x740ad80290112))) (q (q (w 0x1942044c03300c6 0x27603180890c42 0x17c43a7820915f5 0x1d1c39f86b50316) (w 0xcc00e815b013a 0x33603180890c42 0x33404e824f0e7d 0x27604480630066)) (q (w 0x13fc2b083cd0761 0x84031808901c2 0x82c60240cd813a 0x3344bb83a504b2) (w 0x27401080e10146 0xcc0ad80890c42 0x1534593403380c6 0x5741b940898402))))) (q (q (q (q (w 0x33650c814a813b 0x2245b6809d0146 0x38410c84ff138a 0x740ad80290a3a) (w 0xca044c03300c6 0x18842cc409d8432 0x27604e80630112 0x38405182190199)) (q (w 0xcc0ad809d0042 0xce03180890c42 0x1da435c83ed0785 0xa8c083811d021a) (w 0x199c17f40638542 0x28c044c60700ce 0x13fc2b0806301c2 0x7401987530e7a))) (q (q (w 0xce1e584b6803b 0x18640838bad02e1 0x2760e684f880c7 0x13f2066ca3d0bfd) (w 0x28ea067c5a90422 0x12dc1e588550b02 0x10441c3869081bf 0x47c17f40f5803a)) (q (w 0x129c2d886d501ea 0x1b743728559003a 0x20ec17640f5803a 0x3142086c4ff1066) (w 0xdfc18e89810876 0x28e435241158706 0x454037c06f0b92 0x135a08cc3ad070e)))) (q (q (q (w 0x119416f81190bde 0x13fc419883b0836 0xbfa08cc5e50c5a 0x43450581190372) (w 0xeb423284a70b62 0x28dc46f410d81ea 0xbfc09580cb02e2 0x129c2d88a0b1442)) (q (w 0x3d40868757044e 0x4362bb83f281eb 0xca08cc11f1099 0xce5ad862710b2) (w 0x236c32f87f30d21 0x47626a86470dd2 0x84410c846d05fd 0x7436e84ff1076))) (q (q (w 0x4b609b88f08257 0x2d644ef89830ced 0x16c427f883b023e 0x8641474137894e) (w 0x3f209bca95026e 0x464099817300c2 0xb3c25385b1026e 0x33c10882ff089e)) (q (w 0x33e20d812b025a 0x16c45058a210295 0x3d40678757094e 0x2d3c06f85c4819f) (w 0x37e00e86dd0dca 0x3d629181a703c9 0x46607a8bbb03ed 0x43620d810d13c9))))))) (q (q (q (q (w 0x129c2d8803b0ea9 0x106c5dd810c8077 0x19ba06fc0cf01be 0x171408e831f04a2) (w 0x46208ec01d0daa 0xa7c08e841b0422 0x269c14541198836 0x1e0c3cf833f06c6)) (q (w 0xa7c08c86dd0eae 0x106c00e80cf01be 0x37e5a785e8819f 0x3363f883850199) (w 0x4660b880cb0055 0x2a5408ec2190a31 0x2d3c47584b68257 0xe141648636826f))) (q (q (w 0x12aa09fc45b059a 0x27920a7c2271622 0x26414b415b9776 0x18bc2658b9b0706) (w 0x15644c088b70116 0x1b3436a86e5044e 0x13fc419883b0dbe 0xa7448382830c7a)) (q (w 0xb6404c83a282bb 0x26041c1864505de 0x181462687c71736 0x20cc41d87590ebe) (w 0xa0c49183e709fe 0x260432289aa8133 0x20ec2ac831d0876 0x129c2d884ff1066)))) (q (w 0x1ba0b0c5e50c5a 0x5840b6816b0062 0xf9c04c806305fe 0x271402d801d02ba) (w 0x248c25385b109fe 0x4cc0cf0506 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,299611716231630588814611963930),(1,4206262991466086522902),(4,12081004679),(6,131952066846832),(7,12081004683),(9,12081004691),(11,657604719695413264),(14,1523743),(15,11745353782),(16,442401),(17,128657893703713),(19,1058448728514551943),(20,15100780598),(21,8080367511959618453526),(22,108207494769468566795665455),(23,1139542662825025650),(24,120408268595339),(25,594282251514012612176370212896),(26,481917599077490714),(27,4464630034776547672095),(29,8043618148896014262319),(30,1925315),(31,100955857984391784306040843),(33,120407194837007),(34,8117486221324723585168),(35,986382336437338246),(36,119307481538614),(37,106665178554522),(38,1117024664016519190),(39,139103322202307),(40,8302030238648714027038),(41,139104932937909),(42,8670987639222432776239),(43,16443531378),(44,684626311351828495),(45,15705309290),(46,94018043199622),(47,73753219811644692762083442),(49,93697617602721985656709167),(50,1080987620124197008),(53,12618653934037726093456),(54,1117024661466185786),(55,72543629638999390492164120),(56,16711540760),(57,1288059732145463303),(60,1085491219952844953),(61,1116995523670302840),(63,37783175028475312430604314),(68,10552415829133376012303),(69,1630361895557357579),(70,9335169517712699531378),(71,132506855874666),(72,1013430325702025373),(73,1360215742808973326),(74,720918),(75,409868250168680467),(76,72543814155955531481014304),(77,5906030617),(78,58827831894054),(79,1053965462066880559),(80,188024609316886),(81,247715023680618510),(82,6862837375892594286639),(83,4206335084793312657414),(84,3691372561),(85,479138344104275398406549013151618129018886),(87,129204361617547),(88,1053962719663906930),(89,170427993677849),(90,17594266632214),(91,166029410222094),(92,1121528813467689154),(93,120409543893151),(94,1013431425616298014),(95,166029410254862),(96,56826525286097205055880267041471651850),(97,1417262),(98,563012082338103325),(99,7140255032426715793203324869419096),(100,63173790476715710720688274),(102,614085967411837088084580376665),(103,8670978623222319603744),(104,93698613920561147727364126),(105,95664692748343),(108,12618554833398399451158),(110,981886981066145814),(111,8855148790648672616478),(114,871585959134110364018242494496),(117,4612231017210392829981),(119,11543978123),(120,102815948431406),(122,102266259726495),(123,11543978131),(124,1693422187489157145),(125,1085496168090648672),(126,606222),(127,940939013525403965817992208413),(128,63228093358106),(129,7181393934),(130,8121098337),(132,1012721392360838498943123038222),(133,1058466323049701515),(134,129207247126643),(136,66528037437454),(138,7464798344880947003143204759085088),(139,13356005722548639457371),(140,8080390061294441136160),(141,12550750323),(142,106394770402125726196965408),(143,1396179110363324463),(144,108210298958276951697383446),(145,119854485667865),(149,7140032177227480954014257075986464),(150,1058470171944149131),(155,623994323614131752908215287838),(159,871585959134209482797429301280),(160,8043622688235273306268),(161,8043618173089699971210),(163,9335174026811630264434),(164,1139532211961094177),(165,1974318),(166,846781213374335704732260286470),(167,916151800548384033570558533687),(168,62126098341905),(169,129205166882862),(170,12618653893898907025463),(171,9335169525961721217139),(172,6641602571442917744673),(173,1058470171877130399),(175,9335110970919221829746),(177,25840670990362),(178,1288047087694594062),(179,9298240006264544657561),(180,20771641887985837167477294823094083610),(181,188022998360089),(182,8855491117552640090224),(183,563013182924087338),(188,63225878470678),(189,563003285104230429),(190,8855446048569004261409),(194,1008892088639684641),(198,2039922),(199,1139534415481184370),(202,4442241414983471154678693907357738),(204,7158124910807975280774),(205,873792345753075846),(206,873796743799586950),(207,124804368777350),(208,14905419600110310195234),(209,873793445264703622),(210,7158151948349799022735),(213,557135889348186451694786314273),(214,13087703212),(216,128657894269024),(219,74961665669069155716038686),(221,30225064163442769520640010),(224,8892339548811185750049),(225,166029410197518),(227,2072763),(228,4612203991212367454255),(234,1053962171653128272),(235,6457130628753515831351),(237,9298240006267967332527),(238,74961481332280641000095864),(240,16980582587),(241,1080987065535692847),(243,170427993604118),(244,8633913992245169733770),(245,981871587903602718),(247,7342497225312351914061631659786246),(248,1414190210337841178),(249,9335137998015013798062),(250,1117024664687558761),(256,17594266599438),(257,53332488683552),(258,68727597850712),(259,37783138171019262578851872),(260,1139534413803233425),(262,9664061482),(265,16174424110),(269,139100771524753),(271,1080987067549352032),(274,188024608972825),(279,58827563458574),(281,102816485367922),(282,563003285842886688),(283,102266662445202),(284,1080992561147805795),(285,76171182126842491328790570),(286,6510223414),(287,2312442310330272334883283488047144),(288,921139219441970303187357958226),(290,50033282596895),(291,131956428439606),(292,107212987293711),(296,136899802046494),(298,544998782736457753),(306,129205167038618),(308,7158178972145177116786),(310,940939013525403961419945697309),(313,70730425426539085209919505),(321,420),(322,14563565622),(325,671766),(329,134705409581170),(330,1058448728514478214),(332,15235440754),(333,238047958712351),(334,416),(343,63228496027733),(345,1135043460572610649),(347,12550619250),(349,116561924391106),(352,11437990234278752682009),(353,9150666047626010165295),(354,1504281446888947743),(355,68727060914273),(357,106394622706527017508806688),(358,9298276029017134923869),(360,424),(367,1058470171944280203),(368,119860459298954),(369,13356005718149585920045),(372,247723820847513622),(377,58830046847058),(383,1425454),(395,15053052128635959017548),(397,36574212378427881039798348),(401,1585333595798110240),(402,1657386792527863881),(405,93468018270247),(406,131948911902736),(408,12619095225769587834964),(411,1080987620392665232),(418,58827831959599),(419,1841990940500246534),(420,14161436786),(421,202317723697232),(423,66526963794000),(424,8080511661237051899962),(425,15099936796),(430,12765709912188456771610),(432,563003285842821152),(434,563012083009683516),(435,139103322202227),(436,7708172374925484602595248007774234),(437,3689614557359649243150),(438,102816485163122),(439,911200040096166688525550100510),(440,1585335794821341216),(448,258938448241304237175224310355406605562163499878203398),(455,1585333595798052896),(457,9298276037809067155484),(458,311),(460,136355549806646),(464,871582331471207806791682801696),(467,1139544862251368620),(468,1117016416606290072),(469,12081004598),(471,2535600812172542859629631346303002),(472,1187886),(473,1013430327178707089),(475,119311240405195),(478,57178296016927),(487,1711436585662906428),(489,76170591758937147069628448),(490,128657893621806),(493,9150666053127997685857),(494,1139534415615557826),(495,132497661370422),(496,1013430877135847578),(499,2932771),(504,783713756672884880),(505,2031731),(507,1121520016837673154),(508,1013429226861772953),(509,9335137998014409965762),(513,8264952079826694578209),(514,1139547610023592130),(516,873797295770296466),(518,206724829847640),(519,16980476085),(521,990912329109028979),(522,16443400306),(523,202317723664464),(525,1859699),(527,12081029255),(529,1657393389933232205),(535,194621209395299),(536,139104597450987),(537,2040035),(538,16711516295),(543,12081029262),(544,8301989711202286420140),(545,1013430875457790097),(546,123323420671536547930841120),(551,8670987639222433071242),(556,1612355193629237289),(557,12987624852547017867296),(560,139104395993307),(561,1117025214578426056),(563,826975986466607996198976061512),(564,136900943003678),(570,1121520016233611421),(572,1013416579323601041),(573,1288047087694594065),(574,129206173728940),(583,1657393389933035597),(584,1139540463198052466),(585,139103322153074),(588,8634085135073625366542),(589,36272091640008665385730100),(593,7718264920),(595,432),(596,1135039063399170220),(598,183632065863777),(599,396334361475227662),(600,563012083009781840),(602,1360206943897731119),(603,53332488618016),(604,132507057791196),(605,12081004715),(606,123157383340128),(607,990912325082046578),(609,14942425704640249831496),(610,203424281813093),(614,1013431426891710658),(615,1058469622188712051),(618,3383355),(619,53332220182560),(620,9003029042994028437618),(621,68727060914193),(622,102814673158259),(625,98967791960206),(626,284382826427598206187929266003379983757773406944378909),(629,14351814606019314769930),(631,1139543211977146562),(632,202317723664401),(634,9150296682632745058334),(635,9298239943588489093232),(637,12550660253),(639,428),(640,8670987648015841443974),(642,3579078221850168524829),(645,1121520016971808913),(646,113648325319767868761317406),(648,132501754593296),(649,8121098328),(650,3691372558),(651,25840670990358),(652,106394770402078996147478560),(653,102815948423283),(654,1085491218274820249),(656,183629113409616),(657,1474731),(659,63229099696175),(660,11543978119),(661,1134993977180651535),(663,7584153617),(671,916151800548483178184443822130),(672,8121024600),(673,1013430325702254749),(674,8855139800491848597592),(676,30239724224526),(679,563013732679901276),(680,120407194837134),(681,7158178958401281769586),(683,563003285641101341),(684,62128917250080),(685,102816418185331),(687,1693489809534623798),(688,3514655),(689,3547451),(691,134702188085363),(692,139103322177693),(693,58830449360938),(694,1053901692539945002),(695,1121520015293784209),(696,1135036311264419982),(697,1466539),(698,15100256337),(699,2039979),(700,65891069336933316755275805),(701,28723617905),(703,7181394000),(705,1585333595798208544),(706,1288059732145463322),(707,13577884589031882031134),(708,1121520017038917777),(710,7583440910),(711,96217939001483),(712,14020088509751536082989),(716,79166984937498),(717,139102986346610),(718,86871620132894),(719,1121528813467697346),(720,3547439),(721,1085491220019953817),(722,1139547610023477393),(724,16980582641),(726,1013430325701976209),(728,3547447),(731,1121520016233693378),(734,3318099),(736,1121528813467484317),(738,76170591758938245439946782),(739,11142842306008380203046),(740,1080944184179867760),(741,9150666047623862616096),(742,12987070839973862924320),(743,10671538315),(744,12618554818005236432918),(745,32439284391947),(747,12987070844371908952093),(748,102816485294194),(750,1062978719843836079),(752,481918149437284378),(753,1396148323769171987),(754,413),(755,53332219731985),(756,66526963695648),(758,563016480385097808),(760,563008783400542234),(761,102816283877533),(762,1711498158918041660),(763,102816082550923),(764,3514715),(765,76171181784504590567866398),(767,1116972981198831736),(769,63229167231018),(771,1288055334031802390),(772,1053922586415644778),(777,1288059732145463310),(778,1139544861915750605),(782,1917155),(783,517964540789874717),(785,9335065931624279081170),(786,3481963),(788,102814606041212),(793,94905289007684416478355482),(796,247613398103517339262421909510),(797,85215305531423),(798,3449203),(799,128657558593683),(805,9298140881437774774296),(808,30238717501466),(811,3691372586),(813,11476066351),(816,96217939026059),(818,107212048482320),(825,648596970684858415),(841,684627416971264024),(842,1135030815786868892),(886,1053944571010342955),(887,96218677174414),(889,80273610948662),(893,11585118278274758623261),(895,981864992377716826),(897,123157382692910),(899,9298140884736309698590),(902,12765709907790410276893),(910,138550546104444),(912,139103322202320),(914,8670987648018593210506),(915,1135030266030686301),(919,1558304301117038618),(998,3383655),(1000,1117015860474355808),(1001,1139543212648308937),(1002,3449209),(1003,1116994972370542650),(1005,136349643120694),(1007,9150269687976908865625),(1008,1117015865373171770),(1010,1558308699163549722),(1015,3481959),(1016,136354475475033),(1017,132501755600926),(1018,1139534415615557660),(1019,247725469443809294),(1021,3547423),(1022,1058448728514674830),(1036,14020088512500382261301),(1038,1135035763588563019),(1046,188024206614550),(1048,96217938927639),(1049,3514721),(1050,3481935),(1053,3514703),(1056,196820702470242),(1057,9298240006267967209642),(1060,1134987379708313724),(1061,1008886590141939808),(1063,12765628834750780629021),(1066,16980345005),(1067,3481903),(1068,131956428898385),(1071,2810167),(1075,3449175),(1076,2810143),(1077,132506252288153),(1079,132503232036894),(1081,1062978719844090065),(1086,136354474958902),(1090,196820702470182),(1095,102815008759955),(1096,986391133402873998),(1097,842260551895662682),(1109,10671538191),(1113,131947905556534),(1115,1053929181941620766),(1117,1053965465825337440),(1119,5866744739803985289270),(1121,138554573168849),(1129,12550840474),(1136,986391134678106271),(1138,196819561144367),(1140,196819158491183),(1142,14020088509751603503133),(1143,129207784136843),(1155,3416427),(1166,14020088508102268911676),(1168,1657393389933256784),(1169,3449191),(1173,1008893184392421391),(1181,87421510361227),(1182,15101264077),(1183,136354543018136),(1185,15101296841),(1186,139104060383445),(1189,1288055334098952214),(1190,1053962723422060682),(1192,123709823754385),(1198,67707889381477186628796509),(1203,79168461332495),(1204,1008893188151312417),(1209,12550750355),(1211,711654513233231905),(1215,120409073991837),(1216,1585329197751697440),(1217,87421443252359),(1225,170427993702431),(1236,247615513981974117185715691535),(1250,3514711),(1259,1855549574514278488),(1264,188024206614616),(1265,13651730146204790308914),(1266,1058470171877130378),(1267,136351522848888),(1269,11543978038),(1271,711654512695975969),(1273,102266662387770),(1275,873796744135131270),(1277,102816082509963),(1281,13651113095329869160503),(1283,129204025663563),(1285,1396179110363324454),(1289,10201784459),(1291,226507516420184),(1292,86871082655759),(1294,15235186860),(1296,123151745146919),(1300,12987070831177165439005),(1307,96217938968711),(1308,96217938993287),(1310,120407194804371),(1319,120410617364555),(1320,124807120519338),(1322,788217356300263559),(1323,12550840490),(1324,8264857502583775559738),(1330,788217355763310608),(1333,123157383315552),(1336,128654941454442),(1339,108208011494532038364373082),(1341,1008926170479853643),(1343,47153494062834282639663137),(1344,702645114417979425),(1346,129205704024239),(1348,842260551895662620),(1351,13651108582381641228307),(1352,233104854622267),(1354,120407194837127),(1356,1117027412326547608),(1359,87421711753363),(1362,96217939001489),(1377,16980345013),(1387,15101198425),(1388,15100223569),(1389,15772237997),(1390,1666395091227074610),(1398,123708548259985),(1404,86865042857999),(1405,10604445719),(1411,119852807479319),(1415,131953476337776),(1417,594245071879327059109264850984),(1419,12765561280205473407005),(1423,12323262789940018626607),(1424,1612355194635870255),(1429,1008893188419747873),(1430,119858848432218),(1434,12323506025004981239822),(1435,98967590404112),(1437,871585959134209445407457288224),(1438,9298239962829606887517),(1447,1080950778497736734),(1453,120407194738827),(1457,9298240005718076661856),(1458,120409074057373),(1460,9150666048178987663504),(1463,1612355194770563179),(1473,183626025279502),(1475,76171182131347190468673708),(1479,1117015864971198553),(1480,1117024664016519257),(1484,76171182131329593450250374),(1485,183626025934862),(1490,121510666264714),(1491,104580717184511244448808986),(1497,777497073694557694128294322202),(1501,129207784169611),(1504,104581381609640741120475162),(1507,188021991727135),(1515,79167991635984),(1516,5387097863744825712655),(1517,109412398870107955571154991),(1526,128650578780214),(1533,896344759624742125226357907486),(1534,7158178969948368552070),(1557,1080943082922696719),(1560,139104865714328),(1573,1008905832937685025),(1574,1080966171660525626),(1586,1053921484755820559)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2575020 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6c417f8a210139 0x33c04c805b0eae 0x5761a2814a8133 0x16c108852705fd) (w 0x37a04cc099019e 0x63437440cf803a 0x26436e80cf01bf 0xc7c28840cf803a)) (q (w 0x10c20b0c6dd036e 0xe140b0417f80ae 0x1b74067818d0dd2 0x2162067c099003a) (w 0x27142f480a11062 0x174c31c416189fe 0xc4406d80e306aa 0xf9c2068375189a))) (q (q (w 0xe142f4845b0142 0x248c2f28647138a 0x13fc419838f0506 0x33c0b0c16105fe) (w 0x119428281148307 0x1d8c2f2862d1076 0x62e27f8833063a 0x65e2cd885513cd)) (q (w 0xcc25f8a950bfd 0x62c3648197059a 0x172c3de89810796 0x20cc06780990306) (w 0x964381418389fe 0x1f4447282250d3e 0x248c0c187990f3a 0x60e27f8283138a)))) (q (q (q (w 0x87c0c5c21514d5 0x15620cbc259097a 0x4841454115822a 0x174c2f180a701c6) (w 0x16c423281b911d2 0x4861418923094e 0x60e04c818d0305 0x5fe108817f03e5)) (q (w 0x80c1ba83550661 0x2eec30780cd0b7a 0xbfc474842b085e 0xeb40c684650422) (w 0xa0c49184ff138a 0x63427f88330256 0x2cc42f8224819b 0x5fc06680ce834f))) (q (q (w 0x212a066c0990306 0x10ac0538bbb0032 0x6e42e988e90bc6 0x1a7c51e821105fe) (w 0x27142d88923044a 0x1e7427f84a70506 0x33c23280cd0eae 0x6604c8183031a)) (q (w 0x3d4474842b02b5 0x248c10880cd85fe 0x33c0c180190506 0x2d3c0c684f48033) (w 0x5844f340cf803a 0x116c1e58855005e 0x33c0c684ff1066 0x1262067c0990032))))) (q (q (q (q (w 0x62c17f867f00d2 0x26401780cf0362 0x16440d040cf8032 0x117428484c31032) (w 0x15641c789810912 0x1b9437486eb06de 0x20cc36f86cd0daa 0x1794329862d09fe)) (q (w 0x2e4416382b282b7 0x2a542e4416189ae 0x216418e8b5b167a 0x56c31f845b02c2) (w 0x16c00e84ff1066 0x2640c68019019e 0x13fc419813e82b7 0x33c04c815b031a))) (q (q (w 0x158c083863282b7 0x1f425386bd02e6 0x18fc5ad884b152a 0x73433f823b0eae) (w 0x6c43cf82ff04e6 0x33c0ad86dd0eae 0x1f600c805b003a 0x96410880d313e5)) (q (w 0x166c12f40cf842e 0x33c3f882030796 0x37a0adc5a900b6 0x1b7c1d68207070a) (w 0x160c37440df803a 0xd8418f866f04a2 0x20cc06f86db0e0e 0x37e00e86eb09fe)))) (q (q (q (w 0x3b40158259171d 0x85c09381710196 0x4760c6812b023a 0x37c31f84ff1066) (w 0x6403e80fb02b6 0x8d459640df8132 0x85c12c8b8f0e3a 0x4ac10c80e48257)) (q (w 0x56c07d84ff1066 0x1f406f818d01f6 0x81a00cc0990032 0x2b0c1d5407d870a) (w 0x22cc25b83cb10aa 0x5c204cc0190e82 0x2a5409386f3117e 0x91c06280330d6a))) (q (q (w 0x1cfa019c7490e82 0x1d3c01980df86c2 0x22cc00e86d30132 0xeaa019c0190e82) (w 0x26610b8497081e 0x5ec18480430d69 0xb3c1ef84ff1076 0x1b4c00f812d089e)) (q (w 0x3963a0841b003a 0x39439f823d06c1 0x8d410340e58e82 0x1d3c072818d10fa) (w 0x1d043a180330132 0x14c1d540338032 0x12dc1e588550732 0x179a029c7411166)))))) (q (q (q (q (q (w 0x86434b86750722 0x16a410b874d13d6 0x64019874100a6 0x1d04163874880a7) (w 0x14c3a7803300b6 0x2a3c01a40998032 0x2740e481bb0456 0x2fb417f82e30116)) (q (w 0xa0c31e87430422 0x1d3c04c829d120e 0xcc02d873900a6 0x17a43a640538032) (w 0x2663a088b3031a 0x27ac10c82cb1861 0x16a410b84ff1066 0x472072c0990e82))) (q (q (w 0x7436987410c7e 0x20cc02980e50132 0xce00c803309fe 0xcc39f83df06c1) (w 0x3943a780990e82 0xf2200cc01900a6 0x6e405b4033832a 0x15aa029c66d00d2)) (q (w 0x18f42658339149e 0x7340a540998506 0x1b64104858681cb 0x167437486e508a2) (w 0x1ba436a84d50c5a 0x82405240fb803a 0x95208ec7530ebe 0x17c1e041278716)))) (q (q (q (w 0xaec54c894506be 0x4cc0af823707f2 0x63c212894307c2 0x11f202fc04f07d6) (w 0x33410580af05c2 0x21ca095c259127a 0x185424e842700ae 0x4ac1ce83f907ba)) (q (w 0x3ec02f82831246 0x54280405787e6 0x4ae152800b0022 0xdf420680c10129) (w 0xb9c16b82bd0852 0x2cd407e8b69061e 0x50c03080810616 0x22140aa412d815e))) (q (q (w 0x1d603a836a8267 0x174c2f180d5014e 0x10e409987630d52 0xbfc0dc88e511d2) (w 0x191c49183e7025a 0xa0c41d89c50b62 0x119427f84a70bca 0x129c2d8811e825b)) (q (w 0x29c45b789e68267 0x4cc05241438416 0xbfc099811c814b 0x248c12c816d0286) (w 0xb20a1c3670506 0x4cc3af876308a2 0x1fd2016c2831246 0xcdc16a83cb162e))))) (q (q (q (q (w 0x1d4c3b48775041e 0x1b0a0adc2a90556 0x15a41e5861f05e6 0xdd41be87d7084a) (w 0x50c0b68a77067e 0x248c27f89c506ce 0x105429941438506 0x250c31182bb05fa)) (q (w 0x13c1f58721084a 0xc842bf415f8926 0x2c3c59b8b2d02c3 0x2da0bfc20b14e2) (w 0x129c2d0809d18ca 0xbfc08e80b78372 0x6b4104411d82fe 0x1b208ec11d042a))) (q (q (w 0x894351406d8fae 0x47412f41838f6e 0x4760a1802f02be 0xbfa0a1ca190a29) (w 0x62e0a1815f88d2 0x63e00e86d90b4a 0xfac19b84cf028d 0x21ca0a3c04f0a16)) (q (w 0x27920cac337093a 0x4020d0c0af0aee 0xfc401d81a9820e 0xf2c0d082ff035b) (w 0x10140a3841b032a 0x6340c785a504ba 0x278a095c1470256 0x63445b8147844e)))) (q (q (q (w 0x63e00e86d507d6 0x19bc0c781610db5 0x1b6437286e30b4a 0x4ac141863d003a) (w 0x1a6406a80d8831f 0x16c41958a0a81b3 0x29417f84a703ae 0x364185806102da)) (q (w 0xd9c4e285a504ba 0x63c202830f031a 0x29609584ff1076 0x239417f820b02cd) (w 0x2a4422887ef0b3a 0x1b5437286eb0dd2 0x230c23f412b803a 0x1d7c590876282cf))) (q (q (w 0x65651c8b98831f 0x63c51e82ff0062 0x686141892300da 0x6560188a3d0329) (w 0x114427882250cd5 0xd6c23341b182aa 0xc8404a83cf091e 0x1b2434580d5050e)) (q (w 0x1aa43d687bd0f8a 0xcdc15e83cb0362 0x83c0ca893f16d2 0x20ec04883ad08ca) (w 0x194c31684ff138a 0x24609581a10bca 0x65614189231641 0x1a2a0dbcc2b0a29))))))) (q (q (q (q (q (q (w 0x6560db819502a2 0x23a404a80e3014d 0xecc1be81b78ba6 0xbfc0dc85e3032a) (w 0x129c2d884650122 0xfcc0d082831246 0x138450140918256 0x2cc22886a48343)) (q (w 0x105c56c85408377 0x6fe2f2862d08a2 0x82c51c80f71731 0x11440aa40f7815e) (w 0x3540a6830682ab 0x1a2c354878f0642 0x2da415e81550f7a 0x113421c81bd041e))) (q (q (w 0x3320a6c3e7088e 0x4ac066c2831246 0x12040fc84a882ab 0x5415082ab00ba) (w 0x726152800b0022 0x2743db81bf0f65 0xe742ce41bf8372 0xc3c2138429017a)) (q (w 0x1ba437184510bf6 0x2dbc2ff41cb8dca 0xc451c806f0c12 0xa0c491802d05fe) (w 0x12c2016ca3d01e6 0x17fc0e7c4510642 0x1bc00b88490c12 0x5e07980311472)))) (q (q (q (w 0x5c17f80b7031d 0x5e51e82831246 0x2de00e81cb0b5a 0x1ef43e284db0d15) (w 0x6fc1d841b18362 0x271403681830362 0x2dc2f2862d09fe 0x1ee40d08788816f)) (q (w 0x1d8a0d0c75d0f6e 0x6842168b6f029e 0xc6c420414f82da 0x1ee40fa842313ae) (w 0x18b43d087b70f66 0x1a340b087908343 0xc3c56b8512837f 0x74622881bf0962))) (q (q (w 0x172413686610d89 0x343af878b0f7e 0x1e3c0b0868a801b 0x83c0d0800d03a2) (w 0x158c27f85f91472 0x248c2f28653094e 0x3600e81cb0506 0x6e404e81f511c9)) (q (w 0x53c00682ff031e 0x2dc141863d1246 0x18b410781b0801b 0x271400685e50306) (w 0x27140c180d309fe 0x36006806d09fe 0x62a05bc50b0315 0x1bac07f86ad0ade))))) (q (q (q (q (w 0x1b540c680b70db6 0x158c375857b0bf2 0x1b942f28653094e 0x15dc42140b7803a) (w 0x53e20d820b01a7 0x6e450580a90ced 0x16c40a782ff0153 0x5860c6850b094e)) (q (w 0x109c18082f70901 0x3640eb81670b6e 0x13fc4e280b704ba 0x3620b3c41b02c2) (w 0x36627f89c504ba 0x59c17f81b91416 0x6340b084a70b62 0x136c33741618392))) (q (q (w 0xc8449041678dca 0x1d943ae86770307 0xedc209418b8ebe 0x6862128427072e) (w 0xc3c185806103d1 0xc40d083e90b6e 0x4cc50582ff035e 0x129c2d884ff1076)) (q (w 0x18b405b850b0316 0x62e0c681610bca 0xc6418982890935 0xbcc490836506ae) (w 0x1d7406c86b70a9e 0x141c3af87650eaa 0x62c2b785e50c5a 0x3662c483cb02c2)))) (q (q (q (w 0x83c17f81330319 0xc8418340d981b2 0x1d543ae867705aa 0xc3c0ea41a18ebe) (w 0x6c612d84750416 0x1ee436186fb0f11 0x122422984e48393 0x6fc17184470d76)) (q (w 0x6c40e4842d15ba 0x131417f8191036a 0x4cc1138a0b02da 0x194c25385630b62) (w 0xa0c31e89230bca 0x241c0c580d90342 0x58427f883b053a 0x4ce0df87be81b3))) (q (q (w 0x19ea06cc0d90319 0xca423141838306 0x125c27787d307f6 0x33c06a86988317) (w 0x1a8a067c75d012a 0x33c1a2808f0166 0x84417f84a70b62 0xbfa047c4ef06fa)) (q (w 0x68610c82110286 0x129c2d880b300b1 0x1e410882ff0a2a 0x16610880cd0432) (w 0x74066c0790b39 0x1ab428e859c8363 0x194c0d886db04da 0x129c2f285f90ac6)))))) (q (q (q (q (q (w 0x1bac37486e309fe 0x79a0d8c01d0daa 0x1840fe81750196 0xbfc10c820d0126) (w 0x129c2d885a10422 0x1a5405e40938362 0x742e0859f0172 0x9740d641b18b52)) (q (w 0x8640c682ff0796 0x6c4108859f0172 0x6c60ef82fe835b 0xbfa042c08505fd) (w 0x20417f40838106 0x6d637782fe8103 0xbfa0ccc19905fd 0x102417f41bf93f6))) (q (q (w 0x74620f82fe8393 0xbfa0e9ca3905fd 0x1ff417f41d58e4a 0x77e53282fe83af) (w 0x11020f2c43f05fd 0x69417f41e783f6 0x7a62c782fe834b 0xbfa0f6c2df05fd)) (q (w 0x138c17f41f3954a 0x7e00f82fe83eb 0xbfa0fbc5dd05fd 0x76c17f41f994aa) (w 0x7f62b882fe83b7 0xbfa013c02705fd 0x2a1417f407b80f6 0x81e0fd83f083ff)))) (q (q (q (w 0xbfa105cbfd05fd 0x17dc17f40af815e 0x84614a82fe841f 0xbfa10fca3705fd) (w 0x7ec07a41dd83ba 0x1be03782fe81eb 0xbfa038c07105fd 0x56c17f40318062)) (q (w 0x5fe0bf82fe82b7 0xbfa07bc0f705fd 0x7ec0aa414d829a 0x53e0a782fe82ab) (w 0x1b7437481050dc9 0x1fca111c01d03f7 0x88c374859d003a 0x6e40684223803a))) (q (q (w 0x16c40af818d003a 0x34600e8223094e 0x66404a80e90fe1 0x5cc0ba80cb015a) (w 0xec442c830b00c2 0x2b606884ff1076 0x6160c283f51861 0x344057803d0159)) (q (w 0x17fc59085c8815b 0x6665ad8a3d1306 0x178c0cc87f1036d 0x16c4491818f1416) (w 0x6e406884a70506 0x6660568465032a 0x2e3c4f38513161d 0x23920dbc21504b2))))) (q (q (q (q (w 0x248c41d80c70376 0x13fc30085b110ce 0xb0c2f284a70506 0x6dc0ca40c78fe2) (w 0x2b60568199018e 0x10dc05380e300e9 0xa0c49185d311d2 0x129c2d881b90bc6)) (q (w 0x129c2d8811f00eb 0x1bfc2f68848814f 0x31e1a78727153e 0x13fc41d8075163d) (w 0x66603a8756832b 0xfcc0a58219032a 0x1d7a056c0ad08ca 0x106c5058055095a))) (q (q (w 0x20ec25385b1031a 0x1562d481b909fe 0x1543ab8a0b0241 0x2b425385b10372) (w 0x3445ad83b100ab 0x7d412c8a808243 0x65618580610aa2 0x6540cb82c10d3d)) (q (w 0x16a442c80c3031a 0x129c2d880a8832b 0x4840ca80a9831a 0x20ec25385b101a2) (w 0x486056801909fe 0x436057810d0319 0x1542e780ef1425 0x2b4090810d042a)))) (q (q (q (w 0x48408680a901a2 0x34a02ac0ad01a2 0x154061814b0866 0x3a41a840a9815a) (w 0x5ac0b981750d32 0x1d5c3af8b9b00c2 0x34c505807481a7 0xa0c43384a70b62)) (q (w 0x8640dc84ff1076 0x1d606880a908ca 0x6345058b1f0ead 0x20ec25385b10372) (w 0x1d405680a909fe 0xf440d4817080eb 0x47c06e87650196 0x63425385b10076))) (q (q (w 0x288450581988077 0x129c2d884650eae 0x1d4054803b0152 0xee06880ad00aa) (w 0x1b40a4842d028d 0xb6141863d005a 0x1bc4f38b8f142d 0xbc1d8818501e6)) (q (w 0x30c0a585e5005a 0x344018803b00b6 0x10c540402d8032 0x13fc41d80170616) (w 0xb40a583b110b2 0x64068803b07aa 0x2a040e98a7e802f 0xb4c1a38316805b)))))))) (q (q (q (q (q (q (q (w 0x10f41ab834300de 0x132c223816b060e 0x10b40de808b098e 0x18f449188670062) (w 0x20ec14e89070506 0x282c1f3822709fe 0xa0c49184a70b62 0x34c1d88859031a)) (q (w 0x13fc0a588671076 0xf5402d80170506 0x5b200bc03b01a2 0x10e141892316de) (w 0xec4021802f02fd 0x5c1ea805b07b6 0x372017c03b0296 0x1840ba80cb02f2))) (q (q (w 0x6340b6831d0616 0x20ec1ea814b005e 0xec068801709fe 0x17b4082878a805f) (w 0xf6c1d8813310b2 0x52c00b83d500b6 0x10d2021c03b005e 0x30c5874055842a)) (q (w 0x4cc42c892104b6 0x16c0a580430762 0xec00b85e50c5a 0xec04f8017805e) (w 0x63c3f080ce805f 0x5c1418923005e 0x149c0c6402f8076 0xec02d8017005e)))) (q (q (q (w 0xbe10286ea802f 0x151201dc2170a51 0x8400c40438fe2 0x62c07d4017802e) (w 0x6840954019802e 0x16a405240198032 0x2da037c019002e 0x6400b806f035a)) (q (w 0x4b402b80168033 0x641f9805f011a 0x24400b4057802e 0x3dc036405f80ae) (w 0x55407b406d831e 0x1be00c805700be 0x30c5c3842b0299 0x24fc27f89c51076))) (q (q (w 0x29c1418923002e 0x248c02f806d00de 0x15c00c84650506 0x6600c801700b2) (w 0x5c0d680a502c1 0x47400cc03d0032 0x5c00c808f002e 0xd140a5815a80af)) (q (w 0x15c3a98775009e 0x5c00c84ff0bf2 0x64049800c80af 0x1de2006c057002e) (w 0xec40a58665039e 0x1dd43bf8781068a 0x15c006800b0ea6 0x29400b400d8032))))) (q (q (q (q (w 0x3400b80d9001a 0x129c2d8806280af 0x5c0d6805680b3 0x1640ad4057801a) (w 0x1dd43a9804f031a 0x13fc2fc801d0db2 0x5c00c8057001a 0x13e0c18778801b)) (q (w 0x7345ed80330ed1 0x343c0804f0762 0x44151800b0ef2 0x1dd43a982a1002a) (w 0x1794316801d0db2 0x6402b829d120e 0x15c3a9877502ba 0x8242af400d8032))) (q (q (w 0x179429786470cea 0x1d343a484510e7a 0x157a00cc017001a 0x1794323873d0b5a) (w 0x114400b852f0cea 0xce006874d0e92 0x1cfc08983d906d1 0x194c00f80f50066)) (q (w 0xa1c2bd85e50bf2 0x1ce43a480190e9e 0x7436980290d6a 0x3aa019c00d002e) (w 0x13bc212874f0796 0x1ad439e87390092 0x13e00680170052 0x1f4c24881e708c5)))) (q (q (q (w 0x17d202bc217092e 0xb3c21384830796 0x1a418580fd061e 0x179427f86531076) (w 0x3d402b874f050e 0x86433a804f003e 0x1ad439e87390066 0x5c00e86d30052)) (q (w 0x1cfa019c00d0e9a 0x3ac3a78367109e 0x1ad402484250796 0x2472027c7470052) (w 0x1d3c14384b10aea 0x1ce43a484510032 0x1d3400b80290d6a 0xcc2f286530e8e))) (q (q (w 0x7c411f4019801a 0x15b41ba80350bc2 0x1bb404e81b30226 0x13bc0a5873f06fa) (w 0x1cf43a1873908c2 0x1d1c00b80290d6a 0x129c2b184ff138a 0x8641034035801a)) (q (w 0x2ecc39f810700f2 0xd43a7814b04da 0x17e42b1804f0032 0x179427f84a70ca6) (w 0x1ce43a680330e8e 0x1b4c01486b50e7a 0x660068017003a 0xce33a80690b19)))))) (q (q (q (q (q (w 0x1b4c39e85a5003e 0x1d2400c8017003a 0xcc0a7401d801a 0x158c07f873f0a16) (w 0x13fc25386530bf2 0x1ad439e873909aa 0x1d2400c80170052 0x634006801d0e9e)) (q (w 0x44c03f401d8032 0x1d3c1e5873f050e 0x16a42cf80b9031a 0x1ad439e8739003a) (w 0x6400680170052 0xc3c2bf873e803b 0x1cf40c6840506ce 0x743a38019002e))) (q (q (w 0xf2c1b2401f801a 0x6340148049084a 0xa435a8739050e 0x1d1c3a4801f0e9e) (w 0x5c00c800d003a 0x1d3c0728578803f 0x1d1c00f85a90172 0x1cf439c8019003a)) (q (w 0x5c00680290d6a 0x5e09b86dc801b 0x1d3a00cc48d1625 0x20c0ba401d81be) (w 0x2bb405e8442803f 0x20b434e40338db2 0x126130800c806b 0x13e00681b10235)))) (q (q (q (w 0x287202bc1c70019 0x76c0d880c30bb2 0x13c02cc057001a 0x340788156809f) (w 0x25cc2b383a680bf 0x3402f851b04ea 0x262031c04f00bf 0x4bc5b2821d085a)) (q (w 0x5bc3e2406d801a 0xb443f78b6e80df 0x15ac182810880eb 0x1efc11c844502f6) (w 0x1d2438787a50dca 0x1fec2f2860100ea 0x1bc3de4075894e 0x1fe1d889ee80df))) (q (q (w 0x1b41c9806f00ea 0x1b60e2805b07aa 0x3203acb630c05 0xe3400c408392fe) (w 0x28a422c822111da 0x14fc27b8371071e 0x4143a487bf0472 0x1fbc2f286530c02)) (q (w 0x2cec141863d05a2 0xf54041839300fe 0x1b42f2860100b6 0x1c200cc04f00c6) (w 0x78400640638302 0x1c62bb801880db 0x2d412084eb0c81 0xf1c1e081070672))))) (q (q (q (q (w 0xf2c1ac856b059e 0x15644c0803f085a 0x1794300874f0e36 0xb4441a84a70ff6) (w 0x22e0b782830c7a 0x14aa046c2790019 0x35c055408f8762 0x31400d86b50d7e)) (q (w 0x64c01c8489064a 0x179431686010116 0x6c23d832c8037 0x41c0b280b5011e) (w 0x1c4041806d011a 0x57c02d83d500c6 0x141c02784a70ff6 0x1d43cb40198032))) (q (q (w 0xe6118800c8037 0x32038c2330019 0x9a400640758362 0x23e09e800c8117) (w 0x32048c13b0019 0x4e40064093825e 0x27609a800c8133 0x3204fc2710019)) (q (w 0x4c400640a5824a 0x2a6094800c814f 0x32055c2750019 0x9dc00640ad84f6) (w 0x2e6078800c816f 0x3205ec1d90019 0x224c00640c5911e 0x346469800c819f)))) (q (q (q (w 0x32069c5f30019 0x224400640d784ca 0x3760df800c81b3 0x2962025c04b0019) (w 0x137400640df8092 0x3ae0ea800c81cb 0x32078c1d70019 0x42c00640f394ae)) (q (w 0x3de528800c81eb 0x3207dca890019 0x154c00640ff89f6 0x42e0a0800c8213) (w 0x32086c11b0019 0x54c00641138ab6 0x2ee05d800c8237 0x3208ec6290019))) (q (q (w 0xadc006411f83ee 0x4962a1800c8243 0x32094c36d0019 0x76c006412b8bb2) (w 0x4be0fe800c825b 0x32098cb650019 0x1ec0064027804e 0x4ce0ff800c80f7)) (q (w 0x3209ac8e10019 0x86c00641398416 0x4f6107800c8277 0x7ba0a0c2110019) (w 0x77400640498092 0x1d3c2eb86b4801b 0x64400141478e9a 0x129c1d680e10536))))))) (q (q (q (q (q (q (w 0x1ba403e86ea8007 0xe1d680030dbe 0x6402b839907aa 0x1f600c818d009e) (w 0x2e40a4c1290975 0x534049807e829b 0x51403f414f87aa 0x1f4027814e80ff)) (q (w 0x41436441458032 0xf54041807f02fa 0x63403e804f028a 0x2f1c37440198032) (w 0x13e1ba887d070a 0x17a00cc14b0031 0x106c00c80dd01d6 0x7ac583809480bf))) (q (q (w 0x1bc0278385067e 0x6c27f89c500b6 0x17c0e2841b025a 0x7200dc08d0032) (w 0x6c0a6401d9166 0x23bc075401b811a 0x180402b813e80bf 0x1e2a037c0190bca)) (q (w 0x106c19f805f14ee 0x30c0958a1c80fb 0x13c03e807500be 0xb443f784ff138a) (w 0x1b94000878a80fb 0xe1420681050e1e 0x1794323807d07b6 0x6c00c806f020e)))) (q (q (q (w 0x1840d780f08003 0x1fec3f781650892 0x17c21584a705a2 0x1e643e8810707aa) (w 0xebc01b816880df 0x1e0c03780570f3e 0x1b743ce87930e02 0x6c08380010f32)) (q (w 0x37407540018032 0xde219801b80be 0x122037c06d0001 0x10b401f8073012e) (w 0x1efc3c887b9103a 0x129c3fd841b025a 0xb4431284ff1076 0x1e2c1638788807f))) (q (q (w 0x184c18283b48093 0x1241b083d1067e 0x743fd85f9007e 0x4dc09684a709fe) (w 0x64037818d0836 0x18c0af403f8002 0x201fc001007e 0x4b2000c019006e)) (q (w 0xde0c6806d0836 0x91415f83131351 0x29ec2bf809501fa 0x1e0c07080010f2e) (w 0x1e6436e87930e02 0x600c803f0e82 0x200cc41b0035 0x7e400640018296))))) (q (q (q (q (w 0x3604c83850fe2 0xd2404280470269 0x32c1e280d9003e 0x34101802b0796) (w 0x26408d80990162 0xf52006c3f30002 0x404c800d0236 0x68c0418158801b)) (q (w 0x2140d280471096 0xc40f981730c7e 0x404c811b001a 0x2b6c5d2853a801b) (w 0x1c41498a1d093e 0x67c042812f0156 0x2bc08d80a700be 0xfcc000801b80ea))) (q (q (w 0x39c09c401f801a 0x18040a5813e8057 0xf5400680570bca 0x31c540401f803e) (w 0x22c0a580d310b2 0x5cc0f4807b010a 0x15c00683f303e6 0x50201fc001003e)) (q (w 0x17c40674027804e 0x10a023c10701f6 0x2f0402381d30426 0x1c9c08384ff0bf2) (w 0x5d40138023014a 0x274053802d0102 0x15c006803f014a 0x212a006c001003e)))) (q (q (q (w 0x3140e980df03d2 0x13fc4e282250d3e 0x7c010800d0f3a 0x26408d400d8002) (w 0x18fc09c401f8002 0x7c0008099011a 0xce4065828a8047 0x14042894d01b2)) (q (w 0x404c801f0046 0x7e0b88000800b 0x2b2011c3870245 0x32c4fb80350056) (w 0x13fc4e2813d003e 0x63400080050046 0x8c01a401f801a 0x5dc065818d004f))) (q (q (w 0x7c4e2808503f2 0x14000800d09fe 0x33c4ae87e4803f 0x29c04e80a5020e) (w 0x32c07480268057 0x17e401589c5043e 0x4002801f09fe 0xe02000c00d031a)) (q (w 0x35406d82bf055e 0xbcc41d85f901c6 0x13fc45d828b0afe 0x6419f84a30f2e) (w 0x1e0c38087930e82 0x141c0028001031a 0xa640f64001801a 0xe425d400581ea)))))) (q (q (q (q (q (w 0x3605c8139016e 0x1e006800701c9 0x232006c25903a1 0x1e05c8149000e) (w 0x184c583810f06a5 0x13fc2b0820102ca 0x1e003808c803f 0x1d1c35a870d0e9d)) (q (w 0x259a013c73f0052 0x162014c1650b0a 0x30c07b402b87e6 0x12e2016c05f00ea) (w 0x1d4242811f077e 0xae0a5802a806b 0x15c0e583b10051 0x41c00084ff0ac2))) (q (q (w 0x2bea014c0070056 0xe62cc80b50b5a 0x41c01c80cd0dd1 0xa60008029000e) (w 0x161457d8209004d 0x17e42b08599016a 0x15d42bf402789fe 0x1b8c36d8ba7007f)) (q (w 0xa427f85f9004e 0x400381070056 0x79400480868053 0x141d880c30256) (w 0x46a002c07507e6 0x482002c005005a 0x344bb402b87e6 0x24404981390762)))) (q (q (q (w 0x6ac0da80c8801b 0x28c1f484cd00c2 0x72c4e280e100d6 0x52c083802109fe) (w 0x34095809100ae 0x141f983b112ee 0xac04980290002 0x24fc26c8044801b)) (q (w 0x964126824b12ee 0x2e404f83b10a46 0x2a40e480aa805b 0x10c061810a8087) (w 0x4006802d0256 0xfcc002861d0052 0x96c25d40058056 0xa6002800d8172))) (q (q (w 0xae36d88b717f5 0xda014c0290119 0xb60028001006a 0xe437181670dd5) (w 0x1b408380010a16 0xa420d802d000a 0x9c015402d8296 0x403682d10c4a)) (q (w 0x106c016805f020e 0x6340a580050052 0x9744bb4027800a 0x10a421284cd065e) (w 0x25444bb4029824a 0xe6c1cf83f7099a 0xae09280298052 0x1e22006c00d0119))))) (q (q (q (q (w 0x4045e0878b1242 0xc3c02b800d020e 0x17e421283cb0852 0x52c2f2862d09fe) (w 0x14013802b0032 0x2bec04a400d8002 0x14006837d073e 0x16002818d0002)) (q (w 0x2140ef858d0b91 0xc40b9863f00c2 0x1404c811b0132 0x5cc04280ec801b) (w 0x3403c80b102e2 0x2641f9811b0002 0x6c002400d800a 0x2b200cc00d07e6))) (q (q (w 0x2da404580c50272 0x5cc07f8695010a 0x40f98057027a 0x52c00683f3000a) (w 0x182401f872e8037 0x41c00081d3019e 0x9e00280a7013a 0x15c34a83b116d1)) (q (w 0x1a4c3ef809a8057 0x17e4013802a805b 0x64006800109fe 0x52c002801b014a) (w 0x46c04c805e8003 0x3600080050866 0x29c458781170e39 0x18940c680c3165a)))) (q (q (q (w 0x15c12d814b05a2 0x400680050132 0x15cc05b4001800e 0x1d02003c08d000b) (w 0x19443a6400d828e 0x1408940198dd2 0x6e03b8000800b 0x2fa002c0d10009)) (q (w 0x3ca013c2d110ae 0xae0008657038a 0x401581630da5 0x12015c005020e) (w 0x21bc002c0010c76 0x96c286402b8056 0x179432380050dca 0x196c089402b8056))) (q (q (w 0x401580050da6 0x18b408a400580ae 0x802015c83b1066 0xc8a00dc01b01c2) (w 0x145c0004031969e 0xd2c0e28a06806b 0xcc07c8690806f 0x168c43580508067)) (q (w 0x252c43480a08073 0x4c42b98082807f 0x1e08380068087 0x38427f85610c0e) (w 0x11600080050042 0x702024c4031655 0x96408540599896 0x94412e896880bf))))))))) (q (q (q (q (q (q (w 0xe1402b802e80c3 0xbe36e80610dd2 0x25dc34a80510b11 0xbc02b825d0052) (w 0x1742014c005008a 0x13fc4e280290086 0xa6022825d15f6 0x9c18480370dc5)) (q (w 0x20ec50c81670642 0x1b942f2862d09fe 0x179432380330cde 0x1401780570dd6) (w 0x11401486e90002 0x11401c802e804f 0x1a42013c027000a 0xa43748027024e))) (q (q (w 0x1600280450042 0x5cc0b880250ce5 0xa60e2820c804f 0x21242e485cd1095) (w 0x12c002402f8dfe 0x12dc0dc85c68067 0x13fc41987270742 0xde42c84a70b42)) (q (w 0xe63798bd9045d 0x2740ce819b0155 0x1160028033014e 0x216408084b70f05) (w 0x1a7201dc9830076 0xec08087830046 0x29402280570e4e 0x1401981070132)))) (q (q (q (w 0x1aec0c4867c8047 0x260c34e403b8202 0x1e0c35d803b030e 0x2943938101019e) (w 0x15c01981070132 0x2b2011c0050046 0x49c3c7403b8336 0x2792022c73f0d3a)) (q (w 0x274025c19f0336 0xcc04c80a700a3 0x11c4244061800a 0x18e053809d0c12) (w 0x27410a84bb13c9 0x1412d80330132 0xd74355406b8836 0xa1409180530d3a))) (q (q (w 0x17e434a806506fa 0x14e25385a109fe 0x14c036c2170011 0x41c000806b00c2) (w 0x15c01980a50132 0x186002802304b6 0x29408380530001 0x15c030806300aa)) (q (w 0x1401180330132 0x96c030806300da 0x14e02b80050066 0x2782028c09900a1) (w 0x4041e5842506fa 0x41c27f89c5008a 0x1401980990046 0x148c086400580a6))))) (q (q (q (q (w 0x634002c00504b2 0xce57d80348047 0x2ca00ec01d0e81 0x69c3744035872a) (w 0x8c00080330d22 0x1a5c3ed84ae8067 0x8c01986d315f2 0xd434f40338002)) (q (w 0xcc04c8118806b 0x15c3f8803507a6 0xcc07f80010046 0x14e05e808c808b) (w 0x5cc50980250211 0x1482012c00502e2 0x196c0954055861e 0x145b482150012))) (q (q (w 0x4aa030c0230002 0x14000825f0052 0x29c01680610666 0xb4441a8055013a) (w 0x3fc05d86950752 0x114014c02300ae 0xe1c2ab402d8066 0x1a5c3a080570e9e)) (q (w 0xcc07f802d0d6a 0x32c455830a808b 0xb4404a830f106a 0x1f6c02b86950752) (w 0x9604c802480ab 0xcc07f802300aa 0xba2016c02d008a 0x2bec002812b038a)))) (q (q (q (w 0x401680210372 0x94019c02304be 0xd404d864a804b 0x15c000818d0fe2) (w 0xb400280250042 0xb401080330052 0x186c3e6802a804b 0x18c49d81088053)) (q (w 0xae01280051306 0x14449d808b0075 0x940628983000a 0xce0a887bc805b) (w 0xd63438bd71109 0x140478129001d 0x161401886dc8077 0x14a401240198032))) (q (q (w 0x4c01d8b988063 0x1406b81290062 0x17fc070803e8027 0x85401886f31096) (w 0x4c04780910002 0x112a01fc0570046 0x1b940dc84510052 0xeb436986dd0dd2)) (q (w 0x8c232803f0002 0x96402440298432 0x4c01fc093004a 0x4e10c802900ae) (w 0x87436e892b0fed 0x6408380b70006 0x427f85611066 0x15c00280230732)))))) (q (q (q (q (q (w 0xc401d81088007 0x264c02786dc8033 0x2dc4a6821d0672 0x16c427f89c500a6) (w 0x8c0018021094e 0xfc00280190026 0x1b72001c2190006 0x158400685190c26)) (q (w 0x179427f86010086 0x8c00080031432 0x10c595401380ae 0x17a001c0030026) (w 0x72009c025042a 0xc02b80170036 0x13fc41d8b9a802f 0x643e883bc8033))) (q (q (w 0x40708077009a 0x8c00b81fb0042 0xda00cc219002f 0x23200dc00100ae) (w 0x171200ec1c5020e 0xa636e866f063e 0xa430982c50e81 0xc27f85611076)) (q (w 0x400c8a1900ae 0xc02c80168007 0x5e05d80038032 0x20cc017809d1275) (w 0x94062898309fe 0x6c0018057002e 0x6600180ff002e 0xac028893b0095)))) (q (q (q (w 0x6e01280c51306 0x8c1a780330d15 0x1c9c00d885903c6 0x400c8021002e) (w 0x5e00180ff00ae 0x47402d80470211 0x144c1802d01de 0xc0128017042e)) (q (w 0x15240e2812a8033 0x146433f8a6b00d2 0x15c27f8833001a 0x8c002800101fe) (w 0xc00b82170032 0x6e12c8024801b 0x3400d815914d5 0x3fc00b82170032))) (q (q (w 0xc8408840038006 0x63433a87490e9a 0x1400185ad00f2 0x16b450c8143004a) (w 0x160008003004a 0xc01284790025 0x286400f400d800a 0xc0068001000a)) (q (w 0x40a186d2800b 0x740514013801a 0x3840008a19041a 0x3400980050042) (w 0xaa006c0bb000b 0x3c25d8a1d13ca 0x9412c813b042a 0x1a2a009c00d000a))))) (q (q (q (q (w 0x41418923006a 0x5e012801304ba 0xde402084570181 0x70c18688e50a92) (w 0x248c27f89c51076 0xa0c3ea837d081a 0x1a5403283f905ca 0x3425a80ff00ae)) (q (w 0x5c01984a70b42 0xc002801304ba 0x2001c001004a 0x1d22006c01700d2) (w 0x5c00680031706 0x1822001c4ff1076 0x24013803900a2 0x40018217001e))) (q (q (w 0x4c00280c504b2 0xe0058001804a 0x2002c2a30001 0x5400040098022) (w 0x3615080008017 0x24001800b00b9 0x28c2b080888013 0x41c39e80e109fe)) (q (w 0x3400086d90792 0x1c0514005800a 0x1cf400086d901c2 0x1992003c0010492) (w 0x1dd408180670762 0x143b480070266 0x1600180010db2 0x232000c03d0001)))) (q (w 0x14000805700c6 0x30012 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h39 h43 h51 h55 h59 h61 h80 h91 h94 h95 h96 h107 h123 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u92 := (R (R u96 (R (R (R Z1655 u80 80) u94 94) u95 95) 96) u128 128)
  have u88 := (R (R u96 (R (R (R Z1656 u80 80) u94 94) u95 95) 96) u128 128)
  have u34 := Z1712
  have u98 := Z1713
  have u35 := (R u51 (R u43 (R u39 Z1763 39) 43) 51)
  have u103 := (R u39 Z1958 39)
  have u115 := (R u51 Z2594 51)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u84 := (R u92 (R u88 (R u82 Z1007 82) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have u47 := (R u63 (R u43 (R u39 Z2399 39) 43) 63)
  have good : Claims4 f s2575020 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z1153 u24 24) u55 55),Z2374,Z3758⟩,⟨Z334,Z1507,(R Z2749 u119 119),Z3910⟩,⟨(R u92 Z601 92),(R u98 Z1948 98),Z3017,Z3999⟩,⟨Z784,(R u43 Z2226 43),Z3463,Z4102⟩⟩,⟨⟨(R u65 Z115 65),Z1239,(R (R Z2482 u111 111) u128 128),Z3801⟩,⟨(R u1 Z421 1),(R u98 (R u65 Z1692 65) 98),Z2793,Z3933⟩,⟨Z645,(R u39 Z2021 39),Z3194,Z4018⟩,⟨(R u18 (R Z900 u2 2) 18),Z2269,Z3543,Z4143⟩⟩,⟨⟨(R u1 Z213 1),(R u18 Z1297 18),(R u98 (R u82 Z2583 82) 98),Z3842⟩,⟨Z491,(R u34 Z1811 34),Z2922,Z3954⟩,⟨Z666,(R u43 Z2077 43),(R u63 (R (R (R (R Z3247 u47 47) u55 55) u59 59) u61 61) 63),(R Z4041 u91 91)⟩,⟨(R u18 Z974 18),(R (R Z2323 u111 111) u125 125),Z3635,Z4165⟩⟩,⟨⟨Z300,Z1447,Z2690,Z3882⟩,⟨(R u43 Z531 43),(R Z1900 u103 103),Z2966,Z3974⟩,⟨Z735,(R u98 Z2148 98),Z3337,Z4062⟩,⟨Z1065,Z2344,Z3706,Z1065⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1181 u95 95) u119 119),Z2380,Z3763⟩,⟨(R Z349 u103 103),Z1519,Z2755,Z3915⟩,⟨Z619,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3085,Z4004⟩,⟨Z792,(R u43 Z2231 43),Z3471,Z4128⟩⟩,⟨⟨Z146,Z1251,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3816⟩,⟨(R u65 Z437 65),(R u98 Z1730 98),Z2805,Z3938⟩,⟨Z650,Z2051,(R Z3198 u61 61),Z4025⟩,⟨(R u82 Z912 82),(R Z2273 u107 107),Z3574,Z4147⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1323 82),(R (R (R u51 Z2616 51) u55 55) u59 59),Z3859⟩,⟨(R Z510 u66 66),(R u98 Z1838 98),(R (R Z2935 u59 59) u61 61),Z3959⟩,⟨Z704,Z2109,(R u63 Z3269 63),(R Z4046 u91 91)⟩,⟨Z1032,(R (R Z2328 u111 111) u125 125),Z3652,Z1032⟩⟩,⟨⟨(R u39 Z310 39),(R Z1469 u61 61),Z2707,Z3886⟩,⟨Z543,(R u34 Z1910 34),Z2978,Z3979⟩,⟨(R Z750 u47 47),(R u98 Z2158 98),Z3353,Z4084⟩,⟨Z1074,Z2357,Z3721,Z1074⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u96 (R u88 Z1217 88) 96),Z2450,Z3774⟩,⟨(R u88 Z382 88),(R u63 Z1568 63),Z2768,Z3919⟩,⟨Z627,(R u39 Z2013 39),(R (R Z3096 u28 28) u59 59),Z4010⟩,⟨(R u18 (R u1 Z833 1) 18),Z2242,Z3515,Z4132⟩⟩,⟨⟨Z174,Z1267,(R Z2537 u115 115),Z3829⟩,⟨(R u65 Z447 65),(R u98 Z1736 98),(R (R Z2881 u24 24) u55 55),Z3942⟩,⟨Z656,Z2056,Z3220,Z4030⟩,⟨Z922,Z2285,Z3579,Z4152⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1363 u28 28) u59 59),(R u51 Z2652 51),Z3868⟩,⟨Z520,(R u39 Z1854 39),(R u123 Z2942 123),Z3963⟩,⟨(R Z719 u80 80),Z2117,Z3318,Z4051⟩,⟨Z1044,Z2332,Z3682,Z1044⟩⟩,⟨⟨Z317,Z1490,(R (R Z2722 u55 55) u61 61),Z3899⟩,⟨(R (R Z564 u91 91) u107 107),(R u34 Z1917 34),Z2997,(R Z3983 u91 91)⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z2166,Z3415,Z4089⟩,⟨(R u18 Z1094 18),Z2362,Z3733,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨Z88,(R u96 (R u88 Z1228 88) 96),(R Z2458 u47 47),Z3789⟩,⟨(R Z401 u80 80),(R u63 Z1573 63),Z2782,Z3924⟩,⟨Z632,(R u39 Z2017 39),(R u123 (R u92 Z3107 92) 123),Z4014⟩,⟨(R u82 (R u65 Z859 65) 82),Z2262,Z3538,Z4137⟩⟩,⟨⟨(R u1 Z206 1),(R Z1283 u91 91),(R u34 (R u18 Z2557 18) 34),Z3833⟩,⟨Z455,(R u98 Z1742 98),(R u88 Z2901 88),Z3948⟩,⟨Z660,Z2064,(R (R (R Z3227 u94 94) u125 125) u128 128),(R Z4034 u91 91)⟩,⟨(R u51 Z935 51),(R (R Z2300 u47 47) u61 61),Z3603,Z4161⟩⟩,⟨⟨Z275,(R u96 (R u92 Z1432 92) 96),(R u51 Z2656 51),Z3877⟩,⟨(R u43 Z525 43),(R u39 Z1868 39),(R u123 Z2953 123),Z3968⟩,⟨(R (R Z723 u80 80) u94 94),(R u34 Z2128 34),Z3327,Z4057⟩,⟨Z1057,Z2339,Z3688,Z1057⟩⟩,⟨⟨Z328,(R (R (R Z1497 u94 94) u95 95) u125 125),Z2733,Z3904⟩,⟨(R Z589 u28 28),(R u98 Z1937 98),Z3010,Z3990⟩,⟨Z778,(R (R (R u43 (R Z2195 u35 35) 43) u47 47) u59 59),Z3437,Z4096⟩,⟨(R u88 (R u82 Z1115 82) 88),Z2368,Z3739,(R u88 (R u82 Z1115 82) 88)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1154 u24 24) u55 55),Z2376,Z3760⟩,⟨Z340,Z1508,(R (R Z2750 u119 119) u125 125),Z3911⟩,⟨(R u92 Z607 92),(R u98 Z1949 98),(R u127 (R u123 Z3045 123) 127),Z4000⟩,⟨Z786,(R u43 Z2228 43),Z3464,Z4124⟩⟩,⟨⟨(R u65 Z116 65),Z1242,(R (R Z2483 u80 80) u111 111),Z3803⟩,⟨(R u1 Z423 1),(R u98 (R u65 Z1694 65) 98),Z2794,Z3935⟩,⟨Z646,Z2025,Z3195,Z4020⟩,⟨(R u82 Z902 82),(R Z2270 u107 107),Z3553,Z4144⟩⟩,⟨⟨(R u65 Z221 65),(R u18 Z1306 18),(R u98 (R u82 Z2586 82) 98),Z3848⟩,⟨Z497,(R u34 Z1813 34),Z2932,Z3956⟩,⟨Z669,(R u43 Z2080 43),(R u63 Z3265 63),(R Z4042 u91 91)⟩,⟨(R (R Z995 u24 24) u28 28),(R Z2324 u111 111),Z3637,Z4166⟩⟩,⟨⟨(R u39 Z307 39),Z1453,(R (R Z2697 u84 84) u115 115),Z3883⟩,⟨(R u43 Z532 43),(R Z1901 u103 103),Z2968,Z3976⟩,⟨(R Z747 u47 47),(R u98 Z2152 98),Z3339,Z4063⟩,⟨Z1069,Z2345,Z3716,Z1069⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u96 (R u88 Z1210 88) 96),Z2381,Z3764⟩,⟨Z353,Z1520,Z2756,Z3916⟩,⟨Z620,(R (R (R u39 (R Z1983 u35 35) 39) u47 47) u55 55),(R Z3092 u59 59),Z4007⟩,⟨Z795,(R u43 Z2233 43),Z3488,Z4129⟩⟩,⟨⟨Z158,Z1254,Z2488,Z3823⟩,⟨(R u65 Z440 65),(R u98 Z1731 98),Z2859,Z3939⟩,⟨Z651,Z2052,(R Z3199 u61 61),Z4026⟩,⟨(R u82 Z914 82),(R Z2274 u107 107),Z3575,Z4148⟩⟩,⟨⟨(R u65 Z232 65),(R u92 (R u82 Z1328 82) 92),(R (R (R u51 (R Z2619 u35 35) 51) u55 55) u59 59),Z3860⟩,⟨Z512,(R u98 Z1839 98),(R (R Z2938 u59 59) u61 61),Z3960⟩,⟨Z706,(R Z2111 u107 107),(R u63 Z3270 63),(R Z4047 u91 91)⟩,⟨Z1037,Z2329,Z3661,Z1037⟩⟩,⟨⟨Z314,(R Z1470 u61 61),Z2710,Z3895⟩,⟨(R (R Z561 u91 91) u107 107),(R u34 Z1911 34),Z2989,Z3980⟩,⟨Z761,(R u98 Z2160 98),Z3395,Z4085⟩,⟨Z1076,Z2358,Z3722,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u88 Z1218 88),Z2453,Z3784⟩,⟨Z386,(R u63 Z1569 63),Z2776,Z3921⟩,⟨Z628,(R u39 Z2014 39),(R u123 Z3100 123),Z4011⟩,⟨(R u18 (R u1 Z836 1) 18),Z2243,Z3517,Z4133⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),Z1268,(R Z2538 u115 115),Z3830⟩,⟨(R u65 Z449 65),(R u98 Z1737 98),(R (R Z2883 u24 24) u55 55),Z3943⟩,⟨Z657,Z2057,(R (R Z3224 u125 125) u128 128),Z4031⟩,⟨(R u51 Z924 51),Z2294,Z3591,Z4158⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1364 u28 28) u59 59),(R u51 Z2653 51),Z3873⟩,⟨(R u43 Z521 43),(R u39 Z1855 39),Z2946,(R Z3964 u91 91)⟩,⟨(R (R Z720 u80 80) u94 94),(R u34 Z2119 34),Z3319,Z4052⟩,⟨Z1046,Z2333,Z3683,Z1046⟩⟩,⟨⟨(R u39 Z318 39),(R (R Z1494 u94 94) u95 95),(R (R Z2724 u55 55) u61 61),Z3900⟩,⟨Z565,(R u34 Z1922 34),Z2998,(R Z3984 u91 91)⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u43 Z2174 43),Z3418,Z4090⟩,⟨(R u88 (R u82 Z1103 82) 88),Z2363,Z3735,(R u88 (R u82 Z1103 82) 88)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u88 (R Z1231 u84 84) 88),(R Z2459 u47 47),Z3791⟩,⟨Z406,(R u34 (R u1 Z1666 1) 34),Z2783,Z3927⟩,⟨Z633,(R u39 Z2018 39),Z3111,Z4015⟩,⟨(R u82 (R u65 Z862 65) 82),Z2266,Z3539,Z4138⟩⟩,⟨⟨(R u1 Z207 1),(R Z1285 u91 91),(R u34 (R u18 Z2560 18) 34),Z3835⟩,⟨Z460,(R u98 (R Z1745 u66 66) 98),(R (R Z2906 u119 119) u128 128),Z3951⟩,⟨Z663,(R u43 Z2065 43),(R (R Z3228 u94 94) u125 125),(R Z4036 u91 91)⟩,⟨(R u51 Z936 51),(R (R Z2302 u47 47) u61 61),Z3613,Z4162⟩⟩,⟨⟨Z287,(R u96 (R u92 Z1433 92) 96),Z2664,Z3878⟩,⟨(R u43 Z528 43),Z1877,(R u123 Z2954 123),Z3971⟩,⟨Z724,(R u34 Z2131 34),Z3328,Z4058⟩,⟨Z1058,Z2341,Z3697,Z1058⟩⟩,⟨⟨Z329,(R (R Z1498 u94 94) u125 125),Z2745,Z3905⟩,⟨(R Z590 u28 28),(R u98 Z1942 98),Z3012,Z3992⟩,⟨Z779,(R (R (R u43 (R Z2196 u35 35) 43) u47 47) u59 59),Z3439,Z4097⟩,⟨Z1129,Z2369,Z3741,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1155 u55 55),Z2378,Z3761⟩,⟨Z343,Z1509,(R (R Z2752 u119 119) u125 125),Z3913⟩,⟨(R Z613 u80 80),(R u39 Z1962 39),(R u123 (R (R (R Z3068 u91 91) u107 107) u115 115) 123),Z4002⟩,⟨Z788,(R u43 Z2229 43),Z3465,Z4125⟩⟩,⟨⟨(R u65 Z125 65),Z1247,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3806⟩,⟨(R u1 Z424 1),(R u98 (R u65 Z1695 65) 98),Z2802,Z3936⟩,⟨Z647,Z2028,Z3196,Z4021⟩,⟨(R u82 Z903 82),(R Z2271 u107 107),Z3560,Z4145⟩⟩,⟨⟨(R u65 Z225 65),(R u92 (R u82 Z1316 82) 92),(R u98 (R u82 Z2587 82) 98),Z3854⟩,⟨Z498,(R Z1824 u35 35),(R (R Z2933 u59 59) u61 61),Z3957⟩,⟨Z671,Z2089,(R u63 Z3266 63),(R Z4043 u91 91)⟩,⟨Z1023,(R (R Z2325 u111 111) u125 125),Z3639,Z4167⟩⟩,⟨⟨Z308,Z1455,Z2700,Z3884⟩,⟨Z533,Z1905,Z2972,Z3977⟩,⟨(R Z748 u47 47),(R u98 Z2154 98),Z3341,Z4064⟩,⟨Z1070,Z2354,Z3718,Z1070⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u88 Z1212 88),Z2435,Z3765⟩,⟨(R Z377 u24 24),(R Z1526 u32 32),Z2762,Z3917⟩,⟨Z621,(R (R (R u39 (R Z1984 u35 35) 39) u47 47) u55 55),(R (R Z3093 u28 28) u59 59),Z4008⟩,⟨(R Z801 u32 32),Z2235,Z3495,Z4130⟩⟩,⟨⟨Z159,Z1259,(R u51 Z2499 51),Z3826⟩,⟨(R u65 Z443 65),(R u98 Z1732 98),Z2871,Z3940⟩,⟨Z653,Z2054,(R Z3200 u61 61),Z4027⟩,⟨(R (R u82 (R Z916 u66 66) 82) u84 84),Z2276,Z3577,Z4149⟩⟩,⟨⟨(R u65 Z233 65),(R u92 (R u82 Z1329 82) 92),(R (R (R u51 (R Z2620 u35 35) 51) u55 55) u59 59),Z3861⟩,⟨Z518,(R u98 Z1840 98),(R u123 Z2940 123),Z3961⟩,⟨Z715,(R Z2112 u107 107),(R u63 Z3272 63),(R Z4048 u91 91)⟩,⟨Z1038,Z2330,Z3670,Z1038⟩⟩,⟨⟨(R u39 Z315 39),(R Z1471 u61 61),Z2719,Z3896⟩,⟨(R (R Z562 u91 91) u107 107),(R u34 Z1912 34),Z2991,Z3981⟩,⟨(R (R Z771 u80 80) u95 95),(R u98 Z2161 98),Z3399,Z4086⟩,⟨(R u18 Z1081 18),Z2359,Z3724,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u96 (R u88 Z1222 88) 96),(R Z2456 u47 47),Z3786⟩,⟨(R u88 Z389 88),(R u63 Z1571 63),Z2779,Z3922⟩,⟨Z630,(R u39 Z2015 39),(R u123 (R u92 Z3101 92) 123),Z4012⟩,⟨(R u18 (R u1 Z838 1) 18),Z2249,Z3524,Z4134⟩⟩,⟨⟨Z194,Z1280,Z2541,Z3831⟩,⟨(R u65 Z450 65),(R u98 Z1739 98),(R (R Z2884 u24 24) u55 55),(R Z3944 u91 91)⟩,⟨Z658,(R Z2059 u103 103),(R (R (R Z3225 u94 94) u125 125) u128 128),Z4032⟩,⟨(R u51 Z926 51),(R (R Z2297 u47 47) u61 61),Z3595,Z4159⟩⟩,⟨⟨Z249,(R (R Z1366 u28 28) u59 59),(R u51 Z2654 51),Z3874⟩,⟨(R u43 Z522 43),(R u39 Z1866 39),Z2947,Z3965⟩,⟨(R (R Z721 u80 80) u94 94),(R u34 Z2122 34),Z3323,Z4055⟩,⟨Z1051,Z2335,Z3684,Z1051⟩⟩,⟨⟨(R u39 Z319 39),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R Z2726 u55 55) u61 61),(R Z3901 u91 91)⟩,⟨Z574,(R u98 Z1932 98),Z3001,Z3985⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R (R (R u43 (R Z2191 u35 35) 43) u47 47) u59 59),Z3427,Z4094⟩,⟨(R u82 Z1109 82),Z2365,Z3737,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1235,(R Z2460 u47 47),Z3795⟩,⟨(R u1 Z417 1),(R u34 (R u1 Z1668 1) 34),Z2787,Z3930⟩,⟨Z634,(R u39 Z2019 39),(R u92 Z3113 92),Z4016⟩,⟨(R u82 (R u65 Z864 65) 82),Z2267,Z3540,Z4139⟩⟩,⟨⟨(R u1 Z211 1),Z1288,(R u34 (R u18 Z2561 18) 34),Z3837⟩,⟨Z472,Z1799,Z2912,Z3952⟩,⟨Z664,(R u43 Z2067 43),(R (R Z3229 u94 94) u128 128),(R Z4037 u91 91)⟩,⟨(R u51 Z937 51),Z2309,Z3620,Z4163⟩⟩,⟨⟨(R Z296 u66 66),(R u96 (R u92 Z1439 92) 96),Z2665,Z3880⟩,⟨Z529,Z1886,(R Z2963 u125 125),Z3972⟩,⟨Z726,(R u34 Z2134 34),Z3333,Z4060⟩,⟨Z1063,Z2342,Z3703,Z1063⟩⟩,⟨⟨Z331,(R (R Z1499 u95 95) u125 125),(R (R Z2747 u119 119) u125 125),Z3908⟩,⟨(R u92 Z594 92),(R u98 Z1943 98),Z3013,Z3997⟩,⟨Z781,Z2223,Z3460,Z4098⟩,⟨Z1141,Z2370,Z3745,Z1141⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u88 Z1158 88),Z2379,Z3762⟩,⟨(R Z348 u103 103),Z1510,Z2753,Z3914⟩,⟨Z618,(R (R (R u39 (R Z1979 u35 35) 39) u47 47) u55 55),Z3071,Z4003⟩,⟨Z790,(R u43 Z2230 43),Z3467,Z4126⟩⟩,⟨⟨(R u65 Z128 65),Z1248,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3813⟩,⟨(R u65 Z434 65),(R u34 (R Z1729 u2 2) 34),Z2804,Z3937⟩,⟨Z648,Z2031,Z3197,Z4024⟩,⟨(R u82 Z910 82),(R Z2272 u107 107),Z3572,Z4146⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1322 82),(R (R (R u51 (R Z2615 u35 35) 51) u55 55) u59 59),Z3858⟩,⟨(R Z509 u66 66),(R u98 Z1836 98),(R (R Z2934 u59 59) u61 61),Z3958⟩,⟨Z674,Z2096,(R u63 Z3267 63),(R Z4045 u91 91)⟩,⟨Z1025,(R (R Z2326 u111 111) u125 125),Z3641,Z1025⟩⟩,⟨⟨(R u39 Z309 39),Z1464,Z2706,Z3885⟩,⟨Z539,(R u34 Z1906 34),Z2977,Z3978⟩,⟨(R Z749 u47 47),(R u98 Z2157 98),Z3352,Z4083⟩,⟨Z1072,Z2356,Z3719,Z1072⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u96 (R u88 Z1216 88) 96),Z2446,Z3773⟩,⟨(R Z378 u24 24),(R u63 Z1566 63),Z2767,Z3918⟩,⟨Z622,Z2011,(R (R Z3094 u28 28) u59 59),Z4009⟩,⟨Z830,Z2240,Z3496,Z4131⟩⟩,⟨⟨(R Z164 u2 2),Z1260,Z2513,Z3828⟩,⟨(R u65 Z446 65),(R u98 Z1735 98),(R Z2880 u55 55),Z3941⟩,⟨Z654,Z2055,(R Z3201 u61 61),Z4029⟩,⟨Z917,Z2281,Z3578,Z4150⟩⟩,⟨⟨(R u65 Z237 65),Z1358,Z2647,Z3866⟩,⟨(R u43 Z519 43),Z1852,(R u123 Z2941 123),Z3962⟩,⟨(R (R Z718 u80 80) u94 94),(R Z2114 u107 107),Z3317,(R Z4049 u91 91)⟩,⟨Z1043,Z2331,Z3680,Z1043⟩⟩,⟨⟨(R u39 Z316 39),(R Z1473 u61 61),(R (R Z2721 u55 55) u61 61),Z3897⟩,⟨(R (R Z563 u91 91) u107 107),(R u34 Z1916 34),Z2992,Z3982⟩,⟨(R (R Z772 u80 80) u111 111),(R u98 Z2163 98),Z3412,Z4088⟩,⟨(R u18 Z1083 18),Z2361,Z3725,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u96 (R u88 Z1223 88) 96),(R Z2457 u47 47),Z3787⟩,⟨(R u88 Z395 88),(R u63 Z1572 63),Z2781,(R Z3923 u91 91)⟩,⟨Z631,(R u39 Z2016 39),(R u123 Z3105 123),Z4013⟩,⟨(R u18 (R u1 Z840 1) 18),Z2261,Z3536,Z4136⟩⟩,⟨⟨(R u1 Z205 1),(R Z1282 u91 91),(R u34 (R u18 Z2551 18) 34),Z3832⟩,⟨(R u65 Z452 65),(R u98 Z1740 98),(R u88 Z2898 88),Z3945⟩,⟨Z659,(R Z2060 u103 103),(R (R (R Z3226 u94 94) u125 125) u128 128),Z4033⟩,⟨Z934,(R (R Z2299 u47 47) u61 61),Z3596,Z4160⟩⟩,⟨⟨Z261,(R Z1367 u59 59),(R u51 Z2655 51),Z3875⟩,⟨Z524,(R u39 Z1867 39),(R u123 Z2952 123),Z3967⟩,⟨(R Z722 u94 94),(R u34 Z2125 34),Z3325,Z4056⟩,⟨Z1053,Z2337,Z3686,Z1053⟩⟩,⟨⟨(R u39 Z320 39),(R (R (R Z1496 u94 94) u95 95) u125 125),Z2732,Z3902⟩,⟨(R Z588 u28 28),(R u98 Z1936 98),Z3004,Z3986⟩,⟨(R (R Z776 u95 95) u111 111),(R (R (R u43 Z2193 43) u47 47) u59 59),Z3432,Z4095⟩,⟨(R u88 (R u82 Z1114 82) 88),Z2367,Z3738,(R u88 (R u82 Z1114 82) 88)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1236,Z2472,Z3799⟩,⟨(R u1 Z420 1),(R u34 (R u1 Z1669 1) 34),Z2788,Z3931⟩,⟨Z638,(R u39 Z2020 39),Z3177,(R Z4017 u91 91)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2268,Z3542,Z4140⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1293 18),(R u98 (R u82 Z2577 82) 98),Z3840⟩,⟨(R Z484 u2 2),(R u34 Z1810 34),Z2920,Z3953⟩,⟨Z665,(R u43 Z2076 43),(R u63 Z3236 63),(R Z4040 u91 91)⟩,⟨(R (R (R Z967 u84 84) u91 91) u115 115),Z2311,Z3632,Z4164⟩⟩,⟨⟨(R Z298 u66 66),(R u92 (R (R Z1444 u84 84) u91 91) 92),Z2673,Z3881⟩,⟨(R u43 Z530 43),Z1898,Z2965,Z3973⟩,⟨Z729,(R u98 Z2145 98),Z3335,Z4061⟩,⟨Z1064,Z2343,Z3704,Z1064⟩⟩,⟨⟨Z332,Z1506,(R (R Z2748 u119 119) u125 125),Z3909⟩,⟨Z595,(R u98 Z1944 98),Z3015,Z3998⟩,⟨Z782,(R u43 Z2224 43),Z3462,Z4100⟩,⟨(R (R Z1151 u24 24) u55 55),Z2371,Z3756,(R (R Z1151 u24 24) u55 55)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
