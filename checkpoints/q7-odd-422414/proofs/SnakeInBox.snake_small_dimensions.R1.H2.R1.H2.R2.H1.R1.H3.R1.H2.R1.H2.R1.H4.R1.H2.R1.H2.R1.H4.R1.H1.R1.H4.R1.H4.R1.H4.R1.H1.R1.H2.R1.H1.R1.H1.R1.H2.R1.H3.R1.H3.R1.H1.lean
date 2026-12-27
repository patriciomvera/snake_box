import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 16643981347) (lf 155655) (lf 155655)) (lf 1384489) (lf 6510223433) (lf 16443613373)) (node (node (lf 2080497675) (lf 15369764960) (lf 2080497675) (lf 2080497675)) (lf 62125695688721) (lf 14430150809) (lf 3424567)) (node (lf 100615582834835) (lf 136901614297241) (lf 133606435250403) (lf 3342697)) (node (lf 846764701413228684) (lf 6912925767) (lf 16175177963) (lf 10201096216))) (node (node (node (lf 4765048839) (lf 12214362166) (lf 4765048839) (lf 4765048839)) (lf 58827026571307) (lf 1008921229187940496) (lf 3187075)) (node (node (lf 97316511015053) (lf 131956831289446) (lf 97316511015053) (lf 97316511015053)) (lf 32439284441139) (lf 1117010369560772760) (lf 3547567)) (node (lf 10268893333) (lf 103916399648939) (lf 1612345848116068390) (lf 3539313)) (node (lf 88521357631641) (lf 15638012103) (lf 13577380161132188991536) (lf 10469531676))) (node (node (node (lf 1138699) (lf 15369453626) (lf 1138699) (lf 1138699)) (lf 3288703019) (lf 118211795902611) (lf 3490073)) (node (lf 10403094675) (lf 133603213598867) (lf 120410617757850) (lf 3359063)) (node (lf 50029859659787) (lf 12685058205) (lf 66528037642313) (lf 3219847)) (node (lf 417827) (lf 120410282221707) (lf 134706483716307) (lf 117658348077086))) (node (node (node (lf 86321394720907) (lf 14362124374) (lf 86321394720907) (lf 86321394720907)) (lf 26941189349391) (lf 1745107) (lf 3309863)) (node (lf 954862087250813074) (lf 12685058197) (lf 778327) (lf 3473761)) (node (lf 102815008776331) (lf 614467) (lf 1630362445917470794) (lf 9664225296)) (node (lf 56628003282983) (lf 14027432077) (lf 136905641320629) (lf 14362001443)))) (node (node (node (node (lf 1335431) (lf 11677491246) (lf 1335431) (lf 1335431)) (lf 7046832169) (lf 6510223377) (lf 1933500)) (node (node (lf 3154239495) (lf 133055940280416) (lf 3154239495) (lf 3154239495)) (lf 7583703057) (lf 16711868617) (lf 3359035)) (node (lf 118208171548823) (lf 1531963) (lf 827491) (lf 3457387)) (node (lf 17044242358287) (lf 127008023060679) (lf 15906726061) (lf 10201374744))) (node (node (node (lf 11208351879) (lf 12214640694) (lf 11208351879) (lf 11208351879)) (lf 58827026554891) (lf 63227757764691) (lf 3285391)) (node (node (lf 7674638247921714299016) (lf 133056611369066) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 32439284424723) (lf 51133398278171) (lf 3342661)) (node (lf 6789122479188201341064) (lf 12550758555) (lf 128108608413863) (lf 3506547)) (node (lf 123705863954585) (lf 14027399305) (lf 132507057660081) (lf 10469810204))) (node (node (node (lf 2885902347) (lf 133053390143546) (lf 2885902347) (lf 2885902347)) (lf 7315267629) (lf 133605361377491) (lf 3408159)) (node (lf 12013723795) (lf 8929061901273685835922) (lf 51133398294557) (lf 3490135)) (node (lf 85232590957988797898440714) (lf 1532079) (lf 136905372803303) (lf 3408255)) (node (lf 1466531) (lf 128656552321162) (lf 134156727894226) (lf 15369224222))) (node (node (node (lf 112711552868493) (lf 131955757547606) (lf 112711552868493) (lf 112711552868493)) (lf 1360113478899384334) (lf 1761367) (lf 3359023)) (node (lf 47830433718291) (lf 1396146124410372118) (lf 70925010313297) (lf 3162467)) (node (lf 120409073868939) (lf 827477) (lf 130307900334283) (lf 9664503824)) (node (lf 56628003266567) (lf 5436399631) (lf 16712114357) (lf 15033172003)))) (node (node (node (node (lf 89070240874630) (lf 11677769774) (lf 89070240874630) (lf 89070240874630)) (lf 15637749927) (lf 132506252353741) (lf 25636634718)) (node (node (lf 96216999387271) (lf 15704342629) (lf 96216999387271) (lf 96216999387271)) (lf 97318524493969) (lf 15101239449) (lf 3522875)) (node (lf 118209782145171) (lf 32439015923739) (lf 1876195) (lf 3244397)) (node (lf 1288081172555055126) (lf 117661167575174) (lf 15906480301) (lf 131951596797976))) (node (node (node (lf 84122371432583) (lf 131953610063926) (lf 84122371432583) (lf 84122371432583)) (lf 90068884532266470469812234) (lf 50033618214931) (lf 3449251)) (node (node (lf 1204243) (lf 136355683172466) (lf 1204243) (lf 1204243)) (lf 92484965266054652776169490) (lf 12765570287955625000986) (lf 3408207)) (node (lf 32437673631771) (lf 4094124077) (lf 1044962122311188646) (lf 3342709)) (node (lf 123705863938193) (lf 1663051) (lf 132506990543024) (lf 133051376877596))) (node (node (node (lf 13624254603) (lf 15033172035) (lf 13624254603) (lf 13624254603)) (lf 15906218155) (lf 981902380739747986) (lf 3522847)) (node (lf 14161436819) (lf 4094074901) (lf 6510338139) (lf 3440987)) (node (lf 120407194837147) (lf 1433759) (lf 136904835915945) (lf 3539327)) (node (lf 1417385) (lf 7315497035) (lf 2007157) (lf 133051511095326))) (node (node (node (lf 1171471) (lf 14630559834) (lf 1171471) (lf 1171471)) (lf 11745452199) (lf 1540282755446259734) (lf 3506479)) (node (lf 47832447000599) (lf 1396146124410372118) (lf 1585337444088922192) (lf 3408231)) (node (lf 51131384569877) (lf 1876169) (lf 129758144512170) (lf 133050571571216)) (node (lf 88859811120682653817520134) (lf 1504253957957566534) (lf 1693423836756607080) (lf 15435874339)))) (node (node (node (node (lf 2617368583) (lf 131953073193006) (lf 2617368583) (lf 2617368583)) (lf 15637749897) (lf 123709085524113) (lf 8657969249)) (node (node (lf 1187857) (lf 16242221170) (lf 1187857) (lf 1187857)) (lf 132503030800529) (lf 16711950489) (lf 3440961)) (node (lf 1253401) (lf 1414162721943142426) (lf 1892455) (lf 3375473)) (node (lf 10805829787) (lf 7047028807) (lf 62129722695729) (lf 10469269532))) (node (node (node (lf 92919001391241) (lf 117660227125306) (lf 92919001391241) (lf 92919001391241)) (lf 129204361715851) (lf 102158438002440724053245970) (lf 3383707)) (node (lf 5570224147) (lf 133603213615283) (lf 14698561738) (lf 3162451)) (node (lf 50031738724379) (lf 103916399665309) (lf 66528037642343) (lf 3449251)) (node (lf 1008894837821472912) (lf 7181262859) (lf 1666395641519816786) (lf 95668115193886))) (node (node (node (lf 11476885643) (lf 16241279043) (lf 11476885643) (lf 11476885643)) (lf 15906349229) (lf 6241820755) (lf 3309861)) (node (lf 99516339626131) (lf 12685058227) (lf 6510338079) (lf 3342685)) (node (lf 120407060603019) (lf 21475885116) (lf 8855486620552901755048) (lf 9663963152)) (node (lf 1876149) (lf 14027432139) (lf 13724904574675183108148) (lf 12214255651))) (node (node (node (lf 25840603766799) (lf 131956025983066) (lf 25840603766799) (lf 25840603766799)) (lf 3288719405) (lf 118211661586583) (lf 3277107)) (node (lf 30238650327047) (lf 101717107974297) (lf 63229100089443) (lf 3539303)) (node (lf 103914386186381) (lf 125358554317000) (lf 62129722712141) (lf 10939990040)) (node (lf 127005875364007) (lf 1504253957554880526) (lf 1693423836756607080) (lf 16107044899))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16644333688) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3288670247) (lf 7583965257) (lf 1999084)) (node (node (lf 3154239499) (lf 126458870415456) (lf 3154239499) (lf 3154239499)) (lf 7583703085) (lf 15101255881) (lf 3473719)) (node (lf 118207768879251) (lf 136901614182553) (lf 1053968771944571042) (lf 3359083)) (node (lf 846763051944411276) (lf 5839052807) (lf 132507057873101) (lf 117657945423896))) (node (node (node (lf 9597689991) (lf 117659958689846) (lf 9597689991) (lf 9597689991)) (lf 58827831877675) (lf 1080978823225868432) (lf 3195139)) (node (node (lf 114908697059469) (lf 133056342933606) (lf 114908697059469) (lf 114908697059469)) (lf 63225610018867) (lf 1117015867118911640) (lf 3178821)) (node (lf 10805780631) (lf 103916399648923) (lf 1612345298024710182) (lf 3359091)) (node (lf 88521357631633) (lf 13490512009) (lf 13577380161132188794928) (lf 117658213859356))) (node (node (node (lf 1812062219) (lf 126456320278586) (lf 1812062219) (lf 1812062219)) (lf 4094009387) (lf 133605361361107) (lf 3244315)) (node (lf 12013707411) (lf 6863008549520194945170) (lf 53332555817045) (lf 3408215)) (node (lf 50031738740763) (lf 12684992669) (lf 66528037642281) (lf 3416479)) (node (lf 811043) (lf 129206375243915) (lf 134706483716275) (lf 119857371365406))) (node (node (node (lf 112709673787531) (lf 15369683030) (lf 112709673787531) (lf 112709673787531)) (lf 26941189316623) (lf 16443416787) (lf 3162411)) (node (lf 1237015) (lf 16443220149) (lf 6376054815) (lf 3490145)) (node (lf 120407194820747) (lf 680003) (lf 1630362445917470762) (lf 117657408552976)) (node (lf 56628540153895) (lf 15906480269) (lf 16443662549) (lf 14362632278)))) (node (node (node (node (lf 1204363) (lf 117659421818926) (lf 1204363) (lf 1204363)) (lf 11879653543) (lf 7583965201) (lf 16376496316)) (node (node (lf 3154370575) (lf 136354475212896) (lf 3154370575) (lf 3154370575)) (lf 91882494582086001678942224) (lf 14430052505) (lf 3391803)) (node (lf 100615582834823) (lf 33539064487979) (lf 860261) (lf 3506539)) (node (lf 52228882915351) (lf 118210990497927) (lf 16175177933) (lf 15369175064))) (node (node (node (lf 13355835527) (lf 15369420854) (lf 13355835527) (lf 13355835527)) (lf 58827831861259) (lf 63228026200147) (lf 3293443)) (node (node (lf 7674638256168252850316) (lf 136355146301546) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 63225878470707) (lf 51133398212635) (lf 3211591)) (node (lf 1269787) (lf 846779546229620890) (lf 127008828350631) (lf 3539315)) (node (lf 123705863954577) (lf 1908937) (lf 132506789224625) (lf 126454307012636))) (node (node (node (lf 5033385995) (lf 136351925076026) (lf 5033385995) (lf 5033385995)) (lf 11879686315) (lf 120410953375891) (lf 3440927)) (node (lf 14161207443) (lf 1482805) (lf 53332555767837) (lf 3539287)) (node (lf 87421711769747) (lf 1532063) (lf 132506789404873) (lf 3441023)) (node (lf 1859747) (lf 1679437) (lf 134156727894194) (lf 126454441230366))) (node (node (node (lf 112711552966797) (lf 133055269191766) (lf 112711552966797) (lf 112711552966797)) (lf 1360112928808026126) (lf 47834326425623) (lf 3408175)) (node (lf 17044108140551) (lf 170427993702438) (lf 12987084341976450695248) (lf 3309923)) (node (lf 6862900449933387776138) (lf 11953940565911115726914) (lf 130307900334251) (lf 126453501706256)) (node (lf 56628540137479) (lf 6375956551) (lf 16443416757) (lf 15033720928)))) (node (node (node (node (lf 1105927) (lf 15369355310) (lf 1105927) (lf 1105927)) (lf 12416589993) (lf 123709085556881) (lf 8658034801)) (node (node (lf 96217938927759) (lf 16107044965) (lf 96217938927759) (lf 96217938927759)) (lf 132503030849705) (lf 16711852185) (lf 3277117)) (node (lf 118208171532423) (lf 1414163272303001642) (lf 1908965) (lf 3309933)) (node (lf 1288081172555055118) (lf 126457260597382) (lf 8855504637150434525356) (lf 133051108442136))) (node (node (node (lf 92918464454791) (lf 133053121708086) (lf 92918464454791) (lf 92918464454791)) (lf 129204361732267) (lf 63227757748243) (lf 3482023)) (node (lf 1812111379) (lf 92487031301390908245950482) (lf 12765570287955624935450) (lf 3457359)) (node (lf 50029859676187) (lf 4094124061) (lf 127558852591782) (lf 3252619)) (node (lf 123705863905425) (lf 6107537483) (lf 132506722107568) (lf 136349911810076))) (node (node (node (lf 10403045515) (lf 15435874371) (lf 10403045515) (lf 10403045515)) (lf 12685025453) (lf 1089988771796639890) (lf 3178789)) (node (lf 7748434236364146507923) (lf 7852236853) (lf 6510338139) (lf 3473755)) (node (lf 102814874558611) (lf 102266796621982) (lf 136905372803273) (lf 83572547584016)) (node (lf 1876137) (lf 6241787981) (lf 66528306159701) (lf 136350046027806))) (node (node (node (lf 17043571204107) (lf 15369715802) (lf 17043571204107) (lf 17043571204107)) (lf 11745452175) (lf 12617996332616565440534) (lf 3522863)) (node (lf 30238650327059) (lf 12416639155) (lf 15101206689) (lf 3424615)) (node (lf 10478164998020038557708) (lf 1745101) (lf 129758144315562) (lf 136349106503696)) (node (lf 127005338443943) (lf 12322848423588385046542) (lf 1693423836756607080) (lf 15436374118)))) (node (node (node (node (lf 4764852231) (lf 133052584837166) (lf 4764852231) (lf 4764852231)) (lf 8560118009301034123400) (lf 132505178546321) (lf 1056881)) (node (node (lf 26939175854089) (lf 16643981413) (lf 26939175854089) (lf 26939175854089)) (lf 797232803100295312) (lf 16711753881) (lf 3473729)) (node (lf 1261021641035644936) (lf 12685107379) (lf 56631493189671) (lf 3457393)) (node (lf 10671579287) (lf 7047094345) (lf 62129722499121) (lf 95667980976156))) (node (node (node (lf 110511187435657) (lf 119859250413626) (lf 110511187435657) (lf 110511187435657)) (lf 6862972516324592599178) (lf 102158438020455122562727954) (lf 3178765)) (node (lf 3422773267) (lf 133602810945683) (lf 120410617757850) (lf 3277139)) (node (lf 32437673615379) (lf 12685107381) (lf 62129454243913) (lf 3506553)) (node (lf 1335331) (lf 58829979607051) (lf 1666395641519816754) (lf 100066161770526))) (node (node (node (lf 13624369291) (lf 16643981379) (lf 13624369291) (lf 13624369291)) (lf 15906218125) (lf 7852433491) (lf 3326245)) (node (lf 117108525670547) (lf 16443154611) (lf 6376087639) (lf 3318163)) (node (lf 120409073885339) (lf 175930450870320) (lf 9150634525732254580904) (lf 95667175669776)) (node (lf 1026919682631073954) (lf 15906480331) (lf 13724918087123332661300) (lf 12215148598))) (node (node (node (lf 2080514063) (lf 133055537627226) (lf 2080514063) (lf 2080514063)) (lf 3288719401) (lf 118211594469526) (lf 3309875)) (node (lf 47830836371463) (lf 136901614297269) (lf 106993846205060452603936802) (lf 3178857)) (node (lf 6936696433977169445004) (lf 1630279) (lf 62129722712109) (lf 95667712540696)) (node (lf 127005338427527) (lf 1712209) (lf 16712114409) (lf 16107462768))))) (node (node (node (node (node (lf 1138823) (lf 100067235512366) (lf 1138823) (lf 1138823)) (lf 7046766631) (lf 5436416017) (lf 16376496316)) (node (node (lf 25840603750407) (lf 128657893703776) (lf 25840603750407) (lf 25840603750407)) (lf 3288670225) (lf 16711950551) (lf 3506487)) (node (lf 87421443301511) (lf 1116994424628740264) (lf 1089997568963535010) (lf 3391851)) (node (lf 846764701413179532) (lf 6912794631) (lf 132507057873069) (lf 119856968712216))) (node (node (node (lf 13355786375) (lf 119858981978166) (lf 13355786375) (lf 13355786375)) (lf 32438747488267) (lf 1728595) (lf 3227907)) (node (node (lf 6493974569610265067656) (lf 136354877866086) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 63225878454323) (lf 1794139) (lf 3227973)) (node (lf 10268893321) (lf 12550824107) (lf 128108608643271) (lf 3391859)) (node (lf 123705863954589) (lf 1712329) (lf 13577380161131920359472) (lf 119857237147676))) (node (node (node (lf 2885804043) (lf 128655343566906) (lf 2885804043) (lf 2885804043)) (lf 7315234859) (lf 120410819158163) (lf 3490077)) (node (lf 14161191059) (lf 8929061901273753084066) (lf 53332555817037) (lf 3424599)) (node (lf 50031738707987) (lf 851282596235411612) (lf 108807456308923179341512744) (lf 3359103)) (node (lf 1368227) (lf 129207314768011) (lf 134706483585203) (lf 123155906297886))) (node (node (node (lf 95118293082253) (lf 126458199326806) (lf 95118293082253) (lf 95118293082253)) (lf 1360113478899417126) (lf 2007253) (lf 3244331)) (node (lf 17044108140563) (lf 16443154581) (lf 778271) (lf 3514795)) (node (lf 120409073901723) (lf 811075) (lf 1630362445917274154) (lf 119856431841296)) (node (lf 30239724199943) (lf 1062963875027697804) (lf 16443662517) (lf 14630469667)))) (node (node (node (node (lf 1335435) (lf 119858445107246) (lf 1335435) (lf 1335435)) (lf 12416524455) (lf 62128917192777) (lf 16376496316)) (node (node (lf 87420906365067) (lf 15435874405) (lf 87420906365067) (lf 87420906365067)) (lf 97318524526737) (lf 16711868569) (lf 3440955)) (node (lf 118207768879239) (lf 33539064487963) (lf 893029) (lf 3539307)) (node (lf 52228882915343) (lf 127007083520135) (lf 16175177901) (lf 126454038577176))) (node (node (node (lf 13355901063) (lf 126456051843126) (lf 13355901063) (lf 13355901063)) (lf 90067113590792198824411146) (lf 63227623530515) (lf 3326211)) (node (node (lf 7674638256168252850312) (lf 133057014022256) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 63225610002451) (lf 52232909905947) (lf 3293515)) (node (lf 17044376608787) (lf 1548349) (lf 127558852821190) (lf 3228021)) (node (lf 88521223381137) (lf 1646729) (lf 132506990739664) (lf 128653330300956))) (node (node (node (lf 9597722763) (lf 14362001475) (lf 9597722763) (lf 9597722763)) (lf 12684992683) (lf 133605092909203) (lf 3473695)) (node (lf 12013756563) (lf 4094074931) (lf 53332555702301) (lf 3359067)) (node (lf 87421711769739) (lf 1499311) (lf 132506789404841) (lf 3473791)) (node (lf 10773348927599370633250) (lf 5436448843) (lf 134156727763122) (lf 128653464518686))) (node (node (node (lf 918828891648401546) (lf 136353804124246) (lf 918828891648401546) (lf 918828891648401546)) (lf 11879702699) (lf 1540282755446358086) (lf 3440943)) (node (lf 30238650343447) (lf 170427993702422) (lf 1585337444088922204) (lf 3342691)) (node (lf 8043618172539877081226) (lf 1679561) (lf 130307900137643) (lf 128652524994576)) (node (lf 88858040197222780681601030) (lf 6375956495) (lf 9150688575524852891828) (lf 1335397)))) (node (node (node (node (lf 1006706695) (lf 126455514972206) (lf 1006706695) (lf 1006706695)) (lf 15637815465) (lf 132505178579089) (lf 8658034785)) (node (node (lf 783705509597364358) (lf 16108003440) (lf 783705509597364358) (lf 783705509597364358)) (lf 132503030849681) (lf 16711950537) (lf 3350935)) (node (lf 118209782145159) (lf 1414163272303001626) (lf 1941733) (lf 3342701)) (node (lf 1288081172555022350) (lf 1646665) (lf 1974385) (lf 136349643374616))) (node (node (node (lf 110510650499207) (lf 136351656640566) (lf 110510650499207) (lf 110510650499207)) (lf 129205167038635) (lf 63228026183699) (lf 3514795)) (node (lf 1812127763) (lf 92487031319405306755432466) (lf 12765570287405265141786) (lf 3490127)) (node (lf 32437539397651) (lf 4094074909) (lf 127008761233574) (lf 3375481)) (node (lf 725166411895472272) (lf 7181393995) (lf 1085497268139327664) (lf 10603487262))) (node (node (node (lf 11476787339) (lf 15704342595) (lf 11476787339) (lf 11476787339)) (lf 15906250925) (lf 1089990970819895442) (lf 3195173)) (node (lf 46732801187861) (lf 7852171285) (lf 6510338135) (lf 3490139)) (node (lf 120407060603027) (lf 21475328048) (lf 136905372803241) (lf 85771570872336)) (node (lf 1482925) (lf 7315529805) (lf 66528306159669) (lf 11677319203))) (node (node (node (lf 1140973579) (lf 126458467762266) (lf 1140973579) (lf 1140973579)) (lf 792729753094504590) (lf 14430134471) (lf 3211569)) (node (lf 47830836371475) (lf 12282388647) (lf 15101198496) (lf 3457383)) (node (lf 86322065875085) (lf 1876173) (lf 129207784521898) (lf 85772107743256)) (node (lf 127005875314855) (lf 1504253957957566478) (lf 206716776947828) (lf 15704342563)))) (node (node (node (node (lf 2617434119) (lf 136351119769646) (lf 2617434119) (lf 2617434119)) (lf 1400875) (lf 132506252353681) (lf 1056865)) (node (node (lf 44533509398543) (lf 16644874360) (lf 44533509398543) (lf 44533509398543)) (lf 1080961229026328744) (lf 1117015867253227720) (lf 3506497)) (node (lf 153933305790484) (lf 12685107371) (lf 1612345848116297798) (lf 3482023)) (node (lf 10671546511) (lf 14027399367) (lf 62129454063665) (lf 100066027552796))) (node (node (node (lf 900812294115631238) (lf 123157785346106) (lf 900812294115631238) (lf 900812294115631238)) (lf 8633913990596238000266) (lf 120410953392339) (lf 3375385)) (node (lf 5570256915) (lf 133603213631667) (lf 14698561690) (lf 3293523)) (node (lf 50029859659795) (lf 12685107373) (lf 62129454243881) (lf 3539321)) (node (lf 319523) (lf 99740291233316286277107722) (lf 1666395641519685682) (lf 102265185058846))) (node (node (node (lf 13624500363) (lf 119861129461846) (lf 13624500363) (lf 13624500363)) (lf 1433647) (lf 7852499029) (lf 3162407)) (node (lf 99516339658901) (lf 12685090997) (lf 778331) (lf 3375457)) (node (lf 102815008776339) (lf 21475885104) (lf 9150666052578913616040) (lf 100065222246416)) (node (lf 1368103) (lf 13758980237) (lf 16712114419) (lf 12482723875))) (node (node (node (lf 3154255887) (lf 136354072559706) (lf 3154255887) (lf 3154255887)) (lf 3288719377) (lf 15101255893) (lf 3359031)) (node (lf 47832447049751) (lf 101717107875993) (lf 106994141352965631956762658) (lf 3211625)) (node (lf 720662262378037388) (lf 5839069255) (lf 13429720636300764741676) (lf 100065759117336)) (node (lf 127005875298439) (lf 6510223437) (lf 16712114361) (lf 16241279011))))) (node (node (node (node (node (lf 1204359) (lf 102266258800686) (lf 1204359) (lf 1204359)) (lf 3288670217) (lf 7584096337) (lf 1999036)) (node (node (lf 2080497671) (lf 131956428636256) (lf 2080497671) (lf 2080497671)) (lf 7583703081) (lf 15101255833) (lf 3522871)) (node (lf 100615985504407) (lf 1116994424494424216) (lf 1089999767986790562) (lf 3441003)) (node (lf 1302559) (lf 98531217821732469624815622) (lf 15906726093) (lf 123155503644696))) (node (node (node (lf 10134610055) (lf 123157516910646) (lf 10134610055) (lf 10134610055)) (lf 58827831894059) (lf 50033618231379) (lf 3260675)) (node (node (lf 7674566190327676371080) (lf 131957099724906) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 63225475784723) (lf 51133398278219) (lf 3293509)) (node (lf 10268876937) (lf 12550824091) (lf 128108608643239) (lf 3424627)) (node (lf 88521357598865) (lf 15638077641) (lf 132507057856721) (lf 123155772080156))) (node (node (node (lf 5033287691) (lf 131953878499386) (lf 5033287691) (lf 5033287691)) (lf 4094042157) (lf 133604958691475) (lf 3359007)) (node (lf 10403111059) (lf 8929061900174174208146) (lf 53332555816989) (lf 3473751)) (node (lf 50031738707979) (lf 1532087) (lf 108807751488355205353373736) (lf 3383707)) (node (lf 1400995) (lf 119860459298954) (lf 133605898215603) (lf 10604027934))) (node (node (node (lf 112710479126669) (lf 128657222615126) (lf 112710479126669) (lf 112710479126669)) (lf 1360113478899417102) (lf 1745045) (lf 3309867)) (node (lf 30238247673875) (lf 1499191) (lf 1843297) (lf 3539297)) (node (lf 120409073868947) (lf 827469) (lf 1630361895557480490) (lf 123154966773776)) (node (lf 56628540203047) (lf 5436432399) (lf 16712114389) (lf 14631067738)))) (node (node (node (node (lf 1335443) (lf 123156980039726) (lf 1335443) (lf 1335443)) (lf 11342766217) (lf 62128917192721) (lf 1056863)) (node (node (lf 87420906365063) (lf 15436914790) (lf 87420906365063) (lf 87420906365063)) (lf 132503030849709) (lf 16711950549) (lf 3473723)) (node (lf 118208171532435) (lf 33539064422427) (lf 958565) (lf 3178861)) (node (lf 1288046537603203086) (lf 127008023044231) (lf 132507057627309) (lf 128653061865496))) (node (node (node (lf 13356032135) (lf 128655075131446) (lf 13356032135) (lf 13356032135)) (lf 90068884478223274941366282) (lf 63228026216531) (lf 3350935)) (node (node (lf 7674638256168252833928) (lf 136355548954736) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 63225878437907) (lf 12765570287955625001034) (lf 3359055)) (node (lf 17044376608779) (lf 4094124085) (lf 127558852821158) (lf 3309941)) (node (lf 123705863938201) (lf 15638012041) (lf 132506990739632) (lf 131951865233436))) (node (node (node (lf 10403029131) (lf 14630469699) (lf 10403029131) (lf 10403029131)) (lf 11611234445) (lf 133605361344659) (lf 3490079)) (node (lf 14161240211) (lf 7852171315) (lf 12839352759550854397980) (lf 3391835)) (node (lf 102815008792731) (lf 1499295) (lf 136904835915977) (lf 3506559)) (node (lf 1384611) (lf 6241755211) (lf 133605831098546) (lf 131951999451166))) (node (node (node (lf 918828892453707914) (lf 123159932829786) (lf 918828892453707914) (lf 918828892453707914)) (lf 11879702695) (lf 1540282755446358038) (lf 3457327)) (node (lf 47830836387863) (lf 170427993604118) (lf 12987084341976450695248) (lf 3359079)) (node (lf 1286173) (lf 1745097) (lf 129758144512202) (lf 131951059927056)) (node (lf 88859811084653856798556166) (lf 6375923727) (lf 2039929) (lf 1876131)))) (node (node (node (node (lf 1543626759) (lf 128654538260526) (lf 1543626759) (lf 1543626759)) (lf 15637881001) (lf 132506252353737) (lf 1056889)) (node (node (lf 783713206178758790) (lf 16241279077) (lf 783713206178758790) (lf 783713206178758790)) (lf 132503030833297) (lf 15101141145) (lf 3375425)) (node (lf 6715326495144419672198) (lf 1414163272302936090) (lf 2007269) (lf 3285391)) (node (lf 10551960965571011592206) (lf 5436416071) (lf 62129722695761) (lf 86871887822876))) (node (node (node (lf 92919001325703) (lf 12482797626) (lf 92919001325703) (lf 92919001325703)) (lf 129204227498123) (lf 102157552558725185994768402) (lf 3547567)) (node (lf 3422740499) (lf 133602945179827) (lf 120410684874907) (lf 3539279)) (node (lf 32437539397643) (lf 11658617006051033448476) (lf 1908841) (lf 3424633)) (node (lf 1008894837821505688) (lf 6107521035) (lf 1990771) (lf 10940039198))) (node (node (node (lf 13624270987) (lf 16107044931) (lf 13624270987) (lf 13624270987)) (lf 12684992653) (lf 1744981) (lf 3260709)) (node (lf 86321931657363) (lf 12416622771) (lf 794719) (lf 3244381)) (node (lf 102814874558603) (lf 175930450870320) (lf 132506789159081) (lf 86871082516496)) (node (lf 1876141) (lf 7315628109) (lf 64329148440629) (lf 11678277678))) (node (node (node (lf 17043571204103) (lf 128657491050586) (lf 17043571204103) (lf 17043571204103)) (lf 1450033) (lf 14430036119) (lf 3162419)) (node (lf 47832446984211) (lf 828762948696850582) (lf 1859683) (lf 3506535)) (node (lf 103914386186389) (lf 1876181) (lf 1941613) (lf 86871619387416)) (node (lf 127004935774343) (lf 1504253957957533710) (lf 206716776947816) (lf 15704809578)))) (node (node (node (node (lf 4764917767) (lf 102266795671606) (lf 4764917767) (lf 4764917767)) (lf 32438747504683) (lf 1080987069898653896) (lf 3162371)) (node (node (lf 44533509398537) (lf 128658296356966) (lf 44533509398537) (lf 44533509398537)) (lf 1466419) (lf 1008923978503880856) (lf 3522881)) (node (lf 153933305790472) (lf 12685107355) (lf 1612345848116297766) (lf 3506545)) (node (lf 720663361889681550) (lf 1646791) (lf 13577380161132188991568) (lf 102265050841116))) (node (node (node (lf 900812294652502150) (lf 12483076154) (lf 900812294652502150) (lf 900812294652502150)) (lf 1417261) (lf 133605092925651) (lf 3424537)) (node (lf 5570453523) (lf 133602945163411) (lf 14698496154) (lf 3342675)) (node (lf 32437673615371) (lf 12685107357) (lf 66527500754985) (lf 3187075)) (node (lf 352291) (lf 129207314784459) (lf 1666395090623021106) (lf 10603749406))) (node (node (node (lf 9887797121270329483274) (lf 123159664394326) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 26941189349415) (lf 6241820693) (lf 3211559)) (node (lf 117108525703317) (lf 16443187381) (lf 6376087583) (lf 3440993)) (node (lf 120407194820755) (lf 581699) (lf 1925227) (lf 102264245534736)) (node (lf 30239724216359) (lf 15906513101) (lf 136905641320661) (lf 12483584058))) (node (node (node (lf 25840603750411) (lf 15033213024) (lf 25840603750411) (lf 25840603750411)) (lf 7583703087) (lf 16711868629) (lf 3408183)) (node (lf 87421443301523) (lf 136901614297257) (lf 106994141370980030466244642) (lf 3309929)) (node (lf 846764701413228692) (lf 6912811079) (lf 13429734148748914294828) (lf 102264782405656)) (node (lf 6715398561535624495238) (lf 7583965261) (lf 136905574121656) (lf 16241680498))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d6a2bec50d0af9 0xfc2459c28904fe 0x222c43e84d1080e 0x135c1f844d1915e) (w 0xd9428e48b5880e 0x70c28f48b786be 0xe941bc48b9837a 0x1bbe3a386ee9177)) (q (w 0x1a5c323c7470c8d 0x19b245fc191117b 0x14e444548c18e72 0x1d1c34b48c39106) (w 0x231e0a18190918b 0x21f43e9884b09a6 0x1a7e31b869e9193 0x18d434e48cb86ba))) (q (q (w 0x1cda466c64f06ba 0x234634c88cf8e72 0xd72469c35d0be6 0x50c41e48d58512) (w 0x2366280852c91af 0x19a2245c48b06f1 0x1ce436f48db8e8e 0x136427848dd8e6e)) (q (w 0x238629c85f091bf 0x1842471c6470db9 0x1cd2472c6390e8a 0x1cdc2fa48e78e8e) (w 0x1d1c3a247378c62 0x23ae30886dd11d3 0x1bbc39a48ed89e2 0x1a263a3868891df)))) (q (q (q (w 0x148c478c6330de9 0x23a6474873491e7 0x231433448f58c22 0x239e473867c8cd3) (w 0x22ea47bc2110ab9 0x1d1c38c48bb87b2 0x23ee31b865091f3 0x79c13248fd8326)) (q (w 0x240646d871891ff 0x1eba481c27f06b9 0x1842482c879098e 0x18dc3a849078e9e) (w 0x1932328c6510c22 0x1eba484c66f0e3a 0xccc3d2490b8666 0x50c0c9490d86b2))) (q (q (w 0x24461138266921f 0x244e0e482c10021 0xacc329873f0ced 0x24240c94677839a) (w 0xb5e16b82c2922b 0x245e12682510c09 0x22ea48cc5810b59 0x12f427a891b88c2)) (q (w 0x7e4297491d897e 0x24862ee85cc923f 0x652491c5810add 0x4a2492c35b117a) (w 0x1b94371492785fa 0x1aca494c69d0dc7 0x18743e246b38e3a 0x1ad637286b49257))))) (q (q (q (q (w 0x18c4340492d8ce2 0x24be47184ee8c63 0x1a2a366c7470d99 0x24ce32489318e86) (w 0x21ba49ac61d1079 0x1f9c00849378c3a 0x1fae3f580108fcf 0x1aa23efc7df0021)) (q (w 0x24e632d836b0c5e 0x122a3a5c74b0c21 0x24a41ad448b8902 0x1374270885c9277) (w 0x24fe319866e927b 0x217a4a0c69b04d2 0x1f024a1c4d709c2 0x424a2c4e509c2))) (q (q (w 0x19f23f7c3790fde 0x23442fa467d8e8e 0x252633e8696928f 0x18d4342494b85de) (w 0x180a4a6c64f05de 0x22ec4a7c5150a2e 0x1b124a8c4f50972 0x254e32586c58e72)) (q (w 0x1d1c360495588e2 0x255e318864a8d83 0x1d323edc7db0021 0x19be308866f0e3a) (w 0x18dc339495984d2 0x1b2c4adc2690ce7 0x1b0636086dc92bb 0x19e231ac6350c9d)))) (q (q (q (w 0xad632b82b50c52 0x18a643187e303b5 0x1812327c6a306d5 0x196a3f1c5150a2e) (w 0x19fa317c1cd0c5e 0x17742e5465b9262 0x2586280857092bf 0x1b744b1c7470d5d)) (q (w 0x1b3e3a186ce92cb 0x21b24b3c6170fa5 0x1acc32649698c2e 0x21a42a4886492d7) (w 0x184c30c888a92db 0x25c62c585b092df 0x25ce30e86171115 0x1a024bac8f10d8d))) (q (q (w 0xbbc13486819182 0x25de4aa81949183 0x1d124bcc4e50f71 0x25ee308835b118a) (w 0x25f63d883331091 0x6524bfc4e50fa5 0x1f5c00848cd919a 0x1f4427c87cc9303)) (q (w 0x261627c88849307 0x261e28885170b91 0x262610582110b65 0x16c42d783a70ab5) (w 0x1d3e372874e9317 0x22ba4c6c6510329 0x25be4b788870c2a 0x263e1d283ab0b65)))))) (q (q (q (q (q (w 0x15ca4c8c6330e35 0x1c0a4c9c24d04b2 0x9f41ae49958e8e 0x9f44a0835c932f) (w 0x13943e249998c1e 0x267639c87269337 0x1374437499f8d1a 0x1c8e3a387229343)) (q (w 0x1c0e1ac88c50e05 0x17da462c1e71331 0x9aa31cc6390e6a 0x1cfc30f49a38d02) (w 0x7340018653134b 0x26a61108229134f 0x22124d5c5d30be9 0x1d0c39249ad89ae))) (q (q (w 0x266e26b899a8e4b 0x9aa4d7c7230e69 0x19a41ad49b1844e 0x187c00149b384ce) (w 0x239c2fb461f8c42 0x1d0c335462185de 0xd62345c68b11cf 0x89c40e49b5865a)) (q (w 0x135c44449b79096 0x26ee26b88269373 0x26824dec1650979 0x79c13549a189ae) (w 0x18de31b8690937f 0x1412348c1e70a45 0x1a0a282c1cb0a22 0x16c2ba49c18c66)))) (q (q (q (w 0xe9c210405980b2 0x15d24e1c5af0b62 0x17da02ac05500ae 0x16042b849c58a72) (w 0x1abe47c86ae938f 0x180a319c6330d35 0x18cc38d48f98ba2 0x1c6e2d1835d0c67)) (q (w 0x17444e4c32d0c0d 0x273632d82ea9397 0x16fa4e7c5810c05 0x11942f649d18556) (w 0x27564a482ec93a7 0x15dc47c49d786b2 0x59c25e49d98b72 0x196e32d831293b7))) (q (q (w 0x1a3c4eec71d0e11 0x182417186028d1f 0xbac4e086f493bf 0xaac18a46f58a46) (w 0x159434783169383 0x1d0e3a1870493c3 0x18224f1c4d70fd5 0x279e19689e58aee)) (q (w 0x158439387390e0d 0x18dc18947278b72 0x27ae2a585ac93d3 0x14c2480c90104cd) (w 0x239c382453183ba 0x239e26b88828e0b 0x235235cc73f0d71 0x179c30348d58c1e))))) (q (q (q (q (w 0x206413e876e93db 0x27c612e827f13df 0x27124f7c8b313dd 0x112426049f38c1e) (w 0x1bce39c86f293eb 0x156a4fbc39f0725 0x156e2d685b1042a 0xde24fcc46506f1)) (q (w 0x13d24fdc47d0906 0x1a0413249fd834a 0x27fe24a83788d03 0x17d2500c39f06f1) (w 0x74418349af935e 0x27664ec8560860f 0x168a501c9dd0ac9 0x1de400849019202))) (q (q (w 0x21ce26e88728ef3 0xdac00189a50d45 0xa8415489a68d47 0x281626e887c934b) (w 0xde20e7c1cf0021 0x24e40e64417882e 0x281e13b85b49273 0x180a504c3a509e9)) (q (w 0x13844054a0b88ca 0x79c34082f0941b 0x202c26d880c941f 0x209c13f8a0e9423) (w 0x140a507c80f110e 0x135c40745038a22 0x28561cf83909427 0x12fa50bc40f09e1)))) (q (q (q (w 0xe7c23d4a19877e 0x25264a4835c9437 0xad40e64a1d85da 0x334191816a856b) (w 0x138c0778190943f 0x184447485f49443 0x23ae47584ec91d3 0x1a8a511c6cf0e91)) (q (w 0x1722512c3b3076e 0x16c1e44a278a02 0x652514c4bd0972 0xd62515c2ed12ae) (w 0x16fa4a3c617128e 0x17c2516c5670622 0x16ca517c5370ba2 0x1b042784a318a92))) (q (q (w 0x109c35146c188e2 0x1d343084a338862 0x125c24883788e9b 0x28de29b85b2946b) (w 0x28e61ae85f704ee 0x105a4ffc48f13fd 0x4cc25944178822 0x1c743694a3b876a)) (q (w 0xed42b384af0e12 0x1c2647184f08da7 0x1c7603d84090326 0xf1a471c1310321) (w 0xfa51ec379087a 0x8e05780ab0046 0x172a51fc5870add 0x101c2d142bd857a))))))) (q (q (q (q (q (q (w 0x290e20384ee9483 0x2916278896507e1 0x644523c95705d9 0x184c2c088189493) (w 0x11bc4a981949497 0x1c263848190949b 0x642527c4070b3d 0x1534297495592aa)) (q (w 0x10042784a5183ea 0x13c4203881894a7 0x1d1c36e858114ab 0x1b2252bc6110e8a) (w 0x11c43a7c6110e9e 0x296e32888c694b3 0x1e6a3a4c7490c21 0x297e2638a5d867e))) (q (q (w 0x17da354c6a906d5 0x206429c851d11de 0x137452b48ef902a 0x204c4fd880f14af) (w 0x123c4074a6186e6 0x1b943644a5794ae 0x296607e8a588d93 0x172427b858111dd)) (q (w 0x207440a838108ca 0x2034530880b14ae 0x295e31b875091df 0x23ba530c6110632) (w 0xd2c3dc48ef8972 0x299623285c894c7 0x1a1a477c8ef0ad2 0xbb43a886878d42)))) (q (q (q (w 0x299e07886a18c22 0x23be477850114c9 0x206430c89ff101d 0x292c40e85811026) (w 0x13aa477c37311de 0x18443a287470dba 0x184431c874489d7 0x2382525c5390c73)) (q (w 0x161c1bc4a6991ea 0x23be40988ef14d7 0x161c536c46106f1 0x11b2477c8ef1026) (w 0x3f40c84a6f8702 0x1d3e3a7846c94e3 0x27fa539ca0d0702 0x204c5364a758b0e))) (q (q (w 0x1a9c36d872e94ef 0x1472397c36b0bb2 0x7d42974a798a72 0xadc2e54a7b8aa2) (w 0x11d42964a7d8bc2 0x2a06230845094ff 0x13aa352c6a506d5 0xbc1c84a83880e)) (q (w 0x14d2542c52d0a5e 0x180a47bc52d11ee 0x2a264778a878bba 0xc62545c3bf0971) (w 0x1a9c1b54a8d8286 0x1a9e27b85c886d7 0x174426e88f50be1 0x14e430988ef0c06))))) (q (q (q (q (w 0x205440c8a89103a 0x204c1bc8a8b101a 0x237646e85f091eb 0x147429182050a8d) (w 0x2a3e208855a9513 0x1d1c548c69706b1 0xcb43a2c6110e8a 0x203c50986090c2a)) (q (w 0x2a1c40e855b082e 0x1d1e47a881311de 0x50c0998a5d100d 0x1b5637286d491eb) (w 0x201a52ec1690981 0x295c3084a6394c6 0x2a4e07e82ec94af 0x29a640a8a691031))) (q (q (w 0x180a3a3c4650e8d 0x298a3a3c74711de 0xc52531c1330272 0x1741e34a5794ae) (w 0x180a54ac5710ade 0x288c2584a978bc6 0xe0445a4a238c22 0xc84126823a9533)) (q (w 0x12142fd8a848643 0x17419086089537 0x258428085cf0ade 0x1d1e3eb88ef0e8e) (w 0x26323ebc5490b59 0x1ec0c94a9d80f6 0x2a1c309881c953f 0x29de53b87469543)))) (q (q (q (w 0xb1a281c1cb0a05 0x7140ff42c78392 0x17b628b85ec83ff 0x8ea283c1cb0a0d) (w 0x71c11e423b838e 0xb260e482c8847b 0xb0a162c1c90589 0x14542c942c38392)) (q (w 0x156628985588b27 0xb5a2aec5130ab9 0x145c4e942d78392 0xc860e4832093a7) (w 0x2382117c1bf045d 0x142c2a24aa38c26 0x176628785d88a8b 0xe1a46fc61d11bd))) (q (q (w 0xd841de438786be 0x8c60df8230877b 0x176a2a3c50b0a8d 0x70415945db8a1e) (w 0xac60e082b08567 0x15fa0f6c1bd03d9 0xd8c21d457f8a1a 0x10de1b184368877)) (q (w 0x8b221cc3630871 0x6f40f8422d837e 0x7be0de81ee83e3 0x13ea27ec1c309f9) (w 0x70c27f44fb8386 0x2a9630a85f489ff 0x285a463c4df118d 0x70433b4a178c32)))))) (q (q (q (q (q (w 0x26a60df89a88cef 0x289226ac4d50d81 0x135c52246c186c2 0x1c76272871c944b) (w 0x1c22519c3631465 0x18ac001470989b2 0x18b631680028c57 0xa311c6230005)) (q (w 0x189c00146258c4a 0x189e32981cc8007 0x732329c6550399 0x19640e646558cae) (w 0x18463a88610839b 0x190231fc7390c7d 0x1b9432246418dca 0x195e39f86e88c8b))) (q (q (w 0x198a32cc73f0cb9 0x1d04311465d8e7e 0x194e3a086528c47 0x1892331c7330e59) (w 0x1ccc35246258e66 0xe38b80028d4b 0x1ab232ac7170ca9 0x1b6c35e46ad8db6)) (q (w 0x18ae36d862a8d7b 0x18b21b5c6db06d5 0x714008462d8d2a 0x72e0e58010838b) (w 0x420ddc1bb0021 0x72400841c7838e 0x1a563f680108393 0x4236dc7b70021)))) (q (q (q (w 0x1ffc00846e58fe6 0x1c5e3fd80108dd3 0x42396c8030021 0x240ed40118fee) (w 0x3600681da8013 0x13f2007c00f03b5 0xd9427d41db86ca 0x13f61b284fe89f7)) (q (w 0x13ea0edc50903b5 0x142427e44fb8a12 0x13fe288850689fb 0x2962283c4e314e1) (w 0x25d428e473389c6 0x1d1c212874e8e73 0x1d062fd86028e7f 0x10442ad874f8b5a))) (q (q (w 0xe0439f8aa11032 0x23bc4098a111016 0x206239fca77102a 0x233c2fb8539151e) (w 0x204c242881d0e96 0x137453b88ef102a 0x1044242855a8ea3 0x1cfc3a88aa11032)) (q (w 0x203453b88ef1026 0x15bc2e086028e7f 0x1d1c477873f077e 0x110c1e345c194ee) (w 0xb0a39fc05d06f2 0x14d40ea875183fa 0xc94228838f0476 0x23f23dbc0d10392))))) (q (q (q (q (w 0x1e6c39e807b14c6 0x6bc2f8875b0f72 0x128429b81b30352 0x1fb640e84dd150a) (w 0x14dc2d8827711a5 0x1fb423a852d11ee 0x172c2e88a9b103a 0xdcc02e84f50f6e)) (q (w 0x1cfc1df880d07b2 0x15bc409874712c2 0x1fb62e088ef0a02 0x2a6c3f9c6171039) (w 0xefc3f687b70b96 0x1d1c409873f06e6 0x14042b7896100ba 0xc522e0c5c111de))) (q (q (w 0x140c2e4473f9262 0x204c1bc84650b82 0x1d1e409837908c2 0x1fb600680090391) (w 0xd623fbc4dd1019 0x184434f87fb9392 0x200e1da84b48fff 0x1ffa477c33306b1)) (q (w 0x172a3ffc80d09ba 0x180a47ec45101a2 0x284640c89758b16 0x12142284a458c26) (w 0x291440e837301a2 0x170428185c90b96 0x29a23ffc7470ffe 0xd72522c41109ba)))) (q (q (q (w 0x1ee434f81ab1166 0x29a455184df0e7a 0x1cf640688151032 0x16d452cc27706b5) (w 0x1cd42f885370b6b 0x137430888e50d3e 0x1cf42c58609065a 0x17443a38a4509ea)) (q (w 0x177440687ff103a 0x239434b473d8ffe 0xd6c31985a2948b 0x1ee41a7880494c7) (w 0x1b2423780ef01e2 0x1fca534c77b120e 0x1cf63ff873d0bba 0x18243ffc32d128d))) (q (q (w 0x17742e485d1103a 0x140c2e484b907b6 0xccc098831494e3 0x1124539880a94ef) (w 0x170440a8a71084a 0x1fcc39ec7470e7a 0x1044550881894e3 0x186c5084a7387be)) (q (w 0x1d1c39e8a710bba 0x1cfe39f86488e7b 0x173a3a3c58b0ab5 0x64a508c5cb08c6) (w 0x180a4b5c3f912d6 0x1d344ee85610aee 0x203423283b509ee 0x204c1bc88171452)))))))) (q (q (q (q (q (q (q (w 0x204c1bc8a650b82 0x2a3e12c859294e3 0x29c254dc6030c0e 0x29c6409837908c2) (w 0x137421f8a291019 0xde42e08a71141a 0xdf43514a719026 0x10943534aa18706)) (q (w 0x1c6a353c4b50ac2 0x6c43ad88b30816 0x2a9e0d884f48e37 0x102c5314aa98826) (w 0x2aae104862e94c7 0x642556ca4506b9 0x23442fb4aaf8ca2 0x9dc29b8ab186ba))) (q (q (w 0x2602559c5b10b5a 0x2ad6006800f0012 0x11bc09580e3033d 0xdf43dc8a33096a) (w 0x1c403d801b00ea 0x1ad436483f507e2 0x1d2448383b50d9e 0xfec20984f30eb6)) (q (w 0x205c1e587d51022 0x2ade34b835c80eb 0x2aca55cc9ef1559 0x6cc55c8abb8b16) (w 0x2074250807509ea 0x202c53885c106e6 0x3bc47a8aae80eb 0x2afe20585a2957b)))) (q (q (q (w 0x6ac3ad88b314c5 0x12643bd8abd0f72 0xf7c196881909ea 0x2a1c30385770b16) (w 0x29c440580750bba 0x298e2e888e880eb 0x29c440e83df0c06 0x11642a086a2957b)) (q (w 0x17e4040801701ca 0x64c0c884b3096a 0x1a6432386cd119e 0xcb447a83590d2e) (w 0x204430186090ba2 0x29c41e587d51012 0x1b344ca86a68a83 0xcb430083590d2e))) (q (q (w 0xed42a045f98aee 0x1dec40e85c1102e 0x181a2a0c075090e 0x1e6c09985f914c6) (w 0xed42a085770e36 0x2af440e881709ea 0x2ab22a0c5c11032 0x15043dc81ab1166)) (q (w 0x2aec55e84f51032 0x1214538881d157a 0x4cc510407580ea 0xf6107803c8a83) (w 0x1822107c9ef12f5 0x94c14d45c187b6 0x16b42d886090a9a 0x12840d98ab90b16))))) (q (q (q (q (w 0x2af427a83730e7a 0x16b440c45f994e2 0x18242e887fe8d4f 0x12e41ed871b8c06) (w 0x17e447ac4490fff 0x20745388075101a 0x298e21284bc8bf3 0xf6425c4ab98256)) (q (w 0x2af63288a209577 0x2af43dc81ab041d 0xcb424c877b0256 0xf7c30384bf09ea) (w 0x2a1c2ee858b07b6 0x20342fc84851016 0x11ea03aca7100ea 0x260408985f9871e))) (q (q (w 0x12e41e0897902be 0x1fdc5068449097a 0x1d639e8a7100ea 0x204c1bc848f0fe5) (w 0x110c51447f780ea 0x29c630d8074941b 0x2af62a4858b0b59 0x185c40e8a711032)) (q (w 0x1d43fb8a730e7a 0x1cf621a86c080eb 0xd623fbc37b07e1 0xaac5244a718d3e) (w 0x29ce19f86069493 0xe0c360c37d0d81 0x2b0e0778a4c9583 0x1bf632986fd0a89)))) (q (q (q (w 0x11b42b089dd0d8d 0x10bc1da838109f2 0x5960b284be958b 0x2a6a328c651153d) (w 0x4ac25e4ac78bce 0x2b2e09584be9593 0x179c3014acd8762 0x2b461d884b8959f)) (q (w 0xb8c3044ad3884a 0x2b5e17185ec95ab 0x382368c99d0da1 0x2b660c281810182) (w 0x16b256dc02b08f5 0x2b5c3044add8a6e 0x1aac1c34ad78c06 0x1aae52c85ae870f))) (q (q (w 0x15fa56fc3fb0b59 0x13c2570c561048a 0x204c55a4ae38dc6 0x297e52f8608956b) (w 0xd3c40382ab1009 0x2b9e317871495cb 0x2ba6301846515ad 0x23ac4074aeb8aee)) (q (w 0x2bbe51684b495db 0x14b2578c40711d9 0x2bd61c48af38a96 0x28e257bc4250961) (w 0x1b8c51cc4f107f6 0x233c51c4af9920e 0x18443a586e30d3e 0xe242964a39920e)))))) (q (q (q (q (q (w 0x2bf61b68a9495f7 0x2bfe1d0839d0b59 0x2c062d883a70b5d 0x2c0e1c781fd0a69) (w 0xe0c238801707f1 0x2c16280856e8707 0x1722583caf11031 0x14ca584c465087e)) (q (w 0x17942e54b0b83ea 0x162c5144b0d856e 0xf3c1f84b0f8b02 0x9dc1ae4b1187a6) (w 0x2c5629b85f69627 0x10ea58bc37b0a59 0x10ee23684710172 0x56458cc3c5097d))) (q (q (w 0x1a9436b84ce9637 0x16e405f84368daf 0xefc2b740bf8b76 0xf740534b1d8b06) (w 0x45608a85f8963f 0xf5e1eb83cf0ac1 0x8ea2fcca710dcd 0x5a458c4a71849a)) (q (w 0x14d41d0852e9643 0x2c8e18f86088743 0x1a8a56ecadd0a39 0xc8c3044b258102) (w 0x2ca64978190964f 0x2cae1d283ab1231 0x2cb62f282b90b95 0x2cbe25f80cf08a5)))) (q (q (q (w 0x2cc61b983bf1516 0x2362599c41709e9 0x2c2284b35873e 0x11f45994b37878e) (w 0x2cee1d884be9673 0x2cf61ef837315ad 0x2cfe1b9858b15ad 0x33c5a0c3c9097d)) (q (w 0x2d0e51484530016 0x1a7c47489cb06b1 0x2d1e40e8b458c22 0x13c25a4c49306f1) (w 0x9dc4c745f98bf2 0x2d3624483789697 0xd140a888bb097d 0x16bc2f385e904a6))) (q (q (w 0x273c2a486090b5a 0x2c1c1a588130b02 0x2c02583cb470f72 0xcb41df837914b2) (w 0x273c304856f0bce 0x1a7c52a88130b02 0x141448386110dc6 0x203c5a3880d160e)) (q (w 0x2c1e0ee82ea94b3 0x26245a7c02f03fd 0x1524297852d069e 0x17444ba8a2896a3) (w 0x2d4e2df85bb084a 0x2762572c34b15c9 0x12f425f84250762 0x26745728b5293b3))))) (q (q (q (q (w 0x2d4440a84f90e96 0x205c1fd84071032 0x2d3c2964ae5968e 0x2b944764b4f8a5e) (w 0x203c40684ff1036 0x285252cca590f72 0x14bc01789810896 0x246c2d649818a5a)) (q (w 0x12fc1e289810ad2 0x246e2a48813097a 0x11fc25c83bf06f1 0xbc50a839f08ea) (w 0x16ba017c52d0a5e 0x16b24c0c5691626 0x2602572c583082a 0x114a4c0c4f11252))) (q (q (w 0x12e40678461169a 0x15a456f89809627 0x1c743ad8ae51626 0x152448d802f0256) (w 0xbe4078b471026 0xbc40c840711bd 0xbe48386e3101e 0x1d6e21980f508e5)) (q (w 0x2c9248dc55306f1 0xfe4214840107fa 0xe0c3ad846d07e2 0x11fc1bc49818702) (w 0x2b4c2364ae58912 0x2b9440583811302 0x20244088813163a 0x141440a881b0faa)))) (q (q (q (w 0x1acc371802f14aa 0x1d2c3a689070d8a 0x203452c880f168e 0x2b4e2a78afa805f) (w 0x2bee296839f1509 0x16b2589c49b1691 0x2cbc25c4b258b06 0x16244c98608965f)) (q (w 0x241c37188de9327 0x24ec2784b49880e 0x2d265a488189277 0x187a5a6c1550979) (w 0x1ad44c04b518102 0x22ec2d649818d92 0x2b9423f84b90b16 0x15242968afb08ea))) (q (q (w 0x17a417d85fe96a7 0x204c5a98b4896ab 0x18ac3304b49968e 0xee4102801d03da) (w 0x148c3ad873308e2 0x20441c089810a3a 0x1b2427c87d51012 0x18b422c86a883db)) (q (w 0x39404085b90802 0x174427888eb01d6 0x20443018aaf0326 0x239436e87d51012) (w 0x1d2c4ce89070c6a 0x8142c58a54840b 0x27641e5877b0256 0x7b44058ae5091a))))))) (q (q (q (q (q (q (w 0x1b74379899d0e86 0x2394483874b0e92 0x204c5a4881509f2 0x203c406881b168e) (w 0xbc40b84ff14b2 0x7b61df8a3e805f 0x8162c4833d0c11 0x1d6e2f4833b0c0d)) (q (w 0x2606313865d0459 0x27663a5899d0b71 0x3bc0c88ab908dd 0x16d41074a3f8f72) (w 0x17ec1968a3f0356 0xf6c27a86030c12 0x18d43648b2f1176 0x1dec47289070d2e))) (q (q (w 0x123c24284991016 0x204c406802f13fe 0xd0c304402f968e 0x105c48c420f8b12) (w 0xd041a18ab48b6b 0x8ac21a862c8ef7 0x297c354880715de 0x202440884c50986)) (q (w 0x15842bb85670faa 0x14b41fd87f68fab 0x1cf23fbc8190b5a 0x1dec306473d8856) (w 0x167c26385770f36 0x206438c84071506 0x17ec2a4855111ca 0x1dee5a3802f0a6e)))) (q (q (q (w 0xfec20389191031 0x1dec403c8ed0f37 0x22d42c887f69023 0x14b453d837b156a) (w 0x2d1c4098ae516aa 0x1fde48386b50ef6 0x204427f877b15f5 0x29561fd85b2947f)) (q (w 0x82c45a83f11032 0x14b42978b4f06f6 0x241c35a8a3f0fee 0x1fde3bd881109fe) (w 0x1fdc1da8807102d 0x1dee407877b005e 0x2b943fbc5870c05 0x201e5a385fb1026))) (q (q (w 0x13b2408c42f14dd 0x14741c2837f0faa 0x201c40b83b509f2 0x239436e880f0a6e) (w 0x1d2c4ce86f30daa 0x204440587490e86 0x1dec40a89070d92 0x13c2403c81b005e)) (q (w 0x239436e880f0f36 0xdfc3ea479b900e 0x201e27c83b5070a 0x148c20080190fa9) (w 0x2bb440383f107f2 0x1e6c40b83b509f2 0x1b54379899d0e86 0x241c3a587490d6a))))) (q (q (q (q (w 0xbc407877b102a 0x1264534477b9036 0x1dec242880b085e 0xbe017881b168e) (w 0x16c23bdc4171649 0x964303479b87f6 0x201e07681908fab 0x2b9451fc3db0971)) (q (w 0x2b8c38f4a598892 0x2d1c2ee87fa8e3f 0xbe4728697005e 0x2923fdca59150d) (w 0x162c5434a5980ca 0x29a62218a5f86f2 0x18aa47ec8fd0b91 0x8542ac4a6f816a))) (q (q (w 0x2a0e2c183788ab3 0x19d255ac2510475 0x176a145c28b0ca6 0x19d62dc85bf059e) (w 0xde2563cac706f1 0x161c56b4acf959e 0x282c24e4ae386f2 0x18ba576c5811656)) (q (w 0x147a577c283050e 0x652592c53f03c6 0x14dc2994b4781fa 0x2d4e06684bc9693) (w 0xde25abc5df0b91 0x2d662c08b2b1416 0x12725adc2130b65 0x231a5aec36d06e6)))) (q (q (q (w 0xeac24e4b5f81fa 0x2d8616c82c2893b 0x14725b1c71f0b3d 0x7f42994b658736) (w 0x2d362278b4c96cf 0x23da22ac46108a9 0x13c25b4c52d0756 0x1b2439448dd91ba)) (q (w 0x2dae2e885bc8e53 0x181c30183df151d 0x154417f85fe951f 0x17dc2ce835c96db) (w 0x1b8c467869709e2 0x1676483874b11ca 0x67a5b7c42f08dd 0x10bc2364b718296))) (q (q (w 0x3bc2178a4c96e7 0x2dd630e880e949b 0x27fc5bbc5fb0fed 0x2dee0768a2a96f3) (w 0x2df6017861b1031 0xe0440884f90e71 0x15245bc8815102e 0x202c40d85ad0a6e)) (q (w 0x27fc24280750b16 0x2dd44068813092a 0x20362f286068e73 0x2df401787390fe5) (w 0xbc4ff87f28e73 0x2df439c88130822 0xc5a39cc02f16ea 0x1a1c17748158c6e)))))) (q (q (q (q (q (w 0xde42308a28902f 0x2de62c5858116eb 0x1a9a5bec61d005d 0xf6c30185fb0c36) (w 0x12142478075165e 0x1ce4409849513fe 0x1a9e5be880f005e 0x204c03a8b7915d1)) (q (w 0xbc35387f296f3 0x123c1ec8b2e8d4f 0x20623f9c9ff090a 0x1fcc40e8b790c26) (w 0x203c35383a500ea 0x1ce4017881316fa 0x1d62fd85ac805f 0x1b2353c58b0e9d))) (q (q (w 0x140447b473987ba 0x131c19f879c8e9f 0x204e0a587da8fe7 0x12ca40cc2891061) (w 0x5344094b79876a 0x2df633482669027 0x2dfe09d813f0c59 0x2e0613c827b0c4d)) (q (w 0xd621eac3d50afd 0x10544b84b83865e 0x9e413d81cc970b 0x3c00687da970f) (w 0x10243ae4b899056 0x2e260048b889717 0x17225c6c26f0a65 0x1eea5c7c46508c2)))) (q (q (q (w 0x14045c74b9186a2 0x12fc06784b89727 0x25de0778976972b 0x2e5e247877b13fd) (w 0x159a3cdc5770f35 0xf6c1e34b99876a 0x20ac5c44b9b8ae2 0x2e760a9817e9713)) (q (w 0x18744834b9f867e 0x2e7606c8b9c9743 0x2ac613f85391561 0x3060c080c10309) (w 0x2bc10c83af0045 0x94c12a86089747 0x2e9e1d58378974b 0x2ea62808b9315f6))) (q (q (w 0x1b25d5c2530b61 0x2eb60be817f04ae 0x2ebe09984df0325 0x99a56ec8f115b9) (w 0xf642104bb18ce6 0x275e30789d69767 0xb0a5dac0c90391 0x2ede2e785c905b6)) (q (w 0xccc4a5c94b06b1 0x27dc23d4bb98c1e 0x2eee22485ce93ef 0x2ef614f82ab1112) (w 0x11242e482db0b9d 0x2efc16185ce977f 0xd444cd4bc18892 0x28763078a1c9787))))) (q (q (q (q (w 0x266c0b1815f13c5 0x43c3f34bc59342 0x8440ff4bc78226 0xd6a0ffc52d0a6a) (w 0x112c25e4bc98666 0x23c04687eb1797 0x27425e6c99b1286 0x15d44dc842509ee)) (q (w 0x27d64a189f50982 0x11ec29983ab1479 0x15c1df80950056 0x874113888513ea) (w 0x220c46d872304ce 0xd7446281dd0d2e 0x250c440860f1332 0xd2c41e834f1376))) (q (q (w 0x9f44cd819d00e2 0x2f0c4078bcd0ece 0x160450740579342 0xf142b789f5043a) (w 0x7fc47384f9110a 0x19fc39285bf09ee 0x11e44dc82ab05da 0x20f45e184250892)) (q (w 0x43c4f180e30696 0xd3c4dd89430226 0x15c0cf84bd1336 0x18aa02bc99b1342) (w 0xd5c18b8b87044a 0xaa4150869f0c6e 0x183c29186f50df2 0x273418a419d83ce)))) (q (q (q (w 0x79c0ce84f7177a 0x11ec1bd838f11ce 0x203c3f4887f10a2 0x4c4dd89431786) (w 0x220c1c78534833b 0xbac23cc1dd03ce 0x18c44ce85bf09ee 0x26e415583150d1a)) (q (w 0xccc0ce84250892 0x5445e2819b0f4e 0x26ec41e80570256 0x26844cd834f0696) (w 0x15e4a18bc3101e 0x66e2ba8ab50add 0x15a0cec7050ac9 0xeac299405789ae))) (q (q (w 0x7a40f089a68deb 0x1c164cf85bc8df3 0x992407c7250b79 0xaac17548c58ce6) (w 0x19a633482649333 0x267e1b28509134d 0xbaa4e6c4d71101 0x239a4fac6970cfa)) (q (w 0x7740f384f70a5e 0x12fc4d048e78b7e 0x283e4cd80570332 0x19f439188e705d5) (w 0x284c307835d0d2e 0xd2c41e82ab1786 0x239e4cd834f1376 0x1c9418989cb0b79))))))))) (q (q (q (q (q (q (q (q (w 0x89c132866b1262 0x278c27f89ad08f2 0xeac1bc83c1077e 0x10945e18a1311ce) (w 0xd2c41e82ab087a 0x273425e84491372 0x26ec4d080570332 0xc4a23cc99b069e)) (q (w 0x19f434482eb04be 0x1e9c19983590d2e 0x11e413e87670346 0x284c307883d0556) (w 0xd3c4dd834b1786 0x66425e84491372 0x135c4d0899b00ae 0x57c5e54057941e))) (q (q (w 0x26844cd805708f3 0xa4015853480af 0x239e4c783788cd7 0x250a4cdc151097d) (w 0x79c441405780ae 0xde422184bc9287 0x26b62a4852e9343 0x25b24dcc3fb146d)) (q (w 0x16c42d6827711fe 0x272e27c85ba9377 0x16b215ec5dd0579 0xc6c30349cd8aa6) (w 0x17fa4f1c5dd0b96 0xb0c16b81d9174e 0x172c2e480d113c6 0x17743fb8b8f0bba)))) (q (q (q (w 0x15c41ed857493c7 0x1f40458756941f 0x15c24289449427 0x28f620585a4946f) (w 0x2ad630c840716c5 0x209a5b1c08b1319 0x102c3b349439286 0x2ef607e846e974f)) (q (w 0x211c3e781310f5d 0x16162c285709787 0xfd25e2c0fd1455 0xe041fc4bcd880e) (w 0x18645274bcf9142 0x27a64f48610949f 0x2f46116862b0ccd 0x226400680090dd1))) (q (q (w 0x3400487de97a7 0x16c44184bd59082 0x2f560078bd497af 0x1f24004800d0db5) (w 0xe425ecc7c9001e 0x140429a4bdb8742 0x2f7e280852e97bb 0x10823eac7d50c05)) (q (w 0x105c2d94be186e6 0x20f4263879e97c7 0x2f9e2c085ae97cb 0xfd25f4c3b507e1) (w 0xf840c24beb876a 0x11344fb4bed89ea 0x2fc627c882c97df 0x29405683e100dd))))) (q (q (q (q (w 0xedc1d98a3297e7 0x27d64fa83569467 0x104e209841906f1 0x1066149828f17b1) (w 0x2f822c2c2330b09 0xe045444be186de 0x9fc29c85a09513 0x16341058bd897eb)) (q (w 0x273a5fbc5ad0b66 0x16ba56ac58115aa 0x16345d54bf98a92 0x2fee2c686089757) (w 0xfd25feca0b082d 0x13741da89070d6a 0x1f242c68bfc97ff 0x1f1430e88ec9803))) (q (q (w 0x30061fd8c0100ae 0x5aa601c4c711d5 0xcec3024c0580b6 0x18744754c078bd2) (w 0x302e27380571813 0x1a743718a5509e1 0x84c196861d06b2 0x15c2aa85ff0c0e)) (q (w 0xf4c49c4a5589ce 0x13b4123845f05a2 0xd641ae811d09e2 0x239434b863d0dba) (w 0x1f043bb839501e2 0x162c5728b1306f2 0x1f1c3df87b50f92 0x1eec30e84e700ae)))) (q (q (q (w 0x1b8c56f84f0872b 0x1aac27380570d3a 0x18741ca8609065a 0x179c2aa8201068e) (w 0x1044353439594aa 0x1f241ca87c513fe 0x18121cac75b17b2 0x25d44ff445f8b02)) (q (w 0x18743a2463d8f92 0x1f1402b8607065a 0x17fa31ec5fb0c7a 0x1d0c2b146ab96b6) (w 0x260c30e82270e92 0x1f2c02b87c50f72 0x14bc4ff85770832 0x1a9c2d685b317ee))) (q (q (w 0x1f3435585dd09fe 0x10663de87c91232 0x28dc3e2861d1275 0x1824505832d082e) (w 0x9dc2d483fb0f92 0x18742fc46ab8832 0x1f142f38607065a 0x162c4ff837900ae)) (q (w 0xfec3e486ab0b5e 0xe545ec8419074a 0x17a430143958c7a 0x181c16e85fe8833) (w 0xe5631e83950bd2 0x17e63a486cf16f1 0x12f231ec41b06f1 0xd0430346ab82b6)))))) (q (q (q (q (q (w 0x99c02183169277 0x260e11388db0d12 0x2cd252ac2270ac5 0x13744744adf8756) (w 0x1f4c30981ed0f86 0x2cd628085c90ba2 0x2d3a5adc5510a5d 0x2fde0e882330aba)) (q (w 0x2cd62528b35078d 0x1f3c59a84bd0f85 0x8ec0f9852f0a9a 0x2cd602e850117b2) (w 0x33459a824d0c11 0x2cd62b680d10576 0x18242d8825317b1 0xd3411d4c0d8a9a))) (q (q (w 0xb0c606855d03a2 0xdcc1ec88fd0bca 0xe3c542856d078e 0x17459a86db071a) (w 0x110c53241d18a02 0x7441df8a6586f2 0x1f2459a86db071a 0x746192805d0a02)) (q (w 0x2cd61c8800708a1 0x30361c7844d0db5 0x303e1bc83bf1669 0xe3454a844f0db5) (w 0x28446068c0f06da 0x15b402e81d10b9e 0x1b6a0e8c5010f92 0x15b659b844f078a)))) (q (q (q (w 0x22cc1fc892d04d1 0x15402880a91426 0x2d4c36d40558762 0x7cc3dc8055078e) (w 0x16243e78bd90416 0x17242e782db0b02 0xe844a281dd0ada 0xe741c4838d0746)) (q (w 0x283c2b8837b06de 0x299402ac50103a2 0x14043e481d1141e 0x145848390871b) (w 0x1541bc838d078e 0x14043e481d1141e 0x1f245c98a6a80ab 0x1561cf8055160a))) (q (q (w 0x7462e582b713c5 0x2f642c4891712c1 0x278c2e582b714f6 0x15415bc5010bba) (w 0x160c2a5837880ab 0x7fc5868bd8871b 0x8440028239046e 0x15446c85010a6a)) (q (w 0x1b6c0fd823a846f 0x17242e580d10572 0x9445ec82b98bca 0x236428085350422) (w 0xae21d1c23700aa 0x154280853503aa 0x1d4436d42b9846e 0x1c15f81fe8adb))))) (q (q (q (q (w 0x15722b6c5350ada 0x172c2ee83a315fa 0x8cc2b685cf089e 0xae45ec8235046e) (w 0x236428085350422 0x30042d8475180aa 0x236c38c8a3c9167 0x2a43ab828104ca)) (q (w 0xe9c1d786db0cd6 0x1f3c2ae87510c26 0x172c2ee87d31166 0x8cc11a87b90ada) (w 0xae45ec824b049e 0x14dc10e82370746 0x140429a821103ba 0x2da2119c05511b2))) (q (q (w 0x1543e482b70b02 0x15628082330ae2 0x8ce390868705d5 0x1d3211bc61d1559) (w 0xb1a127c4f911e6 0xa0616d85c501a2 0xade1b985930c19 0x1f4215cc3e300d9)) (q (w 0x1ca42df405580aa 0x24ea1d1c42f16de 0x161c30443a78bca 0x15b62038830875f) (w 0x164e1ec83df0ae5 0x64a36dc08b0329 0x17ac1bc47218116 0x181c1ef89f88e53)))) (q (q (q (w 0x1f6a3a8c3a50c12 0x1822082c0ff020a 0x1ee61f18067068a 0x127a459c1ab09e9) (w 0x1ce2479c36d06e6 0x41c082405180a2 0x41e19c8b9c820b 0x2ef219cc00f0fd9)) (q (w 0x136c5b7473989c6 0x245e26e8a3a8fdb 0x243a51dc4e5153d 0x1374408490f89be) (w 0x28f62718b469023 0x2ad2532c4d91741 0x70c4cf4a6b89ae 0x290e30c8a42933f))) (q (q (w 0x2fd21c6c5150719 0x18741ac4a9f8c26 0x2bf60df8bd0956b 0xe0a369c4dd0da5) (w 0x138c561438389c2 0x293626f8a4c9587 0x25da37cc1bd0df1 0x185446e497789c6)) (q (w 0x1a603487b891bb 0x2dca3dcc6171565 0x135c5e64ab389b6 0x290e26b8a42966f) (w 0x2b125a3c61b1205 0x186c5584ac589c2 0x2d4e199897a9563 0x2b6a420c84117a9))))))) (q (q (q (q (q (q (w 0xa545f14027804e 0x2da627c851e95b7 0x16ba5b7c6ed09f9 0x8ea5b9c5130a2a) (w 0x2e762b8856f00ba 0x2c1402e824b0475 0xd143034ba192c2 0x34007872c977b)) (q (w 0x14d25e6c89d0012 0x1fb442f4bd197b6 0x16e25eac88910de 0x3c0e54bd9885e) (w 0x2f6e2888009001a 0x1dc25fac00f0389 0x19543494c0d8816 0x1a4e22485c88cab))) (q (q (w 0x4b6097812d0c59 0x12fa607c0eb0c59 0xf1452e4c1182b6 0x17e02f817294bb) (w 0x18820b9c3810a45 0xaac176462181e2 0xbec17f8bda9827 0x241c35a83f8982b)) (q (w 0x256e0f3895a982f 0x1de260cc94106ad 0x243c5800d001e 0x1c1418c47798f16) (w 0x12fc25c812b084a 0x3c00481c68e0b 0x306e09887a48f17 0x244260ec193121e)))) (q (q (q (w 0x2d3a0cec227033a 0x17742ff4c1f8a92 0x278611389e09843 0x21ba611c4f910e9) (w 0x50c60d4c25876a 0x3f407687829837 0x207c113882e984f 0x30ae30a84ea9853)) (q (w 0x3400780090fd5 0x5fc027806c985b 0x18544764c2f830a 0x4e40a187969863) (w 0x2fa626e8be89867 0x1e7a401c4dd1005 0x3bc41c4c358266 0x208a61bc77f0f7a))) (q (q (w 0x30e6613877d01de 0x30ee0f380ed0f19 0x243a5f5cbeb105d 0x30b261ec2671212) (w 0x2437248819102 0x1b96447800d001e 0xfd2447c00f17a5 0x1592496c267125a)) (q (w 0x1e461e4bd38762 0x23164628610985b 0x30f641a81e71149 0x25aa61fc4490979) (w 0x22c1fc496b89ca 0x3f41774c418702 0x311609888069887 0xd5a2bec57d0b41))))) (q (q (q (q (w 0x22c3e246698cd2 0x312613f835a988f 0x2f52625c2a905e1 0x1e44664bd58d92) (w 0x79c44f4c4d84fa 0x313e1348911105e 0x314630d8617115d 0xfda629c4650941)) (q (w 0x7541834c558702 0x208c61c8a48860f 0x30b61138c2c9493 0xd5a62bc0790f81) (w 0xe745424c5991a2 0x740f7439d8a5a 0x316e1d0837883df 0xe424edc44f13b5))) (q (q (w 0xe861d085350cd6 0x2d3a335c9dd0ac5 0x2b342b34c5d8416 0x317e3448995062e) (w 0x17fa630c13f0c3d 0x13643a24c638a92 0x2d6e0f98b5a98cb 0x239240ac8150c21)) (q (w 0x10742d94c67928a 0x160c1df857298d3 0x304c0c5831498d7 0x31b65548a348317) (w 0xaac33e86890315 0x173c50884508317 0x31c6247841698df 0x24ce18b8933032d)))) (q (q (q (w 0x217c02b8c3110d9 0x31d607c861e98e7 0x31de0ee821d04e9 0x654174831300e2) (w 0x1a5c323867d0d12 0xd041a1862885d3 0x31ee2a68be698f3 0x1d1263ec80d0c51)) (q (w 0x31fe42f861d00ae 0x17442ee8aa510d9 0x191c4a288069903 0x21b2641c3550d2e) (w 0x15c2e885dd11d2 0x2abc18686a0990b 0x311445e8ab4990f 0x3226199805710be))) (q (q (w 0xec42b4856110cd 0x2172645c57709ee 0x32360958143097e 0x28d2647c32d18fd) (w 0x6bc27a8c9187be 0x323e4318603191e 0x319e1ac8c670d2d 0x323c2ee886d0c2e)) (q (w 0x25144744c8f865a 0x17442ee886d0c2e 0x31f2647cc8f0c0e 0x322c3014c7d98f2) (w 0x6446468c810b96 0x1a643238995119e 0x320642f80570d2e 0xd641968c850c0d)))))) (q (q (q (q (q (w 0x30e442f861d1902 0x322e1968c669903 0x2a1c649c58b13fd 0x186c4368869192b) (w 0x218c6458c978c2e 0x1d12640c7c11902 0x25144118c39190e 0x181c2ee886d0c2e)) (q (w 0x323c41c87c11902 0x1e8c1998c7e9903 0xccc6334c879072 0x185c64088390f46) (w 0x3204643849910da 0x321e3a884f498cf 0x1e0c09883331905 0xc5a641c7c10f46))) (q (q (w 0x63c5dc807118ee 0xccc3238689100e 0x325c1ac418f8262 0x320c13b818f0d2e) (w 0x1e0c644833310c6 0x319c61c87c10f46 0x1f0441188391902 0x2ee624c886c831f)) (q (w 0x116c2ed4c678c2e 0x31de32c86268bb7 0x9dc02b823710bd 0x25146338aac9907) (w 0x217a633c2771906 0x2ee630e86171772 0x9d2641c9450e8a 0x2984038821d160e)))) (q (q (q (w 0x241c31a8143121e 0x2662583c6110d0e 0x874038827503ba 0x12f40958a610326) (w 0x16f42128b0710ba 0x184439286350d0e 0x21ac1558749120e 0xcb430385d11772)) (q (w 0x20e44a28c671906 0x2c1e0c787c11046 0x2ee616c82db0c0d 0x60c30681ad0571) (w 0x30c0ea82db02fe 0xb24162800b019a 0x96e12d82b88593 0x30c0bf8183035a))) (q (q (w 0xa045db800b019a 0xb2430386090b86 0x320c19683330f46 0x21aa15cc839160e) (w 0x20e414f82ab031e 0x27541aa418f9046 0x208c3e08c3904ee 0x275c17483588593)) (q (w 0x3252174c8231872 0x46a4eac86d10c6 0x26c03b899f05aa 0x16f42df8763050a) (w 0x21ac48e84250362 0x4fc42e8241097a 0xd544ea812b0276 0x1a5c0c888c70626))))) (q (q (q (q (w 0x190431a89310e4a 0x21a4342867f0cfa 0x186c1768a2b10be 0xb24174861d0c2e) (w 0x1f0461c89d710c6 0x311203bc7831046 0x1dc3d181310e7e 0x1e0c3e08c3913ae)) (q (w 0x6c412d40779046 0x185c0bf8183190a 0x21b400580cd0186 0x170c2ee8281176e) (w 0xcb464086070c12 0xae403b83330f46 0x292204dc839031e 0x16f421289451592))) (q (q (w 0x231c42e86070ba2 0x1a1433f86350e4a 0xcb404d886b1826 0x20e415c8c3900ee) (w 0x1de0c787c11046 0x2cca04dc55317c5 0x17444e740c3891e 0x60e0a38a608237)) (q (w 0x104a0c7c4670309 0x181a12dc4f50922 0xd4403b42818bba 0x1a5c34489c080ef) (w 0xb261fd87d68573 0x21a44b6848f17c5 0xe642a342d590c6 0x2ea2174c51f0a46)))) (q (q (q (w 0x148a2a3c501163a 0x15245cb43ef87de 0x107427a473f90c6 0x21a43b1896d8356) (w 0x275e13f827d13ab 0xbaa32dc65b05d5 0x6241784ac983be 0x77c4cf4b0784d6)) (q (w 0x89c4334ba983ca 0x318609d8c60988b 0x25143a44c678c4e 0x31d2640c3171262) (w 0x77c4d24c7581e6 0x320e10f822503ca 0x148a4f4c22713d1 0x2dbc59244fd89fa))) (q (q (w 0x2dbe15489a50c5a 0x21a2632c61d18c9 0x2fe44344c8597ce 0x9942bb827704fe) (w 0x140443382270ac6 0x176c2df4c8989ee 0x1cc427d85db8b76 0x322e313862f0cae)) (q (w 0x1762647c50113c5 0x1cc45528c0908ba 0xc2c132827b0c5e 0x1a1c46782eb1332) (w 0x79c308874b0ce6 0x176619783310c3a 0x5c13d80831349 0xbbc185826b04ca)))))))) (q (q (q (q (q (q (q (w 0x1f84430884d05d6 0x28bc2974aa58662 0x2442517c5010b96 0xf44023857f04fe) (w 0x28bc43385670ac6 0x213414f830b134a 0xcc4430862f0e2a 0x14ba604c32f0fc2)) (q (w 0x217c30e8501162a 0x12c5374b1590da 0x219c113856714c2 0x76c60486a1162a) (w 0x77c0e686270cae 0x233c55281dd03ca 0x1d2c3a186730d0e 0x18742db87490c22))) (q (q (w 0x1764432832f0662 0x15c42f8c7f10da 0x20e441180771016 0x29be42688610fc2) (w 0x10dc31582250305 0x16ec2df85d30172 0x60e35e87490e4a 0x31cc5a383d50ac9)) (q (w 0x298405a862b0096 0x1c540c184fb044e 0x734313862f0cae 0x1a1c4cc8ac903ca) (w 0x184435087430d3e 0x29bc43582ab0e92 0x1f84430884d0bb2 0x15c03b880b1046)))) (q (q (q (w 0xcbc198885f0c3a 0x60e436883918fe 0x8ce0f38233153d 0x21aa2ecc68105d5) (w 0x184434382811332 0x217c30e805703ce 0x27942b24681865a 0x2dac30346bd8096)) (q (w 0x298435e862b017a 0x1cc42ed84fb044e 0x734313862f0cae 0x1a1c4cc81e503be) (w 0x1d2430887430e4a 0x1a04140886b0556 0x15c3f08861109a 0xcc4196885f0c3a))) (q (q (w 0x31fc0c185ef065e 0x1dc40588231072 0x14dc29c8c848307 0x7c134852104ee) (w 0x16844344521802e 0x14bc4e385770a6e 0x16ea340c50112c2 0x1bac0e684fb0baa)) (q (w 0x29be00b89a493cb 0x216042807f0c55 0x181a54fc0d10585 0x16042d84aa58bc6) (w 0x21a43b1841d162b 0x2dae13b827f04fa 0x1bbc5b7852105dd 0x89410f88db0cfa))))) (q (q (q (q (w 0x2dac1ab86690d2e 0x1f84430884d10ce 0x1f02290c1e70c2e 0x1f8442680851166) (w 0x26fc46d8a9096df 0x21a43b1841d16de 0x19a413f827d170e 0xa841548521044e)) (q (w 0x79c30b87e110c2 0x196c5b58c448a43 0xaac290465b93ea 0x14860f386170cb6) (w 0x21a43b181b11665 0x2dbe431827f04fa 0x302613288db156d 0x21ac30385e316de))) (q (q (w 0x79c30b82ab0616 0x148419987a3065a 0x16041198868988b 0x1f02119c6090aee) (w 0x63413f827d13aa 0x89c18c89bf04ca 0x24c4308823310ce 0x1a0c33f8687127e)) (q (w 0x14841968c4505d6 0x29ba0c6c61703ce 0x17cc17788690a86 0x174433e88cf138e) (w 0x1a6410e8225043e 0x306433485cb0d2e 0x21345b5850106ae 0xa7c30b87e110c2)))) (q (q (q (w 0xd4a119c2ab10d6 0x21a43b1841d1166 0x89c334827f04fa 0x219430b823310ce) (w 0x202c0c1886d031a 0x8ce41c882300ee 0x185c5b58c59145d 0x76c1f685668633)) (q (w 0x260c472862b0dd6 0xd5c4d98697132a 0xc5a154c2a90556 0x1c343d18637026e) (w 0x16342a68a5518fa 0x76c2d885b30aee 0x1d8c4d28657083a 0x9f413c8b8110d2))) (q (q (w 0x219c154827704fe 0x7940ef8c830632 0xa84435823303ba 0x2184426829f0556) (w 0x63443286170fc2 0x1dc405818310da 0x21aa119c8391046 0x87c31589e50d02)) (q (w 0xc4c05a821d044a 0x1c8c4c882ed062a 0x1a5c34d867d0d12 0x21344338b6b06ae) (w 0x63443287e110c2 0x196c0ef81e503ba 0x1a2454843198c2e 0xc641f6c2270626)))))) (q (q (q (q (q (w 0x60c43686170466 0x20e441180771016 0xc6656f83788467 0x63443288630b0e) (w 0x182403b880b10da 0xcb40c186070bc6 0x208c155886b0466 0x1cdc33645219072)) (q (w 0x150e30b8b6f04ca 0x295432dc7370e0d 0x189c32b81db0cff 0x1484433854303be) (w 0x181c2bb85d10bc6 0xaac185886b0c12 0x63430b87e110c2 0x208c03b880b10da))) (q (q (w 0x1e8c1978331065a 0x60c41c82330666 0x14042f18c5a8a43 0x21ac4d785ba8a87) (w 0x189c32b84fb0a86 0x21842ec81dd03be 0x219430b87e110c6 0x1e0a2a1c5d110ce)) (q (w 0x73431580e7146a 0xbac56482ed03ca 0x161c2a182251292 0x219c5b586090c0e) (w 0x1f844318861109a 0x2a9a073c18d0c2e 0x21a43b18543883a 0x17662ec827f04fa)))) (q (q (q (w 0x1d0c05a86bd0c55 0x21343a486a114c2 0x174433f46818fc2 0x76c30486070aee) (w 0x15920edc6170b6e 0x15dc38283b10cb6 0x24f430386090ba2 0x19fe61c87c08cb7)) (q (w 0x185c0ed865b10d5 0x208c4368227031a 0x73431386570d02 0x89c2ec81e503be) (w 0xcbc3d1852101ce 0x8cc19683310666 0x20e43f088610c2e 0x60c03b880b1046))) (q (q (w 0x324457440e790da 0xf6c4ff418d89ea 0x76e4318a87191a 0x208c24c8c391295) (w 0xcb414042338f82 0x8cc6418c808a43 0x208c3f08861109a 0x8ce29087c103b6)) (q (w 0x18d4641868505dd 0x126461c81911266 0x2134119860f0116 0x76c41187e110c2) (w 0x30e2119c5210f82 0x1a3431882ed0932 0x76c2908233062a 0x2a420edc7c11046))))) (q (q (q (q (w 0x2dba0c5c7450316 0x30e43508a1d13da 0xcb419987a30932 0x208c15587c10316) (w 0x21740d8891c8317 0x4c40a187630f46 0x28ac52480790256 0x208c15588631872)) (q (w 0x1f040c5860f0932 0x202c41c81db10d6 0x62e073818300ee 0xaa40edcc8f10cd) (w 0x19a40f381e510ca 0x8ce41187e1109a 0x306464483ef10c9 0x257c27b82331906))) (q (q (w 0x1f84430884d053e 0x265437788db1046 0x8ce1ab869711ca 0x79c11381db10c9) (w 0x8cc4fa831303b7 0xd5c34b86891046 0x32244e785028467 0x162c4dd42a98bba)) (q (w 0x320c247841713fe 0x213414f895f0552 0x21a43f0886310c2 0xc4c0ed82ea8553) (w 0x19f434489950552 0x186c1aa869711b6 0x208c41c85210466 0x39c0c1818b13ae)))) (q (q (q (w 0x10da0edc0771016 0x16ec2df85d7095a 0x322c37586bf09f6 0x89410f862b0c5a) (w 0x270418980b5044e 0x1a2439188e51826 0x79c0f281df0cfa 0xaac1ab89f50d2e)) (q (w 0x18342f480e08467 0x2fb41f083df0182 0x13d44ff8499091e 0xcb419987a3034a) (w 0x1cfc43342a990c6 0xc4c0f3822710ca 0x1a5c33e86891332 0x8cc30d886906aa))) (q (q (w 0x17bc3f08861109a 0x208c155880b13ae 0x62c0ed886b0552 0x39c0c180771072) (w 0x39e484826680ef 0x2f420c1c34d00ed 0x163c48d418b8a02 0x18f20edc5b10b66)) (q (w 0x76e0ed8233882a 0x18a2154c2270625 0x1f43b18299052e 0x2aa1f7c2771366) (w 0xd3440544ad80ca 0x2be4436458f80ee 0x187447287350d2e 0x2b3a2ebc05710be))))))) (q (q (q (q (q (q (w 0xcb430645d9963a 0x263c53484508c7b 0x172c2e48b8f057e 0x156232dc8630bba) (w 0x2c322accc210756 0x1a5c48146698a02 0x2b9c2bf467d91ca 0x175c48188688d03)) (q (w 0x187402b88e50d2e 0xf442bf45d790be 0x1d0c52a85670d07 0x13dc3818a548d0b) (w 0x7d42d7852f0aee 0x106c2d941f58a9a 0x9fc4bd468d8a96 0x175e2eb858e8d7b))) (q (q (w 0x8ea375c581150d 0x25ec02e832d17f6 0x1bac28289c70ade 0x2d6211dc5810c3a) (w 0x9f458a8763082a 0x974431823b04ee 0xf440f086808477 0x24fc52a856704ca)) (q (w 0x13e43a4874d0e86 0xcc4197828110d6 0x1f84430897b065a 0x78641c82270b2a) (w 0x15fa32dc65b00ed 0x159c31783d10e2a 0x27a43a182a514aa 0x196c43584f90e92)))) (q (q (q (w 0x89c2ca87e110c2 0x9e413d82771072 0x1a143a4465b83c2 0xa0438a886b09f2) (w 0x196c196832f0c5e 0x89c0f0827b04f2 0x219411d88670a06 0x187441c87e110c2)) (q (w 0x22ec2b941e18b2a 0x218c19683ef043a 0x2f9c30185e70c12 0x2d5430e85811232) (w 0x8ee03b81e10a92 0x2fe42c681f50c51 0x2d5441c897b04ee 0x7d643380770a92))) (q (q (w 0x18a42c68aff1509 0xa0427f8a7b0a5a 0x2d5411d81f5065a 0x187402b81e10a92) (w 0x21a20f0c07710be 0x163c2eb81e10cfa 0x78642f861d00ae 0x64c4c6801d18c1)) (q (w 0x241c31a808b04d6 0xba211dc74d127e 0x16c21f7c62f0e02 0xd3c4a2458f9506) (w 0x243a342c0770baf 0x50c39046eb8116 0x2dbc03c89108e07 0x12f40d884430ec6))))) (q (q (q (q (w 0x4ac09887a3123a 0x218c46d8689062e 0x185c1ae4705844e 0x1cfe2ab83788e6f) (w 0x1e0e43686171489 0x13d40d888ef0f45 0x9f44348763083a 0x202c3c1873704fe)) (q (w 0x20e443686170306 0x1c0c3e0473783c2 0x1dc0c1880b069e 0x60e42e88390c8e) (w 0x1c0e4318a75150d 0x218c3818b3113fd 0x148629087048e07 0x179c2bb8bd3165d))) (q (q (w 0x31e2382c6070c12 0x13e43d1886514f6 0xcb418b8c5f0262 0x148443584ff0e0a) (w 0x202c3818867044e 0x60c1a787c1069a 0x78441c8689132a 0x27fa0c1c0770e6e)) (q (w 0x218c1ad832d075e 0x16043a08b968a43 0x2dac290861b10d2 0x784431834d1016) (w 0x7d4432452180ee 0xd6c13f88690cb6 0x218c64941f590ce 0x140c28c82d48cb7)))) (q (q (q (w 0xd6c0fa827704fe 0x60c34b852103c2 0x1dc39b834d1016 0x179c5b7835c83eb) (w 0xcb419986070f46 0xd3440581e103ea 0x60c34b883900ee 0x105c03a41838e6e)) (q (w 0x21a432d86030bce 0x218c39b81830c36 0x96a03ac68503c2 0x1a2c18b41838366) (w 0x99a0f0c2271222 0x190c0a441f580fa 0xd8c23941498c4a 0x2ec4308425b86be))) (q (q (w 0xa16142835c85ab 0x148607e8a470a0d 0xb3419bc655066d 0x20404381488c4b) (w 0x9641298bf88293 0xdf420084d48c87 0x1024203876e89ab 0x196e2a885328cab)) (q (w 0x1dda342c08b0f75 0x1a262348c3901e2 0x1e2a345c0ef0db5 0x177447e4703801a) (w 0x1cde0f389588e0b 0x1d0614b82990671 0x2abc36484a908dd 0x223a3c1c90711d6)))))) (q (q (q (q (q (w 0x1f44d9478b9132 0x9fc52047a384fa 0x20e61e285728fc3 0x223e3d7813310f1) (w 0x1aa2481c61f0e1d 0x217a48dc4cd0996 0x18d453249338c3a 0x64c18782d49293)) (q (w 0x3f441242d59292 0xa5c256494990ba 0x1b3c1e684b2895b 0xf36262874909d6) (w 0xce24a5c0650301 0x50c40f495985b6 0x26be033817c9307 0x4a24a5c3431295))) (q (q (w 0xd040bf49bb81ba 0xb8c1a240dd81ba 0x26dc45542e38c06 0xb5630e82d4937f) (w 0x2e040c9830f0475 0x187453282d50c6a 0x25aa11dc32f0116 0x19f216ac35f06c2)) (q (w 0x268c178467d8c2e 0x1af630d86bc9347 0x12c24eac2ab14ad 0x17da258c4b30e7a) (w 0xd04420473d8c3a 0x3c38b49d78686 0x16fa4f4c00d0012 0x2d4a4fac2ab085e)))) (q (q (q (w 0x18c0524a1d8c3a 0x18aa092c1251626 0x1a8a517c145028e 0x89c5464a418852) (w 0x245e2638916948f 0xeee0a083bb0969 0x854524c24b0e05 0x211448b879e94cb)) (q (w 0x29be0f38b68922f 0x29d642582271155 0x24be263892f175d 0x229a541c33918dd) (w 0x1ef2546c847044e 0x15dc4804a918116 0x3bc3c14901843a 0x3c5ed8a828f07))) (q (q (w 0x27a644a89e89507 0x21e2564c3811141 0x257a573c8470dd6 0x2e3c47e4af98672) (w 0x2dae1c0897696a7 0x2daa5b7c5811739 0x14ac23d4b6b8116 0x2ebe1ed85b0972f)) (q (w 0x12fa5e9c3730945 0x245fa4c1987b6 0xe7c2514bf5801a 0x2f9441d44a388f6) (w 0xb423b8a1497cb 0x1e7c099883a805b 0x245648a826688ef 0x29405583a9007d))))) (q (q (q (q (w 0xea603e8772807f 0x275a344c2e70d11 0x138462a49d7867e 0xeee26f83ba988b) (w 0x310226fc3750ef5 0x135c529477b89c2 0x262e5b9898a89af 0x2f124c0c1bf1301)) (q (w 0xdbc04d44e389c6 0x1a2e270868a8137 0x2ca2340c50d0d01 0x7044d244d989b2) (w 0x76e0eb81da934b 0x24ba529c4e516c5 0x137460b492f89a6 0x194627286509653))) (q (q (w 0x135a269c4d31805 0x13745bc44d78c2a 0x2de62f18a9a96c7 0x265a3f0c61b0fc1) (w 0x136c1d14bc58c2e 0x136e30b8aac8747 0x2fea0edc29703b5 0x48c0924aad8686)) (q (w 0x49626e84b08247 0x2d02258c40907e9 0x2d0625e845306e6 0x238a128c2510e05) (w 0x22ec5974c1781de 0x12445994c4189ea 0x31662058c4498ab 0x2f4212dc25b1099)))) (q (q (q (w 0x24006800f038a 0x1f3c60b87ae98b7 0x305e43488470f22 0x14ee29e853b1271) (w 0x24e62248a8b13f5 0x7c262fc4490971 0x194c33b865f0002 0x143452a40018382)) (q (w 0xb3410180010a12 0x291c18b826b048e 0x1d0c49f82271222 0x50c324864d1262) (w 0x1f12000c08b0dd6 0xd3c3e741f18dd6 0x197e2bb860a8ca7 0x4a233bc71f0b49))) (q (q (w 0xba38fc0d7035a 0x291e483863515ce 0x22c135851b07f1 0xf144538a8d0ace) (w 0x98440a4c6f8762 0x1ebc0c98333143a 0x291c63784be943b 0x19cc3a1834f0f9e)) (q (w 0x241c30887490d6a 0x16744508347005e 0xd3c57387ce948f 0x241c31a802f15cf) (w 0x56450e87ce98df 0x241c31a8c6f02c6 0x291c0958847005e 0x2b9a50ec3470b3a)))))))))) (q (q (w 0x1d2523c9070c6a 0x12f41d8844b0ef6 0x1f3c48386b5097e 0x291e38b8a47069e) (w 0x2b9e0af814b1209 0x18d457387210f9d 0x291c095890711d6 0xd1c0178a1d0e2e)) (w 0x390c59d1142 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,282282671486287045049480241183),(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,1053922586415644778),(17,515043509127709532471063355532),(19,118211594018951),(22,1630359),(23,11677712430),(30,900811744359817350),(31,435805674616520401644369838214),(40,111611974123661),(42,1058472916629209118),(43,1835103),(44,129207784136843),(47,47193029763942231168648880212066566154),(52,923340190273118349),(58,14362820694),(59,117660227911766),(66,122406174417886809864421391),(77,9187564041576979701936),(95,916177787583101432530488442964),(96,846764701413171340),(97,1121528813669064864),(110,815239504021635225),(115,1292559484488859662),(130,716156463526002742),(131,842272646859301011),(138,1040449725516931207),(141,16175161461),(145,616563054829780458474331816075),(146,7017998479299053705291418459914246),(150,123615100178952994481725446),(164,1825580289944514910987658006249487),(178,120410080764063),(185,1612345298024849446),(193,125359426314385),(197,8966176092743229816966),(198,9150675057029187633305),(199,959370085461631116),(205,8670987639222433071242),(206,32644945066125572801159182),(221,80273610948643),(226,91819019944070),(227,94018043199622),(228,98416089710726),(229,124804368777350),(230,14905419600110310195234),(231,92918531571846),(232,9187577560622870315189),(237,1121528812594897041),(240,32340979549718945017839630),(246,129207784661197),(247,10847144907794660253719),(248,86446460955412531660677167),(250,1360113478899417105),(255,8523413684433464967302),(258,15772115117),(263,15772000413),(278,10994520702001000833034),(279,10994736874783114616842),(280,10994736881380184383498),(281,1085492868750647441),(283,6510329904),(285,2028481149144980412081586842124319),(286,1053944578930204810),(295,38689869460746878073749542),(296,1067478468093370536),(301,1540348726613663766),(320,16712097980),(322,175930450714641),(325,2271877479334687806636249575604240),(340,11585037196439035723823),(344,11289668611578937106450),(345,11289920813158069854226),(346,2312442300355490579888528234397714),(347,9003092100537986285740),(348,11843327642267988451354),(350,1121529913046163639),(353,837769598330101906),(354,1089973376620331187),(355,1089973376486105234),(356,1121528814205984849),(362,36835720118286),(363,837771247731761298),(369,1062953428391919772),(372,891425031574052344718489354278),(387,136351858401432),(396,8966176092744169717964),(400,851278747542053002),(411,247606446115881701997610811420),(412,1026919683100868776),(437,14942313105852063088706),(449,1540414696841625607),(451,14462706768234112671750),(454,8892398125847945208020),(458,1121528809910419486),(462,1044962122311319761),(464,1040455773099180175),(465,4243192539750297124886),(467,16308936861),(468,1116971880478531599),(471,15772262588),(477,12765628834200420605963),(478,12175328519691929477130),(486,4722803383716654194714),(490,1639371844329545772),(491,1630361895557636173),(502,4722848401019082522671),(503,487304290122605574901487157182466651111458),(521,1026944424327389329),(523,1085492869623087313),(524,16712040629),(539,12470404365078758055954),(540,12470512451469814947858),(541,846853145309238580850876645446),(554,133055538421906),(559,134156593750204),(571,8043618171433854951451),(572,120410952949907),(581,125358755643545),(590,1117020815726657748),(593,74961665925842512922214550),(598,72845455256526777952116878),(600,12322861942083848118286),(616,827018908498896212193383628870),(617,70375254482973),(618,576514084456439830),(619,193522167455817),(620,38689205310393581507395606),(621,8120942640),(623,8892389116998885998797),(625,391843407506694158),(629,576514084926357584),(637,194620672491619),(638,108211921663782136048042022),(639,16242262243),(641,15705358563),(642,16242229475),(643,1288077325875011610),(656,391843407506694170),(664,1044962122311188519),(669,18777475348516194467834805788690710562),(672,10551947485558790660121),(673,132506251927697),(674,13282160193960348811304),(675,73451135930705171694969046),(684,9187573055373639614641),(685,74962293209726508034818248),(686,1117024664621220008),(694,1080963972637270070),(702,7464827993182210142120247191535660),(703,1639371844329504812),(706,1085496717980590253),(711,72846451628433328498606256),(713,129206643695786),(718,576527280341000286),(730,8892389116999087431892),(736,13758980284),(747,14362796127),(748,616566986052672832370374303944),(749,112443752355270242096021554),(758,1117027414004367540),(764,4722848419712995123226),(776,28992077918),(783,14351864145614343323654),(784,38690090808156164995727385),(785,14499438098204019736582),(786,247606446115877198397983440924),(787,14315123789751604543522),(788,963869287847886934),(789,14942159955973048975366),(790,15089733908562725388294),(791,15089887040847405711394),(792,3449143),(793,3023169),(794,3514655),(795,3547451),(796,70376865202270),(798,16376496189),(799,3449113),(800,3514649),(801,1121528813870096557),(802,3514653),(803,3383583),(807,14315123807345938333762),(808,70370824765457),(809,131953677172766),(810,131951059804241),(811,3187043),(812,3186983),(813,1121523314097201318),(814,3186987),(815,16376103021),(817,3252597),(820,1094503917570941109),(821,1914089222441812010),(823,20335034462),(825,3547439),(826,112443752355270242096283730),(827,38689795660256485818630192),(830,66528037552175),(831,7896026205551489368087),(832,33853944681719847509622818),(833,1639371844329496620),(834,819741997224288271),(835,3547447),(836,711652309847171095),(837,1288077325338140697),(838,1085494517279621265),(839,2974011),(840,13208332681418425950255),(841,1099011914909573335),(842,80273610948709),(847,3547457),(848,576512433041326102),(849,2028448957264014187361744988487686),(850,14647165200672710262850),(851,136905372598477),(852,15052993570294320398402),(853,120410617634973),(854,3318091),(855,3023183),(857,3481935),(858,3514703),(860,3187027),(862,62128715694127),(864,2028466291749552949036331521163270),(866,3449175),(868,3514711),(870,3383643),(871,3416411),(872,3039579),(873,3948044635120968810538),(874,3514715),(875,247616118703174372530829410332),(877,1288081173628837910),(881,3514721),(882,1035926881885814886),(884,1089951383434608754),(885,1288079525166833695),(887,3383655),(889,3449191),(890,127007083511974),(892,2089335797133173826439968242941962),(894,2271889873848535090615370251567138),(897,1026919682631098536),(898,9187573047676253159636),(900,4722803376016045850646),(907,1080944184179867760),(909,1933433),(910,576514080697958417),(911,55616380669045303061651592),(912,4868347812609248494533456505348190),(913,3383667),(914,3416435),(915,35063092006408789468790858),(916,1103507266723184821),(918,1116972981198831736),(919,289712427268365160154757873716),(921,576508585757302815),(923,38689426680315922522431502),(924,1540278906819895327),(926,206716307046497),(927,8892380107599735521449),(928,8892357563211104788625),(929,3416427),(930,8590704700),(931,74962293182703809416765640),(932,27918336094),(933,28186771550),(934,28455207006),(935,614091710584585833374241325254),(936,15302533308),(941,16711639221),(956,810742502202212376),(957,12322888959833321889823),(961,38689205319406831834226713),(965,1089970077414260850),(973,132502963200081),(977,576493740806717457),(987,4685796233235572398658551666794634),(988,132506990542969),(1002,1999021),(1003,1121528814205984976),(1005,819735405792378934),(1007,837749804301860922),(1008,1657386792527863855),(1009,1876156),(1011,981864992377716826),(1013,1008886590141939808),(1014,1540294300586926102),(1015,7822338331537795268742),(1017,57128644878783260614418486),(1019,16376488141),(1021,1121529913180643543),(1023,120410617782393),(1025,1558304301049856026),(1027,10551960978765486702617),(1030,16308994229),(1031,1878064824006098994),(1032,1540294301392265303),(1033,6715331001493094449206),(1034,4722789854223926640666),(1035,238047958712342),(1036,1080963969751326737),(1052,1062978719373934731),(1056,837768498281513018),(1081,15369715807),(1088,1008905284121591904),(1095,8855419025868774957083),(1113,123709018071185),(1114,1504264404458881094),(1115,196819561537603),(1116,196819561537571),(1117,125358554357963),(1118,2629919),(1119,1445707159513022486),(1120,2029358046731238031374),(1121,9150621011627119288416),(1122,4722789847626051567654),(1123,1288079525166702614),(1124,708176663915671796788658708502),(1125,29059186736),(1126,4722789847624977661966),(1127,3449209),(1128,3088705),(1129,576527280542384176),(1130,175929444524049),(1131,8264979067335235330075),(1132,1094503917638443206),(1133,3383599),(1134,4464634540575601442896),(1135,193520556703775),(1136,13872528070710125273191),(1137,10551960980964509982742),(1138,27717009502),(1139,1085492868750606512),(1140,70376865300574),(1141,70375254507612),(1142,70375254507600),(1143,175930450862109),(1144,3481959),(1145,123159665287320),(1146,1094495120404357241),(1147,74962256293719262832951494),(1148,1933429),(1149,3547423),(1150,9003105606939157643476),(1151,11142297321521979711530),(1152,586835264922934209310628372494),(1153,13466420430076284846086),(1154,8855419025868775497821),(1155,28723642462),(1156,2482463),(1157,1080949679992578107),(1158,11806898077663377440827),(1159,1288079525166702606),(1160,11142315338119512449038),(1161,1094477525801844870),(1162,28411527860067136033734670),(1163,856725236208822016331158601759),(1164,132506923630800),(1165,123314123386407213708361757),(1166,1026944424796749978),(1167,1044962122311065775),(1168,136905506832562),(1169,132506923581642),(1170,38689094485796358988152846),(1171,55314591967526261657600136),(1172,2892097),(1173,123155906568222),(1174,28412708573288342992797710),(1175,38689205305889981880049678),(1176,3416379),(1177,123159664664662),(1178,123157785616442),(1179,123159933100122),(1180,8966176091094701007063),(1181,16376045725),(1182,14631485535),(1183,3481903),(1184,1445681871819423758),(1185,8486511180284925698087),(1186,14362591327),(1187,8121122876),(1188,8043744286519219970071),(1189,779210707002671249),(1190,157783609884694),(1191,229),(1192,1013430326910402720),(1193,2810143),(1194,3468379737509964496918),(1195,2547999),(1196,1103507265045233832),(1197,15975344268833882234894),(1198,1544761063621574670),(1199,136905506963634),(1200,1094504467595583658),(1201,3383631),(1202,2892111),(1203,136350046101534),(1204,136353804197974),(1205,333304857412976654),(1206,132506251944081),(1207,136355549806721),(1208,132505111470256),(1209,16644833409),(1210,16376537293),(1211,391851652568784910),(1212,95668115595310),(1213,70375052902448),(1214,1089973374874959933),(1215,136350046027871),(1216,247605539200129040543652315146),(1217,6863008500583537827867),(1218,8634085096041432768608),(1219,16309330130),(1220,132505111175335),(1221,9150670557827942449320),(1222,576512431430483982),(1223,16174882992),(1224,3481969),(1225,15772237997),(1226,3383659),(1227,175930450763793),(1228,1396179110363324454),(1229,120410080534685),(1230,3449203),(1231,29922832695026112912244742),(1232,8966144560948097646746),(1233,16624574905800796888285198),(1234,2028404386284037923462673126735878),(1235,2028404384168011861222355525255174),(1236,2170465435547780508135207559380998),(1237,1693423836756598869),(1238,1121528813870399654),(1239,7563885732483294199953),(1240,11142315338119445266446),(1241,4722636725238720970766),(1242,21476384896),(1243,9150422825756194070571),(1244,132502963167313),(1245,55617266144289887205113992),(1246,120410617634975),(1247,9150639005139001606187),(1248,11585073225236054728730),(1249,8892393616199057277072),(1250,1693423836756582503),(1251,132506923581610),(1252,1998909),(1253,13651113095330943262770),(1254,1121528814205796553),(1255,16376537323),(1256,13651108582383788974135),(1257,136355885498548),(1258,38689869402176441069002778),(1259,103915124400186),(1260,4722888963654916227154),(1261,133605361148051),(1262,3481963),(1263,1933493),(1264,32644945066126123295170586),(1265,1121529913650462902),(1266,549957784193497929607120731413282958934050),(1267,892989),(1268,1080962878159519856),(1269,1085497268072218825),(1270,16711852220),(1271,131953073455153),(1272,131951059410991),(1273,1693419987928932447),(1274,111829881506892948957519927),(1275,1035946125889290374),(1276,134705476894920),(1277,125359426822348),(1278,123709018071197),(1279,136904500322508),(1280,125358554316999),(1281,1914089222441615402),(1282,136354072559711),(1283,1085497268139327537),(1284,15101141152),(1285,1933525),(1286,1094503367010066636),(1287,129207784546474),(1288,133605831123122),(1289,86871082655759),(1290,14362927238),(1291,1585329197751713809),(1292,129207314784410),(1293,118211594494102),(1295,6973675491067398676618),(1296,1288077324264357913),(1297,4722789871818260496410),(1298,576514083986686022),(1299,1099011915513651410),(1300,128657559011532),(1301,3468235611326772330510),(1302,7505387856700126030729720984199195),(1303,122407096840672632358789126),(1304,1121528813870252208),(1305,247615514129579596624601300998),(1306,125359426732185),(1307,16711401567),(1308,1085437887061434462),(1309,157232243359761),(1310,1288077325875011598),(1311,130306826453197),(1312,156546505898354161178027518096747805097990),(1313,193521630584924),(1314,21542994014),(1316,1026919682966642856),(1317,576527280341049438),(1318,4243161012350123974670),(1319,1657386792527921249),(1320,1085494518957400233),(1321,70371898548246),(1322,13355929156955920621615),(1323,4722789854223926706202),(1324,53199119357155448965939336),(1325,4722789871266356781078),(1326,1058466323049701515),(1327,9187573055923261440200),(1328,4722789853673566847002),(1329,14698102867),(1330,1049464069583937707),(1331,4722789869067065245721),(1332,75264598474123358187970760),(1333,62129655578721),(1334,125358487208136),(1335,108203104088588605979025455),(1336,851282595832750218),(1337,16376094877),(1338,9150639005135377129515),(1339,1414162721943052317),(1340,13208413754460270772294),(1341,1121523315976364201),(1342,1121529913046130869),(1343,1044962122311327955),(1344,119861130453138),(1345,73450656238788712510881960),(1346,1044962122311319752),(1347,16712098028),(1348,7302553858654636807934968194588744),(1349,129207314825421),(1350,8855491099955487432747),(1351,134156526633169),(1352,837756396002205711),(1353,1396163716932059167),(1354,1062978719844090060),(1355,16309387477),(1356,12322934004627232448586),(1357,134156526633164),(1358,576512431430483985),(1359,950361788171845811),(1360,2028456387322249135360833805762570),(1361,1693419988130340967),(1362,16309199036),(1363,123709018054801),(1364,123708816728209),(1365,123616539322239865447612450),(1366,16174653597),(1367,576512431430516758),(1368,66528037625903),(1369,1540294300586926150),(1370,21475631164),(1371,27649900592),(1372,14697521179),(1373,120410617815245),(1374,1121528813870252237),(1375,13577380161132188532753),(1376,247615514129584100224161562642),(1377,391858249638551566),(1378,4243237584543737929815),(1379,9187559541276088565960),(1380,1080990361923018823),(1381,14698496027),(1382,14697455643),(1383,1121526064889823432),(1384,14698561611),(1385,1121523315976626377),(1386,16175161525),(1387,136355684122836),(1388,64080005226082965445083276),(1389,72846340947976033335107729),(1390,128457260727661745998151750),(1391,133606435250377),(1392,901329760518984575619112189995),(1393,9150675060877680083144),(1394,136904500240588),(1396,16644980972),(1397,16644980845),(1398,1117025214511448278),(1399,15089945614031377539106),(1400,70376328274014),(1401,1085494518957547718),(1402,1085494518957662409),(1403,12766097210211606159386),(1404,75264598415575460902961320),(1405,127558852821206),(1406,163425616307353245215308726278),(1407,132506990485703),(1408,132506990485680),(1409,1040455773166428295),(1410,1094504467595583690),(1411,6288294709540321106910483858055195),(1412,133605831139541),(1413,1044962120432017577),(1414,133605830877365),(1415,132507057742034),(1416,1504253958830006342),(1417,136904500150425),(1418,132506923434160),(1419,127558852821063),(1420,129207314366603),(1421,129207314391179),(1422,1085496717980950733),(1423,62871706699349633019265160),(1424,129207314636939),(1425,15839223963),(1426,13208413748962376736809),(1427,129754922901659),(1428,576510785049116686),(1429,16175161545),(1430,133605830910133),(1431,1089991520709935306),(1432,1090000317138518221),(1433,1085492869623087264),(1434,8043744303020015943879),(1435,1504264404458881038),(1436,1085492869623111840),(1437,14698102859),(1438,136355683901645),(1439,136355684163789),(1440,73148646149317537614151818),(1441,8929278094399113953484),(1442,8590925918),(1443,21475762223),(1444,127006881923177),(1445,16174882865),(1446,133605360902291),(1447,8560329705972183711912),(1448,117570471080879847869898758),(1449,1099011914909565142),(1450,136904768413877),(1451,1121529913046376658),(1452,132506923598028),(1453,1121523315976298665),(1454,136354475983053),(1455,10551947485560669921311),(1456,851282596369686674),(1457,1558304301117038618),(1458,13208332681419164295238),(1459,1044962120432017543),(1460,13208386729564038815782),(1461,463918593529339929),(1462,1121530463137489065),(1463,8892389113697733558444),(1464,5903674262249538740366),(1465,16175112368),(1466,1053967671828775112),(1467,136904970150093),(1468,1094506666551582924),(1469,3468235611326772355086),(1470,1445681871819456526),(1471,123615100291544634567647238),(1472,14315123789751940145186),(1473,175930450862133),(1474,132504909906065),(1475,14905419600110645796898),(1476,819754099772031030),(1477,819734303528853558),(1478,1044962120431968431),(1479,16309305557),(1480,100067302621214),(1481,133606435250389),(1482,14698496147),(1483,8523418197380820164758),(1484,1630361895557619754),(1485,8670987648019666911370),(1486,8707921672960638042284),(1487,842261101785809043),(1488,73450951463264431780536494),(1489,70427603630808318149271692),(1490,1450157),(1491,1008885488952279121),(1492,245128752427198072621331791882),(1493,132505111339181),(1494,61661120465599488792330378),(1495,1085481873164558512),(1496,1950085030084952078),(1497,1008921229120831632),(1498,98416425255046),(1499,8966135548799832473746),(1500,1482931),(1501,1094498968963571890),(1502,1098980575740788892),(1503,1094498968963571893),(1504,73450582456316567458594962),(1505,8855274911783164182555),(1506,175929981001745),(1507,8043748777478558138458),(1508,1441222253462552605),(1509,120410952908947),(1510,1116991675178483832),(1511,827016490277817630130642173966),(1512,1040455773099180166),(1513,1117015866649149592),(1514,129666223386726832070721558),(1515,8707800051580771631158),(1516,13651113095330339184727),(1517,124806650757288),(1518,1094503917571063974),(1519,1094503917638443174),(1520,123159598211216),(1521,8892375604000980631728),(1522,8265123232005697019962),(1523,132506923630768),(1524,1504261105521393734),(1525,827014675118119710667733123086),(1526,8301958174457740894356),(1527,8966153565944704819334),(1528,8486321992267675230262),(1529,435806883542358030672054009992),(1530,1026919682631073959),(1531,5030631863957386563715866889134251),(1532,1121528814205984944),(1533,16174776493),(1534,1085497267871031505),(1535,576519582283071502),(1536,1085482420772519966),(1537,576514084926349341),(1538,7490215850328657715346),(1539,136905036882101),(1540,576487143736950822),(1541,794716),(1542,1089950282312196177),(1543,1012654900665982928595003260938),(1544,120410080764061),(1545,1396179110363324438),(1546,1121521114201645228),(1547,5801363422547628973613459480379486),(1548,130306826412186),(1549,981870484633411611),(1550,86446239585475346231975950),(1551,75264524642109965081100456),(1552,136905507012792),(1553,8486484121854260568154),(1554,1008926170479853643),(1555,963853886832238615),(1556,8633913996085943459883),(1557,544988887534764112),(1558,32342123247851515010080785),(1559,61662153550824910076674192),(1560,66526963810384),(1561,711654509138894875),(1562,6862891406993494630427),(1563,7896044219949998620695),(1564,963870386016215063),(1565,69518842685763405895426071),(1566,9150620988537844391975),(1567,133605361377434),(1568,73148424815413003669897376),(1569,1396163716931960863),(1570,1504258906229702670),(1571,1008893184392421391),(1572,1441222257086529583),(1573,11437247068317056942099),(1574,4722789847075221848081),(1575,747786514375139103323181146126),(1576,16644964481),(1577,1117027412125221016),(1578,1085492869622661273),(1579,7895918079570966880271),(1580,12322934004626560786446),(1581,69823878815973622005727400),(1582,70126220951324129169359015),(1583,133605361377482),(1584,117570471193471488694116358),(1585,1121530463808970936),(1586,6510051359),(1587,16616688732437931716369072554770653190),(1588,1085495068646047889),(1589,1085496717511073962),(1590,1026944420635943057),(1592,1121528813669064913),(1594,117570471175457090184601610),(1595,10884029392041627942946),(1597,1085496718316142761),(1603,125359426601120),(1605,503637843795665278203456558679590902759458),(1607,1121529913650503862)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c8250ec43f0b99 0x1bac3e94721869a 0xd3c43e884b103a 0x2312523c9070c6a) (w 0x26fc45a85670a36 0x12fc1d883c51156 0x1d2435a8743148e 0x22bc40e827f120e)) (q (w 0xf163908347114a 0x99429e89b70af9 0x21437c8713039a 0x50c48783cd00fe) (w 0x216c400834f0fa6 0x239438c80b11136 0x184433989070c6a 0x212c35e832f0662))) (q (q (w 0x21b228dc81d04fe 0x12f41d8844b1532 0x1ad428d887d172a 0xd1c1e2872d120e) (w 0xf1639088a5115e 0x1694198832f0a75 0x2bdc4fb451b86b6 0x136436e80e30d9a)) (q (w 0x146a26cc4071486 0x191c34b864d1322 0xf161a683c48a37 0x21f229dc34d1039) (w 0x55c0b487b31806 0x23b229ec3c50e42 0x130c351440d881a 0x232447580fb01ea)))) (q (q (q (w 0xf343d9814d0fa6 0x216c400887d1806 0x18d4020812b1136 0x31922bec40d120e) (w 0x1b363e987b30666 0x21b42be816302b2 0x13643e9457d9096 0x14f42be812b069e)) (q (w 0x1c8443e88af078a 0x101c28d86ea89b3 0x226c42d880104fe 0x14ec3e9887d1096) (w 0x131c26287b3029a 0x229443e84d90986 0x1c8445783c50a7a 0xccc35e88ae89b3))) (q (q (w 0x13640ac853b0f66 0xf14390853d1096 0x10bc19782b289b3 0x11425a881514c2) (w 0x1aa433d862d008e 0x243c07d84c306d6 0x52c3e988c911d6 0x103431a86d50f66)) (q (w 0x21b44838c03079a 0x4ac44d885b1002 0x27dc43e884b0162 0x33c06388af05ce) (w 0xd1c1e284d90e5a 0x1b3442542b38e42 0xd1c159815f02aa 0xf1439084d90e5a))))) (q (q (q (q (w 0xf1652289968567 0x10360e081c30b7d 0xde2159ca390565 0x9345fd44d98e8e) (w 0x14ee5b7851b938e 0x14f60e581c7138d 0x15f64e3824d16dd 0x19ee06680cf0b9d)) (q (w 0x3192219c4331481 0x226c42d88010476 0x1f4c1a3884b103a 0x8ee1a682b3069e) (w 0x2ef2366c4e100e9 0x13943e147218faa 0x1d1e1a7872d89ba 0x15a40ec46108a5))) (q (q (w 0x13943e448c593f6 0x232627287ca8f93 0x23124dbc4e50f9d 0x23162248a8b130e) (w 0x1d924c3c4dd10f1 0x178c50e4a3989ba 0xafc22685ce943b 0xd3455889789483)) (q (w 0x28dc4db88c912fe 0x290e1e084b892f3 0x1f42522c4e50f99 0xf6c59744e589ca) (w 0xd3c4bc4a4786e6 0x144c28a85ac92f3 0x11f424184d89533 0x1f2402b8979090a)))) (q (q (q (w 0x27ea573c34f0bae 0x2b9c20885d70f92 0x25e61a7805712f2 0x25065a3827f1281) (w 0x112423a84ff11ed 0x1f243ff89fa91ef 0x23dc2eb805712fe 0x15c3e4848312f2)) (q (w 0x112457149798bae 0x120c4fd89791516 0x1f242eb805708fa 0x290e5218a2892f3) (w 0x15c242834f12f1 0x102c3b249798bae 0x13762bb85a309ba 0x2cfa3a3c9790e8d))) (q (q (w 0x1d1c54c89fb090a 0x27ec47a85d700ae 0x2a642eb848512fe 0xd3c396874700ae) (w 0x121459e89fa8baf 0x25142eb80570e8f 0xf644fd48f58f92 0x15c47a84490972)) (q (w 0x1cb43e489450bae 0x2cfc4fd45d7869e 0x251402b84850f92 0x2b5c47b8a3e91eb) (w 0x27ec241847d11ea 0x251402b84850f92 0x1f24241847d15c6 0x23de4a28057090a)))))) (q (q (q (q (q (w 0x2b5c2bb83eb0ac1 0x1cd4377899514f2 0x13e447a89b713e6 0x25fc23e84e5148a) (w 0x23244a28057090a 0x11f42418ae311ee 0x251402b84850f92 0x120e55d8a2887d7)) (q (w 0x1cb2272cbb10e55 0x1ffc51443eb87d6 0x1bbe1f5844912fe 0x251233fc6890cfd) (w 0xfaa377ca370dde 0x1cb44a286ef118a 0x3062377c19907d7 0x27ec1f58ae90332))) (q (q (w 0x15c27a894f00ae 0x112437784bc8333 0x66602b84f50332 0x180a377c58b0f71) (w 0x26442fa85d109ba 0x235434c869b119e 0x27ec37789870512 0x6644398a051472)) (q (w 0xfac30784f50356 0xa8c175419980ae 0x183e1b98a0c89bb 0x2c62270c4e100ed) (w 0xd2c270416382c6 0x1cae1a583ea8d37 0x6641f585d70d35 0x1a6e1448abe8333)))) (q (q (q (w 0x175c1a5848509c1 0x66602b83eb0332 0x1c6a396c54915f5 0x24f40cc89fb07be) (w 0x1214502805710e6 0x1c5a38dc93d00ae 0x1d1a0aec15d02c2 0x15c4a784830892)) (q (w 0xde20b0c71b0332 0x5842704483912a 0x2a520b0c72b0bae 0x1d1c0cc472b8b02) (w 0x253c49c419980ae 0x138402b81610e36 0x15e1f585d70696 0xd2c366894f0331))) (q (q (w 0x1d1402bc05707d6 0x66602b88ea82c3 0x15c1ac80ed117d 0x79c337826a87d7) (w 0x17e444244e180ae 0xa243b645d780ae 0x19be1a788268bf3 0x21ba366c40710f1)) (q (w 0x185c43e41f183e2 0x1d1602b88e48e37 0x2c023e4c2950d19 0x15c4bd47ff8b02) (w 0x20d4099880690e7 0x15c3ca87b30fa6 0x22fe0768a52912b 0x231614b82991081))))) (q (q (q (q (w 0x229a0a9c1530395 0x7cc32d48c9880e 0xe3c0fd85348cb7 0x54e0ab815291ab) (w 0xfe41fb83b51191 0x3b436d415780ae 0x15c41887cf0f22 0x79c61d87ca9193)) (q (w 0x22840f3883091cb 0x23d6169833691d7 0x1b6a3a5c0570e95 0x136a47bc057129a) (w 0x15c51144db80ae 0x25162c08608927b 0x2be22acc2130ab1 0x15542d6494d97b6))) (q (q (w 0x64602b819092f3 0x11b20cac0570329 0x15c278446d80ae 0x13b602b84ec89e3) (w 0x65a0c9c0570325 0x15c259419780ae 0x12be02b84ae8967 0x11c2277c05709dd)) (q (w 0x15c239447180ae 0x11be02b846e88e7 0xfd225ac0570969 0x15c1fb43f580ae) (w 0xfce02b83f287ef 0xfe21f8c05707e1 0x15c49243f980ae 0x25ee02b898c924b)))) (q (q (q (w 0x28aa466c0571199 0x15c50b497f80ae 0x238e02b88e2930f 0x299a350c0570d41) (w 0x15c474498d80ae 0x184602b861091d3 0x241a3a4c0570e91 0x15c3a6490780ae)) (q (w 0x26de02b8a608e9b 0x2aba21dc0570875 0x15c58849f380ae 0xbe02b802e940b) (w 0x23b2506c057179d 0x15c12748ed80ae 0x276602b89d8849f 0x8da46ec05711b9))) (q (q (w 0x15c275423780ae 0x201e02b880689d7 0x24b250bc05717d5 0x15c60e492d80ae) (w 0x28ae02b8a569447 0x30aa51bc0571861 0x15c39b4a3980ae 0xf3602b83cc8e6f)) (q (w 0x313240ac0571029 0x15c54e4a4580ae 0x1e0e02b878294af 0x2dea33ec0570cf9) (w 0x15c35e4a6180ae 0x275602b89d48d7b 0x2452525c0571495 0x15c258491580ae))))))) (q (q (q (q (q (q (w 0x299e02b8c168963 0x1b6a31cc0570c71 0x15c12d46db80ae 0x19de02b867684b7) (w 0xf12159c0570565 0x15c57843c580ae 0x167602b859c953b 0x296a4aac05712a9)) (q (w 0x15c5a24a5b80ae 0x15e02b823a955f 0x22c11dc34d005d 0x2afe35389fe9577) (w 0x2afa4aac0ef12a9 0x22646384abf9132 0x297a55fcabf15cf 0x1b242384a5f929e))) (q (q (w 0x2bde24a8a5e95e3 0x19fe61c867f0f75 0xb5a57cc34b0369 0x257423842d785e6) (w 0xba179c0f103ce 0x123c57b495d86a2 0x138c4164af7957e 0x2a52271c8650f96)) (q (w 0x30d2580c4110b4e 0x1d8a588c191118e 0x1ec0ca4b1998ae 0x2d1647d86da967b) (w 0x249603d82891249 0x24b25bdc349005d 0x8ea5d8c3b5044e 0x22f40c94bbd9892)))) (q (q (q (w 0x2f260988bc9179f 0x9dc13f8c691159 0x300e04583f697d7 0x13be1fe84c509dd) (w 0x65260bc1310325 0x101c27840e781ce 0x116405e86a2983b 0x1f5c12a8a30817b)) (q (w 0x474059819084ab 0xcbc1ab40b381ca 0x87c112862b039a 0x9a413381df03ca) (w 0x1ba21abc69f0ce6 0x1b72351c08f011a 0x18d44834c2b8e8a 0x5f409380ae9863))) (q (q (w 0x1842626c067186b 0xcb432f4c578d3e 0x1840a6817c98d3 0x17b424d80e098df) (w 0x26d406045ed85ca 0x89c4db46a38d46 0x19c35180aa936b 0x25c445646a38346)) (q (w 0x9dc3518771081e 0xc241ac835d12fa 0x2b943a2869707f6 0x31a43f0440f9132) (w 0x1b8434f899106b6 0x9fc30d84f10dce 0x185c55746a3880e 0x25c624788b10dc3))))) (q (q (q (q (w 0x25c4444861d02c1 0x25c62328607065a 0x264632586311885 0x1b462df86d10969) (w 0x2b3a557c42f1279 0x136220dc41b082a 0xdcc20884df0a9a 0x1cfc2da44df86da)) (q (w 0x1cfe1fd83f08b6b 0x181a634c42f0969 0xe543e94c7385ba 0x31f61a881b498f3) (w 0x64a481c9030afd 0x220263fc6b711f6 0x30b43e24c818c3a 0x30b630e8767110a))) (q (q (w 0x320e30e861b110d 0x7640e981d71901 0x181419e8c80990b 0x185c4254c07980e) (w 0x323630b88b09913 0x220a648c555180d 0x186c4564c938c3a 0x325e30e8884992b)) (q (w 0xb765d582dd1901 0x211a64cc61d104d 0x18744444c9b8556 0x314424a8c82993b) (w 0x327e30b88aa892b 0x2a0a650c6171799 0xa042e6864305b2 0x14b429984ff041a)))) (q (q (q (w 0xaa2541cc630a92 0xbc52a868f8d1e 0x24d4005823d04ea 0xc6c27b852b05ae) (w 0x190c2bb85a9053e 0x2a1c2e685c9065a 0x8f66318c970502 0x120a13ac95308dd)) (q (w 0x185c3d9452b8c36 0x4e40a18967034a 0x181c19f8af89947 0x329630d884695f3) (w 0x21e2653c61b0f5d 0x186c3e74ca98c36 0x32b630d87909957 0x1b1a657c61b10d1))) (q (q (w 0x2b14408857715ba 0x1d9a56ec4f90702 0x13a41b186a5080a 0xc445b184b508b2) (w 0x198c64082cb0bb6 0xbc3888295051e 0x2e6411182270afe 0x1b543a1872517d2)) (q (w 0x147437b86f10d6a 0x320c2ca89730bde 0x13a628684f9076a 0x187c51784350969) (w 0x88c2bf870f0e26 0x1d0c5cc81bf0456 0xed437b86f10daa 0x10d415786d08cc7)))))) (q (q (q (q (q (w 0x1b46387857e855f 0x1bc611582231205 0x18dc31ec63d062d 0xabc3788b990e1a) (w 0x11742dc46f7876a 0x10ac38386d3133a 0x187c378864f1732 0x22e437b8147028a)) (q (w 0xd7c1bf83850cc6 0x320c2ca850d09d2 0x117439344e989f2 0x1c1c4ce84a90cea) (w 0x187443f46638ac2 0x51c115863c8ceb 0x5160a282ae828f 0x10ac25a8663095d))) (q (q (w 0x51431687310d52 0x1474010837f028e 0x1b5445b88b90a3e 0x1c1c38586370de6) (w 0x155427485610e1a 0x16c42d685370bf6 0x24cc57283cb0b16 0x321464184f915ba)) (q (w 0xed433a89730bde 0x23f44ba8ae48043 0x8464e85dd171e 0x32146418973126e) (w 0xb5c1d585fe8043 0x257c2e48a6901a2 0x1a9c5ba41458bba 0xdbc2448b42828f)))) (q (q (q (w 0x840a2814706da 0x320c4b98c970a06 0x861848c93190a 0x840a2c6a716b1) (w 0x866428c8312e6 0x24644bc85fb180d 0xabe64189730b02 0x25cc2d685fb1921)) (q (w 0x17745a942d79906 0x25cc49b8ac5193a 0xb74303437f9266 0x25cc2ff82dd8426) (w 0x17745a1442b9906 0xdbc4c783ab0856 0x162c572837f028e 0x325c28182d70aee))) (q (q (w 0x324c0108935055e 0x866428c8312e6 0x13fc2ee82dd1841 0x24642c58ae515f6) (w 0x842a48a310fae 0x866428c8312e6 0x51e03e861d0ecd 0x1822157c3471269)) (q (w 0x15cc61642d78636 0x974304834f0642 0x34425e89371766 0xb1c162800b019a) (w 0x2a1c13b82d7126a 0x25cc64185a90832 0x325a163c021074a 0x39c10e82270ae6))))) (q (q (q (q (w 0x320410582f701c6 0xd3c12985fd1256 0x106413b86090c06 0xe945d98c830b52) (w 0xabc4b982c70042 0x324c4ad86b6855f 0x13fc1da852f07ea 0xc7449b8573192e)) (q (w 0x3204591820b097e 0x9dc1fd860904a6 0x16ac2d48419150e 0xe945d989731906) (w 0xb1e1578c990042 0x13dc10e84e50b75 0x2ec464b8b6f0ae6 0xd141a9899b126e))) (q (q (w 0x182430182530ba2 0x326416389350556 0xe941fd8bb3055e 0x327420c827704ba) (w 0x25cc64185a9150e 0xa5c64042af8042 0x16a420c82af0532 0xa5e0108c8312e6)) (q (w 0x3214641841b12e5 0xb1e3968c92855f 0x1d0c2b084f706fe 0x24dc1da83f50d62) (w 0x10545ac8c9707f6 0x8cc23f82af0aee 0x846418c8512e6 0x10542308b591452)))) (q (q (q (w 0x32140108c830466 0x180c2fd85ae855f 0xa5c157842107be 0x841d28c8312e6) (w 0x15dc56282c6852f 0x24dc64b847f1266 0x327420a8b591452 0x8cc23084650b92)) (q (w 0x25cc6428c830042 0x321401082331416 0x8f454142af9906 0x28a415784ff0a06) (w 0x119423f846116b2 0x1c40a38233082a 0x846418973052e 0xac11e4147990a))) (q (q (w 0x140c5148a830722 0x11fc2308b5909fe 0x8cc20a82af08ca 0x841d28c8512e6) (w 0x1064640402b9906 0x320c4b9828f0526 0x16bc2fd8974847b 0xac21083df047a)) (q (w 0x841d28147005e 0x327a010c9731906 0x3232015c02113fe 0x27fc4524147957e) (w 0x8211ec0210c2e 0x328214bcb7317fa 0x253c4ff42af93be 0xa3c14982af058f)))))))) (q (q (q (q (q (q (q (w 0xa5e0108411052e 0x104414b851513fd 0x13fc57d42af8042 0x2c5d642d78b6e) (w 0x2ee416180cd068a 0x1734303834d0692 0x163420e82d7191a 0x119c23289fb0b4e)) (q (w 0xabc2798b3308c2 0x104414b85150b02 0x2e3c59942d78042 0x140c010851509e6) (w 0xb7614b858105ae 0xb740a38ac512d1 0x28a438d82d7047a 0xabc59989fb08c2))) (q (q (w 0x14542bb85810056 0x842798411052e 0x2b1457d823c852f 0xac4b485770b4e) (w 0x2ba4010841116b2 0x2d6427f8a290e36 0x10441bb847d091e 0x82157c021028e)) (q (w 0x118415742d7882e 0x3222157c94f05ae 0x13dc18d85610d1e 0xed42e6829f171e) (w 0x181c2bb871b065a 0x118454b802b1452 0x2bdc5998b5908ca 0xbc4a782af0b6e)))) (q (q (q (w 0x8420884f3052e 0x32246518314852f 0x1584386831b0c6e 0xa5c27a8b8f09ee) (w 0xac514871b076a 0x181c1968a970aee 0x2d6423285cd053e 0x84247837706e6)) (q (w 0x3c441a42af88c2 0x2be216bc6170f2a 0x8f42a685b30532 0x163419d8ac51942) (w 0x322457486070aee 0x1b0c36784b51946 0xa5c27a849108ca 0x51c217802b076a))) (q (q (w 0x1c6c23e8969055e 0x11841bb8b591452 0xb76010848f06e6 0xd1c6448ca313c1) (w 0x2ba43038577065a 0xed414b84f508ca 0x14d40fc802f0056 0xb5c27f8ab306f6)) (q (w 0x204411e84910fda 0x51c23e896905ba 0x2d64514871b055e 0xddc010848f08c2) (w 0xeac57d402b86e6 0x2b12157c37913f6 0x25a45a1871b15d6 0x327c01089fb047a))))) (q (q (q (q (w 0x74c0eb8ca085bb 0x185c41a436f83b2 0xb7427f82ae86ef 0xac1b78b3f16b2) (w 0x27fc0a3c021028e 0xa5c353894f0042 0x146426c4147828e 0x16dc57b836f0056)) (q (w 0xeac0108297028e 0xb7630b88a4855f 0xb742a68bab1941 0x16dc57b8297055e) (w 0x51c30489df0042 0xbca157c2970b5a 0x77446042dd8702 0xeac16e823d0a66))) (q (q (w 0xddc0158379073e 0x28d44fd896905ae 0x51c2db8af706de 0x25b44b3423d8042) (w 0x8f216bc3a90116 0x1e5401583791696 0x2bdc16b836f146a 0x8f601081470b6e)) (q (w 0xdbc0158b4b06f1 0x840a385b715ee 0x39c1a389be85bb 0xbc4fd896901de) (w 0x2bdc1b78a350f2a 0x39e01081470b6e 0xb74073834f12cd 0xabc2c582d7047a)))) (q (q (q (w 0x840a385b715ee 0x31f2073c617005e 0x32842f286070682 0x39c56d898f0526) (w 0x162c51a83790756 0xdbc01582af0b1a 0x13d40a385b715ee 0x1c0a073c021052e)) (q (w 0x2b542a6860904a6 0x160448c8b1512c2 0xa5c0738b2b09b2 0x16dc57b836f0056) (w 0x32aa015c021028e 0x51e07780e786a2 0x19fc1a488c71949 0x1c341a68cab11f6))) (q (q (w 0x15dc27b856106a2 0x12642428a870e0a 0x840158c51091e 0x275c303423d894a) (w 0x32bc2a088c7194e 0x314424c8cad090a 0xac07380210056 0x12145ad8afb0bf6)) (q (w 0x39e010802b18a2 0x2bf214bc61b1141 0x28b412280190176 0x148c02183a30ace) (w 0x283427c8381158a 0x23c435988571142 0x12d439286c713ba 0x10bc23786c30d9e)))))) (q (q (q (q (q (w 0x23ec073861b076a 0x13fc12e846f0d96 0x8f464a842f0abe 0x31442428caf076a) (w 0x32bc0a3802b0042 0x314424c8cad090a 0x13d200cc02b0042 0x20c205dc1ab0826)) (q (w 0x32ac30d80e7869e 0x126465680ef01e2 0x846288485195e 0xd1c46441478056) (w 0x1b2c47d84990696 0x31442428caf08de 0x329430d802b0042 0x51c00c802f044e))) (q (q (w 0x31442428caf085e 0x1dba11ec02b0042 0x32ac05d89f103ea 0x23ec11e861b0d16) (w 0x51c23786cb0ce6 0x32b42428caf085e 0x123c29583750932 0x84015849518a2)) (q (w 0xd520a3c019005e 0x27c46288281065a 0x1a2c65580bb0056 0x1584386869f11f6) (w 0x2a1c382857709ee 0x12146578147192a 0x14ac1ba8499195a 0xac24a8c51091e)))) (q (q (q (w 0xbc1da84a50042 0xcb40f040198032 0x12fc1408ca50256 0x27c42428b2f02ca) (w 0x125429583750176 0xac0108c51091e 0x1c3c1c1861e828f 0x19c41ea86c50d6a)) (q (w 0x8fc09a81370cda 0x7840ce8911125a 0x32bc6528a8d068a 0x157c0108c51090a) (w 0xac65388570ff2 0x277c304834b065a 0xec41ec83db13fa 0x32a44f8807d028e))) (q (q (w 0xdd405d876f0032 0x314424784950a56 0x186c4ae802b0042 0x11bc4a98190826b) (w 0x28fc25f84250256 0x14b414b413787b6 0x1c942dc84f9028f 0x11bc00386c3142a)) (q (w 0x13fc64a842508a6 0x17ec2e8855f150e 0x32b407781370c06 0x32bc09a8cab0932) (w 0x14ac00c8ca9090a 0x31440108495091e 0xe040a3419d8056 0x12f4095895506f6))))) (q (q (q (q (w 0x180c27f85fb033a 0x32ac0778137150e 0x32b42428caf026a 0x3144247852b0932) (w 0x32a42af8021092a 0x299a00cc02b0032 0x1dbc47d83491552 0x22c03d86cb005e)) (q (w 0x61c0778a4d0fda 0x1b2c34f8354826b 0x1fb407880e6826f 0xd4405d89ef026e) (w 0xcb465481351956 0x2a1c3048c951662 0x32bc30d88a70b0e 0xdd424c8cad090a))) (q (q (w 0x1254628848f0a56 0x6601580190042 0x25aa010cc7f07e9 0x12e425e83b10256) (w 0x39e2c085d88057 0x207a09ac745156d 0x4de62788430e6e 0x1e9a0a3c42f08e5)) (q (w 0x67600c883d11de 0x7862b783d91529 0x1d2211ec6c908e5 0x2c640c9423f901e) (w 0xc405642978f82 0x280c3a640918122 0xdc0858926855f 0x42e00c8906806f)))) (q (q (q (w 0xb760c882d78c6a 0xbce2fe82df0609 0x16ca182c0a302f9 0x35c0be43558a9a) (w 0xdde1a4807686df 0x64a1bfc01909d9 0x27743a643838116 0x2d1c0458b7c8723)) (q (w 0x6409a43a384fe 0x202c1eac27f0753 0xad616682b48857 0x2a8a239c5e90c0d) (w 0xd2421544958ba2 0x82437e442b80ee 0x13a60d78c5489cb 0x2d62276c6b5120d))) (q (q (w 0x14ae27f886307b2 0x21b413b853711a5 0x14ac3eb85b10b5a 0x15cc00c89cf0ba2) (w 0x21a427f85810a0a 0x2514434452b8856 0x1dc18e85358856 0x18a419d85348a83)) (q (w 0x1504295453580ee 0x4ac14b452b89fe 0x15061fd88ec852f 0x217a2d3c2770269) (w 0x21a420e85a991da 0xa5a2d5c3fb0856 0x21920b2c4bf02ca 0x874270826b0a62))))))) (q (q (q (q (q (q (w 0xed443385751602 0x1d8c03e816510ba 0xfdc1bd85a90762 0x16ac3b1807d07ea) (w 0x241c33988fb0d6a 0x21a441180770c22 0x14ac1bb880b0856 0x85429a416587f6)) (q (w 0x271c58a8919046a 0x14ac215886900ee 0x17ac303423582ca 0x152c31483790676) (w 0x1634537886506aa 0x16cc2d885370b16 0x218c41180770b4e 0x594435842b10d2))) (q (q (w 0x8d43a688f110ce 0x59600c83771016 0x16ca11ac3b5055d 0xd743b182770466) (w 0x2fea14bc863178a 0x1dc2158869067a 0x171419384bc855f 0x155c62b829686ef)) (q (w 0x21b4304858b06f2 0x17942ee85e30c52 0x594215886910c6 0x1dc1a4880b0032) (w 0x58203bc607055e 0xa5e19681658032 0xd2c33f407780ee 0x10ae14f82ea855f)))) (q (q (q (w 0x20b2295c0191219 0x14c641a8613138a 0xffe20183ff0d51 0x241a201c01910e5) (w 0x155e1c0853595e2 0x5412382d1134d 0xd74059811d040e 0x12f200ac195023e)) (q (w 0x27a2059c4b9180a 0xd62103c2f905fa 0x643a44015802a 0xe461c8856685a3) (w 0x2acc23889490f85 0x14ae295883a8b4f 0x16a64198a3d0fa1 0x16ae43c8143108d))) (q (q (w 0x26da2e2c0470c3d 0x158442a45d98556 0x163a2f5c36106ca 0x19f4456458f8466) (w 0x23ba2fec351005e 0x28dc444462998ae 0x1dc42d98beb07f6 0x18e413b827d0a6e)) (q (w 0x641a8802f09b6 0x2b9c45845fd8bfa 0x18a43d8463d8bfa 0xd2c42484f5034a) (w 0x23b2314c63d0032 0x212427f8afb081e 0x18a444480190696 0x103e2fe88b10a92))))) (q (q (q (q (w 0x152420785411231 0x22c431488890032 0xd4429d440f8bfa 0x1a9c47345418696) (w 0x23b460483fb04ee 0x79c2a088a9044e 0x25c420785051146 0x21241a788331132)) (q (w 0x18a444480190696 0xd4401785fd1162 0x103c1ea88ac881f 0x1f82207c351005e) (w 0x9342b845418c66 0x2a9c444424d8c12 0x168c1fd8407181a 0xcb44be86090aee))) (q (q (w 0x643a288730e32 0x21c4d28a928ae3 0x225c42c85a90102 0x168e419840f0fa2) (w 0xc343138c750d41 0x216409f8359065e 0x103c3e887fd112e 0x17f600c87450d2e)) (q (w 0xc540e6c32f0399 0x3e404089a50c56 0x23ec4f9819301e6 0x18a600c86110c6e) (w 0x1ff444b88590bfa 0xd34419840f0fa2 0xa1c13f82831036 0x2e022b8c8490ae2)))) (q (q (q (w 0x64c00e8c611706 0x89c488897b04d6 0x23ec33987450d2e 0x189a2fec0190c22) (w 0x62463a8315065e 0x184431b89a50d42 0x160450546338032 0xf643eb8ad68c7b)) (q (w 0x15cc44c863d06f2 0x18f64e385050b02 0x2bfc3ff854b1719 0x271c282863d0b02) (w 0x141407381e08c7b 0x1ffc2c0889917f2 0x46c2f940e7962a 0x22c41ac8699119e))) (q (q (w 0x14dc4a2832d01ce 0x6431e826d17ce 0x118425e40e7915a 0x4ac3b8898f0b1e) (w 0x64c13b827d10f6 0x184447d88cb0dd6 0x2264073802f0116 0x22b400c840f0fa2)) (q (w 0x163e04585fc81cf 0x50c43d843d1451 0x21642d1862910d6 0x103c3e887fd112e) (w 0x64308868711f6 0x21ea2d1c3731066 0x8d42b2812b1676 0x91c1208249062e)))))) (q (q (q (q (q (w 0x1d243a186110c6e 0x28ec5c28770862f 0x9dc00c861111f6 0x17f620787d10752) (w 0x21ec25f83d9175d 0x9dc2fe812b0286 0x17f620787d10752 0x21ac458848d0f25)) (q (w 0x231c5af85f701da 0x28a42d1887b0412 0x1cd44548461062e 0x6430888fb0e8a) (w 0x103c3e888330752 0xbac1858358862f 0x239a2d1c0190406 0xea413b85fd062e))) (q (q (w 0x22a42c7881b069a 0x21642b888ad01ce 0x1f4444c87fd112e 0xd6a073c849081e) (w 0xf6458f4317979e 0x163e0768a5a8ae3 0x31222fec40f0fa1 0x85448c45418a82)) (q (w 0x6bc5044629962a 0x198e0d28a088c7b 0x13d233ac0ed1199 0x125c571468f835e) (w 0x179c50044918922 0x22c1fc45e78bfe 0x1b0e30d89248d63 0x11ba363c9851105)))) (q (q (q (w 0x1b4e3a586c514c6 0x51a37bcaa913fd 0x272c43b41478702 0x19545d388868dfb) (w 0x1c1e618890e8cab 0x75e0eb8c7104a9 0x318a385c07b0eb9 0x127a386c2fb0bc2)) (q (w 0x28c4232898f082e 0x11c2389cb7318c6 0x1b143a5471b81e2 0x1d8e0db80ae8e4f) (w 0x12f23e1c2950b65 0x3b436d47e1887a 0x15562aa85b29017 0x13d423287471881))) (q (q (w 0x2a401881b68e8f 0x145412840ab8156 0x145603d877284a3 0x2eec2248b970a05) (w 0x178c22185cc901f 0x21262ee85c89047 0x26a42ec37316f1 0x119c2f6409b86e2)) (q (w 0x217e0d18c6e8bdb 0xaca431c6191839 0x185c14242b38c2a 0x185e54c855a850b) (w 0x16d233bc6190ced 0xdd426f41d383a6 0x137e28584e486eb 0x1242272c61d0a81))))) (q (q (q (q (w 0x162c30444918932 0x16d630d8bbc8a83 0x313205ec3630179 0x11a42d3461b835a) (w 0x10ce1b184328b4f 0x1bc22cec61d0b39 0x641ad461d837e 0xace2f782b286b7)) (q (w 0x2a72309c6131495 0x273c54146198c32 0x1e413e83168de3 0x21963718862862f) (w 0x1a72433c5510a05 0x2f6a436cb4710ca 0x12f2451c33d0676 0x2d64514431f863e))) (q (q (w 0x253c599841108c2 0x1f43b748a989ea 0x22c62768c58915b 0x16b245bcbb90671) (w 0x160c0f085b114ca 0x3b441248b9941e 0x50c40148c18f0a 0x1e1c2c7883c9007)) (q (w 0x231e3e2886f104e 0x11de51184770325 0x232622682c10b9d 0xce2469c40909d5) (w 0x257c1408a8704b2 0x222c46185f291fb 0x1f4a2f9c96f110e 0x1caa461c7cb11c2)))) (q (q (q (w 0xe8c443472b9172 0x186445743a38f8a 0x241c31a838291c3 0x284c4f889148707) (w 0xa0412c8a869207 0x1f3c144875684b3 0x244604587ce921b 0x173248ac0191855)) (q (w 0x11b2160c44f0582 0x9442ba49258702 0x3f43e542518ade 0x29c42b94927905a) (w 0x20b4078878c9257 0x211a496c92508de 0xa4c2aa4933880e 0x24d62c189788aab))) (q (q (w 0x74612885e103a1 0x33e06780cd1241 0x17945dc8a6d0b99 0x3c50887ee8bc3) (w 0x3419c800917b6 0xe04493400d8bc2 0x21ca007c46f08da 0x15041bc45e193de)) (q (w 0x1f0433f85568bcb 0x1fbe55489fa8f83 0x21ca49bca0913f1 0x121403b4955921a) (w 0x311435785a492b7 0xed41fa45a58a72 0x4cc619879e8d5f 0x27aa4b3cc1b1076))))))))) (q (q (q (q (q (q (q (q (w 0x28ec3ae49698b1a 0x27cc48380fd0c6a 0x25c6113881492d7 0x74a1acc01906b1) (w 0x20920e9c581152e 0xa4c63d49739306 0x644f888ca92f3 0x255600c895492fb)) (q (w 0x222a16fc2df18e5 0x1c5f7498391c2 0x1ecc0d18772930b 0x89404184e0934f) (w 0x3de07b8c4a938b 0x28c2126c5890499 0x20f22c4cbf907be 0x272e3d387c51792))) (q (q (w 0x2f6a4f0c5010cf5 0x25a42998989101a 0xde41c4854b15ea 0x1f8e3f187510a82) (w 0xd12406cb1d1171 0x2c3412c8281057a 0x211427c8842857b 0x25a65f8882e9173)) (q (w 0x2d624f5c22711fd 0x1ad41fc49f9967e 0x280e00c84ec9403 0x9a118c6670461) (w 0xb5c0c940278892 0x1c9e00c87269447 0x26b45fc820b183d 0x15bc48085749497)))) (q (q (q (w 0xc665c983188adf 0xe942248bb30971 0x38417081808aeb 0x12d2170c00b00c2) (w 0x207425e49018286 0x22de4a788b6903b 0x21c444b8bd910c1 0x2f52430c50f0a12)) (q (w 0x1e42526c90711da 0x28863e785ab1442 0x19da17cc2f91375 0x2340cf467784fe) (w 0x162457249bb829a 0x2f6c4d64a6396e6 0x31742974a6597ea 0x172c2268b6094cf))) (q (q (w 0x26ea536c5dd1092 0x29b414049bb8346 0x1494064847a94db 0x1fd2064c5c90b9a) (w 0x1fd60df81c31732 0x209c3c386211115 0x63c03282b68c43 0x13d45548413126e)) (q (w 0xade5c18c66831f 0x47a49bc34901cd 0x22fc419409f813e 0x39c20783470fa2) (w 0x39e3c980191036 0x23b426184010d51 0x241c37184ef0332 0x4d613d8134823f))))) (q (q (q (q (w 0x22644cb81830ee1 0x1d1434b80e71036 0x2e425a41998032 0x241c36a813d13e6) (w 0x86c06f849c881f 0x1943c5803705fa 0xc401480af05f2 0xa607381ad0332)) (q (w 0x2b201bc1ad1869 0x35c09386e90052 0x3192014c0e7035a 0xa40bf80af865a) (w 0x21ac2d4803700c2 0x226430d848b1626 0x9dc52980e3030e 0x64c09586111196))) (q (q (w 0x6b431a881b0116 0x222447683fb01ce 0xa60cc8019120e 0x18ec06a833500bd) (w 0x187c354891b170e 0x7c1fe812d0c56 0x22c35883f5072e 0x2cec09780b504f2)) (q (w 0xa43d8813310f6 0x294c46581930256 0x191431a86b50116 0x21643fe89070c22) (w 0x222400c881b112e 0x82014c0990332 0x8625e812b15a2 0x1dc400c83c51035)))) (q (q (q (w 0xa649b85fd0052 0x3b44f9830d05d9 0x14ca01bc6110d0e 0x1a8202fc2150416) (w 0x644f98161061a 0x12fc1d88a2c8133 0x16fa06ac4bd084a 0x187c35282a7085a)) (q (w 0x15fc340870f0e22 0x6c12482090b32 0x9ac6048399008e 0x23c4308867316d2) (w 0xf443a487250e9a 0x1e5206fc4f90722 0x1d4a073c4850dc2 0x12ac1fa412784fa))) (q (q (w 0x5862768be8825b 0x12820ccc0190e89 0x86e2c08b2b1416 0x193a153cbdd0051) (w 0xb8217cc4c3098a 0x5360a6885f08ce 0xa2140c2810051 0x2d3401442e193c6)) (q (w 0xc36196860885fb 0x8fa1cccbbb0051 0x10b615585d91572 0x220c44385390c41) (w 0x12764b7888b1286 0x13b63c880f11061 0x39a2bfc61509e1 0x16a633f859981da)))))) (q (q (q (q (q (w 0x212228bc51712b1 0xa22fecc2110ce 0x10bc25745cf8b9e 0x18564d28312895f) (w 0x309a310c9210051 0xee42b345998b32 0x642ab43b98456 0x1a945b281608aaf)) (q (w 0x8b457e8665070a 0x1d2c37983b50722 0x13a42cc41618032 0x2614014463b913a) (w 0x199648683a88c8b 0x64423890b10e5 0xe0e00c83828d4b 0x108a2aac555005d))) (q (q (w 0x25ca035c06b00ca 0x241c31a896b147a 0x6f44d146e98032 0xfd20e0c1bf0382) (w 0x258401447119582 0x112622480288e8b 0xa215dc2bb0051 0x172401445cb8b96)) (q (w 0x17362e680288b93 0xa2280c5010051 0x16dc27f47499226 0x170e2e1802889ff) (w 0xd722e3c5c70051 0x64278435d8032 0x17762ee802889e3 0x17d22f1c5e30051)))) (q (q (q (w 0x642fb45f58032 0x17c600c85f08bef 0xa221fc43f0051 0x111c01444438886) (w 0x114e2db8452888f 0xa2227c44f0051 0x642cf444d889a 0x168600c85a08b3f)) (q (w 0xa2162c5b70589 0xafc01445df8bbe 0x1d4e00c897a857f 0x14123b8c0191199) (w 0x16dc4e945058b6e 0x1e4e00c89aa8f17 0x1c723d8c0191449 0x64350471d8032))) (q (q (w 0x1f4654380288d43 0x1c223fec0191319 0x2a5c01447098032 0x1cce00c87329037) (w 0x2b5a419c85d0051 0x2c2401448598b6e 0x219e46c802890bb 0x1842435c01911d1)) (q (w 0x643a546118032 0x1d3600c874c8e97 0xa2439c019136d 0x2c14014487b9422) (w 0x225e2db8b429113 0x2cba3fdc7fb0051 0x29a401448998b6e 0x22fe2db8b30913b))))) (q (q (q (q (w 0x2cfa466c5b715d1 0x1d3c01448d98b6e 0x23a65c780288e9f 0x2e0a483cb930051) (w 0x644d9490d8032 0x246e5e080289227 0x23b2490cbbf0051 0x268401448ed8032)) (q (w 0x256600c8bfe926f 0x2762127c019049d 0x257c01449618032 0x1a4e349802892bf) (w 0xa2275c01909d5 0x2edc014496b9842 0x25ee00c8a2a92df 0xa24c2cc3f0051))) (q (q (w 0x64594498d965a 0x6362db818c932f 0xa21f6c01907d9 0x19a401449a19742) (w 0x268e58680288cd3 0xa24d5ca7d0051 0x276c01449b3991e 0x194600c8650936f)) (q (w 0x1cda4e9c0191811 0x6452947378032 0xf3600c83cc93b3 0x1e8a40ac0191029) (w 0x6426a47a38032 0x276e00c8a4489ab 0x1e0a4f1c01914ad 0x6449747838032)))) (q (q (q (w 0x275600c89d4925f 0xa24f9ca270051 0x6431c49399272 0xf1600c83c48c73) (w 0xa2505ca410051 0x6452d4a11943a 0x28962db8a46943b 0xa202bc01900ad)) (q (w 0x641f5467b8cf6 0x138600c84e087d7 0xa2307c60f0051 0x6449e4a2798be) (w 0x15662ac8028927b 0x232a277c01909dd 0x6455748cb8032 0x28b62db8b409457))) (q (q (w 0xd5a2f6c5b70bd9 0x6409b43578032 0x1c163828028826f 0xa2424c8490051) (w 0x644774a4194be 0x176600c85d891df 0x19d22c7c0190b1d 0x6400a46758032)) (q (w 0x29165ef8028802b 0xa21c8c0190721 0x6411a437786ee 0x134e00c84d2846b) (w 0x14d2369c0190da5 0x1c3401445358032 0x11562db84548e1b 0xa23a3c5b70e8d))))))) (q (q (q (q (q (q (w 0x16dc248480f901e 0x8fe00c823e8923 0x22c2411c8230051 0x6418b48b18032) (w 0x291e5ab8028862f 0xa212cc2590051 0x253401440cf819e 0x74e0e98028929b)) (q (w 0xa21d3c3a70051 0x642f048fd91fa 0x1f0600c87c08bc3 0x1a6a2d2c0190b49) (w 0x644da469b8032 0x230e00c88c2936b 0x272a383c0190e0d 0x6446349cb8032))) (q (q (w 0x23264648028918f 0xa2160c2c10051 0x744014400d801a 0x271600c89c483a3) (w 0xa23f1c7e30051 0x2a940144a5394da 0x4d600c813494af 0x25c252dcadf0051)) (q (w 0x278401449718032 0x326064802893c3 0x175a18cc3190051 0x6446945d78032) (w 0x21862db886091a7 0x207208fc019023d 0x642b7481d8b6e 0x15d62ba80288adf)))) (q (q (q (w 0xa215bc019056d 0x16dc52642bd857a 0x16dc4fc4a4d8032 0xde00c80368b6f) (w 0x103a013c0270051 0x62c014440f8032 0x37e00c80de8317 0x10b22a3c5470051)) (q (w 0x17f401440198032 0x10b648588468053 0x2e622fec1ad02f9 0x162c394490b89f2) (w 0x7660ec86090c0e 0x19ae3a684f90cd5 0x277411a8c230ac5 0x8d441d47298e9a))) (q (q (w 0x2114127884293f3 0xaa4169823e94bf 0xa963088637054a 0x5b6060816d0301) (w 0x209a534c6191061 0x20f2536c8310c32 0x29c64238a6f8c32 0x20c453ec2ab0d41)) (q (w 0x26d615589b49507 0x2a1e2e685d110d5 0x29a2515c1391455 0x121441386090b16) (w 0x20c254bc82b15ca 0x18062c586010d46 0x100c1fd8a071061 0x180c2fd88ed0d7a))))) (q (q (q (q (w 0xbc54b832d0c02 0x20ac5728485104e 0x1b8441a46018692 0x592300c601140f) (w 0x1e7440f8a978666 0x190c17146018c02 0x1e72171c58b0c12 0xdb45e94a99952e)) (q (w 0x28a42308896953b 0x18045ae8aed1547 0x1e74263882509ce 0x20b44b48a88954b) (w 0x1d2c51286f30fae 0x180403b88291546 0xdac37f85ef1062 0x133441088290802))) (q (q (w 0x20c455281450996 0x131c41284f107f6 0x2454431882b0f3a 0x15dc34d41459816) (w 0x1d7446c88cd1062 0x20ac24c8a350306 0x209c1b5c1990e32 0x1b243f682af028a)) (q (w 0x180403b88250216 0xabc477881e855f 0xabe3ce81990d2e 0x132e25c84611131) (w 0x1d743eb881906b5 0x18240d5892d065a 0x27fc24c8a250cfe 0x12dc45d891d140e)))) (q (q (q (w 0xabc265882b08c2 0x66434b8145104e 0x180403b810b0d92 0x14cc0fd85e0896f) (w 0xcb42fd82e30fb6 0x26f40d5815f125a 0x254433f86090c06 0x27fc2478499144a)) (q (w 0xdec08586c91056 0x11ac25b84bd00b6 0x209c15784cb00ee 0x57e5038601028a) (w 0xcb43ae809d06b5 0x18240d583f107f2 0x126451289510cfe 0x109450389ff091e))) (q (q (w 0x1ad4364815f08da 0x20ac0cc810b0d2e 0xabc26583b100ee 0x2763008145104e) (w 0x17ec29a8b171059 0x22fc30184ff0aae 0x27450389ff144a 0x20ac0a28827055e)) (q (w 0x1d4a04ec60100ee 0x20ac37b87bb0e16 0x1eec2428c39013a 0x6bc0c64145940e) (w 0x27441581450932 0x6940a8891c828b 0x134051806c82bf 0x5f40bf819f04ae)))))) (q (q (q (q (q (w 0x4ac3608c68809b 0x7c07180e9009a 0x1b2436a846d08de 0x119c03b810b085e) (w 0x20a41b9845708fa 0x57c412877d0fb2 0x69427a882b06d6 0x30a2026c145013a)) (q (w 0xbc3d1821d0b26 0x1c9c3f6406d86a2 0x198c036837881d3 0x13d402680bb0eba) (w 0x2740d2882b029e 0xb94306414f828a 0x53c1968bed15b2 0xde41f083df06d6))) (q (q (w 0x13d4331882b009a 0x53e0a2809d034a 0x6041a5832d00d9 0x2ec1f0875d029e) (w 0x198c27a804d06f2 0x2740a281a51056 0x17b449d80e0809b 0x5fc1ee80c506f2)) (q (w 0x2740ad882b0302 0x3044355833f08c2 0xcfc0c0406d813a 0x20ac24584bf07ba) (w 0x2ee036809d02b6 0x118422980d7173d 0x2ec036809d0d56 0xeec2c3882e80db)))) (q (q (q (w 0xbe43f9861f0c12 0x2c4c46f8c0b072e 0x20ac41087d91052 0x66436e804d104e) (w 0x31a205dc10b0daa 0x187c0a08193008e 0x28dc605839705f2 0x18d407480f501f6)) (q (w 0x2ec41a810b0daa 0x3ec07a86c90b4e 0x1dc21780e90216 0x209c41087d91052) (w 0x11e41287bb009a 0x1b8c46c88631061 0x11c245848d0216 0x11e02688271056))) (q (q (w 0x2a74033875b15b1 0x181a05dc33f06e6 0x61423380e105ca 0x30604e833f0182) (w 0x2d420a2c5ed1275 0x4ac16e819301ca 0x1f6c009814502fe 0xcfc41087d9020e)) (q (w 0x184447d80c100c2 0x2ec41583790efa 0xbe2060c09d009a 0x1e2c2f880c10736) (w 0x1cd430385d108ca 0x20a441a8a370332 0x209c03688251042 0x30604e833f009a))))) (q (q (q (q (w 0x20ac06080bb15c9 0x1df43c18077013a 0x134413806d104a 0x2ee02688271816) (w 0x18243ad83e315b1 0x30619f8ae508fe 0x1e2c17281d5185d 0x2ec0608a9d0c0e)) (q (w 0x1dc04e882b067e 0x1b4412877d0f06 0x1b4023804d104e 0x17dc41a40478f76) (w 0xea2036c1990e6a 0x59435483311556 0x21ac05dc5d30baa 0x302c1e9806d0736))) (q (q (w 0x20d40cc86dd11be 0x209c41087d91052 0x11c40f87bb009a 0xfec30c8bd6808f) (w 0x1b6026882711da 0xde423e8b59083d 0xe9422483d91452 0x18408240c1944e)) (q (w 0x1f6a083c19f014e 0x234047881306de 0x4840cf40a38146 0x5dc3a841218146) (w 0x4a2090c82b0242 0xd0c0828b890426 0x4840c2885f0682 0x1d42052c0a3014a)))) (q (q (q (w 0x184082819f02f2 0x28e41580a3014a 0x4a4303821305e5 0x1840ba8179020a) (w 0x28c05680a7020e 0x101c13f85a480c3 0x1dc2998831105a 0x122c50a85b3106a)) (q (w 0xc0c106821700ce 0x1c7c5c4817d0426 0x1f6c4a580dd01ae 0x23c40281051026) (w 0x1840388093011a 0x20ac0c188270146 0x252c06e8b8880c3 0x18401880391026))) (q (q (w 0x1860cc86968073 0x14c2046c0671469 0xcb4483835911a2 0x104c4188a571066) (w 0x20ac02686f7083a 0x314a049c1b109ea 0xd2440f40a39412 0xd443dd870b0e0e)) (q (w 0x1dc4bb87ba814b 0x1ec5c88804814f 0xf1440240dd80fa 0x1d7441280a5020b) (w 0x2a2c18c40a58126 0x2b0c1c08425105a 0x1344158077014e 0x13441589390f76)))))))) (q (q (q (q (q (q (q (w 0x12f40958a22814f 0x28a2083c04d0892 0x1284561836d084a 0x29c307810700ee) (w 0x29e3dd804d0efa 0x29a083c67f0ea5 0x37441580a502be 0x2012052c0930eba)) (q (w 0x285a053c07d06a2 0x1ad406ec82d1112 0x57c412810b1162 0xfec1ec83df014e) (w 0x121c4fe883100ee 0x1340528a3509d2 0x486049875d1056 0x1ad405388b101b9))) (q (q (w 0xf7c41880770216 0x27fc24788bb0822 0xfec049875d090a 0x20940d2812109ea) (w 0x29e026882b02be 0x1214196867f0d85 0x27fa06ec2810d1e 0x20ac3e880dd07be)) (q (w 0x1d7402680a70f76 0x41a06ec8310126 0x1c2c06e882b09d2 0x121405387bb0126) (w 0x1ba4095891c81bb 0x1c2c3ae882b0ca2 0x41e05387bb0126 0x41c0d7867f13c5)))) (q (q (q (w 0x1eec049875d08d2 0x37405240a7814e 0x2960538077090e 0xcfc34783df0c11) (w 0x2941a4810481bb 0xb0a049c0930eba 0x4165dc86070636 0x2bca083c32d06b1)) (q (w 0x27ac452412195fe 0xccc15c41459096 0x211409c814f91de 0x59209cc8770f5a) (w 0xfba0afc58d061a 0x123403b417584f6 0x17c4468835882ef 0x6061e2877282f3))) (q (q (w 0xbaa099c1330705 0x1bd20c6c2ed03de 0x1a1c30841d5873e 0x246c33d898483df) (w 0x28fc59384bc842f 0xabe1cc844913f6 0x85c1cc83770d25 0x101c2ad88308573)) (q (w 0x209c57287b107f6 0x140c49c83bf0ad2 0x11ec1bd838b071e 0xec415c84491056) (w 0xb743dd42e3944e 0x4ac17180e30226 0x17c2171c449097a 0x233c1f885610b2e))))) (q (q (q (q (w 0x1a5c34c8963132a 0x20c43e8883511de 0xe4c41785250b5a 0x22ec1bc8a3f077e) (w 0xdec1cf85d108ca 0x207c23d879d0b9a 0x26dc06382fd019a 0xec402d82e30fb6)) (q (w 0x11244158a27097a 0x64a02dc2b909ee 0x1ae4040843b12a6 0x1aa43278b7f0c5a) (w 0xde2063c0f501f6 0x2c742c0881b0242 0x20ac2a340cd8a02 0xff4063412180b6))) (q (q (w 0x20a441a88ed09ae 0x1dc25288210fb2 0x31e08586e300b6 0xfec20a870b07ed) (w 0x13dc28e85370b5a 0x249215ccb1d0b06 0x1dc063837f08b2 0x42c37186c900b6)) (q (w 0x31c4158b12818f 0x1d2c35a86f30572 0x20b40c3867f0216 0x16c30c88310242) (w 0x16043e840c7903e 0x191c34b88ee8243 0x20ac0c1875d1476 0x4c402d81870cfe)))) (q (q (q (w 0x209c40f80930f3a 0x2d8430640c7818e 0x17444f985cb089e 0x101c53588dd0aee) (w 0x20d43a78497104e 0x19fc41588311366 0x219c29b8501030e 0x16c03b8381105a)) (q (w 0x7fa15cc0c706f6 0x25bc28b80070b0a 0xde4221887b13e6 0x84415c8b1d0a96) (w 0x20b428082a710ce 0x20ac063837b0702 0x1b5a063c05b00ee 0x20b449688110852))) (q (q (w 0x13fc39688211052 0x101c200883116b2 0x134413809d02de 0x2b9403b8b1307a6) (w 0x209c4768c0b1056 0xae63a586c5009a 0x23b41fd86a711b1 0x13441386191062)) (q (w 0xb9657a8aa285c7 0xb8c36b845706f2 0x20ac410882909fe 0xf4c04e816f104a) (w 0x23b430c88311816 0x23d2171c04d104e 0x824123839b0176 0xd7455a863910d6)))))) (q (q (q (q (q (w 0xae42628697106a 0x2094605819911da 0x5bc41087d91052 0x2ee0268827013a) (w 0x1e4c31c839b0dad 0x2740b788211052 0x23b41e9874b119e 0x20d402688271816)) (q (w 0x2ee15c80bb094a 0x7b425282e312d1 0x117422c85b909ee 0x5bc41088290dae) (w 0x129405d809d0796 0x267402688271816 0x209c47684010e96 0xe402342b9809a))) (q (q (w 0x13454e809d035a 0x23b45c580398176 0x285a023c04d104e 0x102403e84f112ca) (w 0x24d441842e3900a 0x1b8c278898707f6 0xcb413e835b0d3a 0x83c4ef86091712)) (q (w 0xb8e40282e30b0e 0xd045c4829900d9 0x20c4556858b0c12 0x2740268827080e) (w 0xb8c3ae806d8176 0x27415c8825008e 0x23b402688270176 0xd24023c04d104e)))) (q (q (q (w 0x5540ac87da8573 0xa540d6861b0122 0x186420488310eba 0x11c04e88ed07f6) (w 0xdcc1b6849f0123 0x27602688270176 0x3d432785c518d1 0x130c0a18397003e)) (q (w 0x20942d380e90e0e 0x23b436286cf013a 0x1dc605874b05a2 0x209c41087d91052) (w 0x1eec05d83cb009a 0x1c1a04ec2b9103e 0x18b408f42e38102 0x287407580e505c6))) (q (q (w 0x209c41087d91052 0xae440f87bb009a 0x27604e848d0efa 0x4ac0c9806d0e15) (w 0x13441388ed0f76 0x16c2036c10b0c6a 0x2e2c53482951832 0x209447683fb00da)) (q (w 0x2ec0268827013a 0x24454e406d808e 0x134413806d0176 0x1c1c01c870a8123) (w 0x209415c881f0f76 0x11c1a8806d0122 0x11e16c82c48073 0x1b61b885131509))))) (q (q (q (q (w 0x1b2048c99d0e95 0xf143b3406d8a22 0x1a841ea84ec813b 0xbec60a8c5a8177) (w 0x20d2036c06d05fe 0x233c31885f105de 0x60e4a781828573 0x211a162c72708dd)) (q (w 0x8f408542e387aa 0xbce4f7835a847b 0x1f3a17dc6d50969 0x2ee4161430387aa) (w 0xdae11384e08587 0x2b921b7c94f0fdd 0x253c4064371929e 0xde64a7837886ef))) (q (q (w 0x24721c5c94f0915 0x253c4fd4393929e 0xeee4a78416873f 0x2b3a004c94f0011) (w 0x253c56343cb929e 0xfbe4a78b5887c7 0x1fea20ac94f1671 0x253c5994417929e)) (q (w 0x10a64a7889c883f 0x1d3a21dc94f1625 0x253c19c4457929e 0x11764a789368673) (w 0x2f8a209c94f0825 0x253c636446b929e 0x122e4a7870288fb 0x24e2091c94f0245)))) (q (q (q (w 0x253c26c44a1929e 0x132e4a78740896f 0x106a266c94f15b5 0x253c119441b929e) (w 0x13664a786f08467 0x13a2288c94f190d 0x253c52444e9929e 0x145e4a78bf48a27)) (q (w 0x1d1a292c94f0bcd 0x253c2484547929e 0x152e4a7894c8923 0x17922adc94f11f9) (w 0x253c37b4585929e 0x364a7800c8b2f 0xc622d3c94f0e55 0x253c5324319929e))) (q (q (w 0x63e4a7818e8b5b 0x30a2dbc94f0b6d 0x253c47340c3929e 0x3064a780c08b8b) (w 0xaba046c94f0119 0x253c06642af929e 0x178607882ee819b 0xa7c23784250c41)) (q (w 0x3c408586a10d92 0x179638883f681e3 0x96e42680fd04b5 0xd8401782270721) (w 0x17aa2f3c83706ca 0x1ad43a183f10f36 0xd841af810b05a2 0x1ec50045ed8abe))))))) (q (q (q (q (q (w 0xd7c1a887bf0216 0x17b414a876106c2 0x18061a587be8bdb 0x42c2f386b50d62) (w 0x17b4017836106be 0x17b61a488368bcf 0x1acc1f9809f0ce9 0x2cf4325864d0c7e)) (q (w 0x16642a1876100f6 0xd841af84e90f02 0x20dc09882d4813f 0x2c5216ac07b0692) (w 0xb543b0841d052a 0x179c42a809f0f42 0x164c0ea8420813f 0x1f5c14a826d04de))) (q (q (w 0x251216ac58117f2 0x10861ac83f3865a 0x14dc196811b02f1 0x164e2c085af128a) (w 0x164c13689d10e89 0x216c21086970e46 0xd2441b858105aa 0x179c42a836306ca)) (q (w 0xd944e8409f813e 0x280c358426d86c6 0x202416ac36106be 0x240204fc09f0b27) (w 0x18021b1c36306c2 0x57c5ce45af813e 0x21541a885af0a02 0x16be04f87bf0bce)))) (q (q (q (w 0x21542d785830631 0x24413645af8bce 0x20da2d7c5af04db 0x27c3df85af0696) (w 0x16be3e18760813f 0x16ba2f3c3510f7d 0xfe41f8807b07f6 0xd841af874d0d66)) (q (w 0x16be29b83510f7e 0x1474300c8f10e99 0x214c1b2835f0b5e 0x1804291451d813e) (w 0x79c1af83650b5f 0x27c429851d1012 0x1d844598850813f 0x22d41f8807d07f6))) (q (q (w 0xb5435987bf07f2 0x20241b0835f0e9a 0x179a03ec09f10ae 0x121403e825b84b6) (w 0x29e445a885b10a2 0x1d3436286f30d66 0xd941b0835f0e96 0x27e04f885710a6)) (q (w 0xb562bb830d06b1 0x1d3434f89dd0bd6 0x9b42f6430d8c22 0xd8c2f3426d80fa) (w 0x213c10b825a86bf 0x42c36a86c906be 0x9b41a488370a02 0xc34173807d013e))))) (q (q (q (w 0x27e1ed837880fb 0x208212dc443148d 0x2c52136c07d069e 0x294433489c70a26) (w 0x25d41b8430d8a02 0xd342c9435f8bba 0x1f4410826d0f7e 0x13d4274842280fb)) (q (w 0x376504818301ba 0xb6c1928b9b04a1 0x8442e485cf12de 0x1404003800510ce) (w 0x2302136c2a703fa 0xae431a85f5112a 0x9943368671119e 0xd2c0d885d100aa))) (q (q (w 0x9dc4d0829b0b96 0x16c410e87b70496 0x283c2088415071a 0x121c52d837908ae) (w 0x774136890708a2 0x140443382110a6e 0x7ec0178005000e 0x140417082a703fa)) (q (w 0xc620fdc2a703fa 0xa9c138824b941e 0x7ee0fd850103fe 0x942125c5010495) (w 0x1404125805d1346 0x7ec15388670422 0x4cb 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,282282671486287045049480241183),(1,14794586003383372562438),(4,98967590600839),(6,918844286690459762),(7,12618608874397790560338),(8,1053922586415644778),(10,53174921293819926874320208159058345994),(12,8080196385067437056042),(16,986403772484018190),(17,515043509127709532471063355532),(19,986406525491798130),(20,9187532506481231732850),(21,986403771812929550),(22,1630359),(23,1425454),(27,274752016553861145),(28,12214755382),(30,900811744359817350),(31,435805674616520401644369838214),(35,851282596369686643),(38,123707272880182),(40,111611974123661),(42,1058472916629209118),(43,1117019163707097185),(44,129207784136843),(45,986406528108871734),(47,127006882013353),(48,321),(52,923340190273118349),(53,8855378517665479106701),(54,9187518997881440100524),(58,14362820694),(59,14362787926),(62,67),(66,122406174417886809864421391),(70,1013396238089986189),(72,371),(73,123707273224246),(76,32439284260886),(77,1121528813467541680),(78,123154966773807),(79,130306356633800),(81,9150688566178064105624),(82,1013412182954844214),(83,8301872602766084071478),(85,4543774787472882829970784222544007),(87,12684369951),(89,8080619762471717273746),(93,72542264476315556566679599),(94,2028471242300489109506482273075206),(95,916177787583101432530488442964),(96,120410953359474),(97,136905372737696),(99,581898014015761143377825095703),(100,73753072219680453824766066),(102,1085496718316494962),(103,136899600736370),(106,7505387888133931411227947395670043),(110,1013412731234263193),(111,156548001685547136136507382776407676731426),(115,123709487775768),(116,63228026216470),(120,1121458985216958489),(123,11437373171306787553299),(130,134152633868434),(131,2621629),(133,428),(138,1040449725516931207),(141,16175161461),(143,1837523630058856514),(144,136905372819570),(145,75262126214058377735159947),(146,7017998479299053705291418459914246),(147,684626311486234648),(150,12322843926036473929742),(153,50030933434397),(154,385065),(155,747786514375157185341655736334),(156,70730204065627244401082423),(162,6125901788082387373775800200724527),(163,12618090917005437362198),(164,1825580289944514910987658006249487),(166,5903674262249672941707),(167,517946396431851546),(169,1022419930287661190),(171,100954161428872561898864654),(174,8855279415932480438384),(175,1974445),(176,9774940824157369249809952844001855288899333668874),(177,129207314407563),(178,60),(182,539798683504857145659517665418),(185,1612345298024849446),(186,3991996744684384869592982791661288652735299618),(187,136901412724822),(188,66528238960700),(192,136349106503727),(193,15100747921),(197,8671010163816297185394),(198,93702598165046504173453352),(199,72544183266517527542603921),(200,157232243359766),(201,157232243359758),(202,157232243326990),(203,1288046537603203086),(204,413),(205,8670987639222433071242),(206,1441275038544396384),(221,80273610948643),(224,247723820377620494),(226,91819019944070),(227,94018043199622),(228,98416089710726),(229,124804368777350),(230,122105197404644304371384354),(231,92918531571846),(232,9187537018878160076914),(233,8892389113149185663090),(234,15503794342),(235,1121528813870391469),(236,132504574460085),(237,1121528812594897041),(240,1062978719844090065),(246,129207784661197),(247,311),(248,86446461225662594498912303),(250,1360113478899417105),(253,71032915311551294041669746),(255,8523413684433464967302),(258,15772115117),(259,8855270421928506237040),(263,15772000413),(267,8338914727845095194738),(269,1117025214511366296),(278,10994520702001000833034),(279,10994736874783114616842),(280,14905446625006609326090),(281,132505379938449),(282,59380809293866),(283,794672),(285,1499182),(286,47834259308566),(287,63779392602162),(293,129208119804018),(294,15772434605),(295,517972787932479526),(296,1058470170803470504),(298,1121528813870252205),(300,16711524466),(301,1121520566727778418),(306,71032915311551294041317490),(314,157785757728790),(320,16711647346),(322,175929980952593),(325,2271877479334687806636249575604240),(331,189),(338,4243233067197262110767),(339,1058472919313989746),(340,11585037196439035723823),(343,8338941751643828871282),(344,11289668611578937106450),(345,1035928528602734689),(346,2312442301262406305528384630046738),(347,53171148235782918548197830368667328518),(349,99517816004722),(350,1121520564311392370),(351,100617327632498),(352,1098998718152204402),(353,102266796662930),(354,5839142934),(355,16711950540),(356,1121528814205984849),(360,416),(362,2621549),(363,287),(366,2080587798),(367,1515701),(368,1121525514999611506),(369,131953878057007),(370,596757829619414444287911862387),(372,891425031574052344718489354278),(377,1441283833832013884),(380,117269494288334069109948482),(381,1932094273424539674),(382,120407060537458),(385,131951998918686),(386,63172277740117775260721295),(387,136351858401432),(390,8892389116447989096562),(395,270241818246070289),(396,129208120082546),(399,120410617651387),(400,851278747542053002),(411,247606446115881701997610811420),(412,98968060395688),(426,1085494517749383337),(427,71946493676244855658828510660783128590),(428,2621500),(429,21475328048),(430,2621488),(431,136905372655730),(437,3948067134974747598862),(439,123709487816849),(440,16711868620),(442,9150670557277851328681),(443,1085496717980836020),(444,14228750536),(447,23623114844),(449,3154370586),(451,14462706768234112671750),(453,14430077081),(456,58830449360938),(457,123709756276890),(458,1121528809910419486),(460,1017933926738837618),(462,1044962122311319761),(463,15101255884),(464,1040455773099180175),(465,8855446048564977197098),(467,12147990642),(468,48),(471,15772262588),(476,1630361895557357579),(477,132506252378321),(478,12175328519691929477130),(482,385041),(485,136905037021384),(486,53332421484570),(490,925743),(491,1630361895557636173),(497,1121528264315732168),(501,270246216292581401),(502,481918149437308975),(503,16175161548),(505,16175161405),(506,183623811153934),(507,183623811121166),(508,183623408467982),(511,15053052125886106181698),(513,491568),(518,203417369329699),(519,50032745373715),(521,123709286916241),(522,132506252402848),(523,136903896260722),(524,16712040629),(525,1121528814205804689),(527,132506252378272),(528,21476810987),(532,9187564036628237844594),(533,170436315242534),(534,1080966175620202557),(537,2332724718724998253256490438705158),(539,12470404365078758055954),(540,12470512451469814947858),(541,16711778457),(543,118211795902578),(547,117112149532786),(548,120410953375858),(550,118211661160562),(551,120410684416114),(553,963886882650996851),(554,119860928594035),(555,74962256311735308865028210),(558,986400482003206258),(559,134156593750204),(565,1085495068646342832),(566,188022327492678),(567,188022327492630),(568,188022327394326),(569,16711647413),(571,10552519497145680912398),(572,120410952949907),(574,123705595469969),(577,1080980472493310064),(581,98967590625448),(584,129207717011571),(586,1693488158186807399),(590,5030631862445970836595770831593519),(592,1058469622188793970),(593,74961665925842512922214550),(598,72845455256526777952116878),(599,12765664863547799822410),(600,1504255606821888014),(601,1558296054712582170),(602,1558295504352788506),(603,9150670554528199868616),(613,1085466478256726161),(614,8892375602350840471697),(616,827018908498896212193383628870),(617,6510305309),(618,53332153016342),(619,193522167455817),(620,616567892931486964182477848774),(621,991280),(622,1396179110094872614),(623,277330306866150144393750085666),(624,463901001343385614),(625,69521130654046725679235086),(626,508966138030817327),(628,132506251927705),(629,6510313552),(630,8855256894083166822423),(631,193520556793933),(632,23623114832),(637,194620672491619),(638,108211921663782136048042022),(639,15705333875),(640,129208120270962),(641,15705358563),(642,15436898419),(643,1288077325875011610),(648,15101034656),(649,98967926169768),(650,1116971880478400527),(651,98967590600871),(653,132506923581613),(656,391843407506694170),(658,1121523864255914168),(661,1441271740009513050),(664,13873068562593222631478),(666,5839044630),(669,1085496717980680366),(670,1085496712611577990),(672,16174915772),(673,132506251927697),(674,13282160193960348811304),(675,1103505618462048371),(677,1121495274805854322),(682,1121528812326428718),(683,6912925718),(684,9187559539073642471538),(685,1121520564110164082),(686,1117024664621220008),(694,1080963972637270070),(695,581900130225930512271197724686),(696,7564079388915934544008),(698,8265127751551800180850),(702,8892389113697934983342),(703,193522167455824),(706,132505379864764),(708,1121528813870227632),(711,409860005374976025),(715,136904298438801),(716,1013393482733314071),(718,8121098337),(719,1657386792527921232),(720,1657386792527921200),(721,96725502816238651771805737),(722,36574175471421786637598734),(723,1085496717980942516),(724,68008792679818029053501463),(725,8855419042361449373723),(726,9187564043223227007144),(727,56631426072614),(730,175934142292028),(731,136355617005683),(736,13758980284),(737,134705409581170),(738,132505379897520),(739,124808731189362),(741,134155586650226),(742,134154512908402),(743,124258908258418),(747,8634085085595334041626),(748,517946396431958042),(749,112443752355270242096021554),(750,16712114290),(751,136905641074802),(752,1396163716931960857),(753,16443416690),(754,6774572423133787505701352387002382),(760,206716307144808),(761,113648177709826071799431264),(762,25233924212),(763,25233924200),(764,1053921485226065969),(766,5792971277609987088524),(768,359),(775,128657559036018),(776,432),(777,8121098343),(778,427411269541433626037819477481425268195334),(779,9150670557827942711496),(780,925793),(782,2271899778879121177442568313651206),(783,14351864145614343323654),(784,136903291977842),(785,14499438098204019736582),(786,247606446115877198397983440924),(787,14315123789751604543522),(788,132506923434153),(789,14942159955973048975366),(790,15089733908562725388294),(791,15089887040847405711394),(792,3449143),(793,136123914096138964260731154650329780404230),(794,3514655),(795,3547451),(796,991336),(797,614091105567922362042925965335),(798,123708548292761),(799,3449113),(800,3514649),(801,1121528813870096557),(802,1035946121862733938),(803,3383583),(807,14315123807345938333762),(808,2080587793),(809,131953677172766),(810,131956428898385),(811,3187043),(812,3186983),(813,1121523314097250473),(814,3186987),(815,16376103021),(818,131951999713310),(821,517973337956999210),(823,123155973406774),(825,3547439),(827,508963939007725615),(830,8121098287),(831,963870386419859479),(832,33853944681719847509622818),(833,1639371844329496620),(834,819741997224288271),(835,3547447),(836,711652309847171095),(837,1288077325338140697),(838,1085494517279621265),(839,123709018054809),(840,13208332681418425950255),(842,80273610948709),(845,202317723697169),(847,3547457),(848,3691397142),(849,134148002684975),(850,1080966175620202544),(852,15052993570294320398402),(854,3318091),(855,1504261105521393678),(856,1504242962169978911),(857,3481935),(858,3514703),(862,7583793199),(866,3449175),(867,8634112177563386011744),(868,3514711),(870,1080983763846643793),(871,3416411),(872,1747458235386396716),(873,120406858719254),(874,3514715),(875,247616118703174372530829410332),(877,157233317142550),(880,121),(881,3514721),(882,1035926881885814886),(885,1288079525166833695),(887,132505111470201),(889,3449191),(892,2089335797133173826439968242941962),(894,916146359274931756155043266610),(898,9187496482084272898162),(899,50031738740750),(900,436893146400636950),(901,819734300642762767),(902,9187564043223428407410),(905,75264524642103368145567896),(907,1080944184179867760),(909,1540278906014588953),(910,53328394534929),(911,55616380669045303061651592),(912,134152902312092),(914,3416435),(915,343),(916,8486484121854327742506),(918,1121528813870399702),(919,289712427268365160154757873716),(921,47833453879327),(923,463901001410535438),(924,1540278906819895327),(926,206716307046497),(927,183632468197446),(929,3416427),(932,842271545871089778),(933,420),(934,424),(937,2080555022),(945,4543774787472882829974632714567816),(952,26390359621646),(956,810742502202212376),(957,12322888959833321889823),(988,132506990542969),(992,7896026205551489507358),(996,1085494517279613073),(1000,16712040562),(1002,1999021),(1003,1121528814205984976),(1005,819735405792378934),(1007,837749804301860922),(1008,120410953392282),(1009,8892371093253655068786),(1011,981864992377716826),(1013,1008886590141939808),(1014,1540294300586926102),(1018,199027308847139),(1019,16376488141),(1022,47832447205401),(1023,132506923376816),(1025,12765628834200420835359),(1027,1288059732078313497),(1029,1288059733152096281),(1031,70730241089731879131857010),(1034,32989308600346),(1035,238047958712342),(1037,15839436914),(1038,986405976474271859),(1041,120410818887794),(1049,131957100552306),(1052,1062978719373934731),(1056,837768498281513018),(1060,136904365981810),(1068,136355281272947),(1070,124259244089458),(1072,1666451723256750181),(1073,23623245921),(1074,28790628449),(1075,1058473471284658290),(1077,991348),(1078,7584096303),(1081,32438948806682),(1088,1008905284121591904),(1092,1062978720179503218),(1095,8855419025868774957083),(1099,8634062632476437217395),(1105,124807254859944),(1108,132506252435616),(1110,1080943082922696719),(1115,12013895848),(1116,8634112156672665083962),(1118,2629919),(1119,1058466323318284403),(1120,8043600154838469697559),(1121,113648177664750485859344414),(1122,8892168412026620747834),(1123,67707889516604968001536096),(1124,1017931725836279922),(1125,3547184),(1127,3449209),(1129,6510313489),(1130,1040455773166362759),(1131,8264979067335235330075),(1132,136355616759923),(1133,3383599),(1135,193520556703775),(1136,136355548954721),(1137,1288061931101593622),(1138,69519064483545852848431127),(1140,15168348274),(1141,8855473083357954695207),(1142,794704),(1143,21475319837),(1144,3481959),(1145,123159665287320),(1147,247723820579020822),(1148,1933429),(1149,3547423),(1151,11142297321521979711530),(1153,72541378996549230384111642),(1154,8855419025868775497821),(1156,2482463),(1157,13355960682153648021546),(1158,21475319861),(1159,1288079525166702606),(1160,1080950779504091151),(1161,270242369075757070),(1162,353),(1163,856725236208822016331158601759),(1164,132506923630800),(1167,1044962122311065775),(1168,1017933926738862194),(1169,132506923581642),(1170,188023401275474),(1171,8486322015906839584791),(1172,2892097),(1173,71335294236808805858263178),(1175,3579078221848289452046),(1176,3416379),(1177,1080966171660525626),(1182,50583642456090),(1183,3481903),(1184,62125561397262),(1185,8486511180284925698087),(1187,8121122876),(1188,8043744286519219970071),(1194,1080950781651681310),(1195,2547999),(1196,58829979648014),(1197,136904298643542),(1198,1302574),(1199,136904365719666),(1200,63779392733266),(1201,3383631),(1203,8043618172539943247899),(1204,8634112154473641828406),(1205,136904768422002),(1206,132506251944081),(1207,8338874179505261527154),(1208,481918149437284378),(1209,8043618185727237677083),(1210,16376537293),(1212,1085496718316134569),(1213,32989308665882),(1214,238060374720559),(1215,247725469376626702),(1216,247605539200129040543652315146),(1217,136355549806712),(1218,120410952908914),(1220,132505111175335),(1221,9150670557827942449320),(1222,124257364779122),(1223,16174882992),(1224,1292580925502439455),(1225,15772237997),(1227,50032745693198),(1228,1396179110363324454),(1229,120410080534685),(1230,3449203),(1231,29922832695026112912244742),(1233,124257096343666),(1234,2028404386284037923462673126735878),(1235,9150310227519171952656),(1236,2170465435547780508135207559380998),(1237,1121520564311597170),(1238,1121528813870399654),(1239,7563885732483294199953),(1240,11142315338119445266446),(1241,1121525515335155826),(1242,4243233054552609906714),(1244,132502963167313),(1245,716158662482206859),(1246,120410617634975),(1247,9150639005139001606187),(1248,11585073225236054728730),(1249,8892393616199057277072),(1250,463903200903553035),(1251,132506923581610),(1252,1998909),(1253,67706708798869163211096078),(1254,1121528814205796553),(1255,16376537323),(1257,26391433527334),(1258,517946946456313882),(1259,103915124400186),(1260,3154370582),(1261,25840603807761),(1262,3481963),(1263,1933493),(1264,1058472916428152946),(1265,2080555025),(1266,549957784193497929607120731413282958934050),(1267,892989),(1268,1080962878159519856),(1270,16711852220),(1271,131953073455153),(1272,131951059410991),(1273,1099007517198532722),(1274,111829881506892948957519927),(1275,1035946125889290374),(1276,8043618145048864440362),(1278,123709018071197),(1280,235850210787342),(1282,183624683593798),(1283,16644489270),(1285,1017931725567844466),(1286,100954161410866409458188302),(1287,129207784546474),(1288,118211795632242),(1289,86871082655759),(1290,14362927238),(1292,129207314784410),(1293,118211594494102),(1294,50031738740758),(1295,6973675491067398676618),(1296,708174246064032567532456902743),(1299,120410953302130),(1300,128657559011532),(1301,4243165518152532975645),(1302,70730241085215083955568755),(1303,122407096840672632358789126),(1304,1121528813870252208),(1305,247615514129579596624601300998),(1307,8120967248),(1308,66526963794000),(1309,157232243359761),(1310,1288077325875011598),(1311,130306826453197),(1312,1121528812595118194),(1313,128657559011467),(1314,1058473471284396146),(1317,75264524664630714949877934),(1318,8265123247396108238870),(1319,1657386792527921249),(1320,1085494518957400233),(1321,9187496480433126162546),(1322,13355929156955920621615),(1323,14295728242),(1324,53199119357155448965939336),(1325,129208120057970),(1326,1058466323049701515),(1327,70730646787462470421659686),(1328,247725469376651278),(1329,1121528813870309552),(1331,8560329705972183736494),(1332,131953609941046),(1334,131956429209654),(1335,123157785485370),(1336,131956429242426),(1337,16376094877),(1338,9150639005135377129515),(1339,1414162721943052317),(1341,1121523315976364201),(1342,63225878470678),(1343,1044962122311327955),(1344,119861130453138),(1345,8855256873742201479190),(1347,115460667285618),(1349,129207314825421),(1350,8855491099955487432747),(1351,134156526633169),(1352,837756396002205711),(1353,1396163716932059167),(1354,1062978719844090060),(1355,483357),(1356,100066027593782),(1357,134156526633164),(1359,950361788171845811),(1360,2028456387322249135360833805762570),(1361,1053962723690905715),(1366,16174653597),(1368,66528037625903),(1369,1540294300586926150),(1372,14697521179),(1373,12281176079),(1374,1121528813870252237),(1380,1080990361923018823),(1381,14698496027),(1382,14697455643),(1385,1121523315976626377),(1386,16175161525),(1388,64080005226082965445083276),(1392,901329760518984575619112189995),(1399,15089945614031377539106),(1402,1085494518957662409),(1405,127558852821206),(1408,72846451650959024357851345),(1409,1040455773166428295),(1411,6288294709540321106910483858055195),(1413,1044962120432017577),(1415,132507057742034),(1416,10552375365460568563734),(1418,132506923434160),(1421,129207314391179),(1422,1085496717980950733),(1424,129207314636939),(1426,13208413748962376736809),(1429,16175161545),(1434,8043744303020015943879),(1435,1504264404458881038),(1437,14698102859),(1442,238047421784086),(1443,21475762223),(1444,127006881923177),(1447,8560329705972183711912),(1450,136904768413877),(1453,1121523315976298665),(1454,136354475983053),(1455,10551947485560669921311),(1457,1558304301117038618),(1459,1044962120432017543),(1460,13208386729564038815782),(1461,463918593529339929),(1462,1121530463137489065),(1464,5903674262249538740366),(1467,136904970150093),(1469,1531950),(1471,123615100291544634567647238),(1472,14315123789751940145186),(1474,132504909906065),(1475,14905419600110645796898),(1476,819754099772031030),(1482,14698496147),(1484,1630361895557619754),(1485,8670987648019666911370),(1486,8707921672960638042284),(1489,70427603630808318149271692),(1490,1450157),(1492,245128752427198072621331791882),(1493,132505111339181),(1497,1008921229120831632),(1498,98416425255046),(1500,1482931),(1505,8855274911783164182555),(1507,8043748777478558138458),(1509,120410952908947),(1510,1116991675178483832),(1512,1040455773099180166),(1517,124806650757288),(1520,123159598211216),(1522,8265123232005697019962),(1523,132506923630768),(1529,435806883542358030672054009992),(1531,5030631863957386563715866889134251),(1536,1085482420772519966),(1537,1504246260704862239),(1541,794716),(1543,1012654900665982928595003260938),(1545,1396179110363324438),(1547,1288061931101593614),(1551,75264524642109965081100456),(1554,1008926170479853643),(1556,8633913996085943459883),(1563,7896044219949998620695),(1565,69518842685763405895426071),(1566,9150620988537844391975),(1569,1396163716931960863),(1570,1504258906229702670),(1571,1008893184392421391),(1584,117570471193471488694116358),(1585,1121530463808970936),(1586,6510051359),(1588,12765664862997775466522),(1589,1085496717511073962),(1594,117570471175457090184601610),(1595,10884029392041627942946),(1596,1085462078800461854),(1605,503637843795665278203456558679590902759458),(1613,8855274888140710928435)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdb41a383c70335 0x219c10885010aba 0x99415381fb03f2 0xbd42fd85ca83f3) (w 0x2c0418642118a02 0xa9c280821103f2 0xc620fcc1fb10ce 0x11d459a41fb8b0e)) (q (w 0x7ec40d8a9506da 0x14520fcc50103f2 0xd62108c195128e 0x166410886470d2e) (w 0x29434781b100aa 0xc841a2834d06a2 0x173c2e8832d063a 0x1f4412689df09ea))) (q (q (w 0x2a540fc87f70c12 0x7ec444805d03c2 0x64a02ec24b0a02 0x303a052c0810282) (w 0x16c2072c07d01ca 0x94c14e41e18466 0x119430540238046 0x1f1407682dc83f3)) (q (w 0xa241d441fb8f0e 0x64c45e835c8423 0x17d42ea84de8497 0xefc1bc42538bee) (w 0x9b621e837884cb 0x5ae25f8b9502d5 0x310a05ec0bd08dd 0x23a438242718d0e)))) (q (q (q (w 0xf5405d88308513 0x1314261872e8177 0x9ec34042b980fa 0x18ba16dc24904fe) (w 0x59409a8279059a 0x1f411b811f0d42 0x14040f6831885eb 0x182418e857c861b)) (q (w 0x7f417084570b02 0x296c18c82a7141e 0xc86280838f11aa 0x2fdc5ce81f30915) (w 0x13420f9c5291232 0x1b7c4b188cf0be2 0x1b8444543258dba 0x195419284f106c3))) (q (q (w 0x146c5fb40a98152 0x9cc054432586da 0x122c2a68219042a 0x291429b8325173a) (w 0xaec1bd85d103e6 0x282c2e7847b13e6 0x1f440e3844d1192 0xec41ec83dd0786)) (q (w 0xdb450785871112 0x1404186831900ba 0x242423b40a98642 0x224041861e83e7) (w 0x12463a408380fa 0x1f3a10ac07d0706 0x211c10a82198696 0x2e04041826b0616))))) (q (q (q (q (w 0xbac26d80b7059a 0x20c447588af05de 0x18c41ea88930ff2 0x5943a6893f0e96) (w 0x9ce0d18b70842b 0x1f408f81350c5d 0xea41318270826b 0xaee07e87530c22)) (q (w 0x6f40e181730fe1 0x2f0c38e876e82e7 0x29463a82f8864b 0x302c31a840106c7) (w 0xd9603e810b11da 0x1ad446984ab0961 0x10041c3438d8216 0x3e41fa83f90c46))) (q (q (w 0x1f408587530d6a 0xf0e56a85a6870f 0x6421ecc07d1541 0x18e2176c2ed12ae) (w 0xd943a943f19692 0x224c3fc87cf1222 0xb4c26f44119062 0xd2c208442384f2)) (q (w 0x10464438879005e 0x110e0b381690e2d 0xfaa228c42d02c9 0x305a22bc7cf085a) (w 0x1a9440a863504c2 0x1ebc42387cf0216 0xe0c017446f885a 0x5540b38450898b)))) (q (q (q (w 0x113c268c4bd02cf 0x147660588868a37 0x1d4c29a83e911d9 0x21a43c880ef07d3) (w 0x3442684529910e 0x244407e875281a3 0xd2c1a388310f9e 0x2f2c4348349005e)) (q (w 0x276411d455d82ce 0x229a2bec79101de 0x15f4434459389f2 0x2340be457d8f9e) (w 0x184406b81af12fa 0x15f41a6802f08a2 0x12fa2bec55d02ce 0x5f412b808d00a2))) (q (q (w 0x14606b81af02fe 0x238c324893114ed 0x59c02887cf0f5e 0x2982028c55d108e) (w 0xe4c0d8876f00f6 0x115a046c8310556 0x1443c8808d1786 0x15f441882ab01fa)) (q (w 0x146c2ae884702ce 0x1f3a028c8690f9e 0xfa4443408d8a52 0x1f3c43480fd00a2) (w 0x9dc52c820684af 0x232c0d6803b0e3e 0x1c017809712fa 0x17f201dc1010016)))))) (q (q (q (q (q (w 0xec1bc897d00ce 0x34c1a68445005e 0x404308845101ae 0x14404682571062) (w 0xee068855d02ce 0xee01d844b09a1 0xcb406b81a102fd 0xec2ae816508a2)) (q (w 0xd3c01d405182ce 0x3464f883a88077 0x2a0c2768bcb10d1 0x211c0b380510076) (w 0x211a01dc51b0aba 0x24141bf40518696 0x1c0c1809482cf 0x6a40cf83510016))) (q (q (w 0x3fc01d8167110e 0x6b635788a681ff 0x684179834b0859 0xcb40bf41a1834e) (w 0x3fc06b8359034f 0x66434b86dd0342 0x22b44ae40ff86a2 0x42c35a85e48343)) (q (w 0x121c1fd88690342 0x221c0c181a909ea 0x1fe405889050992 0x1ebc01d88791126) (w 0x13f20d4c0ff0296 0x193c519865703d6 0x1dbc0d08c45080a 0xf644f088a10306)))) (q (q (q (w 0x2d8c1db83b3114e 0x1ad436a88f10966 0x24f4085874d084e 0x2c424388691456) (w 0x4ac43c88930ff2 0xec003815d108e 0x20c407f814b0f5e 0x147403e81a9069e)) (q (w 0x59c44340ff8352 0x32c54388ae82bb 0x221c3b782730b2e 0x1a8417a83c5053e) (w 0x1fe443484ed1506 0xbc01d88791126 0x3fc1a7883106a2 0x43c13980d08197))) (q (q (w 0x32e1a8802f0196 0x137a0b3c30908a1 0x1ff42fb837d0542 0x22bc27684710aae) (w 0x1fe41b7859710d2 0x66439a88310f22 0x4d20d0c10b0d92 0x6844438135921a)) (q (w 0x184434b835704f2 0x32c03880950332 0xd44418802f02ce 0x2c40058007069e) (w 0x21e407f88930ff2 0x146028807d0076 0x34404ac36f10d1 0x1f3c1a4802f0576))))) (q (q (q (q (w 0x163c42340b180a2 0x1f3c01d88790162 0x121c43440b180a2 0x1f3c07e89e28197) (w 0x2c43c880cb0ede 0x2c43c8847d00a2 0xd6445e8a3c8163 0x21a40778a1c8197)) (q (w 0x1ec38340d186de 0xd1c42380d10ede 0x1443e7803b10f2 0x3463c880b11062) (w 0xbdc23e84970079 0x35c15f80070252 0x1ac0b6403d8202 0x374347863d0686))) (q (q (w 0x81c028803b0016 0x3440588831007a 0x1ae19683ea807b 0xbc4f780790495) (w 0x1f3c2d5876f069a 0x8ea03cc03b00a2 0x6c403c40b1862e 0x2dea068c347007a)) (q (w 0x16640d8876f13b6 0xf40d780d11062 0xfaa07fc0510f9e 0x3fc42385ab006e) (w 0x6bc3c880d11062 0x1443e7803b007a 0x1e61a38078807b 0x10bc51080ef04e9)))) (q (q (q (w 0x3463c887cf10f2 0x344434836f00f1 0xd1c01e80510076 0x1ec4ac88a680f3) (w 0x60c1fd876f0922 0xec43c80790d1e 0x1e601e80510f9e 0x3f42d5807b032d)) (q (w 0x1ce436588fb01ba 0x21e42438869085e 0x20c402887cf0076 0x1dbc0d7803d00f2) (w 0x16644f140d188fa 0x3443b780791062 0x3a206ec0510f9e 0x20c402887cf0b32))) (q (q (w 0x21e401e80d100f2 0xf606e80950076 0x211c2d582ab05d9 0xf444782dc80f3) (w 0x25601d80510f9e 0x3f443484870b31 0x25602887cf012a 0x254418842d0161)) (q (w 0x1dbc01d803d111e 0x1f3c07787910306 0x254418834700a2 0xec3e7888f05ba) (w 0x22ba01ec051007a 0x21a404ac4850dc2 0x3f416e403d807a 0xed45708b988163))))))) (q (q (q (q (q (q (w 0x3761a684c481a3 0x25aa07fc0510f9e 0x21a2080c95f0a4e 0x3fc41880b18162) (w 0xae2094c0510f9e 0x17dc1bf82cf0736 0x191c46786dd0bea 0x64438482ed0c96)) (q (w 0xb4c18a884682cf 0x173415c829f0e92 0x17dc27885d10736 0x24c446786dd0bea) (w 0x1c324864b0c8e 0x4a422688930016 0x21e401e8887115e 0x1f41b1416d8076))) (q (q (w 0x224c3fc84d7032f 0x59c0b6891510f2 0x21e401e8887115e 0x1443e788930076) (w 0x14720b3c0ff1062 0xa0201ec167007a 0x12343c8406b80d6 0x4a401e806b80d6)) (q (w 0x1443e780ff1062 0x3fe03e89a8807b 0x18aa001c07d0005 0x1f4316412980fa) (w 0x5b603e86d682cf 0x1aa20d0c07d0c9d 0x1f430f41a980fa 0x95e03e8b7e840f)))) (q (q (q (w 0x21213ac07d0df1 0x1f463a408580fa 0xae603e89a48543 0x52215fc07d18c1) (w 0x1f4517414980fa 0xc5e03e861c85e7 0x521abc07d0c65 0x1f41ff401580fa)) (q (w 0x47e03e811e86c7 0x37a15bc07d056d 0x1f40b040df80fa 0xdf603e861482c3) (w 0x184203ec07d05f1 0x20c401788eb102e 0xece221898485f3 0x1b7408e817106fd))) (q (q (w 0x201c32586470c7e 0x27a208ec0ed07d6 0xbc14682911242 0xefc48880ab0a06) (w 0x12e43b7802b07ba 0xdec1c7871d0182 0x1e44086838b08f6 0x4ac0ad87af023a)) (q (w 0x9c4438187130a 0x86422483471062 0x4ac16e40278766 0x47607189850157) (w 0x112408e89bd0f9d 0xe3c2508502823b 0x4741d9847b055e 0x1042013c449004e))))) (q (q (q (q (w 0x2540138349068e 0x2560c38966804f 0x240a08ec1870b51 0xc3c133415b830e) (w 0x19cc0c9817186b6 0x42c30886350d3e 0xa3615682f08433 0x1004169824709bd)) (q (w 0x21ac31c8c650752 0x81c0d0429191da 0xb4e37388de855f 0x7d2178c38f16cd) (w 0x18045b441f584fa 0x1ef4345877e861f 0xd6e5e1846e8693 0x189c15083510f9d))) (q (q (w 0x1fe44498847065e 0xede07680788767 0x1a1c11585a306ad 0x18442ec87070d2e) (w 0x1fe444983a90332 0xcc40b2422b914e 0x1e407c88790456 0x211a03cc8470b56)) (q (w 0x1d21ecc5ab13aa 0xb5c28383dd891a 0xa021ffc5ab05af 0xcb41ff8791076e) (w 0x1016103862687ff 0x82208cbdb04a1 0x37c3354427880e 0xe04500810a81bf)))) (q (q (q (w 0x8e611c8838885b 0x218a221cc9b1061 0x3b4176444d8dba 0xd040ec44518556) (w 0x21c09e816683b3 0x47c072875305ba 0x18d405287d91052 0xf3c27540e58216)) (q (w 0x42c35a83fd07ea 0xff614c8354879f 0x4960c980870249 0xac615882cd06b1) (w 0x55e0ab86cd07ed 0x492096c12d1471 0x1f2092c2dd032e 0x10040924197840e))) (q (q (w 0x49608586d50c6a 0xcbc19882030515 0xa2e1ac84db05d6 0x189a1fbc0ed13b1) (w 0x89415c44578a1e 0x18dc18a8815043e 0x14045a7421f8c22 0xae61e084be844b)) (q (w 0xe2a18ac1990e31 0x11ea237c449147e 0x55425d449788aa 0x286c1bc41558896) (w 0x132614386268977 0x1912268c5df0b99 0x29f410b41038206 0xbd607182f5178e)))))) (q (q (q (q (q (w 0x4d60cc86970269 0xcbc16d82270469 0x1c5c0b289c70022 0x71c0e5802f04fe) (w 0xf3411b80118376 0x71e09581510fce 0x16cc1d5809f097d 0x12f421e823303c2)) (q (w 0x9fc00887170fce 0x1c41e783a904ee 0x68c17a81c7033e 0x1f7c3ed8351005e) (w 0xd3c0dd86950396 0x382008c34b0fd6 0x29640c2803108ce 0xd741ac8277065a))) (q (q (w 0x184032808f0346 0x8cc10a40318012 0xcb413b8281015a 0xcc28c81650752) (w 0xa7c1d38a110062 0x68c1a7899905d6 0x440f781e7011e 0xfba018c351005e)) (q (w 0x20c46148277170a 0xce35e88150806 0x20a401983310269 0xc441288270fb2) (w 0x544095834b069e 0x23c0d18113033e 0xc61a8802f0022 0x229c25683fd0011)))) (q (q (q (w 0x23b430c83a707f6 0x4ac25a83b5110a 0x68c0cf810b0daa 0xe3c23d8425011e) (w 0xcb43f140338226 0x21dc47689710d9a 0x11ec21f803310de 0xd44017838f092e)) (q (w 0x44c0cf81510256 0x25c2019c08f0346 0x227c113823513ce 0x544017803310ea) (w 0x23c0d1819f0256 0x852032c3510226 0xcb430482810b02 0x83c0048201043e))) (q (q (w 0x66a04fc013074e 0x1764282821d1736 0x27e017888d013e 0x27c1c784970151) (w 0x544018834f00ca 0x23c0d1819f0256 0xd2c1a880110226 0xcc01c80a880cb)) (q (w 0xc41a78065105a 0x1f42018c0110226 0xed417d40338b0e 0xc8421288450216) (w 0x44c1c7849708f6 0x263c25b40659076 0x211c462835f0466 0x11ec230886d074e))))) (q (q (q (q (w 0x25bc27b85ae813f 0x79c04f837b08ea 0x4ac0a880651086 0x23c0d18113033e) (w 0x27e017834f103e 0x297c0cd8571078d 0x125c282837b004a 0x19442181e7013e)) (q (w 0x544018881f107a 0x23c089819f0256 0xd2c1a781a30022 0xf1a008c351005e) (w 0x26bc1bc4025935e 0xc611985b30756 0x9dc018827f00a1 0x19cc012819b026e))) (q (q (w 0x141422080c50c22 0xbc1a7864513ee 0x52c0d18479000e 0x96087827300e2) (w 0xbc02881a70d79 0x3140a581a306a2 0x28414b817a80cb 0x110406280650062)) (q (w 0x43c139814b0346 0xb640bd40658022 0x12ec01880670996 0x76c14c85ac8063) (w 0x36c25182331462 0x16ca033c0d701b2 0x5f402380a10192 0xc14018846502fe)))) (q (q (q (w 0xd3c0d1806701a6 0x43c0a582730696 0xc41ea80508063 0xbc1a5802500ca) (w 0xde2008c01106a2 0x68c0a640258b16 0x4600889bb0212 0x2d1c17180370f9d)) (q (w 0xc60cc869702ca 0x95a01bc3651439 0x26e431c4047810e 0x12c1c8406591da) (w 0x196c01740678092 0x23e2ab887480e3 0x1ee200ac0430029 0x14041e1409f87f6))) (q (q (w 0x10c1e980bc8143 0x302c36483970036 0x42c29a82dd0ea6 0x1f944388a4d10de) (w 0x1a5c00a401b81d2 0xb743a986410c6a 0x1f94438810b0332 0x155c1f48882802b)) (q (w 0xfec13b8a30815b 0x64c025842c817b 0x100449284330102 0x23ec36286b3140a) (w 0x1d3460588ed01f6 0xe042ab86110e96 0x3260948660818b 0x34e155842f1075)))))))) (q (q (q (q (q (q (q (w 0x1c5a06bc8d710dd 0x224c06240d98076 0x38607e83e881b7 0x20f441380fd1825) (w 0x192084c6110d0e 0x16743e7410f84ee 0x81c37d41138fa6 0x6fc0de826a826b)) (q (w 0x209c269879c826f 0x1d416e80fd1292 0xa540f0414b812a 0x31e07e80c6829b) (w 0x6320bdc0330875 0x1024476417d98ee 0x66e4c88a3c830b 0x20920d1c6eb0475))) (q (q (w 0x12ca0d3c79d09a6 0x1eca0ddc4eb07ce 0xaac3cc87a90516 0x1a7c0dd8be5098e) (w 0x1e920e3c6110d0e 0x69c0e3883b029e 0x64c51d834d033a 0xbc36786350d3e)) (q (w 0xe0c168810b0c22 0x209a0a7c0950b2a 0x200c3d641a7834e 0x2f9426184c70872) (w 0x67400181bb0d76 0x1a7c3fa8193014a 0x3cc36787430c6a 0x42c30880fd01f2)))) (q (q (q (w 0x69c04a82dd05a2 0x52c07180a8834f 0x23ba0a5c09505ba 0x184441d87a50d3e) (w 0x3740a7814b034e 0x43c1d4414b812a 0x35c0a1884b021f 0x2ab44ef8bda829f)) (q (w 0x16041e18979034f 0x20fc1b2881e838f 0x226c1b2883483b7 0x1424068889083df) (w 0xa841b2820f8e1e 0x29437184ef0072 0x1fd416e810b0c6a 0x209c155828a843f))) (q (q (w 0x87c43f883d1116 0x53c51d81c70fea 0x18d416887430b2a 0x1844343869f0216) (w 0x71e0a5834d04ba 0x135c1ac824704a5 0x1f94437887d0752 0x1b8c2ca8519038e)) (q (w 0x1cd4308869f0216 0x7c4cb41c78332 0x27e41da82cb01fe 0x15dc2c688451082) (w 0x20fc2d88b1506aa 0x9dc13d83fb043f 0x4f442588cb025a 0xe0c36d890f01ae))))) (q (q (q (q (w 0x22c08586b50c6a 0x8d630881c7005e 0x15142e9832f02f1 0x81c38081a91702) (w 0x7613d801d02ce 0x4a41de801f0d61 0x9ac18889e50d5a 0x9ec13c801d1362)) (q (w 0x1b6c0b8813f0276 0x21f426b83cf0706 0x8d4438886f1076 0x71c017808b026e) (w 0x1ad4371869f0ce6 0x42c30887250c6a 0x5e62ca851905a2 0x81a0d4c1db1079))) (q (q (w 0x20bc0d083b5081e 0x42c31a80a51052 0xdc150820e838f 0x7bc26184d7038e) (w 0x1fd437184ef0376 0x64c04382dd014a 0x16120ddc10b0c6a 0x1f2419681c794ae)) (q (w 0x6a40dd876706b2 0xd340a782dd1476 0x42c31a86cf0b2a 0x1d0c3fa86110d3e) (w 0x53e0bc80a105a2 0x1a341aa81d91081 0x4b413b83fb155a 0xe34425875f1196)))) (q (q (q (w 0x22c1c186eb01ae 0x18d435a814f005e 0x4b60a5810b0c22 0x4b4437810f10f9) (w 0x4b61a6881e821f 0x1d7c0a5c36f00e9 0x13a42cc89e30fda 0x16640c1875e829f)) (q (w 0x53c04a8b111476 0x1b2431a834d103e 0x107410f414f8216 0x9ec09e875f04ee) (w 0xe0c4ec83c51196 0x18440a7802f0116 0x60c2cc413d821e 0x5e641a8515029f))) (q (q (w 0x29dc14584e90f51 0x1fd401c82ab0b32 0xd3403d85950842 0xbc1a68179005e) (w 0x1a5c49887430d0e 0x1c1c16886110706 0x50c0878199143a 0x178c2e2413d827a)) (q (w 0x9dc19685410c0e 0x184434f84db06b2 0x1e7209ec13d1096 0x121c03a41db91de) (w 0x83e5af81ef8b32 0xd34107809303b5 0x4f450e86eb005e 0x42c30886350d3e)))))) (q (q (q (q (q (w 0x13a4460413d821e 0x150c3b2420f8a56 0x18d404583c508ee 0x83c04c421f8216) (w 0x87c017834d104a 0x4f441d86110d3e 0x2a403a410f821e 0x73209ec0e301fa)) (q (w 0x4a41ac82850662 0x83e377839e839b 0xd5210fc54d1615 0x167442342358526) (w 0x9ce4258253907a 0x21ba142c14301b9 0xa6643e88790b3a 0xb6e0878273050a))) (q (q (w 0xa1c17ac2a10c4d 0x2874198832f008a 0x25ec43983a90e0e 0x200441a88af0556) (w 0xda17dc1431136 0x43c41887f91126 0x43c16d8a710c32 0xc461438356860b)) (q (w 0x3e438384db0102 0xaac4ea82ed0662 0x1fa443f888b110e 0x29c40a18305104e) (w 0x21ba16dc2db021e 0xb6c43c82ed8c32 0x6c428842db821e 0xd461ea823a860b)))) (q (q (q (w 0xa140878355908e 0x1fb40a58b10871b 0x1b243af81830b32 0x211c08582110c6a) (w 0x12443c8414b903e 0xe3441883b700f2 0xc4203cc10f05b6 0x1d643b484db0662)) (q (w 0x132188c70b02ca 0x21c18881830b32 0x19443838a1d0102 0x52c0a182fb00f2) (w 0x1e608782db071a 0x6c40c1836f0145 0x181c2bb869b0eca 0x37419680950c12))) (q (q (w 0x184434f88790b6a 0x1d920a5c1990e32 0x304c10888c10306 0x1844343814b104a) (w 0xb6c03c883b10f2 0x60c3bf4079821e 0xdc41842db8ebe 0x1fe4423888701ba)) (q (w 0x43c2d588791126 0x20c407e81ee85f7 0x21e417d80dd143a 0x7be08788470b56) (w 0xa6614c828514dd 0xa84198832f0991 0x21fc41381650752 0x287404086190fd2))))) (q (q (q (q (w 0x7bc14c8a6f0e0e 0xa660f782ed021e 0x52a176c3050ec9 0x43e14c810f071a) (w 0x1a840c680f90191 0xa0c143840f056a 0x136c1ac867d076a 0x20fc425881f108a)) (q (w 0x23ec05286870d3e 0xb443a187f50c22 0x52e0a7882e8193 0x10e407e80a703b5) (w 0x103c22c81670d7e 0x52c1da880316c6 0x194404381790622 0x3240a18707143a))) (q (q (w 0x23ec34f80a50fea 0x1d0c08586d50c22 0xcb417640a785a2 0x1a7c1ac82110a56) (w 0x29c14c81ef0c22 0x7bc14c805d021e 0x2d1a03cc0790a32 0x13d2053c6470d2e)) (q (w 0x118c25e40c98826 0x23643ff8379139e 0x37409588cb04ee 0x199a087c0790c22) (w 0x9ca0a5c22f0252 0x86401741798b6e 0x7be0bc8abb069a 0xbc5c385d512c1)))) (q (q (q (w 0x4a4376834d09f6 0x109438b801304ae 0x4ec5e184bd1636 0x157c28c812b027e) (w 0xec44987f9030e 0x16dc03c81ef01ba 0x16dc470859d02f2 0x322c197816483df)) (q (w 0xb4414182870e4a 0x20d445782ab0752 0x16fa117c89b1002 0x95c37684fb0122) (w 0x2c6c21287170026 0x61c0958bc3097a 0x24601d87f90abe 0x1e4403a83af0715))) (q (q (w 0x27542288521065a 0x1e422188310122 0x16dc0f786190a32 0xd44443409182f2) (w 0xcbc143817c83df 0x19f41ac83a90662 0x7bc12bc8270556 0x66430886970d0e)) (q (w 0x221c3f4887f1116 0x14642db81790122 0x1f7428c82908123 0x5e641e85951096) (w 0x232c1d886b7166d 0x211a139c27f0ade 0x20f40bc82998c32 0xbb609580dc82f3))))))) (q (q (q (q (q (q (w 0x184433981370521 0x33403c42918116 0x31c1f440cd8122 0x22bc203827285f7) (w 0x186414842738116 0x14641a6802f04e6 0x9ce06680910a02 0xa1c040808706ad)) (q (w 0xa461d487530506 0x9cc10b82fb00e9 0x9ce048850100f2 0x7bc413813d0521) (w 0x1fa443f80cd110e 0x246048817904e6 0xe645da80591309 0x16628080a90642))) (q (q (w 0xe7a066c58110b1 0xbb425f413d877e 0x24409e807902f3 0x6cc1c9413d80f2) (w 0xf140958c370ebe 0xbc0c3838313b2 0x1e4048813d069a 0x9fc01d881c8123)) (q (w 0xbc1c182190256 0x43c09e8abb069a 0x212a048c09100f2 0xab40a4410f845e) (w 0x52607e8098827b 0x16dc28c86e1021d 0x1e2048c55f0122 0x222a048c091061a)))) (q (q (q (w 0x2582087c83501c2 0x1044cf820708ae 0x7f40e2827b04f2 0x3ec17b8403081a) (w 0xcb44ce80e301ea 0x276416582df1772 0x1d439086070e96 0x1e421e844508c6)) (q (w 0x2bd41bc4041884a 0x28a40178041112e 0x13fc03c88d9069a 0x10f45e840418122) (w 0x7641bc85170012 0x23645568a2905ca 0xae413641b389fe 0x29da0e2c159097a))) (q (q (w 0x212c41a87b30556 0x23641368a2883b3 0x24403c84ff15ea 0x7f446c8aa283fb) (w 0x99a0fec09100f2 0x22c13f844d11b6 0xbc44588af137e 0x229c00e89b0845f)) (q (w 0x4fc09d827f1126 0x135c10c8137079e 0x146404580dd13b2 0x66436e86110ce6) (w 0x9b61ea8886803b 0xbc1178253003a 0x760fe8091069a 0x196415f83830319))))) (q (q (q (q (w 0xcbc07c82030c4e 0xd6404c89990662 0x224c418844309b6 0x18c40cc86970ff2) (w 0x1434527418d8e96 0x18640c642538a16 0x21fc12b42738a32 0x29c40c682730fd2)) (q (w 0x1d2c34b86311306 0x14640fe801d0332 0x238c04082a0803b 0x5b60b681a1182e) (w 0x1d0c4df8b3b0acd 0x374168834d0256 0x1e404888ab09ee 0x2f3455687b2831b))) (q (q (w 0x294406e89a30262 0x636425801d031a 0x2440c6834d045d 0x2c3c06085b0831b) (w 0x3061d482770892 0x1e4060810f00e9 0x764c1818d003a 0x3f416e812b0da5)) (q (w 0x76370801c8183 0x290c0e481cb0731 0x18e2087c44905fa 0x3e40ca418d89be) (w 0x7f627b85ca8343 0xd4c14a8b851451 0x1d4c02382dc845f 0x3e40798166808f)))) (q (q (q (w 0x6cc0204047808e 0x24427f8a5100f2 0x6ce1ea88ae8083 0x5c409b82bf1701) (w 0x1b840d942578326 0x1041a6802f04e7 0x203c18382f68083 0x2cc50f83450222)) (q (w 0x43c4ef8609090e 0x28a408a8a43147e 0x1e52059c449130a 0x1b840c0868b0306) (w 0x2cc03a810b0c6a 0xd340178091030e 0x10603c8041003a 0x9fc4f781830f21))) (q (q (w 0x2a3c27a40b3805e 0x4f2087c8a90a8e 0x1a843a982dd0fba 0x4462cc816f14fa) (w 0x184431b86e103b1 0x53c3aa413d8082 0x1340d781108303 0x1e4252810f027a)) (q (w 0x1360488041003a 0x17141bc826f03a9 0x1ee45d58bcc8223 0x4442c589df0c12) (w 0xd4c30783bb046a 0x13400e80910082 0x212a088c18700f2 0x60404c413d8dc2)))))) (q (q (q (q (q (w 0x76c54b87af0422 0x1d20c0c1990d2e 0x3f42cc860908de 0x24c0b28099065a) (w 0x10400e813d0302 0x760888079009a 0x10641d89171079 0x31a2026c5d710dd)) (q (w 0x1c3a03cc86f184a 0x3442078013040e 0x13bc1da80a50566 0x20f4422881f1172) (w 0x1b7441d87dd1096 0x44608586350332 0x42c31a81a310ed 0x68e36d823a8303))) (q (q (w 0x89c30b85770e51 0xd3422a802f1436 0x23b41fd8057000e 0x1584043831680af) (w 0xf5c3838b99081e 0x21bc06b8c25009a 0x68c07180570d8e 0x42c31a85950302)) (q (w 0x65a026c5050786 0x10bc03f8397081a 0x42c36487071566 0x23b4605874b133a) (w 0x1f94062887480af 0x21841a6802f00ae 0x3d407d874b133a 0x1fe00e8075015a)))) (q (q (q (w 0x60403f80d700f1 0xf0c03a810b0daa 0x1d0c026801d0a0a 0x6ea026c01d05a2) (w 0x134412882712e6 0xb4436a87430222 0x7428283c30216 0x4ac40a404d8b2a)) (q (w 0x1824231832d097a 0x87409680cd139e 0x14142c0853b138e 0x5e203cc04d003a) (w 0x207c15980050792 0x2e0203fc84b107a 0x81c44d88ab054a 0x1ac4002801f0566))) (q (q (w 0x86425f83b10792 0x22c095813f0276 0x42c35a89d90706 0x10943a5899d081a) (w 0x7a412b40cd9452 0x220c62382a51362 0xbc066888510fe 0x61c5148425069a)) (q (w 0x42c31a81990d2e 0x1e403f86110ce6 0x1fe00e804d11b2 0x16e42e880af0c0d) (w 0x209c4b48a29084a 0x1e43a5899d00fe 0x13600e804d11b2 0x62030c0610841))))) (q (q (q (q (w 0x1ea401b40198ba2 0x176454b81bf0f4a 0x1a5c04a8041033a 0xde08586d50332) (w 0x2c9435082410c49 0x6a426d83591216 0x212c42288431172 0xb9c41d883f0fba)) (q (w 0x1d2c37981990d2e 0x5bc00e82d10e86 0x50c0dd4037806e 0x5b2020c10b0daa) (w 0x174c03d88d3079e 0x21d437e828b09ae 0x1043f2887110fa 0x66436e869705ce))) (q (q (w 0x2674318810b0c6a 0xdaa03cc2ab0e96 0x1e443a88770116 0xa2a020c2e70082) (w 0x21fc44581f11476 0xaac02080d70fd2 0x18d40cc8697006e 0x1d0c3a586310216)) (q (w 0xde00e818705a2 0x16f42e882970c0d 0x1d2c4ce8a29084a 0xdc46c813d0556) (w 0xde2ca804d0b6e 0x64a020c12b01a9 0x189c15082bf0102 0xa1c07c8165065e)))) (q (q (q (w 0x20d41d482910506 0x226c0d9802f069a 0x18d4457884b1002 0xdc14c404d8216) (w 0x2444486825680f3 0xacc009834d005e 0x18d40cc8697030e 0x224c30886730216)) (q (w 0x28ec09f83b28027 0x2664145833103c6 0x110c01783590132 0x228400982151062) (w 0x66434b87f91126 0x1d2c318810b0c6a 0xdc0268619003a 0x624216401380f2))) (q (q (w 0x12fc21283b1047a 0x1e61c0812b097a 0x2bbc2bb83630b3d 0x17542e9832d0c16) (w 0x17cc26d83590ba2 0x220c29c887f0fd2 0x1a5c01b8887009a 0x4c0cc87350e32)) (q (w 0x1a0c1c84013803a 0x1cc42ed830b0ac6 0xcbc198862f0e2a 0x158a01bc74b133a) (w 0xc3a026c2230492 0xea401b82090406 0x1d0c01bc4f902ca 0x16542db88ab05a2))))))))) (q (q (q (q (q (q (q (q (w 0x7445288011136 0x28c303407b9096 0x1ecc0c181b106de 0x844477832d0ee6) (w 0x66434b884b02ca 0x1b84009807b115e 0x1ee0d8818e8027 0x47a03fc37503a5)) (q (w 0x1254303409582ce 0x21f2051c165065a 0x322057c1430dc2 0xd4443c40c98362) (w 0x2be057813c819b 0x1094224892500e9 0x1dec45240d5897a 0x155a088c10b0d6a))) (q (q (w 0xbc1a6883501fa 0x261403a88a50222 0x4460958acb0762 0x47e10b84210a05) (w 0x4c05786e10221 0x61c54840af803a 0x44608586350326 0xcb43bf85410715)) (q (w 0x141c1ac80ed00ea 0x444017834d103e 0x42c31a81990d2e 0x28c421411185ba) (w 0x44442381990e6a 0x28e00e80af1096 0x14540dd85810299 0x42c36a8707098a)))) (q (q (q (w 0x21f42c787950902 0x222c2ca80fd00ea 0x20d454b87b30c76 0xd5a088c0dd05ba) (w 0xea404082870506 0x3e408888af025b 0xb4416e87070e86 0x200443e80dd106a)) (q (w 0x28e05180af1136 0x372039c0730399 0x53c3b74111815e 0x28a09ec831110e) (w 0x2cac30b40a38dc2 0x184c423414d8b02 0x207c07e8075023e 0x4c00e884b1086))) (q (q (w 0x12ec1df8502829f 0x12042248217144e 0x3f407680750f2a 0xaba0b6c0e3106a) (w 0x3c04084d708b2 0xdfc1e9837f030e 0x1d740c1882711da 0x3d441487d900e6)) (q (w 0x47c03a867f0a0e 0x64c00b86c90dba 0x5b40c3810b0c6a 0xb740cc8697029e) (w 0x4c0518111015e 0x7e425d400f803a 0x12e419683bf0ad2 0x112410b83590a06))))) (q (q (q (q (w 0x249c309883080e7 0x3c03980750a0e 0x4c051818702da 0x18d407181990d2e) (w 0x7408882dd0216 0x15d40a6400f815e 0x1f5c2c183708027 0x9dc1f9840280e7)) (q (w 0x3c2a4808197ce 0x160420d89188147 0x2b640f98268815f 0x123401781b91426) (w 0x106428b8643051e 0x162c1f082770416 0xdc41b98589157a 0x3c4d681dd030e))) (q (q (w 0x2624137829a8223 0x1cb208fc2551462 0x3c05184ff0222 0xa545aa8c1e8223) (w 0x95451883fd0b5a 0x11fc1ce414f8a92 0x4442a4814f0466 0x28e00780a309fe)) (q (w 0x47c10981d50019 0x25ac12a8a31157a 0xe94012400d8a92 0x17740068be10c06) (w 0x9600780a3001b 0xa542d6870d06a5 0x61c12a8a3107fa 0x446012800f0146)))) (q (q (q (w 0x1b408280071429 0x17fc3ea862109b2 0x177c23f84610a92 0x28c01281110466) (w 0x35c0fd4025801e 0x1fe444981248147 0x41620386cd0b56 0x44620385ab01b9)) (q (w 0xa4438380170259 0x9fc125411f904e 0x44462380d7110e 0x940c3834d005e) (w 0xe408280a28223 0x3c0c3848d0222 0x15c36640a3804a 0xd3401782e304da))) (q (q (w 0x3ec07a88610072 0x1d2c00d899d01fa 0x6e01280a300ea 0x21fc437811f110d) (w 0x9b202bc83d0fd2 0x94a051c23b11da 0x23b402b40f5862a 0x6e012801b0146)) (q (w 0x229a02bc28706b9 0xbc1b880010066 0x61738519069a 0x152c4f982ff0051) (w 0x241412c83a71502 0x177401e80011816 0x24cc20380018286 0x29c37540298d9a)))))) (q (q (q (q (q (w 0xf641e886f110e 0x24bc3cf89d70501 0x28e0c3883b1522 0x28c30c800110f1) (w 0xd34017803d0052 0x2c2000c5dd16da 0x24cc0a1840700d6 0x1e1a014c56d0d9a)) (q (w 0xa0419683eb05ae 0x23b201ec0d7104e 0x6000803d0052 0xa42014c0870341) (w 0x6c000403d81fa 0x1ac2000c00f004a 0x81c1168025870a 0x344122870f0cba))) (q (q (w 0x1d0c27780a50ac2 0x1b7431a86b50722 0x42c1da82d1081e 0x210c45c88450332) (w 0xf0c142806b8fba 0xa22043c5050b2a 0x17741af89cf0a06 0x21e0078001010e)) (q (w 0x17bc1e1803710ed 0x21c43f2883b0b2a 0xb443a188750a0a 0x28e0438001001e) (w 0x3bc3c289750875 0x17741af8075011e 0x21c00780010146 0x21c1428354810f)))) (q (q (q (w 0xdc2043c087019a 0x35c06e40338066 0x14141e14087810e 0x20c41ff83d8811f) (w 0x23e0478619001e 0x23a051c6cd11d9 0x2b2047c0870002 0x48400740a781fa)) (q (w 0x3f453640ad811e 0xa640198075143a 0x3c04780ad0146 0x1ac41d408f810e) (w 0x14241b2406b8b2a 0x11c19787310bb6 0x2943fa82ab1382 0x17bc0a18a1d0072))) (q (q (w 0x1d2c4ce810b0c6a 0xb443a186110c6e 0x1e12052c06b001e 0x10dc24680f3002a) (w 0x1d200ac82508d2 0x116c35f80151526 0xee437e85bf008e 0x209443b82ab09f2)) (q (w 0x1ac05288750fca 0x1d0c3a5899d0c62 0x4b200ac00f05a2 0x2704198822b01ea) (w 0x184431b80390fea 0x1c1c50e80170286 0x1d0c00a8a710146 0x23c043800105a2))))) (q (q (q (q (w 0xa242818a52802b 0x3c04780150a06 0xf7200ac0870002 0x209c4638a1d01fa) (w 0x21c00a883d10de 0x104200ac00f030e 0xec41bd8993043e 0x232c35b84b11806)) (q (w 0x2d5413b875f07f6 0x15245f380af1232 0xdc2023c34d005e 0x21e25f806b877e) (w 0xbc5488047001d 0xaa023c187069a 0x13fc296837b08ea 0x1cb4047c5490057))) (q (q (w 0x13fc48f802f1522 0x11c0078549030e 0x9645b685ac808f 0x11c051c70d0bba) (w 0x11e00a8355001e 0x23ec16983fb00e5 0x4ac017808b0326 0x23a039c087069a)) (q (w 0x13fc48f802f0116 0x1cb2039c54900e6 0x21e2a4808109fe 0x1ce007801500e6) (w 0xdc2047cba50539 0x1a41f240a596ee 0x19541b88587077e 0x120a056cb5507f6)))) (q (q (q (w 0x5c42448a1904fe 0x19cc47d81930256 0x84169843d0d3e 0xbc0458047015a) (w 0x2940078015069a 0x6dc5d14047801e 0x23c38b81c500c6 0x101c01d834d1606)) (q (w 0x29ec24683fb0caa 0x61c2a783e309fe 0xfc0ad4063801e 0x2f0c0db8053009e) (w 0x1c5c1e081c5097e 0x23c33b8187151a 0x29ec1a6802f1606 0x54225800f07c6))) (q (q (w 0x14dc2a780630042 0xd34017808b091a 0x1cc02384ff002a 0x6dc011403f801e) (w 0x1a42c886090686 0x195420389e907c6 0x29fc010402387f6 0xfc5aa84890046)) (q (w 0x22c02384ff14f6 0x61c1a6802f091a 0x8e039800f002a 0x23425f83bf0875) (w 0x3c06e812b030e 0x6640398015089a 0xf041f1403f8046 0x23425f8a2d0936))))))) (q (q (q (q (q (q (w 0x61c30c812b0076 0x3c011803f01ba 0x2e52011c073002a 0xb24010403f80d6) (w 0xbc1b8808b147e 0x109a010c449069a 0x8452180d91576 0x3c02c8449022a)) (q (w 0x9441df83188043 0x11e2808a7b1356 0xc9417b80530245 0xe9c08084bf02d6) (w 0xa7445b83db0602 0xf8c351849f0a96 0x61c3e8860f04b2 0xbc2ee8b6d008e))) (q (q (w 0x2a6a027c00f069a 0x11c2ee804f06da 0x56415c404f801e 0x3c051804e80a7) (w 0x8600a80230042 0x16fc2b082cf0d01 0x12fc21283b10b72 0x2c5442288b9097a)) (q (w 0x1f742ca87e10466 0x1d2011c74b133a 0x9ec13c8023018a 0xf3c095875f04ee) (w 0x2a441c183c51196 0x20fc0c3834d005e 0x1d0c42186110fba 0x27b42c2404f85a2)))) (q (q (q (w 0x133a034c32d00c7 0x1b6415b8c0b06d2 0xec4358801f02ce 0x9ec13c8137097e) (w 0x4ac098813f0276 0xf3c34b86b50ce6 0x18441c189d90432 0x13c25281990216)) (q (w 0x541a6802f0116 0xd44450404f8042 0x1e4407582b680d7 0x9fc13d82791126) (w 0xe0c4ec81370432 0xd34017848d0116 0x66430886970ce6 0x1ce0278355001e))) (q (q (w 0x1ac046c61901b5 0x1d43a586f302e6 0x13e010804f00e6 0x18640c98acd1419) (w 0x1ae08586b50c6a 0x154c2ad82ff12d5 0x183c15e8a410682 0x177409086070a06)) (q (w 0x22c20b807500d6 0x84007834d005e 0x73a010c015009e 0x272c0d3803f1636) (w 0x2f9c2c082f104ee 0xac1a685490a76 0x61c1a6802f188e 0x298a015c00f0a92))))) (q (q (q (q (w 0xac00a403f84ee 0x2c6c3f5402b8042 0x4c425e87a70896 0x9fc178824b0256) (w 0x13e052834d005e 0x13c44282270745 0x61c1a6802f188e 0x54007802b110e)) (q (w 0x7ba015c021107a 0x84007802b010e 0x221436380408057 0xd34017853b0706) (w 0x1d2c4ce8505107a 0xb443a1801503de 0x244a015c0210056 0x311c13f82271392))) (q (q (w 0x22142ee834d005e 0x61c0518887008e 0x1e41c14041907a 0xd34017841700ea) (w 0x5401580411106 0x298a010c021001e 0x20427f89ad04de 0x3c0c3854906a6)) (q (w 0xdc2015c00f010e 0x8a020c295170a 0x9ec13c83cf0256 0x9dc0178a910706) (w 0x6143af82370082 0x7b44e14023830e 0xdc3b640478b02 0x1d641d48277008e)))) (q (q (q (w 0x16540c2876b0ed2 0x1062f780410a0a 0x202c3c7832d0551 0x12341b885410556) (w 0x18dc08586350072 0x104017853b0c22 0xe2011c5050046 0x8c020c07501c2)) (q (w 0x8401582d10e86 0x29c4011c00f002a 0x109454583708057 0x11e27b84ff0b7e) (w 0x1c5a027c1ed06e1 0x186401d87af00a6 0x2a5c46a8ad307c6 0x1d2c4ce82ab008e))) (q (q (w 0x4dc59d83868077 0x22c095813f0276 0x146401d802f0706 0x13c308867308d2) (w 0x267401c82ab008e 0x8c010802b0e96 0x84020800f002a 0x18c40de89988077)) (q (w 0x13c00740418e96 0x224c01b88a6808f 0x17bc02386191142 0x3c28282d10e86) (w 0x2a6c51f8602808f 0x16ec2df85d1084a 0xac020804680a7 0x8400a80230072)))))) (q (q (q (q (q (w 0x1f64046402b8076 0xac03a80e1105a 0xae01180210076 0x3c01584170029) (w 0x8bc3e484288077 0x61c1a98121001a 0x3c01580150042 0x340608a6c801b)) (q (w 0x8400a803b00ea 0x257c22782c2801b 0x155c06385031092 0xee416805b00ea) (w 0x1061bd8b3b0d61 0xc62023c1dd07e1 0x90c0a5406b96ba 0x176407981bf008a))) (q (q (w 0x8c200bc01713aa 0x1cdc02482410252 0x3cc07c818909c2 0x210c0a3883a8093) (w 0x174432f40738e4e 0x12a4255823f0aca 0x1f3a03cc2d10e86 0x2a7c42440818c32)) (q (w 0x2b24348408792be 0x23e149802e811b 0xd4a051c25d0535 0x97404b40a584ba) (w 0x2b612e8b4e812f 0x307a058c25d03fd 0x9745ce40c184ba 0x31e12e853a818b)))) (q (q (q (w 0xba066c4cd005d 0x97452540d796b6 0x36e12e8a6681b3 0xba06ec25d05f1) (w 0x8e401740e18766 0x3be12e822481d7 0xba07ac25d1255 0x974059402f92f2)) (q (w 0x13dc4fa85008167 0x11e1bd804681f7 0x14e42fb88650e75 0x1f4c30987ce8203) (w 0x1082082c00f0f96 0x18408241118d2e 0xb9c10a895c820b 0x27c2bf4105820a))) (q (q (w 0x4c119814c813f 0x412009c5811036 0xcb4201410580c2 0x46e08d886a822b) (w 0x1b84007895d0fa5 0x48e1738215023f 0x20f200bc0170325 0x52092c7bd0056)) (q (w 0x4b60828505009e 0x4b4040c0810f89 0x2040158108825b 0x426173812d00ee) (w 0xcc03b80a70101 0x257408282e70212 0x143c28485ba814f 0x211c47589988213))))) (q (q (q (q (w 0x184434382e707aa 0xf5404688a0825b 0xb8427b803300ee 0x1d2c37982e7025a) (w 0x1f42046c105014e 0x121404640a78aee 0x2ae411e4131820a 0x23ec07e850700e6)) (q (w 0x1ce42183810c22 0x1cc0a1c95d0f79 0x51e173813100ee 0x304c33281830d11) (w 0x257430886870292 0xb9c0988077028e 0x161c1634131811a 0x52e3fb82c6828f))) (q (q (w 0x414098814d8bba 0xf1416d4131811a 0x4b409840318062 0x236082808d029a) (w 0x5a098c95d0249 0xcbc07c8627057e 0x31941d48099048e 0x2674084861111f6)) (q (w 0x1ef200bc2ab0e96 0x117a011c83d0046 0x23c289832d0bd2 0xf2c10e87ff0626) (w 0x23e58e8581138e 0xaac28286110c6e 0xf0c04681050046 0x2732011c505011a)))) (q (q (q (w 0x248c1e583b10e7e 0x8a04ccb1d0b02 0x484046402392ba 0x8e011814d820a) (w 0x31a0a7c2e70149 0x53404680230a0a 0x23e04783c28047 0x1dc1c080990785)) (q (w 0x2341738843090a 0x42c35a85050046 0xaac0474023820a 0x41430886370046) (w 0x232011c08d0a0a 0x4840118505018e 0x1f12011c08d020a 0x8c048808d8226))) (q (q (w 0xc143cb408f92ba 0x594332832d0666 0x257401180910f7a 0x6f40be408f811e) (w 0x2664198832f0406 0x184434381650752 0xaac3a5899d0212 0x1084494809e8133)) (q (w 0x24408d87d2813f 0x9cc4ae808f0046 0x24647787b2811f 0x632047c061011d) (w 0x5943fc8279065e 0x18e2082c3d509b6 0x41444388ed0736 0xc3402e410587aa)))))))) (q (q (q (q (q (q (w 0xac04c87bc80bb 0xb9c01180a50a32 0x6e00d80228227 0x1c208dc371011d) (w 0x264c0e58bdb071e 0x3ac4ef816b02aa 0x29408d8587077e 0x3ae173808f0046)) (q (w 0x13c01ec03d00ed 0x1fa441e808f05ce 0x3ac01e404f90fe 0x1fa441e82e7009e) (w 0x44c44387c510fe 0x6e08987c50036 0x160401784190b59 0xb9c052801b02be))) (q (q (w 0x3d200dc023011e 0x161c1df860902c6 0x13e2a88afa805f 0x10ec53882ab0175) (w 0xbc08d82e700ee 0xbe047801b12ba 0xdc205dcb47108d 0x93406240f58b0e)) (q (w 0x168207ac95d01ea 0x13b4074411384fe 0x14dc08988790876 0x66438c82e7015a) (w 0x14b41068524815b 0x2b2074c5510a5e 0x3142c380e90aee 0xb9c03b8023011e)))) (q (q (q (w 0x6c4ae80f5049a 0x16ea056c02f011e 0x161c05d82ab11f2 0x1d2c34b899d06e2) (w 0x257427b808f0332 0x3ec1ea887881d3 0x257407480770176 0x6c01780ad0046)) (q (w 0x26740cc869705ce 0x23b404e402f8e96 0x152448c80af07f6 0x23c00d895d005e) (w 0x34c4b0401b8046 0xbe3a5899d0b76 0x3144ef80d70915 0x9341638587141e))) (q (q (w 0x2b60a389de813b 0xebc07581510689 0x27416388bf1432 0x23c011801b015a) (w 0x264c1df82c6815b 0x2b6047801b015a 0x2be04782c70035 0x2ee04784850035)) (q (w 0x2b427b802f00ed 0x2bc2c386030ba2 0xb9c011808f013a 0x20f200dc0bb0036) (w 0x26cc047402f801a 0x6e00d82e70046 0x14a011c00f0119 0x2674040802b0d8e))))) (q (q (q (q (w 0x6c09282ab0e96 0x23400a8080811b 0xa0c1978404811b 0x5940de81eb0172) (w 0x1a1c4cc8c130752 0x267415581090c22 0x66434b80570e96 0xdc450408f8772)) (q (w 0x42416887430ff2 0x2763a5899d0556 0x256a046c95d0119 0xb9c3de800f00e6) (w 0x6ac108875e80e7 0x23400d810f00e6 0x11f42cc4073908e 0xea414887ad0bf2))) (q (q (w 0x262056c7cd152e 0x42405680af89f2 0x70c3a5899d0556 0x164c45040ad8036) (w 0x2bc47787ac8177 0x14c05d80ad034a 0x26740cc8697021e 0xaac046801b0e96)) (q (w 0x454306407380e6 0x58402283f50b36 0x16ec22d84350ba2 0x267408586b50b7e) (w 0x15ec2bb890b0e96 0x1d0c1da85610af2 0x11641b140ad85a2 0x1145b184b507ea)))) (q (q (q (w 0xa8c4c0862f00ce 0xed42b0857b015a 0x42c36a86b51216 0x20fc3ee82d10e86) (w 0x20ec42288b91086 0x1a5c423805700e6 0x1ea022c01b0332 0x59409c85f9065a)) (q (w 0x6c0cc869706ba 0xb443a1808e815b 0x1d2c4ce84f90b7e 0x11405680990556) (w 0x304a039c08d00e6 0x2c941ac83b901c2 0xea404e80bb009a 0x1a5c03988a1114e))) (q (q (w 0x1bcc30886870332 0x6c16887430e96 0xf544534045808a 0x1160968044809b) (w 0x1214022801d0285 0xa0c202401d8262 0x2a4c1d482ad0546 0x28f428380430052)) (q (w 0x1f74308868711f6 0x1a5c4238057107e 0x50c17380770332 0x11428c8099003a) (w 0x1f3a014c3d5003b 0xa601488870056 0x72021c2e30039 0x14a014c0290062)))))) (q (q (w 0x16ac19783311752 0xfb4583813f0276 0x229c54687cf136a 0x1a1c01482ab07aa) (w 0x1844339874b133a 0x181a014c01d0036 0x41445740198032 0x12f2018c51907aa)) (q (w 0x12ba029c9ed08a6 0x14c43c83b500f2 0x7d43b7801100ee 0xccc1ea87af00a2) (w 0x26d41f6812b065a 0xb9c018804d044e 0x42c36a86110ce6 0x318556))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1040454673856151583),(1,1805962143481282566),(4,98967590600839),(6,1040454671707938847),(7,16644522015),(8,1008924524702572689),(9,614091105937186063475527049330),(10,123159933567007),(11,2332739577026898688550938683392031),(12,8080520644240607731754),(13,15772106807),(14,1080966172868272174),(16,123157786058783),(17,1117024664017125534),(18,12322888952684684238855),(19,1080982120619196528),(20,1080966175754444855),(21,1008908578830688287),(22,1630359),(23,1040454671707619359),(24,4868357730638517399941416447565871),(25,136904970002546),(27,7342529416892083051269772156559394),(28,12214755382),(29,616563660879258891955992969247),(30,529893347108349776344654299167),(31,1121528813870309425),(32,12323411438968116731935),(33,1080966172868296759),(34,1080990366889304119),(35,127001713762343),(36,2150190451166623591223145204506647),(38,131957099675695),(39,1121523315976618153),(42,1058472916629209118),(44,1058472920723677298),(45,986406528108871734),(46,129208120254578),(47,127006882013353),(48,1974507),(49,136905372532924),(50,132502963298401),(51,58830448975883),(52,136905372532797),(53,9150643533480996814962),(54,9187518997881440100524),(56,1121523314097201198),(58,14362820694),(59,14362787926),(61,8855491121401065349265),(62,14315123814493904920648),(63,9150670557277851033714),(64,131956429013022),(65,1751926095852224527),(66,14942074387581001416719),(67,9187496464489939107954),(72,1441288230670368827),(73,123707273224246),(74,30226724568562288017096710),(75,711647365468045359),(76,517970036200497198),(77,1121528813467541680),(79,1085497268339941473),(80,1085496718316486770),(81,797231703320035375),(82,102266796490799),(83,16711041133),(84,1058472920454709362),(85,10402127894),(88,8523413684433464639535),(89,1080987608915763224),(94,1121528813869211697),(95,916177787583101432530488442964),(96,75264524642109965081051183),(97,136905372737696),(99,1085496717980680239),(100,123709286490257),(101,391846156621307918),(102,8892375602350840225838),(103,136899600736370),(104,110025605532102609328627788),(106,12618559337000644526183),(108,75264524664630714949877807),(109,8560329705972183736367),(110,8855473083357954695190),(111,2332742054721878693805620354924578),(114,6715051742025534922777),(115,123709487775768),(119,71032952232041246001872943),(120,1121458985216958489),(123,11437373171306787553299),(127,264949393471234821048244518918),(128,66528037625953),(129,1035946122064060530),(130,8855446028224414834735),(131,2621629),(132,203417369485362),(133,428),(136,27650826475),(142,8301854571868054609943),(143,16644522030),(144,136905372819570),(145,1117024664419778615),(147,684626311486234648),(148,1823976541990764550),(152,1008908578830368814),(153,50030933434397),(154,1625818158386462726),(155,166029410197518),(158,72542264296176517663350800),(161,102258474074142),(162,6125901788082387373775800200724527),(164,47832715681823),(165,136905574146273),(167,102265185034287),(169,1022419930287661190),(171,100954161428939082754998286),(174,12987588814962026578032),(175,1974445),(178,60),(186,3991996744684384869592982791661288652735299618),(187,136901412724822),(189,136904969494642),(193,15100747921),(197,8671010163816297185394),(200,157232243359766),(201,157232243359758),(202,157232243326990),(204,413),(205,391843406701387790),(214,100954161428880808236154894),(224,247723820377620494),(227,132504574460018),(228,98416089710726),(229,124804368777350),(232,9187537018878160076914),(235,1121528813870391469),(240,1085497266796888209),(250,166029410254865),(254,134152364900451),(258,15772115117),(259,1751918947952836614),(263,1085491219684524153),(266,1117024664419745839),(268,265738769448296462),(269,1117025214511366296),(281,132505379938449),(285,1499182),(294,15772434605),(295,517972787932479526),(298,1121528813870252205),(299,53175245827228865514298211171722969094),(300,16711524466),(301,1121520566727778418),(306,1058466323184050376),(312,1950106471098531871),(314,255045873156951779398740230154),(320,16711647346),(326,11437499269896189689875),(331,189),(336,14351814606019314769930),(339,1058472919313989746),(344,11807294340549549907986),(346,2312442301262406305528384630046738),(349,47832447180831),(352,1098998718152204402),(354,5839142934),(355,16711950540),(360,416),(362,2621549),(368,1121525514999611506),(369,131953878057007),(372,891425031574052344718489354278),(377,14942272559708702466054),(378,2028377149487147582856308617043978),(385,131951998918686),(391,517972787999858726),(399,120410617651387),(400,1058472920454586482),(411,247606446115881701997610811420),(412,98968060395688),(420,86445059002893715791888431),(428,2621500),(429,8855274911783164182575),(430,2621488),(432,16644833376),(434,30226724568573833963102231),(440,16711868620),(443,1085496717980836020),(444,14228750536),(446,52174227224088951577941800193437548550),(447,23623114844),(449,3154370586),(453,14430077081),(456,58830449360938),(458,1121528809910419486),(460,1017933926738837618),(463,15101255884),(464,1040455773099180175),(467,12147990642),(468,48),(477,132506252378321),(481,132506923581658),(482,385041),(485,136905037021384),(490,925743),(502,481918149437308975),(503,16175161548),(507,30239724134425),(508,183623408467982),(510,1085494517749325969),(522,132506252402848),(523,136903896260722),(527,132506252378272),(528,21476810987),(529,2373319253934111589751169952899106),(533,170436315242534),(534,56630687907854),(541,16711778457),(547,117112149532786),(548,120410953375858),(558,986400482003206258),(565,1085495068646342832),(566,188022327492678),(568,188022327394326),(569,16711647413),(581,98967590625448),(590,5030631862445970836595770831593519),(592,1058469622188793970),(605,968390482211733654),(616,1121513419297931378),(617,6510305309),(618,53332153016342),(619,193522167455817),(621,991280),(622,1396179110094872614),(624,463901001343385614),(625,69521130654046725679235086),(626,508966138030817327),(639,15705333875),(640,129208120270962),(641,15705358563),(642,15436898419),(664,13873068562593222631478),(670,1085496712611577990),(682,1121528812326428718),(684,9187559539073642471538),(694,1080963972637270070),(715,136904298438801),(722,36574175471421786637598734),(726,9187564043223227007144),(736,13758980284),(737,134705409581170),(739,124808731189362),(741,134155586650226),(748,517946396431958042),(750,16712114290),(752,1396163716931960857),(753,16443416690),(762,25233924212),(776,432),(780,925793),(784,136903291977842),(788,132506923434153),(792,3449143),(794,3514655),(795,3547451),(796,991336),(803,3383583),(809,131953677172766),(818,131951999713310),(821,517973337956999210),(823,123155973406774),(825,3547439),(831,963870386419859479),(834,819741997224288271),(835,3547447),(837,1288077325338140697),(838,1085494517279621265),(848,3691397142),(857,3481935),(858,3514703),(866,3449175),(868,3514711),(872,1747458235386396716),(877,157233317142550),(880,121),(882,1035926881885814886),(889,3449191),(902,9187564043223428407410),(905,75264524642103368145567896),(909,1540278906014588953),(912,134152902312092),(914,3416435),(915,343),(921,47833453879327),(923,463901001410535438),(926,206716307046497),(929,3416427),(932,842271545871089778),(933,420),(934,424),(937,2080555022),(945,4543774787472882829974632714567816),(952,26390359621646),(956,810742502202212376),(992,7896026205551489507358),(1000,16712040562),(1008,120410953392282),(1009,8892371093253655068786),(1019,16376488141),(1029,1288059733152096281),(1037,15839436914),(1041,120410818887794),(1049,131957100552306),(1070,124259244089458),(1078,7584096303),(1088,1008905284121591904),(1105,124807254859944),(1110,1080943082922696719),(1116,8634112156672665083962),(1121,113648177664750485859344414),(1124,1017931725836279922),(1125,3547184),(1127,3449209),(1138,69519064483545852848431127),(1141,8855473083357954695207),(1142,794704),(1143,21475319837),(1144,3481959),(1145,123159665287320),(1147,247723820579020822),(1149,3547423),(1151,11142297321521979711530),(1160,1080950779504091151),(1183,3481903),(1184,62125561397262),(1185,8486511180284925698087),(1194,1080950781651681310),(1198,1302574),(1199,136904365719666),(1204,8634112154473641828406),(1206,132506251944081),(1214,238060374720559),(1215,247725469376626702),(1217,136355549806712),(1218,120410952908914),(1221,9150670557827942449320),(1222,124257364779122),(1228,1396179110363324454),(1229,120410080534685),(1230,3449203),(1231,29922832695026112912244742),(1235,9150310227519171952656),(1240,11142315338119445266446),(1241,1121525515335155826),(1242,4243233054552609906714),(1245,716158662482206859),(1250,463903200903553035),(1251,132506923581610),(1255,16376537323),(1257,26391433527334),(1260,3154370582),(1262,3481963),(1272,131951059410991),(1278,123709018071197),(1283,16644489270),(1289,86871082655759),(1292,129207314784410),(1307,8120967248),(1312,1121528812595118194),(1322,13355929156955920621615),(1326,1058466323049701515),(1332,131953609941046),(1337,16376094877),(1338,9150639005135377129515),(1344,119861130453138),(1349,129207314825421),(1356,100066027593782),(1366,16174653597),(1368,66528037625903),(1382,14697455643),(1386,16175161525),(1405,127558852821206),(1424,129207314636939),(1429,16175161545),(1442,238047421784086),(1443,21475762223),(1461,463918593529339929),(1469,1531950),(1472,14315123789751940145186),(1475,14905419600110645796898),(1476,819754099772031030),(1497,1008921229120831632),(1500,1482931),(1517,124806650757288),(1529,435806883542358030672054009992),(1536,1085482420772519966),(1541,794716),(1545,1396179110363324438),(1547,1288061931101593614),(1565,69518842685763405895426071),(1566,9150620988537844391975),(1585,1121530463808970936),(1589,1085496717511073962),(1596,1085462078800461854)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x21e41fd88ad0359 0x1ebc00c89fd00f6 0xfb41ea832d0666 0x114018804d044e) (w 0x6c00e810b0d6a 0x6602182ab0052 0x11ca00ec00f0285 0xa64af808705b2)) (q (w 0x140a018c01905ce 0x6c00e8031005e 0x3c43bf402f8286 0x74242849900ee) (w 0x76017801905ce 0xa02017c0a709c9 0x72017c02f065a 0x25743e7401d85c6))) (q (q (w 0x25740114043801e 0x414021402387aa 0x146400e8023115e 0x3428140238246) (w 0x10e011801b0062 0x21fc00084170079 0x7417380430fd2 0x6400d80310a06)) (q (w 0x18643e240018046 0x1f3a000c95d0002 0x25740008887001a 0x8c00d80310a06) (w 0x1f1401787ce8003 0x229c0538a54807b 0x74168874307aa 0x8c01884f70032)))) (q (q (q (w 0x1c6a000c01b0002 0xccc3cb4023808e 0x257433281650192 0x400c8833001e) (w 0x1cca021c01b003a 0x25545ed807106f6 0x140c4ae81b1074e 0xb12022c32d04b2)) (q (w 0x1c845dc8621084a 0xa041ef84f5008a 0xb1c03b867f0c06 0x17744ae84850932) (w 0x6c17380430062 0x1eba018c0010032 0xd741ea89f10192 0x66434b81650666))) (q (q (w 0x400e80191066 0x1f4a000c01b0062 0x7600780198dc2 0xdf2018c14f023d) (w 0x27140448b81065e 0x4403b80f70106 0xb9c61e88011136 0x1dcc13d8279114a)) (q (w 0x30f44d8809104fa 0x212c01882e7028a 0x1a5c08f8a751156 0x18dc34386730332) (w 0x10e00d86e10c22 0x19cc00881f50ee5 0xe840cf40458c22 0x304c4d381dd01c6))))) (q (q (q (q (w 0x184434383c51332 0x13fc4da812b008a 0x29d4455884b0062 0x10c00d86e1023e) (w 0x1a340e3404582de 0xea43b9832d04ee 0x114023c3c502ca 0x10c00086e1023e)) (q (w 0x212c0cc86970122 0xa7c0fe40438dc2 0xcb42bb83ed14aa 0x1dca022c6070c06) (w 0xc40a2827d12da 0x47c45586110ce6 0x146000801b0086 0x69420f846702fd))) (q (q (w 0xcb4199812b0f66 0x10c0188165136a 0x1b84455884b0002 0x144023811f0036) (w 0xc6000811f0dc2 0x1ef2021c2a3066d 0x11e4ae883d001a 0xb9c28181310051)) (q (w 0x11e02380310036 0xbac123827b0085 0x184434381650752 0x88413c88fe8087) (w 0x10c19a817480a3 0x165445c81650752 0x20fc3ee85ef0002 0x1443a586f303ce)))) (q (q (q (w 0x210c01886110ce6 0x140c014801b108a 0x14e018801b05ce 0x83421d83710e25) (w 0x36406080db0b16 0xea202bc5490a5e 0x14c038c8ed017a 0xc4000883d008e)) (q (w 0xdc00b8884808f 0x266404c81bd03c6 0xb443a186110d0e 0x1d2c4ce82ab0212) (w 0x57c2ca801b18f2 0x11c01880010bde 0xb9c281802912ba 0x1da00bc0310036))) (q (q (w 0x31e40a483a9007e 0x57c173801712ba 0xc400080470bde 0x266c1b683c8802f) (w 0xe5443a89bb00d2 0x2e1c2ec825705e6 0x1eac197825f04c6 0x79c0f280e30ed6)) (q (w 0x23bc0b283a9037a 0x57c4cc8c13078a 0x23ec33981990d2e 0xaac08486110d0e) (w 0x400b874b133a 0xa400d8031008e 0xc400d82e70a06 0x1c402288848053)))))) (q (q (q (q (q (w 0xa402b84ff0bba 0x11c1688743002e 0xc4000801b05ce 0x9dc04d8062802f) (w 0x40b283a9065a 0x1782000c031002e 0x1b2430886870046 0x305c3ba40178216)) (q (w 0x8e22384d08037 0x172a014c00f0605 0x1eea018c1cb0392 0xac413403f8476) (w 0x8ec023c0010f76 0x54006803a80a7 0x43dd8827001e 0x14e029823b00c7))) (q (q (w 0x11e02380210101 0x18c010803d0051 0xe2014c053008e 0x29a2023c34f0002) (w 0x19bc014834f0002 0x2a62014c0010052 0x440f80538126 0x1a6014823b00c7)) (q (w 0xfa038c0630051 0xf54034403f8002 0x1c4007865300e7 0xd6c2cb897c801f) (w 0x3c039834f0c22 0x3e014806900e2 0x6e345808b0035 0x54413802b0075)))) (q (q (q (w 0x126400ac0010042 0x5400e4029803a 0xae11d8063002b 0xee00e84850029) (w 0x1a2c10c8597024d 0x42c31a808b0036 0x7408586350692 0x5401580290037)) (q (w 0x1f3200ac03b00ea 0x3c2ca80c7006e 0x1f1c3da87bd0bde 0x141416887430f96) (w 0xa600a801d007e 0x3c015c2590729 0x5600a8029003a 0xa6000823b0071))) (q (q (w 0x40068021104d 0x74242800d802a 0x8400d80748043 0x3400e80290932) (w 0x16b438680928037 0x40668555036a 0x30c24c81d70a92 0x74007848f0776)) (q (w 0x170c01682f68043 0x16b4631820b00be 0x84052870d00da 0x75c235848515f6) (w 0x1524006801b091e 0x360078015003a 0x3c1ca8c0104a9 0x36006801d002a))))) (q (q (q (q (w 0x10ec249836d1481 0x6e4ae800c802b 0x28da00ec0470019 0x8641a875d0812) (w 0x340a8872701a9 0x20c1fc4029803a 0x11b403e8431094e 0x4403a838106fe)) (q (w 0x1acc36484d70042 0x6643a6810b0dba 0x20d441487d9104a 0x340148001104e) (w 0x440f8a990036 0x440f882d00a6 0xff2008c00d069e 0x2e24476802107f6))) (q (q (w 0x7400783a7155a 0x207c54c80110002 0x341a78001104e 0xd3c000881f00a6) (w 0x740908011801a 0x1774022400f801e 0x3c417874d13ba 0x74008800d12ba)) (q (w 0x341a78001103e 0x2006c3090003 0x1d24000400f8676 0x6e0b480008023) (w 0x200ec3230001 0xcfc00040218656 0xb61a380008053 0x201bcb7b0001)))) (q (q (q (w 0xc9c000403b8696 0x1161948000807f 0x2023c31b0001 0xcf40004053863a) (w 0x18e590800080bf 0x2034c2050001 0x2634000406d94ba 0x1ce006833680e3)) (q (w 0x203ac1530001 0x228c0004079863e 0x1f6464800080f7 0x2041c2c10001) (w 0x9c000408794e6 0x9e00682b08003 0xad2024c00d0091 0x340214089801a))) (q (q (w 0x2e44b485be801b 0x12e2021c0f3016e 0x1f4a046c4bb0b82 0x23e3e787cb0202) (w 0x24601484d30f65 0x1f4a04cc0ed01c9 0x2394350409b89b6 0x2763a5863105d6)) (q (w 0x1263a980490325 0xda052c29f0041 0x244402440a787aa 0x1f3c3fc810b0c6a) (w 0x29c01b88a11062 0xcd407f40ad8abe 0x59413d804301f2 0x37c00683a901ba))))))) (q (q (q (q (q (q (w 0x229c168824f0e4a 0x20c445088eb015a 0x29c3fc88930f9e 0x14c304400d806e) (w 0x3428289c70b02 0xdc3708c3c815b 0x2de04584e0815f 0x9ec187850b01fd)) (q (w 0x1cdc024804301f2 0x267408586350ea6 0x6fc3a5863109ba 0x2e613083a88093) (w 0x9aa024c0b70092 0x2e1c07c80ff010a 0x136c10082ef055a 0x229444f86e505d6))) (q (q (w 0x137402487f1111a 0x1d3449f815f015e 0x2be01b874b0c62 0x66434b82d50cd5) (w 0x2ee12f88ca816f 0x175433c80270b75 0x10c00f80ff0006 0x66434b82610ea6)) (q (w 0x8a43ec874b133a 0x147c29f8523105e 0x25a430888290176 0xea4416874d11e2) (w 0x20b441a882f016e 0x292013c037015e 0x2dc175832d043a 0x1eec3e6816503ce)))) (q (q (q (w 0x1d2c31880270f96 0x9e01b800d015a 0xddc2c08b2b0795 0x2be0f38048814b) (w 0xfdc07e81770f19 0x1b42057c0af13b2 0xe440f483d1040e 0x1d3449f826b0cd6)) (q (w 0xba41c28134816f 0x9e405b825f049e 0xea405a806704f6 0x20bc1c189d90116) (w 0x2bc3ec882d12d2 0x1d3447885ef0b2a 0x2bc0af8c78815f 0xdc01385ef014a))) (q (q (w 0xda006c00d0a0a 0x41c01040278116 0x852052c48b0672 0x3401b800f08e6) (w 0x2de0f389d2815f 0x2ee3a6893f04cd 0x2be0578ad50019 0xbd205ec0f30519)) (q (w 0x1d4c110822903be 0x1d3449f80bb04d2 0x2f404240c18116 0xb2c060408584c6) (w 0xd6205ec88d0fe2 0x64c150812f00e6 0x9ec13c80850ea6 0x227c05e8b871702))))) (q (q (q (q (w 0xb2c3f8888d0f96 0x1a5c0858635001a 0x2bc3a586310332 0x10ac0104073806e) (w 0x1d2c31880b7043a 0x3fa007c00f03ce 0xbbc06f82ad003e 0x1f1c3e6824f05d6)) (q (w 0x3c13d80490f6a 0x34165807303ce 0xdc057874b0c62 0x8840218274801f) (w 0x2ec13487530452 0x1d2c4ce874d127e 0x20b441482cb0d0a 0x148a024c82f0f76))) (q (q (w 0x19c0948275003e 0x18d43a981930086 0x26743a688f10216 0x37c29140438e96) (w 0x2e1c021826304c2 0x25a4417804904f2 0x1f64414882d0f76 0x2bc3a688f1001e)) (q (w 0x3600682cb006e 0xda007c3830f75 0x1f3a021c12b0706 0x66434b8b470842) (w 0x19e06f824e8093 0x4a2039c1e70172 0xbac17782ad003e 0x13740398269170e)))) (q (q (q (w 0x8a430886870ce6 0x1f340f3824f00ce 0x10c3e587b50f8e 0x3c0568037001a) (w 0x3601b800d0256 0x9fc26e8893170d 0x9ac13482290252 0x1d4c07c80f30d0e)) (q (w 0xdc3088673026e 0xdec0208156801f 0x18e44c1401f806e 0x7c2998537091a) (w 0x2d1c09e879109ce 0x1a5c00781dd078a 0x3b408586b50332 0x184447d81930256))) (q (q (w 0xdc3a980fd00ee 0x292007c037009a 0x1594025899f0596 0xcb430485770ac6) (w 0x97c29783590a9a 0x9e4095815f03ba 0x2fa00fc03704f6 0xda438786bb01a2)) (q (w 0xc4cf850f06ce 0x137411480ff0542 0x9e413d801f04d6 0x13fc00785950752) (w 0x267434381990d2e 0x3cc16887430e96 0xdc339813701f2 0x3f430888fb0326)))))) (q (q (q (q (q (w 0x19444240038ea6 0xf1413b876d0306 0xdc3c7835d1156 0x3b400181990d2e) (w 0x13fc01b80570ea6 0xe0068027001e 0x3600180a70f9d 0x3e0af86e118f1)) (q (w 0xe01c800d0006 0xdc181800d80c2 0x21e450c838a803f 0x224c3c8813d06ca) (w 0x1dc13f827d0256 0x3f41d48383026e 0x18443a9867301da 0x3400f8003006e))) (q (q (w 0xe401b801f0116 0x364ec80368007 0x1d7200fc56b0041 0x50404a4027878a) (w 0xb40014039816a 0x18c0e540038076 0xeb45f940418106 0x17c03d8559093e)) (q (w 0x1812021c5dd0c0e 0x8c0218029003e 0xdc0188011012e 0x177417089b30066) (w 0x11c30340118006 0x440058a810c42 0x177417080410066 0x21c0db400b8006)))) (q (q (q (w 0x2e00580030bba 0xf450989f10ee1 0x572008c003006e 0x6c34b86dd168e) (w 0x1d40c881cb0c8e 0xf4005812b019e 0x19fc00882e1006e 0x82005c0030066)) (q (w 0x15a42b584c10b8e 0x1d8a00dc5dd0c0a 0x1ec0378559074a 0xd400d805f0052) (w 0x140018a1908ba 0x138c5b5877c800b 0xdc01e808b12fe 0x188414f80770cfe))) (q (q (w 0xc4d980330006 0x2a0405580048037 0x4400580070036 0x26cc17080330cfe) (w 0x160018037007a 0xcc00288f307dd 0x17740a58003005a 0xe2405840058006)) (q (w 0x85400180370a02 0x18242f1858706f2 0x1e00180370c0e 0x1404054807d022d) (w 0x1414b80068017 0x1c1908214800f 0x1e0018005006e 0x23ec13886850329))))) (q (q (q (q (w 0x7741bd84710d96 0x140402a818b0162 0x4603b8003006e 0x20c400dc8eb0335) (w 0x21b43e7801f9222 0x2d143654021893a 0x7dc153837b08e2 0x44038824d0012)) (q (w 0x19fc010850100aa 0xc01b800700ee 0x8cc5d94007800a 0x14c3148b2b0ae6) (w 0x273c3048bdb0bc6 0x4c1e18ad502be 0x2a004c0030b02 0x2e00180090642))) (q (q (w 0x4636d86470221 0x1c005867f0032 0x172003c005006e 0x202c461400b8006) (w 0xe7c29887f70ba2 0x233c34b86470016 0x39c01b8b470d32 0x1822009c005000e)) (q (w 0x160403f83c300f6 0xc25080130002 0x1dc2009c007000a 0x8e13f80218116) (w 0x2ac43e9401f803e 0x86c00f87cf0f96 0x2c00980770cfe 0xb40028037000e)))) (q (q (q (w 0x7442a78264800b 0x31aa003c04f01de 0x11244c284bb008a 0x1e7409988248027) (w 0xa6049805b003f 0x200fc093003d 0xc6001803707aa 0xcb430385e30fc5)) (q (w 0xc6001803102ca 0xc4019c67f0019 0x8c61d89408063 0x27416680fe806b) (w 0x1de4100816509c2 0x3e43c4878d0f1e 0x57c00680f301da 0x140c03880350002))) (q (q (w 0x22c00180050062 0x2643a94005806e 0x1df4413805b104a 0xdc001808b000a) (w 0x3c3e740058066 0x1601b800507aa 0xdc014811d0019 0x3e01980050006)) (q (w 0x1f4c20a84f3041d 0xc1ea87cf0056 0x5c3e94029806e 0x1f043e540178056) (w 0x1dc1ea87cf002e 0x1ddc01b80030052 0xb4002800f0f76 0x27c3e940058076)))))))) (q (q (q (q (q (w 0x12007c5810f8a 0x96c0038017891a 0xc280802d006e 0x1ac0018058800f) (w 0x5ea003c003000e 0x6a014c0050006 0x6e01b87cf1222 0xc2248a8b0715)) (q (w 0x3f4011402b800a 0x1f12018c077006e 0x1dc00d8031011e 0xae01480070056) (w 0x9fc2b685a500ed 0x20d4418882d0d0a 0xdc015882700b6 0xae01480070006))) (q (q (w 0x14f408684810025 0xc224810300da 0x108c2fa4013800a 0x2294065873d0042) (w 0x233c04581c109aa 0x8607e86db0c96 0x1b14010838108e1 0x3f401b86db0c96)) (q (w 0xac009859500ee 0x23da010c0070052 0xdc07e80211286 0x1c015801300ee) (w 0x1e014802b001e 0x9dc13e81e10eb9 0x160440d83a9006e 0xb401580070006)))) (q (q (q (w 0x3f4011801a800f 0xaec03b4013806e 0x1f3c00088310037 0xb405380370006) (w 0x160400187d08043 0xa600180a08047 0x10b2008c0fd0021 0x1a1460583830956)) (q (w 0x444138825105a 0xa401b800900ee 0x3c01080070046 0x32003c0210046) (w 0x5c004c07701fa 0x1e0168006801f 0x1c008c4990009 0x1fc051898a802f))) (q (q (w 0x60c00180370b02 0x1692010c00b000a 0x20b43ae88310816 0x2cc5098013106a) (w 0x1dc034800b0042 0xc01b81830942 0x5c00380050232 0x4e24380048017)) (q (w 0xdc00f80070012 0x26a003c0070016 0x2e3ab827d0022 0xb401b80070091) (w 0x140018014800f 0x3f44c280768023 0x20c4001802e802b 0x3c4138011006e))))) (q (q (q (q (w 0x2040af8394801f 0x400d400f801e 0x6001803707aa 0x209c41a856d146d) (w 0x1f8a000c00f0002 0xc01f80470fc2 0x208c03c87e28023 0x6c00184490022)) (q (w 0x1f8a008c001006e 0x1204370887d0122 0x3c1b08003000a 0xdc00d80010022) (w 0x40078a068003 0x5400e808c8003 0x22c4bf401181c6 0xc1cc829f006e))) (q (q (w 0x112400880070a06 0x140c001839910ba 0x260048001000e 0x1a142168acd0705) (w 0x1dc000882d006e 0x26004800300b6 0x226c400836510f9 0x80404440118dc2)) (q (w 0x220402882eb06b2 0x1fa444288831286 0x3cc0af801110fe 0x66434b800d042a) (w 0x1d3449f874b0c62 0x140c0018071006e 0x240078001000e 0xed401280388007)))) (q (q (w 0x1f6434281930ea6 0x20bc3a686b31052 0x18d401b882d104a 0x1c00188270216) (w 0x3c00c80090002 0x6c0098001805a 0x60c01b8027006e 0x60c0058001000a)) (w 0xb40008005006e 0x76 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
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
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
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
  intro h16 h28 h32 h39 h55 h59 h61 h95 h96 h97 h108 h110 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u44 := (R u108 Z2223 108)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4013,(R u1 Z9 1),(R u1 Z9 1)⟩,Z970,(R u39 Z2016 39),(R u126 Z3221 126)⟩,⟨⟨(R u39 Z315 39),Z4134,(R u39 Z315 39),(R u39 Z315 39)⟩,Z1192,(R u108 Z2253 108),Z3575⟩,⟨Z541,Z1430,Z2525,Z3800⟩,⟨(R Z721 u110 110),(R u39 Z1763 39),(R u126 Z2781 126),Z3926⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4036,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1027,(R Z2059 u103 103),Z3318⟩,⟨⟨Z382,Z4154,Z382,Z382⟩,Z1236,(R u108 Z2273 108),Z3620⟩,⟨(R u108 Z595 108),Z1478,(R (R Z2619 u55 55) u59 59),Z3832⟩,⟨Z804,(R u98 Z1828 98),(R Z2881 u55 55),Z3947⟩⟩,⟨⟨⟨Z194,Z4058,Z194,Z194⟩,(R u18 Z1077 18),Z2094,Z3437⟩,⟨(R u65 Z437 65),Z1280,(R (R Z2328 u111 111) u125 125),Z3716⟩,⟨Z633,(R u126 Z1545 126),Z2664,Z3868⟩,⟨(R u18 (R u1 Z838 1) 18),Z1887,Z2946,Z3970⟩⟩,⟨⟨⟨Z275,Z4116,Z275,Z275⟩,Z1132,(R u108 (R u98 Z2145 98) 108),Z3505⟩,⟨(R Z509 u66 66),(R u82 Z1331 82),(R u63 (R u39 Z2399 39) 63),Z3761⟩,⟨Z658,(R u34 (R u1 Z1666 1) 34),(R (R Z2721 u55 55) u61 61),Z3904⟩,⟨Z924,(R u98 Z1944 98),Z2995,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4020,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z983 18),(R u39 Z2020 39),(R (R u126 (R (R Z3227 u110 110) u125 125) 126) u128 128)⟩,⟨⟨(R u39 Z319 39),Z4138,(R u39 Z319 39),(R u39 Z319 39)⟩,(R u32 Z1202 32),(R u108 Z2257 108),Z3589⟩,⟨Z545,Z1447,(R u34 (R u18 Z2551 18) 34),Z3806⟩,⟨Z735,Z1780,(R u126 Z2788 126),Z3932⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4042,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1039,Z2067,Z3324⟩,⟨⟨Z402,Z4159,Z402,Z402⟩,Z1247,Z2283,Z3641⟩,⟨Z612,(R u95 Z1487 95),Z2630,Z3840⟩,⟨Z810,(R u98 Z1838 98),Z2901,Z3953⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4062,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1089 18),Z2102,Z3462⟩,⟨(R u65 Z446 65),Z1287,Z2336,Z3722⟩,⟨Z643,(R u127 (R u95 Z1594 95) 127),Z2678,Z3882⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z1901 u97 97) u103 103),(R (R Z2959 u123 123) u125 125),Z3974⟩⟩,⟨⟨⟨Z289,Z4120,Z289,Z289⟩,(R (R Z1154 u31 31) u55 55),Z2170,Z3536⟩,⟨Z516,(R (R Z1362 u28 28) u31 31),Z2449,Z3765⟩,⟨Z664,(R u34 Z1726 34),Z2732,Z3910⟩,⟨Z936,(R u39 Z1965 39),(R u126 Z3004 126),Z3999⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4026,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1000 82),Z2051,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z332,Z4143,Z332,Z332⟩,Z1214,(R u108 Z2262 108),Z3596⟩,⟨Z554,Z1464,(R u98 (R u82 Z2577 82) 98),Z3813⟩,⟨(R (R Z747 u16 16) u31 31),(R (R Z1794 u97 97) u103 103),(R u126 Z2799 126),Z3936⟩⟩,⟨⟨⟨Z172,Z4046,Z172,Z172⟩,Z1048,Z2077,Z3333⟩,⟨⟨Z406,Z4165,Z406,Z406⟩,Z1256,(R Z2299 u61 61),Z3682⟩,⟨Z621,(R u32 Z1502 32),(R Z2643 u119 119),Z3849⟩,⟨Z818,Z1852,(R (R Z2909 u119 119) u128 128),Z3958⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4085,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1109 82),(R Z2112 u97 97),Z3467⟩,⟨(R u65 Z452 65),(R u18 Z1305 18),(R u39 Z2384 39),Z3737⟩,⟨Z648,(R u127 (R u95 Z1599 95) 127),Z2682,Z3886⟩,⟨(R u82 Z906 82),(R u34 Z1911 34),Z2965,Z3978⟩⟩,⟨⟨⟨Z300,Z4125,Z300,Z300⟩,(R u95 Z1166 95),(R (R Z2195 u44 44) u59 59),Z3542⟩,⟨Z522,(R (R Z1367 u31 31) u59 59),(R (R Z2460 u16 16) u44 44),Z3786⟩,⟨Z690,(R u98 Z1737 98),(R (R Z2748 u119 119) u125 125),Z3915⟩,⟨Z941,(R (R u39 Z1979 39) u55 55),(R (R Z3092 u44 44) u59 59),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4030,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1012 82),Z2055,(R u63 Z3272 63)⟩,⟨⟨Z353,Z4148,Z353,Z353⟩,Z1227,(R u108 Z2268 108),Z3616⟩,⟨Z565,(R (R Z1473 u31 31) u61 61),Z2594,Z3826⟩,⟨(R u95 Z753 95),(R u34 Z1802 34),Z2872,Z3941⟩⟩,⟨⟨⟨Z184,Z4054,Z184,Z184⟩,Z1065,Z2088,Z3341⟩,⟨(R u1 Z421 1),Z1268,(R (R (R Z2323 u110 110) u111 111) u125 125),Z3697⟩,⟨Z628,Z1532,Z2652,Z3861⟩,⟨(R Z828 u96 96),(R u39 Z1868 39),(R (R Z2933 u59 59) u61 61),Z3963⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4097,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1120 82),(R u34 Z2122 34),Z3495⟩,⟨Z491,(R u82 Z1319 82),(R u63 Z2392 63),Z3749⟩,⟨Z653,(R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32),Z2696,Z3898⟩,⟨(R u82 Z914 82),(R u98 Z1932 98),(R Z2990 u62 62),Z3983⟩⟩,⟨⟨⟨Z308,Z4129,Z308,Z308⟩,(R u32 Z1184 32),Z2211,Z3559⟩,⟨Z529,Z1423,Z2499,Z3792⟩,⟨Z705,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2756,Z3921⟩,⟨Z961,(R (R u39 Z1984 39) u55 55),(R (R Z3097 u28 28) u44 44),Z4009⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4014,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z971 18),(R u39 Z2017 39),(R (R u126 (R (R Z3224 u110 110) u125 125) 126) u128 128)⟩,⟨⟨(R u39 Z316 39),Z4135,(R u39 Z316 39),(R u39 Z316 39)⟩,(R u32 Z1197 32),(R u108 Z2254 108),Z3577⟩,⟨Z542,Z1440,(R Z2537 u97 97),Z3801⟩,⟨(R Z722 u110 110),(R u39 Z1764 39),Z2782,Z3929⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4039,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1032,(R Z2060 u103 103),Z3319⟩,⟨⟨Z383,Z4155,Z383,Z383⟩,Z1239,(R u108 Z2275 108),Z3632⟩,⟨(R u108 Z598 108),Z1479,(R (R Z2620 u55 55) u59 59),Z3833⟩,⟨Z805,(R u98 Z1829 98),(R Z2883 u55 55),Z3950⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4059,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1081 18),Z2096,Z3445⟩,⟨(R u65 Z440 65),Z1282,Z2330,Z3718⟩,⟨Z634,(R u126 Z1546 126),Z2665,Z3875⟩,⟨(R u18 (R u1 Z840 1) 18),Z1888,Z2947,Z3971⟩⟩,⟨⟨⟨Z277,Z4117,Z277,Z277⟩,Z1135,(R u98 Z2151 98),Z3517⟩,⟨Z512,(R u82 Z1332 82),(R u63 Z2401 63),Z3762⟩,⟨Z659,(R u34 (R u1 Z1668 1) 34),(R (R Z2722 u55 55) u61 61),Z3907⟩,⟨Z926,(R u98 Z1950 98),(R u126 Z2997 126),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4023,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z997 82),(R u39 Z2021 39),(R u126 (R (R Z3228 u110 110) u125 125) 126)⟩,⟨⟨(R u39 Z320 39),Z4139,(R u39 Z320 39),(R u39 Z320 39)⟩,Z1205,(R u108 Z2258 108),Z3591⟩,⟨Z546,Z1452,(R u34 (R u18 Z2557 18) 34),Z3808⟩,⟨Z737,Z1781,(R u126 Z2793 126),Z3933⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4043,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1043,Z2070,Z3325⟩,⟨⟨Z403,Z4160,Z403,Z403⟩,Z1248,Z2285,Z3644⟩,⟨Z618,(R Z1498 u125 125),Z2636,Z3841⟩,⟨Z812,(R u108 (R u98 Z1839 98) 108),Z2904,Z3955⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4063,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1103 82),Z2103,Z3463⟩,⟨(R u65 Z447 65),Z1288,Z2342,Z3724⟩,⟨Z645,(R u127 (R u95 Z1595 95) 127),Z2679,Z3883⟩,⟨(R u82 (R u65 Z866 65) 82),Z1905,(R (R Z2960 u123 123) u125 125),Z3975⟩⟩,⟨⟨⟨Z293,Z4121,Z293,Z293⟩,(R (R Z1155 u31 31) u55 55),Z2185,Z3538⟩,⟨Z517,(R (R (R Z1363 u28 28) u31 31) u59 59),(R Z2456 u44 44),Z3773⟩,⟨Z665,(R u34 (R Z1729 u2 2) 34),Z2733,Z3912⟩,⟨Z937,(R u39 Z1969 39),(R u126 Z3010 126),Z4000⟩⟩⟩,⟨⟨⟨⟨Z88,Z4027,Z88,Z88⟩,(R u82 Z1007 82),Z2052,(R u63 Z3269 63)⟩,⟨⟨Z334,Z4145,Z334,Z334⟩,Z1215,(R u108 Z2265 108),Z3602⟩,⟨Z556,(R (R Z1469 u31 31) u61 61),(R u98 (R u82 Z2583 82) 98),Z3816⟩,⟨(R (R Z748 u16 16) u31 31),(R (R Z1795 u97 97) u103 103),Z2802,Z3937⟩⟩,⟨⟨⟨Z173,Z4047,Z173,Z173⟩,Z1053,Z2080,Z3335⟩,⟨(R u1 Z411 1),Z1259,(R Z2300 u61 61),Z3684⟩,⟨Z622,(R u32 Z1503 32),(R (R Z2645 u119 119) u123 123),Z3854⟩,⟨Z821,(R u39 Z1854 39),(R (R Z2910 u119 119) u128 128),Z3959⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4091,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1113 82),(R Z2114 u97 97),Z3488⟩,⟨Z455,(R u18 Z1306 18),(R u63 Z2385 63),Z3738⟩,⟨Z650,(R (R u95 Z1600 95) u96 96),Z2690,Z3895⟩,⟨(R u82 Z909 82),(R u34 Z1916 34),Z2968,Z3979⟩⟩,⟨⟨⟨Z302,Z4126,Z302,Z302⟩,(R u95 Z1169 95),(R Z2196 u59 59),Z3543⟩,⟨Z524,(R u95 Z1368 95),(R u108 Z2479 108),Z3787⟩,⟨(R Z697 u16 16),(R u98 Z1739 98),(R (R Z2750 u119 119) u125 125),Z3916⟩,⟨Z950,(R u39 Z1980 39),(R (R Z3093 u28 28) u59 59),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4031,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1021,Z2056,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨Z359,Z4149,Z359,Z359⟩,(R Z1229 u96 96),(R u108 Z2269 108),Z3617⟩,⟨(R (R Z586 u16 16) u28 28),(R u95 Z1474 95),Z2610,Z3829⟩,⟨(R u95 Z762 95),(R u34 Z1811 34),Z2875,Z3943⟩⟩,⟨⟨⟨Z185,Z4055,Z185,Z185⟩,Z1070,Z2089,Z3372⟩,⟨(R u1 Z423 1),Z1271,(R (R Z2324 u110 110) u111 111),Z3703⟩,⟨Z630,(R u126 Z1533 126),Z2653,Z3863⟩,⟨Z830,Z1872,(R (R Z2934 u59 59) u61 61),Z3964⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4099,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1121 82),(R u34 Z2125 34),Z3496⟩,⟨Z492,(R u82 Z1323 82),(R u63 Z2394 63),Z3756⟩,⟨Z654,(R u32 (R (R Z1630 u16 16) u31 31) 32),Z2697,Z3900⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1937 98),(R Z2991 u62 62),Z3984⟩⟩,⟨⟨⟨(R u39 Z309 39),Z4130,(R u39 Z309 39),(R u39 Z309 39)⟩,(R u32 Z1187 32),(R (R Z2222 u111 111) u123 123),Z3560⟩,⟨Z530,Z1424,Z2511,Z3793⟩,⟨Z718,Z1746,Z2757,Z3922⟩,⟨Z962,Z2011,(R u108 Z3111 108),Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4017,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z974 18),(R u39 Z2018 39),(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨⟨Z317,Z4136,Z317,Z317⟩,(R u32 Z1199 32),(R u108 Z2255 108),Z3578⟩,⟨Z543,(R Z1442 u96 96),(R Z2538 u97 97),Z3803⟩,⟨(R Z723 u110 110),(R u39 Z1765 39),Z2783,Z3930⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4040,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1037,Z2064,Z3321⟩,⟨⟨Z400,Z4156,Z400,Z400⟩,Z1242,Z2276,Z3635⟩,⟨(R u108 Z600 108),(R u95 Z1484 95),Z2623,Z3835⟩,⟨Z807,(R u108 (R u98 Z1836 98) 108),(R Z2884 u55 55),Z3951⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4060,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1083 18),Z2097,Z3456⟩,⟨(R u65 Z441 65),Z1283,Z2331,Z3719⟩,⟨Z637,(R Z1547 u96 96),Z2670,Z3880⟩,⟨(R u82 (R u65 Z859 65) 82),Z1898,Z2948,Z3972⟩⟩,⟨⟨⟨Z287,Z4118,Z287,Z287⟩,(R (R Z1151 u31 31) u55 55),(R u108 (R u98 Z2157 98) 108),Z3521⟩,⟨Z513,(R u82 Z1334 82),(R u63 (R u39 Z2402 39) 63),Z3763⟩,⟨Z660,(R u34 (R u1 Z1669 1) 34),(R (R Z2724 u55 55) u61 61),Z3908⟩,⟨Z934,(R Z1955 u110 110),(R u126 Z2998 126),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4024,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z998 82),Z2028,(R (R u126 (R Z3229 u110 110) 126) u128 128)⟩,⟨⟨Z328,Z4141,Z328,Z328⟩,Z1211,(R u108 Z2259 108),Z3593⟩,⟨Z547,Z1453,(R u34 (R u18 Z2560 18) 34),Z3809⟩,⟨Z739,Z1782,(R u126 Z2794 126),Z3934⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4044,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1044,Z2074,Z3327⟩,⟨⟨Z404,Z4162,Z404,Z404⟩,Z1251,Z2289,Z3668⟩,⟨Z619,Z1500,(R (R Z2641 u119 119) u123 123),Z3845⟩,⟨Z814,(R u108 (R u98 Z1840 98) 108),(R (R Z2906 u119 119) u128 128),Z3956⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4081,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1107 82),Z2106,Z3464⟩,⟨(R u65 Z449 65),(R u18 Z1293 18),Z2344,Z3733⟩,⟨Z646,(R u127 (R u95 Z1597 95) 127),Z2680,Z3884⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1906 34),(R (R Z2961 u123 123) u125 125),Z3976⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4122,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u95 Z1157 95),(R (R Z2191 u44 44) u59 59),Z3539⟩,⟨Z518,(R (R (R Z1364 u28 28) u31 31) u59 59),(R (R Z2458 u16 16) u44 44),Z3774⟩,⟨Z670,(R u98 Z1735 98),Z2736,Z3913⟩,⟨Z938,(R u39 Z1973 39),Z3015,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4028,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1009 82),Z2053,(R u63 Z3270 63)⟩,⟨⟨(R Z349 u103 103),Z4146,(R Z349 u103 103),(R Z349 u103 103)⟩,Z1218,(R u108 Z2266 108),Z3613⟩,⟨Z558,(R (R Z1470 u31 31) u61 61),(R u98 (R u82 Z2586 82) 98),Z3817⟩,⟨(R (R Z749 u16 16) u31 31),Z1799,Z2859,Z3938⟩⟩,⟨⟨⟨Z174,Z4048,Z174,Z174⟩,Z1058,Z2083,Z3337⟩,⟨(R u1 Z417 1),Z1260,(R Z2302 u61 61),Z3686⟩,⟨Z624,(R u32 Z1512 32),(R (R Z2646 u119 119) u123 123),Z3858⟩,⟨(R Z824 u96 96),(R u39 Z1866 39),(R Z2911 u128 128),Z3961⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4093,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1115 82),(R Z2115 u97 97),Z3489⟩,⟨Z478,(R u18 Z1308 18),(R u63 Z2388 63),Z3739⟩,⟨Z651,(R u32 (R (R (R Z1627 u16 16) u28 28) u31 31) 32),Z2691,Z3896⟩,⟨(R u82 Z910 82),(R u34 Z1917 34),Z2969,Z3981⟩⟩,⟨⟨⟨(R u39 Z304 39),Z4127,(R u39 Z304 39),(R u39 Z304 39)⟩,(R Z1178 u119 119),(R u108 Z2198 108),Z3546⟩,⟨Z525,(R u95 Z1378 95),(R (R (R Z2485 u110 110) u111 111) u128 128),Z3789⟩,⟨Z702,(R u98 Z1740 98),(R (R Z2752 u119 119) u125 125),Z3918⟩,⟨Z952,(R (R u39 Z1982 39) u55 55),(R (R (R Z3094 u28 28) u44 44) u59 59),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4032,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1023,Z2057,(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨Z363,Z4150,Z363,Z363⟩,(R Z1230 u96 96),(R u108 Z2270 108),Z3618⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u95 Z1475 95),(R (R Z2615 u55 55) u59 59),Z3830⟩,⟨(R u95 Z767 95),(R u98 Z1826 98),Z2878,Z3944⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4056,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1074,Z2091,Z3432⟩,⟨(R u1 Z424 1),Z1274,(R (R (R Z2325 u110 110) u111 111) u125 125),Z3704⟩,⟨Z631,(R u126 Z1535 126),Z2654,Z3864⟩,⟨(R u18 (R u1 Z833 1) 18),Z1877,(R (R Z2935 u59 59) u61 61),Z3965⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4114,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1129,(R u34 Z2134 34),Z3498⟩,⟨Z497,(R u82 Z1325 82),(R u63 (R u39 Z2396 39) 63),Z3758⟩,⟨Z656,(R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32),Z2699,Z3901⟩,⟨Z917,(R u98 Z1938 98),(R u126 Z2992 126),Z3985⟩⟩,⟨⟨⟨(R u39 Z310 39),Z4131,(R u39 Z310 39),(R u39 Z310 39)⟩,(R u32 Z1190 32),(R u108 Z2250 108),Z3572⟩,⟨Z531,Z1428,Z2512,Z3794⟩,⟨(R Z719 u110 110),(R u39 Z1751 39),(R Z2778 u62 62),Z3923⟩,⟨Z963,(R u39 Z2013 39),(R u108 Z3113 108),Z4011⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4018,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z982 18),(R u39 Z2019 39),(R (R u126 (R (R Z3226 u110 110) u125 125) 126) u128 128)⟩,⟨⟨(R u39 Z318 39),Z4137,(R u39 Z318 39),(R u39 Z318 39)⟩,(R u32 Z1200 32),(R u108 Z2256 108),Z3579⟩,⟨Z544,(R Z1446 u96 96),(R Z2539 u97 97),Z3805⟩,⟨Z724,Z1770,(R u126 Z2787 126),Z3931⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4041,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1038,Z2065,Z3323⟩,⟨⟨Z401,Z4158,Z401,Z401⟩,Z1245,Z2281,Z3639⟩,⟨(R u108 Z606 108),(R u95 Z1485 95),Z2624,Z3837⟩,⟨Z808,(R u98 Z1837 98),Z2897,Z3952⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4061,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1087 18),Z2100,Z3460⟩,⟨(R u65 Z443 65),Z1286,Z2333,Z3721⟩,⟨Z638,(R u127 (R u95 Z1592 95) 127),Z2673,Z3881⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z1900 u97 97) u103 103),Z2958,Z3973⟩⟩,⟨⟨⟨Z288,Z4119,Z288,Z288⟩,(R (R Z1153 u31 31) u55 55),(R u108 (R u98 Z2158 98) 108),Z3524⟩,⟨Z515,Z1341,Z2435,Z3764⟩,⟨Z663,(R u34 Z1724 34),(R (R Z2726 u55 55) u61 61),Z3909⟩,⟨Z935,(R u39 Z1962 39),(R u126 Z3003 126),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4025,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z999 82),Z2031,(R u63 Z3235 63)⟩,⟨⟨Z331,Z4142,Z331,Z331⟩,Z1212,(R u108 Z2261 108),Z3594⟩,⟨Z551,Z1455,(R u34 (R u18 Z2561 18) 34),Z3810⟩,⟨(R (R Z745 u16 16) u31 31),Z1792,Z2795,Z3935⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4045,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1046,Z2076,Z3328⟩,⟨⟨Z405,Z4163,Z405,Z405⟩,Z1254,(R Z2297 u61 61),Z3680⟩,⟨Z620,(R u32 Z1501 32),(R (R Z2642 u119 119) u123 123),Z3848⟩,⟨Z816,(R u98 Z1841 98),(R (R Z2907 u119 119) u128 128),Z3957⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4083,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1108 82),Z2109,Z3465⟩,⟨(R u65 Z450 65),(R u18 Z1297 18),(R Z2354 u62 62),Z3735⟩,⟨Z647,(R u127 (R u95 Z1598 95) 127),Z2681,Z3885⟩,⟨(R u82 Z901 82),(R u34 Z1910 34),(R (R Z2964 u123 123) u125 125),Z3977⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4124,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u95 Z1160 95),(R (R Z2193 u44 44) u59 59),Z3540⟩,⟨Z519,(R (R (R Z1366 u28 28) u31 31) u59 59),(R Z2459 u16 16),Z3784⟩,⟨Z671,(R u98 Z1736 98),(R (R Z2747 u119 119) u125 125),Z3914⟩,⟨Z940,(R u39 Z1976 39),Z3071,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4029,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1011 82),Z2054,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨(R Z352 u103 103),Z4147,(R Z352 u103 103),(R Z352 u103 103)⟩,Z1224,(R u108 Z2267 108),Z3614⟩,⟨Z559,(R (R Z1471 u31 31) u61 61),(R u98 (R u82 Z2587 82) 98),Z3823⟩,⟨(R Z750 u31 31),(R u34 Z1800 34),Z2871,Z3940⟩⟩,⟨⟨⟨Z175,Z4051,Z175,Z175⟩,Z1059,Z2086,Z3339⟩,⟨(R u1 Z420 1),Z1265,Z2320,Z3688⟩,⟨Z626,(R Z1525 u62 62),Z2647,Z3860⟩,⟨(R Z826 u96 96),(R u39 Z1867 39),Z2912,Z3962⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4095,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1119 82),Z2117,Z3493⟩,⟨Z486,(R u82 Z1316 82),(R u63 (R u39 Z2390 39) 63),Z3745⟩,⟨Z652,(R u32 (R (R Z1628 u28 28) u31 31) 32),Z2692,Z3897⟩,⟨(R u82 Z912 82),(R u34 Z1922 34),Z2975,Z3982⟩⟩,⟨⟨⟨Z305,Z4128,Z305,Z305⟩,Z1182,(R u108 Z2205 108),Z3553⟩,⟨Z528,(R Z1391 u123 123),Z2488,Z3791⟩,⟨Z703,(R u98 Z1742 98),Z2753,Z3919⟩,⟨Z953,(R (R u39 Z1983 39) u55 55),(R (R (R Z3096 u28 28) u44 44) u59 59),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4034,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1025,(R Z2058 u103 103),Z3317⟩,⟨⟨Z372,Z4153,Z372,Z372⟩,Z1235,(R u108 Z2271 108),Z3619⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u95 Z1476 95),(R (R Z2616 u55 55) u59 59),Z3831⟩,⟨(R Z772 u111 111),(R u108 (R u98 Z1827 98) 108),(R Z2880 u55 55),Z3945⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4057,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1076,Z2093,Z3434⟩,⟨(R u1 Z426 1),Z1277,(R (R (R Z2326 u110 110) u111 111) u125 125),Z3706⟩,⟨Z632,(R u126 Z1536 126),Z2656,Z3866⟩,⟨(R u18 (R u1 Z836 1) 18),Z1886,(R (R Z2938 u59 59) u61 61),Z3967⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4115,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1130,(R u34 Z2135 34),Z3500⟩,⟨Z498,(R u82 Z1329 82),(R u63 Z2398 63),Z3760⟩,⟨Z657,(R u34 (R u1 Z1663 1) 34),Z2700,Z3902⟩,⟨Z922,(R u98 Z1943 98),Z2994,Z3986⟩⟩,⟨⟨⟨Z314,Z4133,Z314,Z314⟩,(R u32 Z1191 32),(R u108 Z2252 108),Z3574⟩,⟨Z539,Z1429,Z2513,Z3799⟩,⟨(R Z720 u110 110),(R u39 Z1752 39),(R Z2779 u62 62),Z3924⟩,⟨Z964,(R u39 Z2014 39),(R (R Z3119 u123 123) u128 128),Z4012⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
