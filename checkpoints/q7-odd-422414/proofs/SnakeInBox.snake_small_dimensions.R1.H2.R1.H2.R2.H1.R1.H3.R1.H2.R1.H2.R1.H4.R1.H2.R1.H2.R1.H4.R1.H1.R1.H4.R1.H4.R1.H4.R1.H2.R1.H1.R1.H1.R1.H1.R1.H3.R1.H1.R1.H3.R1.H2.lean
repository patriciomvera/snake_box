import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s1491695 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1558296054712647706) (lf 16107724912) (lf 9518817198302440800262)) (node (lf 1269787) (lf 8855504637150434525356) (lf 1269787) (lf 1269787)) (node (lf 131953073684624) (lf 3359067) (lf 131953073684624) (lf 131953073684624)) (node (lf 50033081294923) (lf 11678277678) (lf 50033081294923) (lf 50033081294923))) (node (node (lf 13745036271623) (lf 139103322218701) (lf 131956428636256) (lf 13745036271623)) (node (lf 120956816359564) (lf 1666395641519816786) (lf 120956816359564) (lf 120956816359564)) (node (lf 100617260679318) (lf 3457387) (lf 100617260679318) (lf 100617260679318)) (node (lf 6510206993) (lf 100067235512366) (lf 6510206993) (lf 6510206993))) (node (node (lf 13892706439) (lf 1876195) (lf 13892706439) (lf 13892706439)) (node (lf 1417379) (lf 9298276040563618513076) (lf 1417379) (lf 1417379)) (node (lf 68723570745373) (lf 3416479) (lf 68723570745373) (lf 68723570745373)) (node (lf 16443416787) (lf 102266795671606) (lf 16443416787) (lf 16443416787))) (node (node (lf 10268893331) (lf 1630362445917274154) (lf 10268893331) (lf 10268893331)) (node (lf 1941677) (lf 16980476124) (lf 1941677) (lf 1941677)) (node (lf 1876169) (lf 100065759117336) (lf 1876169) (lf 1876169)) (node (lf 66526963769431) (lf 119859250413626) (lf 66526963769431) (lf 66526963769431)))) (node (node (node (lf 1597575) (lf 120960977617098) (lf 123159127523406) (lf 1597575)) (node (lf 10537361547) (lf 1974479) (lf 10537361547) (lf 10537361547)) (node (lf 133603213631667) (lf 3318163) (lf 133603213631667) (lf 133603213631667)) (node (lf 129207314768011) (lf 1597603) (lf 129207314768011) (lf 129207314768011))) (node (node (lf 11476787339) (lf 1843297) (lf 15436914790) (lf 11476787339)) (node (lf 1228942) (lf 134156727894226) (lf 1228942) (lf 1228942)) (node (lf 16711606425) (lf 3457393) (lf 16711606425) (lf 16711606425)) (node (lf 50033618231379) (lf 113261375242286) (lf 50033618231379) (lf 50033618231379))) (node (node (lf 10403111059) (lf 1892455) (lf 10403111059) (lf 10403111059)) (node (lf 127005875298439) (lf 206716307144792) (lf 127005875298439) (lf 127005875298439)) (node (lf 614467) (lf 10939924496) (lf 614467) (lf 614467)) (node (lf 16443482325) (lf 119858981978166) (lf 16443482325) (lf 16443482325))) (node (node (lf 12282159251) (lf 130307900334251) (lf 12282159251) (lf 12282159251)) (node (lf 1433771) (lf 3522841) (lf 1433771) (lf 1433771)) (node (lf 1630279) (lf 123155503644696) (lf 1630279) (lf 1630279)) (node (lf 123709622509781) (lf 128655343566906) (lf 123709622509781) (lf 123709622509781)))) (node (node (node (lf 873787397950750854) (lf 1810525) (lf 15369683030) (lf 873787397950750854)) (node (lf 14698111123) (lf 1925295) (lf 14698111123) (lf 14698111123)) (node (lf 8929043885775664726162) (lf 3514795) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14832738507) (lf 15033720928) (lf 14832738507) (lf 14832738507))) (node (node (lf 1171471) (lf 1843420) (lf 16644874360) (lf 1171471)) (node (lf 53328528777233) (lf 133605831098546) (lf 53328528777233) (lf 53328528777233)) (node (lf 1531963) (lf 3408249) (lf 1531963) (lf 1531963)) (node (lf 133605361361107) (lf 11677769774) (lf 133605361361107) (lf 133605361361107))) (node (node (lf 14161240211) (lf 1044962122311188646) (lf 14161240211) (lf 14161240211)) (node (lf 102815948431499) (lf 136905574121688) (lf 102815948431499) (lf 102815948431499)) (node (lf 1663171) (lf 13087408144) (lf 1663171) (lf 1663171)) (node (lf 1540279456911376406) (lf 126456051843126) (lf 1540279456911376406) (lf 1540279456911376406))) (node (node (lf 14429905047) (lf 1941613) (lf 14429905047) (lf 14429905047)) (node (lf 11745452175) (lf 3293509) (lf 11745452175) (lf 11745452175)) (node (lf 127008023109831) (lf 95667980976156) (lf 127008023109831) (lf 127008023109831)) (node (lf 123709622509721) (lf 138550948364346) (lf 123709622509721) (lf 123709622509721)))) (node (node (node (lf 10134610055) (lf 68725987057693) (lf 138553095848026) (lf 10134610055)) (node (lf 120409073868939) (lf 1080992568866095278) (lf 120409073868939) (lf 120409073868939)) (node (lf 16443154611) (lf 3359079) (lf 16443154611) (lf 16443154611)) (node (lf 113813011087502) (lf 16107462768) (lf 113813011087502) (lf 113813011087502))) (node (node (lf 13892722831) (lf 106994141352965631956762658) (lf 13892722831) (lf 13892722831)) (node (lf 1400995) (lf 139104933028083) (lf 1400995) (lf 1400995)) (node (lf 12550815898) (lf 3506553) (lf 12550815898) (lf 12550815898)) (node (lf 8929188018558074372242) (lf 131953073193006) (lf 8929188018558074372242) (lf 8929188018558074372242))) (node (node (lf 954862087250813074) (lf 1117024664621449416) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 8633859947400709554314) (lf 1711436585126035516) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1646787) (lf 131951059927056) (lf 1646787) (lf 1646787)) (node (lf 118761685926038) (lf 138550679928886) (lf 118761685926038) (lf 118761685926038))) (node (node (lf 10330573015638421454868) (lf 132507057873069) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1974447) (lf 3359063) (lf 1974447) (lf 1974447)) (node (lf 14564270279) (lf 123155772080156) (lf 14564270279) (lf 14564270279)) (node (lf 9150562459341049888920) (lf 15033983072) (lf 9150562459341049888920) (lf 9150562459341049888920))))) (node (node (node (node (lf 1138823) (lf 1558296054712582170) (lf 16241942642) (lf 1138823)) (node (lf 50029725442059) (lf 9298240007367613317292) (lf 50029725442059) (lf 50029725442059)) (node (lf 102816619602099) (lf 3391835) (lf 102816619602099) (lf 102816619602099)) (node (lf 58829979639883) (lf 12214255651) (lf 58829979639883) (lf 58829979639883))) (node (node (lf 40133852274697) (lf 123709890863261) (lf 133055940280416) (lf 40133852274697)) (node (lf 10403111055) (lf 134706483716307) (lf 10403111055) (lf 10403111055)) (node (lf 1499317) (lf 3539307) (lf 1499317) (lf 1499317)) (node (lf 7583948817) (lf 102266258800686) (lf 7583948817) (lf 7583948817))) (node (node (lf 13892968591) (lf 1908965) (lf 13892968591) (lf 13892968591)) (node (lf 1482925) (lf 9150688575524852891828) (lf 1482925) (lf 1482925)) (node (lf 483383) (lf 3383707) (lf 483383) (lf 483383)) (node (lf 14295916693) (lf 13087719478) (lf 14295916693) (lf 14295916693))) (node (node (lf 10268893319) (lf 15906726115) (lf 10268893319) (lf 10268893319)) (node (lf 1433647) (lf 3162371) (lf 1433647) (lf 1433647)) (node (lf 1745101) (lf 102264782405656) (lf 1745101) (lf 1745101)) (node (lf 53332287348761) (lf 123157785346106) (lf 53332287348761) (lf 53332287348761)))) (node (node (node (lf 1204363) (lf 120960977617050) (lf 15369617486) (lf 1204363)) (node (lf 12550643867) (lf 1974447) (lf 12550643867) (lf 12550643867)) (node (lf 133602945163411) (lf 3375457) (lf 133602945163411) (lf 133602945163411)) (node (lf 8043708269824413548682) (lf 13825761358) (lf 8043708269824413548682) (lf 8043708269824413548682))) (node (node (lf 13624270987) (lf 1585320401323098144) (lf 15705350250) (lf 13624270987)) (node (lf 10335993998) (lf 134156727894194) (lf 10335993998) (lf 10335993998)) (node (lf 1482905) (lf 3482023) (lf 1482905) (lf 1482905)) (node (lf 63228026216531) (lf 117659421818926) (lf 63228026216531) (lf 63228026216531))) (node (node (lf 12013723795) (lf 1612345848116297798) (lf 12013723795) (lf 12013723795)) (node (lf 819750800901554310) (lf 206716307046488) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 680003) (lf 95667175669776) (lf 680003) (lf 680003)) (node (lf 14832803989) (lf 123157516910646) (lf 14832803989) (lf 14832803989))) (node (node (lf 14429642899) (lf 15772442827) (lf 14429642899) (lf 14429642899)) (node (lf 11745419407) (lf 3326245) (lf 11745419407) (lf 11745419407)) (node (lf 56630687948871) (lf 15369175064) (lf 56630687948871) (lf 56630687948871)) (node (lf 136903762043093) (lf 131953878499386) (lf 136903762043093) (lf 136903762043093)))) (node (node (node (lf 1105927) (lf 68725987057755) (lf 136353804124246) (lf 1105927)) (node (lf 12550627467) (lf 1892559) (lf 12550627467) (lf 12550627467)) (node (lf 8929061900174174208146) (lf 3539297) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 15906611405) (lf 1876131) (lf 15906611405) (lf 15906611405))) (node (node (lf 9731956875) (lf 1843416) (lf 16913309820) (lf 9731956875)) (node (lf 53328528744465) (lf 2007157) (lf 53328528744465) (lf 53328528744465)) (node (lf 102816351084699) (lf 3424633) (lf 102816351084699) (lf 102816351084699)) (node (lf 133605361377491) (lf 15369355310) (lf 133605361377491) (lf 133605361377491))) (node (node (lf 14161436819) (lf 66528037642343) (lf 14161436819) (lf 14161436819)) (node (lf 129205167038635) (lf 2072701) (lf 129205167038635) (lf 129205167038635)) (node (lf 1728707) (lf 113259361976336) (lf 1728707) (lf 1728707)) (node (lf 119311441748119) (lf 131953610063926) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 118209782145159) (lf 68727060930667) (lf 118209782145159) (lf 118209782145159)) (node (lf 11745419407) (lf 3408207) (lf 11745419407) (lf 11745419407)) (node (lf 127008023044231) (lf 100066027552796) (lf 127008023044231) (lf 127008023044231)) (node (lf 136903762043081) (lf 13826023502) (lf 136903762043081) (lf 136903762043081)))) (node (node (node (lf 11208351879) (lf 123709890977997) (lf 15369764960) (lf 11208351879)) (node (lf 8043618171440365453450) (lf 202317723697256) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 2007221) (lf 3457383) (lf 2007221) (lf 2007221)) (node (lf 7583948873) (lf 16241680498) (lf 7583948873) (lf 7583948873))) (node (node (lf 11745222795) (lf 8634112179769926238370) (lf 11745222795) (lf 11745222795)) (node (lf 1466531) (lf 136905641320661) (lf 1466531) (lf 1466531)) (node (lf 12550750362) (lf 3187075) (lf 12550750362) (lf 12550750362)) (node (lf 8929206032956583854226) (lf 133052584837166) (lf 8929206032956583854226) (lf 8929206032956583854226))) (node (node (lf 954862087519248530) (lf 59930565173323) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1417387) (lf 139104597410012) (lf 1417387) (lf 1417387)) (node (lf 1745091) (lf 85772107743256) (lf 1745091) (lf 1745091)) (node (lf 118761685827734) (lf 13087752250) (lf 118761685827734) (lf 118761685827734))) (node (node (lf 10330573015638421454856) (lf 139104127639757) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1417361) (lf 3408215) (lf 1417361) (lf 1417361)) (node (lf 15638012103) (lf 15369207836) (lf 15638012103) (lf 15638012103)) (node (lf 9150593986187708924056) (lf 1876163) (lf 9150593986187708924056) (lf 9150593986187708924056))))) (node (node (node (node (lf 1204359) (lf 121510733439131) (lf 16644595832) (lf 1204359)) (node (lf 50031738724379) (lf 1974507) (lf 50031738724379) (lf 50031738724379)) (node (lf 133602945179827) (lf 3473755) (lf 133602945179827) (lf 133602945179827)) (node (lf 50033081278475) (lf 12215148598) (lf 50033081278475) (lf 50033081278475))) (node (node (lf 9597722763) (lf 139103322218653) (lf 136354475212896) (lf 9597722763)) (node (lf 1261718) (lf 134706483585203) (lf 1261718) (lf 1261718)) (node (lf 1499289) (lf 3375473) (lf 1499289) (lf 1499289)) (node (lf 7584096273) (lf 11677491246) (lf 7584096273) (lf 7584096273))) (node (node (lf 7600842263877932630150) (lf 1941733) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1876149) (lf 9298276040562678857908) (lf 1876149) (lf 1876149)) (node (lf 483375) (lf 83572547584016) (lf 483375) (lf 483375)) (node (lf 14832836821) (lf 113261912113206) (lf 14832836821) (lf 14832836821))) (node (node (lf 12282175639) (lf 15906726091) (lf 12282175639) (lf 12282175639)) (node (lf 3154468903) (lf 3350935) (lf 3154468903) (lf 3154468903)) (node (lf 1876181) (lf 13087473688) (lf 1876181) (lf 1876181)) (node (lf 66526426882073) (lf 15369453626) (lf 66526426882073) (lf 66526426882073)))) (node (node (node (lf 1335435) (lf 120960977551514) (lf 131955220676686) (lf 1335435)) (node (lf 14698127515) (lf 1925351) (lf 14698127515) (lf 14698127515)) (node (lf 133603213598867) (lf 3440993) (lf 133603213598867) (lf 133603213598867)) (node (lf 8634058123378647646346) (lf 14362632278) (lf 8634058123378647646346) (lf 8634058123378647646346))) (node (node (lf 11476885643) (lf 15101296856) (lf 16108003440) (lf 11476885643)) (node (lf 18143888220177) (lf 134156727763122) (lf 18143888220177) (lf 18143888220177)) (node (lf 2039989) (lf 3391859) (lf 2039989) (lf 2039989)) (node (lf 50033618214931) (lf 119858445107246) (lf 50033618214931) (lf 50033618214931))) (node (node (lf 14161207443) (lf 1612345848116297766) (lf 14161207443) (lf 14161207443)) (node (lf 1035923583015338118) (lf 16712114393) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 811075) (lf 100065222246416) (lf 811075) (lf 811075)) (node (lf 1540279456911474758) (lf 12214640694) (lf 1540279456911474758) (lf 1540279456911474758))) (node (node (lf 12282159239) (lf 15772442795) (lf 12282159239) (lf 12282159239)) (node (lf 1433767) (lf 3547567) (lf 1433767) (lf 1433767)) (node (lf 47834057990151) (lf 136349643374616) (lf 47834057990151) (lf 47834057990151)) (node (lf 123709622509769) (lf 133053390143546) (lf 123709622509769) (lf 123709622509769)))) (node (node (node (lf 9597689991) (lf 53332555816989) (lf 123159932829786) (lf 9597689991)) (node (lf 14698111115) (lf 1892527) (lf 14698111115) (lf 14698111115)) (node (lf 7852236853) (lf 3309923) (lf 7852236853) (lf 7852236853)) (node (lf 14832738445) (lf 15436374118) (lf 14832738445) (lf 14832738445))) (node (node (lf 9731956871) (lf 1859683) (lf 9731956871) (lf 9731956871)) (node (lf 811043) (lf 68727597867123) (lf 811043) (lf 811043)) (node (lf 102816283967642) (lf 3449251) (lf 102816283967642) (lf 102816283967642)) (node (lf 133605092909203) (lf 126455514972206) (lf 133605092909203) (lf 133605092909203))) (node (node (lf 15944596496403) (lf 62129453998121) (lf 15944596496403) (lf 15944596496403)) (node (lf 129205167022219) (lf 1711436585663037532) (lf 129205167022219) (lf 129205167022219)) (node (lf 1859779) (lf 123154966773776) (lf 1859779) (lf 1859779)) (node (lf 118761685926086) (lf 133053121708086) (lf 118761685926086) (lf 118761685926086))) (node (node (lf 7896026202252887867526) (lf 139104396091627) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1433773) (lf 3440975) (lf 1433773) (lf 1433773)) (node (lf 8486430125394151096454) (lf 13087506460) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904298930389) (lf 14362894422) (lf 136904298930389) (lf 136904298930389)))) (node (node (node (lf 13355835527) (lf 139103322218715) (lf 126458870415456) (lf 13355835527)) (node (lf 86321998758028) (lf 1974509) (lf 86321998758028) (lf 86321998758028)) (node (lf 1499191) (lf 3359083) (lf 1499191) (lf 1499191)) (node (lf 5302198289) (lf 16644333688) (lf 5302198289) (lf 5302198289))) (node (node (lf 13892706443) (lf 8929260084949279064226) (lf 13892706443) (lf 13892706443)) (node (lf 1859747) (lf 139104664576213) (lf 1859747) (lf 1859747)) (node (lf 102816283967642) (lf 3375485) (lf 102816283967642) (lf 102816283967642)) (node (lf 14564368595) (lf 136351119769646) (lf 14564368595) (lf 14564368595))) (node (node (lf 1237015) (lf 1630362445917470794) (lf 1237015) (lf 1237015)) (node (lf 15906218155) (lf 16980541676) (lf 15906218155) (lf 15906218155)) (node (lf 1679561) (lf 10939990040) (lf 1679561) (lf 1679561)) (node (lf 118211594469526) (lf 113262180548666) (lf 118211594469526) (lf 118211594469526))) (node (node (lf 14563877015) (lf 139104127639725) (lf 14563877015) (lf 14563877015)) (node (lf 1974445) (lf 3424599) (lf 1974445) (lf 1974445)) (node (lf 15638143177) (lf 138548935098396) (lf 15638143177) (lf 15638143177)) (node (lf 1794139) (lf 15436636262) (lf 1794139) (lf 1794139))))) (node (node (node (node (lf 1335431) (lf 121510733373595) (lf 16913031292) (lf 1335431)) (node (lf 10537361555) (lf 1974503) (lf 10537361555) (lf 10537361555)) (node (lf 133603213615283) (lf 3490139) (lf 133603213615283) (lf 133603213615283)) (node (lf 129207314784459) (lf 12483584058) (lf 129207314784459) (lf 129207314784459))) (node (node (lf 10403045515) (lf 9298154428528259072156) (lf 138553498501216) (lf 10403045515)) (node (lf 1261710) (lf 133605898215603) (lf 1261710) (lf 1261710)) (node (lf 2039991) (lf 3441009) (lf 2039991) (lf 2039991)) (node (lf 1728595) (lf 13087653934) (lf 1728595) (lf 1728595))) (node (node (lf 79724123619464) (lf 2007269) (lf 79724123619464) (lf 79724123619464)) (node (lf 125356406571170) (lf 1693419988130267224) (lf 125356406571170) (lf 125356406571170)) (node (lf 450607) (lf 85771570872336) (lf 450607) (lf 450607)) (node (lf 16443449557) (lf 117659958689846) (lf 16443449557) (lf 16443449557))) (node (node (lf 14429659287) (lf 15906726059) (lf 14429659287) (lf 14429659287)) (node (lf 11745452175) (lf 3482023) (lf 11745452175) (lf 11745452175)) (node (lf 1026937276964864194) (lf 117657945423896) (lf 1026937276964864194) (lf 1026937276964864194)) (node (lf 66526963769369) (lf 126456320278586) (lf 66526963769369) (lf 66526963769369)))) (node (node (node (lf 1335443) (lf 120410617757850) (lf 123159664394326) (lf 1335443)) (node (lf 12550627475) (lf 1925327) (lf 12550627475) (lf 12550627475)) (node (lf 6863008549520194945170) (lf 3490145) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1679437) (lf 14631067738) (lf 1679437) (lf 1679437))) (node (node (lf 13624369291) (lf 15101296856) (lf 16242221170) (lf 13624369291)) (node (lf 53328528777241) (lf 1099011914909499570) (lf 53328528777241) (lf 53328528777241)) (node (lf 136351657132184) (lf 3375481) (lf 136351657132184) (lf 136351657132184)) (node (lf 133605092925651) (lf 123156980039726) (lf 133605092925651) (lf 133605092925651))) (node (node (lf 12013756563) (lf 15503777959) (lf 12013756563) (lf 12013756563)) (node (lf 1400875) (lf 16712016089) (lf 1400875) (lf 1400875)) (node (lf 1630403) (lf 102264245534736) (lf 1630403) (lf 1630403)) (node (lf 1540279456911474710) (lf 15369420854) (lf 1540279456911474710) (lf 1540279456911474710))) (node (node (lf 14429642887) (lf 1062978719843958954) (lf 14429642887) (lf 14429642887)) (node (lf 1433743) (lf 3178821) (lf 1433743) (lf 1433743)) (node (lf 113812943986823) (lf 10940022812) (lf 113812943986823) (lf 113812943986823)) (node (lf 136904298930391) (lf 136351925076026) (lf 136904298930391) (lf 136904298930391)))) (node (node (node (lf 10134560903) (lf 68725718605853) (lf 15369715802) (lf 10134560903)) (node (lf 14698373275) (lf 1695919) (lf 14698373275) (lf 14698373275)) (node (lf 1482931) (lf 3342691) (lf 1482931) (lf 1482931)) (node (lf 1504245711217672206) (lf 15704809578) (lf 1504245711217672206) (lf 1504245711217672206))) (node (node (lf 11745239183) (lf 63229100089443) (lf 11745239183) (lf 11745239183)) (node (lf 1368227) (lf 68727597867093) (lf 1368227) (lf 1368227)) (node (lf 12550815914) (lf 3473785) (lf 12550815914) (lf 12550815914)) (node (lf 8043744303020015894674) (lf 128654538260526) (lf 8043744303020015894674) (lf 8043744303020015894674))) (node (node (lf 46731190542357) (lf 1080992019110461640) (lf 46731190542357) (lf 46731190542357)) (node (lf 6862972516324592599178) (lf 1711436585662906428) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 11953940565911115726914) (lf 15369109520) (lf 11953940565911115726914) (lf 11953940565911115726914)) (node (lf 972895731106496662) (lf 136351656640566) (lf 972895731106496662) (lf 972895731106496662))) (node (node (lf 1253401) (lf 132507057873101) (lf 1253401) (lf 1253401)) (node (lf 1433745) (lf 3457359) (lf 1433745) (lf 1433745)) (node (lf 4899528713) (lf 119857237147676) (lf 4899528713) (lf 4899528713)) (node (lf 136904298930377) (lf 14631329882) (lf 136904298930377) (lf 136904298930377)))) (node (node (node (lf 13355901063) (lf 139103322218709) (lf 128657893703776) (lf 13355901063)) (node (lf 120956816408716) (lf 1990771) (lf 120956816408716) (lf 120956816408716)) (node (lf 12282388631) (lf 3391851) (lf 12282388631) (lf 12282388631)) (node (lf 7584096335) (lf 16912769148) (lf 7584096335) (lf 7584096335))) (node (node (lf 11745222791) (lf 827491) (lf 11745222791) (lf 11745222791)) (node (lf 10773348927599370633250) (lf 139104664576181) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 68723570860061) (lf 3391869) (lf 68723570860061) (lf 68723570860061)) (node (lf 14832804051) (lf 138550143057966) (lf 14832804051) (lf 14832804051))) (node (node (lf 47832447000599) (lf 1630362445917470762) (lf 47832447000599) (lf 47832447000599)) (node (lf 1417357) (lf 16980541660) (lf 1417357) (lf 1417357)) (node (lf 1745097) (lf 95667712540696) (lf 1745097) (lf 1745097)) (node (lf 1777753) (lf 117660227125306) (lf 1777753) (lf 1777753))) (node (node (lf 972861642219094152) (lf 139104396091565) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1974417) (lf 3473751) (lf 1974417) (lf 1974417)) (node (lf 1663051) (lf 11677319203) (lf 1663051) (lf 1663051)) (node (lf 1558296054712647754) (lf 15705071722) (lf 1558296054712647754) (lf 1558296054712647754))))))
set_option maxRecDepth 65536 in
private def p1491695 : Prog := (q (q (q (q (q (q (q (q (q (w 0x109218cc3430631 0xcca21ac41d04a6 0xcd41934437866a 0xcd418643278666) (w 0x10e612982c68667 0x4221dc319065d 0xb12086c0bb021a 0xc9c14d443d8236)) (q (w 0xc9e13982530596 0x8c2087c117021d 0x4ac063443f843a 0xeac03380a48883) (w 0xfd41c680108887 0xc3e188830e87eb 0xc0217bc32b05ed 0x111618583018686))) (q (q (w 0xe3e1fb838f0021 0x421fbc3010679 0x42203c39f080e 0x421c8c39107f2) (w 0x8c21fcc3db070e 0x87c0b344478442 0x38417044498442 0xe4e1c980108897)) (q (w 0x113604880950021 0xbe219ac33505f9 0x1146197844f8686 0xe161e183850021) (w 0xcfa17ac33505e9 0x3d406343358682 0x114e219839f077e 0x11040a380f50745)))) (q (q (q (w 0xe1e1c383e50782 0xe36208838d018d 0x1046122824705b9 0xe7e219839f018d) (w 0x2fe05f82e505d5 0x18604780610149 0xb9605b80bb0241 0x25c049808f071d)) (q (w 0x53c0a981dc85d7 0x24c04780108883 0xc0e1a0830288ab 0x115e10082fb85f6) (w 0x420c8c1910461 0x4222cc381074e 0x42172c44105ca 0xaa21c5c3f30716))) (q (q (w 0x3321f9c241048e 0x40c09b40cd816e 0xb9e173832888b7 0xca61d581e10779) (w 0xde421382170829 0xc761a1831c88bb 0xb2a22fc0c3025d 0x1ac0084461865e)) (q (w 0x45c09c446380de 0xb8e19d82e288cb 0xe42196c3410659 0x90411e433b8122) (w 0x104054423d817a 0x10360d2840c88cf 0xb0a226c44d041d 0x81409d4469838e))))) (q (q (q (q (w 0xc861958320840b 0xb8218fc341063d 0x54c107446b8392 0x10c22c446d82a2) (w 0x1a4052446f8082 0x6f40df822c88e3 0x8b223ac16708e7 0x7b40b344778436)) (q (w 0x7dc0b3447983d2 0x11f602880a488f7 0x11fe090804f0149 0xb42240c1e50591) (w 0x334090425784ae 0x120e03480a5009e 0xd761b2835d0021 0xbba242c0c30201))) (q (q (w 0x60ab800105c6 0x15c02a80230042 0x86056807900f6 0x8e14a82910475) (w 0x48412780f30199 0xb94028804f03ba 0x15605480a5004e 0x48202bc033014d)) (q (w 0x7e411940798212 0x632056c15d02c6 0x2a2079c28f0322 0x8ca0c6c0a70092) (w 0x90411d42e383ee 0xbbe01e80a88477 0xefa243c21d05bd 0x614000448985be)))) (q (q (q (w 0x9cc12e448b8302 0x6b40d4800084bb 0x7d60fa847a8003 0x8aa0b8c17103b9) (w 0xd2a222c201088a 0x9e4063447b834a 0xbf4199822a84f3 0xd0419882c885fb)) (q (w 0xefc10982d5067e 0xeba199c2b3057a 0x9e412b433f845a 0xb2a13cc10f020e) (w 0xee4129824b0876 0x98c1544341876a 0x75421dc1c704c7 0x123e15d8262891b))) (q (q (w 0x9c6138833304c5 0x8b2199c3bd0652 0x124e0e384918392 0x123c19983af04c6) (w 0xa3c1d38175091a 0x12441314333875a 0x1134199448d83be 0xcce13283a70702)) (q (w 0x762226c19f0751 0x10ec247c1d5003e 0x124614783a88877 0x9c615d82710779) (w 0x98c1388493075d 0xe0413c4271875a 0xab409482bb0766 0xca40f182bb06be)))))) (q (q (q (q (q (w 0xccc21d83ab000a 0x12341d7412983be 0x98a094c2710252 0x99409482090392) (w 0x4fc09b83a28253 0x98e0ef822c8413 0x1132094c28d0251 0x5d40ea4265851e)) (q (w 0x9941dc41d5891e 0x4a40b3827704e3 0x95a13bc3b3074e 0x8c41d7427983de) (w 0xe9c0b3819304ee 0xeba094c1290766 0xa1413bc3b904ca 0xcce04b83a2855b))) (q (q (w 0x95a21dc1930461 0x12360b381f50382 0xab2247c03508a9 0xe9c23a443b8876) (w 0x4a4156843b0766 0x92e129824a8253 0xee2010c0210695 0x50c199443b889a)) (q (w 0x11360ef82328667 0x2a223ac2110461 0x1152247c0a5091e 0x123c0538047002e) (w 0x4f413682b0802f 0x640518033021a 0xd2c0ca848f002e 0xe9c1c081a30462)))) (q (q (q (w 0xe840b381430746 0x9c41d7828f0752 0x49c1dc83b3074e 0x11e1788156802f) (w 0x43615982350551 0xaa415881190589 0x8d41a083bc8233 0x55e1d982d30232)) (q (w 0xe8c22a80d50275 0x118c03883a10286 0x55c0b481dd00de 0x7540ef83a70702) (w 0x35600b83a7051e 0x8cc1de81df0681 0xebc14783a902d6 0x8d41da83b904ca))) (q (q (w 0xecc00b82d30232 0xb8200bc0d50756 0xe9c09482770892 0xa1400b83bf0766) (w 0xa3c142843a802f 0x7d4142825681ab 0x58c1d383b3055a 0x83a0abc0170576)) (q (w 0x35419f40998132 0x35600b81c9038e 0x5e00b81e90559 0xa141d4816b0681) (w 0xaa411a83b5051e 0xef400b83ab03be 0xe8a00bc0d502ae 0x8cc1d740d58286))))) (q (q (q (q (w 0xea414283b9033e 0xee200bc017051e 0x8ca0abc3b50496 0x4e20b4c231038a) (w 0xce416541958116 0x75622482da838b 0x11cc00bc28d002d 0x92e026847c83d3)) (q (w 0x9c61d38265836e 0x71618383110389 0x2941d680810402 0x9de14283b904a6) (w 0x69c11981df03a6 0x86c1388211076a 0xecc1d381e902ce 0x9c05442ad802e))) (q (q (w 0xb6e0e982bb814a 0x6541b8821704ed 0x4841d081430746 0x441d680a90036) (w 0xa9c0d38381074e 0x4a415181d5077e 0x77c0da83b3074e 0xed4117801703a6)) (q (w 0x5c0f48271055a 0x75416d822c83ab 0xab40f4801704e2 0xbfc13181cc83ab) (w 0x5ac0ab831b0656 0xab40ea81b30756 0xa3c1d483b5034e 0x55e1428017046a)))) (q (q (q (w 0x83419981270741 0x12340de82710436 0x55c1de825704f2 0xe9c1d982a304d6) (w 0x9920abc285002e 0x75600b83a703d2 0x55c094819104dd 0x5c0ea81af02ce)) (q (w 0x26a0c8c3b3074e 0x74c15d80a50266 0x59c11181b50466 0x7a61d983a7035e) (w 0xaac11981ef0879 0x59c0ab822103d2 0xe9c00b81d5035e 0x64611881910766))) (q (q (w 0xe0409980db01ad 0xb341de40d7805a 0xbe41a1832f0872 0x5ac23b81df039a) (w 0x83406b82ab0566 0x59c0c3821b04de 0x6440d981b10756 0x69c09483a70766)) (q (w 0xa3c1d483b5002e 0x5e0ab82850772 0x8ea06bc1550479 0x2ec0894129817a) (w 0x2de05b80ca8227 0xb0a065c153036d 0x2ec0884133848e 0x55e0a981ba8223))))))) (q (q (q (q (q (q (w 0x62a06cc0b901b1 0x54c0dc418b82a2 0x53e0a781748323 0x10f20bac2470581) (w 0x91c16241b1848e 0x6e61228280836f 0xa0a0ddc24304b1 0x2ec08741d5848a)) (q (w 0x7a601e846e821f 0x8a110c24708d1 0x51c1994023817a 0x2d605a8238845b) (w 0x122a11cc125070d 0x52c00041498292 0x52e17682e88003 0x42023c309008d))) (q (q (w 0x2e400840bd817a 0x2ee05d80108173 0x42060c0c10021 0xe6c008423b872a) (w 0x9661cc8010847b 0x42131c36f0021 0xe5c0084265873a 0x461a4801084d7)) (q (w 0x31a003c007018d 0x3c063400d801a 0x31e1c480c6801f 0x2d611f814d0169) (w 0x4a20a6c3fb0725 0x904011423f82aa 0x2f60aa80bc8047 0x8ea063c3fb018d)))) (q (q (q (w 0x100c11e423b87fa 0x9662008258847b 0x992131c37504c5 0xffc1354265880a) (w 0x461a8801084d7 0x5a079c15101e5 0x5a40b34017851a 0xaa20a8c3a70766)) (q (w 0x9c600b83a70252 0x26c0838109025d 0xaec05282310446 0x8cc0e981f10556) (w 0xe9c094824b0196 0x5c0a8827102c6 0x3400380ba820f 0xaa412580ca83a7))) (q (q (w 0x8cc08381ef0497 0x58c00b83a70252 0x3cc0cc410782a2 0xb601680d881e7) (w 0xecc1d384490361 0x58c11982cd0462 0x8c2083c10702a2 0x41c0a881298436)) (q (w 0xb2422881ce820f 0x2040e2820284e3 0x9de17a8196838b 0x70615581c10561) (w 0x80a13cc2930751 0x85c04282d907ee 0x43416a4281827e 0x9cc18f833504ba))))) (q (q (q (q (w 0x66c0b68000821b 0xc408682f3032e 0x69c0408083014e 0xdfc1d881ff0406) (w 0x14c065410d8306 0x33c15982090552 0x98416c82d5046a 0xc04190833d04ba)) (q (w 0x58c1d5810d060a 0x60c13981fd031e 0x43611183710422 0xc8c02b814b0041) (w 0x174035825d08b2 0x29c05282350032 0x69c04080830232 0xec41d981ff0406))) (q (q (w 0x63c0b1837f074a 0x9540e2402185a6 0xc5c09d8047017e 0x50408a82b7062a) (w 0xb6416a80b5019e 0xc8419e825d04c2 0xd7c01083050602 0x4340f781f1077a)) (q (w 0x88c1b882810746 0xdfc1d283b10422 0x5440c78249053e 0xee4139823303be) (w 0x41c14983a90306 0x5e1188017076e 0x5e00b8287020d 0x34007800708b1)))) (q (q (q (w 0xecc09580fd0043 0xefc2238150808f 0x68c1d44017802e 0xeb205ac2930107) (w 0x5e0a880170252 0x80205fc17303b9 0xbec0e740cf87ee 0x17c138410d8402)) (q (w 0xecc0968020822b 0x21406782d68253 0x96c16a40cf827e 0x4fe19a81ff0542) (w 0xe8a0a0c2f7032d 0xd4054416d8116 0x33e10b80ce831f 0x772014c0290275))) (q (q (w 0xecc0104197803a 0x66e15f82aa8043 0xac01a804d08b1 0x29c105820d014a) (w 0x1ce03980be809b 0x73205fc27f05b9 0x23402641c582d6 0x48408b8112809b)) (q (w 0x44e03680c9011b 0x7ae0f981eb02cd 0x35a0f8c27d05c1 0x58c0a840d7851a) (w 0x6ac0e241f382be 0x7f61718016838b 0xd2a0ffc27d05b9 0x6941dc404d809a)))))) (q (q (q (q (q (w 0xee40d2804c8413 0xeb4108821906e2 0x6f40ab404d8426 0x14402481708417) (w 0x58e0b181b882e3 0x4520e7c1ab039d 0xb7208ac2b50356 0x3ec23d423581c2)) (q (w 0xebc1dc82498252 0x67c13c83b484ab 0x8407d834a84b7 0x6541d1425d834a) (w 0x48c08b83a10286 0xc9c12d425d84ba 0xe403e80a884b7 0x2bc1d4834b06be))) (q (q (w 0xc3c115819f034a 0x1f60ef82cb0672 0xed4146825b076d 0x86403e825b84a6) (w 0xee40ef825d06e2 0xebc1df8255077a 0x956042820080fb 0xc3421b825b0595)) (q (w 0x50c0b6837084b7 0x48c1af83a1015e 0x3ec05380210256 0x6941d4834b0072) (w 0xef412d822b033e 0xe61dc804d0492 0x75c03f81c300b5 0x24c22c801d002a)))) (q (q (q (w 0x110c03080a90116 0xe840a183a300ce 0x7841af812b024a 0x9241de832903ce) (w 0xebc03e83b90072 0x68c1e94015877e 0xf4c0cf83ca8073 0x16e0d183c4809b)) (q (w 0xf3c007800d0709 0x6c07580b680cf 0x1fe10a844480fb 0xaa2033c00700cd) (w 0x118205bc1c7037a 0xb7c1ec416d889e 0x5ac13b81c48387 0x84410b81c2838b))) (q (q (w 0x24c04783848387 0x19e1e78066838f 0x6405d41d78256 0x1ac05242498096) (w 0x97610581da84b7 0x53a130c04b0175 0x68c1aa414f82f2 0x9de04a833a84e3)) (q (w 0x76a066c0cd0119 0x53a0bdc17d02f6 0x53e0ee81d9003a 0x336066801b0119) (w 0xfd20bec191041d 0x8320ecc06d00d2 0x26604c8191037e 0x2e001800b00e9))))) (q (q (q (q (w 0xb7a0c8c27b05b9 0x43c16e8267040a 0x6440a981eb0496 0xae415582a900a6) (w 0x91416e4191816e 0x74a0c8c2b90322 0xb4408b824303fe 0xaa40a980530322)) (q (w 0xd3a0c8c2b90556 0x10220dfc3dd0346 0x86c10641eb84e2 0x51c1e74187830e) (w 0x7d404b818683ff 0x7dc148810703fe 0xaac029810f02a6 0x51c1d441078552))) (q (q (w 0x61e1e2828f0522 0x61c02681470029 0x41c026c291051e 0x51c1dc41078322) (w 0x92c0f7804c830f 0x13605b8191020e 0x13205bc2190455 0x62a026c285051a)) (q (w 0x384137813b005e 0x57414781b301a6 0x43c142828d04ae 0x54c029811703a6) (w 0xb4412182ab0552 0x25c09d402f809a 0x57c017824b020f 0x34c142828d04ae)))) (q (q (q (w 0x43c08b824303a6 0x14c0a9804d05a2 0x8f2017c2ab0552 0x136217800d000e) (w 0xfe2029c0f5000d 0x43e1f2800d000e 0x646031803f0151 0x111206ac14701a9)) (q (w 0x6841a741ef83c2 0x3c08741f587ba 0x75c07a83a083ef 0x7fe0928143028a) (w 0xec102c0bb0269 0x31c0c880a701ce 0x68c1c540e780c2 0x2ec09b420d8086))) (q (q (w 0x39c0c880930172 0x4ac07a80c700c2 0x20a05dc1ff0472 0x116403180a903d2) (w 0x11c1dc813b0126 0x36c07d834b00c2 0x119c02d40478042 0xd3409d81c700c6)) (q (w 0x36c07e80fb07a6 0x2ec023814703ae 0x4ac09281ff0472 0xb740e48132808f) (w 0xaac0e081b080c3 0x20e00d80a880c7 0x7c2027c04f0241 0x7ba030c27d00c2)))))))) (q (q (q (q (q (q (q (w 0x44409b40bb8356 0x4ae235813281cf 0x5d20d8c117026d 0x684206412b8256) (w 0x84c10a837c82eb 0x24c04783908343 0x6941a741c987c6 0x68c12c41ef87d6)) (q (w 0x53e039814e83e3 0xd7a0ffc0710151 0x1fa107c371015e 0xeb41b8835f03ce) (w 0x68c1ee407f877a 0x6fe0df83ea8427 0x6ea02ac07100a9 0xa9c128817b050e))) (q (q (w 0x32403981730242 0x1ce00280710226 0x5ce1a58209075d 0x11e406f82230141) (w 0x5c0a283e5021e 0x9bc14c40a183da 0x1c06d80e101fa 0x7ec0ae81610316)) (q (w 0x6bc04d80590142 0x53c0ed82a70366 0x2a4052803f003a 0x11c090808d08ce) (w 0x1cc00280030882 0x20c03880550246 0x156093805500e2 0x1ce087814300cd)))) (q (q (q (w 0x3c033814307c9 0x236149805a8107 0xf4c1a6829700b5 0x5141d080f901ee) (w 0x26e0a1805500b7 0xa2c1f582970425 0x26c02a83c101aa 0x28407b834e8143)) (q (w 0x15404d83c101aa 0x24c07b80108137 0x2a4053806b00de 0x23c12d406b8136) (w 0xdc01d80108143 0x2840358037807e 0x67c1ac406b8136 0x43e0a0830481ab))) (q (q (w 0x1a0a0c07105c9 0x98409b4161825a 0x5ec0d880c682f7 0x29c037809301ea) (w 0x5ee04d80e90152 0xe2c035828b03e1 0x5ec01d803f0086 0xb92035c09b0142)) (q (w 0x5ee0388033006a 0x10400e825d029d 0x53e049809705ca 0x49c03381470251) (w 0x94414c41af825a 0x55c09b82a7005e 0x76c0de82cd059e 0x2a403e801d03ba))))) (q (q (q (q (w 0x41c050806f08ce 0x71c0a38458805f 0x36c09d8093005e 0x6bc09380fd0142) (w 0xf22017c09b00d6 0xe1203ec3ad028e 0xf2a09dc459028e 0x8fa0d7c3af028e)) (q (w 0x4dc03180c904da 0x10620d9c10900f2 0x6860d083770432 0x40408d829d05b9) (w 0x55c03c845f025e 0x25c0ee81db037a 0x29401a801d0036 0x55e050806f0152))) (q (q (w 0x29a09dc1410275 0x4ea014c0930052 0x1ac023802902ae 0x50604d80a1005e) (w 0x7740ed81b30415 0xbc02381b1025e 0x2a400e81410142 0x26c03780a5012e)) (q (w 0xbe107807e803b 0x36c080828501b1 0xd4001806b003a 0x8fa00ec06f0152) (w 0x4ea03fc285050e 0x284035801d0052 0x79408a401d8136 0xeec13682ae822b)))) (q (q (q (w 0xefc1de83a1022a 0x6ba08ac07d06be 0x69c065802f03e6 0xf52017c3ab022a) (w 0x6ac15783bb028e 0x61c1e94115834e 0xf1c0a383aa8277 0x9a416e802e8283)) (q (w 0xbe03e8141022a 0x43410882170911 0xdc41de81e5005e 0xbe03e814106be) (w 0x70c086826d0229 0xd841b983d703ca 0x50406c802f028e 0x22c040800b00ba))) (q (q (w 0x4dc024809700fa 0x45c08d812d08ca 0xbe00e80470186 0x45605382490269) (w 0x45e05382490271 0x8407e81fd0029 0x8d20abc047025e 0x55c09780210572)) (q (w 0x36c010412f808e 0x1240978111026e 0xbc00e800b022e 0xf12024c3a7008e) (w 0x4460a381a301e6 0x6ba046c1470119 0x28c09d81a50222 0x4540a381c7003e)))))) (q (q (q (q (q (w 0x36c07d8107069a 0x51c1e1806701fa 0x11c005802f0092 0xbf40e7400b803a) (w 0xbe07e8038803f 0x73201cc10f0405 0x6140c0800108ae 0x70c0f2819d0072)) (q (w 0x1c0b0811b07ae 0x11c1b0816b005e 0x4c1e68383079e 0xa1c04683d28003) (w 0x39a017c34d0742 0xe60b0812d01b6 0x504000802f07a1 0xdcc0e38081003a))) (q (q (w 0xd3404b83c90116 0x119c0188035078a 0x60e3800b0152 0x4017c00b0149) (w 0xea400584668003 0x74410181770292 0x52c227830100f6 0x6b40d483130616)) (q (w 0x78c107810d0456 0xd7c02f837f0762 0x20400e8141008e 0x4c116807d0116) (w 0x40a3809308b2 0x9d406c4013811e 0x46c0d8810105ba 0x2a401a812f0186)))) (q (q (q (w 0x57411882270016 0x24c22c808b002e 0x51c0f9822d011e 0xe41de400b8002) (w 0xeec0d5810d03ca 0xd7c02f83b30016 0x20400e8141008e 0x23c0a3809308b2)) (q (w 0x6bc000822d00fa 0x46c11040138026 0xb7c117800b0252 0x8541df81af0896) (w 0xdc40098211042e 0x51c116808b00fa 0x45a000c02f0002 0x3a40d8400b8052))) (q (q (w 0x40c8836b00a6 0x5e0c981b88027 0x4f2017c093014d 0x29201ac08f01e2) (w 0xd74047803504c2 0x11c1b280010076 0x23c05340358026 0x11c017835c8073)) (q (w 0xd401c80350026 0x7403a80a48027 0x1ac03a402f807e 0x1dc0178000806b) (w 0x14a017c0a70026 0x3541a9403b8362 0x92c073404982ea 0xec062824702ca))))) (q (q (q (q (w 0x8c054806f01d2 0x25c0008009007e 0xd40004009805e 0x4e004801300ee) (w 0x4412c820d0151 0x2400080f701f2 0x26009802f0126 0x57c11340138072)) (q (w 0x12c052402382ba 0xd60d0845c805f 0x4a011c0230461 0x4f2000c00101e2) (w 0x240478001005e 0x102c0d183568003 0xb7400b82de8013 0x5e129829a8027))) (q (q (w 0xbe1f781e506c5 0xf2c0f1809b078d 0x50c09881df0466 0x3201cc14306c2) (w 0x7941b4403b81ea 0x78c212404b83c2 0x104a025c04b06da 0x79c1b3406780aa)) (q (w 0x19c02a806b881e 0x4c422681270096 0x1a423f40398072 0x12c035841280ab) (w 0xe602380388097 0x75a033c07103b1 0x3c0e9406b824a 0x1ce041807280df)))) (q (q (q (w 0x462030c0c300c1 0x14089407587e6 0x1be063806e80ef 0xaaa03dc3e503ed) (w 0x65a03ec1c1036e 0x50c02d40838032 0x2360c181c480b7 0x26e09382cb0779)) (q (w 0x11c2051c1230041 0x1a405c4087810e 0xaec01f8258818b 0x5b40e840d58152) (w 0x28a073c16b04a6 0x3a60d2834b01f6 0x51402d80390135 0x16c07483b88137))) (q (q (w 0x2d41dc40e9828a 0x28c07d80fd0696 0xeba05ac14500b6 0x3f405140e981d2) (w 0x7a2078c14500b6 0x5fc15881990216 0x21412a8203034e 0xb74112812b06e2)) (q (w 0xedc11f8273077e 0xea41198179051e 0x8c414d81a30422 0xcdc0a8830105ce) (w 0x5cc04d80ad065e 0x3ec07082530696 0x49c051801d077a 0xed402d8123008e))))))) (q (q (q (q (q (q (w 0xeb407883b9016a 0x3c40744085828a 0x12441db409b828a 0x8741df83270346) (w 0xef407d834b0462 0x21404d81270146 0x16c01c80f10772 0xe60a280b5076a)) (q (w 0x2a40c6806d0021 0xdc07580548023 0x1541c540118022 0xde01f804301d6) (w 0x2a40c6806d0715 0x440d18037052e 0xe407b803900b6 0x48c004803a8023))) (q (q (w 0x4407b805b052e 0x3c11d40098072 0x48c07a8053001a 0x3c13240118852) (w 0xde2188007001a 0xee07a8123024e 0x3bc076804f0155 0x48c006403f80d2)) (q (w 0x10b401f806d04b2 0xa2c00480f500b6 0xa2c01f80d50072 0x26004803900b6) (w 0xb409c403983ea 0x18a016c0c308b6 0x4ac05f403f8212 0xad4219404384fe)))) (q (q (q (w 0x132027c431085e 0x3c1328407056a 0x13e0278007001a 0x1c006800f0179) (w 0x40c03740538482 0x18e06b826e80b7 0xb72042c109026d 0x214030409b8256)) (q (w 0x7940e740ab81a6 0x26c0b18132816b 0x38404d40bd8026 0x3c1ae40bd817a) (w 0xdac003836b001a 0x34003826a817f 0x2e206ac42b001e 0x1f206bc00f000e))) (q (q (w 0xe2a029c12700a6 0x102c007800d000e 0x3ae00483a281d3 0xf9c1f0808d07bd) (w 0xf02046c3e907da 0xe42076c009028e 0x3be006800f000e 0x2c605880af0689)) (q (w 0x132077c41b01dd 0x34c042404d801e 0x54c0ad807481a7 0x344042407582aa) (w 0x2400083dc81a3 0x1040b780f281e3 0x2e00580a48083 0x32a02bc08900ad))))) (q (q (q (q (w 0xf7a065c2b10382 0x4140cd40f38012 0x31c00680d681ef 0x136217804c81af) (w 0x34003800f04c5 0x1c007825881f3 0x10440374105801a 0x407680ea820f)) (q (w 0x34003838e81db 0x10b40824007801e 0x1e20b8006820b 0x16c085c0d7026d) (w 0x2cc1a3410d8822 0x3e2058c0b106b6 0x412059c0bf015e 0x3a2087c0fb01fe))) (q (q (w 0x44608280e9833e 0x2cc05f80af06f5 0x27c0e58058815f 0x30c0214059813a) (w 0x27603f803e8087 0x14a04fc24f03b9 0x14a059c12300de 0x241f740538246)) (q (w 0xb6081802c8187 0x35a009c2350025 0xa64069826d01ee 0xfa081c0850822) (w 0x34e069803f847e 0x3e2089c0e10201 0x240f740f986f6 0x45e036818e822b)))) (q (q (q (w 0xfe208cc17b03fd 0x9402c411b8012 0xb92094c089014e 0x4ae013804502e2) (w 0x120a01cc2890071 0xe408a4005800a 0x1d406080b28073 0x11c203ac14d024e)) (q (w 0x2403d40918122 0xe4097c0fb0167 0x4ac05440398246 0x46a095c071014a) (w 0x2ca094c0870252 0x4ee091813181fa 0x1c400280cd0151 0x1b42338048819b))) (q (q (w 0x1fc093807c827b 0x1f60848285005a 0x8f4033801f071d 0x10200fc06900ba) (w 0xac04c40038006 0x3e405780b68083 0x9405c813480cf 0x29402c8019023e)) (q (w 0x19c0458087014e 0x12c1648339061e 0x31c1cf8037009e 0x49c08e812300d6) (w 0x3f4071822900fa 0x53c05440258072 0x1c4033c0a1014a 0xe4071807d004a)))))) (q (q (q (q (q (w 0x1a603680c4804b 0x1940258029003d 0xd405380a50032 0x12c00f406b8452) (w 0x29c052803300ca 0x8f200fc1170452 0xbac13283f50176 0x19604780930102)) (q (w 0x6402080690409 0x11b405380a508e2 0x19400f4041812e 0x4f4032401f822e) (w 0x2c4114803500d6 0x16406f810080cb 0x494091808b010e 0x94071806500d3))) (q (q (w 0xe40208125024e 0x7c07d80ae804b 0x49c0918229006a 0x9401c8041024a) (w 0x65408f80a4803f 0x7e01c801f0116 0x42402980db0109 0x7e01c801f004b)) (q (w 0x7c03880670071 0x3240478074806b 0x49c06880d30272 0xd4084807900a6) (w 0x7e01c801f00e2 0x38406c8107026d 0x35a016c02d0136 0x1bc085403581ba)))) (q (q (q (w 0x49c01681230156 0x7c07184110052 0x4bc24280bc805b 0xb400f80e30246) (w 0x48c14781108073 0x4ec00f803900c2 0x122016c127005a 0x36201cc28f050a)) (q (w 0x126042802901b6 0x14e071802d022a 0x19611f80f70165 0x124091813100a5) (w 0x3a2029c0e3005a 0x3fc08280650526 0x38c024805301f6 0x7e00f8123005a))) (q (q (w 0x3ec088402d8072 0x7c1478285005a 0x44c16e401f8246 0x20c00d8121054a) (w 0x2a4013817b05ca 0x107a00dc071014a 0x102400b828f04e6 0xb1c19b81a305ce)) (q (w 0x9e2128435083a 0xd54013829303d5 0x9e2128427056a 0xb6181832d027d) (w 0x8dc12f80e50499 0x5c1928319063a 0x9c210401784e6 0x108c092804b003e))))) (q (q (q (q (w 0xcc1c84027803e 0xce08b80a708e2 0xde404380570721 0x9dc20a81ab019e) (w 0xce08b80330392 0x7c07e812301dd 0x109c15a8033004e 0x7c212840f0846)) (q (w 0x5e1298016804f 0xce119816903f1 0x10403480398046 0x12601380e3024a) (w 0x14e11d801704d5 0x77c004808d07b9 0x2a423382330062 0xfaa018c05300da))) (q (q (w 0x22401840578012 0xf414c4031810e 0x29c052801900a6 0x15c01c80870062) (w 0x38c0618027024a 0x241f840318092 0xc60248031007b 0x62a01cc1250071)) (q (w 0x224032c063051e 0x44c06f80db00b2 0xc401c80870202 0x38c0138125015a) (w 0x5c1f440318246 0x30c01e800907ce 0x64060401780ae 0x62405380a508e2)))) (q (q (q (w 0x44c06d8063040e 0xbc1ef40198202 0x56400c82308073 0x49401880170066) (w 0x5e02480e3004e 0x12400b800907d9 0x57c015817c802f 0x29c1498033008a)) (q (w 0x25408d4019824a 0x24407180770032 0xcc09480228033 0x48c03b81250032) (w 0x5e0138049002e 0x10a4006800f00a5 0xe3406a81e5064e 0x43c1cf80bf006e))) (q (q (w 0x23c05c400d81f6 0x31c014800b00ca 0x2e07d800d03aa 0xcc406a84750059) (w 0x2c24081ab051a 0x13c01b8007071a 0x48c026839f017e 0x3ec0208117015a)) (q (w 0x4ba005c027002e 0x5c092800b0246 0x80410b80f88017 0x17405280810116) (w 0xcbc2278301016a 0x1c1c684810356 0xe7c05f804f006e 0x3f40208123009a))))))))) (q (q (q (q (q (w 0x49c005813b024a 0xd402d8136800f 0x104404d80bd04fa 0x3600483e28017) (w 0x4cc05980610025 0x2c0068231043e 0x5e0038123003e 0x48c07e810d0165)) (q (w 0x1e0938007002e 0xf7200bc1230165 0xf9c00cc1a30526 0xfbc1f483270012) (w 0xd3c1ef802f07d6 0xa3c10940278012 0xfc41f5834f004e 0x9400b80fb0012))) (q (q (w 0x4ea013c007024a 0x9e0038027013a 0x48c04280db0219 0x30408f82ee8053) (w 0xa6400280030196 0xd3c10e8019047e 0x1ec0b380fb0896 0x91c07183db07d6)) (q (w 0x340568013057a 0x7c00381230052 0xe0048027024a 0x3603d80fb037d) (w 0x8c4243821f0495 0x3c21f80ca8027 0x3e009824700de 0x40c09180090019)))) (q (q (q (w 0x1c001828d051e 0x3ba001c0e3004e 0xc07e807f001e 0x1c00f80270246) (w 0x41419380d48007 0x4402584530522 0x494091803b01ea 0x1e0018015052a)) (q (w 0x8a006c0f5002d 0xc007c1510082 0xc9a009c007015a 0x2fc082838d03ca) (w 0xec00880d508a6 0x4607a82910246 0x3a009c0030026 0xc0568013052a))) (q (q (w 0x1a2003c125000e 0x3e091802101f6 0x49400782950021 0x3aa003c003000e) (w 0x1e0018007001a 0x3aa007c28b0145 0x3f400740118516 0xfba003c003000e)) (q (w 0xe41f583f1064e 0x241f3829107d2 0xc003802501d6 0x1c01280eb052a) (w 0xfa007c1250006 0x3c0018011050a 0x740078287000e 0x154028809e800f))))) (q (q (q (w 0x1c4052812b0232 0x48c005400f80ee 0x2e0038029000e 0xa402181230219) (w 0xa005c0070016 0x4600580eb019a 0x3ac00180050035 0x1600380110016)) (q (w 0x16002800b0019 0x16002800b0275 0x2e09180290179 0x14075800f0005) (w 0x1c002828d0016 0x6d404f8054801b 0xc00680710036 0x14146800b01d6))) (q (q (w 0xa1c0028295000e 0x3ca001c127000a 0x41e040058002 0x47407840078012) (w 0x41d1400b852e 0x2408e81470016 0x2c00180068017 0xc076400781ce)) (q (w 0x4b407a80728017 0xf9a006c00b0006 0xa2c1f58007052a 0xf041b1805f0072) (w 0x241f7801d000a 0x3400180470016 0x30002 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1491695 : (runProg 5 (evenMask 217) (s1491695,get4 s1491695 0) p1491695).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  intro h31 h40 h55 h59 h61 h79 h80 h94 h95 h96 h111 h123 h125 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u92 := (R (R u96 (R (R (R Z1655 u80 80) u94 94) u95 95) 96) u128 128)
  have u88 := (R (R u96 (R (R (R Z1656 u80 80) u94 94) u95 95) 96) u128 128)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u84 := (R u92 (R u88 (R u82 Z1007 82) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have good : Claims4 f s1491695 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z2299 u47 47) u61 61),Z4096,(R (R u1 Z18 1) u2 2)⟩,⟨Z618,Z2802,Z618,Z618⟩,⟨(R u88 (R Z1231 u84 84) 88),Z3733,(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨Z1854,Z3982,Z1854,Z1854⟩⟩,⟨⟨Z146,Z2369,Z4137,Z146⟩,⟨(R (R Z723 u80 80) u94 94),(R (R Z2933 u59 59) u61 61),(R (R Z723 u80 80) u94 94),(R (R Z723 u80 80) u94 94)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3806,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u40 Z2020 40),Z4017,(R u40 Z2020 40),(R u40 Z2020 40)⟩⟩,⟨⟨(R u79 Z344 79),(R u98 (R u82 Z2577 82) 98),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u82 Z902 82),Z3013,(R u82 Z902 82),(R u82 Z902 82)⟩,⟨Z1520,Z3875,Z1520,Z1520⟩,⟨(R u98 Z2151 98),Z4034,(R u98 Z2151 98),(R u98 Z2151 98)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z2724 u55 55) u61 61),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u88 (R u82 Z1115 82) 88),(R (R (R Z3227 u94 94) u125 125) u128 128),(R u88 (R u82 Z1115 82) 88),(R u88 (R u82 Z1115 82) 88)⟩,⟨(R u98 Z1737 98),Z3923,(R u98 Z1737 98),(R u98 Z1737 98)⟩,⟨Z2229,Z4055,Z2229,Z2229⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z2323 u111 111) u125 125),Z4105,(R u65 Z27 65)⟩,⟨(R u79 Z646 79),(R u127 (R u119 Z2840 119) 127),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1274,Z3756,Z1274,Z1274⟩,⟨Z1898,Z3992,Z1898,Z1898⟩⟩,⟨⟨(R u65 Z232 65),Z2435,Z4142,(R u65 Z232 65)⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R (R Z2959 u123 123) u125 125),(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨(R u92 Z1430 92),Z3829,(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨Z2065,Z4022,Z2065,Z2065⟩⟩,⟨⟨(R u65 Z443 65),Z2594,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z963,(R (R (R Z3094 u28 28) u59 59) u64 64),Z963,Z963⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3899,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩,⟨(R u98 Z2160 98),Z4040,(R u98 Z2160 98),(R u98 Z2160 98)⟩⟩,⟨⟨(R u79 Z550 79),Z2733,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u119 (R u88 Z1159 88) 119),Z3439,(R u119 (R u88 Z1159 88) 119),(R u119 (R u88 Z1159 88) 119)⟩,⟨Z1746,Z3931,Z1746,Z1746⟩,⟨Z2250,Z4060,Z2250,Z2250⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z2329,Z4117,(R (R u65 Z34 65) u66 66)⟩,⟨(R u79 Z657 79),(R u127 (R u119 Z2847 119) 127),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1285,Z3763,Z1285,Z1285⟩,⟨(R u98 Z1936 98),Z4000,(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩,⟨⟨Z300,(R (R (R (R Z2485 u80 80) u104 104) u111 111) u128 128),Z4150,Z300⟩,⟨Z792,(R (R Z2964 u123 123) u125 125),Z792,Z792⟩,⟨Z1447,Z3859,Z1447,Z1447⟩,⟨Z2096,Z4026,Z2096,Z2096⟩⟩,⟨⟨(R u65 Z450 65),(R Z2644 u123 123),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1057,(R (R Z3118 u123 123) u128 128),Z1057,Z1057⟩,⟨(R u98 (R u65 Z1692 65) 98),Z3905,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R (R Z2195 u47 47) u59 59),Z4044,(R (R Z2195 u47 47) u59 59),(R (R Z2195 u47 47) u59 59)⟩⟩,⟨⟨(R u79 Z557 79),Z2753,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u119 Z1171 119),Z3639,(R u119 Z1171 119),(R u119 Z1171 119)⟩,⟨Z1789,Z3943,Z1789,Z1789⟩,⟨Z2256,Z4064,Z2256,Z2256⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2345,Z4132,(R u65 Z125 65)⟩,⟨Z664,(R u119 Z2855 119),Z664,Z664⟩,⟨(R u82 Z1323 82),Z3784,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R (R Z2006 u104 104) u111 111),Z4010,(R (R Z2006 u104 104) u111 111),(R (R Z2006 u104 104) u111 111)⟩⟩,⟨⟨(R u79 Z335 79),Z2512,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2992,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),Z3863,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨Z2114,Z4030,Z2114,Z2114⟩⟩,⟨⟨(R Z509 u66 66),(R Z2699 u84 84),(R Z509 u66 66),(R Z509 u66 66)⟩,⟨Z1072,(R (R Z3201 u61 61) u64 64),Z1072,Z1072⟩,⟨(R u98 Z1730 98),Z3914,(R u98 Z1730 98),(R u98 Z1730 98)⟩,⟨(R (R Z2219 u111 111) u123 123),Z4049,(R (R Z2219 u111 111) u123 123),(R (R Z2219 u111 111) u123 123)⟩⟩,⟨⟨(R Z588 u28 28),Z2783,(R Z588 u28 28),(R Z588 u28 28)⟩,⟨(R u96 (R u88 Z1217 88) 96),Z3716,(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨(R u98 Z1827 98),Z3952,(R u98 Z1827 98),(R u98 Z1827 98)⟩,⟨Z2273,Z4086,Z2273,Z2273⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z2300 u47 47) u61 61),Z4098,(R u65 Z24 65)⟩,⟨Z627,Z2805,Z627,Z627⟩,⟨Z1262,Z3735,Z1262,Z1262⟩,⟨Z1866,Z3983,Z1866,Z1866⟩⟩,⟨⟨Z159,Z2370,Z4138,Z159⟩,⟨(R u79 Z761 79),Z2946,(R u79 Z761 79),(R u79 Z761 79)⟩,⟨(R u96 (R u92 Z1421 92) 96),Z3809,(R u96 (R u92 Z1421 92) 96),(R u96 (R u92 Z1421 92) 96)⟩,⟨(R u40 Z2021 40),Z4018,(R u40 Z2021 40),(R u40 Z2021 40)⟩⟩,⟨⟨(R u79 Z346 79),(R u98 (R u82 Z2583 82) 98),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u82 Z910 82),Z3015,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u63 (R u31 Z1566 31) 63),Z3881,(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨(R u98 Z2152 98),Z4037,(R u98 Z2152 98),(R u98 Z2152 98)⟩⟩,⟨⟨(R u79 Z543 79),(R u119 Z2727 119),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1129,Z3317,Z1129,Z1129⟩,⟨(R u98 Z1739 98),Z3924,(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨Z2230,Z4056,Z2230,Z2230⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z2325 u111 111) u125 125),Z4107,(R u65 Z28 65)⟩,⟨(R u79 Z647 79),(R u127 (R u119 Z2841 119) 127),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1277,Z3758,Z1277,Z1277⟩,⟨Z1900,Z3994,Z1900,Z1900⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z2458 u47 47) u64 64),Z4144,(R u65 Z233 65)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R (R Z2960 u123 123) u125 125),(R (R (R u79 Z776 79) u95 95) u111 111),(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R u96 (R u92 Z1432 92) 96),Z3830,(R u96 (R u92 Z1432 92) 96),(R u96 (R u92 Z1432 92) 96)⟩,⟨Z2076,Z4023,Z2076,Z2076⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z2615 u55 55) u59 59),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z964 u84 84),(R (R (R Z3096 u28 28) u59 59) u64 64),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3900,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩,⟨(R u98 Z2161 98),Z4041,(R u98 Z2161 98),(R u98 Z2161 98)⟩⟩,⟨⟨(R u79 Z551 79),(R u119 Z2738 119),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u88 Z1161 88),Z3496,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z1763,Z3933,Z1763,Z1763⟩,⟨Z2252,Z4061,Z2252,Z2252⟩⟩⟩,⟨⟨⟨Z88,Z2332,Z4122,Z88⟩,⟨(R u79 Z658 79),(R u127 (R u119 Z2849 119) 127),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1286,Z3764,Z1286,Z1286⟩,⟨(R u98 Z1948 98),Z4004,(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩,⟨⟨(R u79 Z328 79),(R (R (R (R Z2486 u80 80) u104 104) u111 111) u128 128),Z4152,(R u79 Z328 79)⟩,⟨Z795,Z2965,Z795,Z795⟩,⟨Z1490,Z3860,Z1490,Z1490⟩,⟨Z2102,Z4027,Z2102,Z2102⟩⟩,⟨⟨(R u65 Z452 65),Z2652,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1058,Z3177,Z1058,Z1058⟩,⟨(R u98 (R u65 Z1694 65) 98),Z3906,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2200,Z4046,Z2200,Z2200⟩⟩,⟨⟨Z558,Z2755,Z558,Z558⟩,⟨(R u119 Z1174 119),Z3682,(R u119 Z1174 119),(R u119 Z1174 119)⟩,⟨Z1792,Z3944,Z1792,Z1792⟩,⟨Z2257,Z4080,Z2257,Z2257⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2357,Z4134,(R u65 Z126 65)⟩,⟨Z669,(R (R (R Z2881 u24 24) u55 55) u64 64),Z669,Z669⟩,⟨(R u92 (R u82 Z1329 82) 92),Z3789,(R u92 (R u82 Z1329 82) 92),(R u92 (R u82 Z1329 82) 92)⟩,⟨(R u40 Z2017 40),Z4012,(R u40 Z2017 40),(R u40 Z2017 40)⟩⟩,⟨⟨(R u79 Z340 79),Z2537,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2994,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),Z3866,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨Z2115,Z4031,Z2115,Z2115⟩⟩,⟨⟨(R Z510 u66 66),Z2706,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u88 (R u82 Z1103 82) 88),(R (R Z3224 u125 125) u128 128),(R u88 (R u82 Z1103 82) 88),(R u88 (R u82 Z1103 82) 88)⟩,⟨(R u98 Z1732 98),Z3918,(R u98 Z1732 98),(R u98 Z1732 98)⟩,⟨(R (R Z2221 u111 111) u123 123),Z4052,(R (R Z2221 u111 111) u123 123),(R (R Z2221 u111 111) u123 123)⟩⟩,⟨⟨(R Z590 u28 28),Z2787,(R Z590 u28 28),(R Z590 u28 28)⟩,⟨(R u96 (R u88 Z1222 88) 96),Z3718,(R u96 (R u88 Z1222 88) 96),(R u96 (R u88 Z1222 88) 96)⟩,⟨(R u98 Z1828 98),Z3954,(R u98 Z1828 98),(R u98 Z1828 98)⟩,⟨Z2275,Z4090,Z2275,Z2275⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2309,Z4100,(R u65 Z25 65)⟩,⟨Z628,(R u127 (R u119 Z2834 119) 127),Z628,Z628⟩,⟨Z1265,Z3738,Z1265,Z1265⟩,⟨Z1867,Z3984,Z1867,Z1867⟩⟩,⟨⟨(R u65 Z221 65),Z2371,Z4139,(R u65 Z221 65)⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z2948,(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨(R u96 (R u92 Z1426 92) 96),Z3826,(R u96 (R u92 Z1426 92) 96),(R u96 (R u92 Z1426 92) 96)⟩,⟨(R u40 Z2031 40),Z4020,(R u40 Z2031 40),(R u40 Z2031 40)⟩⟩,⟨⟨Z349,(R u98 (R u82 Z2586 82) 98),Z349,Z349⟩,⟨(R u82 Z914 82),Z3017,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R u63 (R u31 Z1568 31) 63),Z3895,(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩,⟨(R u98 Z2154 98),Z4038,(R u98 Z2154 98),(R u98 Z2154 98)⟩⟩,⟨⟨(R u79 Z544 79),(R u119 Z2729 119),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u31 Z1140 31),Z3328,(R u31 Z1140 31),(R u31 Z1140 31)⟩,⟨(R u98 Z1742 98),Z3927,(R u98 Z1742 98),(R u98 Z1742 98)⟩,⟨Z2233,Z4058,Z2233,Z2233⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z2326 u111 111) u125 125),Z4110,(R u65 Z29 65)⟩,⟨(R u79 Z648 79),(R u127 (R u119 Z2843 119) 127),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1280,Z3760,Z1280,Z1280⟩,⟨Z1903,Z3996,Z1903,Z1903⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z2482 u104 104) u111 111) u128 128),Z4146,(R u65 Z237 65)⟩,⟨Z788,(R (R Z2961 u123 123) u125 125),Z788,Z788⟩,⟨(R u96 (R u92 Z1433 92) 96),Z3835,(R u96 (R u92 Z1433 92) 96),(R u96 (R u92 Z1433 92) 96)⟩,⟨Z2077,Z4024,Z2077,Z2077⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z2616 u55 55) u59 59),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z966 u84 84),(R u92 Z3113 92),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3901,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩,⟨(R (R Z2191 u47 47) u59 59),Z4042,(R (R Z2191 u47 47) u59 59),(R (R Z2191 u47 47) u59 59)⟩⟩,⟨⟨(R u79 Z555 79),(R u119 Z2739 119),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u119 (R u88 Z1162 88) 119),Z3620,(R u119 (R u88 Z1162 88) 119),(R u119 (R u88 Z1162 88) 119)⟩,⟨Z1764,Z3938,Z1764,Z1764⟩,⟨Z2254,Z4062,Z2254,Z2254⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2333,Z4124,(R u65 Z115 65)⟩,⟨(R u79 Z659 79),(R u127 (R u119 Z2850 119) 127),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u18 Z1306 18),Z3773,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R u98 Z1949 98),Z4006,(R u98 Z1949 98),(R u98 Z1949 98)⟩⟩,⟨⟨(R u79 Z331 79),Z2488,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2966,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1494 u94 94) u95 95),Z3861,(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨Z2106,Z4028,Z2106,Z2106⟩⟩,⟨⟨Z460,Z2666,Z460,Z460⟩,⟨Z1069,(R (R Z3198 u61 61) u64 64),Z1069,Z1069⟩,⟨(R u98 (R u65 Z1695 65) 98),Z3909,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R (R Z2217 u111 111) u123 123),Z4047,(R (R Z2217 u111 111) u123 123),(R (R Z2217 u111 111) u123 123)⟩⟩,⟨⟨Z562,Z2781,Z562,Z562⟩,⟨(R u96 (R u88 Z1210 88) 96),Z3683,(R u96 (R u88 Z1210 88) 96),(R u96 (R u88 Z1210 88) 96)⟩,⟨Z1795,Z3948,Z1795,Z1795⟩,⟨Z2261,Z4082,Z2261,Z2261⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2358,Z4135,(R u65 Z127 65)⟩,⟨(R (R Z718 u80 80) u94 94),(R u119 (R u88 Z2889 88) 119),(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,⟨Z1341,Z3801,Z1341,Z1341⟩,⟨(R u40 Z2018 40),Z4014,(R u40 Z2018 40),(R u40 Z2018 40)⟩⟩,⟨⟨(R u79 Z341 79),Z2538,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2997,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3873,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨(R u98 Z2145 98),Z4032,(R u98 Z2145 98),(R u98 Z2145 98)⟩⟩,⟨⟨Z512,(R (R Z2721 u55 55) u61 61),Z512,Z512⟩,⟨(R u82 Z1109 82),(R (R (R Z3225 u94 94) u125 125) u128 128),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u98 Z1735 98),Z3921,(R u98 Z1735 98),(R u98 Z1735 98)⟩,⟨(R (R Z2222 u111 111) u123 123),Z4053,(R (R Z2222 u111 111) u123 123),(R (R Z2222 u111 111) u123 123)⟩⟩,⟨⟨(R u92 Z601 92),Z2788,(R u92 Z601 92),(R u92 Z601 92)⟩,⟨(R u96 (R u88 Z1223 88) 96),Z3719,(R u96 (R u88 Z1223 88) 96),(R u96 (R u88 Z1223 88) 96)⟩,⟨(R u98 Z1839 98),Z3960,(R u98 Z1839 98),(R u98 Z1839 98)⟩,⟨Z2276,Z4092,Z2276,Z2276⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2311,Z4102,(R u65 Z26 65)⟩,⟨(R u79 Z645 79),(R u127 (R u119 Z2837 119) 127),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1268,Z3739,Z1268,Z1268⟩,⟨Z1886,Z3986,Z1886,Z1886⟩⟩,⟨⟨(R u65 Z231 65),Z2380,Z4140,(R u65 Z231 65)⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z2958,(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨(R u96 (R u92 Z1427 92) 96),Z3828,(R u96 (R u92 Z1427 92) 96),(R u96 (R u92 Z1427 92) 96)⟩,⟨Z2064,Z4021,Z2064,Z2064⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R u98 (R u82 Z2587 82) 98),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u84 84),(R (R Z3092 u59 59) u64 64),(R (R u82 (R Z916 u66 66) 82) u84 84),(R (R u82 (R Z916 u66 66) 82) u84 84)⟩,⟨(R u63 (R u31 Z1571 31) 63),Z3896,(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,⟨(R u98 Z2157 98),Z4039,(R u98 Z2157 98),(R u98 Z2157 98)⟩⟩,⟨⟨(R u79 Z545 79),(R u119 Z2730 119),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u88 Z1158 88),Z3335,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u98 (R Z1745 u66 66) 98),Z3929,(R u98 (R Z1745 u66 66) 98),(R u98 (R Z1745 u66 66) 98)⟩,⟨Z2242,Z4059,Z2242,Z2242⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z2328 u111 111) u125 125),Z4115,(R u65 Z31 65)⟩,⟨(R u79 Z656 79),(R u127 (R u119 Z2846 119) 127),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1282,Z3762,Z1282,Z1282⟩,⟨Z1905,Z3998,Z1905,Z1905⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z2484 u80 80) u111 111) u128 128),Z4148,(R u65 Z238 65)⟩,⟨Z790,(R Z2963 u125 125),Z790,Z790⟩,⟨(R u92 (R Z1444 u84 84) 92),Z3858,(R u92 (R Z1444 u84 84) 92),(R u92 (R Z1444 u84 84) 92)⟩,⟨Z2093,Z4025,Z2093,Z2093⟩⟩,⟨⟨(R u65 Z449 65),(R u119 Z2639 119),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1023,(R u92 Z3117 92),Z1023,Z1023⟩,⟨(R u98 (R u65 Z1689 65) 98),Z3902,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R (R Z2193 u47 47) u59 59),Z4043,(R (R Z2193 u47 47) u59 59),(R (R Z2193 u47 47) u59 59)⟩⟩,⟨⟨(R u79 Z556 79),(R Z2751 u125 125),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u119 (R u88 Z1165 88) 119),Z3632,(R u119 (R u88 Z1165 88) 119),(R u119 (R u88 Z1165 88) 119)⟩,⟨Z1779,Z3942,Z1779,Z1779⟩,⟨Z2255,Z4063,Z2255,Z2255⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2339,Z4126,(R u65 Z116 65)⟩,⟨(R u79 Z660 79),(R u127 (R u119 Z2852 119) 127),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u92 (R u82 Z1316 82) 92),Z3774,(R u92 (R u82 Z1316 82) 92),(R u92 (R u82 Z1316 82) 92)⟩,⟨(R (R Z1984 u47 47) u55 55),Z4008,(R (R Z1984 u47 47) u55 55),(R (R Z1984 u47 47) u55 55)⟩⟩,⟨⟨(R u79 Z334 79),Z2499,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2977,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),Z3862,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨Z2112,Z4029,Z2112,Z2112⟩⟩,⟨⟨Z472,(R Z2696 u84 84),Z472,Z472⟩,⟨Z1070,(R (R Z3200 u61 61) u64 64),Z1070,Z1070⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3911,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩,⟨(R Z2218 u111 111),Z4048,(R Z2218 u111 111),(R Z2218 u111 111)⟩⟩,⟨⟨Z565,Z2782,Z565,Z565⟩,⟨(R u96 (R u88 Z1216 88) 96),Z3684,(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨(R u34 Z1803 34),Z3951,(R u34 Z1803 34),(R u34 Z1803 34)⟩,⟨Z2266,Z4084,Z2266,Z2266⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2367,Z4136,(R u65 Z129 65)⟩,⟨(R (R Z721 u80 80) u94 94),Z2912,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨(R u92 Z1370 92),Z3803,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u40 Z2019 40),Z4016,(R u40 Z2019 40),(R u40 Z2019 40)⟩⟩,⟨⟨(R u79 Z343 79),(R u34 (R u18 Z2551 18) 34),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2998,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1510,Z3874,Z1510,Z1510⟩,⟨(R u98 Z2148 98),Z4033,(R u98 Z2148 98),(R u98 Z2148 98)⟩⟩,⟨⟨Z522,(R (R Z2722 u55 55) u61 61),Z522,Z522⟩,⟨(R u88 (R u82 Z1114 82) 88),(R (R (R Z3226 u94 94) u125 125) u128 128),(R u88 (R u82 Z1114 82) 88),(R u88 (R u82 Z1114 82) 88)⟩,⟨(R u98 Z1736 98),Z3922,(R u98 Z1736 98),(R u98 Z1736 98)⟩,⟨Z2223,Z4054,Z2223,Z2223⟩⟩,⟨⟨(R Z613 u80 80),Z2794,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u96 (R u88 Z1228 88) 96),Z3721,(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z1852,Z3981,Z1852,Z1852⟩,⟨(R (R Z2297 u47 47) u61 61),Z4094,(R (R Z2297 u47 47) u61 61),(R (R Z2297 u47 47) u61 61)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1491695 ok1491695)
