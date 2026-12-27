import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2573325 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 132504104607917) (lf 118761685827734) (lf 3440955)) (node (lf 11745222791) (lf 12953395353) (lf 15638257891) (lf 3506545)) (node (lf 120409073885339) (lf 12953559217) (lf 1695919) (lf 1490998)) (node (lf 1908905) (lf 1695823) (lf 14020102025498824769596) (lf 1908905))) (node (node (lf 13356032135) (lf 11289668611578937106450) (lf 12765570287955625001034) (lf 3211591)) (node (lf 10403111059) (lf 103916399583387) (lf 136905372803273) (lf 3539321)) (node (lf 12684861595) (lf 118211393151111) (lf 1666395641519816786) (lf 117660629778496)) (node (lf 1053944579064430763) (lf 62127843434513) (lf 8658034801) (lf 1053944579064430763))) (node (node (lf 10403029131) (lf 7852171315) (lf 68725718605853) (lf 3473755)) (node (lf 47832446984211) (lf 68723839311925) (lf 15906726091) (lf 100065222246416)) (node (lf 105563586494608) (lf 15638143177) (lf 66528306159701) (lf 138552290541646)) (node (lf 15906218125) (lf 133605361361107) (lf 3383707) (lf 15906218125))) (node (node (lf 43431850270731) (lf 12282388631) (lf 6376054863) (lf 3342697)) (node (lf 1261056275853262856) (lf 139100905906333) (lf 130307900154029) (lf 1277980)) (node (lf 100616656707719) (lf 1053955576194228362) (lf 2039929) (lf 2031736)) (node (lf 35737416622125) (lf 16443416787) (lf 3309867) (lf 35737416622125)))) (node (node (node (lf 9799024774) (lf 7084346957107568115856) (lf 66526426865689) (lf 3350935)) (node (lf 1187857) (lf 1116998272919437464) (lf 15504007335) (lf 3424627)) (node (lf 14698111115) (lf 1745097) (lf 62129722695729) (lf 138550679928886)) (node (lf 32438747488267) (lf 52232104501263) (lf 139104127525053) (lf 32438747488267))) (node (node (lf 40133852274697) (lf 102816485367955) (lf 12765570287405265141786) (lf 3457359)) (node (lf 14161240211) (lf 103366643826842) (lf 1117020816129196200) (lf 3391869)) (node (lf 8117414155484147122316) (lf 1035941177416278150) (lf 134706483716307) (lf 128655746220096)) (node (lf 1417261) (lf 132505178546321) (lf 3187075) (lf 1417261))) (node (node (lf 11476787339) (lf 16443154611) (lf 139103053766861) (lf 3514795)) (node (lf 12282175639) (lf 68723570745373) (lf 15772442827) (lf 119856431841296)) (node (lf 1482925) (lf 1663051) (lf 13724936103172250435636) (lf 131955757547606)) (node (lf 34637770743847) (lf 133605361344659) (lf 3490065) (lf 34637770743847))) (node (node (lf 43433863536651) (lf 12953510069) (lf 194621209395299) (lf 3457387)) (node (lf 14563877001) (lf 4362592311) (lf 139104127393965) (lf 136349911810076)) (node (lf 819750800968704134) (lf 5436448843) (lf 1693423836756607064) (lf 133056342933606)) (node (lf 62126769446959) (lf 16443482325) (lf 3457327) (lf 62126769446959)))) (node (node (node (lf 2617434119) (lf 32439284441139) (lf 119311441764505) (lf 3473729)) (node (lf 10035389090457605750792) (lf 1531963) (lf 66528037642343) (lf 3309941)) (node (lf 8043618171440365453450) (lf 47834058006599) (lf 13577380161131920359472) (lf 1523770)) (node (lf 10994520702001000833034) (lf 12322848423038629232654) (lf 139104060407996) (lf 10994520702001000833034))) (node (node (lf 1138699) (lf 133602945163411) (lf 120410684874907) (lf 3424599)) (node (lf 29139004497941) (lf 1548349) (lf 59930565173291) (lf 3359103)) (node (lf 10335993998) (lf 7047028807) (lf 134156727894226) (lf 138551351017536)) (node (lf 7315234829) (lf 63227757764691) (lf 3293443) (lf 7315234829))) (node (node (lf 13624500363) (lf 16443220149) (lf 139103053652125) (lf 3359079)) (node (lf 118209782145171) (lf 103916399665309) (lf 68727060930667) (lf 131951059927056)) (node (lf 56628003282983) (lf 58829174300683) (lf 139104664576213) (lf 128657491050586)) (node (lf 11142112669538808283150) (lf 1089990970819895442) (lf 3277083) (lf 11142112669538808283150))) (node (node (lf 113809185431691) (lf 12953510041) (lf 1892455) (lf 3244397)) (node (lf 50031738707987) (lf 4228309039) (lf 1974503) (lf 105564793733166)) (node (lf 1384489) (lf 14832738507) (lf 16712114409) (lf 136355146301546)) (node (lf 62126769446953) (lf 12617996333166656798742) (lf 3359031) (lf 62126769446953)))) (node (node (node (lf 11208351879) (lf 32439284424723) (lf 136903762026649) (lf 3195205)) (node (lf 5570224147) (lf 11584834534455803985946) (lf 13282196226605859799080) (lf 3408249)) (node (lf 51131384569869) (lf 118211393167559) (lf 16175145137) (lf 133053390143546)) (node (lf 129205167038635) (lf 13893165199) (lf 210015311609918) (lf 129205167038635))) (node (node (lf 2885902347) (lf 1089971177462849682) (lf 120960977551514) (lf 3178841)) (node (lf 1237015) (lf 68723839311931) (lf 1630362445917470762) (lf 3473791)) (node (lf 1253521) (lf 15638012103) (lf 1099011914909499570) (lf 128656685744206)) (node (lf 15906218155) (lf 63227757748243) (lf 3449251) (lf 15906218155))) (node (node (lf 918820095555379338) (lf 1396149973036711958) (lf 1135028616763637916) (lf 3506535)) (node (lf 118209782145159) (lf 139100906021021) (lf 13429788193594314162220) (lf 102265050841116)) (node (lf 56628003266567) (lf 120410282221707) (lf 1135043461982863540) (lf 1884262)) (node (lf 11745452175) (lf 7852466261) (lf 3309861) (lf 11745452175))) (node (node (lf 11745239183) (lf 16711606425) (lf 1612345848116297798) (lf 3408241)) (node (lf 12550643867) (lf 11806492703664705601584) (lf 1925327) (lf 102266795671606)) (node (lf 7046766601) (lf 14027432077) (lf 2072701) (lf 138554572243056)) (node (lf 97318524526737) (lf 119311441649815) (lf 3506487) (lf 97318524526737))))) (node (node (node (node (lf 1138823) (lf 132503030833297) (lf 118211594469526) (lf 3473723)) (node (lf 13892706439) (lf 16711688361) (lf 128108608643271) (lf 3539313)) (node (lf 12550627475) (lf 1581233) (lf 1080992568866095278) (lf 126456051843126)) (node (lf 15637749897) (lf 52232238784587) (lf 14020102025498287898684) (lf 15637749897))) (node (node (lf 7305658333200028598407) (lf 11289920815357093109778) (lf 12765570287955625000986) (lf 3359055)) (node (lf 12013723795) (lf 102816351084699) (lf 136905372803241) (lf 3187075)) (node (lf 14832345243) (lf 127007486173319) (lf 1666395641519816754) (lf 119859653066816)) (node (lf 1053937981860438154) (lf 114912858316945) (lf 8658034753) (lf 1053937981860438154))) (node (node (lf 11476770955) (lf 7852236853) (lf 68725718491165) (lf 3490139)) (node (lf 47832446984199) (lf 68723839311917) (lf 15906726059) (lf 102264245534736)) (node (lf 160532187676712) (lf 14564270217) (lf 66528306159669) (lf 119861129461846)) (node (lf 8707709976289488486540) (lf 133605361377491) (lf 3162383) (lf 8707709976289488486540))) (node (node (lf 25839664226311) (lf 12282290327) (lf 1859683) (lf 3359083)) (node (lf 1261056275853246472) (lf 7084401006900703232156) (lf 139104396091597) (lf 126454307012636)) (node (lf 100617059360903) (lf 1053962173263995018) (lf 66528306077785) (lf 2064508)) (node (lf 35737416622121) (lf 14832836821) (lf 3359023) (lf 35737416622121)))) (node (node (node (lf 1105927) (lf 8855301943827497320616) (lf 66526426767385) (lf 3375425)) (node (lf 44531361898505) (lf 1116992775226982552) (lf 15503777959) (lf 3473779)) (node (lf 14698373275) (lf 1745101) (lf 13577380161132188991568) (lf 105565599039546)) (node (lf 58827831894059) (lf 12322848423588720623686) (lf 139104597410012) (lf 58827831894059))) (node (node (lf 84122371432583) (lf 133603213615283) (lf 121510733439179) (lf 3490127)) (node (lf 14161436819) (lf 103366643761306) (lf 1117024664621220008) (lf 3416479)) (node (lf 1269911) (lf 1035945575462789254) (lf 134706483716275) (lf 131954281152576)) (node (lf 4094009387) (lf 941365585509941392) (lf 3195139) (lf 4094009387))) (node (node (lf 13624270987) (lf 1548469) (lf 121510733389981) (lf 3162467)) (node (lf 14429659287) (lf 106115557187765) (lf 15772442795) (lf 1179664)) (node (lf 12081004712) (lf 50033081294923) (lf 139104933028083) (lf 138552827412566)) (node (lf 11142112670088899674150) (lf 1089990970954121427) (lf 3522833) (lf 11142112670088899674150))) (node (node (lf 43433863536647) (lf 12282405017) (lf 15705358563) (lf 3506539)) (node (lf 1269787) (lf 4362592303) (lf 1080994218401956012) (lf 138548935098396)) (node (lf 1035927981531660455) (lf 7315497035) (lf 1693419988130267224) (lf 136354877866086)) (node (lf 62125695688721) (lf 1761367) (lf 3506479) (lf 62125695688721)))) (node (node (node (lf 4764917767) (lf 63225610018867) (lf 136903762043081) (lf 3522881)) (node (lf 7674638247921714299016) (lf 33539064487979) (lf 62129454243881) (lf 3342709)) (node (lf 1286173) (lf 56630687948871) (lf 16175177961) (lf 126456320278586)) (node (lf 102816082665643) (lf 14027448523) (lf 1056863) (lf 102816082665643))) (node (node (lf 1812062219) (lf 133603213598867) (lf 120960977617098) (lf 3473751)) (node (lf 46731190542357) (lf 35738222026805) (lf 59930564976683) (lf 3383707)) (node (lf 1286297) (lf 5973352521) (lf 134156727894194) (lf 119860592590926)) (node (lf 11879686315) (lf 63228026200147) (lf 3326211) (lf 11879686315))) (node (node (lf 7453250302387237781643) (lf 1499191) (lf 1135028616763703500) (lf 3408231)) (node (lf 12282159239) (lf 139100906021045) (lf 62129722712141) (lf 133050571571216)) (node (lf 56628540153895) (lf 120410416455883) (lf 139104664576181) (lf 131956025983066)) (node (lf 11879702699) (lf 1089990970954113170) (lf 3375389) (lf 11879702699))) (node (node (lf 9731956871) (lf 16711688375) (lf 57731273482311) (lf 3342701)) (node (lf 50031738707979) (lf 1581121) (lf 1974479) (lf 117659421818926)) (node (lf 3288670247) (lf 15906480331) (lf 16712114393) (lf 138554169589866)) (node (lf 62125695639569) (lf 12617996332616565440534) (lf 3408183) (lf 62125695639569)))) (node (node (node (lf 13355835527) (lf 63225878470707) (lf 136903761928345) (lf 3227973)) (node (lf 3422773267) (lf 11584834533905444192282) (lf 136905372803303) (lf 3424633)) (node (lf 10478164998020038606868) (lf 127008023060679) (lf 1085497268139327664) (lf 136351925076026)) (node (lf 102816082649227) (lf 936862535504150670) (lf 8658067577) (lf 102816082649227))) (node (node (lf 5033385995) (lf 1089973376486105234) (lf 990912328639266970) (lf 3359067)) (node (lf 30238247673875) (lf 33539064504349) (lf 1630362445917274154) (lf 3506559)) (node (lf 1581209) (lf 14564335817) (lf 133605831098546) (lf 131955220676686)) (node (lf 12685025453) (lf 63228026183699) (lf 3482023) (lf 12685025453))) (node (node (lf 918828892453732493) (lf 1396149973036613654) (lf 1135028616360984732) (lf 3539303)) (node (lf 7896026202252887867526) (lf 139101174472885) (lf 139104396091627) (lf 105563585773596)) (node (lf 56628540137479) (lf 129207314800843) (lf 1117027414004367540) (lf 1917034)) (node (lf 11745419407) (lf 7852499029) (lf 3326245) (lf 11745419407))) (node (node (lf 13892722831) (lf 12953493657) (lf 1612345848116297766) (lf 3441009)) (node (lf 14698127515) (lf 1441222253865320496) (lf 1925295) (lf 105565330604086)) (node (lf 1384615) (lf 15906611405) (lf 68727329366077) (lf 138555109113976)) (node (lf 106114751783081) (lf 118211661586583) (lf 3522871) (lf 106114751783081))))) (node (node (node (node (lf 1204359) (lf 132504104607913) (lf 1777753) (lf 3506491)) (node (lf 13892968591) (lf 16711688345) (lf 15638257863) (lf 3359091)) (node (lf 14698111123) (lf 178126521466952) (lf 1974385) (lf 128655075131446)) (node (lf 1400875) (lf 52232104534087) (lf 139104664527069) (lf 1400875))) (node (node (lf 1122313) (lf 102816619602099) (lf 12765570287955624935450) (lf 3408207)) (node (lf 14161207443) (lf 846779546229620890) (lf 136904835670185) (lf 3219847)) (node (lf 121508719730843) (lf 127008023044231) (lf 1666395641519685682) (lf 1572928)) (node (lf 1053944578930204810) (lf 114912858284177) (lf 8657969217) (lf 1053944578930204810))) (node (node (lf 13624254603) (lf 1482931) (lf 139103053766869) (lf 3539291)) (node (lf 100615582834835) (lf 68723839311901) (lf 130307900334251) (lf 105562780467216)) (node (lf 1417385) (lf 15638012041) (lf 68727597867061) (lf 1753174)) (node (lf 1433647) (lf 120410953375891) (lf 3211535) (lf 1433647))) (node (node (lf 43431850270727) (lf 100617327796375) (lf 63229100089443) (lf 3391851)) (node (lf 1253527) (lf 9298023808193998979228) (lf 139104396091565) (lf 128653330300956)) (node (lf 127005875364007) (lf 1053962173398212746) (lf 13872528070710125199448) (lf 128658296356966)) (node (lf 26941189333009) (lf 16443449557) (lf 3408175) (lf 26941189333009)))) (node (node (node (lf 2617368583) (lf 8855301943827363070096) (lf 12691900403601361141784) (lf 3408193)) (node (lf 44533509398543) (lf 1116998272919339160) (lf 1044962122311188646) (lf 3506547)) (node (lf 120409073868947) (lf 14228750536) (lf 13577380161132188991536) (lf 113262180548666)) (node (lf 58827026554891) (lf 12322848423588720623630) (lf 139104597409980) (lf 58827026554891))) (node (node (lf 900812294652502150) (lf 102816619585683) (lf 121510733439131) (lf 3359063)) (node (lf 7748434236364146507923) (lf 846779546229620890) (lf 1925227) (lf 3473789)) (node (lf 1269903) (lf 1646665) (lf 134706483585203) (lf 133053792796736)) (node (lf 7315234859) (lf 1080978823360086160) (lf 3260675) (lf 7315234859))) (node (node (lf 11476885643) (lf 1482901) (lf 139103053766813) (lf 3309923)) (node (lf 12282159251) (lf 106115557187757) (lf 1062978719843958954) (lf 126453501706256)) (node (lf 1368103) (lf 58829979639883) (lf 136905641320661) (lf 1785946)) (node (lf 11142112670088899674126) (lf 981902380739747986) (lf 3473689) (lf 11142112670088899674126))) (node (node (lf 9961593089371192508422) (lf 16711606453) (lf 16242229475) (lf 3539307)) (node (lf 50029725442059) (lf 4228341815) (lf 1135037413930401964) (lf 100067235512366)) (node (lf 1035923583082487942) (lf 7315529805) (lf 1693423836756508760) (lf 131957099724906)) (node (lf 62126769446957) (lf 12617996333166656897094) (lf 3522863) (lf 62126769446957)))) (node (node (node (lf 11208302727) (lf 63225878454323) (lf 119311441666201) (lf 3547567)) (node (lf 1543675923) (lf 11584834534455804051498) (lf 66527500754985) (lf 3252619)) (node (lf 33537051025429) (lf 56630151012359) (lf 16175177937) (lf 128655343566906)) (node (lf 96218878664843) (lf 113813078204559) (lf 1056831) (lf 96218878664843))) (node (node (lf 2885804043) (lf 837769598330101906) (lf 990912328639266970) (lf 3490135)) (node (lf 954862087250813074) (lf 35738222026797) (lf 58830516477995) (lf 3408255)) (node (lf 1286289) (lf 14027399367) (lf 134156727763122) (lf 1687630)) (node (lf 12684992683) (lf 63227623530515) (lf 3350935) (lf 12684992683))) (node (node (lf 15944059559947) (lf 30239992635415) (lf 995415378645057692) (lf 3424615)) (node (lf 14429642887) (lf 103916399599773) (lf 62129722712109) (lf 136349106503696)) (node (lf 30239724199943) (lf 113813212455051) (lf 139104933028053) (lf 136354072559706)) (node (lf 96218744414351) (lf 1744981) (lf 3178789) (lf 96218744414351))) (node (node (lf 96216999387271) (lf 12282306713) (lf 57731273482279) (lf 3285391)) (node (lf 10404368996933625331722) (lf 11806492703664705601584) (lf 1974447) (lf 1425454)) (node (lf 7046766631) (lf 14832771277) (lf 16712016089) (lf 133057014022256)) (node (lf 62126769446929) (lf 119311441748167) (lf 3424567) (lf 62126769446929)))) (node (node (node (lf 11208417415) (lf 63225610002451) (lf 1117012018828214424) (lf 3293509)) (node (lf 5570256915) (lf 103916399648939) (lf 136904835915977) (lf 3449251)) (node (lf 10478164998020038606860) (lf 118210990497927) (lf 1990771) (lf 138550948364346)) (node (lf 129205167055019) (lf 1712209) (lf 8658067569) (lf 129205167055019))) (node (node (lf 5033517067) (lf 1482805) (lf 120410617757850) (lf 3391835)) (node (lf 30238247673863) (lf 33539064438813) (lf 1630361895557480490) (lf 3539327)) (node (lf 1581201) (lf 15638077641) (lf 2007157) (lf 133054732320846)) (node (lf 15906250925) (lf 120410953392339) (lf 3514795) (lf 15906250925))) (node (node (lf 1171471) (lf 11437260579116744491030) (lf 6376087639) (lf 3178857)) (node (lf 1261021641035644936) (lf 139101174472877) (lf 139104127639757) (lf 113260167282716)) (node (lf 10847144907794660253702) (lf 120410416439435) (lf 1135041812513849524) (lf 1966192)) (node (lf 792729753094504590) (lf 14564368595) (lf 3162407) (lf 792729753094504590))) (node (node (lf 11745222795) (lf 16711688373) (lf 1612345848116068390) (lf 3457393)) (node (lf 102814874558611) (lf 1441222253865304112) (lf 1892559) (lf 113261912113206)) (node (lf 1450153) (lf 14832738445) (lf 14020102025498824900700) (lf 1450153)) (node (lf 97318524493969) (lf 118761685926086) (lf 3359035) (lf 97318524493969))))) (node (node (node (node (lf 1204363) (lf 132503030800529) (lf 66526426882073) (lf 3522875)) (node (lf 7600842263877932630150) (lf 864791196094234776) (lf 15504007367) (lf 3391859)) (node (lf 12550627467) (lf 1679561) (lf 70926084186217) (lf 131953610063926)) (node (lf 58827026571307) (lf 52232104534031) (lf 139104664395965) (lf 58827026571307))) (node (node (lf 13745036271623) (lf 133602945179827) (lf 12765561280206010400794) (lf 3440975)) (node (lf 12013756563) (lf 103366643826858) (lf 1080992019110232232) (lf 3375485)) (node (lf 14832607389) (lf 1035945575865450695) (lf 1666395090623021106) (lf 126456722931776)) (node (lf 1053944579064422538) (lf 132505178579089) (lf 3162371) (lf 1053944579064422538))) (node (node (lf 10403045515) (lf 12685058227) (lf 121510733455517) (lf 3318163)) (node (lf 10268893319) (lf 68723570810909) (lf 130307900137643) (lf 113259361976336)) (node (lf 1482921) (lf 8560262142083443769480) (lf 13724936101522781667380) (lf 128657222615126)) (node (lf 26941189349391) (lf 133605092909203) (lf 3375377) (lf 26941189349391))) (node (node (lf 43433863553039) (lf 100617260679318) (lf 194621209362531) (lf 3441003)) (node (lf 1777817) (lf 4362592315) (lf 132507057627309) (lf 131951865233436)) (node (lf 127005875298439) (lf 1679437) (lf 1693423836756607080) (lf 131956831289446)) (node (lf 35737416622097) (lf 14564368533) (lf 3440943) (lf 35737416622097)))) (node (node (node (lf 4764852231) (lf 1466419) (lf 136903762043093) (lf 3440961)) (node (lf 10035389090457605750796) (lf 1116998272785121432) (lf 1908841) (lf 3539315)) (node (lf 120409073868939) (lf 1630279) (lf 13577380161132188794928) (lf 119859250413626)) (node (lf 58827831861259) (lf 12322848423588720590862) (lf 139104597278908) (lf 58827831861259))) (node (node (lf 900812294652559497) (lf 133603213631667) (lf 121510733373595) (lf 3408215)) (node (lf 15944596496403) (lf 102816283967642) (lf 59930565173323) (lf 3539325)) (node (lf 1237135) (lf 5436416071) (lf 133605898215603) (lf 136352327729216)) (node (lf 7315267629) (lf 1728595) (lf 3285391) (lf 7315267629))) (node (node (lf 13624369291) (lf 2007221) (lf 139103053717661) (lf 3342691)) (node (lf 14429642899) (lf 139101174472891) (lf 1941613) (lf 128652524994576)) (node (lf 30239724216359) (lf 50033081278475) (lf 136905641320629) (lf 126458467762266)) (node (lf 11142112670088899641358) (lf 1089988771796639890) (lf 3522841) (lf 11142112670088899641358))) (node (node (lf 9731956875) (lf 12953510057) (lf 16242262243) (lf 3178861)) (node (lf 50031738724379) (lf 4228341807) (lf 1974507) (lf 102266258800686)) (node (lf 1035927981128999046) (lf 14027432139) (lf 136905641238745) (lf 133056611369066)) (node (lf 62125695672337) (lf 12617996333166656897046) (lf 3277107) (lf 62125695672337)))) (node (node (node (lf 10134610055) (lf 63225475784723) (lf 136903762043033) (lf 3178821)) (node (lf 3422740499) (lf 11584834534455804051482) (lf 66528037642281) (lf 3375481)) (node (lf 33537051025421) (lf 12027664488512367419398) (lf 16175177905) (lf 131953878499386)) (node (lf 102815948431499) (lf 13893197967) (lf 778303) (lf 102815948431499))) (node (node (lf 5033287691) (lf 1089973376620331187) (lf 120960977617050) (lf 3539287)) (node (lf 954862087519273109) (lf 35738222026781) (lf 1630362445917470794) (lf 3441023)) (node (lf 1581213) (lf 14564270279) (lf 1099011914909499570) (lf 126457662455886)) (node (lf 11611234445) (lf 63228026216531) (lf 3416479) (lf 11611234445))) (node (node (lf 24740957921293) (lf 1396149973036711974) (lf 1135028616763703452) (lf 3457383)) (node (lf 14429905047) (lf 139100906021037) (lf 68727060930637) (lf 1245208)) (node (lf 56628540203047) (lf 129207314784459) (lf 139104933028021) (lf 138553095848026)) (node (lf 11745452199) (lf 7852433491) (lf 3260709) (lf 11745452199))) (node (node (lf 113809185431687) (lf 16711606441) (lf 56631493189671) (lf 3375473)) (node (lf 10537361547) (lf 1441222253865320508) (lf 1925351) (lf 131953073193006)) (node (lf 7046832169) (lf 15906513101) (lf 136905574121688) (lf 136355548954736)) (node (lf 106114751783085) (lf 119311441748119) (lf 3473719) (lf 106114751783085)))) (node (node (node (lf 13355901063) (lf 63225878437907) (lf 1794139) (lf 3342661)) (node (lf 14161191059) (lf 103916399648923) (lf 128108608430249) (lf 3473785)) (node (lf 10537361549) (lf 127008023109831) (lf 63228563054643) (lf 113262583201856)) (node (lf 129205167022219) (lf 62127843434573) (lf 8658067521) (lf 129205167022219))) (node (node (lf 9597722763) (lf 4094074931) (lf 1810525) (lf 3440987)) (node (lf 47832447000599) (lf 68723570860061) (lf 15906726115) (lf 95667175669776)) (node (lf 12953297049) (lf 14027399305) (lf 68727597867123) (lf 136353267253326)) (node (lf 15906349229) (lf 133605092925651) (lf 3547567) (lf 15906349229))) (node (node (lf 25839664226315) (lf 12282388647) (lf 6376087631) (lf 3309929)) (node (lf 1261056275853262868) (lf 139101174472861) (lf 139104127639725) (lf 119857237147676)) (node (lf 96218610196615) (lf 129207314768011) (lf 1135043461982617780) (lf 1982578)) (node (lf 1450033) (lf 14832804051) (lf 3162411) (lf 1450033))) (node (node (lf 13892706443) (lf 16711590041) (lf 1612345298024710182) (lf 3482023)) (node (lf 102814874558603) (lf 1581245) (lf 1892527) (lf 119858981978166)) (node (lf 1384585) (lf 8707854109071898132620) (lf 14020102025498824900668) (lf 1384585)) (node (lf 132504104607919) (lf 118761685926038) (lf 3391803) (lf 132504104607919))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bd23bec3c307f9 0x1bc23bfc6cb03d6 0x1b123c0c1eb03ea 0x1afe3c086bf03d2) (w 0x19423c0c33b0619 0x1a742f346518d66 0x1d823c2c6550f07 0x182a3c3c7590922)) (q (w 0x28415447898d66 0x184e2df86128f17 0x183c3c6c69d0d35 0x1a6c34e867a8f1f) (w 0x1e4619d841c8d37 0x178a20ac4150619 0xba437647938d66 0x12442b246ed85d6))) (q (q (w 0x1e5e35d85988f2b 0x1e662e086b10b31 0x1acc34b479b8d2e 0x1e7e32886968f3b) (w 0x17623d0c6b30bf9 0xc140a1861d0c8e 0x1e963cd85688f47 0x11fc3d3c5bb0cad)) (q (w 0x1eae3cd87948f53 0x17c22f1c7890bc5 0x1e6c2b3479d8f3a 0x1ebe35986768f5b) (w 0x166428887b18d62 0xe9418647b38922 0xdfc18647b58746 0x172632485c886ff)))) (q (q (q (w 0x19da3dbc1570395 0x8bc15347b98f26 0x1ef60f482fa8f77 0x1bc23dfc2b70dcd) (w 0x11743a647c185de 0x62c0e647c38e8a 0xbac17386ee8f8b 0x1f1e11980088ddf)) (q (w 0xbd23e4c0d70261 0x93c2af47cb8572 0xcd419d84008f9b 0x15b434d850c8f9f) (w 0x1f4624584008d37 0x16323e9c2450469 0x182a3eac1b50372 0x17a40e747d78f42))) (q (q (w 0x152c29a47d98b76 0x9ee13d814a8fb7 0xbe23eec4a10aed 0x19fc31447df85ce) (w 0x18ae324862a8c53 0x16e42fa47e18bd6 0x1aa4355860c8fc7 0x1acc31d47e585f2)) (q (w 0x18162de86048c77 0x190a3f3c6ab0bfd 0x167c3b146058c0a 0x1fae31d86a68fd3) (w 0x9ea35bc6b70b31 0xd4c21c427b8502 0x104420a47ed8892 0x10562dd85e88823))))) (q (q (q (q (w 0x1cd23ecc7d90c21 0x1d123f7c00900fe 0x1fce3f787f188c2 0x1bd23fac7930d4d) (w 0x14a3fbc735010a 0x1fe639a800906ba 0x1fee08281090011 0x182c3fec6b30be1)) (q (w 0x17e2400c25b0fff 0x1a7431845bd8b7a 0x18b6359862c8c63 0x1ae2401c7990c15) (w 0x17a62cc85e90cfe 0x16fc2f64805839e 0x201e31886268bdb 0x1aa2404c4490619))) (q (q (w 0x17f414b480b8d56 0x52a406c60b0b82 0x16bc2f7480f83ee 0x176a111c5d70446) (w 0x203a2d7c1430b6a 0xb3c15445b583f6 0x176e02482ae8baf 0x22407c10b0261)) (q (w 0x40c00448118336 0x4c240ac1071027 0x2066083881780fa 0x1c02378c2f10de1) (w 0x4c240dc72505d2 0x1f9c2f9481d810a 0x20862a58532903f 0x188a411c20f0551)))) (q (q (q (w 0x1aac31e48258d66 0x167c2cd872e8c7b 0x20a62a58576904f 0x20ae2d085a50e5d) (w 0x1d82416c59b0ec1 0x168c3b0482f8b42 0x140439a48318e4a 0x1e0e3c185f49067)) (q (w 0x1baa41ac35d0865 0x1ac2375c2b9056e 0x1ac62cc82f90f12 0x20de39183b70e59) (w 0x20e637282c50ee5 0x1d6a41dc49108f9 0x192435d483d88ca 0x20be417875c8d77))) (q (q (w 0x20fe1658225054d 0x1d32420c5bb0cf9 0x210e37087630882 0x198a422c53f0ad1) (w 0x62c14c48478d66 0x51c1444849857e 0x5241454289851a 0x79c17d428d828a)) (q (w 0x79c3ec82fa9097 0x10f23ecc5970b26 0x1a22426c349075e 0x2146300884f8d3a) (w 0x1a12429c7af0cc5 0x1e2433146858d66 0x1ace11682a88cc7 0x8223c4c5bf0d1d)))))) (q (q (q (q (q (w 0x5ec0b5420982fa 0x215e190802290ab 0x17ca3ecc1570fb1 0x15b242cc6870d56) (w 0x214c25d485b8d2e 0x33c00448538a1e 0x91412582a890bb 0x1a66405869890bf)) (q (w 0x203417b48618afa 0x218e3c18256901b 0x86c0c5886583a2 0x6d40d148678b2e) (w 0x21ae15482af10d3 0x21b639a845f0e99 0x1754437c6a30b4d 0x634438c1430002))) (q (q (w 0x1aac3434187830e 0x21d63ce825690e7 0x148c43bc6850d2d 0x21ee0c581d090f3) (w 0x165c291885904b9 0x1a1c355865290fb 0x7342f182f890ff 0x16a42d380008bc7)) (q (w 0x16a63f386528b4f 0x15b2440c80b0cf1 0x17923cec25b0f3a 0x22162ff88838d56) (w 0xa62443c12708b5 0x222617b87d78fae 0x222e2cb85930572 0x5ac42b833f005d)))) (q (q (q (w 0xcfe085843682d7 0x215e37081370e49 0xa6a446c15704b5 0x742447c5970436) (w 0x16fc303489182ae 0x181e29f85808b7f 0x11fa449c0830fe5 0x1e84353489582ae)) (q (w 0x22662dd85f6912f 0x226e10d82af0e21 0x2164292489d841e 0x12442b6489f84ae) (w 0x188e3d786229143 0x162a3d7c5bb0c21 0xadc40648a38a7a 0x19f2406c5970b26))) (q (q (w 0xac42c7467d8f5e 0x207c12b47af8a7a 0x20262228808914b 0x1fc439a48a78866) (w 0x22462cb88909153 0x962455c3e50ab5 0x219a456c2f70ffe 0x220c343486782ae)) (q (w 0x148426788a28d0f 0x22be21682aa9147 0x19a2458c10d086d 0x12f4301867f8cfe) (w 0x1644128858a9167 0x226644c8656916b 0x22de2cb847f04ae 0x16442c582510ab5))))) (q (q (q (q (w 0x11fc2d4888e9173 0x16a623281570316 0x199245dc18b0975 0x22fe2f988bd8d56) (w 0x199a460c4cf0b21 0x12dc344c6890d3a 0x16fc14a48c38a42 0x1ee63dc81cc918b)) (q (w 0xaba441c8830cc9 0x20c3f748c78216 0x95a464c86d0702 0x40c38848cb82ae) (w 0x233e1f48590919b 0x163a468c0bf0dad 0x79c36848d3859e 0x7140f488d58dee))) (q (q (w 0x235635f88d491af 0x101c450c5931141 0x236e268858291b3 0x2da46ec48f0aed) (w 0x2b6056824d07ce 0x195425e838508fd 0x179c2db85b90cca 0x11940c581d10bca)) (q (w 0xf0c21e40b78b2e 0xe16268850e849b 0x5b21f3c69d0ca9 0xafc36d465582f6) (w 0x7401084028ccb 0x237e1f1830c8d3b 0x23861ba87cf07fe 0x238e00c80210735)))) (q (q (q (w 0x11942fd87890a4d 0x84200478984ba 0x1a1e343852691cb 0x10da473c33707fd) (w 0x41409848e986e2 0x11ec258850c91d7 0xc8420144b18396 0x23be1f1843691db)) (q (w 0x1e0c0e548f1861a 0xa3a479c25b0f07 0x21dc29248f5828a 0x23de29f88778ad2) (w 0x157247cc18b0e15 0x12e247dc577049e 0x19a428681cb08ea 0x16dc2dd86770bca))) (q (q (w 0x17f42ff86030b82 0x164c15f84d10532 0xaba2dbc18b0b2e 0x228c25b45fd841e) (w 0x228e29e85768cd3 0x1a9c286857d091e 0x12c247ec5930cee 0x16ec33b85e70cae)) (q (w 0x17d42fb85c10b72 0x164c248825b0be2 0xa1a258c1570b2e 0x60425345b9848a) (w 0xd7c21e45bb8aee 0x17c633f84ba8b83 0x185a2fac65504cd 0x185e182800110de))))))) (q (q (q (q (q (q (w 0x2cc0578029004e 0x11aa014c0df01c2 0x38627f80b389f6 0x195e108821910e1) (w 0x21be2c382510abd 0x99a47fc4630a65 0x8bc1574901845e 0x241616682aa9207)) (q (w 0x972483c3e50b15 0x1e0e0ab85970f06 0x164c26884410b05 0x115c18584589213) (w 0x11241ab843888af 0x242e1f4853088b3 0x129625284130aed 0x100a486c1810aed))) (q (q (w 0x1ffc17d48e791ce 0x88c0a147ff84b2 0xdd41be80928447 0x34406c8008921f) (w 0x23a6474843c9223 0x1e92489c22f0a75 0x18f435a49158a7e 0x24662cc8421122f)) (q (w 0xd2e1a5834f0c2d 0x10dc219804f06c1 0x246e0df814a869f 0x24762cf82c505ed) (w 0x247e124852d0ab5 0x12da490c10b0551 0x944153492389a2 0xc7c20149258492)))) (q (q (q (w 0x1484324868c924f 0x8bc299468d8c86 0x24ae10785349253 0x24aa2dec5bd0c69) (w 0xa0c0a5492b8a7a 0x24be0cf8902925b 0x1aee2cc86bb0c69 0x1ad2498c6b50b31)) (q (w 0x1aa62cc86a90d56 0x187c18246b58afa 0x11e43cf856c8c3f 0x1fc098479f8922) (w 0x1ae635c85989267 0x1f1a31ac6490c69 0x16fc35e4935833e 0x160a49bc5990536))) (q (q (w 0x18542fd4897912e 0x166412c86bd0bf7 0xffa49dc0bf1273 0xff249ec3fd003e) (w 0x101449fc93d0652 0x1ec63d885989283 0xc124a1c49108f1 0x1aac498461b8c36)) (q (w 0x1aae14c85ff8bfe 0x162a4a2c49b0aed 0x187418249478a96 0x14ec124855e8c3b) (w 0x5d424c49498a62 0x190a4a5c47908fe 0xf8c21946438c92 0x2536087843c8c93))))) (q (q (q (q (w 0x108a2ffc5ff052d 0x3bc48bc599122e 0x2546189838a929f 0x4c24a9c31f07f9) (w 0xc3c1c74955810e 0x235617988d492af 0x1d72437c3e910dd 0x16843ca49598b4a)) (q (w 0x1f2e17387ca8f2b 0x24adc2e904ad 0x16cc00045b18b62 0x16ae2d580008b67) (w 0x50a000c5ad0001 0x17640a145ad8baa 0xc1630c83048287 0x172a2ccc6bd0b31))) (q (q (w 0x18542e745cb8c2a 0x1756351864a8b9f 0x17722e1c6a30b85 0x1a8c2ef45d98d46) (w 0x16ae35285aa8bbb 0x186a182c6a50609 0x19d400045df8d2a 0x16c632385b08003)) (q (w 0x16ca30ac6470c39 0xf8448f45b38c12 0x186617788488c13 0x1f4a30dc34d12a1) (w 0x64133461d84c2 0x192e15b82f68c8f 0x14ca33ac34d1231 0x68a34ac3cd0156)))) (q (q (q (w 0x2942fa46a3809a 0x2a443546a5800a 0x1ec428746bd800e 0x246640383909093) (w 0x14ea485c3df1215 0x13aa48fc53307c2 0x10924a8c58f037e 0x110407785830fd6)) (q (w 0x334004495d857e 0x1ec4285495f81a6 0x258640182fa8f63 0x14ea4b1c0a50799) (w 0x1240d1496588c6 0x143c440857e92cf 0xbec3c7856c92d3 0x25ae1d785348f1f))) (q (q (w 0x35c200496d841e 0x83c1d7896492df 0x23fe10788fe92cb 0x21224b8c2cf0b21) (w 0xf1c201484989a2 0x25d6192840292e7 0x25de290884f0c4d 0x11e421086430cb1)) (q (w 0x24b232cc34d0626 0x200c17b497984fa 0x1abc30982fc92f7 0x142c311838a8d5f) (w 0x197e30a865e92fb 0x14824bfc5b30cc1 0xc3c4b7498190e6 0x12dc33f863292df)))))) (q (q (q (q (q (w 0xd34189846507da 0x42c21c4983876e 0x25464a8858a930b 0xffa4c3c5550b15) (w 0xae43584989875e 0xb143f289089317 0x2ac35247e58b2e 0x208e0758822931b)) (q (w 0x100a346c68d0841 0x32c1ff498f8036 0x113c228830c9323 0x26562d786729327) (w 0x15f2483c3e3120d 0x2941e8499789a2 0x10024ccc40107fa 0xefc298499b8196))) (q (q (w 0x154c299499d8aa2 0x26861b98360933f 0x10024bac0d912e9 0xc6c1fe49a3861e) (w 0x265e29f8996934b 0x269e087835f0871 0xaaa4d4c53d0a65 0xc9420049ab859e)) (q (w 0xaac1238238935b 0x9624d8c2af135f 0x8ac29949b3841e 0x3fc15549b58aa6) (w 0xfb24dbc19f01ff 0x2ac35e49b98626 0x142a4dec3cf1377 0x26621cfc39f09ae)))) (q (q (q (w 0x22e226bc3090636 0xd8421c49bf89c6 0xf3c00380a91383 0x118c4d449c3869e) (w 0x271616b814a9353 0x1ebe3d287af05ed 0x111e22584470619 0x162a4e3c31d0801)) (q (w 0xd2433449c989c6 0x19a621b8439075e 0x272e13382450475 0x4c4200805d12ad) (w 0x104c207830c92af 0x106c20c830c939b 0xf8c1ba87808833 0xc2425088fa8837))) (q (q (w 0x273e125814a8f03 0x5a24e8c2b905ed 0x123400e817b04c6 0xb5c2c841698802) (w 0xb4c2c749d389be 0x29c11c49d58aae 0x6424ebc2a70556 0x14822eec5ad0bba)) (q (w 0x99a4ecc6b7109e 0x9442ae49db845a 0x277611680088abb 0x1aec4dcc3b71371) (w 0x277e2b985328d77 0x27861178199054d 0x139c4f1c2030a35 0x27960df858e89cf))))) (q (q (q (q (w 0x279e1bd83730865 0x27324f4c449128d 0xc324f5c3c313ce 0x8bc15449ed86ea) (w 0x153c115853493df 0x27344f589e893e3 0x27ae08582aa93d3 0x251c2c682d908a9)) (q (w 0x13942c649f38a96 0xc34271894693eb 0xf061e0880913ef 0x133234ac6950a61) (w 0x15542dd49f988c6 0x137c2c649fb8612 0x20244c3830c93fb 0xc2418c8998930f))) (q (q (w 0xc16182862093ff 0x188616e82db0295 0x16ba500c30908a9 0x11ea501c1ed03e2) (w 0xa9a0a9c49502a6 0xdc446f4495859e 0xf1c06883fe940b 0xefc2a68530940f)) (q (w 0xf24086843c9413 0x28361e383fe9417 0x882507c2470469 0x63c25e42218bde) (w 0x17be1ee83d0831f 0xc7c20080a512a5 0x2a40508926863f 0x26fe18589be92a7)))) (q (q (q (w 0x13aa508c3770619 0xedc1f74a138616 0x1046208899a942b 0xa624cdc7c70551) (w 0x16142bb4a178c0a 0x1e6e3cd856c9433 0x15da50dc37b0b19 0x163250ec58b0836)) (q (w 0x18ac3354a1f8aa6 0x26064c0862e9443 0x162a511c0d7050d 0x16544b44a258ade) (w 0x289e077842292d3 0x7600e80a50011 0x1002514c0d50261 0x66c1554a2b8642))) (q (q (w 0x100c1ca843c945b 0xafc2c14395878a 0x28c60cf82ae945f 0x16b233ec67d0709) (w 0x1f2a519c1e103c6 0x50a3ebc2b90fae 0xaba0f0c1e103c6 0xaaa51ac2ab048e)) (q (w 0xf742984a378202 0xb641554a3987ca 0x28f61ee83cc9477 0x216a4b1c3dd12c5) (w 0x24644dc485b8c5a 0x8ac15349198626 0x290611982a8947f 0x1e3e0f484910f1d)))))))) (q (q (q (q (q (q (q (w 0x153e115854f0a65 0x290e15580a7054d 0xba30cc0ef0c31 0x1c92074c0e902fe) (w 0x291615882cf05f2 0x291e19080770735 0x19a2524c809086d 0x1482334c8bd10e6)) (q (w 0x92411c487f90fe 0x2936267850e9497 0x14f4290885904b5 0x7420048598aee) (w 0x23bc1ff4a4f87fa 0x11fa477c0a3014e 0x294612d88999132 0x1ee2529c5ed0399))) (q (q (w 0x1d823dcc3850316 0x248c3b14a5590b2 0xdbe1b783aa94af 0x23aa478c8e911e1) (w 0xafc3b148eb819e 0x21b422388090dc2 0x296e436843914b3 0x22b62cb85931159)) (q (w 0x6ec52ec24705c9 0x298615b88ac94bf 0x22400c80105f5 0xf7c4f64a638146) (w 0x8d24f6c43d0872 0x299629d85310492 0x299e13c83030281 0xca2534c53b0ebd)))) (q (q (q (w 0x100c1ff8a6b866e 0x24537c3c514db 0x13fc03e8081025e 0x29c628088a910da) (w 0x1d7a539c17b02dd 0x964107853b1136 0xbec30587fd1137 0x7740ef83030e4a)) (q (w 0xfec21e805114e6 0x13fc07085970b26 0x4c406b87010172 0x21b447580090212) (w 0x29ce28088a914e2 0x149c43985f304b1 0x2e42cb889d14eb 0x29c409880d70e02))) (q (q (w 0x13ec3ad84651152 0x29de28084ff0eb2 0x66c388821b14e9 0x1d7c1d7846514ee) (w 0x1d642cb877d07fa 0x2e427d875b09fe 0x42409880d70e02 0x29c443688eb0012)) (q (w 0x29ce53985011152 0x228435085fb1135 0x23a402889cd0ec2 0x29cc20283f7087a) (w 0x4c405c80d70e02 0x3842cb80090212 0x13d43ae84ff0eb2 0x22a44368a7111d6))))) (q (q (q (q (w 0xf0c29d489b8a02 0x86c53ac75f14e7 0x92429d4a77841e 0x77253cc3c30a62) (w 0x165c12b814d0606 0x38453b880d0e4a 0x1c4407580fb0dc2 0x226c06a81310216)) (q (w 0x14044368a711152 0x163c18e880894f7 0x148c1d7853d0806 0x14ea53ec4650a4e) (w 0x29fe1e18a79046a 0x19fc28783831245 0x134414b86031082 0xe0e2cb8593057e))) (q (q (w 0x6ec180855705c5 0x279c45c858b0b22 0x229c40483610616 0xc740ef83830ec6) (w 0x1cd434e840303ba 0x3ac00184f50eba 0x1c4453b80fb0dc2 0x94c53f875f08ca)) (q (w 0x226c06a81310216 0x21b44548a7111d6 0x1d6427d875b01c2 0x29ea1c1c50109fe) (w 0xebc293868f0bf6 0x29fc3af84650706 0x1d64070825314ee 0x23ac27d875b09fe)))) (q (q (q (w 0x354098810b0e22 0x21b453888a91136 0x203439243838a02 0x99c0ee820f0606) (w 0x3ac1c1870102c6 0x3ec370810b0e22 0x22a444d80d50262 0xe0e280886d14e2)) (q (w 0xc74453c0e70839 0x100c1ff83e50ae6 0x99c11d83c30a62 0x13443b149e781aa) (w 0x19fc42784b914fa 0xa6c23286030c02 0x1c0453f8a770ebe 0x6940a481b513ce))) (q (q (w 0x1c441c1818503ae 0x35409880eb0216 0x29c4475889b0006 0x22a43ac875d0eb6) (w 0x13fc27a84fb10da 0xe0e2cb850101c2 0x1ffa44dc19b1361 0x21b23ffc5970b26)) (q (w 0x19f43e54a718ff6 0x21143b0467d83ea 0x9144f347cb8b26 0x173c350484584ce) (w 0x119444c825c94f7 0x29f60c5875a9133 0x1002540c4f90eb5 0x2a0e19088ed07ba)))))) (q (q (q (q (q (w 0x1c42479c59711e5 0x118c25e4a8594fa 0x7840c485b0950f 0x184c2df82f50532) (w 0x22dc32d82190422 0x55c2cb859308fe 0x29dc4528296916f 0x1d640ab88b708c6)) (q (w 0x165c201830f064a 0x1c0445483830dea 0x99c38048a58016 0x8e245bc20f0436) (w 0x29de15582af0596 0x2932544c4f70eb1 0x11b43ae84cd0742 0x29362c984f709de))) (q (q (w 0x734442c8850529 0x99c134823a9517 0x1dfc0ab81ce951b 0x13bc27b875d0eb2) (w 0x2a3e1c186f50b2e 0x272a548c31b0619 0x39c3c84a938caa 0x1dfc2db8763128e)) (q (w 0x1f3c18683770746 0x10041cd83bf0836 0x1bd409580eb0806 0x286c2c743a38706) (w 0x14b4406872505fe 0x1d8250dc20f01d6 0x101429e854b0f2a 0xc3450d83ff0a62)))) (q (q (q (w 0x286e3ae812b133a 0x286a54ac2bf1211 0x11ac3ae83a30632 0x18043c68471095a) (w 0x62c2cb820f0536 0x1d8c07583830dea 0xa6c3d086a7152a 0x165c54985f5041e)) (q (w 0x1b843a6804f01d6 0x62c238875d01ee 0x2408387110dea 0xc661c1812b0ff6) (w 0x1dfc0f4813d0e49 0x159a1d1c3830dea 0x152c50dc7610f0e 0x2a562c985330a7a))) (q (q (w 0x223c3af85b70ec6 0x1f9c3c6829b041e 0x55c0e585e50bce 0x62c23583190e02) (w 0x1bd40758597095a 0x41c38880f70dc2 0x1d741d183830012 0x225a18cca8108e2)) (q (w 0x164c30c8441057e 0x5640a88870911f 0x1d64279831882b3 0x11ac534431989fa) (w 0x1bd43ac84ad0b52 0x3ac3808a810706 0x100c18783830bea 0x233405380a90256))))) (q (q (q (q (w 0x115218cc31912a6 0x16a62c7858d06f6 0x148244bc533053e 0x5aa428c29910a2) (w 0x14f4428416b8506 0x165c2c8858b0562 0x16dc3eb885690a3 0x62c1d185970b26)) (q (w 0x1d822dbc3830dea 0x163c2a587d78f1e 0x48409183d10e4a 0x165c2c980fb026e) (w 0x2142090c3830dea 0xe6c23287cf1422 0xf0c218842d0ebe 0x16dc3b181210222))) (q (q (w 0xc07587110316 0x23b41d78a83000a 0x1bd41908401080a 0x1d7427c875b0706) (w 0x4ac27e875909e6 0x29142c841218632 0x133c1cd836306e2 0x2104288850d073a)) (q (w 0x1e54350869f0c26 0x14f42a587610f0e 0x1d642cb8593112e 0x16de07c810b0746) (w 0x61c04580af01c5 0x124c23a82c7039e 0x143425b84bb1212 0x210433f86a70a1e)))) (q (q (q (w 0x190431d85ed0b9e 0x164c1a484270c8a 0x109e26884050b2e 0x14f4299822f02d5) (w 0xe1433c880b0afa 0x109c1cd839d0f22 0x4ec09e86d70d96 0x210c26887e50e4a)) (q (w 0x1d3437085b70ec6 0x48408580f907a2 0x11ac3ae87590746 0x13e427984fd0eb6) (w 0x10041d784050dea 0x2c1908a8311da 0x4ac18c8003000a 0x4861c1859301d6))) (q (q (w 0x72c12e81850bf9 0x1c4447e87930ffa 0x1344258888f0ec2 0xe8c2cb84f90eb6) (w 0x5ae1c186f502ae 0xe8c3b084b11501 0xe6a18cc3830dea 0x27341c28355073a)) (q (w 0x13e40b5875b07f2 0x1c0418c83a30b26 0x5ae09080b901ae 0x5aa18cc3490735) (w 0x96c37085f71082 0x354004870102ae 0x165c05c80cf01ae 0x4c43a683830dea))))))) (q (q (q (q (q (q (w 0x5ae3b181211086 0x1fe41de837d08b5 0xd740c28439087a 0x2e406a800911e6) (w 0xe040ab813111d6 0xe8c1c186f50242 0xbec392813702d6 0x164c12d87fd0c16)) (q (w 0x1c040ab83a30b2e 0xe0c37a81210f92 0x5ae09081310172 0xc160318305062d) (w 0x1c0218bc1e91001 0x1492213c1210f92 0x17cc10d847590e6 0x119419e8a548afb))) (q (q (w 0x1d6c40481570962 0x13e437a83a30ebe 0xebc1fb83fb0736 0xd741268439087a) (w 0x5ac09083830b2e 0x1d8219ec0b9084e 0x682258c3a30962 0x164402982cf05ba)) (q (w 0xe6c20d837706f2 0xde61fc89cd06aa 0xc1c17f84550b1d 0x27ec09b854b0b76) (w 0x16de2f681ca87f3 0x11fc44e865b030a 0x165c3af846510fa 0x109c0ab80b90242)))) (q (q (q (w 0x5ac4fd8999061e 0x14144ff85bb0a7a 0x12c41bc83f908e2 0x14140908383095a) (w 0x1b2c0f5816b08e2 0x55c18b8725027a 0x164c2cb84270172 0xe0c37a8a81067a)) (q (w 0x5ae06780d50012 0x4c218bc21b04ad 0x1d62090c12102d6 0x486090816b89fa) (w 0x22ca19ec3830de9 0x13cc3ae437988ca 0x27b2090c12107f3 0xce420044278f9e))) (q (q (w 0xf0c45245fd8682 0x1e8414b821b0ebe 0x164c15b82f90c16 0x1c4453880eb0b2e) (w 0x21b407d86e10216 0x2a3c3ad47e584a6 0x19c2cb81cd0316 0x48437a87350d96)) (q (w 0xc943ac48018706 0x1bd40a681570046 0xf0c52648518706 0xd5c4fc487d8862) (w 0xffc18789cd08fe 0x1d643c3887d0806 0x6140c5875b09ee 0x42c38883830dea))))) (q (q (q (q (w 0x143c267851110da 0x1cd409e86cb0742 0xa6a43ec3a30b26 0x5e4428887d0cae) (w 0x143c0d88055004a 0x19dc04780910a22 0x1e4c3f383e70b92 0x20042f285e70bd6)) (q (w 0x4f436580670742 0x164c1d187e50e4a 0x3ac1c186f50b2e 0x42c3888a710016) (w 0x4c407d86e10e6a 0x11aa012c12110da 0x1d7a0bcc4f109de 0x55c05b81b194fe))) (q (q (w 0x13c43ad875908d6 0xe0c37a886d09de 0x19c12987350e22 0x21b408583830dea) (w 0xadc44447e58e6a 0x1f94365813d0e4a 0x1c4407585970b26 0x21b407d86e10216)) (q (w 0x62c277875a8fcb 0x943ae87e51003 0x42c38883830dea 0x96090886d0262) (w 0x1c441c188010de9 0x1b5a3f2c86d0216 0x22f432948018272 0xe241c3847f097a)))) (q (q (q (w 0xf0c3af80b708ca 0x1bd4436814d0d3a 0x11ac42280b78706 0x13c43ac84ef0eb6) (w 0x42c39a87110fca 0x19221c3c86d14e2 0x1c94139841d0992 0x203418e80e708d6)) (q (w 0x100c1ff897513ce 0x99c1e18227041e 0x1f5c39243899396 0x165c2c9826904da) (w 0x73a264c3830dea 0x1b2c2f6864980ce 0xa3c450813d0d42 0xe0c37a85970ec2))) (q (q (w 0x222a329c3a30e6a 0x162c2668763030a 0x27342b9872509c2 0x13240a5865304e6) (w 0x5840a6875d01ce 0x8452784050eb2 0x59c34e83c308da 0x132643687110712)) (q (w 0x13243ad818b016d 0x1a743ac8431085a 0x1c041c3838902ce 0x1c4439a86e1004a) (w 0x29c407583830dea 0x4c408480fb0216 0x140a012c12110da 0x21d445040b78706)))))) (q (q (q (q (q (w 0x921c3c5970ec2 0x96090886d11d6 0xc34202831b0ef9 0x14d429e83e90ad2) (w 0x164c3b08259041e 0x35c38080b90b2e 0x48443688e9086e 0x14d21c4c0250256)) (q (w 0xc6c18683e90fa6 0x1e341c489cd0efa 0x12f433686670bf6 0x35c53f846308d6) (w 0xa441a488e9086e 0x1d6c1c186f50316 0x24095843d06be 0x21b401280cf01aa))) (q (q (w 0xafc37343898242 0x1f9c25d829509a2 0x9642fb85f30cfe 0x2924223876309e2) (w 0x2e443685970636 0xe0c37a818b0256 0x35c380875f0436 0x4844e683fd004a)) (q (w 0x1d640ab88988863 0x27341fe830f0862 0x2e41c186f50b2e 0x35c380875f0436) (w 0x16343b14431804a 0x10142b487cb0a7a 0x1d6452c831b07fa 0xa5426784650562)))) (q (q (q (w 0x1f9c34b84bb097a 0x17dc2f987fd0cfe 0x86c218876104b2 0x164c0c583890ebe) (w 0x2e41c186f50b2e 0x23a421b80d70e02 0x10f41af875b0692 0x33c06a80090256)) (q (w 0xe26090886d004a 0x242c3be848708d5 0x1c94167845b07c6 0xac40938239115a) (w 0xabc155820f048e 0xd7c02883890e22 0x21b421e843711d2 0x35c380812b0172))) (q (q (w 0x9406780d50012 0x55c3c443898242 0x91411c44318b2e 0x9406780d7088f) (w 0x48443683890786 0xb3c30387628993 0x202c30582f70e4a 0x165c2c985f30ffa)) (q (w 0x127c0a544e18562 0x159a24fc80905a6 0x1d8c29f86070d32 0x534246848f093e) (w 0x164c3b084e104b6 0x10fc158886d0b2e 0x92c17f8286893f 0x161c2ae4653921a))))) (q (q (q (q (w 0x138444687588abb 0x1bd42cb8761093e 0x1574329843f0706 0x1440cb846f0872) (w 0x132415782a9033e 0x1c0409580cb0172 0x33c06a800901ae 0xef401283fb07ee)) (q (w 0x21b41c483c30ebe 0xb7402d449f8242 0x6143b180530892 0x1f9c40582950c0e) (w 0x194c3b082590be6 0x164c21f842b0aba 0x4f409b886d0b2e 0x86c15888ad0e4a))) (q (q (w 0x962264c7010ebe 0xa5430084e18fc6 0x10e41af875b0316 0x21b42cb82b10992) (w 0x1d7c10d83830dea 0x12740b444c98e02 0x15ec45c876282d3 0x12ec14a8525099e)) (q (w 0x17cc33f87e710e6 0x1d640b482590bee 0x1d6c237818b0862 0xd241ac835f061a) (w 0xe0c37a85970872 0x354004812b0172 0xfec1fb83af019e 0x127c388821b077a)))) (q (q (q (w 0x21b41c483c30ebe 0x48401280d70e02 0x6e40e0805282d3 0xd7e27887588383) (w 0x1bd43ad84eb0862 0x14fc3b184490706 0x9642f988730a4a 0x86c1d785970172)) (q (w 0x35c380849f0e22 0x7041e1875f0ec2 0x21b41c481690856 0x33c09080d50012) (w 0x1b821fdc0250256 0x16c09e872514c2 0x7041fd84c300a6 0xfdc1de84c90b1a))) (q (q (w 0x4ac06780d50012 0x112429e842b0196 0x149429f8763089a 0x2e412c85f310e6) (w 0x1c4410d83af0b2e 0x9406b8701093e 0xe241e1875f0ec2 0xfee0b4812110da)) (q (w 0x1382218c2b91159 0x296c14a44e18b2e 0xc1c1be8053030a 0x10c4392813708b6) (w 0x962029c5970ec6 0x1ef437344318b2e 0x52c13e872514c2 0x15dc2c684a10382))))))))) (q (q (q (q (q (q (q (q (w 0x21cc292853d121a 0x113440484310be6 0x1384307860100a6 0x13240b4842b07f6) (w 0x1d7c24f87110436 0xebc1fb83c3077a 0x21b42cb85930712 0x4ac05c83830dea)) (q (w 0x35400480d70e02 0x48401280cb019e 0xae415f8856804b 0x15d4470851a80a7) (w 0x10d43ae83ff0ec2 0x133c26883af0a7e 0x149c29181df0692 0x213c0e684bd0972))) (q (q (w 0x180c30084150cfe 0x4b402e8597052a 0x62c4368025025e 0x48602983830dea) (w 0x83c45b80190be9 0x9409783830242 0x2212090c75908ca 0x48438088910436)) (q (w 0x1742cb818b00a6 0x1d641c186f5004a 0x12f442685268243 0x22442f288bd10e6) (w 0x23a4443416988ca 0x8e41e288b111de 0x61415782ab048e 0x4b402e870102d2)))) (q (q (q (w 0x1d7c1c186f5004a 0x6c535416990da 0x1c921c4c40307fe 0xaac15882ff05ee) (w 0x1c4409685970b26 0x1a3c30987630242 0x4bc1c483af0a4e 0x1d7c3ac8465004a)) (q (w 0x1c94139876087f7 0x164c17b86070863 0x15d428d44358b2e 0x10d42bd85690ec2) (w 0x1d74200843f080a 0x134400d8439084e 0x240dc81b30692 0x1240d184bd0972))) (q (q (w 0x1a5c35383fb030a 0x1a2c34286130cfe 0x164c0b485270d1e 0xf141d78383025a) (w 0x12b4012812f0712 0x484388875908ca 0x5a643687630ebe 0xabc154804910d1)) (q (w 0x4843888169041e 0x9409683830ebe 0x1c92090c4ad0ec6 0x13bc3ae87bd05fe) (w 0x1c0444887930c16 0x124004801904ce 0x83c15782a9030a 0x4b402e85970b26))))) (q (q (q (q (w 0xf143ac83830dea 0xe241e181210eb6 0x5a64368025025e 0x1c040ab88631121) (w 0x1bd402e859704ce 0x6140b487590706 0xf1402480090032 0x94097886d0712)) (q (w 0xf0c1e2844687f7 0x21b4012812f0712 0x9dc47b8760884f 0xfec21382250296) (w 0x2400d8401080a 0xebc2c980490332 0x1d6c3b1875f078a 0x4bc1c483c30242))) (q (q (w 0xfee0b4886d004a 0x1d7420084050f29 0x269c00484ef0036 0x1a5c3538607087e) (w 0x164c29f85250d0a 0x1d7c1e283af0eb2 0xaac15881690ec6 0xf0c090875b07f6)) (q (w 0x4b4436812f0712 0xdec2664169804a 0x23ea1abc3570872 0xd5c18689cd0bfa) (w 0xfec0b4876106af 0x1d6c23683bd025a 0x4bc1c483c30242 0x1d6a0b4c86d004a)))) (q (q (q (w 0xf0c236812106ae 0x21b41c483bd025a 0x227a090c025025e 0x1bd42cb81570436) (w 0x644e543578706 0x14fc1ab43fb9526 0x22140e843578ec2 0xd5c0908185084f)) (q (w 0xfec38081570436 0x1d8c0b4871100a6 0xe0c37a805d0b2e 0x1d7c1e283af0eb2) (w 0x9409783890786 0x10144d1412190da 0x12441c3847d02d3 0x17dc3d384ef0eba))) (q (q (w 0x1d8443382570eb6 0x1d640ab805d0b2e 0xfec380821b0dea 0xf0c3af8383078a) (w 0x21b4012812f0712 0x17f445143578e22 0x21cc18689cd0a4a 0x95c3ad85f308b2)) (q (w 0x4b402e859710ce 0x1d640ab83bd075e 0xfec380821b0dea 0xf0c3af8383078a) (w 0x21b4012812f0712 0xd5e09083570e22 0xbe41c3c1e70d95 0xb3c004872500e6)))))) (q (q (q (q (q (w 0x1644025860d0562 0x112427184390cd2 0x1bd409685970b26 0xaaa1fdc86d0706) (w 0x12c02484390aba 0x10042bb801b0012 0x4b418689cd0bfa 0xe241e183c5077a)) (q (w 0xd5c4368025025e 0x140c23283fa886b 0xe0c21a84590eb6 0x1d7c1e28759025a) (w 0x9409783890786 0xfee1ab886d0242 0x116422489bf0a05 0xe241e18383025a))) (q (q (w 0x21b40908025025e 0x11340a0443587f6 0x6c1b084110872 0x94096800300e6) (w 0x111e21a886d0242 0xaa426186090b19 0x150c3d144598556 0x5440d6836d0a82)) (q (w 0x73c28685110a4a 0x1e4c3428841041e 0x6143058611055e 0x1c940f485e305f2) (w 0x2dc22c82b1059e 0x165c2c9875d0922 0xe0c37a812d00ba 0xf0c3af83af0eb2)))) (q (q (q (w 0xfec3b083570242 0xef421a830d065a 0x94097886d0712 0xb5c104851a816f) (w 0x12421c82ab0b12 0x111c004806f0096 0xd5c1e2812d0706 0x17f43e780b709de)) (q (w 0xe241de8435061a 0x484012812f10da 0x68c30487d4835b 0xb3c15582a90092) (w 0xfec05b84ef035a 0xe0c1c4812106ae 0x2de012812f025a 0x2da090c049034d))) (q (q (w 0xaac38841ad89e2 0xffc18d88f08413 0xe843f743578806 0x8f410f887087f7) (w 0x87e29e855b0a4a 0x1c4410f82ff0b19 0x133c26a80271356 0x14442878091092e)) (q (w 0x1e4c43985c90cee 0x1d840e785e50bd6 0x104c0a686d70282 0xc6c200848d0822) (w 0x2024224844d0bfa 0xc402e85970b26 0xe0c37a81eb0092 0x1bc36583fb0ebe))))) (q (q (q (q (w 0x6b43ae8003000e 0x10f41de83af0872 0x2dc27b846f0eb6 0x21b4096804b049a) (w 0x822018c025025e 0x73446d818b0562 0x1a0c33c85ed1016 0x1d6c0188763070a)) (q (w 0x164c21c843f09ee 0x21b4096805d0b2e 0x7ac024804b016e 0x1b2c1fd83830dea) (w 0x1d74001800700de 0x2a2a018c025035a 0x13dc3ad42098b2e 0x22dc104818b043f))) (q (q (w 0xf0c3af805d00a6 0x1cc36581eb0032 0x2dc1ab83c50012 0xc4436812d025e) (w 0x1bd40d6875d004a 0x14fc21840538706 0xac4292823905f2 0xabc155820f048e)) (q (w 0x17b434281cd030a 0x143434186770c26 0x11bc268848d091e 0x14c38884f70eb6) (w 0x1742cb85930ec6 0x641e1875f075e 0x1cc36581eb0036 0x2dc1ab83c50012)))) (q (q (q (w 0xc4436812d025e 0x1bd40d6875d004a 0x289445c40538706 0xc34404843906e6) (w 0x64237848d0bfa 0x14c27b89ad0036 0xf0c1de83c50012 0x21b405b803106ae)) (q (w 0xc6012812f025a 0x55c10d8687039d 0x1af423287010e22 0x2ac0f5875f0bea) (w 0x1b2c3ad8759078e 0x165c19e875d1192 0x20c03d805d0706 0x100c1d784fd09e6))) (q (q (w 0x9409780310732 0x14c1ca800880a7 0x1fc097812d09f2 0x9601280310106) (w 0x14c2018c41d07fd 0x113421c40538a96 0x13f435240b781f6 0x10f2097c43d0156)) (q (w 0x13e445441ad872e 0xf7c21c431b804a 0x36a1abc94d079e 0x50206dc003000e) (w 0x1b407a80890226 0x406485c50ba2 0x164c17d40f58b56 0x12ea089c3a30b2e))))))) (q (q (q (q (q (q (w 0x44c30588471182 0xd241ad875b0316 0x1b843b1844d016e 0x1f0c45482b70572) (w 0x44e1588025067a 0xa407180950b61 0x544269808b0286 0x1434288806300be)) (q (w 0x173c42081cd0396 0x2284350869f0bda 0x101c24885970b26 0x1b843a283a3067a) (w 0x1b2c09d86d7026e 0x1d6427c875b027a 0xa601288a909fa 0x86c3c68a950ebd))) (q (q (w 0x72c3c185e7041e 0x9cc3808157017e 0x1d640c580290ec2 0x13e427e875b08d6) (w 0xafc15d82bd0ec6 0x4dc09d86e10dae 0x22a42cb81130e4a 0x943a283a3067a)) (q (w 0x44e410875e812b 0x12c43c1820f0436 0x1d6c23587590316 0xcf445484f909fa) (w 0x4ec36b80bf0746 0x15fa1ccc0250e8a 0x55c29e81cb0fea 0x13f423587590a66)))) (q (q (q (w 0xe8c19e85970b26 0x22a427c875b09a2 0x1e0c0b543fb804a 0xe8c218c0251152) (w 0x1d7a21ac33d0316 0x10d4107821b07f6 0x22a427c875b0316 0x1b5c05f8095067a)) (q (w 0x1d8c01287450276 0xc6c3ad43998732 0x165c0e583fb8316 0x1f7c3058793067a) (w 0x10d62c980950746 0x22a421a815702d5 0xe64392833d004a 0x3d409843998e02))) (q (q (w 0xcc00680eb0136 0xa540e5829900ba 0x107c3f88597039a 0xe6419e80250f86) (w 0x182c3d0879305e6 0x164c04a83a30fbe 0x4be09787f281eb 0x22a407a818b1501)) (q (w 0x4ba07ac33d004a 0x22a41c1812d0106 0xcf2097c0250f86 0xe5c09743fb87f6) (w 0x1e52097c0251152 0x152c3b08397880e 0xf3c3b185330a7a 0xf7c3ac846b11b6))))) (q (q (q (q (w 0x10e421e84fd087e 0x34c066800906ba 0x4bc18d81310eb6 0x202c3c6829901d6) (w 0x83c2f285e70fce 0x165c2c98209039a 0xe8c19e87c31152 0xe6404a80250e8a)) (q (w 0x3d4392813b0dae 0x29ec06f412f87f6 0x1d843c384070aca 0x1d142c980b104e6) (w 0x4dc3708399004a 0x3d4392813b0dae 0x1d840d4802881bf 0x37c13782730296))) (q (q (w 0x83c13485330a7a 0xfec07a87250732 0x22a427c84fd08d6 0x16c3fc4029804a) (w 0x1f0c3f883830342 0x14f41cb405b804a 0x704139858d0ec2 0x1d8c3f6805b05ba)) (q (w 0x1e843c686a711b6 0xf3c01482950c02 0x10f4004843f07be 0x4ac06980cd0872) (w 0x1f0c2cb85930172 0xe6404a82910e8a 0x4ec36b813d026e 0x1741fd80f50e4a)))) (q (q (q (w 0x1d6427c875b025e 0xa601288a909fa 0x1e3413988d90ec1 0x4c407582990c02) (w 0x165c27e87590052 0x25401287451152 0x1c9409d86d70732 0x4bc02e83fb01ea)) (q (w 0x21c405880e28053 0x54404d84d50116 0xa5414c84bb0a22 0x16fc42388410396) (w 0x1a5c34f85ed0b9e 0x1e1c20388a10d42 0x13f43ac82730ec2 0xa41a4835b0eb6))) (q (q (w 0xfec097806300be 0x4f437086d70d96 0x3d439281370276 0x1f0c45485970b26) (w 0x943a283a3067a 0x15fa014c399012a 0xf7c1e7405b8d32 0x98444981308117)) (q (w 0x1f0c08588a9045a 0x11ac2994095804a 0x13f41e7886f01bf 0x52c21c83df04ee) (w 0x68c066835d129a 0x178c02e831b0262 0x92c0c281b50e4a 0xaa415782b105fe)))))) (q (q (q (q (q (w 0xe0c2cb8593012a 0x42c1d1833d1152 0x943e180290e22 0x83c0d182ae812b) (w 0x1c9414387ff028a 0x10c2071c2ff0496 0xaa4155820f030a 0x2e407280db01c6)) (q (w 0xcf41c1831b0262 0xa4388810b0746 0x25438080250f86 0xaa405581ac81c7) (w 0x1f0c01487110216 0x1fc445480830fde 0x1f640b54029804a 0x1b2c01482ff0e4a))) (q (q (w 0x22a4071805d00f6 0x2543808025067a 0x55c3ac40298eba 0x38e29a875e812b) (w 0x9445484f30051 0xa60e1814a804b 0x21c207ac3370655 0x148a02ac05500ae)) (q (w 0x152c494405788ca 0x133414e8234825f 0x162c2c68371048e 0xa74266416b89ba) (w 0x6862c5858d0856 0x10e20d6c589115d 0x130c0d6858f053e 0x1a543e981a10982)))) (q (q (q (w 0x14c4055816b139a 0x5ae51c854b0a66 0x52c26f82d70b19 0x5ac48687d3048a) (w 0x152c29985310156 0x686189838e82d7 0x7420d6c3a10a21 0x1bc437d41c18bd2)) (q (w 0x55c40242098dda 0x25604a8700853b 0x2218dc2f10e01 0xb14370432b820e) (w 0xd6e46586f4867b 0xa1a1c1c59d0a15 0x23142cc43978196 0x6442d885e08733))) (q (q (w 0x133c21f89708323 0x61407584bb084a 0xb3c2cb82a70552 0x77427f816e8747) (w 0x10b41ef83d082df 0xe14311838c87f7 0x236a215c3a1069a 0x10c616284410d5e)) (q (w 0x10d62c683e90ab5 0x21e42b344478b22 0x165402d856688db 0x125e0c9814a80b7) (w 0x10ae2cb85950855 0x16e268849100b5 0x127e299891f0f99 0x1c92258c0810011))))) (q (q (q (q (w 0x1f425844c18276 0x130e07389908963 0x6600c808502d9 0x132615781b50551) (w 0x1c2a270c0ab0879 0x92c15345418f82 0x137c21a89d28a87 0xb5c4eb443585ae)) (q (w 0x15ee1ef83cc8abb 0x10f4474808506c1 0x16ae467855a8b27 0x68c1bd84f509d5) (w 0x17163ea858f0b1a 0x6e427584f50345 0x171418583e90b22 0x17464f2858a8b9f))) (q (q (w 0x178626082e70e21 0x52a2f1c267045a 0x9ac26086ef0992 0x17a62f1825f04ea) (w 0x17a42f08497055d 0x9d413585e304be 0x178425881308bc3 0x178e17586f48bc3)) (q (w 0xba438085e10982 0x150a2f0c0e50982 0x5ec0ee4543848a 0x4ec40d45e982fa) (w 0x15662d585588c07 0x1d6c37084310e99 0x15642c687630eba 0x3242ca810b1202)))) (q (q (q (w 0x6ec0de81330e22 0x13d40ee84fb03be 0x178426082e702c6 0x10c6301827904d6) (w 0x10c42d5c8150e21 0x4b42f084c105ce 0x130417586f50bc2 0x178631d84288863)) (q (w 0x9d413584310295 0x64c2f144318c06 0x9ac13a84310296 0xb9c38884c10c06) (w 0x39c527426b8982 0xa8c00482670042 0x9d6064804d0206 0xca2218c1f90281))) (q (q (w 0x99c0b285e38a02 0x100c1ff8337014e 0x180e06b80090152 0x184637a82ef0b55) (w 0x180c245c48b0be9 0x2a420180a704ce 0x21a301c0d70012 0x62329c38902ca)) (q (w 0x3842994019924e 0x1c9417385aa8cd3 0x1f442f1816c8d0b 0x10720b6c7cf0802) (w 0x5b63e7816d07ba 0x15a41a685e10d2d 0x1cd43b0874d0eb6 0x165427d86690a7a)))))))) (q (q (q (q (q (q (q (w 0xf4430880eb0b2e 0x10141fa83dd0736 0xebc12f8109000e 0x11c027817b02da) (w 0x17d2027c26b01ae 0x25f20b6c0d70fa2 0x1d6c3c383a1069a 0x1d7439a874d0d96)) (q (w 0x13d40a581c3099e 0x5b40b2850109f6 0x16540278401061e 0x424020804d0b2e) (w 0x9a4139825f02f6 0x1a1417f813d0606 0x29b2020c0d70c06 0x122c06b81650a02))) (q (q (w 0x35c12f80410806 0x13e37785408083 0x77418184310295 0x914308816d8bd2) (w 0x13407b804104ce 0x35c1358603008e 0x2ac0ed82668083 0x17f425440478712)) (q (w 0x35c27f804683b7 0x1f400487c9010a 0x1bd2020c0410f92 0x10c6388804785de) (w 0x91413340418082 0x9ac027828f02c6 0x77427d81a48917 0x5f40bd804f0102)))) (q (q (q (w 0x1506001814504de 0x100c1f2831d0839 0x3841e1853107fe 0xc04081310222) (w 0x4dc17786f5000a 0x122c546826b0e22 0x10400280d70a82 0x122c0b184308917)) (q (w 0x104c07444318082 0xdfa245c4010046 0x6941b281b9075a 0x13ec07085011412) (w 0xdfa0d2c1dd09ea 0x13ec0708a0906ca 0x69410683ad037a 0x48c07d811f063a))) (q (q (w 0x4c400181410916 0x15cc298411f8102 0x4d408f41a587fe 0x3840d283c30222) (w 0x272c09884f50a02 0x9cc02781630102 0xc00285410862 0x10613580d70082)) (q (w 0x1c4408fc2ed0e01 0x13fc53641bd8082 0xbb61a6838a841b 0xa1a1b2c5e902dd) (w 0x17a40b78303146a 0x4ac004819b06ff 0x6f413580d501ae 0x4f436543ad8962))))) (q (q (q (q (w 0x52a2a0c81b0863 0xa8c0b645e183f2 0x240b18267048a 0x4c408380f90a82) (w 0x6f413584b1075a 0x99c0ea82ae82db 0x2b41ff43ad845a 0x10f44748360815b)) (q (w 0x15060ec82aa8963 0x1b0417486c505fe 0x33c0988079075a 0x5b60de816d0206) (w 0x3541d6c0810261 0xf142c988ea8bc7 0x66c08585e30012 0x7640984593833a))) (q (q (w 0x180e2f18009019e 0x99a308c1bd0336 0x9ac0a0468582c6 0x3a2343c16d0112) (w 0x3a620080230686 0x22f421283a31085 0xd341c586250c7a 0xe843ae43a38b2e)) (q (w 0x1d3439a875b0746 0x14040eb80e9061e 0x3a60ce808909ea 0x109421f858f1085) (w 0x5b20ebc5970c86 0x240de859301d2 0x4ac08182a30d0e 0x66c30880eb025a)))) (q (q (q (w 0x217409840e9837a 0x3a407c86028747 0xdfa074c1bd0336 0xc083807d0f92) (w 0x178c07c814086ff 0xdfc0b680890012 0x180e13581bd01d2 0x24040816303b9)) (q (w 0x142c239838a8c23 0x19ac34086291246 0x134421081d70c82 0x1d643b18843069a) (w 0x16543ae83a10eb6 0x225c39a874d0b2e 0xf7414582390ae6 0x293c2a182a7075e))) (q (q (w 0x1404070869d0042 0x42c27f84f509f6 0x178c2f481dd01d6 0xbfc09b816d0102) (w 0xdfc30183030c22 0x75e074826b037a 0x75c1b2812d0555 0x180c18182ff0c22)) (q (w 0x9ac0de80e906fe 0x3a417f8a4283af 0x276a1b2c1d7037a 0x22440d80050ca6) (w 0x214074837f02da 0x33c0de81030262 0x216135836503ae 0x214044c0ab055d)))))) (q (q (q (q (q (w 0x6f407481d70206 0x3a61758724810b 0x75e042816d8dea 0xd9603780730011) (w 0xdfe024801b0011 0xa8c004869d04cd 0x100c1bf87c9020e 0x4d4329437f81ae)) (q (w 0x2b4098817b0032 0x1c081822d13b6 0x6606b837f000a 0x9cc056c31b0de9) (w 0x4c218dc08503ae 0x8e4154437f8036 0x184653189548c07 0xc21bfc0d506fd))) (q (q (w 0xc6183830b07a2 0x2408381970555 0x18960eb82ff037a 0x52a301c85f0c05) (w 0x1a06137865384d2 0x75c0428625015a 0x2b408186b28c4b 0xbfc04281bd0c4a)) (q (w 0x132c235462583ae 0x2404153849f02ce 0x101443b4687845e 0x64200820f075e) (w 0x42c4f5837f0552 0x1d7c29f826b0b2a 0x35404280ad0d0e 0x1d840de82ff0c4a)))) (q (q (q (w 0x1a660eb87630636 0x83c31f884f0a49 0x8407582670846 0xf441ee840106fe) (w 0x3540028597075e 0x15a426788608d43 0x24f400c84050386 0x1d3442180590d42)) (q (w 0x1d7c29f86990062 0x9bc13486870296 0x16543b08763015a 0xc6c04281bd04d6) (w 0xbfc09e8303026e 0x354002800303ae 0xf8c2c740198c4a 0x240419b88ab083a))) (q (q (w 0xc634e893d0806 0x11540a581b912e1 0x10741178307054e 0x15a600283dd07a2) (w 0x99c1fd86090b1d 0x10041bf80211202 0x9bc13480310ad2 0x9ac05680d5000a)) (q (w 0xbfc09b831b010a 0x6f400c862503ae 0x116430485c48063 0x27ac1bf82a90806) (w 0x35400c80310216 0x6f417f86250006 0xaba00cc31b03ae 0x152c2c640318472))))) (q (q (q (q (w 0x6f60e98542810b 0x6740ebc37b09d5 0xa9a18dc58f0b1a 0x14f44b5437f85a6) (w 0xd341d088528ad3 0xba439146258b2a 0xba438446878dfe 0x75c2c746998e62)) (q (w 0x1d40ee41d78b1a 0x115203ac1fd02be 0xfa44c983751012 0x7f618583aa82bf) (w 0xe2a350c4910a19 0x28da352c3ed100e 0x57c2c846af85b2 0x13c4254415f8b1a))) (q (q (w 0xb4c2c644a98a36 0x9440146b38aae 0x1b161a684248d7b 0x11e2376c3a90619) (w 0x1419446ef90fe 0x1ec2378c3d11332 0x28f23c1c59d09a2 0xd042554789939a)) (q (w 0x12e2255c5750302 0x1f840e745758316 0x1e5641687628f27 0x1ae23d1c7e90e49) (w 0x1b5a3d4c4650f52 0x1f063b087b1880e 0x92429680ab0475 0x1f0e17387248477)))) (q (q (q (w 0x1d123e5c7c10e89 0xa4413987c10082 0x24fa020c7c3023e 0x13023e8c3fd0672) (w 0x1f22020c04105ce 0x205409844c1902a 0x10fc21b88428faf 0x814100814a8fb3)) (q (w 0x1fa61fb89628fcb 0x1d121fdc0a907f5 0xe9c27347b18f62 0xe162ce838489cf) (w 0x236a303c59b0c0d 0x117450a47ed8b3a 0x1a1606c868488bb 0x26e230dc45f0c35))) (q (q (w 0x52421a47ef88be 0x1aee22f86ba886b 0x1eaa33ec5a50cf9 0x166c48a47ab8b42) (w 0x1fce173898a8fe3 0x1e3a352c4610d49 0x118432c478f85d6 0xe7e2ce839e8cb3)) (q (w 0x265a106c5010419 0x1c44d47f58b42 0x19d622f86748ff3 0x1fca3fec4611231) (w 0x11844c147f38b3e 0x1e3e2d2878e8fff 0x14ca3dcc59d0f71 0x263a402c91f0abe))))))) (q (q (q (q (w 0x58c4e5480d802e 0x2116232847a905b 0x11f2426c4f50de9 0xbbc426447d8626) (w 0x2146194840085df 0x9b4429c2770295 0x1c94139811e90af 0xbbc3ae411f85ce)) (q (w 0x124442d83f085cf 0xbbe2cb85950626 0xe2c28584af0f3d 0x1d6c3a283a10626) (w 0x1a7c41288410d96 0x1654248856d0d2e 0x47c02087610b2e 0x13ec27f87590e6a))) (q (q (w 0x6409e82e70a02 0x242020c0470f86 0x34c004404780ca 0x1b2c1d08734823f) (w 0x1d3422e874485cf 0xd34214438b8ebe 0x12be27f875888bb 0xffa285c34d0979)) (q (w 0xd14016459787c2 0xd1612f82a6805b 0x1e7e16682cb0295 0x20fc351c6a30551) (w 0x127a3e1c2cb0292 0x13942c8483f845e 0x13942ac89f490b7 0x16602c81c290bb)))) (q (q (q (w 0xa9a1a2c34503b9 0x8940a5485f830a 0x1ba4220875490c3 0x218e24885668eab) (w 0x138608684e10551 0x152433c0a90a75 0x47408d80af0162 0x2c61e18530815f)) (q (w 0x2c208dc3c31279 0xb54155411d8a7a 0x22041c2486990c2 0x21a4157486d8fda) (w 0xa9607e82a490d3 0x11b243ac0a1055d 0xfec2c7446d8b2a 0xcdc46f48778c12))) (q (w 0x10d243cc3ff0806 0x21f616681990f76 0x156a43fc42d0799 0x22060eb84471426) (w 0x885849e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(12,1761343),(14,116009685147786),(18,95),(20,71333560143779537458888844),(22,1049431082355728518),(24,73146911988722732079726738),(32,516155),(35,82209907568657337390530567),(39,105565599940671),(41,1139547611231699154),(42,15717511525130361974661126),(43,13651113095330943262770),(44,4787153802823830210221431613161610),(45,309521584107542001946609573948),(58,788223404620783751),(66,1139547611231781052),(68,950362337122140307),(69,1089992620221554834),(74,126456051392551),(86,12215238719),(87,5760432126539666074735619711574022),(88,1099011914909573335),(89,15436898479),(91,139102919409821),(109,963870386017198219),(111,1099011915446534322),(112,1859759),(113,134154512908402),(116,12885418031),(122,1035947225669755014),(127,846779545692643467),(137,1139547610090455154),(141,1094495120471548039),(142,1094498968963571829),(143,100615448576138),(144,1053944579064422543),(151,9335174031210079281335),(161,222104838832168),(169,13208413748962376736809),(172,31131758528153741401669642),(175,1139540462124204220),(180,118207567044679),(181,9335174031210683580598),(182,12886327359),(183,55012618834602977764950150),(188,1974499),(195,32340684347767820887670790),(199,13355924648406880313355),(200,17531121683048928624328710),(208,100949106390486919353589774),(210,9187573047676051800214),(214,111225898279992691517685777),(216,68312389450507019835555954),(222,102816485351599),(224,38689094494803009225408526),(235,9335151511563211866284),(237,9150634525731381903510),(240,1819489987075645487),(254,959381633421082768),(260,105565331505215),(262,968389380350853254),(271,1892458),(272,14757656497436332810258),(273,34456525915544702910005266),(285,134704335896755),(294,1094495120404332698),(309,1253439),(314,7932942225442216304793),(317,12953419929),(324,136352328237208),(326,136351657074840),(334,316943783365179566349508534286),(338,6936818042713054355603),(371,113259362263121),(374,100949253964441708053258310),(375,299615645461891783585207672854),(386,1744495223417501312228328409800719),(395,11437499273745889943590),(396,936862535235256395),(397,626471413208682846405227020459),(399,1040450275608486035),(405,102814740267142),(414,85770296107069),(415,120960977617083),(418,56826413428426639160983694),(421,27506161805062804009533446),(423,8634067138824709456076),(427,599229175598864247485581377675),(429,11437765008664094498866),(431,1974374),(434,9799082127),(439,941365585442832528),(444,11621966739224950030378),(447,1139513522210095274),(449,13577366650333306880080),(450,13577366650333239574576),(451,79169199677487),(452,8486470663288824971407),(453,12618662937388286410774),(458,66196621656182437750923407),(459,7932964742891201429655),(460,38689094494810157191938090),(463,13577366650333038239821),(465,968358591810584710),(470,96217603424391),(480,76473745663681217957617864),(499,3449191),(508,1695856),(509,133055739748507),(520,118211191816345),(522,3481903),(524,136903761952921),(525,14832836817),(531,153522700935622380045549748238),(533,2535581007247460636867287574519822),(536,1581072),(538,9335169527061300076717),(547,9335169527061367193780),(555,138553297944732),(556,76473708734147778764562586),(558,104576031423285595711594522),(566,36574286205938771480272946),(570,1878064824006098994),(574,13208337187767973437478),(581,616559126632581996418067185799),(586,1139516821147631786),(587,842272098110234792),(591,1135043461848514738),(594,1121530462063894697),(596,74962293209714411527602344),(597,16108036313),(599,1433702),(600,8634062630277010899082),(608,968376736503939206),(609,14430126233),(612,102816283992218),(619,8929264583050610270409),(624,986399381686542483),(627,1085495067303846033),(645,13355924648408021327914),(672,846779546028163215),(673,12550840490),(679,1121529913046163637),(684,9150688575525389566132),(686,76473487157030168680571050),(692,133602609111123),(698,13355929156955920621615),(701,995415378779332754),(702,11474397294631538090039),(713,986406528444915883),(715,1103500670391722134),(716,237503102304318),(723,213856219643910),(724,9335151499467107565724),(725,10402971706),(726,213308745809960),(727,224853617901608),(728,222652312666118),(729,224851335921670),(730,106114953126063),(731,15975159617400802197542),(732,864791196027125912),(733,9187577558973267247304),(734,2810167),(735,3547451),(736,1058466323049431179),(737,3186959),(738,9335151508261589835914),(740,3514641),(741,3547409),(743,9335106460720444039306),(744,139104597278893),(746,3187043),(747,1139516821147631770),(748,3186983),(749,842270997189091467),(750,17531343052985563827470346),(751,218258695880776),(752,810745251451175057),(753,118209245298823),(756,96218677321870),(758,3547439),(759,1089990971155439762),(760,1914089222441615402),(762,8486326530506415587462),(765,3547447),(766,128107534688406),(767,38689094494810157191938074),(769,8929070911221920907410),(770,2842939),(771,14020088512500852293692),(772,136355885244595),(776,62266284428242797739458694),(777,3547457),(778,222656742391880),(779,3099395317538511470598),(780,94905289007702009469853725),(781,100949254004974105169363023),(782,102266595106962),(783,224306009833544),(784,139101174472872),(785,3023183),(786,2292179712603247737977171568050193),(788,3481935),(789,3514703),(790,3383639),(792,3449175),(794,3514711),(797,3383643),(798,3416411),(801,3514715),(803,824256598411174023),(804,91276814245717717129936913),(805,11806492703664705593373),(808,3383655),(809,106115154411688),(810,126455515504774),(811,17833685210871661313736710),(812,2170475350252355925755882562535503),(815,198467486580808),(817,2974017),(818,7084252354570109820987),(820,134156727500975),(826,38689574245281106435366974),(830,37783101309046965024546833),(831,3481963),(832,12953510060),(834,968374537145409671),(835,981890284097585215),(836,3039595),(838,287236849347507371761057022026),(842,9003105606939157643476),(844,1135012671428460607),(845,38690090848700109802897456),(846,118211594215559),(848,111225898316026438285582384),(849,70729097265498520043225259),(850,26599578134329822517215302),(852,209465555796030),(853,38689094494810157191872538),(855,1139531114798727325),(856,4722789856972907184176),(857,1139547610761617589),(858,38690238436163497690366014),(859,230906032537662),(860,233105055793214),(861,316947410474810426097557692478),(862,21542993982),(863,864786795631353905),(866,104576031423286146071388186),(885,1134992872366907451),(886,1085484072456257681),(887,35063091988392191936053318),(888,4908912642396202648349303235002568),(938,9150566931049000927325),(958,1094495120471548102),(959,95667176218673),(960,9298280542513911234761),(961,37783101309060161110409278),(962,2941231),(963,136354877808745),(964,9187460452737296728210),(965,846779546229465235),(966,3449209),(967,4464621029226359300143),(968,1117012018828288152),(969,12359597778953730048014),(970,16913465473),(971,235304079048766),(972,227057741840446),(973,4722911475605470642238),(974,316949223900419811094057762838),(975,106115557187752),(976,3383611),(977,16913006721),(978,4722911482202540408894),(979,3481959),(980,316947410622438425180156444710),(981,36574286196931022201487422),(982,4722911482203211546686),(983,6490997537324055928356931486883902),(984,117657945710681),(985,316949224232528776009104212016),(986,116562259992721),(987,91277699689437103546294314),(988,2535581007247054731934273276076046),(989,1094478076094898346),(990,11806492730053186011183),(991,8855139778499468304443),(992,136349643120727),(993,70729281732942006387622062),(994,91277847263391892245962766),(995,1094477525801844870),(996,118209782169742),(997,136353804386393),(998,138555110105300),(999,118211527385238),(1000,8597218685024632193230),(1001,102266796662930),(1002,139104596893867),(1003,102814404690054),(1004,1135022565288525917),(1005,1139547611231568050),(1006,1121530463808848073),(1007,11806492703664571375664),(1008,2744623),(1009,3449143),(1010,132504104632497),(1011,3416379),(1012,119861331779735),(1013,3121499),(1014,14020088508102268911676),(1015,103367400792108542938767439),(1016,4612231017210527285310),(1017,563001634830377008),(1018,114852565094406983399596124),(1019,9597206574),(1020,8929066404873044705419),(1021,14698111110),(1022,284757342233196325944452268046),(1023,284758853980834210783664201807),(1024,1187864),(1025,176480206962750),(1026,9298276039463032750258),(1027,2810191),(1028,139103053766856),(1029,3416445),(1030,118211594018951),(1031,120409073827982),(1032,842269349062525062),(1033,102814740201606),(1034,12550627462),(1035,96217603424395),(1036,102816082477195),(1037,12886392895),(1038,113811198787734),(1039,2580791),(1040,1139547611231699122),(1041,103366642786331),(1042,3383631),(1043,136352327803005),(1044,1139547611231748312),(1045,136352327802993),(1046,73146875099735434166681735),(1047,16644964481),(1048,16644571265),(1049,1433678),(1050,990912328639307915),(1051,8929206021953145167936),(1052,9298212941231439749181),(1053,13208413754460270542886),(1054,128650578813027),(1055,9298276039463032807607),(1056,3481969),(1057,138553096110173),(1058,13208386729564038815782),(1059,3383659),(1060,316950433158366405036788400176),(1061,11806492703664705495057),(1062,1974318),(1063,3449203),(1064,69521204589668203077222534),(1065,136901480054956),(1066,126456052433063),(1067,16711606444),(1068,41376927422658410936198717563786805270),(1069,1139543211641372845),(1070,76473708765689468830515373),(1071,103366643826731),(1072,842273747646120104),(1073,13872528070710125273191),(1074,18740379571080682969284622),(1075,1094498966211616915),(1076,6899906535768945041562),(1077,8633918497494601515146),(1078,37783101309053563100954672),(1079,136355885326525),(1080,1918659564040838266886),(1081,3416435),(1082,842270998262898835),(1083,76473708765672976156090523),(1084,995413729243398294),(1085,91277847263391892178780174),(1086,76473708734137883092770989),(1087,8154424767462272884882),(1088,626472622208523650349258932396),(1089,2973999),(1090,626472622319213125292392939692),(1098,13208332681418425950255),(1099,5132053817913626334644123978662043),(1105,136904768684149),(1107,136354006204616),(1109,1117027414004408500),(1114,139104060407989),(1117,13355929156954310008879),(1118,3416427),(1119,2974007),(1121,35063092006408789468790858),(1123,120409074057386),(1128,83568722632727),(1129,1139544860908855483),(1130,1080959577744744497),(1131,1080943079768596527),(1134,136905573990505),(1137,936862535503896711),(1138,972895728220422279),(1139,118211594494102),(1140,120410617782426),(1141,120410952851598),(1142,968389382498336903),(1146,1116998272785162392),(1148,7084387452663326171179),(1151,134156726853683),(1152,1094477526070509718),(1153,1094477526070542490),(1154,869297544030929050),(1155,139104060383445),(1157,133605831188693),(1158,136905573990569),(1159,8154384215269987958920),(1160,118209782145162),(1161,1094498968359362743),(1163,38689094629935189986885658),(1165,130304812941480),(1166,1441220604597878813),(1167,133605831123122),(1168,120409141239986),(1169,13356005721448725102666),(1170,134702725243050),(1172,1099011914909311159),(1173,133604756594739),(1174,136902151143596),(1175,8966176068551893532811),(1176,228707009282110),(1177,113809789468811),(1178,8966176068551625236614),(1179,38689094494809606832078874),(1180,4722789855323169898518),(1181,38689094607401247119392793),(1182,118761685926023),(1183,8486475169637500305608),(1184,8486470663288825380953),(1185,13208413754460270772294),(1186,1121530463808970968),(1187,1139547611231781084),(1188,9298276039463033012434),(1189,891425031574052344718489616454),(1191,316941063208429076372567580701),(1192,9335151511563212128460),(1195,827009236169686802115452338255),(1196,16107184193),(1197,1396151622304153638),(1198,316950432973840415854866948125),(1199,12282159242),(1200,576512433712513072),(1202,133597307232307),(1203,1053937981860438159),(1204,309520072839564486373655674928),(1206,134156726722611),(1207,118761685704775),(1208,1139540462862344379),(1209,1094492920239800467),(1210,1040449725516931207),(1211,1508769654561849426),(1212,16711688364),(1213,576512433712513084),(1214,2596428236361126785952045410631750),(1215,198463056855046),(1216,1544798451580813394),(1218,120960977551547),(1219,9335174027361318961352),(1220,118761685434451),(1222,1035943925054292115),(1225,139103053611165),(1226,200664362090536),(1228,8929206035155875692742),(1229,8965964399367460831366),(1230,1139544311555875029),(1231,1139544311555596466),(1232,1067481768373346442),(1234,1040450275608510665),(1236,133602609111139),(1237,1139516821147566234),(1238,1040450275608019079),(1239,73146911988722182323912850),(1240,8929066404872709161106),(1241,1396214294936739862),(1242,1139544311555645621),(1243,1058449279075721355),(1245,1053958323832209555),(1246,73148646126798443791212718),(1248,70730278001249820706291850),(1249,599233709292125307270466224332),(1250,1139514622124392616),(1251,972895730502123655),(1252,1139544862318362829),(1253,8929061901822569136274),(1254,136903762043084),(1255,12684984488),(1256,11806492736650255777851),(1258,1139547609687875765),(1259,8929070911221921120426),(1260,38689906390261073732845630),(1261,842273746773524627),(1262,842273747645841542),(1263,1121529913046409394),(1264,8966176069101918019757),(1265,8892393620597372199057),(1268,9335174031209609765079),(1269,120409141239978),(1270,986403230916870298),(1271,1094478076094898330),(1272,1121529911972421813),(1273,626472924476854018960980017339),(1274,1139544862318100653),(1275,76473745663681218024734920),(1277,9335174029561080512725),(1278,1139544861915447469),(1280,995415378108162204),(1281,1842034374364004401),(1282,121510599155912),(1283,1094493471136735379),(1284,1121529913046393045),(1285,1094495119531794579),(1286,1094493471136465043),(1287,851282596369686674),(1291,12802319643320634392602),(1292,9335174027911947329752),(1293,13873068562589598777457),(1294,9335174031760506552529),(1295,1139544312226742453),(1296,2974031),(1297,7932964741790884364439),(1299,104575551798932480008347677),(1300,118207835914375),(1301,972895730904776839),(1302,846779546028163211),(1303,114852675792881974466011165),(1304,1058448728715903115),(1305,1747432393037717551),(1306,102816485294234),(1308,133605831155925),(1309,1139513521471725722),(1310,981904030141407378),(1311,1094478076094881962),(1312,1094478076094660755),(1313,103366643761299),(1315,7933036814230610911367),(1316,1139531116342476954),(1317,1103514961828012178),(1319,972895730300936330),(1320,31133455732201210788495382),(1321,15975159617400802197518),(1323,13356577678601401155658),(1326,9298023808193931870364),(1327,9298023808193931911324),(1329,98416425255046),(1330,8966135548799832473746),(1331,1121496924408742032),(1332,124258908258418),(1334,8486470663288824971398),(1335,69521315270132641979064454),(1337,1094498968963571890),(1338,1017933926738837618),(1339,73147133372170714242826386),(1340,1094498968963571893),(1342,128646820257835),(1344,1695850),(1345,968391031765778567),(1346,128655343083563),(1347,1630427866859126826),(1348,1925222),(1352,1040449725651321031)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573325,get4 s2573325 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573325 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x181a443c3490879 0x16022cdc59b0d52 0x1e722b4c4230ad2 0x962303c407017e) (w 0xb4c15446a98436 0x1e5c31583908f3b 0x134028824c9113 0x22364dd85349117)) (q (w 0x223e125817b0295 0x9bc0a5489184ce 0x1cdc0ab86fc9127 0x15d434485229133) (w 0x1d32344c21b08ca 0x1be244dc735069a 0x52a44ec04105e2 0x227e141827d09ca))) (q (q (w 0x55c2ba88bf04ad 0x228610d82f108ca 0x12641b583d70cbd 0x149c291833102ee) (w 0x72c23d847f097a 0x1054232818b1142 0x21cc2fb867f0f4e 0x55c10d82570be6)) (q (w 0xb3c2c6465f85e2 0x22962b889f49143 0xdd42aa813708a9 0xb742c685710a36) (w 0x22a644f89790402 0xaa430180ab0961 0x22a44f5810b032e 0x21413984ef09e6)))) (q (q (q (w 0x22a644f897905ba 0x1c5202cc1a700b1 0x216429284650436 0x744033873c834f) (w 0x1dbc38c86d30316 0x17cc20a8873034e 0x69e0ab825b0bee 0x1c4c3b4857d0d51)) (q (w 0x2e41d78701034e 0x1140d3c131087a 0x69a2bec89d007e 0x15f40e1812100a2) (w 0x13cc278889d038a 0x4dc22a80590212 0x146c1ba81c5027a 0x15cc2aa84ef0402))) (q (q (w 0x9cc2c6853d0ae2 0x227c4bc82dd010a 0xb742c888a9109a 0xc5a090c89f12f2) (w 0x1f8c31341a78082 0x7343f0838c862f 0x16de2db85988afb 0xf0c4748879086d)) (q (w 0xce41a0877c8c4f 0xcd419d877c8da7 0x241ae87d08ed3 0x1df429a84830146) (w 0x28141f4890b0236 0x189c12686d3061a 0x46e1e1843711d2 0x2276020859d0d71))))) (q (q (q (q (w 0x23fa2ffc0410bfd 0x159c4ad847b0a7a 0x227e3c687e307ce 0x972454c7cb0f1d) (w 0x19c36542198432 0x12401f8028915b 0x235c35f872a8053 0x82e0be820a807f)) (q (w 0x1afe2d285a30eed 0x22be16681970f75 0x68a458c22f0a69 0x23d2459c0e10996) (w 0xe8442448b78292 0x285c21248b98b3a 0x23060128798917f 0x1a4a462c02512f5))) (q (q (w 0x440ae48c99406 0x57633f84b88023 0x232e4af89db0011 0x6b2466c1d50fad) (w 0x230435348cf83ea 0xf3246cc57f11af 0x109246dc53b123e 0x15a2259c5830966)) (q (w 0x1e922b4c80b0c7a 0xf5c2a448df8f96 0x17662ec85ac87af 0x1662470c0411181) (w 0x1af417d48ef804a 0x237a478c1df0d7b 0x152c2c748df804a 0x23d610d85fe91e7)))) (q (q (q (w 0x1fca47bc5a110c5 0xcc424c47f383d2 0x15fa24cc47b08fe 0x11ea2bac5751352) (w 0x62c1cc48fb88d2 0xf5c29343998082 0x20242c743d78a46 0x23fe055823491fb)) (q (w 0x1232484c5510b1d 0x1bb248ac4f708de 0x62c14a46ed874e 0x81c101814a9233) (w 0x93c125858c924f 0x254e2328526929b 0x5242ab824703ad 0x200e40187bc848f))) (q (q (w 0x151a113c227133d 0xf662b3856d07b2 0x13622a3c99509b1 0x155c0eb495586d6) (w 0x24c445e84bc92c7 0x198424c496b88ca 0xd3445d46618b5e 0x3fe0cd80fe9177)) (q (w 0xb92094c1b70251 0x25ee15482af036a 0x22524c1c2c50db9 0x263e1f3898b8626) (w 0x26463cc860b1095 0x1ac24cac59d0eb9 0x152c34a499783d2 0xc3427185909347)))))) (q (q (q (q (q (w 0xc4c3d449a79326 0x1a8c15349a982ae 0x26e616b885a8d47 0x131e02884c71341) (w 0x268637382c50ef1 0x1e4e0ab87930341 0x268242dc2e110b5 0x1e724dfc2f70f7a)) (q (w 0xca23cec14b10c2 0x168c40149d38006 0x265e2d2899693cb 0x224f3c89b0eb5) (w 0x11f24fcc46b02ce 0x1ac438447d82ae 0x14cc05587d293ff 0x3cc2d84a038a62))) (q (q (w 0xebc21d40f181e2 0x10ee0d9814a81e7 0x2172508c1571089 0x218c38d4a1385ba) (w 0x75a431c7130e2e 0x14ca50ac14905b6 0x19c3dc425184a2 0x1ee639a86cb05ce)) (q (w 0x1d9a213c18b084d 0x28e434a4a178626 0x284e0a48a128d2b 0x2522166c2cd13c1) (w 0xfa41a74a259472 0x107251bc7cd0616 0x12242354a458616 0x2404139883f149b)))) (q (q (q (w 0x1f0e11287c294ab 0xc944d684ab0919 0x8b412f81970012 0x57a255c2a90556) (w 0x1394100851b0f9e 0x5e4113814b05ba 0x76e278812103b6 0xcdc243899d0839)) (q (w 0x27f23e7c3ff0806 0xcdc20e49ad85ba 0x238a19bc3ff0806 0x10743c8830706c6) (w 0xd8e0018321149e 0x17d2471c4910f35 0x26b24fec26706c6 0x156616e84df0ab2))) (q (q (w 0x156e45585970ab5 0xb3426582271125 0x165e16787bb0a06 0x1a9c45e820f0ae9) (w 0x15d63cc89310732 0x52a35ac4d10d69 0x22455c009115e 0x48c4d548af833e)) (q (w 0x296e3f6875294b3 0x2012276c4ed0a35 0x13bc3e1817904e6 0x60c0164a61845e) (w 0xfe0e2803e805b 0xa620c1c041052d 0x10414d42978082 0xa5602082948533))))) (q (q (q (q (w 0x68214dc0410f89 0x117c17641a188c2 0x1f162d288ce85db 0x1562467c1211425) (w 0x28c3c545598292 0x1ef62d287bc8f17 0x212a350c5a10d41 0x52442e484b85d6)) (q (w 0x22460da889090bb 0x223245fc041117d 0xbc414e488d8466 0x279617889e4853b) (w 0x258249bc041126d 0x104355496185d2 0x118623089a88d57 0x1ee2444c45f1111))) (q (q (w 0x10435447b98082 0x1ef617587bc8d53 0x246222fc45f0d89 0x168c42546c58082) (w 0x25862d189609233 0x1182424c59d1091 0xbc43c9446185e2 0x26a602583568f27)) (q (w 0x146a0fec30903f9 0x2952509c37b06ea 0xbfc4f082a90256 0x2702535c22f0d02) (w 0x12c41e783df0616 0x2404185029383 0x259c024822d0956 0x1f2406b82ab0552)))) (q (q (q (w 0x259e0dc814a8957 0x99c46d84cb1499 0xaa4095810b0206 0x2936167822f0f76) (w 0xdec25583fb10f1 0x156c223846f0b1e 0x12ae167826901ae 0x240b383630a05)) (q (w 0x1342e7810b0206 0x8bc48087bb0552 0x4ec06b82cf0956 0x5140ed885c86c7) (w 0x13bc16787c31126 0x29ee467868094e3 0x1cd253fc0410fe1 0x1a840d684d11502))) (q (q (w 0x1d642b2869f1082 0x1fd22b2c7610f0e 0x172c405808f0232 0x143c4b486830cf2) (w 0x1cd417388b900ce 0x14fc0e2877f0d96 0x1d6c27e811989a2 0x1b2c370856509ee)) (q (w 0x1d8c29f81c50efe 0x1f043af813d0ec2 0x1d7409b813b0e8a 0xafc26885748acb) (w 0x15b43c3821f0082 0x1c4402086b70f1a 0x1b843ae856514d6 0x4ec3e08761026e))))))) (q (q (q (q (q (q (w 0x226a10fc7630e8a 0x18a41c8834906ae 0x19c18983f10c66 0x243a284f30e6a) (w 0x2e409580d3019a 0x13bc3ad813d0d96 0x1d3444d87fc8acb 0x26041f645758e6a)) (q (w 0x19e600389a88b97 0x4c42e583af0962 0x19c18985750216 0x11943a284f30e6a) (w 0x13bc2b2875f0eb6 0x15963ac813d0d96 0x15942e5ca7f0e21 0x13c43b1875f0a7e))) (q (q (w 0x1d1409d87c10ec2 0x5e424f4565843e 0x1c4415f8399041e 0x15942778a610eb6) (w 0x1b840e28763043e 0xc3c352421f826e 0x123439a82e71136 0x1a6c247878709fa)) (q (w 0x1d343ad846f076e 0xa9c4f5843504be 0x133c13789670296 0x1f043b082cf088e) (w 0x1dfc134875f0276 0x1cd221ac13d0eba 0x1d6c14d806709fa 0x17b43cd878709ee)))) (q (q (q (w 0x10d438880410b32 0x1b2c0e2875d0efe 0x4ec3e08761027a 0x21743e18892886b) (w 0x123c28d448d859e 0x11e40ef839d0acb 0x19c189829b0342 0x1a6e27987348d07)) (q (w 0x119425c84cf0d06 0x16642f6818b0e8a 0x24c445e86b707ce 0x1d6c02086b90c52) (w 0x1c441af875f09de 0x71421a84ef091a 0x87c3a2813d0d96 0x12363c3879a886b))) (q (q (w 0xa6c033873509fa 0x1043b086b9082a 0x144431181a08d07 0xb9c3ac878700ce) (w 0x1d6c27c84f70e6a 0x1b2c0e2877f0d06 0x14c429e88de8d07 0x1adc31883ed075e)) (q (w 0x5e439a87590626 0x1a0c3ae84f309e2 0x10d452687110082 0x1d843a287c1043e) (w 0x259a10fc13d0276 0xb3c22389ab04de 0x1a0e544875a886b 0x119425c81c908f5))))) (q (q (q (q (w 0x87e139821e8393 0x194442381c90f31 0x72626886a10cee 0x1232352c3a10341) (w 0x3bc3a7479b8f62 0x10438847b18dc6 0x83c0c982a68feb 0x1194020846d0e22)) (q (w 0x1d6429f87f10f0e 0x1d8c3af875d0eb6 0x9c43e582690296 0x87c37a826f0ec2) (w 0x13ec10f86f509fe 0x8823f8c21f0dea 0x172c3af40018002 0x1d843e5879f0ec6))) (q (q (w 0x8863f8826f0276 0x8842e5c21f1099 0x1bd4070883e8443 0x1d843cd875c8fe3) (w 0x1e6e13887110082 0x886110821f0fe2 0x8823f8c1370dcd 0x88610f86f509fe)) (q (w 0x1ff6277846b107d 0x722110c5cb0441 0x1d843b1875b0f0e 0x7263af875d0eb2) (w 0x4f42e5c77f0eb9 0x72637a81c911bf 0x1d8c29f87870f59 0x1eb63af875d0ec2)))) (q (q (q (w 0x159a4b4c2210032 0x19ee0d6867b0f1a 0x8bc23587c31009 0x1d9c0f586cc9303) (w 0x260416686809353 0x124433d42cd92d2 0x11ac41f89689303 0x1772166c2cd09f6)) (q (w 0x12e43508173007a 0x211c420847b096e 0x1a5c34f823f0ca2 0x16c0d4886308da) (w 0x14fc24884d108ca 0x1c5c38a87130296 0x1eb4020871d0e32 0x9a413781c9038a))) (q (q (w 0x1c4201ec761059a 0x28bc370405b859a 0x2c426881371086 0x1a5c35385670a7a) (w 0x88402d80410f32 0x1d6c248803d08d6 0x28da02dc7590ec6 0x72605883c30a02)) (q (w 0x18641078a730ea5 0x1aaa236c2bf0732 0x1d4c22080ef0966 0xafc23686f70392) (w 0x16642df876d0ef2 0x24c431e87990d4e 0x16c38b87f10082 0xf4166846b0442)))))) (q (q (q (q (q (w 0x15fc08e875480b7 0x4dc37482bf145e 0x10411087990d4e 0x1ddc3b884d10e36) (w 0x11ac01e805b0ef6 0x643cc403d859a 0x1c6429f88630d2e 0x1eb202dc2cd0442)) (q (w 0x16e3b1805b0082 0x16bc326815111f5 0x10242a2861f0c2a 0x6a42b3839f0816) (w 0x1b5c3c3873511c6 0x1e6434b87590296 0x147444e88410f4e 0x289a08ec4ad0e22))) (q (q (w 0x1e8431d818312da 0x9c4134811c82a3 0x88400c84f904de 0xf402d84fb0dea) (w 0x1d843b1875d059a 0x13f409e8118807b 0x13dc3ad86e10ebe 0x1d743b186f5007a)) (q (w 0x22aa02dc03d09fe 0x9bc3e180d901a2 0x46627b84ff14aa 0x1c443ad84fd0f71) (w 0x13dc09e88df0eba 0xf402d81190dea 0xf427f87630442 0x17b414d403d826e)))) (q (q (q (w 0x4664d2830c80b7 0x262201ec03d0ec1 0x643d289d9080a 0x1d7c3ad853f08ca) (w 0x35c01e84ef0eb2 0x13c43b087630442 0x29cc3a6411d807a 0xe64355820f01de)) (q (w 0x1b843ad82bf0316 0x1bd423587110ec6 0xf43fe822109de 0xf42788137023a) (w 0x1bd201ec03d09ea 0x1564340411d843e 0xf408e84ab0393 0x13e41b18a4c8443))) (q (q (w 0x88601e82210b2e 0xb3c137885d0ca5 0x34c5388a4c859b 0x14ec026898d0012) (w 0x8bc3dd846b0552 0xb3c11082cd09de 0x4b41a24221807a 0x9bc223843512ce)) (q (w 0xf418182cf04d2 0x64c44942cd8442 0x8bc3dd846b133e 0xb3c11082cd09f6) (w 0xc144a14221807a 0x6b426983330812 0x238c232829b0a22 0x1d6c36587870d42))))) (q (q (q (q (w 0x1d7c3ac87610dae 0x4f446f87110eba 0x17b41f388410dea 0x642cc86b70d72) (w 0x1bd410f83eb04e2 0x6b601e81c90442 0xf0c4fe852d0b51 0x267406b8137066e)) (q (w 0x87c281827108d6 0x6b601e81ad0dea 0x1e1c4d6853d0cf5 0x1d8439a814b0d96) (w 0x9bc09e88df0eba 0xf40d684f904d2 0x8843cd41ad85fe 0xb3611087f48393))) (q (q (w 0x1d84181c8e30eb1 0x11e2166c75d059a 0x119435b83e712de 0x1d6c3c3875f0082) (w 0xb3420287110eb2 0x8840d681c909f6 0xc3c176874c860b 0xffc20082e70786)) (q (w 0x18ac39a80d7027a 0x1c443ad80410f2e 0xc14280840509f6 0xb340d681c90442) (w 0x3bc22f41ad8eba 0x29ec13781da8393 0x6b401e821f01ae 0x6b60d684f50dea)))) (q (q (q (w 0x6b427b83630239 0x19c14d403d807a 0x17b409e88df0d96 0x10427e87350b32) (w 0xf434186f50e22 0x6b427f81ad08e2 0xcda01ec1ad09e2 0x8c4068853507ca)) (q (w 0x240208ec3c7140e 0x3442fa41ad8caa 0x2ac4e541db845a 0x161c21c421f84ce) (w 0x11ac028892911b6 0x88649782a9055e 0xb3615582d70f39 0x882182c0790281))) (q (q (w 0x65c3ce4221845e 0x1c11042cd859a 0x12451d81408443 0xaa21b1c13100de) (w 0x23241ec439f93ba 0xefe1df853487d7 0x1c7a204c44d086d 0x102e394872308ba)) (q (w 0x264221ac07d0f91 0xf74428445d85d6 0x254a236c3d10612 0x11b453644ab876e) (w 0x8c44c6853a88db 0x1e6430587ae8967 0x144003835689a7 0xe7a29fc9eb073e)))))))) (q (q (q (q (q (q (q (w 0x1243e4439f945a 0x156605388668a8b 0x27aa2b3c4650a15 0x56229fc53f0a8a) (w 0x144e54159842a 0x2a0c1e888ec842b 0x4244994545800a 0xefe2a883be8bbb)) (q (w 0x186611883c70a75 0xd5a30fc5e9051d 0x10ca1abc007021e 0x62c14b435986b2) (w 0x3460688a6e8ca3 0x11bc004891112e5 0xd661ac834e88df 0x130411781070bb5))) (q (q (w 0x176e1ae83568983 0xd3a329c15712b5 0x33c50643dd87ba 0x19ee0fa886c8cab) (w 0x14ca340ca910ef9 0x21c22dcc90d0b72 0xfa429b46838426 0x27c05a453787be)) (q (w 0x2d60418130813f 0x117c3ab469f81aa 0x1d42350c7730e82 0x18f4350842314b6) (w 0x1002211c0251016 0xca400bc01b002e 0x6e06b87c90802 0x1b2c15c82e70cf5)))) (q (q (q (w 0xca6392875d0eb6 0x1b2a33dc04113a1 0xafc45f46f7826a 0x1c661a6802501de) (w 0x15f23aac13708ad 0x62c38c475780ce 0xc1c18484528e33 0x12f44b284208ee3)) (q (w 0x1e841a6818b0d8a 0x1df601288470c76 0x70601281570381 0x1e6e3ad84d10eb9) (w 0x1c923cec1230035 0xf1c11a47a18572 0xca609a83288f5b 0x1ebe3f6877d0d4d))) (q (q (w 0x117a3dcc0a30c39 0x14c23e1c7ed0fd6 0x1eb23f5c5770906 0x9cc298853304fa) (w 0x1fc627f86f48f5b 0x1d6a3fec7eb07f9 0x1fc43d0875d0f5e 0x13dc27887350e9a)) (q (w 0x181436247a1887e 0x14cc1d7820f0842 0x1a9c2c0853d0a62 0x1d6c15c834d0efa) (w 0x1bd43d180250e4a 0xca4235873509ea 0x1d3421f87a108ae 0x13ec4cb86f48653))))) (q (q (q (q (w 0x1d7401282b90082 0x1d54194872509de 0x16061a689228653 0x2992194c3290ec5) (w 0x1b1632a83ff01ae 0x1afe41586bf0e55 0x35c08889d30801 0x19d43ad401b8036)) (q (w 0x4423aac74d0223 0x20c43a6877d887e 0x72437047a18e6a 0x24c431e875b0393) (w 0x1ebe41880250082 0x62c07782b7117d 0x943ad86e11136 0x1d343d787349017))) (q (q (w 0x20ae07786e08f5f 0x104498863d0391 0x10fc3d74851804a 0xebc418877c8f5f) (w 0x1cd4228844f0232 0xca43d7874d0082 0xebc02087a08233 0xa4408c846b0d8a)) (q (w 0x1d743c383ea8233 0xbdc17d82b309de 0x1a5c3b085790082 0x13dc2cc87990c26) (w 0x20c408c80410a3a 0x46601283290e4a 0x271a1f5c3071401 0x253c370477d81b2)))) (q (q (q (w 0x10023ccc0250082 0xe5a242c0d7090a 0x120c2d484010496 0x12143e98821077e) (w 0x19542a5890d0aee 0x6c3e98532872f 0x152c32a839708d6 0xa44194811907d6)) (q (w 0x14cc1e3861c872f 0x12742fe846b0fa2 0x15dc14883971326 0xe5e19481190a96) (w 0x5ac14384bf1299 0x13bc2dd448581ae 0x187627b854b07d6 0xce42fe84110909))) (q (q (w 0xe5c30e84511326 0x4642a58577121a 0x6c11a41198652 0x14cc4ce85a905b6) (w 0x13c42358531078e 0xfac19481190522 0x1d6c42887348037 0x121c3624235905e)) (q (w 0x8d43a6439787fa 0x46200dc01b087e 0x6e00d8235826e 0x1f9425481810a35) (w 0x16141f5815f090b 0xca400d855310de 0xe5c49f401b8232 0xebc3aa8734872f)))))) (q (q (q (q (q (w 0x10fc41783970c3b 0xfac00d82910082 0xe5e53e86f48037 0x146a00dc2350035) (w 0x20bc3cc42358402 0x13dc49f83af0e9a 0x6c21f84ef07d6 0xff200dc119026e)) (q (w 0x1274241830d07be 0x26b4042846b06f6 0x1eb413e814b0c42 0x6c2a58577121a) (w 0x6e19482910232 0x2a1a08cc80b0e49 0x14f437a85310316 0x1e9445e84f5075e))) (q (q (w 0x1cd402089310cea 0x1d84012875b1136 0x20c400d8405087e 0x1cd2241c4ef0e9a) (w 0x24c431e875b0392 0x7260128041087e 0x72232ac7bf0e55 0x17fa362c4830d7e)) (q (w 0xadc1d787ab1256 0x1d743cc875901de 0x1043b087250dc2 0x1b1427b80250d7e) (w 0x6c2418405087e 0x24e438045ff8e9a 0x14d405c80d7041e 0x1e941d7853d10f2)))) (q (q (q (w 0x1cd4020843f0cea 0x14d63b080250eb6 0x1d7429a84f70605 0x6c20280410ec2) (w 0x17fc22884830d7e 0xc0e3a680250652 0x5c40a582010951 0x19fc2a988bb0a8e)) (q (w 0xaf415d86410b52 0x3bc45f845f0562 0xe5c44d836706f6 0x1d6c1f584550dc2) (w 0x13d437a841b0e6a 0x6c1f18579087e 0x9428283290606 0x8d627282348577))) (q (q (w 0xaee18181370575 0x72615d882f0391 0x20bc0e484510a69 0xca400d84050576) (w 0x10427b848c8393 0x1d744178761080a 0x9400d81c909de 0x13fc23541c98e9a)) (q (w 0x1bd40c1820f1042 0x22fc322818b0b7e 0x1b8444d80ef08be 0x60e01287350eb6) (w 0x60a15dc0ef02a1 0xf8c2d482b1087e 0x6c0e483290a96 0x104c19489930e9a))))) (q (q (q (q (w 0xbda0c1c01b0392 0x54430584ef12b2 0x104370872501de 0x54601282b10a96) (w 0x2ba15dc0250575 0xb9c0338091004e 0x1cd409e88df0d96 0x171c07786f50eba)) (q (w 0x13ec37082bb0ba6 0x48436b814b02e2 0x54416d854b135a 0x16a43a682b1082e) (w 0xca42a583e3087e 0x264c0c1801b0392 0xca400d81c90826 0x24601286b08037))) (q (q (w 0x209c3bd85a30e61 0x13e0278674815f 0x1d020a8c7cd1251 0x23940d641719306) (w 0xbac4cb41839202 0x130400441c9804a 0x1b340ab86c08577 0xb6e07f899a857b)) (q (w 0x2402181c7c710d5 0x22194c16701b2 0x27bc02680fd81fa 0x13c38a43678f76) (w 0x44439a404f8e1a 0x2bc23581510412 0x13c2358949075e 0x2bc4a483af09ea)))) (q (q (q (w 0x11ac485801b087e 0x6c388404f89e2 0x5463d18110815f 0xe5e012845d0d95) (w 0x14c42b7851b124e 0x153c0a883af127e 0x1cd439287a308d6 0x13d421f82090dea)) (q (w 0x114c1bd83750ee2 0x2bc278846b1216 0x8bc4ef4151809e 0x1dc40a8879d0907) (w 0x13c4235804f015e 0x83c1ad404f88ae 0xebc35b853b0fc6 0x11ac3ac87010222))) (q (q (w 0x13c3a64151804a 0xb6a027c457026e 0x1d8a07ec0ff01fa 0xca41b340ff8f36) (w 0xd34173875685b7 0x943ad875d0d96 0xaac01f818506cf 0x1cd437a80f9026a)) (q (w 0x1c4416d82090e22 0x115c00d84ff024e 0x115c09b874d009e 0x4fe09f828a85b7) (w 0xd9e3ae877f06cd 0x178a246c0f91451 0x49c07e453581f2 0x6c22b87110a6a))))))) (q (q (q (q (q (q (w 0x6e02782db0a06 0x24fa027c7c7055d 0x201216dc3df07c6 0xaa415782d10996) (w 0x24d400b848c8a9f 0x24fc2a7852f099a 0x153e07c8133083a 0x153a2e3c0251005)) (q (w 0x114c1bd837105b6 0x1dc4057845705b6 0x22c22a7c01b09ee 0xaaa2e9c3df07d2) (w 0x1e2a2ffc0f9024e 0x12340988009024e 0x55c383448d81f2 0x7340f486458ece))) (q (q (w 0x67c246805d03a2 0x17b437a85ff030a 0x82439280250b32 0x14a42dd45ff8f46) (w 0x13bc2ff4529927e 0x13dc05784fb08ae 0x26543b145ff8036 0x115c09b85fe8d63)) (q (w 0x27c448682868bff 0x133235fc3df07d2 0x14a450380d9115e 0x49448144cd8306) (w 0x133424184cb0f76 0xdc41bd877108ae 0x174c22984ef09f6 0x6c2a784f70bfe)))) (q (q (q (w 0x9435b401b815e 0x17ec05c89b2824b 0xebc2cc88790a76 0xdc6012843f0cea) (w 0x1d72229c02512c1 0x1fc4012845793ca 0x1c0427887250ec2 0x77c2b2889e8907)) (q (w 0x1cdc44c89610d6e 0x20c438f873f0dfa 0x10fc0a844cd804a 0x1bd4266874d1062) (w 0x11541ba837b09ea 0x120c00d846b133a 0xebc4a088e282a3 0x1d843ac875d0222))) (q (q (w 0xfac3a680251062 0x10fc24181510e6a 0x55c44f41119036 0x1ef43ac87870c1e) (w 0x1c04418875d0ec2 0x13dc27d86f509de 0x1d82088c7250222 0x1bd4278802508ae)) (q (w 0x1d6a0a8c70109fe 0x11ac418874d06e2 0x6c08884510e6a 0x12320a8c70102a2) (w 0x26dc49a8459101a 0xb6407c82ab0552 0x6c08880af02a2 0x14d407e41518e4a))))) (q (q (q (q (w 0x44416c81510412 0x24fa07ec0af0036 0x4ec417841d0c3a 0x10fc27f84f505b6) (w 0x6144d5411181fa 0x1f3c09e812b06ce 0x1d343ad8675075e 0x13c441786f5087e)) (q (w 0xb3c14681d682a3 0x4ec0a887348413 0x44400d80af01fa 0xdd41bd848482a3) (w 0xb6c28189b508aa 0x5441b3c01b08d6 0xfac05780fd0222 0x125429588a08223))) (q (q (w 0x245a0a8c4cb097e 0x26043654371804a 0x4f43ac875d11be 0x13ec39a882f0ec2) (w 0x26742d4853d09de 0xb3c08884f702a2 0x4dc00d80fd015e 0x4c207ec01901fa)) (q (w 0x105c3f48111860a 0x267429888970b76 0x2bc27a84ff08d6 0x6c07e83eb0a96) (w 0x24039814082a3 0x16e43f4813106c6 0x5e416d8531112e 0x2bc1f5854b09e2)))) (q (q (q (w 0x1afa182c01b01fa 0xd94049436387c6 0x5040a5820b02fe 0x152c2d482d705a6) (w 0x152c0a8888d060a 0xd8c22a837d06ea 0x54600d80fd015e 0xb6c105c9c50b51)) (q (w 0x6c07e854b015e 0xf7c105430587d6 0x243413f83050ffa 0x152c0578151082e) (w 0x13a0a8c01b01fa 0x243c037812d00e6 0x5f4265817f0282 0x52c486841708aa))) (q (q (w 0xb6c2d482d305ae 0x5ac05784f707d6 0x3f400d854b02a2 0x16ec1ef87fc809f) (w 0xdec4e683eb0b52 0x13c09082cf1142 0x6c07e854b015e 0x16e407285fc809f)) (q (w 0x27342bb849d08d6 0x48c15640e58a96 0x137c262814b0456 0x114425280e502d6) (w 0x39616c89930a96 0x39413e896714b1 0x113c4f98993094a 0x3f42a5804f08a2)))))) (q (q (q (q (q (w 0x22da027c01b015e 0x1eec02681a304ea 0x5e4494886f13de 0x1343dd40e589ea) (w 0xca415d40fd93de 0x220a8c04f015e 0x24a4342886f01fa 0x8bc0a8846b0a06)) (q (w 0x39602780af01ca 0x1864237848714d9 0x1c08e83c7018a 0x31602780e5000a) (w 0x39606b88a70305 0x39208ec2d713c1 0x174c1f584f709f6 0x31602780af018a))) (q (q (w 0x31416c812313dd 0x31600d804f015e 0x13c427a83eb06cd 0x13c057803d105e) (w 0xaa40918025018a 0x2bc167804f045e 0x165a072c01b018a 0x12540ce84ef09ee)) (q (w 0x31405780e5045e 0x215a062c04f0036 0xca400480fd05ae 0x3962a588b1078e) (w 0x394235811d10ad 0x13c06280af025e 0xb6c378401b8036 0xfb2027c01b127e)))) (q (q (q (w 0x9421240af804a 0x3960128420818b 0xfca0a8c02507e1 0x941f74183804a) (w 0x9fe01284288417 0xe3a156c0250719 0x941c842bb804a 0xb6e012893885a7)) (q (w 0x25f2182c0251275 0x943d24329804a 0xd96012893086c7 0x1ae21b3c0250f2d) (w 0x94346437d804a 0xe3e0128936871b 0x255a1c8c02512b9 0x9451343ed804a))) (q (q (w 0xfc6012878287df 0x27621f9c0250f51 0x942be4421804a 0x10a6012859a884b) (w 0x22e222bc025117d 0x941cc4459804a 0x11be01288488733 0x15a2241c0250fe5)) (q (w 0x944b54485804a 0x129601285b6891b 0x1e4a14ec0250539 0x9435544bf804a) (w 0x133601289e4898b 0x238a294c02511e9 0x9435a452b804a 0xf6012803c8a9f))))) (q (q (q (q (w 0x102a22ec02508b9 0x943d9440b804a 0x9601284d28ad3 0x8a269c64306cd) (w 0x1f744fb402f805e 0x3bc22b457d8a96 0xa5c30283ee88af 0xb3c13e89d687df)) (q (w 0x165c13e84968b2f 0x93c14344978506 0x166606c8a2a850f 0x129a2cdc43f0fd9) (w 0x8b415245b78bfa 0x4060808868854b 0x28c22dcc61305f5 0x62c1c745bb820e))) (q (q (w 0x962d18024871f 0x21d22e9c6470be9 0xac42cd45ff845a 0xa9616a82a48b37) (w 0x10e2302ca5f03b9 0x88446d82e5024e 0x8864f7822f08d6 0x12e2172c6230559)) (q (w 0x1fba307c6a51442 0x223a30cc1a1100e 0x240448189ef036a 0x297c0a2816e8c3b) (w 0xedc1b8416f94ba 0xea41d3898686e3 0x188e1db827e874f 0x1c92323c4650cb1)))) (q (q (q (w 0x13cc32cc75d0b4a 0x1d7c32f87008d1b 0x1632355c7590eb6 0x1ad63d186b3138a) (w 0xedc15b80ef07dd 0x1ad2077c75f0dc2 0x115c36d43ef8946 0x150c4eb40ef81de)) (q (w 0x1ade2508a1888af 0x1d6425c84650ebd 0x1ae6388875b0316 0x1aaa35fc2a70e2d) (w 0x13c432c46c590ae 0x1d5e321845e8eab 0x1e8c4e684510231 0x10fc3a688310d1a))) (q (q (w 0x1dc634687348233 0x1a400683b912fd 0xa6c0e580af1296 0x199c2f6863107ce) (w 0x16540c586b90cda 0x196428288310ac2 0x1d6c3af84650522 0x363b887590626)) (q (w 0x1ffc3af854b0d29 0x20c420287a30e9a 0xd5a1dcc7450ee2 0x1a560d1835780a2) (w 0x1ae62a585851385 0x2ac0a582770fa5 0x1e8c4108531048a 0x1584362877b9062))))))))) (q (q (q (q (q (q (q (q (w 0x13bc27885051062 0x196427a86f502f2 0xd5c2e246c58e22 0x150c42989d686af) (w 0x13944e1858906ae 0x20c432c84ef0d72 0x1c021abc7a30d1a 0x2bc31b85fb06b6)) (q (w 0x14c4494820f075e 0x1ae436283571042 0x1a343d1859509ca 0x5e42778831080a) (w 0x1d643a2831309ea 0xd5e3b8865909e2 0xd6e418817d0d69 0x13bc0a2869513d5))) (q (q (w 0x27aa2c4c65909ea 0x162431bc14b0366 0xd6c2a589c30b0e 0x20c434687a30d66) (w 0x16261ab865909de 0x21434ac1bb0d89 0x1624388800d0a96 0xee41ab851b03be)) (q (w 0xcb41a084130e8a 0x10143d183070612 0x13c43ac81791062 0x13d437a84ef0eb6) (w 0x1744362400d8cb2 0x2722196c7a31012 0xcb41dc89cd0232 0x1d640bc88310f46)))) (q (q (q (w 0x1bd4277875b09e2 0x15cc388865909ea 0x20c2196c00d1062 0x145c1ad43578ae6) (w 0xfbc28d435b8cb2 0xf721f7c6591062 0x273418683b907c6 0xd5c1ad83ef09c6)) (q (w 0x1a343d1800d065a 0x13c43ac81791062 0x3632c84ef0eb6 0xd343a289a301dd) (w 0x1c443a6818b0232 0xac421f84510892 0x16342c583ef061a 0x20c428d856f0682))) (q (q (w 0x13bc3ad81790ee2 0x241c32c84f50dea 0x3be3d1800d099e 0x1e8c1ad86950b19) (w 0xcb645687708233 0x4621a0c0d70e89 0x3426780ef0ae6 0x18643a6400d9062)) (q (w 0x251c1d387590ebe 0x196441887a309e2 0x1d1428a839d0ee2 0x106c41886ed081e) (w 0x3be0068659080a 0x16fc4c286510e21 0x14f423285210d1e 0x1d6c1d780eb0562))))) (q (q (q (q (w 0x10cc4f6815f0b16 0xeac1bb836f09de 0x1a340fe89f70ebe 0x46641887a30cb2) (w 0xac42778a7d052d 0x12f21abc7110cb2 0xd340c582ad1442 0x1c44277875b08ca)) (q (w 0x5021adc7710cb2 0x105c2c8835b05b2 0x4643a686190e8a 0xddc3af84f10eb2) (w 0x3bc0fe83ab13ee 0x20c4202868d0f46 0x106c1ce87710cb2 0x32077c00d0676))) (q (q (w 0x1bb448386590a2a 0xcb432c87a3001a 0x3632c884d01de 0x3be15687e103a1) (w 0x25da0fec48108d5 0xcb61db861b08ca 0x294219dc0670849 0x1d6c3ac846502ae)) (q (w 0x35c1adc5950e02 0xff41ff830f0172 0x13bc27a86f5001a 0xebc3a2865909e2) (w 0x1f442bb4377876e 0x24fa1dcc945074f 0x135c1ad43dd89e2 0x13d437a83dd09de)))) (q (q (q (w 0x2e41fe830f0a3a 0x341ff80d70d1a 0x152c0bc853086b7 0x20c41eec7a30ebe) (w 0xdde1d7865906ee 0x16443af837906ad 0xc2c271818b0afa 0x13c41a7875b0eb2)) (q (w 0xd24006868d09de 0x1e8c21b80eb0866 0xcfc27a86f50e22 0x70c1018a6686f3) (w 0x1161b08051008a 0x541a383a90281 0x2406982150042 0x11421e81050212))) (q (q (w 0x1aac13b82790296 0x15dc37a85570b0e 0x1a3427884ef09ea 0x113422485610a0a) (w 0xde440484a11052 0x11638887a3001a 0x1d320e1c94d0f45 0xebc1bb8831008a)) (q (w 0x66425842158cb2 0x10f416b89eb00a2 0x14401843478216 0x13bc2584031800e) (w 0xd1c0a582770062 0x70c10a810b087a 0x202425088290d1a 0x20c4006874d06f2)))))) (q (q (q (q (q (w 0x1e8c32c83af06ee 0xde440484a11432 0xebc1bb88310e9a 0x85632c800d0f46) (w 0x1e8c418800d0d6d 0x19641bc8809008a 0x10f408587a31062 0xfbe277865886ef)) (q (w 0x1a341a388530061 0x3440484a11052 0x20c41bc842f0f46 0xfbc1b081c3008a) (w 0x196441883790892 0x28641bb868d0f46 0x1e8c1bc88090942 0x1164188659001a))) (q (q (w 0x1d6429e84651185 0x1d6c26784f10aee 0x20c400688290ebe 0xd1e3d184db0692) (w 0xd86418800d0aed 0x1d6438086890de9 0x13c413b871109ea 0x155c2c2814b130a)) (q (w 0x1d7c1a383610a7a 0x133c418800d1052 0x1e8c26d875b09ca 0xd1e10a86590a26) (w 0x12f404d803b02b1 0x19fc1ab829508f6 0x1a3c34585bf0f4e 0x1c4437a85210316)))) (q (q (q (w 0xb5c27a84650352 0x14f43ad814b0562 0x13bc45a85910ebe 0x20241e087591392) (w 0x1284251849b130e 0xee3d18831091e 0x146c27a81190de9 0x164427881bb0eb2)) (q (w 0x1e8c183844909ce 0x10042088a228137 0x146c27783351386 0x20a434685910376) (w 0xc240a281c3001a 0x20c43d1809b130e 0x5662c385768233 0xf3c3e480d70ba5))) (q (q (w 0x13d437a86ab131a 0x158428284f109de 0x1e8c418800d1052 0x5642c6823b066b) (w 0x261c184811907f6 0x20c400688290136 0xcd204dc7110f46 0x8dc388844507f6)) (q (w 0x20a404d814b04ee 0x20c43d181c3001a 0xb8c07d833482b3 0x5642c585910aaa) (w 0x26c0a58277046e 0xec41481c30e22 0x196410a8045068e 0x26e3d18831001a))))) (q (q (q (q (w 0x13d44dd8a4b10d5 0x52c13b803109de 0x20a42c58119130a 0x11401d81c3001a) (w 0x1e8c1a38659042a 0xc604d810b1062 0x9dc166877d0011 0x26ec4de85870c06)) (q (w 0x20a427784f50aee 0x42c0188809088a 0x1141a3803b0136 0x85432c800d0f46) (w 0x21ac38840319062 0x2ac27a84ef066a 0xf7c1fd83d1000e 0x1e8c418800d1052))) (q (q (w 0x26ec19a87108077 0x15541e880ab0152 0x20a427784f50b16 0xec3d18831001a) (w 0xf2a01dc0310cb2 0x26e2aa80458de2 0x1a343d189470b16 0x126c2508031001a)) (q (w 0x46641886590076 0x11400d81791345 0x128424d811907be 0x3434687a30076) (w 0xee01888310cb2 0x11e413f831501e1 0x15241f386430d22 0x12dc46186670cd6)))) (q (q (q (w 0x1c443bd875f08ca 0x15541ef823d13aa 0x52c3ac846b07aa 0x1284251849b061a) (w 0x19643d18579091e 0x1d6c1a688310ac2 0x119445188c2808b 0x34414875f069a)) (q (w 0xd7c078c7a31062 0x138c26d875b008a 0x1e8c01d84cf09ca 0xc43a682150cb2) (w 0x6ec2b286ee8077 0x1d1429e814b0626 0xd6c2c8858b116a 0x1d6c23282150f46))) (q (q (w 0xf743aa875909de 0x196401888310076 0x1d1429e832c808b 0xe7408cc35b0b16) (w 0x1d643a687a3008a 0xf743aa84ef0eb6 0x196401888310076 0x1d3408c87a2808b)) (q (w 0x1d54277875b0eb2 0xc4418803b07ba 0x5f428d41198cb2 0x1142518119073a) (w 0x191a022c6591062 0xe343a2853d11ba 0x1194022843f06b6 0x34277875b069a))))))) (q (q (q (q (q (q (w 0x1d543ac874d042a 0xc4418803b07ba 0xee43a240458cb2 0x199c1f384790626) (w 0x230c25b848f0a7a 0x1d6c1a6846501e2 0x1d6402284cf09b6 0x1d3401d83dd0eaa)) (q (w 0x1a343d188310062 0x3610a8659001a 0x1dc2018c0330b4d 0xedc0c1400d801a) (w 0x1c4432586e08067 0x272a01dc00d0e4a 0xdf2022c00501a6 0x110424240f19082))) (q (q (w 0x56631a81828233 0x2420e1c47506c9 0x18a41be4215801a 0xb362f8837c8477) (w 0xdf2143c2870aed 0x167446c42e38cfe 0x2ac11c432d89a2 0xd1e2d285c6866b)) (q (w 0x2202111c0970445 0x64c0eb8249125a 0xd6e0a4896286af 0xb321b0c13b0519) (w 0x156443f42cd869a 0x146a1bbc2a90a76 0x2a41e643798dda 0x1a8a1c6c3df085a)))) (q (q (q (w 0x524277817904a2 0x20dc205422b8456 0xee646b858284a3 0x2421e0c23b0c35) (w 0xadc10a43cb83ea 0xae41dc421585e6 0xb1c16485ac8773 0xb260b18814858f)) (q (w 0x26ba171c2e30979 0x20ba0cfc5bb033e 0xf3e0068795119e 0x1aa21eac1e90395) (w 0x143a1eec1510b7a 0x26ec25842e585ca 0x1d62086c007021a 0xc4c01943ef907a))) (q (q (w 0x3c607885108067 0x1c7a02bc0570dc9 0xf841e841c98392 0xcf619e87248823) (w 0x1af2212c2e70eb9 0xdc43a2442f807e 0x2223ac75f0e9a 0x1c64370447b8f16)) (q (w 0x1d343ad87630e6a 0xaea240c8430e22 0x2fc0a842bb8742 0xbc441986f4890b) (w 0x886028822089af 0x165426dc2730079 0x135c38044e781d2 0x1cd428086f509ce))))) (q (q (q (q (w 0x136e41784da89af 0x155c50a44e784e6 0x139e27984e68a23 0x1cd2289c7950079) (w 0x10b400d44e789ce 0x13942c889ef06ee 0x8bc48f891305ae 0x8400f89008a2f)) (q (w 0x17fc0da878a803f 0x6d44598912836b 0x6d600385ff014a 0x156407084890359) (w 0x140da82670c3a 0x42c39941ad845e 0x18343a086dd0232 0x52c17a811d05aa))) (q (q (w 0x1eec2a181e90562 0x13e4265873b0e3e 0x38424486f508d6 0x1a6c273800d09ae) (w 0x3ac117826702f6 0x42c46d41198c3a 0x20fc2b98401023b 0x7c30e81ad05ae)) (q (w 0x5ec299824f0296 0x4720dac22f04ce 0x9d4147411d845e 0x140c08e85990ae6) (w 0x52c0da87bb13c2 0x5ec30e81ad02ce 0x8bc299824f04ce 0x6b434d84e70656)))) (q (q (q (w 0xcaa08cc1190c3a 0x99c30e811902c6 0x47a08cc1ad045e 0xb5c16a897b020e) (w 0x6b411784e70292 0x8bc2dd8220823b 0x72439d411f9206 0x139c27f84fd0dea)) (q (w 0x220dac69b0562 0x92c0da832b023e 0x6b427380d301ae 0x11ea08ec119023a) (w 0x46408e80fd01a6 0x1b42e1865c8233 0x123423280370932 0x74439b81e303ce))) (q (q (w 0x5340b383d50396 0x1584005895f04ce 0x17b438f873d030a 0x3409283e711de) (w 0x1ce440984d709ce 0xa9c0cc82a9009a 0x17d4050800880db 0x173c4df87248143)) (q (w 0x184c01f80930f6a 0x5407c88ef094a 0x34c13385d3029a 0x1b427984fd0142) (w 0x1340cc81b3036e 0x3415482a7030a 0x135c37a811909ce 0x1cb42558722802b)))))) (q (q (q (q (q (w 0x13639487270e42 0x1b3a036c1490ab9 0x7a40f3876d06f2 0x20406981308143) (w 0x4c208fc10b023b 0x13d411541ad8f16 0x6d600281da8367 0x19ea068c00501a1)) (q (w 0xbc43db41b78b3e 0x72e02084268393 0x13020edc83506b1 0x10432542218006) (w 0x9d631284d68457 0x135a17ac42b09ad 0x10410a42ef85de 0xd6602083b8842b))) (q (q (w 0x15a21bcc59d0a9d 0x41c29f43b98b42 0xdde29b837687ab 0x2820cfc007033d) (w 0x15bc04d40a183be 0x109e2d1889e8137 0xd5a175c2eb0b71 0x3417c4357833a)) (q (w 0x168429542f985e6 0x70617881c08857 0x19e2178c59f06b1 0x152c04d410f821e) (w 0x31e06383ac8137 0x7421acc5010de9 0x224a1d6c4bb1106 0xbfc2c8826909ca)))) (q (q (q (w 0x11ee289803d105e 0x217443e846b0a2d 0x224c16784e70702 0x9a426d84f10a26) (w 0xe7403381a08933 0x123c09e82350d96 0x18b431486970ad6 0x1f2c18980af0c66)) (q (w 0x14ec53983af0e8a 0x130616e89f50a7a 0x16401481090261 0x11342608261027a) (w 0x1bd43ac84e70892 0xf3c16e84e50402 0x13bc23d84f108d6 0x52c13884f50932))) (q (q (w 0x144c1348761007a 0xdd4254402989b6 0xa409b845507d6 0xf3c10084e51216) (w 0x11ac134847b0296 0x13c4289803d09de 0xa6139826f09b6 0xf6365877f0c91)) (q (w 0x1faa02cc23b0d49 0x8cc29d42698a9a 0x3fc166426f878e 0x1ac43a687350eb6) (w 0x23cc48d894684e3 0x20bc50d875c84e7 0x23cc0df8946859b 0xb9e17382ac837f))))) (q (q (q (q (w 0x1c72012c0250ec1 0xf1e37586d9058a 0x10f2057c313015d 0x1cea045c4390116) (w 0x235404843cf942e 0x19c0f584be88f7 0x1266269845e83d7 0xab225fc62905a5)) (q (w 0x13441c144c1869a 0x132e2a5890c8707 0x94600684d304a1 0xbda262c18b0989) (w 0x12ac3b344d3801a 0x1d243ba87530eda 0x139e0f4850e89b7 0xedc1b888230385))) (q (q (w 0x144e28e87808387 0x6260c480690381 0x12da10cc0c10431 0x273a1b4c36906da) (w 0x24221b6c8f30996 0x119438944b7889e 0x10b422a45178e2a 0xf7e2c7853107be)) (q (w 0x70409284b5131d 0x706189823b05a6 0x185a1b6c1bf06d9 0xecc2858039062a) (w 0xb4c1b4832f0776 0x130433a846508be 0xdf433f8629069a 0x28fa01cc3670c86)))) (q (q (q (w 0xdd421942cb8596 0x1da41e183ab06de 0xda60148724865f 0xdbe08580d30169) (w 0xac0bf8225051d 0xae014802304ce 0x3fc3ae84e706b1 0x295a1d5c029001a)) (q (w 0xece3ae875b07de 0x612080970001 0xa400684d7085d 0x13cc1ac838106d2) (w 0xeee46a86bc8483 0xda43b0878f0eb9 0x13cc37a87590f96 0xaa217c2410272))) (q (q (w 0x10bc0b3832301a6 0xae280824100ee 0x83c3de84f909b5 0xd9443988ef0c26) (w 0xa4006838109ae 0xda427986f5045e 0xac400a407786de 0x9b40a58077118a)) (q (w 0x9dc1b48029001a 0x13f4015838109ae 0x120c3b140158a02 0x1952015c7110eba) (w 0x1af40f48717026a 0xa400683bb118a 0x135c28083690dea 0x82a00ac0150702)))))))) (q (q (q (q (q (q (w 0x1441640778c6a 0x97c27c80de82cf 0x13f4041848b0ae6 0x37e2cc80d90642) (w 0x62c0db86630975 0x251c388876301fe 0xd4c1b985ef0232 0x291c3ad8349140a)) (q (w 0x13cc00287b509f2 0x104c06c8a8311da 0x140437a8599139a 0x37c2f7420b8702) (w 0x3644768599000a 0x163c1d540df8416 0x108415886770a7a 0x11ec460839d0836))) (q (q (w 0xd4c3af839b08ca 0x13e43ad80df0786 0x1d642798029001a 0x16644e6832109fa) (w 0xebc1c084d70a02 0x20c10580d911da 0x561b484f3002a 0x236c05480a50c39)) (q (w 0x24f2041c22f1226 0x19c26040a9944a 0x82e40b800881bf 0x4d4212867d0d95) (w 0xc3413483fc8483 0x13fc0b64269939a 0x205c13082ae8643 0x52a191c0f90336)))) (q (q (q (w 0x9dc13681d5054a 0x1d7c2ba89db0f96 0x174004875b0e8a 0x187409884fb0102) (w 0xc8c00c84d70702 0x1fd407c8133083e 0x7563fa832312be 0x1d62152c8cd055d)) (q (w 0x75640d81d50642 0x1812164c2c904cd 0x41c1cf82af04ca 0x257c069807d0336) (w 0xaa2132c1d50af2 0xaa64ee82af1122 0x99415489dd0591 0x18341db84228553))) (q (q (w 0x1f0c17e87470ede 0x7740ef84f50eba 0x107c07582c90546 0x6426b83810b2a) (w 0x240439282c50882 0xaa404084fb02c6 0x204098857904ca 0x206437082650552)) (q (w 0x1fd440d81d504ca 0xa405641d582da 0x13ec154c1d504cb 0x39404e80c4858b) (w 0x194030863b0322 0xbd413a81ab0cee 0x1b2c1a6886d070a 0x714020875b0f36))))) (q (q (q (q (w 0x4dc42182c50552 0x4f42828425083e 0x7542bc84d70702 0x160423984ae80cb) (w 0xaa4314867f05da 0xe0409e8505084a 0x372062c1d509ae 0xb1c2d380bd004e)) (q (w 0x160c04e80ed022a 0x1904356845f01ca 0x1940f980c50b9a 0x134436586e10e02) (w 0x135c2ca875b069a 0x4dc421813d058a 0x107c0ea85790052 0xd404e8190817b))) (q (q (w 0x117c07284bb001e 0x18ec42381ef0982 0x19dc3658065104a 0xd3426883830652) (w 0xaa40e285950082 0x109420f81371086 0x135c1c0813d0a0a 0xb143ad81d50af2)) (q (w 0x4ec36b4065817a 0x19603281d5013b 0x4c2013c027008d 0x13d43ae40478172) (w 0x19603282a9017b 0x1c0436b86070ec1 0x1d6c24c8734818b 0x1394452851a81bb)))) (q (q (q (w 0x3b6263859081cb 0x220208ac4070909 0xa9c492886104ee 0x6140ee419183ae) (w 0x75601f829a8357 0x61421c859b0555 0x134449184b90692 0x85c1da852683df)) (q (w 0x19bc33885a70bbe 0x5dc28484d90a8e 0xcc401b800f035e 0x17b442281d1094a) (w 0x21cc1be87a711de 0x1194171836b06ca 0xde11d82ec801f 0x24043831f0369))) (q (q (w 0x11942c04017802e 0x384058801a835f 0x5ac3af41f38a02 0x85e44281d682d7) (w 0xc9a11dc12d0a81 0x25c401184eb060e 0xa8c2ac83770012 0xd8a13ac131059e)) (q (w 0x1d843ae875905de 0x1f2c13a80b9105e 0x5fc11d81dd0336 0x52c29e854b02f6) (w 0x13ec3a2827b03ae 0x26d427a8501059e 0x14a11dc4ff01c2 0x234a13ac8f3071a)))))) (q (q (q (q (q (w 0xd8213dc38d0a5a 0x8ec0c9890504ea 0x8ee167802901c2 0x52c16585530635) (w 0x8ec0ff81fb03ee 0x13d410b41ff859e 0xa424b8457033a 0x1b210bc1ff059e)) (q (w 0xa40ff82170326 0x21cc1f7852283ff 0xa438082590be6 0x135c27e870111a2) (w 0x18443af80290702 0x180c1078005027a 0x14f40cb87450bae 0xb3c0a48447050a))) (q (q (w 0x1b40cc87d50372 0x11d210bc1ff0052 0xcea11dc0eb015a 0x1d7439a877f1136) (w 0x1bd4212875b0d96 0x4f4085823b0b2a 0x6640c288cf03fe 0x6e44b88217087e)) (q (w 0x216211dc02900da 0x2541f780bf076e 0xa438086d70e9a 0x135c37a810b09fa) (w 0x1d7c10b823b0702 0x15c40cc81ff0e8a 0x111c14287d50ae6 0xa403681490372)))) (q (q (q (w 0x152c1464217859e 0x1b5a11dc0290faa 0x12240174275860a 0x4ac1f58009090e) (w 0x4f44f58107025a 0x24140918a43028a 0x152c02989ad08d6 0xa9c13d828b11e6)) (q (w 0x85c09d823b120a 0xb3c0148149028a 0x1cd210bc979005f 0x1c04365875d03d6) (w 0x7ae21286f50eb2 0x1d643ae84910189 0x1bd44178761012a 0x7fc10b80290e8a))) (q (q (w 0x3160ff8029015a 0xa43a288d10e01 0x544189869a84f7 0x1c0412d85f90c6a) (w 0x99437a80950eb2 0x1d1410b87cb018a 0x31613d81ff0052 0x54608584e10115)) (q (w 0x312132c0290e01 0x2fc1c5427b89e2 0x2b413a429b8dae 0x1d1427b86a3041e) (w 0xa401781ff059e 0x85c4178265018a 0x61a017c13b04f6 0x20a2062c21d0426))))) (q (q (q (q (w 0x48c4e683df03fa 0x152c04288f306f6 0xbc4d5835b13ae 0xa4358882f059e) (w 0x2a140c28123801a 0x7fe132800c83fb 0x26744698609066d 0x115c27981790036)) (q (w 0x12544d589eb0256 0x1e5409d82cf005e 0x2a140fe81850052 0xc3c25f4217801a) (w 0x2412b848b0bee 0x4b4095810710aa 0x3409e80290b2a 0xe240984265841e))) (q (q (w 0x3417f82aa84eb 0x42c4f3826484f7 0x1cd40ab806704f6 0x13c411984f30eb2) (w 0x2a140e2818503fe 0x340fe813d0d96 0xa7c22b4265842e 0x52a154c00d0052)) (q (w 0xaa40068a35120a 0x2a140c282650506 0xb4a132c00d042e 0x19c1898257062e) (w 0x279c3ac873502ae 0x9ec08584f109e6 0x165410782650e8a 0x1b2c542818503fe)))) (q (q (q (w 0x7f600681fd027a 0x11a132c79f0019 0x2a1213dc25d00ba 0xa0c13242a990be) (w 0x85c0068a85058b 0x85c0fe82a8842f 0x7243c28a1083fb 0x3405f809c842f)) (q (w 0x55c1af409d83fe 0xb2e03384308553 0x17dc20a82ef83a2 0x1d6439a815704ae) (w 0x1c042ca84f109e6 0x83c0fe800d0052 0x1d144e683fe85eb 0x19b42fd8259017e))) (q (w 0x2ac02984630972 0x259c09187b90fa6 0x23cc042837b099e 0x1d6c122820f0b2a) (w 0x1b5c14180290e02 0xbf6006882f050a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,35363220289262872636243974),(6,1572993),(7,174245177230202167180350143428537725829158),(8,10847144907794660253719),(10,136903090692231),(11,534855083633995103040919691402),(12,1761343),(13,1094496220117393614),(14,116009685147786),(15,1094484123408851079),(18,9335169514956806168638),(19,82209907568657337927475207),(20,1581239),(21,1135039059975479343),(22,128103306305670),(23,139102583791803),(24,1751915099662180358),(25,103367400792108542871592982),(27,38689574240771459292643390),(28,2596433187819015570080188353462286),(29,1441257446358351934),(30,747768377314694165829284913190),(31,1080969473349263407),(32,516155),(34,1089973376687325319),(35,10335928343),(38,7505090787060779112545626662371378),(39,69521389070625237620080840),(41,1139547611231699154),(42,15717511525130361974661126),(43,916146356987535491015058538524),(44,316946806011882599434980302862),(45,15975362285431414972430),(50,8389353535),(54,9335142475223409205418),(58,788223404620783751),(59,1932092624492707862),(65,8966135553199758074039),(66,1139547611231781052),(68,950362337122140307),(69,8929210537655118545042),(72,576496490592567344),(74,126456051392551),(77,5132066197918740406717715165331656),(78,8657756183),(79,954879131560116373),(80,584378429263391017159820189743),(84,76171477315281166639186055),(86,12215238719),(87,12618036865563303231567),(88,1099011914909573335),(89,15436898479),(90,113809789468807),(91,139102919409821),(94,1433712),(98,284758549830683712087677796358),(99,96217603448967),(104,8486488680436113793171),(109,963870386017198219),(110,70729761082525511001292826),(111,100949253950924861789822993),(112,1859759),(113,134154512908402),(114,76473745654655874680357037),(116,12885418031),(118,9335043406478376927403),(119,198094285300995604837313069070),(120,4722875446807511941168),(121,990912328102002771),(122,1035947225669755014),(126,1094478076094898315),(127,138554573144173),(128,8080516178031825715357),(134,8634062628076712738963),(135,8929210537654111821963),(136,7084337940011500634262),(137,1139547610090455154),(138,12618117929805699014681),(140,133603213631566),(141,1094502817254269082),(142,100617059254407),(143,986391135013691527),(144,139104932995265),(145,1080992565980119169),(146,28186771518),(148,66497856833793073716871316),(151,9335174031210079281335),(159,9150454355355659206813),(161,222104838832168),(168,8929210537655118823611),(169,13208413748962376736809),(172,1932092074401251350),(174,1914089222441812010),(175,1139540462124204220),(179,8929061901823173116039),(180,118207567044679),(181,9335174026812032729202),(182,12886327359),(183,41874576557865098696580131602163679366),(184,9298086840439994327101),(188,1974499),(193,1540278906820018198),(195,32340684347767820887670790),(196,38689426612764127604891659),(199,13355924648406880313355),(200,5132048865247069841195498869194922),(207,8929282580404407320715),(208,12322888959833724805134),(210,9187573047676051800214),(211,1396179110363324454),(213,792729752825872427),(214,846779544618819726),(215,896306371617738378730550288463),(216,68312389450507019835555954),(217,133606837543093),(218,8486470650642897944723),(219,175930249584699),(222,102816485351599),(223,1139547611231649965),(224,2596413379568870830008062401961998),(225,3813556033751113162182670510907454),(228,11142297321521979711530),(229,32340979549720044529565710),(234,747788326361744865268194467854),(235,9335151511563211866284),(237,1053963273782313099),(240,1819489987075645487),(245,72544035606993247350685783),(247,7708211984171665776226566818062434),(249,1099011914573996207),(254,128651517878315),(255,1056822),(260,5132063721736688653471193010454680),(261,788214607252701318),(262,968389380350853254),(266,35738087718941),(267,284758551638698822890219233322),(268,93694961032858202682998803),(271,8929174493463661822102),(272,1094492919501873291),(273,34456525915544702910005271),(275,1139544311555612853),(277,1441222253865295901),(282,9335137996364538454189),(285,9335146982120967463064),(288,594273484329533336581885665339),(291,9335174029561348661427),(294,1094495120404332698),(296,4908922545916147892858507464523802),(306,103916399558785),(308,75264598429080214484648136),(309,1253439),(311,1094498968694907027),(312,76171182126839191988322346),(313,9335174031209676570792),(314,8486470663288825004182),(317,93697432896561880404115471),(319,1558295504352788506),(323,75264192533143952200892568),(324,136352328237208),(326,136351657074840),(330,1414163272303001642),(331,1414163272302936090),(332,1414162721943142426),(333,846824134927031063122482487351),(334,4722830383871055749134),(338,56523849896095908864639110),(340,132494842519591),(342,1504246261309063182),(349,12322933991431280402446),(350,8486322008206566809616),(354,1121502422772441217),(355,1747465378990456861),(356,6899906540167461298326),(357,106108174065679),(358,1693489815441162356),(361,1504245711217672206),(365,576494840855281686),(369,4722848421910810181674),(370,316946806196318514975489785870),(371,100952906644960378473758734),(373,1950129011758071855),(374,12322906976431257542726),(375,91281020179935413154431014),(376,563009333223759931),(378,1085496165070282799),(380,1441187619047702576),(382,626471110977435108880816283690),(385,73450877460084016599351430),(396,936862535235256395),(405,102814740267142),(406,4612208498113751007292),(407,8966104026352763650192),(410,1089987120515678387),(411,9150553451042148909206),(414,105563586273341),(415,120960977617083),(416,12282159190),(418,56826413428426639160983694),(419,62126769553455),(421,27506161805062804009533446),(423,8634067138824709456076),(427,5132048865245557208181454417551531),(428,1695790),(429,9335174029561348718773),(431,1974374),(432,136352395346093),(433,576527280542253118),(434,27918336062),(435,28723642430),(436,1499200),(438,1139547611231650008),(440,38689869393186286123597850),(444,4612208498113751253054),(446,28455206974),(447,1139513522210095274),(449,13577366650333239771216),(450,13577366650333239574576),(451,79169199677487),(455,4722848400468722704410),(456,38690238400125353480118301),(458,66196621656182437750923407),(459,79173427666991),(460,4722848401019082522671),(465,968358591810584710),(467,75264635318065312367788238),(470,267427389981714202635886968846),(473,109417084915129658790273098),(476,4464621029225822404656),(477,8855220860889174908990),(479,1139544310817661106),(480,316944992623171196288982704190),(483,1135009371148263485),(485,4722875425365827223569),(487,8855473096552094556231),(490,73148092607368896418242694),(491,921139219441970303187357696050),(492,931043344366755122988932988980),(494,34759864332729216101965846),(499,3449191),(501,121510666248348),(502,100953275899619970961244239),(503,128658296430691),(504,4612194984016132833342),(505,38689869460746876463071270),(508,1695856),(509,133055739748507),(516,1139531116342124698),(517,856725237389638869256136818714),(520,1103514964244193426),(522,3481903),(524,136903761952921),(528,4722888963654916128830),(530,131955220938833),(531,1042418959786412277015595376678),(532,4612231017210392854588),(533,544997684231733310),(538,968374536943911051),(541,98967926169768),(547,9335169527061367193780),(553,66524816007216),(556,37783101309046415067316241),(558,70373106638865),(559,12765628834750780792858),(560,316947410622438421332469669935),(566,599232500292500697545736077446),(567,4612194984014522073136),(574,108202698242195238399959087),(576,76170960693846115024601135),(577,563012080190840879),(582,38689869460746876731506730),(586,1139516821147631786),(591,1135043461848514738),(594,4722645732437975711782),(596,74962293209714411527602344),(597,111829881547431942942285874),(599,1433702),(600,8634062630277010899082),(601,8966153571994233585811),(603,1139544310683238557),(608,12322906976431257542670),(609,14430126233),(610,4722848401019082498074),(612,102816283992218),(613,1139547611231617193),(614,544997681681326127),(617,1441257438237409340),(619,639039),(630,623994626214584615929455706284),(645,13355924648408021327914),(648,9335174029561348759733),(649,9298280541962477576307),(651,8634112156672665083962),(660,4722884429816101527578),(666,968376735967191175),(674,8929206034605582499975),(684,133605830647955),(685,9150688575523980214422),(691,109412029908202684592807978),(701,995415378779332754),(713,986406528444915883),(715,76473745659151227903459498),(723,213856219643910),(724,9335151499467107565724),(725,10402971706),(727,224853617901608),(728,222652312666118),(729,224851335921670),(730,106114953126063),(731,8855486620552029077654),(735,3547451),(736,1058466323049431179),(738,9335151508261589835914),(740,3514641),(741,131953073455153),(744,139104597278893),(746,3187043),(747,1139516821147631770),(748,162181455118376),(749,8929210537655454359691),(750,120410416005259),(752,810745251451175057),(753,118209245298823),(756,96218677321870),(758,3547439),(759,1089990971155439762),(762,8486326530506415587462),(765,3547447),(766,128107534688406),(775,18777536205649432948052211607441383438),(777,3547457),(778,222656742391880),(781,100949254004974105169363023),(782,1094477526070411414),(783,74960485176575464903475342),(784,139101174472872),(785,12765664862997775466522),(787,1094495120403939478),(788,3481935),(789,3514703),(792,3449175),(794,3514711),(795,8080520683831147503784),(798,3416411),(801,3514715),(802,8855473083357954695207),(809,11437445232199360462895),(811,17833685210871661313736710),(815,297140370178357800864439525423),(816,7261399777570449922909246547361830),(818,7084252354570109820987),(820,134156727500975),(826,38689574245281106435366974),(831,3481963),(832,73450766923757856256327884),(833,284742833647423240271369945094),(834,968374537145409671),(835,981890284097585215),(844,1135012671428460607),(845,1974350),(846,118211594215559),(847,118211392782471),(848,856730678146176996341057290266),(849,8633923006042299809964),(852,1396179110363324438),(855,1139531114798727325),(856,16913399937),(861,316947410474810426097557692478),(862,70373106761776),(863,8855283929978474725434),(873,1094502817254269129),(886,132505379938449),(891,1286160),(939,15827788350986566361114),(948,1094495120404390089),(959,95667176218673),(963,136354877808745),(964,9187460452737296728210),(965,103366643605651),(966,3449209),(968,1117012018828288152),(970,16913465473),(979,3481959),(984,8486484144393913065499),(986,116562259992721),(992,136349643120727),(994,13577312602188029632529),(995,1094477525801844870),(996,118209782169742),(997,136353804386393),(1000,8597218685024632193230),(1002,139104596893867),(1003,102814404690054),(1004,1135022565288525917),(1005,1139547611231568050),(1007,11806492703664571375664),(1009,3449143),(1011,3416379),(1014,14020088508102268911676),(1016,1892398),(1018,1523775),(1019,9597206574),(1020,8929066404873044705419),(1021,14698111110),(1024,1187864),(1026,9298276039463032750258),(1028,139103053766856),(1031,120409073827982),(1032,842269349062525062),(1034,12550627462),(1035,96217603424395),(1036,102816082477195),(1037,12886392895),(1038,113811198787734),(1039,2580791),(1040,1139547611231699122),(1044,1139547611231748312),(1045,85768014356507),(1047,16644964481),(1052,9298212941231439749181),(1053,13208413754460270542886),(1056,3481969),(1057,138553096110173),(1058,13208386729564038815782),(1061,1441222253865197585),(1062,1974318),(1063,3449203),(1067,16711606444),(1069,1139543211641249949),(1070,9335169527061702738093),(1072,842273747646120104),(1074,18740379571080682969284622),(1077,8633918497494601515146),(1079,136355885326525),(1080,1918659564040838266886),(1081,3416435),(1083,76473708765672976156090523),(1084,995413729243398294),(1085,91277847263391892178780174),(1089,2973999),(1091,120410617364555),(1092,38688983890914605919617038),(1093,1094495120404078731),(1098,13208332681418425950255),(1100,8486430115490425069607),(1101,119860592730187),(1108,614082942625253195102747631663),(1110,79170139185167),(1115,136352328163480),(1118,3416427),(1120,27717009470),(1122,70373106761788),(1123,120409074057386),(1125,842273746773426310),(1127,1139543762806513837),(1128,83568722632727),(1133,8966135553199758000274),(1136,27717009467),(1139,118211594494102),(1140,120410617782426),(1141,120410952851598),(1143,28992077886),(1144,97315369525310),(1145,1139547611231649980),(1147,1693419988130340967),(1148,7084387452663326171179),(1150,1139544860841803964),(1151,950361788171845811),(1152,1094477526070509718),(1157,133605831188693),(1162,1089998668676251814),(1164,1441218405574500369),(1166,1441220604597878813),(1167,133605831123122),(1168,120409141239986),(1172,1099011914909311159),(1177,113809789468811),(1182,118761685926023),(1183,8486475169637500305608),(1185,13208413754460270772294),(1187,1139547611231781084),(1190,16980476085),(1192,9335151511563212128460),(1194,13429788193594314154028),(1197,1396151622304153638),(1199,12282159242),(1203,130304208887976),(1210,1040449725516931207),(1212,16711688364),(1213,76169411027718040785748122),(1218,120960977551547),(1219,9335174027361318961352),(1221,108202661326189092844003375),(1225,139103053611165),(1228,8929206035155875692742),(1230,1139544311555875029),(1231,1139544311555596466),(1232,9298239962829606625341),(1233,76473745663672971553325268),(1235,9335137985368885264541),(1236,8855473062466562695215),(1237,1139516821147566234),(1238,1139544861915488429),(1240,8929066404872709161106),(1244,1139543211641364653),(1245,1053958323832209555),(1248,599233709255209296722970951818),(1253,8929061901822569136274),(1254,136903762043084),(1255,12684984488),(1259,8929070911221921120426),(1262,842273747645841542),(1265,8892393620597372199057),(1267,128657491869771),(1268,9335174031209609765079),(1269,120409141239978),(1270,986403230916870298),(1276,8634098644228005576842),(1277,9335174029561080512725),(1279,195610243976937196917075599370),(1281,1099011914909302966),(1284,1121529913046393045),(1285,1094495119531794579),(1287,851282596369686674),(1288,108203104088588605979025455),(1289,1085495068377850032),(1290,9335151511563211907253),(1294,9335174031760506552529),(1295,1139544312226742453),(1305,1747432393037717551),(1306,102816485294234),(1308,133605831155925),(1310,981904030141407378),(1312,1094478076094660755),(1314,1117012018358452376),(1316,1139531116342476954),(1319,972895730300936330),(1321,15975159617400802197518),(1329,98416425255046),(1330,8966135548799832473746),(1331,1121496924408742032),(1332,124258908258418),(1334,8486470663288824971398),(1337,1094498968963571890),(1338,1017933926738837618),(1339,73147133372170714242826386),(1340,1094498968963571893)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573325 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e2c3ea857307fd 0xcd401785970296 0xa0c17e82370472 0x7f401482f5105e) (w 0xc6211bc00d048a 0x13cc35842f5861e 0x4f436580670e6a 0x219217ec237001a)) (q (w 0x7fc17e82a90b2a 0x8dc10781fd0d62 0xaa616e8978846f 0xbf6006882f0d62) (w 0x55c13dc27b0395 0x18043f184f10eb2 0x1c0438880a7052a 0xa42ca82cf141e))) (q (q (w 0xc1600682b1041e 0xa5440f859504f5 0xa45078711014e 0x7fc158820f001a) (w 0x13c43ac8157058a 0xbf4182879503fe 0x7f400682370eb6 0x341418794846f)) (q (w 0x29cc279848084f7 0x1f8c12d42c5846e 0x55c2ca81d10bce 0x19c34d42fd817e) (w 0xb143a282fd060b 0x11c423581ff03fa 0x3409e86cb026e 0xbf636b827b04ca)))) (q (q (q (w 0x1d7c10d83050395 0x3409e86cb05fa 0x7fc0ab82b10eb6 0x4ec13d82650e22) (w 0x1e52132c35f001a 0x14ca17ec00d04fa 0x2ec3414317846e 0x95c02fc06300be)) (q (w 0x17b42fd81d104b6 0x85c50881e50cb6 0x15c436b83170ebe 0x6a409e86cb0276) (w 0x11ac3ac814b02ae 0x1654247849b0946 0x7fc3ca875b03fa 0x279a18bc2fd001a))) (q (q (w 0xc663ad84bd09e6 0x96c12b81e500bd 0x17b42fd81c903a2 0x1c4449083190cda) (w 0x1b2c09d86d70cbe 0x6a409e815708ca 0xa0c278814b0eb2 0x141411b81fd0b2a)) (q (w 0x1e542b081ff0eb6 0x17e17e8265001a 0x279c1ce806701dd 0x259c279851b0e6a) (w 0x7f42ca8921054e 0x7fc0ab8317046e 0x52c09e86cb0402 0x3413282fd04f6))))) (q (q (q (q (w 0x2fc162874481df 0xc140e841e583fe 0x79412d85f7082a 0x1b2c09d86d701de) (w 0x55c235813d026e 0x7fc0fe859508e2 0xd7c02f875f001a 0x5240a2813e80bf)) (q (w 0x1a8a077c1210052 0x4ec006413f859e 0x7fe310800c83cb 0x111a132c8cf0d45) (w 0x34090827b8a3a 0x18ac0d04147828e 0x74419785eb0e8a 0x1b2c09b806708aa))) (q (q (w 0x146c509839d0dda 0x16442c683e90302 0xe042ca81470ebe 0x13c43ac8157040a) (w 0x51e00680290e02 0x1d141a4824d0e99 0x68415684c101d6 0x17ac3f3862b052e)) (q (w 0x1b2c03381d10bca 0x55c2ca839d0dda 0x60600680290e02 0x1d1408d882b0e99) (w 0xf9c14b847d01d6 0x1c042f285e70fce 0xbbc247800d0052 0x165448f81810a36)))) (q (q (q (w 0x55c2358205046e 0xa438084f10eb2 0xb3c38882df0562 0x7f434d875b028e) (w 0x72a08dc00d00be 0x1c040ab821b0596 0x1d7a0c0c00d0052 0x13c43ac81810236)) (q (w 0x51c16787110562 0x17c0fe869b0eb6 0xb2c006411b801a 0xa043e580ae828f) (w 0x29cc3a2853b075e 0x179c1a686310e9a 0x16540a381d1075a 0x1d6c34d823703fa))) (q (q (w 0x1c040ab811b099e 0x34014805f0242 0x2be1af847108d6 0x11940e888830971) (w 0xd7c0c0c59502ae 0x133c057875f028e 0x1d6c34d81fd0236 0x2be00680290e02)) (q (w 0x14544a6813b0515 0x3409080af0052 0x2740c1411b80be 0x52c2a98539075e) (w 0xc4c23e848f046a 0xf9c3a68a730e8a 0x1d7c2f3834d0c62 0x55c0c081d1075a)))))) (q (q (q (q (q (w 0x7f42ca846b0eb2 0x1c043ad869b046e 0x17c00680af0052 0x52a04ec4f10236) (w 0x7fc467858d049e 0xa3208dc51d001a 0x1d7c50f814b03ca 0x51c04e84cf0236)) (q (w 0x48401480af03fe 0x17e34d800d00be 0x3402f8283105d 0xa6408b8294813b) (w 0xb9c1a8808f0cae 0x25427e8735084a 0x1c043ad814f02aa 0x1b2c006802900be))) (q (q (w 0x18ac2e485e50fce 0x7143bf81cd0bd6 0x16a2057c1fd0b2a 0xefc2a587db0786) (w 0x69c05f875f0e8a 0x179c3f180af04b6 0x1b843bf81a9039a 0x7142ca814b0e22)) (q (w 0xa4380823703fa 0xd6c142813d0dae 0x3404e805f105e 0x27402f875c813b) (w 0xffa04ec00d026e 0x16442b983fb0256 0x1a8c0dc87d50476 0x27401784950bae)))) (q (q (q (w 0x714006882f050a 0x1ac204ec05f046e 0x27604e80af80be 0xebc231851f14d1) (w 0x27415480ae822f 0x17c417409d801a 0x3204ec09d015f 0x4ac2a2411b827a)) (q (w 0xbc2eb8921102a 0x20843af865f0e2e 0x1cec27e846b0ece 0x51e2b086d100ce) (w 0x85c45e85070971 0x7243af85e507de 0x13f423587591042 0x1dfc36580670e6a))) (q (q (w 0x27411b81fd038a 0x46c01487010eb6 0x17c057800d0d62 0x27411b814682ab) (w 0x46c01487010eb6 0x2bc00686b102aa 0x17e00682ff00be 0x285204ec1370019)) (q (w 0xebc03b40af8aa6 0x51e3ed875e80ef 0x17a0aac9790019 0x4dc1f5418189de) (w 0x26b42c88573009e 0x1ac427b84f905ba 0x554006818100be 0x13c26f8154809f))))) (q (q (q (q (w 0x13e0c086b100be 0x152c01481990b2d 0x17040044199935a 0x24f41ff80cf0256) (w 0x17cc4398525075e 0x664388821b034e 0x14f42a585730ebe 0x55c3588155135a)) (q (w 0x13c02f84f70eb2 0x3401481810e02 0x13e408d81ea809f 0x13c0148745038a) (w 0x13dc0c0800d00be 0x604417404f80be 0x13d4417404f809e 0x52a02fc04f0dea))) (q (q (w 0x64c091411b86b6 0x1fda091c04f0dea 0x1d140ee812d07da 0x69c05c80bf029a) (w 0x1a2c2fd86290d52 0x1b5c01487010d1e 0x13c37a800d0276 0x148c23284ae8257)) (q (w 0x109429e85730256 0x13c37a81f70a02 0x484380821b027a 0x16a20c0c00d0052) (w 0x1d14209840f11fa 0x4ac2fd86a9017e 0x1b5c04e87010d1e 0x140421280290276)))) (q (q (q (w 0x48402786f503ee 0x276006813d00be 0xf74095c3130e69 0x13a44e68745017e) (w 0x1c0427f858d0eb2 0x13c37a805f0052 0x4ec36b8405001a 0x3402786f50a02)) (q (w 0x1e9c09584788333 0x1d1405f86a90bee 0xce429383af07fa 0x13fc3ac84a708ca) (w 0x2740cc8577091e 0x1c043af821b0302 0x4ec36b87110eb6 0xa414181210a02))) (q (q (w 0x3402786f500be 0xa40708a02813b 0x152c006804f0dea 0x11a04ec05f013a) (w 0x16fc354829901d6 0x1194291868f0bf6 0x17140ec87590a7a 0x2143af821b09fe)) (q (w 0x2740c2819512ce 0x13c37a82830292 0x1c443ad80290e02 0xa0c08d800d00be) (w 0x276006805f0242 0x27428881230295 0x3402f81210506 0x27602786f509f6))))))) (q (q (q (q (q (q (w 0x17a08dc4fb0de9 0x3404e82dd02aa 0x17e402875e801b 0x1ac204ec5330ebd) (w 0x13c37a84f5001a 0x231a027c8ef001b 0x3c2091c4b10156 0x19c44c40f1801a)) (q (w 0x22b439a412b857a 0xf0c3af4155827a 0x6563e3875e8303 0xbea0ccc52f0ebd) (w 0x147411c41a1801a 0x72628e83d08373 0x1d7a0e5c54b0ebd 0x342b641e58aa2))) (q (q (w 0x7fe28e83d283fb 0x1d7a102c3c90ebd 0x3428742178a5a 0x8de0068582846b) (w 0x15fa11cc00d0a19 0x8bc3af423b801a 0x8ce119875e845f 0xbda118c2310ebd)) (q (w 0x343ef424f801a 0x936126875e8503 0x1d7a142c00d05b5 0x24043af428b928e) (w 0xa5628e8998851b 0x230214bc99d0ebd 0x341b142a9801a 0x4960068124855b)))) (q (q (q (w 0xd9a15ec00d06c9 0x341be42c5801a 0xb6e00686748597 0xe4216fc90b0ebd) (w 0x28243af42ef801a 0xbee4f4875e85ef 0x1aea17eca0b0ebd 0x344704305801a)) (q (w 0xc6651c875e862f 0x272a18dca790ebd 0x4bc3af431f8a3a 0xc8628e8a76825f) (w 0x1d7a191c51d0ff1 0x14741fd41a5834a 0xca600683f2864f 0x1082197ca410ebd))) (q (q (w 0x127c3af4331801a 0xcee334875e8673 0x2172058c0b10ebd 0x24a43af43538a3a) (w 0x216042875e86b7 0x21da1afc99f0ebd 0x29943af43638a3a 0xd9e445875e86cb)) (q (w 0x1d7a1b5c7690ebd 0x34444436f8c4e 0xdde369875e86e7 0x2421bdc00d0731) (w 0x23cc3af4091801a 0x89e113875e86fb 0xf621c4c8db0ebd 0x34246438b801a))))) (q (q (q (q (w 0xe4600684a4871b 0xa721ccc00d1095 0x34230429d801a 0xeae28e89d6873f) (w 0x156a1d6c00d0a51 0x147446743b58a3a 0x43e28e810e877f 0x1d7a1e1c00d08b9)) (q (w 0x147410f43c98966 0xf4628e8544843f 0xf521e9c51d08d9 0x8843af43d58a3a) (w 0xf6628e85da8443 0x1d7a1eec5590ebd 0x3f43af401b8036 0xf7e340875e81fb))) (q (q (w 0x1d7a1f6c4270ebd 0x147402243038606 0xdc60068370808b 0x27021f9c51d1229) (w 0x3435e43fb8a3a 0xbae00682ea87fb 0x1d7a203c9a30ebd 0x20a43af405380a6)) (q (w 0x8ae006822a8837 0xb8a172c00d05c9 0x6cc3af42e3801a 0xd5e28e83568367) (w 0xf020cfc51d033d 0x4643af43c1801a 0x13628e804c8233 0x26c220fc61d0ebd)))) (q (q (q (w 0x14742f744218a3a 0x16600680588847 0x1d7a208c51d0821 0x1474036401f803e) (w 0x22e28e808a80db 0x9420dfc1bf0ebd 0x9cc3af42518a3a 0xf2e00683ca84e7)) (q (w 0xe3a213c00d1189 0x132c3af438f801a 0x9be137875e885f 0x6220e1c00d0385) (w 0x344784189801a 0x10ce25b875e8863 0xe5a223c00d0989 0x3406e4397801a))) (q (q (w 0xeee00683ba81bb 0x1d7a01cc00d0071 0x340e0426984d2 0x59e28e81668383) (w 0xcd21b6c36d0ebd 0x2a43af43358a3a 0x20e041875e8153 0x3a0c8c51d0321)) (q (w 0x3401b400f801a 0xde0f9875e801b 0xa6a0a8c51d02a1 0x147413241f38a3a) (w 0x2be057875e84cb 0x182a015c02b0e49 0x1e1c3e2429b862e 0x1043eb8710862f)))))) (q (q (q (q (q (w 0x1c9222bc0cd000a 0x115c014845d87fa 0x11b60fa83fc88c3 0x40c2d5829b0075) (w 0x140148131026a 0x11840fa86cb019a 0x2f422b80290e4a 0x16ac11684c8819b)) (q (w 0x2f2116c0050e22 0x1b2c39283fd03ea 0x9b40a5822d0082 0xa4066807904ee) (w 0x18f400c82bc80f3 0x1d343ad889b04fe 0x140405ec10b01d6 0x178c34e83af09f6))) (q (q (w 0x1a1c0328698819b 0xbb40fa86c8845b 0x109c41c81711342 0x18ac321840b07fa) (w 0x2f214dc30f058a 0xebc28085e309f6 0x52c0c981dc85db 0x33413e82830b6a)) (q (w 0x24f420b81410102 0x8a13ec53505da 0xcdc20e83f50686 0xa0e06e874c8047) (w 0xbb63a680650ec5 0x8241a1c8430506 0x8e014802307ca 0x8c1ff83af0179)))) (q (q (q (w 0x35407585350276 0x178c08584fb0102 0x9f428084f5019a 0xc2c0e4833a8047) (w 0x13d42c78951053e 0x14f416640bd89f6 0x1a5c27a8005017a 0x210c21f84ff0552)) (q (w 0x101401287248393 0x10fc42181c9127a 0x140427d80eb0506 0x2f414d40259036) (w 0xc9c20883af0802 0x6414684c301ce 0x9f40118141004a 0x3ac29a8005084a))) (q (q (w 0x13ec28084f501aa 0x8e06685e30216 0x1a1412282a30c3d 0x4f409c85e30512) (w 0x24f2012c0810046 0x75c08984110ae6 0x8b413840bd800a 0x2f428084fb09ea)) (q (w 0x3840c281930542 0x273a05ec4fb09ea 0x774153807503f2 0x3342f1810b017a) (w 0x8c0128081027a 0x7e40de814a817b 0x2f415181dd00ea 0x20401180cd0bc6))))) (q (q (q (q (w 0xa8c2f081dc80eb 0x1d4342827704da 0x178c0668023004a 0xba439240238102) (w 0x66c1ab8194804b 0x8c4d582cf0bae 0x2044155407589ea 0x226c1d940bd865e)) (q (w 0xc841918122819b 0x65627d80290b26 0x1d6c44d84ff0765 0x13ec17682cb0cfe) (w 0x1d627a8075032a 0x2f20cac2a90d4d 0x140403a802305fe 0x11043ab82c480eb))) (q (q (w 0x8c19541bd80ca 0x1d603a81c98206 0x12c20ebc0230011 0x22410642098302) (w 0x75c067813103b2 0xda044c0230392 0xcfc093816f0b0e 0x1f403a80230302)) (q (w 0xaac15784350646 0xde0e480890336 0x8b40ef80910e49 0x1b041e5870683af) (w 0x4943f1825d0df6 0x13d40eb81dd029a 0x1d4116816f026a 0xdc40c80b900fa)))) (q (q (q (w 0xaac15882af041e 0x72404484350336 0x17a40a540238046 0x8c16b807d146a) (w 0x724044819b0556 0xde2f1820a8047 0x226165846502b9 0x1c543898a110df1)) (q (w 0x5be1838a4482bb 0x726268834d05c9 0x1c92071c20f01c5 0x27ac38d41d788a6) (w 0x75c374872f042a 0x77c100843b0376 0x75e22681450292 0x146a0ecc25306c1))) (q (q (w 0x19c24786cb0752 0x1d6409281c107da 0x1c943ad8735012a 0x1bd4105c02504a6) (w 0x13d4278876103b2 0x1d140eb84ef09e6 0xd920ebc80909ca 0x28c28d886f0c6e)) (q (w 0xddc1b580b114ea 0x5e40eb818110f2 0x5140a482531012 0x10da0ebc44909ca) (w 0x27fa0ecc36507ba 0x8640c4821103c6 0x1d641bd82f910f6 0x1c943ad8735012a)))))))) (q (q (q (q (q (q (q (w 0x184c12987450e22 0x9402785fb0bda 0x60427a86f50352 0x13cc277817903b2) (w 0x94c4dc82dd0562 0x13c427281d70b22 0x128450e851a83af 0x21422481bb130e)) (q (w 0x13940eb81bf0396 0x1394218851a837f 0xe6437a41d78942 0x75c37686cb09ea) (w 0x184c40484450e4a 0x6fc1df8025009e 0x8361d489e283b3 0x149407583af1491))) (q (q (w 0x1bd40ae821b075a 0x94c24784a109ea 0x49442783e70a7a 0x13c427783bf004a) (w 0x13942c882b10ba2 0x5760df81d91372 0x1c94140837b0141 0x79c04842118436)) (q (w 0x1bd4108870b0d86 0x57428d86ed09ea 0x1554277804f0c26 0x26e42e882b10376) (w 0x9427281d90b22 0x1c2a048c1bf077e 0x194c3b2415d884e 0x57410d837b0e52)))) (q (q (q (w 0x13bc37a804f0bf6 0xac41df802509ea 0x6fc048835305ae 0xb841a9409189e2) (w 0x52416b827a8377 0x13cc278820a837f 0x13942c681e5061a 0x6a0ecc6f509de)) (q (w 0x8320f2c59109e6 0x75c392420b8942 0x48401289930242 0xa543a241d790b6) (w 0x1d64006861b061e 0xb2c314874d0eb6 0xb84272808509de 0xe74278869b089e))) (q (q (w 0x484012809103ae 0x18c40f941d790b6 0x273420c8745024a 0x216c22881d7080a) (w 0x13940908085004a 0x6ec0ebc2e10122 0x7940ec87448377 0x114404887250862)) (q (w 0x139417081bb0b22 0x1d120ecc4f5004a 0x1cfc00d848f08fa 0x1b520f2c4f3041a) (w 0x184c1f381e50732 0x1dac4d3804f024a 0x13d437a81d90e5e 0x164421981d70122))))) (q (q (q (q (w 0x9417084e50376 0x12a2077c0ef09e2 0x5142c883eb02be 0xb74100812109ca) (w 0x1172090c0ef0122 0x71c01c41bb804a 0x13d438686f50a16 0xac42c8843f09e6)) (q (w 0x1c5438783fd084e 0x94165867f09ca 0x198201cc0910242 0x13d437a815703c6) (w 0xf9c0d4850507fa 0x148c1098025024a 0xe416b858d0a7a 0x94092884f09ca))) (q (q (w 0x26c3e840398242 0x284250809b8ade 0x70c0c287450722 0x55c34d838100da) (w 0x10fc29e85550dea 0xb5c2c8858d09ea 0xe423285170ea2 0x48401284e504a6)) (q (w 0xe604884ef0ac2 0x1ca428581850755 0x1ca416b84650d36 0x13bc01c87230e16) (w 0xb2c33f814904a6 0xe60488121004a 0xd4c0df82b102b9 0x26c3a2406d89ca)))) (q (q (q (w 0x82c37681c30a36 0x10c41e186cd09e6 0x14f42c8843f0e9e 0xb5c272858d0aaa) (w 0x1c4c39384f50dea 0x484012806d0072 0xadc1d640398122 0x1b63d886e30e4e)) (q (w 0x9402786130455 0x48439281210072 0x14f427780568137 0x109a02bc4e50b1a) (w 0x26c36d80570562 0x86c092884f00da 0x48401280ef0072 0x1c9201cc4f10122))) (q (q (w 0x15e0908025084e 0xdd425481df0375 0x2141f483eb08aa 0x15c15885910b1a) (w 0x24407781210072 0x256a01cc14509ca 0x55c2328153018a 0xac40f182f880af)) (q (w 0x84c10e82a7030e 0x1c6c12b8185041e 0x11fc0c5831500ae 0x184c23281570a16) (w 0x4941f3804f0bf6 0xba02bc2cb0cfe 0x4412b406d80ea 0x28c1b7401184b2)))))) (q (q (q (q (q (w 0x2160d88a7507ba 0xcc2048c53d01c5 0x9c204dc3b107b6 0x41c19140a185da) (w 0x3161cb87248147 0x36a071c1590589 0x48640c80ef8276 0x5161e386650e61)) (q (w 0x59a0a9c1950fd9 0xf640ff40d981b2 0xe6a08cc3810232 0x1c2a038c0710f6a) (w 0xaa0a2c145078e 0x27b41d28141016e 0x254401541598212 0xf342bd830b07c2))) (q (q (w 0x46427c839302b2 0x35c0648029014a 0x5664af85010dea 0x11dc1cd834905c5) (w 0x1d640718391061e 0x1c440f4818b09fa 0x464392875d0eb6 0xebc05c84f900fe)) (q (w 0xd0406b8029014a 0xe0426b85010dea 0x34c052800902b2 0xd1c1ac407f89e6) (w 0xfe4052c38109ae 0x25412d41198e4a 0x4943f186f50e02 0x140427e838109ae)))) (q (q (q (w 0x294a03fc0b900fe 0x4ae1c8804f0256 0x1bd401484f10129 0x21ec279815482b3) (w 0x17b437a875b02b2 0x1c4427a8041009e 0x1d8c15f832c82ab 0x14f447b87610226)) (q (w 0x104107821b0676 0x56627f875901c2 0x2453683c51135 0x205c02e808105ce) (w 0x6ac14c4047808e 0x1d1402380eb025a 0xa140a680b9017e 0x13fc0ac873504ae))) (q (q (w 0x1e34162862b0a02 0x13c2df81250fc6 0x1b8436b80410e02 0x1c4409b813b027a) (w 0x1d6c0aa875d0052 0x11bc4f582ec808f 0x1040ef845882b3 0x1b2c3ad8711008e)) (q (w 0x5762808735027a 0x77c18081d302b1 0x56627a875d0ec6 0x21041c189790f0d) (w 0x60c0ee86330326 0x12c409883af003a 0xc4c090875b0216 0x1cd401480750e8a))))) (q (q (q (q (w 0xbb41e0401d8eb2 0x2fc0ac801d0e9a 0x1d640ae80750e8a 0x13d427f875d084a) (w 0x4f401487010eb6 0x140439a813b0dae 0xfcc17e401d8ec6 0xc3c1a4889b029a)) (q (w 0x1d6415d82e704b6 0x16431587e3091e 0x1d6c162812507e2 0x183a02cc7350d96) (w 0x61427f875907de 0xbb42588123040a 0x1d43a280bf00b2 0x1d7421280ff02ba))) (q (q (w 0x1b5c01487010eb6 0x1cd409e86cb0276 0x4b402e87630a02 0x7403e80810012) (w 0x184047401d89ea 0x5d40a180550b62 0x8d40d380bb09aa 0x8f405780270d52)) (q (w 0x52c2e487e30cee 0xb1409282a901e2 0x10940ef81fb03ee 0x55402380410eba) (w 0x1cd400e806d0e22 0x1b8436b86cb0a02 0x1d6c09b813b027a 0x1e2200ec0290e02)))) (q (q (q (w 0x3d2013c35d06aa 0xbc392404787ea 0x116c1a740558ec6 0x186128872080b3) (w 0x354039c0730261 0xffc1f1833680eb 0xaa430584d280fb 0xd1c39d408f81d2)) (q (w 0x1ac03485a6815f 0x61414986be80d3 0x8fc519806903a2 0x95c229820f012e) (w 0x1c1c322877704b6 0x4943f180af068e 0x23c15882cb082a 0x13ec00e406985e6))) (q (q (w 0x5b4035c029015a 0x8e01186f4811f 0x25e3fa80d31029 0x2056c8150fe9) (w 0x12ac1698521006a 0x1041a684650a16 0x135c189806b004a 0x18a433f884f076e)) (q (w 0xd3431186410c7e 0x2c075875b09ae 0x1d6a000c4fb015a 0x18bc31e827f069a) (w 0x3ac1db80010066 0x42c3a684d709f6 0x8bc16440018fea 0x23c3fa80970002))))))) (q (q (q (q (q (q (w 0x4257808e8003 0xa3c0fc8a668003 0xa7c2f481dd0322 0x13d416482250546) (w 0x19427d828d0e96 0x257c3a1808102c6 0x3e400086f30012 0x3a4083810b0206)) (q (w 0x9ac03580190fea 0x232c005c11d0003 0x6604787f50336 0xabc130881913b9) (w 0x2c00087f50032 0x2c1524019811e 0x1fd400c826304be 0x206a000c08f0002))) (q (q (w 0x682000c00100d6 0xd3400682d3011a 0x13c30982cb0c52 0xc431c400b8002) (w 0xd2c20682d304fe 0x9600084268033 0x13a018c0010589 0x415440358002)) (q (w 0x52c430837e8083 0x4309824e809f 0x1ae000828480cb 0x419482550305) (w 0x44c1af828e811b 0x25e00081ce811f 0x742056c0010399 0x40d040af8002)))) (q (q (q (w 0x3c6000825a81d3 0x95a07ac001049d 0x412e411d8002 0x48e000891c8243) (w 0x492096c0010559 0x415e41258002 0x56600082ca8287 0xc120aec00105b5)) (q (w 0x419441638002 0x5b6000833082cf 0xdca0bac0010851 0x41c641838002) (w 0x65600083908323 0xde20cdc0010855 0x41dc41a18002 0x6ae00083708353))) (q (q (w 0xea0d8c00107f9 0x4171403b8002 0xf6000803c8377 0x3720dfc0010431) (w 0x41a340dd8002 0x73600083ba8387 0x3a0e0c0010381 0x4006400f8002)) (q (w 0x4ae000812a801b 0x38a02bc00100ad 0x40a940e38002 0x226000808882a7) (w 0x26a008c0010021 0x4030409b8002 0x73e000846c80c3 0x1aa000c00100d1))))) (q (q (q (q (w 0xc82034c12d0122 0xf5407e40918052 0x4b6167826481fb 0x4242ee807f0879) (w 0x60421b41d186ba 0x216137808483a7 0x5a60cd81691075 0x666235819912e9)) (q (w 0x66e42287a702b1 0x16da0c7c351031d 0x1ca20ebc41b085e 0x2e409041d991f2) (w 0x3e007808883bb 0x48202fc17900bd 0x55c4d441e58bf6 0x2540f2803483e7))) (q (q (w 0x7de05c80f083cb 0x6520fcc15702d2 0x16c01a41fb812a 0xf202dc75b0e22) (w 0x108c20141ff812a 0x5141d642018802 0x836473830c8417 0xa1a108c4dd0515)) (q (w 0x1bd2016c02d02fe 0x1274404417f8326 0x45a0c9c36d0836 0x55c4c58121041e) (w 0xc403b8068822f 0x10fc0794069817e 0x10430581b680ef 0x4210ac76301e7)))) (q (q (q (w 0x16cc32740118bb2 0x7c4008421988d2 0x4607a82b50566 0x1c5c3bc82b900c9) (w 0x3743a64065806a 0x1d3444d862281bb 0x5340b4422d8eb6 0x5a606c8a6d043e)) (q (w 0x86c22984cd0021 0x10430587670e06 0x6ea008c1250fc6 0xf5c14984b912aa) (w 0xad42d786730d26 0x87e092884f0566 0x87c0bb81730335 0x5ce23280250362))) (q (q (w 0x5de2d786930715 0xdb2074c1f101d1 0x9ca0cdc211139a 0xbec0c9421184ee) (w 0xc2420983de8327 0x103c49f421f860e 0x2cc0294235877a 0x72c17d83a68167)) (q (w 0x3cc3b9423d8302 0x8fe00e86f481e7 0x864061811701c5 0xc4c4c58189037e) (w 0xd42fd84ad02ae 0x16a08bc12507ce 0x1bd42e586cb00ce 0x17b40ff41898e6a)))))) (q (q (q (q (q (w 0x13e401a86f50e6a 0x1d7401484f709f6 0x23fc02941bf827a 0x13f40c441ff8226) (w 0x1c443ad818b03f6 0x7437a813d0b96 0x6ea00ec029037e 0x213c29383af110e)) (q (w 0x13bc0aa4189824a 0xf3c44a401d803a 0x6760ce86f482ab 0x21a040c0810de9) (w 0x7140d14087838a 0x5960b286f48347 0x1bd20ddc1c50a05 0x7144dd40e181c2))) (q (q (w 0x8660e285f483f7 0x1bd2127c3230de9 0x1a1437a42518676 0x95e40e86f484ab) (w 0xf2212cc3450de9 0x7140da425b838a 0x97640c86f4836b 0x21aa088c1110de9)) (q (w 0x714181425f838a 0x9960e286a284c7 0x1bd2086c1c50219 0x71401e411f823e) (w 0x31e06386f4807b 0x4b20e6c1c50399 0x7140f5412d838a 0x4fe0e2813e83d7)))) (q (q (q (w 0x1bd200bc1c5002d 0x2f437a4037806e 0x1e603c86f4817b 0x1bd2051c0a30de9) (w 0x7142e5406d80da 0x5a60b486f4838b 0x1bd2059c0b30de9 0xe8406f40d981b2)) (q (w 0x9ae00e872481bf 0x9ac12980010235 0x5da000c4ef09f2 0x1a5c0f881ed0566) (w 0x5de0208453004a 0x66e0cd823d0035 0x69a0f8c1c304d5 0x94c0f887170c8a))) (q (q (w 0x1c7a0f8c0350bf6 0x743858727022e 0x70c0aa8766822f 0x118c0cd8745022e) (w 0x94c27c81f102d6 0x408d812507ce 0x74015811a8003 0xc32000c4ef0002)) (q (w 0x45e4e68513046a 0x95a000c4f70001 0x443b54105820a 0x7b415988708023) (w 0x6c4012815b0132 0xd42fd81a70d52 0x63c020860b01d2 0x149c3ae87350133))))) (q (q (q (q (w 0x94c3ad801108ca 0x50c45e8125109e 0x5cc3b340118436 0x149a074c143117a) (w 0x1d6439a83ef0132 0x442b0875b01d2 0x742bc83590e4a 0x50c45e8125109e)) (q (w 0x46388821b0002 0x7407580fb0415 0x149c1a480768133 0x1d8c1f783b305e2) (w 0x7404c872501fe 0x50c45e8125109e 0x44388821b0002 0x1c9406680f280ef))) (q (q (w 0x1c44008807706b2 0x40a188bd003a 0x1c8c0d787288023 0x1c9c398872b0e3e) (w 0x1fc40f8801080ef 0x2660e1876c8023 0x9ac066c1c30eb9 0xaa008c01101d3)) (q (w 0x91c0ff402b803a 0x412980f38226 0x5da000c0e10022 0x114c0fa86cd0922) (w 0x3ec09a86e081f7 0x1d84020860b0456 0x44388857904d6 0x1d82008c7f10eba)))) (q (q (q (w 0x1d74008826b099a 0x512000c0e90002 0x6c401281f50dee 0x74000875d0e4a) (w 0xf0c37b4001909a 0x182c01d826b0002 0x88a000c01d0082 0x47407882c103c6)) (q (w 0x10430580f50362 0x22008c0350bf6 0x3ee0e8895f020a 0x1c2c38b81cf0d85) (w 0x43804105803a 0x6441ce82f48227 0x7a40d489430316 0x1d843ac83ef0eb6))) (q (q (w 0x7439287110eba 0xd6409283e709f2 0x73400e81d8828b 0x17403d803f015a) (w 0x17b427c801d028a 0xe3a01fc359006a 0x51610c80eb041e 0x4c20aac0d70f92)) (q (w 0x1ec0ea4145828a 0x22a43ac415b80ba 0x51406481550eba 0x13e413580990e22) (w 0x3263b0811306b2 0x32403d815b0209 0x26400e80350bda 0x1ee1ac84f904d6))))))))) (q (q (q (q (q (q (q (q (w 0x5840998227051d 0x70c13386e700ca 0xe3c223820f056e 0x264235801d0e22) (w 0x34c05a80eb01a6 0xd6401f826b00f6 0xfe279811309f2 0x16a032c1e705d5)) (q (w 0x13f401f405b870e 0x1ee0668724807f 0x1c204cc31913f5 0x1fc0eb8047004e) (w 0x9e00a80530132 0x11e51e857b06d9 0x241188205028d 0x101a038c01503a2))) (q (q (w 0x1db2038c0710132 0x9ac052876702e6 0x13e42b08143117a 0x1fe2bc803f0e22) (w 0x1fc015c02b06b1 0x120c079870880ff 0x7437d86f90e0e 0x1fc01f83590002)) (q (w 0x50204cc4f908d6 0x24cc013841701ee 0x96c06b800903ae 0x541ac801d00e2) (w 0x11ac04c802b007e 0x13cc27e807f09f2 0x3443fd8036802b 0xc7c0b283d301ae)))) (q (q (q (w 0x9e00a80d901ae 0x1c0400a81690eb1 0x4941f387f10002 0x35c01380790ec2) (w 0x7f2013c0010e02 0x1e1c36581390f82 0x1fc4015c761062e 0x19dc39a801d0e4a)) (q (w 0x9c3a280410d2e 0xea01bc0150eba 0x1d8a01fc01d0812 0xebc3fd803f036e) (w 0x2e401980e30e9a 0x59c0a6831f008a 0x1c9438887590626 0x182c00a8735003a))) (q (q (w 0x1c0401886350082 0x46c3f8875b0002 0x9c3a2803700f2 0x1ec00087010eba) (w 0x9b41084027803a 0x46c0cc82548067 0xde0c08a6d034a 0x9cc226842d0221)) (q (w 0x11c130827904ee 0x2cc235809d0156 0xfe08d81cb04da 0x116084806f0261) (w 0x1b2c09a822b0dc1 0xd44208613062e 0x74392871102b2 0x852038c0150e6a))))) (q (q (q (q (w 0x743928711007e 0x4380802700e2 0x904370403f8eba 0x1d6c07f889b05de) (w 0x1d3401987630236 0xda019c75d0036 0x1c401f803301ae 0x1d7400e87250e22)) (q (w 0x9c0008701002a 0x74392875d0386 0x38a000c0e90fe2 0x213400040278172) (w 0x19c277805a8067 0x1c9439a81350d96 0xcc00a8001003a 0x5603286ca8003))) (q (q (w 0x10430580010075 0x11c0294001803a 0xce1488000803b 0xde3ac80ff0111) (w 0xabc12783350961 0x201dc001146a 0x8a4000403f844a 0x14e1688000808f)) (q (w 0x202dc19d0001 0x41c00040658216 0x1e614f800080e3 0x203fc0f90001) (w 0xaac00040898206 0x27616c80008133 0x2052c2af0001 0x5fc00040ab845e)))) (q (q (q (w 0x32616780008167 0x2066c2330001 0xb5c00040d1832e 0x3a616a800081b3) (w 0x2079c8150001 0x7ec00040f7851a 0x40e097800081f3 0x2048c0910001)) (q (w 0x27ac00041059356 0x4263578000820f 0x2085c35b0001 0x43c000411184b2) (w 0x44e0da8000821f 0x2097c25d0001 0x97c000413392f6 0x51e1318000828b))) (q (q (w 0x2080c1010001 0x994000414d930a 0x436086800082ab 0x20adc1b30001) (w 0x47c0004161833e 0x5960d68000823f 0x20b4c41f0001 0x2484000416b8842)) (q (w 0x7e00f800082e7 0x20bbc5d70001 0xbc00040838106 0x4b60968000805f) (w 0x20bfc2210001 0x544000418b83de 0x63e463800082a3 0x207ec0fd0001)))))) (q (q (q (q (q (w 0x5c000413f827e 0x2f605e8000802f 0x2011c0230001 0x1b400040a38146) (w 0x65e4ee800080db 0x202ac0550001 0x13c0004199901e 0x4601980108003)) (q (w 0x27405b844d01d9 0x21405480088067 0xb7c0ed404f8302 0x2c40c0804f0abe) (w 0x364000404f8636 0x21601287248003 0xac404c409d847e 0x61402d80a08153))) (q (q (w 0x1bfc2b386fc80b7 0x9b40a540b78e06 0x642059c2770166 0x5440838349030a) (w 0x1d643ad809d0562 0x23206cc0230236 0x1cd418984ab076e 0x1c043ac874d0eb6)) (q (w 0xd640928631109e 0x8c06c811b0e8a 0x2f406386d681b3 0x27431882b1022a) (w 0x46c0118745024a 0x31e3b0870101b2 0xd643ac87350626 0x36603280230e8a)))) (q (q (q (w 0x18d436581151001 0x1c9418980310016 0x1d343b0875b0e6a 0x1d1403687010eb2) (w 0x46c1ac80d90046 0xcf403f80c68017 0x1cd404e87630626 0xd640058759047e)) (q (w 0x2e01187450236 0x1d1433b86970055 0x10401487250046 0x3ec426875d0e6a) (w 0x5b2015c00b023e 0xedc0b184790ac6 0x56404184650f4e 0xc4c3a6846b0eb6))) (q (q (w 0x46c036c7450eb2 0xac1ac87610e6a 0x422005c00b0046 0xebc046402b8066) (w 0x28c0c281890962 0x1c04032803b07de 0x1d1439a83130eb6 0x8c01886350eb2)) (q (w 0x2f415880248067 0x8fc39280650066 0x9a019c3590236 0x2042588199075e) (w 0x1cd418980330006 0x1943ac83590236 0x72013c0230e8a 0x6200ec11b08d6))))) (q (q (q (q (w 0x2fc06083330136 0x57431586430186 0xc41f780e3001a 0x46c1db81630eb6) (w 0x1cd4189874d0e02 0x334128400d8eb2 0xd6400681cb003a 0x15840118745004e)) (q (w 0xac4042400d8016 0x16c08d8099047e 0x9c0068359109a 0x210c08d80dc8033) (w 0x3400c80eb00fe 0x52a006c02706b2 0x65a00cc05301d2 0x2cc0c78261025e))) (q (q (w 0x404c401d823e 0x2c00682770166 0xac405980988003 0xa44268077004a) (w 0x20c1ac81590cfe 0x7408d802308d6 0x6000800d0016 0x77c08880810011)) (q (w 0x18401281b10562 0xa4011811b06b2 0x9e044807101d6 0x2cc01380e10105) (w 0x3400e80230002 0x9140dc40018016 0x3605b87048017 0x1c8c36d81bd0e61)))) (q (q (q (w 0x200ec7290e3e 0x84c08e40018fe2 0x13bc00381a28047 0x4140bb83bf0372) (w 0x4fc1248a14804f 0x55c0ca40338292 0x56420a80ac8077 0x2a02dc05d00a7)) (q (w 0x59a005c12d014e 0x71c0d8400f801e 0x16c2030c157001e 0x256c078821d0026) (w 0x8c030809703c2 0x63401a85fb0bda 0x3e0ab8167001e 0x4c2009c3250401))) (q (q (w 0x8e09c806f01b6 0x2640b2818500b5 0x18603d800080b7 0x5ac0dc81490345) (w 0x21c1d14077828a 0x1d6a03dc1610002 0x92c0994081873e 0x23606a83d0810b)) (q (w 0xa1a04cc39511d5 0x24e04982070a32 0x13c4015844b022d 0x50437680928137) (w 0xef4065802d0136 0x10f40a6813107ee 0x14402180490116 0xb6030816b0012))))))) (q (q (q (q (q (q (w 0x3c2021c18502d5 0xd42fd8701012a 0x427883d30172 0x1b3a049c02d00c2) (w 0x79c36386cd073e 0x1c94021800d0256 0x240b0802309e2 0x24c3a28143117a)) (q (w 0x360308001005a 0x13c413a84ef01f1 0x2043ac4023819e 0xb627887350e02) (w 0x34011874509de 0x22006c0610002 0x13c4030402382c2 0x1b2c09a833c8087))) (q (q (w 0x1d6c48c80f5001e 0x1d8439287010eb2 0xd430980010086 0x1d32011c023001a) (w 0x13bc086875b00ae 0x1cd439287010eb2 0x4006802309e2 0x13bc030400d80c2)) (q (w 0xc00080770047 0xda2006c00d000a 0x2407e82b1004a 0x50202bc001021a) (w 0xfec098801701ce 0x15c00180d300e6 0x8c086800d0056 0x5d43b1402b8002)))) (q (q (q (w 0x49c0a082790ec2 0x3f40a682b1087e 0x1f2400480450096 0x63a022c10d01ae) (w 0x43c028813104c2 0x43402283fb0116 0x640948100808b 0x6613b88570136)) (q (w 0x22dc2fe817d09d9 0x5bc3c8841d051e 0x39c0a0809f0032 0x4c400b83bd007e) (w 0x1cc25883fb028a 0xac022800301a6 0x340308001021a 0x1b43b040178046))) (q (q (w 0x226c0c140198e6a 0xc3c39a875b0e9a 0xae02e80d70402 0x1f2401584f10225) (w 0x3401180170002 0x344052402b80c2 0x116130895f0296 0x65c03780150099)) (q (w 0x11410c8131041e 0x9dc01a8125109e 0x5c00084f104da 0xac030800d0046) (w 0x542788018802b 0x3401180170056 0x1cc062401580c2 0x4006801501a6))))) (q (q (q (q (w 0x298c0a2400d8232 0x4a00ac00103a2 0x4e06a808900ca 0x15e43ad800f0eb1) (w 0x1fc1a187010e4a 0x1d12007c0eb00ca 0x10c0074017845a 0x3e00680010046)) (q (w 0x215c272815f01c9 0x163c261807c8033 0xfc03c83b506c6 0x194100802104ce) (w 0x35c04480710012 0x6410181408057 0x184015885704f2 0x99c03c831d00fe))) (q (q (w 0x2403282010042 0x6606b808900e2 0x1a8422f81230dbd 0x190c30981711072) (w 0x740188035004a 0x1fc07580191086 0x8c007800d00ca 0xc43218016801f)) (q (w 0x1940758023001e 0x1ea006c119001a 0x7aa007c029027a 0x340148745027a) (w 0x3c27b84ef0002 0x6e40bb400f801a 0xe1200bc0290066 0x1d743b18019838a)))) (q (q (q (w 0x4f421280410cee 0x3400780170eb6 0x1cd200ec4f10002 0x17b404a875d007a) (w 0x2540fb4021806a 0x2402481310e02 0xa401a85fb0122 0x7600e8001001a)) (q (w 0x33c098813d010d 0x34000801d000e 0x1d7400c8054800f 0x19dc179813d084a) (w 0x1d14016875b0082 0x3c0008029000e 0x7140294007801a 0x1740b5818500ea))) (q (q (w 0x400280d50262 0x13bc0068029000e 0x34014800100ee 0x3e00380050006) (w 0xa43a284f703d5 0x409e800f09de 0xc0028077001a 0x340148001000e)) (q (w 0x82002c0f30007 0xc009800109de 0x34002813d0052 0xa400581ba800f) (w 0x400980070686 0x19403f80eb001a 0x1d32002c0050006 0x1d14003c8430356)))))) (q (q (q (q (q (w 0x19403f8005005e 0xe006800301d6 0x13cc00b400589f2 0x2bc0f987008017) (w 0x16c023805d004e 0x61409e800b02ca 0xc064810502ee 0xa400080350bda)) (q (w 0x264004400b801a 0x3e34f81d1002a 0x1d6c0b58185006d 0x13f4005800d0052) (w 0xa005c003000a 0x25a005c00b09e6 0xd42f68095038a 0x33c098805d09e6))) (q (q (w 0x427e813d0016 0x2e001800d0052 0x2c032808d01e5 0x3bc499400b8006) (w 0x2fc03540138052 0x51410787010dae 0xa43a280050002 0x4ec001800b0026)) (q (w 0x1fc0034003801a 0x1d1400180eb00ca 0xe006800b005e 0xb0c00840058326) (w 0x83c0ee4007804a 0x3ac05481528017 0x257c0b4400d830a 0x41a008c00300ca)))) (q (q (q (w 0x23a40288059024e 0x60412681d30412 0x1c3b1401580ca 0xc0008701012a) (w 0x41c1b38208800f 0x2e4106401780ca 0x138c107821700d6 0xa5c2c8858f02aa)) (q (w 0x6600180010072 0x7610780950239 0x942fd82b102aa 0x42788039006a) (w 0x8427880068043 0x1c9403080230e02 0x27e40bd808e800f 0x35c0a280f70112))) (q (q (w 0x1c055800102fe 0x21bc21c40218006 0x440c7817300a2 0x42c041810300ca) (w 0x13bc278802108d6 0x8600180070156 0x42c19c8573149d 0x22400489f9003e)) (q (w 0x5fc06b814501ee 0x2600180ab0002 0x1440a681270109 0x194008818f02e6) (w 0x18401080030156 0x5e40414011800e 0x8427780090022 0x1e001800700c2))))) (q (q (q (q (w 0xc1be80050035 0x6044748268800b 0x6fa004c003043e 0x1d82008c00709de) (w 0x1200fc75903f2 0x22002c4fd0192 0x34050400980ca 0x363ad876301ba)) (q (w 0x71436580670391 0x1cd43a6813d084a 0x1d7400280090ec6 0x13f4278875b0002) (w 0x185418880e2800b 0xf6c3ec8443075e 0x53c163823b046e 0x119c078864d0baa))) (q (q (w 0x1d7407f80bf0316 0x1b5c3b186e10e6a 0x13c4238813700ca 0x1a9c017800309fa) (w 0x22f409287e30082 0x1d6c00287450286 0x2600080070022 0x24421800d0eb9)) (q (w 0x13c427e8005005e 0x160038011026e 0x3240e580b10b51 0x3c00a400985ee) (w 0x792006c00300ca 0x29a4007c0b9041e 0x57407583af04ea 0xa439a874d01ba)))) (q (q (q (w 0x3442180010eb6 0x14235800905ee 0xc00381370022 0x124c05d8186802b) (w 0xa7411c80f100c6 0x19dc12187e30076 0x68409281c50d96 0x3fc09e804102a6)) (q (w 0x1b5c3b180950eb2 0x210c00a84f30eba 0xa417b8009001a 0xc000875b026e) (w 0x44002846b000e 0x1cd403381c08013 0x409e86cb0eb2 0x243a280110eb6))) (q (q (w 0x2d2006c005000e 0x7440a38145001e 0x44002802900ca 0xc003800d0002) (w 0x25400580b4801f 0x40098147028a 0x482005c0290006 0xe24107809511a2)) (q (w 0x34007800b0112 0x243a281250fc6 0xa4001800508d6 0x1600080070022) (w 0x3243ec87ed0ec5 0x19400b81810562 0x1b2a004c75d0eb6 0x1d3439a813d01be)))))))) (q (q (q (w 0x10435381370012 0x1c3ad81590c52 0x26001875d0002 0x13a005c4f109fa) (w 0xa400180170192 0x3e0648018801b 0x6c007801d00bd 0xa4004815b001a)) (q (w 0x400381250fc6 0x44002800b08d6 0x7c3ae40098006 0x1f8c005800909e6) (w 0x44002812507ce 0x1a436b40098002 0x1f2c3a280030ec2 0xa438080050012))) (q (w 0x31409c8003800e 0x4ec00140018002 0x2 0x0) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h48 h55 h59 h61 h79 h80 h92 h95 h112 h119 h123 h125 h128
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have good : Claims4 f s2573325 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1223,(R (R Z2221 u111 111) u123 123),Z3593⟩,⟨(R u79 Z343 79),(R u92 Z1437 92),(R u119 Z2621 119),Z3831⟩,⟨Z654,(R u80 Z1646 80),(R u127 (R u119 Z2852 119) 127),(R (R Z4041 u48 48) u112 112)⟩,⟨(R u92 (R u82 Z1011 82) 92),Z1958,(R Z3200 u61 61),(R u92 (R u82 Z1011 82) 92)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1256 u17 17),(R Z2297 u61 61),Z3644⟩,⟨(R u65 Z443 65),Z1481,Z2690,Z3864⟩,⟨(R u80 Z700 80),Z1790,(R (R Z2933 u59 59) u61 61),Z4068⟩,⟨(R Z1071 u81 81),Z2021,(R u63 Z3269 63),(R Z1071 u81 81)⟩⟩,⟨⟨(R u65 Z225 65),(R u18 Z1297 18),Z2339,Z3738⟩,⟨Z528,Z1513,(R u119 Z2729 119),Z3901⟩,⟨(R (R u80 Z829 80) u112 112),(R u98 Z1839 98),Z2968,Z4113⟩,⟨(R u82 Z1121 82),Z2096,Z3341,(R u82 Z1121 82)⟩⟩,⟨⟨Z304,(R u92 Z1370 92),(R u63 Z2399 63),Z3800⟩,⟨(R (R Z590 u16 16) u28 28),Z1546,Z2789,(R (R Z3952 u48 48) u112 112)⟩,⟨Z951,(R Z1901 u97 97),Z3071,(R (R Z4139 u48 48) u112 112)⟩,⟨Z1184,(R u98 Z2151 98),Z3524,Z1184⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1229,Z2239,Z3613⟩,⟨Z353,(R u92 Z1443 92),(R u119 Z2633 119),Z3837⟩,⟨(R u79 Z659 79),(R u98 Z1736 98),Z2872,Z4049⟩,⟨Z1037,Z1976,Z3223,Z1037⟩⟩,⟨⟨Z159,Z1267,(R Z2302 u61 61),Z3684⟩,⟨(R u65 Z450 65),(R (R Z1496 u95 95) u125 125),(R Z2697 u114 114),Z3874⟩,⟨Z722,(R Z1795 u97 97),Z2946,Z4074⟩,⟨Z1076,Z2056,Z3318,Z1076⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1323 82),Z2363,Z3763⟩,⟨(R u79 Z544 79),Z1520,(R u119 Z2738 119),Z3908⟩,⟨(R u82 Z910 82),Z1852,(R Z2991 u50 50),Z4120⟩,⟨Z1140,Z2109,Z3397,Z1140⟩⟩,⟨⟨Z316,(R u92 Z1421 92),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3806⟩,⟨(R u92 Z611 92),(R u63 Z1560 63),Z2799,Z3959⟩,⟨(R Z964 u81 81),(R u34 Z1906 34),(R (R Z3094 u28 28) u59 59),Z4155⟩,⟨Z1191,(R u98 Z2160 98),Z3540,Z1191⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1236,Z2253,Z3617⟩,⟨(R Z378 u16 16),Z1447,Z2652,Z3848⟩,⟨Z669,Z1751,(R Z2884 u55 55),(R (R Z4056 u48 48) u112 112)⟩,⟨(R Z1044 u17 17),(R Z1984 u55 55),(R (R Z3227 u125 125) u128 128),(R Z1044 u17 17)⟩⟩,⟨⟨Z194,Z1277,Z2320,Z3719⟩,⟨Z471,Z1500,Z2707,Z3880⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u34 Z1802 34),(R (R Z2959 u123 123) u125 125),Z4078⟩,⟨(R u18 Z1095 18),Z2067,Z3325,(R u18 Z1095 18)⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1332 82),Z2375,Z3784⟩,⟨Z554,Z1532,Z2755,Z3914⟩,⟨Z924,Z1868,Z2997,Z4128⟩,⟨(R Z1155 u55 55),(R Z2115 u97 97),Z3446,(R Z1155 u55 55)⟩⟩,⟨⟨Z330,(R u92 Z1426 92),Z2594,Z3813⟩,⟨Z637,(R u63 Z1571 63),(R u127 (R u119 Z2837 119) 127),Z4019⟩,⟨Z970,(R u98 Z1936 98),(R u92 Z3112 92),Z4160⟩,⟨Z1200,(R Z2195 u59 59),Z3572,Z1200⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1247,Z2265,Z3633⟩,⟨(R u1 Z421 1),(R Z1471 u61 61),(R Z2673 u50 50),Z3859⟩,⟨Z691,Z1777,(R u119 Z2892 119),Z4062⟩,⟨Z1058,(R u119 Z2003 119),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z1058⟩⟩,⟨⟨(R u1 Z211 1),(R Z1285 u81 81),(R (R Z2326 u111 111) u125 125),Z3725⟩,⟨Z512,Z1504,(R (R Z2722 u55 55) u61 61),Z3884⟩,⟨(R u80 (R u79 Z808 79) 80),(R u98 Z1828 98),(R Z2963 u125 125),Z4109⟩,⟨(R u82 Z1109 82),Z2080,Z3333,(R u82 Z1109 82)⟩⟩,⟨⟨(R Z295 u66 66),(R (R Z1364 u28 28) u59 59),(R Z2379 u112 112),Z3791⟩,⟨Z558,Z1536,(R Z2779 u50 50),Z3945⟩,⟨Z936,Z1887,(R Z3013 u114 114),(R (R Z4135 u48 48) u112 112)⟩,⟨(R u119 Z1171 119),(R u34 Z2131 34),Z3495,(R u119 Z1171 119)⟩⟩,⟨⟨(R u79 Z334 79),(R u92 Z1430 92),(R (R Z2615 u55 55) u59 59),Z3827⟩,⟨(R u79 Z647 79),(R Z1630 u16 16),(R u127 (R u119 Z2846 119) 127),Z4034⟩,⟨(R u18 Z986 18),(R u98 Z1944 98),Z3177,Z4164⟩,⟨Z1211,Z2205,Z3578,Z1211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1224,(R (R Z2222 u111 111) u123 123),Z3594⟩,⟨(R u79 Z344 79),(R u92 Z1438 92),Z2623,Z3832⟩,⟨(R u79 Z656 79),(R u92 (R u80 Z1649 80) 92),(R u119 Z2855 119),Z4044⟩,⟨(R u82 Z1012 82),Z1960,(R Z3201 u61 61),(R u82 Z1012 82)⟩⟩,⟨⟨Z139,(R Z1260 u17 17),(R Z2299 u61 61),Z3680⟩,⟨(R u65 Z446 65),Z1490,Z2691,Z3866⟩,⟨(R u80 Z701 80),Z1791,(R (R Z2934 u59 59) u61 61),Z4069⟩,⟨(R Z1072 u81 81),Z2041,(R u63 Z3271 63),(R Z1072 u81 81)⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1306 18),Z2349,Z3739⟩,⟨Z532,Z1515,(R u119 Z2730 119),Z3902⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1840 98),Z2969,Z4114⟩,⟨Z1126,Z2102,Z3382,Z1126⟩⟩,⟨⟨Z306,(R u92 Z1375 92),Z2488,Z3801⟩,⟨(R (R Z591 u16 16) u28 28),Z1547,Z2793,Z3955⟩,⟨Z960,(R Z1903 u97 97),Z3085,(R (R Z4140 u48 48) u112 112)⟩,⟨Z1187,(R u98 Z2154 98),Z3536,Z1187⟩⟩⟩,⟨⟨⟨Z88,Z1230,Z2243,Z3614⟩,⟨Z360,(R u92 Z1444 92),(R u119 Z2639 119),Z3839⟩,⟨(R u79 Z660 79),(R u98 Z1739 98),(R Z2880 u55 55),Z4050⟩,⟨Z1038,(R Z1979 u55 55),(R (R Z3224 u125 125) u128 128),Z1038⟩⟩,⟨⟨Z172,Z1268,Z2307,Z3686⟩,⟨(R u65 Z452 65),(R (R Z1497 u95 95) u125 125),(R Z2699 u114 114),Z3875⟩,⟨(R u80 (R u79 Z751 79) 80),(R Z1796 u97 97),Z2947,Z4075⟩,⟨(R u18 Z1081 18),(R Z2059 u112 112),Z3319,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z233 65),(R u92 (R u82 Z1325 82) 92),Z2364,Z3765⟩,⟨(R u79 Z545 79),Z1527,(R u119 Z2739 119),(R (R Z3909 u48 48) u112 112)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1854,Z2992,Z4123⟩,⟨(R Z1151 u55 55),(R Z2111 u97 97),Z3399,(R Z1151 u55 55)⟩⟩,⟨⟨Z319,(R u92 Z1423 92),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3808⟩,⟨Z618,(R u63 Z1562 63),(R Z2802 u114 114),Z3960⟩,⟨(R Z965 u81 81),(R u34 Z1911 34),(R (R Z3095 u28 28) u59 59),Z4156⟩,⟨Z1192,Z2170,Z3542,Z1192⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1239,Z2257,Z3619⟩,⟨Z402,Z1452,Z2654,Z3849⟩,⟨Z671,Z1763,(R u119 Z2886 119),Z4059⟩,⟨Z1051,(R u119 Z1987 119),(R u63 Z3235 63),Z1051⟩⟩,⟨⟨(R u1 Z205 1),Z1280,(R (R Z2323 u111 111) u125 125),Z3721⟩,⟨Z472,Z1501,Z2710,Z3881⟩,⟨(R u80 (R u79 Z804 79) 80),(R u34 Z1810 34),(R (R Z2960 u123 123) u125 125),Z4104⟩,⟨(R u82 Z1103 82),Z2070,Z3327,(R u82 Z1103 82)⟩⟩,⟨⟨Z244,Z1341,(R Z2376 u112 112),Z3786⟩,⟨(R u79 Z555 79),Z1533,Z2756,Z3915⟩,⟨Z926,Z1880,Z2998,Z4129⟩,⟨(R u119 Z1159 119),(R Z2116 u97 97),Z3451,(R u119 Z1159 119)⟩⟩,⟨⟨(R u79 Z331 79),(R u92 Z1427 92),Z2597,Z3817⟩,⟨Z638,Z1606,(R u127 (R u119 Z2840 119) 127),Z4023⟩,⟨(R u18 Z971 18),(R u98 Z1937 98),(R u92 Z3113 92),Z4161⟩,⟨Z1201,(R Z2196 u59 59),Z3574,Z1201⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1248,Z2269,Z3635⟩,⟨(R u1 Z423 1),(R Z1473 u61 61),Z2678,Z3860⟩,⟨(R Z694 u16 16),Z1780,(R Z2911 u128 128),Z4063⟩,⟨Z1063,(R Z2006 u111 111),(R u63 Z3265 63),Z1063⟩⟩,⟨⟨(R u1 Z212 1),(R Z1286 u81 81),(R Z2327 u125 125),Z3733⟩,⟨Z515,Z1506,(R (R Z2724 u55 55) u61 61),Z3885⟩,⟨(R u80 (R u79 Z809 79) 80),(R u98 Z1836 98),(R (R Z2964 u123 123) u125 125),Z4110⟩,⟨(R u82 Z1113 82),Z2083,Z3335,(R u82 Z1113 82)⟩⟩,⟨⟨(R Z299 u66 66),(R (R Z1366 u28 28) u59 59),(R Z2381 u112 112),Z3792⟩,⟨Z562,Z1539,Z2781,Z3946⟩,⟨Z937,Z1892,(R Z3015 u114 114),(R (R Z4136 u48 48) u112 112)⟩,⟨(R u119 Z1174 119),(R u34 Z2134 34),Z3496,(R u119 Z1174 119)⟩⟩,⟨⟨(R u79 Z335 79),(R u92 Z1432 92),(R (R Z2616 u55 55) u59 59),Z3828⟩,⟨(R u79 Z648 79),(R (R Z1631 u16 16) u28 28),(R u127 (R u119 Z2847 119) 127),Z4035⟩,⟨(R u92 (R u82 Z998 82) 92),(R u98 Z1948 98),Z3195,Z4167⟩,⟨Z1213,Z2211,Z3579,Z1213⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1226,Z2223,Z3595⟩,⟨(R u79 Z346 79),(R u92 Z1439 92),(R u119 Z2626 119),Z3833⟩,⟨(R u79 Z657 79),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2859,Z4045⟩,⟨Z1023,Z1969,Z3220,Z1023⟩⟩,⟨⟨Z141,Z1262,(R Z2300 u61 61),Z3682⟩,⟨(R u65 Z447 65),(R Z1494 u95 95),Z2693,Z3868⟩,⟨Z707,Z1792,(R (R Z2935 u59 59) u61 61),(R (R Z4070 u48 48) u112 112)⟩,⟨(R Z1074 u81 81),Z2044,(R u63 Z3273 63),(R Z1074 u81 81)⟩⟩,⟨⟨(R u65 Z227 65),(R u92 (R u82 Z1316 82) 92),Z2361,Z3741⟩,⟨Z541,Z1516,Z2733,Z3903⟩,⟨(R u82 Z906 82),(R u98 Z1841 98),Z2978,(R (R Z4115 u48 48) u112 112)⟩,⟨Z1129,Z2103,Z3384,Z1129⟩⟩,⟨⟨Z307,Z1381,Z2499,Z3803⟩,⟨(R u92 (R u80 Z597 80) 92),Z1552,Z2794,Z3956⟩,⟨Z961,(R Z1904 u97 97),(R Z3092 u59 59),Z4153⟩,⟨Z1188,(R u98 Z2157 98),Z3538,Z1188⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1234,(R Z2249 u48 48),Z3615⟩,⟨Z363,(R u92 Z1445 92),(R Z2644 u123 123),Z3840⟩,⟨Z663,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2881 u55 55),Z4053⟩,⟨Z1039,(R Z1982 u55 55),(R (R Z3225 u125 125) u128 128),Z1039⟩⟩,⟨⟨(R Z191 u66 66),Z1273,Z2309,Z3716⟩,⟨Z455,(R Z1498 u125 125),Z2700,Z3877⟩,⟨(R u80 (R u79 Z752 79) 80),Z1799,Z2948,Z4076⟩,⟨(R u18 Z1083 18),(R Z2062 u112 112),Z3323,(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z237 65),(R u92 (R u82 Z1328 82) 92),Z2365,Z3773⟩,⟨(R u79 Z550 79),Z1528,(R Z2751 u125 125),Z3912⟩,⟨Z917,Z1866,Z2994,(R (R Z4124 u48 48) u112 112)⟩,⟨(R Z1153 u55 55),(R Z2112 u97 97),Z3436,(R Z1153 u55 55)⟩⟩,⟨⟨(R Z322 u15 15),(R u92 Z1424 92),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3809⟩,⟨Z627,(R u63 Z1566 63),(R Z2804 u114 114),Z4017⟩,⟨(R Z966 u81 81),(R u34 Z1917 34),(R (R Z3096 u28 28) u59 59),Z4158⟩,⟨Z1197,(R Z2191 u59 59),Z3543,Z1197⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1242,Z2258,Z3620⟩,⟨(R u1 Z408 1),(R Z1469 u61 61),Z2656,Z3854⟩,⟨Z677,Z1765,(R u119 Z2888 119),Z4060⟩,⟨Z1052,Z1997,(R u63 Z3236 63),Z1052⟩⟩,⟨⟨(R u1 Z206 1),(R Z1282 u81 81),(R Z2324 u111 111),Z3722⟩,⟨(R Z509 u66 66),Z1502,Z2719,Z3882⟩,⟨(R u80 (R u79 Z805 79) 80),(R u98 Z1826 98),(R (R Z2961 u123 123) u125 125),(R (R Z4105 u48 48) u112 112)⟩,⟨(R u82 Z1107 82),Z2074,Z3328,(R u82 Z1107 82)⟩⟩,⟨⟨Z249,Z1355,(R Z2377 u112 112),Z3787⟩,⟨(R u79 Z556 79),Z1534,Z2757,Z3916⟩,⟨Z934,Z1882,Z3003,Z4131⟩,⟨Z1167,Z2117,Z3488,Z1167⟩⟩,⟨⟨Z332,(R u92 Z1428 92),Z2598,Z3823⟩,⟨(R Z640 u15 15),(R Z1628 u28 28),(R u127 (R u119 Z2841 119) 127),(R (R Z4025 u48 48) u112 112)⟩,⟨(R u18 Z974 18),(R u98 Z1942 98),(R u92 Z3117 92),Z4162⟩,⟨Z1202,Z2198,Z3575,Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1251,(R Z2275 u112 112),Z3639⟩,⟨(R u1 Z424 1),Z1478,Z2681,Z3861⟩,⟨(R Z695 u16 16),Z1781,Z2912,Z4064⟩,⟨Z1064,Z2011,(R u63 Z3266 63),Z1064⟩⟩,⟨⟨(R u1 Z213 1),Z1288,(R (R Z2328 u111 111) u125 125),Z3735⟩,⟨Z520,Z1508,(R (R Z2726 u55 55) u61 61),Z3886⟩,⟨(R u80 (R u79 Z811 79) 80),(R u98 Z1837 98),Z2965,Z4111⟩,⟨(R u82 Z1115 82),Z2091,Z3337,(R u82 Z1115 82)⟩⟩,⟨⟨Z300,(R Z1367 u59 59),(R u63 Z2394 63),Z3793⟩,⟨(R (R Z586 u16 16) u28 28),Z1541,Z2787,Z3949⟩,⟨(R Z940 u17 17),Z1893,(R Z3016 u114 114),(R (R Z4137 u48 48) u112 112)⟩,⟨(R Z1176 u95 95),(R u98 Z2145 98),Z3498,(R Z1176 u95 95)⟩⟩,⟨⟨(R u79 Z340 79),(R u92 Z1433 92),(R (R Z2619 u55 55) u59 59),Z3829⟩,⟨Z650,(R (R Z1632 u16 16) u28 28),(R u127 (R u119 Z2849 119) 127),Z4038⟩,⟨(R u92 (R u82 Z1007 82) 92),(R u98 Z1949 98),(R Z3198 u61 61),(R u92 (R u82 Z1007 82) 92)⟩,⟨Z1214,(R (R Z2217 u111 111) u123 123),Z3589,Z1214⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1227,Z2233,Z3596⟩,⟨Z349,(R u92 Z1441 92),(R u119 Z2632 119),Z3835⟩,⟨(R u79 Z658 79),(R u98 Z1735 98),Z2870,Z4046⟩,⟨Z1027,Z1973,Z3222,Z1027⟩⟩,⟨⟨Z146,Z1265,(R Z2301 u61 61),Z3683⟩,⟨(R u65 Z449 65),(R (R Z1495 u95 95) u125 125),(R Z2696 u114 114),Z3873⟩,⟨(R u80 Z713 80),(R Z1793 u97 97),(R (R Z2938 u59 59) u61 61),Z4073⟩,⟨(R Z1075 u81 81),Z2053,Z3317,(R Z1075 u81 81)⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1319 82),Z2362,Z3756⟩,⟨(R u79 Z543 79),Z1519,Z2736,Z3906⟩,⟨(R u82 Z907 82),Z1850,(R Z2990 u50 50),Z4119⟩,⟨Z1132,Z2106,Z3392,Z1132⟩⟩,⟨⟨Z310,(R (R Z1393 u95 95) u123 123),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3805⟩,⟨(R u92 (R u80 Z610 80) 92),(R u63 Z1557 63),Z2795,Z3957⟩,⟨Z963,Z1905,(R (R Z3093 u28 28) u59 59),Z4154⟩,⟨Z1190,(R u98 Z2158 98),Z3539,Z1190⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1235,Z2252,Z3616⟩,⟨(R Z377 u16 16),(R u92 Z1446 92),Z2647,Z3841⟩,⟨Z664,Z1746,(R Z2883 u55 55),Z4055⟩,⟨Z1043,(R Z1983 u55 55),(R (R Z3226 u125 125) u128 128),Z1043⟩⟩,⟨⟨(R Z193 u66 66),Z1274,Z2311,Z3718⟩,⟨Z460,(R (R Z1499 u95 95) u125 125),Z2706,Z3879⟩,⟨(R u80 (R u79 Z755 79) 80),(R u34 Z1800 34),Z2958,Z4077⟩,⟨(R u18 Z1089 18),Z2064,Z3324,(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z238 65),(R u92 (R u82 Z1329 82) 92),Z2374,Z3774⟩,⟨(R u79 Z551 79),Z1530,Z2753,Z3913⟩,⟨Z922,Z1867,Z2995,Z4127⟩,⟨(R Z1154 u55 55),(R Z2114 u97 97),Z3439,(R Z1154 u55 55)⟩⟩,⟨⟨(R u79 Z328 79),(R u92 Z1425 92),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3810⟩,⟨Z628,(R u63 Z1568 63),(R u127 (R u119 Z2834 119) 127),Z4018⟩,⟨(R Z967 u81 81),(R u98 Z1932 98),Z3111,Z4159⟩,⟨Z1198,(R Z2193 u59 59),Z3559,Z1198⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1245,Z2259,Z3632⟩,⟨(R u1 Z420 1),(R Z1470 u61 61),Z2665,Z3858⟩,⟨Z679,(R Z1768 u33 33),(R u119 Z2889 119),Z4061⟩,⟨Z1057,(R u119 Z2000 119),(R u63 Z3246 63),Z1057⟩⟩,⟨⟨(R u1 Z207 1),(R Z1283 u81 81),(R (R Z2325 u111 111) u125 125),Z3724⟩,⟨(R Z511 u66 66),Z1503,(R (R Z2721 u55 55) u61 61),Z3883⟩,⟨(R u80 (R u79 Z806 79) 80),(R u98 Z1827 98),(R Z2962 u123 123),Z4108⟩,⟨(R u82 Z1108 82),Z2076,Z3331,(R u82 Z1108 82)⟩⟩,⟨⟨Z261,(R (R Z1363 u28 28) u59 59),(R Z2378 u112 112),Z3789⟩,⟨(R u79 Z557 79),Z1535,Z2767,(R (R Z3931 u48 48) u112 112)⟩,⟨Z935,Z1886,Z3004,Z4132⟩,⟨(R u119 Z1168 119),(R u34 Z2125 34),Z3493,(R u119 Z1168 119)⟩⟩,⟨⟨Z333,(R u92 Z1429 92),Z2610,Z3826⟩,⟨(R u79 Z646 79),(R (R Z1629 u16 16) u28 28),(R u127 (R u119 Z2843 119) 127),Z4030⟩,⟨(R u18 Z983 18),(R u98 Z1943 98),(R (R Z3118 u123 123) u128 128),Z4163⟩,⟨Z1210,Z2200,Z3577,Z1210⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1254,Z2276,Z3641⟩,⟨(R u65 Z441 65),Z1479,Z2683,Z3862⟩,⟨(R u80 Z699 80),Z1789,Z2932,Z4067⟩,⟨Z1069,Z2014,(R u63 Z3268 63),Z1069⟩⟩,⟨⟨(R u65 Z221 65),(R u18 Z1293 18),Z2329,Z3737⟩,⟨Z522,Z1510,(R u119 Z2727 119),Z3900⟩,⟨(R u80 Z815 80),(R u98 Z1838 98),Z2966,Z4112⟩,⟨(R u82 Z1120 82),Z2093,Z3339,(R u82 Z1120 82)⟩⟩,⟨⟨Z303,(R u92 Z1369 92),(R u63 Z2396 63),Z3799⟩,⟨(R (R Z588 u16 16) u28 28),Z1542,Z2788,Z3951⟩,⟨Z949,Z1898,(R Z3017 u114 114),(R (R Z4138 u48 48) u112 112)⟩,⟨Z1182,(R u98 Z2148 98),Z3517,Z1182⟩⟩,⟨⟨(R u79 Z341 79),(R u92 Z1436 92),(R (R Z2620 u55 55) u59 59),Z3830⟩,⟨Z652,(R u92 (R u80 Z1644 80) 92),(R u127 (R u119 Z2850 119) 127),Z4040⟩,⟨(R u92 (R u82 Z1010 82) 92),Z1955,(R Z3199 u61 61),(R u92 (R u82 Z1010 82) 92)⟩,⟨Z1217,(R (R Z2219 u111 111) u123 123),Z3591,Z1217⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
