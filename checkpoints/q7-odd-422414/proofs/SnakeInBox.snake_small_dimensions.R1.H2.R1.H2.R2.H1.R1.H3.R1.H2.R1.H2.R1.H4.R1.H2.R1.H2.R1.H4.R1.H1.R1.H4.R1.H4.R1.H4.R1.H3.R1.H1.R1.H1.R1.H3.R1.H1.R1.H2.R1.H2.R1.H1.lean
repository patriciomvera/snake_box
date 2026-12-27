import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2083882 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 837765199746654346) (lf 8855446076609906933904) (lf 3178789)) (node (lf 113809185431691) (lf 133602945163411) (lf 9150593986187843240136) (lf 3424615)) (node (lf 100615985504407) (lf 3959775259) (lf 136904835670185) (lf 113260301500446)) (node (lf 10537345169) (lf 15638077641) (lf 139104933028053) (lf 138553901154406))) (node (node (lf 11208417415) (lf 26941189349415) (lf 7852499029) (lf 3309875)) (node (lf 7600842271574514024582) (lf 2007221) (lf 1135030266232471708) (lf 3252619)) (node (lf 10330573028832560988168) (lf 16980123829) (lf 1639378441399271468) (lf 1490998)) (node (lf 1482921) (lf 7315529805) (lf 136905573990584) (lf 1482921))) (node (node (lf 5033287691) (lf 62126769446959) (lf 1540278906820018198) (lf 3227973)) (node (lf 5570224147) (lf 35737953558569) (lf 1843421) (lf 105562780467216)) (node (lf 10404224881745549475850) (lf 696393) (lf 1657386792259289136) (lf 1572928)) (node (lf 127005338427527) (lf 114912858300615) (lf 3187075) (lf 127005338427527))) (node (node (lf 112710479126669) (lf 106114751733905) (lf 66526963769429) (lf 3490135)) (node (lf 117108525703317) (lf 136901614297257) (lf 128108608413863) (lf 1245208)) (node (lf 1302559) (lf 127008023060679) (lf 133605898215603) (lf 123159664394326)) (node (lf 12416524425) (lf 62128917192781) (lf 3457297) (lf 12416524425)))) (node (node (node (lf 9799024774) (lf 7315234859) (lf 47834460741651) (lf 3326245)) (node (lf 113811198713999) (lf 1089973376486105234) (lf 68725987057749) (lf 3244397)) (node (lf 100615985488019) (lf 12550758555) (lf 1117024664621220008) (lf 126454441230366)) (node (lf 15100780689) (lf 15638012041) (lf 1135043461982617780) (lf 138554706460786))) (node (node (lf 1122313) (lf 1360113478899384334) (lf 14832804051) (lf 3506487)) (node (lf 9731956873) (lf 1396146674501828630) (lf 1843359) (lf 3539321)) (node (lf 12416393353) (lf 16979959965) (lf 16980484301) (lf 133053121708086)) (node (lf 30239724199943) (lf 14832738507) (lf 1024059) (lf 30239724199943))) (node (node (lf 10403029131) (lf 62126769446929) (lf 14564384919) (lf 3162443)) (node (lf 10403094675) (lf 66524816023605) (lf 15101272273) (lf 123154966773776)) (node (lf 102815008776331) (lf 1745097) (lf 132506789224625) (lf 133053792796736)) (node (lf 1035923583082487942) (lf 14027448463) (lf 3285391) (lf 1035923583082487942))) (node (node (lf 17043571204107) (lf 7084346957107568115856) (lf 136903762043093) (lf 3318163)) (node (lf 17044108140563) (lf 136901614280857) (lf 127558852591782) (lf 136349643374616)) (node (lf 10671579287) (lf 127008023044231) (lf 133605831098546) (lf 1835104)) (node (lf 1400875) (lf 62128917192721) (lf 3490073) (lf 1400875)))) (node (node (node (lf 2617368583) (lf 1417387) (lf 133604958691475) (lf 3326251)) (node (lf 96217938911367) (lf 7852204085) (lf 68725987057693) (lf 3375473)) (node (lf 6715326495144419672198) (lf 12953542829) (lf 15235375275) (lf 100067235512366)) (node (lf 15101075609) (lf 13893214411) (lf 1693419988130267192) (lf 15101075609))) (node (node (lf 110512261111943) (lf 96768768688294) (lf 16443449557) (lf 3375425)) (node (lf 14026940553) (lf 101717107957911) (lf 123159665295518) (lf 3342715)) (node (lf 1269787) (lf 1135012671294636188) (lf 132507057627309) (lf 117660227125306)) (node (lf 100617059377319) (lf 15906611405) (lf 8389566557) (lf 100617059377319))) (node (node (lf 11476885643) (lf 132503030849709) (lf 14430036119) (lf 3457359)) (node (lf 14161207443) (lf 66524279021593) (lf 16242229475) (lf 138548129792016)) (node (lf 1286173) (lf 47834058006599) (lf 132506722107568) (lf 1687630)) (node (lf 3825606697) (lf 936862535504150670) (lf 3449251) (lf 3825606697))) (node (node (lf 25840603750411) (lf 63225610002451) (lf 136903762043081) (lf 3473761)) (node (lf 47832447000599) (lf 136901614182553) (lf 136905372803303) (lf 105563585773596)) (node (lf 10671579279) (lf 5436416071) (lf 68727597867061) (lf 2031736)) (node (lf 11745468587) (lf 132506252353743) (lf 3391773) (lf 11745468587)))) (node (node (node (lf 11208302727) (lf 1417357) (lf 5973385299) (lf 3506479)) (node (lf 6420178585566483398790) (lf 16443154611) (lf 139103322218653) (lf 3506545)) (node (lf 7896026205551422750854) (lf 16980074677) (lf 129757540335786) (lf 102266795671606)) (node (lf 1008911880251736208) (lf 1679437) (lf 136905641238713) (lf 1008911880251736208))) (node (node (lf 756688309946753158) (lf 1450033) (lf 1761367) (lf 3506497)) (node (lf 1812111379) (lf 101167352037526) (lf 193520556802128) (lf 85771570872336)) (node (lf 32437539397651) (lf 21475369008) (lf 62129454063665) (lf 136351925076026)) (node (lf 127005875314855) (lf 1504246261309063238) (lf 16980549869) (lf 127005875314855))) (node (node (lf 15944059559947) (lf 132504104607919) (lf 53332287348809) (lf 3227987)) (node (lf 7748434236364146507923) (lf 106115288719529) (lf 1612345848116068390) (lf 102264782405656)) (node (lf 1286299) (lf 56630151012359) (lf 7718199347) (lf 133054732320846)) (node (lf 15637749927) (lf 53331750412361) (lf 3383707) (lf 15637749927))) (node (node (lf 43433863667727) (lf 133603213615283) (lf 136903762026649) (lf 3260771)) (node (lf 47830836371463) (lf 9150449853405433495704) (lf 136904835915945) (lf 138548935098396)) (node (lf 12953313433) (lf 14564270279) (lf 136905641320629) (lf 136354475212896)) (node (lf 102816082649227) (lf 132506252353737) (lf 3440927) (lf 102816082649227))))) (node (node (node (node (lf 1138823) (lf 1417261) (lf 8855446076609772716176) (lf 3227941)) (node (lf 87420906365063) (lf 133603213598867) (lf 8265118743802991411352) (lf 3506535)) (node (lf 100615582834823) (lf 1414162721943142426) (lf 1117024664621465768) (lf 117658348077086)) (node (lf 12953297049) (lf 14027399305) (lf 139104933028021) (lf 133057014022256))) (node (node (lf 13355901063) (lf 26941189316623) (lf 6241820693) (lf 3326259)) (node (lf 1187857) (lf 1499191) (lf 1135030266232406172) (lf 3375481)) (node (lf 12416393367) (lf 16980123821) (lf 16980517101) (lf 123157516910646)) (node (lf 1482925) (lf 7315628109) (lf 136904768684216) (lf 1482925))) (node (node (lf 2885902347) (lf 62125695688721) (lf 14564384979) (lf 3260741)) (node (lf 3422773267) (lf 35737953558553) (lf 15101272273) (lf 113259361976336)) (node (lf 102814874558611) (lf 696397) (lf 132507057856721) (lf 123158187999296)) (node (lf 127005875298439) (lf 14027448523) (lf 3195139) (lf 127005875298439))) (node (node (lf 774704907479523466) (lf 132504104607913) (lf 66526963769417) (lf 3539287)) (node (lf 954862087519248530) (lf 136901614297241) (lf 127558852821190) (lf 123155503644696)) (node (lf 157232243359766) (lf 118210990497927) (lf 134156727894226) (lf 131955757547606)) (node (lf 15637881001) (lf 53331750395921) (lf 3490065) (lf 15637881001)))) (node (node (node (lf 1105927) (lf 3288702989) (lf 63227757748243) (lf 3309863)) (node (lf 96217938911371) (lf 1482805) (lf 53332555767837) (lf 3309933)) (node (lf 118209782145171) (lf 102816351084699) (lf 15906660555) (lf 131951999451166)) (node (lf 15101075613) (lf 8560262142083443769480) (lf 2039929) (lf 15101075613))) (node (node (lf 9740205152083120300038) (lf 1360112928808026126) (lf 16443416787) (lf 3522871)) (node (lf 14026940559) (lf 1396146674501730326) (lf 1761487) (lf 3187075)) (node (lf 14563877001) (lf 864793395117523100) (lf 16980484269) (lf 136351656640566)) (node (lf 56628540203047) (lf 15906480331) (lf 942139) (lf 56628540203047))) (node (node (lf 10403045515) (lf 91882494649641645356941328) (lf 119311441649815) (lf 3342667)) (node (lf 12013707411) (lf 66524279119897) (lf 1859683) (lf 126453501706256)) (node (lf 711654513434574986) (lf 1745101) (lf 132506990739664) (lf 136352327729216)) (node (lf 1035927981128999046) (lf 13893198023) (lf 3293443) (lf 1035927981128999046))) (node (node (lf 25840603766799) (lf 8855301943827497320616) (lf 119311441764505) (lf 3375457)) (node (lf 17044108140551) (lf 106115288604825) (lf 127008761233574) (lf 86871887822876)) (node (lf 1302683) (lf 963883583378350214) (lf 2007157) (lf 1884262)) (node (lf 32438747488267) (lf 132505178595533) (lf 3522841) (lf 32438747488267)))) (node (node (node (lf 2617434119) (lf 15906218155) (lf 133605092909203) (lf 3359023)) (node (lf 113810124955783) (lf 12416622771) (lf 12839492372788570325020) (lf 3441009)) (node (lf 7895918115861830975622) (lf 12953542813) (lf 15839543498) (lf 105564793733166)) (node (lf 15101075601) (lf 13758980235) (lf 1693419988130136120) (lf 15101075601))) (node (node (lf 92919001391241) (lf 96768768688270) (lf 16443482325) (lf 3408193)) (node (lf 14027202705) (lf 100617327796375) (lf 1843297) (lf 3391869)) (node (lf 17044376608787) (lf 1581121) (lf 1135039063399170220) (lf 1523770)) (node (lf 96218610196615) (lf 15906480269) (lf 8389501021) (lf 96218610196615))) (node (node (lf 13624369291) (lf 106114751783081) (lf 972895731106496662) (lf 3490127)) (node (lf 12013756563) (lf 106115288719541) (lf 1892455) (lf 85772107743256)) (node (lf 1279072873654468628) (lf 56630687899719) (lf 1990771) (lf 123159127523406)) (node (lf 11879653543) (lf 1712209) (lf 3482023) (lf 11879653543))) (node (node (lf 43432789794827) (lf 11289920815357093109778) (lf 119311441666201) (lf 3490145)) (node (lf 30238650327059) (lf 7084382990303170461848) (lf 132506789404873) (lf 113260167282716)) (node (lf 10671595673) (lf 5973286983) (lf 13724936101522781667380) (lf 2064508)) (node (lf 102815948431499) (lf 132505178595473) (lf 3522845) (lf 102815948431499)))) (node (node (node (lf 10134610055) (lf 1941677) (lf 6241820755) (lf 3522863)) (node (lf 7600770206283894702214) (lf 1515701) (lf 139103053717661) (lf 3539313)) (node (lf 1253401) (lf 12550774941) (lf 15168258218) (lf 105565330604086)) (node (lf 1008911880251703440) (lf 6241755211) (lf 136904835801273) (lf 1008911880251703440))) (node (node (lf 1138699) (lf 35737416622125) (lf 1540279456911474758) (lf 3522881)) (node (lf 3422724115) (lf 100617260679318) (lf 193520556769360) (lf 86871082516496)) (node (lf 32437539397643) (lf 175926222979120) (lf 1657386792527921232) (lf 138550948364346)) (node (lf 127004935774343) (lf 1504246261309063182) (lf 16980484317) (lf 127004935774343))) (node (node (lf 24740957921293) (lf 132503030849681) (lf 66526963769431) (lf 3342675)) (node (lf 15944596496403) (lf 106115288719513) (lf 1612345298024710182) (lf 105563317338136)) (node (lf 1286293) (lf 56630687883271) (lf 134706483716307) (lf 136353267253326)) (node (lf 12416589993) (lf 62128917192783) (lf 3211529) (lf 12416589993))) (node (node (lf 81605370723237347941498886) (lf 133602810945683) (lf 136904298930377) (lf 3309923)) (node (lf 47832447049751) (lf 9150449853405299277976) (lf 136905372803273) (lf 100066161770526)) (node (lf 12953313425) (lf 15638012103) (lf 139104664576213) (lf 131956831289446)) (node (lf 12550791339) (lf 132505178546321) (lf 3473695) (lf 12550791339))))) (node (node (node (node (lf 1204359) (lf 3288703019) (lf 1728595) (lf 3260709)) (node (lf 96216999387271) (lf 837769598330101906) (lf 9150593986187708924056) (lf 3539303)) (node (lf 118207768879239) (lf 12550824107) (lf 1080992019110232232) (lf 1294366)) (node (lf 15100780697) (lf 15638143177) (lf 1117027414004367540) (lf 136355548954736))) (node (node (lf 13356032135) (lf 1360113478899417126) (lf 7852433429) (lf 3359031)) (node (lf 10035389090457605750796) (lf 31339772698647) (lf 1843415) (lf 3424633)) (node (lf 14563877015) (lf 16980123805) (lf 16175177933) (lf 126456051843126)) (node (lf 12081004712) (lf 6241755149) (lf 1121530463204868280) (lf 12081004712))) (node (node (lf 5033385995) (lf 62126769446957) (lf 119311441748167) (lf 3293509)) (node (lf 5570256915) (lf 66524816023607) (lf 1843417) (lf 117657408552976)) (node (lf 102814874558603) (lf 178126521466952) (lf 132507057856689) (lf 126456722931776)) (node (lf 819750800968704134) (lf 114912858300559) (lf 3227907) (lf 819750800968704134))) (node (node (lf 918828892453707914) (lf 132503030800529) (lf 66526963769369) (lf 3277145)) (node (lf 954862087519273109) (lf 106115288703129) (lf 127558852821158) (lf 126454038577176)) (node (lf 157232243359758) (lf 127008023109831) (lf 134156727894194) (lf 136353804124246)) (node (lf 15637749897) (lf 62128917192777) (lf 3522833) (lf 15637749897)))) (node (node (node (lf 1006706695) (lf 7315267629) (lf 1522279351851835410) (lf 3162411)) (node (lf 113810124955787) (lf 3825639475) (lf 68725987057741) (lf 3342701)) (node (lf 100615985488007) (lf 102816283967642) (lf 15906660523) (lf 136350046027806)) (node (lf 12953264273) (lf 1663051) (lf 66527500640313) (lf 12953264273))) (node (node (lf 84122371432583) (lf 97318524510375) (lf 14295916693) (lf 3391803)) (node (lf 14026940557) (lf 1396146124410372118) (lf 1761439) (lf 3219847)) (node (lf 14564139161) (lf 1135012671697354924) (lf 139104396091597) (lf 138550679928886)) (node (lf 56628540137479) (lf 14832771277) (lf 207816020082746) (lf 56628540137479))) (node (node (lf 11476787339) (lf 106114751783085) (lf 14430134471) (lf 3359055)) (node (lf 10403111059) (lf 66524816023593) (lf 23757471843) (lf 131951059927056)) (node (lf 837756402579759250) (lf 14228750536) (lf 132506990739632) (lf 138551351017536)) (node (lf 1035927981531652230) (lf 13893197967) (lf 3326211) (lf 1035927981531652230))) (node (node (lf 43432789811215) (lf 1466419) (lf 123709622509769) (lf 3408225)) (node (lf 30238650343447) (lf 136902151184553) (lf 1908841) (lf 100066027552796)) (node (lf 1302679) (lf 1035941177416278150) (lf 68727597867123) (lf 1966192)) (node (lf 1342104577746755594) (lf 114912858316945) (lf 3244315) (lf 1342104577746755594)))) (node (node (node (lf 4764917767) (lf 1450157) (lf 117661972979858) (lf 3440943)) (node (lf 113811198697607) (lf 1482931) (lf 139103322218709) (lf 3457393)) (node (lf 7896026205551489900690) (lf 16980123835) (lf 15839543466) (lf 1425454)) (node (lf 1008893188419813520) (lf 13893197963) (lf 1693419987324829752) (lf 1008893188419813520))) (node (node (lf 110511187435657) (lf 96768768655502) (lf 14832803989) (lf 3440961)) (node (lf 7674638247921714299016) (lf 101167352135846) (lf 1585320401323098192) (lf 3416479)) (node (lf 17044376608779) (lf 175926222979120) (lf 1974385) (lf 123157785346106)) (node (lf 127005338443943) (lf 8707854109071898132620) (lf 1711436585663037532) (lf 127005338443943))) (node (node (lf 13624500363) (lf 97318524493969) (lf 1777753) (lf 3539279)) (node (lf 14161240211) (lf 101717107974297) (lf 1612345848116297798) (lf 86871619387416)) (node (lf 1279072873654468620) (lf 56630687948871) (lf 7852679219) (lf 126457662455886)) (node (lf 12416524455) (lf 53331750412365) (lf 3514795) (lf 12416524455))) (node (node (lf 25840603750407) (lf 102816619602099) (lf 136903762043033) (lf 3514795)) (node (lf 47830836371475) (lf 9150449853405433594024) (lf 132506789404841) (lf 117658213859356)) (node (lf 12953313437) (lf 7047159881) (lf 139104933028083) (lf 126458870415456)) (node (lf 12550774955) (lf 132506252353741) (lf 3359007) (lf 12550774955)))) (node (node (node (lf 11208351879) (lf 15906218125) (lf 5704933397) (lf 3178801)) (node (lf 7600842271574581174410) (lf 16443187381) (lf 139103053652125) (lf 3309941)) (node (lf 10330573011789929414664) (lf 16980074669) (lf 1941613) (lf 113261912113206)) (node (lf 160532187676712) (lf 7315497035) (lf 136905574121688) (lf 160532187676712))) (node (node (lf 1006739467) (lf 35737416622121) (lf 1540279456911474710) (lf 3547567)) (node (lf 1812127763) (lf 1515577) (lf 15101305049) (lf 95667175669776)) (node (lf 32437673615379) (lf 1581241) (lf 1657386792527921200) (lf 113262583201856)) (node (lf 100617059360903) (lf 1504246261309030414) (lf 139104597410012) (lf 100617059360903))) (node (node (lf 9887797121270329483274) (lf 132504104607917) (lf 53332287348761) (lf 3359063)) (node (lf 29139004497941) (lf 136902151184567) (lf 128108608643271) (lf 113259898847256)) (node (lf 1810589) (lf 127007486189767) (lf 134706483716275) (lf 138552290541646)) (node (lf 11879653513) (lf 53331750412305) (lf 3293453) (lf 11879653513))) (node (node (lf 87420906365067) (lf 102816619585683) (lf 136904298930329) (lf 3342691)) (node (lf 100615582834835) (lf 1531963) (lf 136905372803241) (lf 102265185058846)) (node (lf 15100797073) (lf 13490512009) (lf 139104664576181) (lf 133056342933606)) (node (lf 11745452171) (lf 8265082710607389065360) (lf 3490079) (lf 11745452171))))) (node (node (node (node (lf 1204363) (lf 3020251149) (lf 63227757764691) (lf 3309861)) (node (lf 113809185431687) (lf 1089971177462849682) (lf 1810525) (lf 3178861)) (node (lf 118209782161559) (lf 12550824091) (lf 1117020816129196200) (lf 123155906297886)) (node (lf 12953297041) (lf 14564270217) (lf 1135041812513849524) (lf 138554572243056))) (node (node (lf 7305658333200028598407) (lf 1360113478899417102) (lf 14564368595) (lf 3424567)) (node (lf 10035389090457605750792) (lf 1396146674501828646) (lf 1843407) (lf 3449251)) (node (lf 12416393365) (lf 16980025501) (lf 16175177901) (lf 131953610063926)) (node (lf 1368103) (lf 14027432139) (lf 1024115) (lf 1368103))) (node (node (lf 5033517067) (lf 62126769446953) (lf 14564384967) (lf 3342661)) (node (lf 5570453523) (lf 66524279136281) (lf 1843409) (lf 1179664)) (node (lf 102815008776339) (lf 1679561) (lf 132507057660081) (lf 131954281152576)) (node (lf 1035927981531660455) (lf 14027448519) (lf 3260675) (lf 1035927981531660455))) (node (node (lf 1171471) (lf 132504104607889) (lf 103972048106303450790821912) (lf 3244381)) (node (lf 1237015) (lf 136902151184565) (lf 1044962122311188646) (lf 131951596797976)) (node (lf 157232243326990) (lf 127007486173319) (lf 134156727763122) (lf 138552827412566)) (node (lf 8560118009301034123400) (lf 53331750363153) (lf 3178773) (lf 8560118009301034123400)))) (node (node (node (lf 1543626759) (lf 11879686315) (lf 133605092925651) (lf 3309867)) (node (lf 113811198697611) (lf 7852171315) (lf 53332555702301) (lf 3285391)) (node (lf 118209782145159) (lf 12953542837) (lf 15906463915) (lf 138549069316126)) (node (lf 15100747921) (lf 181424519471114) (lf 1693419988130267224) (lf 15100747921))) (node (node (lf 92918464454791) (lf 792729753094504590) (lf 14832836821) (lf 3350935)) (node (lf 11879456905) (lf 101717107957927) (lf 1695903) (lf 3244411)) (node (lf 7969822186296669536392) (lf 1135009372759752860) (lf 139104396091565) (lf 113262180548666)) (node (lf 10847144912192706764806) (lf 15906513101) (lf 2072701) (lf 10847144912192706764806))) (node (node (lf 13624270987) (lf 97318524526737) (lf 14430134423) (lf 3440975)) (node (lf 12013723795) (lf 66524816023577) (lf 16309346531) (lf 136349106503696)) (node (lf 837756402579759242) (lf 1630279) (lf 132506990543024) (lf 117661569302606)) (node (lf 1384489) (lf 13893165199) (lf 3350935) (lf 1384489))) (node (node (lf 43433863553039) (lf 32439284424723) (lf 136904298930391) (lf 3440993)) (node (lf 47830836387863) (lf 136902151184537) (lf 66528037642343) (lf 102265050841116)) (node (lf 1302671) (lf 1035945575462789254) (lf 68727597867093) (lf 1982578)) (node (lf 102816082665643) (lf 132505178595529) (lf 3326235) (lf 102816082665643)))) (node (node (node (lf 4765048839) (lf 15906250925) (lf 133055135768722) (lf 3457327)) (node (lf 113811198828687) (lf 12148170901) (lf 139103322218701) (lf 3482023)) (node (lf 7896026205551489900678) (lf 12550840477) (lf 15839346858) (lf 131953073193006)) (node (lf 1008911880251736216) (lf 113263389532298) (lf 136905641238745) (lf 1008911880251736216))) (node (node (lf 110512261177481) (lf 96218677297294) (lf 16443416725) (lf 3473729)) (node (lf 1543675923) (lf 101167352135830) (lf 193520556802136) (lf 3383707)) (node (lf 32437673631771) (lf 21475369016) (lf 62129722499121) (lf 133053390143546)) (node (lf 100616656707719) (lf 1695823) (lf 139104664527069) (lf 100616656707719))) (node (node (lf 7453250302387237781643) (lf 132503030849705) (lf 53332287348821) (lf 3162451)) (node (lf 14161436819) (lf 136901614297269) (lf 1612345848116297766) (lf 100065759117336)) (node (lf 1279072873654419468) (lf 47834057990151) (lf 7718330419) (lf 131955220676686)) (node (lf 11342766217) (lf 62127843434573) (lf 3547567) (lf 11342766217))) (node (node (lf 43432789794823) (lf 133602945179827) (lf 136904298930389) (lf 3539297)) (node (lf 30238650327047) (lf 9150449853405433594008) (lf 136904835915977) (lf 1277980)) (node (lf 10671562897) (lf 14027399367) (lf 136905641320661) (lf 131956428636256)) (node (lf 11611234443) (lf 132505178579089) (lf 3408159) (lf 11611234443)))) (node (node (node (lf 13355835527) (lf 1433647) (lf 6241853525) (lf 3277107)) (node (lf 7600842271574581174406) (lf 1482901) (lf 1008927826794610844) (lf 3342709)) (node (lf 10330573028832560988180) (lf 16980074653) (lf 1639371844329504812) (lf 117659958689846)) (node (lf 1417385) (lf 6241787981) (lf 136905574121656) (lf 1417385))) (node (node (lf 1812062219) (lf 35737416622097) (lf 1540279456911376406) (lf 3178821)) (node (lf 3422740499) (lf 35737953558581) (lf 15101305041) (lf 100065222246416)) (node (lf 32437673615371) (lf 1581233) (lf 1657386792527724592) (lf 117660629778496)) (node (lf 127005875364007) (lf 1504245711217672206) (lf 3162371) (lf 127005875364007))) (node (node (lf 86321394720907) (lf 132503030833297) (lf 66526426882073) (lf 3424599)) (node (lf 10182981059645284720658) (lf 101717107875993) (lf 128108608643239) (lf 117657945423896)) (node (lf 14832345237) (lf 113812943986823) (lf 134706483585203) (lf 1753174)) (node (lf 15637815465) (lf 62127843434513) (lf 3244303) (lf 15637815465))) (node (node (lf 96216999387275) (lf 133603213631667) (lf 136903761928345) (lf 3359079)) (node (lf 118207768879251) (lf 3959840795) (lf 132506789159081) (lf 105563719991326)) (node (lf 15101075615) (lf 14564335817) (lf 134706483601589) (lf 136354877866086)) (node (lf 12550758539) (lf 8855446076609906966672) (lf 3522847) (lf 12550758539))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c4e12182490e25 0x1c4c35e82410d81 0x1c4e1ed83b88d7b 0x19fa3c5c37f0699) (w 0x1adc2fa478d8d6e 0x18523c8c6310f1f 0x1de230ac6810d4e 0x18c23c9c77509de)) (q (w 0x119437347958d6e 0x18ea3cbc7850eee 0x1a9c2fc47998bae 0x175431c479b8d02) (w 0x1a923cec5fd0676 0x1e8631a879f8d4e 0x1e8e35286a70d25 0x133c27147a58a82))) (q (q (w 0x11ce239834c8f4f 0x19ba3d4c6b70c25 0x12ec352c6a50d4e 0x1eb6277858e8f57) (w 0x59c3d7c78f0cd5 0x1a8a3d9c4bb0f63 0x1ebc25d47b58d6e 0x1ee63c686a28f6f)) (q (w 0xaec3ddc1d5056d 0x1efe3db81628f7b 0x1892309c7950c25 0x19c0b347958f6a) (w 0x1f060ec85088f6b 0x1a423e1c3a70f15 0x175c2ff47c58d6e 0x1f1e35086888bff)))) (q (q (q (w 0x1f260ce85210c06 0xd1429087c70c81 0x178e33a85e28f8f 0x8923e5c1fb046d) (w 0x1e943d647cd8356 0x1e96277824907d2 0x1f3e08181bd0571 0x1a423e8c55b0a25)) (q (w 0x90419d47d38f52 0x185c34b85fa8fab 0x1f661f484ba8faf 0x1f6e25d845b0ebd) (w 0x1daa3eec2830011 0xa9a3efc75f06ca 0xa742c447e1858a 0x19fe3e2867e8fc7))) (q (q (w 0x1e8e2ca87a30a79 0xddc1b683eb0699 0x8cc02785168f8b 0x7c412885270fcb) (w 0x1fa63eb81648fcf 0xa123f5c0ed02cd 0x148c2a547ed8526 0x174c30b82288fdf)) (q (w 0x1fce0b385fb0fe3 0x159a3fac4750b45 0x1e440b347f78aea 0x19d433947f98672) (w 0x12e43fec6390ff7 0x1942400c3390fff 0x19d432948038d2e 0x189a402c6190ca7))))) (q (q (q (q (w 0x1ebc25c46278ba2 0x18b635a862c900f 0x50e0a181450011 0x12541a641458e66) (w 0x11ac2394809892e 0x11ce3fe833888d7 0x202e38a80970ea1 0x236004808d0ea1)) (q (w 0x18da30bc5d30c2d 0x1c0a647f18fe2 0x1adc312414d829e 0x18963ca82aa829f) (w 0x18c2406c7a10b25 0x2046155880f829e 0xaac409c5d50c51 0x1a9c32f48158bfa))) (q (q (w 0x10fc40cc5f9102f 0x197635b865c9037 0x1a6a40ec6270bf1 0x18ee31d85410bae) (w 0x207e2fe88130559 0x193a2ebc5d70c35 0x186e1de843f102e 0x1cfc38f82c50ec9)) (q (w 0x208e0df82ba9043 0x1aca412c65d0cd5 0x17542fe46b38d6a 0x17f60ec81a48bab) (w 0x1c8c3a182c50ef1 0x9cc2e4861e904f 0x18fc1a245c98c0a 0x6742e786088c0b)))) (q (q (q (w 0x182632683bc8b9f 0x17f2414c5750b41 0x20ae2d085a30af2 0x524416c1470011) (w 0x20c60fd8230905f 0x145a2ecc5d90c11 0x1764335460983f6 0x20ce2ba85648bb3)) (q (w 0xce241ac4cf0a29 0x1adc32648378fe2 0x1e1a41cc66b0c9b 0x167241dc78109e2) (w 0x200c2fd483d8aea 0x6d427a84e8907f 0x10d40af80e29083 0x206c0b3415f853e))) (q (q (w 0x193e353864e886b 0x186e381861b0e01 0x1d3a3cec79d02cd 0x197c328843f077a) (w 0x17e42fd85d10ba6 0x38a2e8c61b02ce 0x7e4119461b852e 0x1f142a8465f811e)) (q (w 0x15341c085068f8b 0x94c11a48438a9e 0x9f415b48458362 0xe142a8484781fa) (w 0x174c34a484986fe 0x213602985169097 0x213e108821b0a2d 0x100a428c3af0a65)))))) (q (q (q (q (q (w 0xbda201c3490696 0xcea17bc2f90342 0x1f4c29e42f9847e 0x214e0ed82688fa7) (w 0x215639081ab0ed5 0x180442bc6ab0b7d 0x1642300c19d0002 0x20c363485989da)) (q (w 0x18c419c485b905e 0x89c309833890bb 0x17042df800090bf 0xaac3ca85948b7f) (w 0x1e5631883368b83 0x218616182c50dd1 0x218e0cf81a1065d 0x164a432c3ef0699))) (q (q (w 0x6ac26d4867858e 0x144029851a90d3 0x134027851a90d7 0x21be162833a90db) (w 0x18da438c5230a29 0x7ec11945d38ba6 0x174e2e9869490e7 0x148c2de48758676)) (q (w 0x1f4e3e9822690ef 0xcdc43cc80f0551 0x21f615085bc90f7 0x21fe10882150465) (w 0x79a440c1d30465 0x1aac32b4883870e 0x192635586488caf 0x22161be837b03cd)))) (q (q (q (w 0x221e38b823f0d99 0x221a444c21f0482 0xb1c3a548878d7a 0x22361ae84e29117) (w 0x1642353c6a70d01 0x77c28346258c4a 0xcaa447c54b0a9e 0x11ec1a64891842a)) (q (w 0x224e0cf82fa88f7 0x164a44ac4290699 0x13b40f3489788be 0x16840f185049133) (w 0x7540e4489b8b3a 0x227e15d889d856e 0xd1400088570c7d 0xfe61fc834c8c7f))) (q (q (w 0xaea42bc4cb0ac9 0x9fc18648a184fe 0x229621885bc9147 0x12da01bc0370699) (w 0xd2c25148a788e6 0x19d434c44a18942 0x1a6621985628947 0x1672454c45d096d)) (q (w 0x1682455c50108e2 0x1afa456c59d03c6 0x672388c71100d6 0x172614785550b92) (w 0x22be0b188190879 0x58a458c7af096d 0x9fc2b448b381de 0x22de2678562916b))))) (q (q (q (q (w 0xaa440ec81d02cd 0x203640683369173 0x12ea45dc4f10aa1 0x11ea412c43f104a) (w 0xfd41fc447b88ee 0xf743db816487eb 0x4dc0b143f980da 0x11943d585948f6f)) (q (w 0x117440d47ab89de 0x8da45ec8b301de 0x128c33948819102 0x19ce13f85648947) (w 0x22fe25d88390771 0x204e15488130cc1 0x17d62fa86b70f29 0x20640b346b782c6))) (q (q (w 0xf6c29d48c1887a 0x3ec40d81629187 0x23160ff88a29037 0x6e4463c4f509c9) (w 0x232e1ec84ba9193 0x23360db82df0571 0x233e25b84a30a75 0xf54323c6470689)) (q (w 0x234e098816291a3 0x69429981bb118d 0x2356265851a918f 0x198246bc0fb02cd) (w 0x7fc3ee46618cea 0x236e3cc833691b3 0x18f431548dd8cee 0x237e46e84b68c57)))) (q (q (q (w 0xab2470c7af11a5 0xf6c25c48e38c56 0x239e1ed853e91cb 0x23a6255836f07a1) (w 0xadc475c0210391 0x68447548ed856a 0x12e2475c2b5056e 0x19c425d48ef87d2)) (q (w 0x1a5629d86950d2e 0x1352478c0fb02c5 0x76c15c48f389de 0x19bc40b843c91eb) (w 0x23e616c82b491ef 0x168a47dc0d1056d 0x23f627c84e503aa 0x159247fc1b909c9))) (q (q (w 0xd12480c57904ee 0x941b546418c82 0x2416271890389ca 0x13aa483c36709d5) (w 0x16723e0c4e30f82 0x15d42de490989e2 0x24360ec85049217 0x243e2bc82770acd)) (q (w 0x1622322c6450689 0x24462b185690532 0x163a489c2cf066d 0x13142d046a58d4a) (w 0x1a5c2fd8164922b 0x1b41de86518ca2 0x17662ec84ba922f 0x1eaa48cc0fb0551))))))) (q (q (q (q (q (q (w 0x1541cb491b859e 0x1a0248ec5150a26 0x12542de464f8c9e 0x20242de44958af6) (w 0x1c4e1aa87128d03 0x247e18282110401 0x152a490c3d30975 0x4c4186492389e2)) (q (w 0x249e167880c924b 0xcea494c06d02c9 0x8415a492b8586 0xb742d0492d856e) (w 0x186e065861a925f 0x2332443c333110d 0x172c00048cd8206 0x17362e680008b97))) (q (q (w 0x22e1c5c30001 0x171c00045c58b8a 0x171e301819c8003 0xd120cec6070339) (w 0x1abc2d643458c86 0x16b635885ac8c07 0x17822f8c6b50be1 0x19d42f445e18d2e)) (q (w 0x179631e85e48bd3 0x17ca2f5c63d0bd5 0x1aac30645f38c7a 0x170e35685c28c0f) (w 0x1712306c6a10cb1 0x1a842e345c58d42 0x18f635086408b8f 0x2320c68f0cf1)))) (q (q (q (w 0x1a3c1a240018d1e 0x177633485dc868b 0x19122e5c6690b95 0x18bc2f746438cd2) (w 0x184631786108bdf 0x1732311c62f0c45 0x8440d245cd8c5e 0x191615887ec8c5f)) (q (w 0x159232cc01f06d9 0x227a334c41501ae 0x14fa33ac00501a2 0x188233cc3390ba6) (w 0x18ac154468f8b96 0x1a6621486988d2f 0x1a862b2842b0ad1 0x59c07c80f50b99))) (q (q (w 0x1ab62bb89088d57 0x43608681090011 0x1abe1ef884b0a7d 0x165233ec5cd0cf9) (w 0x13b4358c33b0f42 0x1ad62a7854b0472 0xeea498c5cd0cb5 0x194603683df0ca2)) (q (w 0xada42bc26d10ad 0xad2499c2810212 0x3bc457493583a6 0x1ab623b86ac915f) (w 0x24de28d82130a65 0x2249cc0f10879 0x3bc460493b803a 0x236c331493d88be))))) (q (q (q (q (w 0x147c321868a927f 0x1a2e15e83368a3f 0xcea4a0c13111e1 0x35c33a463b8c76) (w 0x16f415085848ceb 0x250e1d485128b0b 0x18e44a2c7fb0975 0x252610a81a4928f)) (q (w 0x252e24d849d0699 0x83414881d10f91 0x13bc46785950a82 0x10bc45247c98f5a) (w 0xd8427984e2914b 0xe042a6494d899e 0x133c488494f8a9e 0x254e267851292a3))) (q (q (w 0xa462ca82910ae5 0x25562bd840f0ac5 0x1592148c2910b1d 0x6e415c49578afa) (w 0x10400785cc92b3 0x1032007c3bd0772 0x256e21d843f0182 0x304206800f0cb5)) (q (w 0x124a060c43b087e 0xe3a249c63d0cce 0x1061de83b90082 0x192a31ec3db0975) (w 0x4ba007c041001e 0xe341dd46678c36 0x13ac1bd84e492bb 0x25862ff816292bf)))) (q (q (q (w 0x23aa47bc8f7096d 0x12da3f1c5890fc6 0x1f4443b48eb8922 0xea448e47d18a46) (w 0xa1a4b1c4cf12a6 0x201c0b14965852a 0xdfc1c287ee92cf 0x15f413c856492d3)) (q (w 0x25b61aa843a92d7 0xad24b7c52d0b09 0x940e2497184fe 0x144a4b9c4e509c6) (w 0x13ec1a649758a4a 0x11c4234834c92ef 0x138c1bc890492f3 0x11fc23c834c92f7))) (q (q (w 0x10bc1d6878a92fb 0x25fe292854a8f17 0x168a4c0c5290699 0x9f415d498385de) (w 0x10ac2708452930b 0x41c2d185a10572 0xb5c2d0498785c6 0x13e417085a29313)) (q (w 0x15340ed85a29317 0x1fba4c6c52309fa 0xfd43f7498f89da 0x264e22384e29323) (w 0x26224bfc3f512fd 0x23f44b949898af2 0x265e0768162932b 0x26662bc82790acd)))))) (q (q (q (q (q (w 0x23b2334c6690ac5 0x14941a6499b84fe 0x267e1c8834c933b 0x226a4d0c2130401) (w 0x24e244dc3490b02 0xb8c4ca493988ba 0x128c29f49958b46 0xd3429485849347)) (q (w 0x25a445284808b0b 0xe444ba44818a46 0x82c01e860092eb 0x82e1a4849e807b) (w 0x158a4d2c4ed09d1 0x21924d3c40f0aee 0x22941a643eb87d6 0x1542432c52312d2))) (q (q (w 0x25a62cf88a583b6 0xc32446c4f31119 0xea444a49a98506 0x26ae1a7843e912b) (w 0x265626784f11329 0x13a24d6c6430d39 0x12ea4d7c1c306ce 0xd2c4b746a58d4a)) (q (w 0x26c617885a292df 0x128c2a049b389f2 0x26d61f487d90947 0x59a2b6c56d1019) (w 0x20242c249b781de 0x26e62c185a08b0b 0x22e24ddc5830b3d 0x150c2de49bd81da)))) (q (q (q (w 0x26fe31582aa8a87 0x1f624e0c4310b0d 0x12ea4d1c3e91346 0x133c3e049c38946) (w 0x209e4138590938b 0x237a4e3c1fd0a2d 0x124445349c98922 0x2736167872a9397)) (q (w 0xc324e7c6770971 0x133c28d49d183f6 0x27560ff830c93a7 0x275e23282cf11bd) (w 0x17324ecc613044d 0x6724edc13d027e 0xc324eec23b047a 0x109c2b149df852a))) (q (q (w 0x21411a49e18862 0x18242a3823293c7 0x133c4f049e583f6 0x27a6128823293cf) (w 0x8da4f5c4270829 0x10d24f6c8810396 0x25fc23d443581de 0x6d4272447788ee)) (q (w 0x14541d5839692ff 0x20e41dd49ef8a36 0xa464d682909073 0x1ac612084ef0d61) (w 0x24da4d6c1d90395 0x8c249bc953099e 0x16a42b949f1836a 0xa3c310869d04e6))))) (q (q (q (q (w 0x1a760d382288c43 0x170233fc67f09ad 0x138c27584ed034e 0x67c128884293e7) (w 0x27de1d383fc93eb 0x27e610a82950661 0xcea4fdc2b30619 0x33c00448119022)) (q (w 0x158c14c828493fb 0x1e7c2c849ff8ad2 0x280e0df82b89403 0x712408c2c31021) (w 0x281627184eb03b2 0x8fc3b683f30d8d 0x13bc3b84a078482 0x282e1b08a049413))) (q (q (w 0x268628d89a10a25 0x24aa506c2411021 0x184c112492b8482 0x184e10d8532844b) (w 0x283e00e801f09d5 0x2672508c1ab0ee9 0x13840e4499d9092 0xdbe1bc836e9427)) (q (w 0x16602c805b0c01 0xa1202dc9790cd1 0xea414a8519060a 0x35c02d85290b7a) (w 0x27842ba85650ac6 0x146618e81a480b7 0x168445687ed0526 0x15942b180d700b6)))) (q (q (q (w 0xeac28d405b8aea 0x16a43ae43ab8a2a 0x245e1ef8916942b 0x1f4a50bc4430cd1) (w 0x1e435d47d38482 0x1ac3614a1980de 0x285a50cca190e02 0x65a50bc56313c2)) (q (w 0xd541de4a1b88ea 0x287e1ef8540943b 0x1c8a34ac3db0d29 0x20e425d4a119422) (w 0xd5421a483987b6 0x288607d843c886b 0x1cbc38081370de5 0x289629385149447))) (q (q (w 0x7d4513c21b0a29 0xa4c0d287ed1453 0x35c50b88ad0b42 0xeea3f6c5650ac6) (w 0x90439e4a1787b6 0x28ae29d853d07b6 0x184e1d586130a29 0x28b639e80790dfd)) (q (w 0x936129824d0349 0x8cc118804b1275 0x6f408182ba9277 0x28c6108830c945f) (w 0x75414982af05e9 0x28d61b380269467 0x13aa51bc95f06d5 0xd5439f4a39899e)))))))) (q (q (q (q (q (q (q (w 0x133c2724a3b8e8a 0x76c0ea8230947b 0x29062148414947f 0x16f2093c12701b1) (w 0x14bc4fa4a438436 0x291e2958514948b 0x19344ae4a4983e2 0x76c0ea822e92bb)) (q (w 0xf741f48756845f 0x1dc423286e09497 0x293e1fa8550949b 0xeea528c3e90f55) (w 0x148c2a64a538c9a 0x295e0de82ba94ab 0x296637b84910ee5 0x1d2252dc1fb13dd))) (q (q (w 0xe144414a5d8ace 0x296652c87689107 0x105252fc1fb147d 0x70411a4a61894a) (w 0x6cc4f14a63941e 0x6c010823493c7 0xad4533c9fd14cb 0x7c45124a698572)) (q (w 0x16841c2890c94d7 0x24342d14a6d8b3e 0x29b42c384310692 0xffc1a38400921b) (w 0x10061a583fc87ff 0x29be10982170461 0x904538c4ef0a79 0x97c13281a494e7)))) (q (q (q (w 0x29de2ae84d094eb 0x12ea53cc7990671 0xa8443b4a7b88e6 0x29fe278854c94fb) (w 0xd32540c4490571 0xde43d34a8387f6 0x1420a4a85870a 0x20141144a8786d6)) (q (w 0x2a262d4870e900b 0x2a2e29582111069 0x2a3629284f30699 0x168a547ca890df9) (w 0x117c3714a9185ba 0x11743bc4a9388b6 0x1b7a54aca930dd2 0xa2254bc76108ca))) (q (q (w 0x2a6614c855f01ae 0x2a5654a8a970ec9 0xa22026c04d0461 0x2a6e15c82b5019e) (w 0x8d23f2c1fd0fc9 0x10c44ce404d809a 0x8d24cec5a30b3e 0x59a54ec1df03b2)) (q (w 0x18443254a9f8bfe 0x120a308c38f03da 0x2a4c54b4aa18696 0x15562aa86209527) (w 0x261a310c10f14ad 0xc04f498788d2 0x1408b409d813a 0x1bc1de409f822a))))) (q (q (q (q (w 0x1ea08ac35507ba 0x162203dc5c50bbe 0x159208bc315061e 0x240a2efc6a10b12) (w 0x26b2481c7a7099e 0x69252bc02509c2 0x24ba169c2d905a6 0xb5c15b4a9788f6)) (q (w 0x2a961aa84d89547 0xff2553c3a7072d 0x140e44aa19542 0x6c15c4aa98512) (w 0x42414082ba9557 0x13944af85088213 0x1a6634c8668955b 0x145428980550401))) (q (q (w 0x1541078200955f 0x55a558c83512a6 0xa842cf415780b2 0x1b241ef87529567) (w 0x14541d585328d93 0x28de51b84ea956b 0x52a55bc4d10a29 0xecc0324ab9819a)) (q (w 0x2aee18781a480cb 0x41c15b4abd8622 0x2b06286854c957f 0x2b0e4cd81d312e1) (w 0x1682562c2750349 0x13bc2c84ac78542 0x36c06e80589593 0x173202cc15502a6)))) (q (q (q (w 0x2b1206dc1350266 0x2b361868acb8636 0xc32567c085046d 0x2b4e15b8ad1819a) (w 0xada56ac0230571 0x2b5e13f89710042 0x840db8ac5056d 0x2aae00e8aaa95b3)) (q (w 0xe061c0837f0b45 0x161a1afc35f07a1 0x2b4a2c3c27f04ea 0x33415b4ad384fa) (w 0x2b7643687ca95b7 0x2b7e55a82170a29 0x2b12570c2430d75 0x6f455582b5153a))) (q (q (w 0xae40dc8ac495c7 0x6e451b4ae5856e 0x2ba612989f095cf 0x2ba2060c3550181) (w 0x3c42e04ae983f6 0x6922e0c2c708be 0xcd2575c2d705c2 0x1e3c42e4aed8fe2)) (q (w 0xb7c0d882b890bb 0xa6c0ea81a495df 0x2bce15d82b715e3 0x1d4257ac2d90349) (w 0x6cc1184af78956 0x18541144af984c6 0x2bee09b86f68c2b 0xc8c0d24afd82ca)))))) (q (q (q (q (q (w 0x167a580c32115ff 0x13f452a4b038aea 0x1b7a582cb0104c6 0x1cc236fc0fb01da) (w 0x1b6636c86fd01de 0x1b7c36b80ef0e3d 0x1cac0d5877e8dbf 0x1dfe1f985508e63)) (q (w 0x1ec647280790f61 0xd54583c079077d 0x2c2e07d82aa9613 0x21d6120887514e5) (w 0x215a586c1d3046d 0x16443f084d70ad6 0x215e3cf86270d4e 0x291a587c2cf0d61))) (q (q (w 0x90419c4a4783ea 0x2c4e16183369623 0x221d9c3b30a65 0x59a082c0ff020a) (w 0x1ac3ce4b1580f2 0x188c34f4b17847e 0x222435e87468c47 0x9ae0ed826a8d3f)) (q (w 0x69235ec0070509 0x2c66174888985e2 0x24aa58dc27f0acd 0x224a43cc2c310f2) (w 0x6cc11a48938346 0x2c7e2448642963b 0x2c8612782550349 0x2c8e24684890c8d)))) (q (q (q (w 0x2c7a465c4631195 0x40c15c4b1f891a 0x7044834b258386 0x139454e8aac920f) (w 0x2ca64af834c964f 0x12e2595c1ab09ad 0x18dc425853f0b66 0x1f1a596c6390ff6)) (q (w 0x7f411947c78746 0x2cc60478232965f 0x1bd2599ca0f146d 0x6f411a4b358922) (w 0x13c42cf4b37812a 0x2cee23e85a09673 0x145a546ca8d0a9d 0x1a8420a4b3d8722))) (q (q (w 0x19c11a4b3f8ad2 0x2d0e1bb836a9683 0x29525a2c0f70b7d 0xf3c2754b4789ea) (w 0x15ac42c4b49846a 0x2d2e230864690b3 0x5924d6c01d1359 0xbfc0b14b4d8f1e)) (q (w 0x18c45894b4f8f1e 0x265e4cb878f1627 0x168a5a8c52314fd 0xbc429684fd12fa) (w 0x2d561ed87aa96a7 0xd325abc4af0e9d 0x2d662a788490762 0x1dfa152c2a502cd))))) (q (q (q (q (w 0x3cc5a2477f84ce 0x2d6e30b822a968b 0x16a5aec1ab0559 0x5433e4b5f899e) (w 0x136626b84d9099a 0x19f603a80710b95 0x153a5b0c0d70509 0x15ec5944b638a46)) (q (w 0x1b7c3814b29899e 0x2d662178b5896cb 0x2cd25b3c7d7044d 0x133c51b4b3582e6) (w 0x15442988976946f 0xfdc54145318a9e 0x1ea434e82b892ef 0xce43fc863101ce))) (q (q (w 0xad40268a668d3b 0x2432533c1bf1406 0x29a2486ca6d0532 0x6841954a69809a) (w 0x23fe0f188fe9507 0x133c5b4c27712ad 0x2db6073812e96d7 0x1542594c5291651)) (q (w 0x242a279c4f307f6 0x229c29e84870a3a 0x20a4581845509da 0xa5414d82b496df) (w 0x2dce0f1854c96e3 0x15325bac4ff0699 0x964476499d933a 0x89a5bbc2dd09e2)))) (q (q (q (w 0x1d343ae823f00de 0x1bdc11f89ca96f3 0x2de638a8b790e82 0x229a5bdc2c5066d) (w 0x21cc38a8741047e 0xcc414a89d096fb 0x27e41864b7f90fe 0x2df45bf8b7903d2)) (q (w 0x12bc25b86770bae 0x2df622d877096f3 0x1dba5bcca5916f2 0x2e063b98b7f8b4e) (w 0x5ac5bc4b8384fe 0x9ca5bcc19902de 0x16c4406468f8d1e 0x6600c812e970b))) (q (q (w 0x1c1416285f511ad 0x1dc403387410e42 0x2e1e5bc817310e6 0x18c43c788d70e09) (w 0x21be11f886e9713 0x1c125c5cb890e82 0x1dc43908b8b00d6 0x1ac07d87f89717)) (q (w 0x2e2c38a4b8d847e 0x2e1e5bc8173170e 0x28842f780c50281 0x1c14323806911e2) (w 0x12ec210848d07ce 0x1e7c3fd8593096e 0x18e45c4878f0cba 0xb1419d86310c6a))))))) (q (q (q (q (q (q (w 0x54417e87210e82 0x2df43b887730472 0x1a65bc8173170e 0x2bbc56681ef1589) (w 0x59c09880e7056e 0x29bc571442182ca 0x242a78551037a 0x1f6425d876d07a6)) (q (w 0x197c210878f0cd6 0x16c42c74421908e 0x1db41e9855109da 0x1aa425b87d90976) (w 0x1c5411f8a790cee 0x6f400444218842 0x1ac38a865f046a 0x12c4382842100ce))) (q (q (w 0x1dc43a088470872 0x8b456644218ee6 0x2b1451782b5028a 0x1f643b6825104ae) (w 0x1ed411b414585fa 0x74c57781f901ce 0xce40d286ff0012 0x1e642ff8317042a)) (q (w 0x8e442381450cee 0x2b5c5bf41458f9e 0xec42e86aa8b27 0x211c59185930012) (w 0x12dc25d83e70472 0x8e40358a790cee 0x10840a287050e2a 0x169c3a441458ee6)))) (q (q (q (w 0x2df40a287408843 0x5165bc817300d2 0x237a2c9c14f0f29 0x9ca2d8c17314b2) (w 0x187c2b6880d0ae2 0xfc00880c30002 0x235c4788b0b0552 0x164c2d886bb01f6)) (q (w 0xbf435f82c50bea 0x622d86c10da2 0x1b3a008c1450d8d 0x692000c0690002) (w 0x5160cc80698636 0x12e422d83dd0eb5 0xbe43a045b1896e 0x1c542d886770f32))) (q (q (w 0x5cc52c81a510fe 0xaf40a2816f095e 0x4400082d505be 0x67c19840018d8e) (w 0x51604484b08023 0x16c612781ef0466 0xf22f7c27913a1 0x58c0aa80f901ea)) (q (w 0x1ca42f7813102ca 0x19dc2ff85f30b4e 0x1bec24889cb096e 0x116c16282cd0dda) (w 0x15b4394403d8516 0x69c3e5428b8bde 0xa2c46b8b0b00ce 0x250422d85930bea))))) (q (q (q (q (w 0x17d44e486eb0dda 0x10e42d88331007a 0x844198403d88b6 0xf43b9428b861a) (w 0x40bb81810ee2 0x153c03280b4807b 0x502032c3f3010e 0x30c0a0c5c50bda)) (q (w 0x59c0b181a900e2 0x164c4e48b0b0552 0x1c8416280fb0bea 0xb144e441a988b6) (w 0x116c0d486fb0dd6 0x19f20d4c2fd0ee6 0x17fc46b88f10266 0x12dc15f867713ba))) (q (q (w 0xb3624889cb1392 0xf438a81a90ee1 0x40bb81810e82 0x8e452c88a6807b) (w 0x240fc807f0466 0x6a63e7884708b6 0x1e3c2b6c0e711a5 0x2b1431882b7061a)) (q (w 0x6c411c824f0672 0x7e403f82370466 0x1f3c0d4870d0012 0x1f5c11541a9908e) (w 0x17160f485b182ce 0xadc18681a701ce 0xf0c25845ed856a 0x149c0fa85170a9e)))) (q (q (q (w 0x9d43c18011158a 0x7fc004401184fe 0x4415b830d0206 0x2772008c8470872) (w 0x1c403a80f50b96 0x4c4382816502c6 0x19dc2ff85a70022 0x12dc11c82410592)) (q (w 0x1bdc24889cb1392 0x4622d81a90e2a 0x12c20d4c4051635 0x17be198884f072a) (w 0x1dca355ca250c25 0x5dc0c087710022 0x169c2028a5c8023 0xa2c07382a1087a))) (q (q (w 0x1082394c74d056e 0x15b4394442184fe 0x19dc2ff8421056e 0x116c25b866b0cba) (w 0x1d2c3a686f10922 0x60401e80110dfe 0x2372008c00102ee 0x296425b403d857a)) (q (w 0x1dc43a0845b007a 0x600081810022 0x1da2008c06b0fe5 0x7ec38a40018002) (w 0x88c11a8714807b 0x88e11c8067034e 0x217a210c0c30d1d 0x7ec38a8711047e)))))) (q (q (q (q (q (w 0x1b1a2b6c1e90d7e 0x1bc601e868f80d6 0xf2388c56d11ae 0x12ec1b88b1f13ba) (w 0xafc07d84b7087e 0x147a394c339066e 0x12e410685370742 0x8ec01e451f8b6a)) (q (w 0x15ac28f8b230b9e 0x115422c84570b42 0xcdc0e882bf0e52 0x205c318866b0672) (w 0x17dc2fc878f0d66 0xf6186856d0e22 0x221c0e8c4fd0aa1 0x12ec39483d30462))) (q (q (w 0x221a29bc3390472 0x11542d184fd1062 0xce40d382390a6e 0x205c318866b055a) (w 0x3ec2fc878f0c4e 0x1a3c44087148a6f 0x14dc38888d700ce 0x1c8418d826d034a)) (q (w 0x9e43b74537807a 0xf601e85a70a6e 0x19c32e89ab07a1 0x14de19c87f90c62) (w 0x56400081810079 0x1a201ec1730e0a 0x401e82e905e2 0x764565403d8ee6)))) (q (q (q (w 0x167c092856d8572 0x1fe2388c2e30b42 0x8c438a88870d1e 0x77c27e82b901ce) (w 0xc6c1828ac503b2 0x9d438889c10b46 0x9d6171818104fe 0xc6c09285fd0b45)) (q (w 0x9d415b82b5062e 0x1c1401e800105c6 0x1ac3fc403d82e6 0x17f6069814a84eb) (w 0x1dac3138b5d0e29 0x23c44e985f913da 0xc136872101f6 0x137456f4711850e))) (q (q (w 0x23a41e880b51672 0x11fc095897d07da 0x1c4414c85a10b3e 0x12c02980490962) (w 0xc2c06985fd0006 0xf40cc81310872 0x2d2024c00102d6 0xf0c1e6834d006a)) (q (w 0x159c2bb85170722 0x27ac2ad85a081a7 0x2dfc21c8b3f01a6 0x4ac06a80d28257) (w 0x85421c84b116fe 0x34e19882190436 0xb340198455025d 0x7ec0fa8715034a))))) (q (q (q (q (w 0x33406486f70e42 0x21a2095c0510296 0x13f44ce421986aa 0x34e09580d2859b) (w 0x2dfc4cc80d513d5 0x34c21c82a10b42 0xf40cc80010092 0x23c2024c77302d6)) (q (w 0x4c4069c7210bea 0xcc2024c049057a 0x1c12095c5170436 0xce2024c16b0092) (w 0x115c2d0856b0a3e 0x19ac25b845508b2 0x17dc3c786b30c62 0xe4652c88f10617))) (q (q (w 0x1684202845511ed 0xcc21f6c5791332 0xafc2e5819d0406 0x2443d800b0582) (w 0x1bdc2f781350266 0xfb4145826d0506 0x296407d81610872 0x2b3a1c8cb7f0722)) (q (w 0x1241c8451f83f6 0x1fb21c8c001007a 0x1c822f7c55f0ac2 0x3ec43d43918722) (w 0xa2c390826d0bfb 0x41c882bd05d2 0x1c52024c049007a 0xce411c823f10e6)))) (q (q (q (w 0xf7425c86770f32 0x5bc25786c70ea2 0x25f42d043918332 0x1ca60bb87048e23) (w 0x126024803d0722 0x1241c8c4910ded 0x85453f4049807a 0x22c446b47498436)) (q (w 0x11641ec88248f6b 0x1243b9435186a2 0xadc09289888093 0xf66171827f0516) (w 0xadc09580e707d9 0x1dbc028805304fe 0x211c0b58a590296 0x1dba028c5a705c6))) (q (q (w 0x1dcc2d3805107b2 0x1d04000803d0092 0xf604a82368003 0x1da2024c23f04e9) (w 0x25444040018002 0x94c32f83050012 0x14613c8283034a 0x1dc4347845b0f69)) (q (w 0x9d613182cc8257 0x11543b589950ed9 0x12e425b81ab07d2 0x1e3c313866b055a) (w 0x1c5403588d70bf2 0xc4402842cd81f6 0x1b1c3b782cd00a3 0x1dcc13685a70e42))))))))) (q (q (q (q (q (q (q (q (w 0xb3621c8a590962 0x292c36183db0d99 0x1dac2668b2a87b3 0x260c4ca867b09da) (w 0x115422b876d0c86 0x12dc1f483e307ce 0x1e3c353866b0972 0x1c5434788d70bf2)) (q (w 0x1db21f1c76f0d8e 0x7641e483e90aa2 0x694118823312ce 0x7ec186833f0262) (w 0x1dbc07d83ed07c6 0x6342d387210d8e 0x12c43b982ef0622 0x5e4166843914b2))) (q (q (w 0x2492166c183031a 0xf8e46b88f10de2 0xb360bc82cd0e09 0x4ac3b780510e29) (w 0x22c2028c5a70e42 0x1dc439083e308b6 0x2964258877300a2 0x60c16687050872)) (q (w 0x692028c179031a 0x2e0c028412b8542 0x76409542cd8002 0xc440928983125e) (w 0xb6c16682b7056a 0x22166c00100a2 0x238425b43e3918a 0x1dc4004845b118a)))) (q (q (q (w 0xadc0738a591702 0x2e0c15b81031706 0xb6c4238183059a 0x5e4382800100a2) (w 0x7a446a40018002 0x2c2411584db071a 0x1da2028c1ab06aa 0x88c46b40018002)) (q (w 0xb3641887148207 0x21ea08ac1150ed5 0x1d421f3c2c301e2 0x120a1f6c4bb07ba) (w 0x167c2178459870a 0x2ce43b5465f8b42 0x9942a8467b8eda 0x8ca378c3f309fa))) (q (q (w 0x1b5a3dac1ef049e 0x1b6a36bc861139a 0x1b523ebc8611116 0x203621c86df01e2) (w 0x2c5242ec1f51449 0x6c411a486181de 0x23d411a486984aa 0xba42d0488b8362)) (q (w 0x36c32348b18b06 0x29ec3c783e511e2 0x122c24780750c62 0x90445387f90672) (w 0xc640d286f10eda 0x1c8437b80fb063a 0x14a459e48d38e2a 0x238618f800091ab))))) (q (q (q (q (w 0x23de2ba88ad0349 0x4ba492c99f0a25 0x1404492494181c6 0x168c2c085b909a2) (w 0x69417888ad1366 0x1154458831d11ee 0x1d0446987049307 0x6644c18769095e)) (q (w 0x234e000831f095e 0x16e4562898b156d 0xb8c2d0831d060a 0x16e4492498384fe) (w 0x2b9437884d114da 0x11e415c831d158a 0xb8c4c1812508fe 0x413f84af0332))) (q (q (w 0x1462378c8d311c2 0x49445885a303b2 0xb8c37882b7056a 0x692092c00111a6) (w 0x234e18e86f18632 0x23860388b450c09 0x1d7a492c5d30a79 0x17f2092c4ab024a)) (q (w 0x1dc43908741058a 0x9b409284af0e0a 0x2b9407385368bfb 0x15c12084d1015a) (w 0x148c1ca876d0a36 0xb7c46680090102 0xc741838305158a 0x9fc3b8845b04fa)))) (q (q (q (w 0xe5428b40818e2a 0x2b144668009060f 0x9f4040831d060a 0xc7c0cc87410002) (w 0x12bc09280010bfa 0x268a040c4af0e0a 0x1dc4363876d08b6 0x40c19d45fd8a3a)) (q (w 0x2692081c7990bfe 0x1aa421f8595069e 0x6ac3b581030cc6 0xb142c98b0b034e) (w 0x1c843a080fb08b6 0x40e38a87050ee2 0x29ea2c9c125095e 0x241ca853707a6))) (q (q (w 0x211c15b892d01ce 0x69229bc4af0e0a 0x14dc4c1c2df05aa 0x14ac291876d0482) (w 0x14de000845b0e2a 0x22183c1ff060d 0x14624c5c847125a 0x262c4cac2df05aa)) (q (w 0x1dc43a08537060e 0x164c0408001024a 0x4964c182b68103 0x2043b44537863a) (w 0x164e18f81988103 0x20625580810ebd 0x28ac2768b190b3d 0x90419c86371096)))))) (q (q (q (q (q (w 0x13f4132854c9317 0x9041ed8a7a9347 0x26ae04084b0934b 0x2d4c3b649c18872) (w 0xc642dc898b034a 0x1d0438a831d0a3a 0x145c4ae86309317 0x8fc03783050672)) (q (w 0x262c3a886c707ba 0x217a4aec7410e2a 0x1b1c4c5c23f00de 0xf4c5b149cb8ea2) (w 0x1d044e58714939b 0x2044ae830d03d2 0x27040bb816b0002 0x251c437495d8ed2))) (q (q (w 0x1c84363845b07ba 0xb1435f49c18ee2 0x27043a849cb8d9e 0x1da43a087151383) (w 0x10e404084b102ee 0x9044734a2b92ba 0x292e120869c91cf 0x148c38a869f0bf9)) (q (w 0x145457284d08bfb 0x9fc18e83050bfa 0x5dc4ca8769056e 0x10e404084b102da) (w 0x17f64ae8a2b0002 0x1d522f6c0790bd9 0xc6c0cc469f90ea 0x324071495d82d6)))) (q (q (q (w 0xd61a48035025e 0x2656064843701c5 0x128e1ed84a311c9 0x153c28284dd08a5) (w 0xd409780b1015e 0x3fc0c0819f0346 0x14c28a814b01aa 0x5ac0fa884f0436)) (q (w 0x16840d18181132a 0x5ac25884750fea 0x200201ac08112ba 0x1b1452c83dd047e) (w 0x12b43b0873f0e9e 0x20418d80b18332 0x128a26ec7150bfa 0x186a4aec76d0482))) (q (q (w 0x25743a04437886e 0x29dc1fb891c8c37 0x186c12f84f10a9e 0x1fd4276871515ee) (w 0x29643b484750b42 0x25760bb81810962 0x25724caca750a9d 0x13740c0828b0436)) (q (w 0xd60d18081006a 0x29641ee87ff05f1 0x1d8439f874f0d8a 0x20418d8199095a) (w 0xd415e87150bfa 0x1d8c10d899489bb 0x1fec25c88e507a6 0x1bd424883370c72))))) (q (q (q (q (w 0x68c39f874f0ece 0x1ffe03c87048ec7 0x25763c781650e09 0x1ffc3a081310f2a) (w 0x23943fe87d4932b 0x240f980568ffb 0xd3c229802701ae 0x2ac1dd83bd071a)) (q (w 0x153c0e383d3015a 0x86c0cf825f14fe 0x1e5432687fd0eda 0x2bdc4ca828b0ffe) (w 0x1d040d187150ec6 0x6040bb876914b2 0x4b4091812909ba 0x17f40408035057a))) (q (q (w 0x15e1ee86c6806b 0x56c0f28b6d0091 0x1b1c38282a1034a 0x5cc3fa84750b42) (w 0x12c458c87410e2a 0x1260b980350102 0x17fc17c82a50451 0x2ae11f87990bae)) (q (w 0x17f404080490161 0xdb422940498e2a 0x186c27e812a815b 0x11d43fa85a109da) (w 0x12c452c8af71632 0x1240c081770ed2 0xd638a8081006a 0x262c0b280470281)))) (q (q (q (w 0x3cc07b878f0776 0x2ac58b86310caa 0x1dc439082c510de 0x1d04363870507ba) (w 0x1da42568a1915ee 0x1d7c256819902a2 0x3dc1ea863e8093 0x59c25c8133026a)) (q (w 0x118c3c787fb02ca 0x2c6318863908c2 0x1e419b84911392 0x1c0c3b288210dea) (w 0x1cfc3a7871f0ece 0x2724058833681e7 0x1e43b886f7058a 0x1d0438287730e42))) (q (q (w 0x1da40798a5915ee 0xd4024818102ee 0x1c542fe808105fa 0x1262fe875e806b) (w 0x2c61ee80ab139d 0xdcc23383450cc9 0xef425d839b083e 0x2ac32a86770776)) (q (w 0x12b42c940ab87ba 0x48e01a804901e7 0x150427689b10349 0x90419c86371096) (w 0x13f43b6874107b6 0xc740d282f10fea 0x12c423a88b115ee 0x2d2a094c76902ee))))))) (q (q (q (q (q (q (w 0x12e425b80db07aa 0x1e3c3fd81651196 0xe3a095c6310c72 0x239c50b88e50746) (w 0x123c2458646825b 0x1fec4e684b882b7 0xe3428e8516838f 0x17340ad812a83e7)) (q (w 0x2f407b86f7026a 0x1fec0b281671196 0xcdc31886390f1e 0x1dc439082a5858a) (w 0x1c543a0870500f2 0x4a42588af70ed2 0xd4091818102ee 0x72201ac0810e2a))) (q (q (w 0x11d44c380e10032 0x1fd408382b903b2 0x15b40cc401985c6 0x12b455f81070fea) (w 0xb8c2fe80810e9e 0x5cc25840e1806a 0x66459a88008247 0x1b141ee823f0246)) (q (w 0x48e3b0873f0ece 0x6642d080190b0d 0x48c2568abf08ea 0xd417185fd0102) (w 0x1d7a00cc0e10e2a 0x662fe801901e6 0x38600c81771355 0x261c270841708a5)))) (q (q (q (w 0x10dc097802d0392 0x9fc2d082b903b2 0x2afc23a81070fea 0x211c00c818101c2) (w 0x8a200cc03505c6 0x18c409587a90026 0x38603c83390ff2 0x4d400985cd02b5)) (q (w 0x59411488cb017a 0x18e43c787a90ff6 0x1e419c87f90c62 0x48e0bb84b081e7) (w 0x4a615e8b83157d 0x2bb40d388a11701 0x12b450c81070252 0x4ae0d3822a8253))) (q (q (w 0x4a40e4c23f0d8d 0x66401a831f0e2a 0x1d040408049095a 0x18c40988b4c8253) (w 0xaf416a83370516 0x1e45c0827f157e 0xd162568af70e0a 0xdce083827f0a6d)) (q (w 0xb7c15c81d914a9 0x1db418e8125158a 0x1bdc07082390482 0xdb4216845281c3) (w 0x11ac1fd812f069a 0xae457281d90aa2 0x2b1401982df119a 0x1db418e896f024a))))) (q (q (q (q (w 0x1bdc07982390482 0x41c1b980e1090e 0xce38a87710ed2 0x1c12070cac50249) (w 0x2041a28af70066 0x12425680190e2a 0x1d040948181006a 0x1c845c686c68033)) (q (w 0x12bc382875f0e2a 0xd62d487728067 0x13b459540498e66 0x2d8c3b640818996) (w 0x3ce11c8241140e 0x1edc3c786310672 0x1ccc39086f701f6 0x1c143af80490e2a))) (q (q (w 0x6425780330302 0x4a62d4872c824b 0x1dac265878d0431 0xce45af805b0c62) (w 0x8fc2d587510ede 0x1ccc39087150d8e 0x643af81250092 0x6ac4028a1c868b)) (q (w 0xc2c318868a86e7 0x1e424881670f1e 0x1bf439d86ef01f6 0x240a185c7190e5e) (w 0x14441d878109e6 0x1a9c30b88030f0e 0x17ec11c82410f12 0x1fe42d485ab0bf2)))) (q (q (q (w 0xe8e07d807911ae 0xc2c0948a151512 0x12e422b88d08253 0xafc2e7815b096e) (w 0x1fe419b823b047a 0xd443c786310cd6 0x1bbc03c80fb11ae 0xc2e38c872f0dfa)) (q (w 0xaf42cf80810ea9 0xcdc2ba8b5f00b6 0x16ac35386310eb2 0x1bcc3db85f90f1e) (w 0x17e435380508103 0x235c2fd88030c2e 0xfdc4be405180f2 0x1dec3be8b631052))) (q (q (w 0x2d7c5a88782882f 0xaf40288417882e 0x1fe419b82390482 0x235c2d5878f0c62) (w 0x1c1407d808100f2 0x2d8c1e98a1c80a3 0xaf439385ab082e 0xce419b82390482)) (q (w 0x17ec3c788030c62 0x1bb403c813702ca 0xc2c028871d0df6 0x5dc0c087150252) (w 0x1cd402883a28103 0x2043a987230e0e 0xd140bb81810e2a 0x14600c875f024a)))))) (q (q (q (q (q (w 0x1c5401989c10ed1 0x1da2019c0510ebe 0x237a040c75f0206 0x202081c45b058a) (w 0x1d04028803302ee 0x14600c87328067 0x1a72040c6390671 0x1c5434786c7047e)) (q (w 0x1362092c03305c6 0x2c0c5b7867b09da 0x69c2d5876f0aea 0x1edc07380f50572) (w 0x18dc3c7878d1096 0x1c52094c3390c62 0x1c4094430b81e6 0x1c5437b830b0d3a))) (q (q (w 0x1d7c0928181006a 0x12c4028803305c6 0x13b44da412582c2 0x4a64148b0308aa) (w 0x2512185c4af0e09 0xf74414808108aa 0x1d44363876f047e 0xb8c18580350b56)) (q (w 0x1c540198051024a 0xce3b481250e52 0x2a6a092c3c30a9d 0xc045a643458372) (w 0x1a3c19c885f0c62 0xdc44ad41c98392 0x1c42e6865b02b6 0x59425d80f901ea)))) (q (q (q (w 0x1e3c32e87fb0f6e 0x122c2d586310c72 0x116c09b88a70672 0x60407987710dee) (w 0x1c5402880350392 0x12c43b480330ebe 0x3ce185805182c2 0xf743b884730fb5)) (q (w 0xcc07987510d8e 0xa441e9898e81eb 0x269446584bb0e16 0x123c245879f0ff6) (w 0x1c3c2d586350c72 0x116c2d48339114e 0x6040bb86eb0e1a 0x3cc399875101ea))) (q (q (w 0x1c543af803300a2 0x48c36340338032 0x1c540798033047e 0x27da019c7410ed2) (w 0x148c28b8b63129e 0x162c05580b080a3 0x2bdc363811b0e42 0x12b42558a190872)) (q (w 0x114c0128a128157 0x168415c8a9903b2 0x41c1718abf0fea 0x2ae38a84750156) (w 0xae2058c4610925 0x2c2079c1a7057a 0x232c25c84bb074a 0xf742f187fb014a))))) (q (q (q (q (w 0x1dc401a85af0102 0x3cc19d4081847e 0x20436340b18452 0x286439980ab15ee) (w 0x54400c87150956 0x1da401984ad0332 0x2ae03c8af68103 0x16a43b788290ee5)) (q (w 0x18c419b82bd0b56 0x2ac57e878f08ea 0xf5402e40f38e2a 0xc0c25c815503d6) (w 0x173c13685dd02b6 0xaf41648abf13ba 0xcdc390823b047a 0x232c09b82a50672))) (q (q (w 0x17c43b88af70dee 0x19ac31885f70c5a 0x3cc0558afd0f1e 0xcc00c87150e66) (w 0x1da404081810146 0x1d0401984ad0e0a 0xce27885a28033 0x1763af80fb0e41)) (q (w 0x22040c3f316c5 0x140a540f395ae 0x13f43bd40f58006 0x69c0d581e709f2) (w 0x48e14c81a481f3 0x5564a789f70a9d 0x2a6a0e4c4fd0b45 0x7ae2d1882903b2)))) (q (q (q (w 0xe5c229800306d9 0x38416f8ae4847b 0xb5413b8abe854b 0xe8e16f89588603) (w 0x13921d2c4cf15cd 0x1d4220bc1e303aa 0x132c26d442d8616 0x72617881c8886f)) (q (w 0x10e617485790b41 0x306326865d0181 0x1c4222bc1ab1549 0x2aba233c5b90a52) (w 0x1592245c5150422 0xcaa248c56316c2 0x134424544d98936 0x11d441484671366))) (q (q (w 0x137646c83aa88cf 0x18fa279c3471389 0x15742cf4407880e 0x15b614080088a6f) (w 0x77c2c3c20f0349 0x164e0bc80188b17 0x2bf22e7c13702c9 0x1ccc3a8870500f2)) (q (w 0x178e1318b008bbb 0x8a40b28ae10e15 0x15922fec5d70bfe 0x2afa30dc2950542) (w 0x1f1a323c1070cce 0x6ac5ad4665840e 0x1c842ee876b0bf6 0x29540f48b0109ea)))))))) (q (q (q (q (q (q (q (w 0x1c5419f8a1900a2 0x149c0aa884e8ccf 0x5e4333804882ab 0x199e00c8183031a) (w 0x19ee00c81790961 0x12e446584610cc9 0x294113853f07f2 0x178430b866b0ee2)) (q (w 0x119c12181371096 0x1bdc58085fb0f1e 0x2bf43b687510d8e 0x1ccc2d783d90e2a) (w 0x28640c1867b0e0a 0x634333871502f2 0xfe63b480490032 0x119e2d585a90f11))) (q (q (w 0x119c39d85a70e6d 0xfe41758b0088cf 0x4dc32843f98032 0x1e1c36886f90e1e) (w 0x122328c5a90eba 0x104c4a043f987f2 0x45c08285670886 0x145c1a5830503fe)) (q (w 0x253c0f289f707fa 0x60c0c6854f0a9a 0x37c0ab4117861e 0x16d42f3856f0ae2) (w 0x1c843638771168a 0x11400a86f70ee6 0x59c05e83bb077a 0x17cc32686b302ca)))) (q (q (q (w 0x19dc335866d0bfe 0x147457b80570972 0x12c452c8b81022e 0x73c382818d0236) (w 0x60c18781a504ea 0x286418a831102f2 0x563b48179031a 0xbac17283110349)) (q (w 0x97455d4015802a 0x1c541fc801504c6 0x2af400c40158032 0x226206fc3f9008b) (w 0x8a42a08029034e 0xcfc3638243014e 0x175c2f2884b0eda 0xf6425c86770ce2))) (q (q (w 0x1da40c68a1905d6 0x37c0c1801514b2 0x642c983150e2a 0x5540d2401587f2) (w 0x12c2014c2951292 0xb6c0c68029157e 0xa600c801502f2 0x19541dd86510e5d)) (q (w 0x288a053ca190bfa 0x12e4053866b14a6 0x63450c818307b2 0xc8c1c68a590ed2) (w 0xa540d381a5109e 0x19ec0838abf0572 0x1c5416d80290306 0x2af400c801502f2))))) (q (q (q (q (w 0x17542ee40298032 0x1db412182290c32 0xcbc52a8a190d8e 0x69c0e981d90306) (w 0xb6c25881070572 0x5e40c6819f0342 0x6400a87150052 0x27dc1a48646814f)) (q (w 0x146c1d5855108d6 0x134418a8305156a 0x9fc0e981d903ae 0x41c55f82b90746) (w 0xb6c0c1818d033e 0xa40bc80a70962 0x6200ac019002a 0x29e02480299602))) (q (q (w 0x29a000c0010ebd 0x90c0944045808a 0x16ac3b686c70ede 0x63417587150e66) (w 0x29e00c8045160a 0x1c0af8119025d 0x15ec10088770006 0xf0c1f584d10a2e)) (q (w 0x29545b1848b03ca 0x12ac2918481168e 0xbac131819f095e 0x29c00a8019008a) (w 0x116c1f487be81bf 0x1743b886c7026e 0x1c1439986f70eda 0x12ac3af80a701be)))) (q (q (q (w 0x12bc00c818d0306 0x1da400c8315002a 0x60c000832e814f 0x54255819f0342) (w 0x1160538019008a 0x1e3c335892116c5 0x1dc4347845b15fa 0x2c140c1830b0e66)) (q (w 0x98c38a875f062a 0xa40c680150956 0x1ebc57e40a78032 0x1b1c34780df8fb2) (w 0x7ac22a87330eda 0xb6c0c183150342 0x116c06f4117831a 0x1db43b886c70d1e))) (q (q (w 0xc2c08b83150e66 0x1140148183031a 0x1c5400a80a70032 0x1da400a84ab0ebe) (w 0x12ac00080488033 0x1dba000c0150032 0x23f200ac7330b56 0x1ebc3ec40199326)) (q (w 0x13e45818a9a8053 0x256458040458372 0x1db4277876a814f 0xa4427687ef0f4e) (w 0x16ac25b841b091e 0xd3c1b883d3002a 0x1efc457879f0cd6 0x4dc2fc878f117a)))))) (q (q (q (q (q (w 0x1dc437b87330f6e 0x1b8206fc5af0dc2 0x1d7c06f811781de 0x37e18a84b3152a) (w 0x135c18182210a79 0x13b413684cb0a3a 0x1fdc32f85630b7a 0x1a9c42585751606)) (q (w 0x17ec00a84050c5a 0x1edc45785f70bf2 0x1bdc399876d026e 0x12cc10f80010dc2) (w 0x43b581170956 0x11543af84b3043e 0xc8458081eb008a 0x37c16e8b05062a))) (q (q (w 0x87c00084ab064a 0x1163a087050966 0x1d6a06fc4b30961 0x2d8a08bc6dd08ca) (w 0xf4c1ed876d04c6 0x17743c7866b0976 0x37c580831515ee 0x12cc10f8001149a)) (q (w 0x76458180148237 0x2c040f584490572 0x46c16e83150642 0x1143a0832501be) (w 0x37e16b89b8808b 0x29c3af81150d8d 0x2c0416c816d0c9a 0x29e0bd866b095a)))) (q (q (q (w 0x12ea08ac1610859 0x5ec08a80a700ae 0x11540f58a9480af 0x68416c831500ae) (w 0x87c00084ad1602 0x11602287410966 0x1eda02bcaf70e9d 0x1ac0b340a781de)) (q (w 0x15a094c0ef0237 0x58c03c86dd01de 0x2af4024405782ca 0x5561898048826f) (w 0xadc572827f1219 0x1db43d880e70572 0xb643a88a5904ea 0x6840aa832f0e0a))) (q (q (w 0x55e2598137033e 0xd0420e802b0239 0x10f432d85db081a 0x1d42d385cd0b86) (w 0x22cc0b381350266 0x19ac2ff85eb0cba 0x3bc22e84b70cee 0x1bdc3b986e10ebe)) (q (w 0x29640e7821f0002 0x28c0ab84ab0966 0x1c1410f8001032a 0xae259813702aa) (w 0x1e3c3358a4d096d 0x1dbc13f85ec823b 0x1dcc02b85a70262 0xcbc38282d90ea2))))) (q (q (q (q (w 0x4dc08e819f0342 0x4015815514b2 0x1e5a02bc4b3043e 0x12dc25c811707b6) (w 0xc032411d8966 0xae415a80cf0226 0x6543bf81d903ca 0x19616c819f04c6)) (q (w 0x2c6c2b587ad0ed5 0xadc08986750ee2 0x25c413f8ad70372 0x1e7c032876d1702) (w 0x296454a84b70cde 0xcbc01580570956 0x12cc10f800102aa 0x4dc16c819f0342))) (q (q (w 0x1b1a02bc1750057 0x8a2032c75100de 0x1db436380650486 0x3cc0a483e280df) (w 0xcbc5c0893315ae 0x4dc0d0819f05b2 0x1143a0802b00ae 0x278428084828057)) (q (w 0x2282022cb031052 0x1e421a40578036 0x6841a284d0826f 0x1b1c52683ec82af) (w 0x42c087800882bf 0x5d60d0834482db 0x88603c83db0f65 0x29b2148c1ff0a35)))) (q (q (q (w 0x13c454842db8aea 0x23b45548a9a85cb 0xd0612189b48607 0x13921a2c7b70ded) (w 0xf8e0dc83a383be 0xaa1f6c7e9044d 0x8741d943338666 0xece151880c843b)) (q (w 0x2dda00cc4f90031 0xb840f543f989fa 0xd2420041eb8342 0x1db453887708803) (w 0x10d610981a4883b 0x2872172c47705c9 0x6c4418446587be 0x14f60df8aac8903))) (q (q (w 0x5d22b7c1f10465 0x13bc34a417585b2 0x169e49a88ec8b27 0x1322d5c3330ed1) (w 0x1fc59745b58362 0x2d402f81968b87 0x9fc44e88a080bf 0x16a62d487328bb7)) (q (w 0x25c22eec89d1309 0x12c0d281b1045e 0x7e41868319063a 0x7a442f422f84fe) (w 0x89419c45e5861a 0x179e3cc87d4844b 0x159a0bbc1770d8d 0x9f418645ed881e))))))) (q (q (q (q (q (q (w 0x9f42ee45f783f6 0x16d612b85b48bbb 0x17f612b81b10461 0x23ea30cc52713e9) (w 0x2240cc462d81ae 0xde41be812e8c8f 0xdf651d873c86f3 0xde27f80370715)) (q (w 0x101a1e2c3c5072d 0x2c3c36a44078816 0x14a4340440b8e16 0x15ec2f64651868e) (w 0xa0420985688bdb 0x9a60fd82688cb7 0x19963ea82410fe1 0x1f821d9c3b316c9))) (q (q (w 0x4ec2df46678356 0x199c3bd41398272 0x77401c413b8e4e 0x1c5a01cc5510716) (w 0x83c134413b8276 0x153c28a854b03be 0x9a60fc89ec83bb 0x1c6a2dfc5231239)) (q (w 0xb1c4f946678fae 0x19d62bc89088cdb 0x24a233dc0850ad9 0x223a34ac3dd100e) (w 0x2b234ec3ad0762 0x1912056c005019e 0x3b43d84645819e 0x1b161ed876c8d67)))) (q (q (q (w 0x20540b146d18ea2 0x1bbe291894e8ddb 0x133c1d88955093d 0x12943b446f392c6) (w 0x82e1a3820a8df3 0x186412d8a831085 0x2dc30046fd8a46 0x54c164807700e6)) (q (w 0x17fc2f9833715fa 0x19dc12382450f32 0xf6c472880112ce 0x1b1c00086fd0eda) (w 0x2bec4eb86950dc2 0x1dc43a086f70e0a 0x12b417e84870ea2 0x2de25980350de6))) (q (q (w 0x212c3a888c30ed9 0xa5c097811d0ce2 0x13b41c4844f034a 0x22dc2b281d91466) (w 0x14ac2db895f0f4e 0x133c4a683610a3a 0x126c1a6848712c6 0xd437c80b7093a)) (q (w 0x293412b8000848f 0xc9c19488a7034a 0xa5e25986ef0472 0xe744ed868d0a41) (w 0xd641118a1702ca 0x247426584d509ae 0x212c12288c30a3a 0x128c2ff864d0f1a))))) (q (q (q (q (w 0x13bc33b866b0ce2 0x1c1414b876d11ca 0x1d443b887410ed6 0x127424d834d048e) (w 0x121c37c84ad016e 0x1fda122c0350b5e 0x8f2123c44f0c8a 0x69442783a9112a)) (q (w 0x20a410586f30536 0x8f62528575115a 0x1d043b688dd11c9 0x20a415e87690ea2) (w 0x91c11e894b09f6 0x15d4414859d094a 0xd417e8487048a 0x91607685b0847b))) (q (q (w 0x17b419080ad0509 0x1bcc34e849f0852 0x82c01a823d05fa 0x6343704247894a) (w 0x1a544b386c701da 0x1c1439083db15f6 0x12b43a887690eda 0x1b8214bc4a5090e)) (q (w 0xa5a164c7210d66 0x1a5a123c23d048e 0xc941234297969e 0x1c52123c23d006a) (w 0x76453483898b56 0x99c5808a5505b2 0x148c447849f0802 0x82c01a86f30d3a)))) (q (q (q (w 0x2bbc57f4267894a 0x1802180c1070602 0x1cc10682cb05a2 0x14ec07480eb0f56) (w 0x17fc42586e115fa 0x19dc33884a30602 0x2bec277871512ce 0x1dac19983db11ca)) (q (w 0x1dc43b4876d0e0a 0x121c13386f30ea2 0x12b4252823d006a 0xc9401a4073848e) (w 0x2bfa039c073047a 0x15d441488ad05ce 0x1ce01a823d00e6 0x1a7211ec46d1011))) (q (q (w 0x1daa123c20b0de6 0x1da2133c7ab150a 0x2de03984bd016e 0x2d643b683db04cd) (w 0x19dc3cc833b0472 0x1da437084b7059e 0x11ac3a887710e82 0x1e2c05b849d1296)) (q (w 0x115401a8487097a 0x127412340b780e6 0xe643e4426790ca 0x16bc379849f0ed6) (w 0x19bc3cf86711096 0x121c3a883db096a 0x99c3b683250ed2 0xd405b8771047a)))))) (q (q (q (q (w 0x2de039842f08aa 0x8e424f83ad16b1 0x1da42438455114e 0x1cc05b846f085e) (w 0x2dc4195423d8e82 0xb0c42782db0e42 0x19dc3cc8337057a 0xbf43a0823d096e)) (q (w 0x1da423a86e108aa 0x1bcc217849f0752 0x2dc2378487006a 0x4e40a9423d80e6) (w 0x171c02080dd06b2 0x148434386890c92 0x13b446184a3041a 0x2c0c2f9864d1096))) (q (q (w 0xbb433b866b0ce2 0x6941ed88e5039e 0x2c1419183210eda 0x1b8437b876b047a) (w 0x127c1cc87510ed2 0x10bc2d784870de6 0x2dc23a803508de 0x2dc238894b00e6)) (q (w 0xcda01ac03500e6 0x129425040418dae 0x2de0d5883680e7 0x1c2c39380f90489) (w 0x43c45040dd8dce 0xda40e084ea81f3 0x54e335863c8273 0x8361d883a90c11)))) (q (q (q (w 0x2c6a11ec2c510ad 0x1ca122c4290866 0x3b4408407382ba 0xd601a873284cf) (w 0x2c520e3c1c70c71 0x1343ee42cb902a 0x1cc25286f285a3 0x18d4277823c85cf)) (q (w 0xb2e07682ca8603 0x18d411ec1ab0479 0x1ff43ea87750f26 0x96c2e14333858a) (w 0x223c3048401072e 0x40cb425b8a46 0x82c123849f04b6 0x114a123c073095a))) (q (q (w 0x69c07387cb0cb2 0x18c40a787e10552 0x9b43b882c5066e 0x127c21485ed085e) (w 0x96e1058073041a 0x1db419987fd0ef1 0x96c38a80010fae 0x1d441238721090e)) (q (w 0x1d0425282e7006a 0x91e0398035063e 0x1bec39389170d7d 0xd418a824684b7) (w 0x24780e6 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15033811097),(7,100948257772699486318157842),(8,1771099121151404851217),(10,1982650),(12,1121523315976626345),(20,1292595221972582417),(21,100611824025647),(25,1121528813870317752),(26,1094496219915993274),(27,4888595568657767060404891605606545),(28,4888635183947949998675866315522182),(30,932341341542989959),(32,1441288232415461441),(34,5132066197314019215469570044534936),(36,2064570),(38,96768768655499),(40,76473450430188401345249424),(43,8965959893569615552647),(44,703177749083817277195007696902),(45,1139547611231699126),(46,117659958239255),(47,37222603098597377640259602120770150536),(50,113259361722383),(52,102816418168989),(55,11142914397690499817510),(57,16913244375),(61,23575750664013640577925126),(64,1139543210768859281),(70,716152614698401870),(78,927837191354318991),(79,963870386419859607),(83,10551929455767118389273),(85,118200654356495),(86,569517707998579937309007175827),(88,792372905794208187097280798734),(91,3800322043399738089486),(96,1022572930636008767783925579855),(105,6715006691735744274458),(109,1841989291971141638),(110,22747295570864065900159207174642895652196312236046),(111,1139547609419407541),(112,6899906536868456636566),(121,8965959894120512241802),(122,86871888846983),(124,8966085996559346221191),(129,4464548965584940310583),(130,118207768879242),(132,1094475325906346131),(134,100615985488010),(138,1302606),(139,9150512885652569923662),(141,1288055334031769617),(142,106394622792125097779667036),(145,134702188298408),(146,1085497266461565104),(147,63475431626800710542344339),(148,10551929449170048589841),(149,1360178899841269774),(150,500954136914577836717814890513712176807946),(155,31133086873890275574669337),(156,1040455773166362759),(157,6288141257870824840332470433357874),(160,2139948428184489377798),(161,102814874558598),(162,8265105211560008229007),(166,102265185861787),(167,3383607),(169,1855545175393894479),(170,16913014941),(171,8929246551057766998185),(173,1837521980522823709),(175,12987624833859011608673),(182,118209782145162),(186,8929264569304701395113),(187,10671562768),(206,222104838832168),(212,1099011912292032595),(227,11843949238530219974748),(228,1121528812863299737),(232,1121528812326486185),(238,72846488512912076565864592),(245,9335174016363987919017),(249,11409399883),(261,123160135016604),(262,121509793718447),(268,108202661326189092844003375),(270,138554573168781),(272,34155733468823774910734358),(273,3288653839),(274,292760367212609574),(279,9335146978823103701131),(286,1042418959786412277015595376687),(290,1094496219781619895),(291,9150679556779853594806),(294,106114953126063),(301,594266230811594686652995780634),(307,2398324453952576544793),(308,69520134529876093897367686),(309,8855301948225745174700),(314,1121528811319918761),(325,76169411027718040785748122),(328,124258371461259),(331,130881457249631660283256854),(338,8523238035800989048982),(356,450656117650424836376970518559),(357,23878351220449002249248793),(358,102816149717038),(360,73449143430113391803678854),(361,106115288719532),(365,76473745663680668939780263),(370,75264524646616316373377207),(379,1116998273120780440),(380,1441187618644942865),(384,794830951929376754432416866342),(385,599232499111769452597506064552),(387,129756265144459),(389,1695774),(416,4169432588351825109009),(418,1288115259294605334),(424,436896997912944662),(431,7674777890850203615367),(439,1035947225669755014),(441,255041945181199821217651351566),(444,7416487435122425118868),(446,8486466157489234174016),(448,136903225057464),(452,123158255820974),(456,85770296369245),(465,1040455770616176806),(466,73450766901234358413500550),(469,15168282794),(473,7896026205551489114135),(482,941364485930737802),(492,1080977169931051089),(497,1040455771018895529),(499,391848905400533017),(501,132505379938511),(502,1771099123350428139534),(506,132506252378321),(508,75264524651099022461124785),(511,1080987069898670224),(512,1008923428546789520),(513,1080987070167130256),(515,34759827421229969580310534),(517,4868169539872460803255099275468830),(523,127008761127081),(526,13577920662906461806640),(528,34456525915544701768908806),(534,639006),(538,130304208887976),(539,1612413468081176614),(540,1121529912375025817),(555,108202698242195238399959087),(556,8597191663976556691608),(562,100949475365900790123339790),(563,16913416378),(565,119311441690777),(569,23689961520),(571,1121528813937500377),(573,136904298930380),(576,842273747444818089),(581,129757540204718),(584,9003105606937009897652),(585,4575211411229903487004),(586,1139544312227045589),(620,76472712510878161151885484),(622,8966135546051120488582),(633,9150679567226287792326),(652,139100771745960),(655,842269348726972551),(664,9187564032779745624237),(667,9187573050975391776947),(670,74962256293718160435437736),(673,9335151512112900833489),(682,1819518576525467666),(694,1094475326778589318),(695,96768768712846),(706,9335169527060629192904),(707,98967926169768),(709,128105185681579),(713,36574175493948582008651855),(723,8486331036855090684078),(724,1523837),(726,224308694499386),(728,1734183115005848895502),(730,1085468127255666827),(735,1139543212044173516),(736,4464580488031405129753),(737,96768768483467),(738,6308998163283954548750),(740,4316799350066922192914),(741,222652312666118),(742,224851335921670),(743,1288061931101593614),(744,529900602323420399103912361998),(745,3023169),(746,3514655),(747,3547439),(748,3579064711052628901902),(749,73450729886136376067539078),(750,69520134534379144305860742),(751,9298276039463032750258),(752,3481873),(753,139104395731121),(754,56523849801464234482458638),(755,1950120765420929071),(756,3514649),(757,3547417),(758,1139544310817661106),(759,1121529912039489715),(760,3416349),(762,19260776504),(763,842273747377537171),(766,1085468127255675049),(767,3547423),(769,217711624732730),(770,213310893555784),(771,3186987),(772,129755929600175),(774,3252563),(776,2804242901064694980618),(777,138554573078698),(778,1616818657659502606),(779,3481903),(780,1117025214175502509),(781,16309305525),(784,968374537145409671),(785,3055923),(786,36574286156372784414244886),(787,3449143),(789,3547447),(790,116010826260627),(791,12080996520),(797,4169432579004432842800),(798,1585329197751664719),(799,3099395317538511470598),(800,3285347),(801,222656742391880),(803,67707483715253095864959119),(806,3383631),(807,2941263),(808,139104597319885),(809,3514703),(811,3187027),(813,1094498968694874259),(814,3383639),(815,75264635291046463315312792),(816,3514711),(818,4169256925423617753102),(819,9150449851754151936057),(820,1099011914909532372),(822,571996609764109550677863374870),(825,1099011914909311159),(826,9187573055923462799541),(828,508966136890007600),(829,73448995856160250357997706),(830,1823983689688825871),(831,1661885444017373222),(832,1139544861982859464),(837,21476352065),(839,79167991570447),(844,1099011914909589718),(846,9150670554528803823816),(847,4665464276710245268115962200522799),(848,133605831123122),(850,4464634540575601393744),(851,3449191),(853,138553633120426),(854,9187573055923462873301),(855,15680241428789941633041),(856,36574175471422335386845231),(857,279803768724178321057532600345),(858,72846488431799447537066040),(859,292764764185247766),(862,837769598330101899),(866,131947905556559),(868,8265069165717538734161),(872,131955220553809),(875,1116992773347090489),(876,7896044219949998620695),(879,963870386016215063),(886,2066283055127776673814),(888,139100771680424),(889,626471110645348697702129057948),(892,1761376),(905,100949475365906288218857546),(920,9150620988537844391975),(932,136905372786861),(965,14832836817),(966,3383655),(967,3383583),(968,2629919),(969,9150621011627119288416),(972,3547457),(973,2941215),(974,2398328957551734079502),(975,3449209),(976,3088705),(977,36574175493949131160223792),(978,299616552525258935523852427281),(979,133606233923782),(980,3383599),(981,36574175471427284195803161),(986,842269349196734606),(988,3088743),(989,824256599686439062),(990,100617260703894),(991,3579064711049407315990),(992,9150666051479267770566),(993,119311240405195),(994,72846340956976084891861126),(997,102816082608270),(998,11142297321521979711530),(999,828762948495417479),(1000,9335147008512400974026),(1001,34156139369243293977493518),(1002,1441214007528063023),(1004,1585329197751664657),(1006,1094477525801844870),(1007,113812808974422),(1009,623996742240588306150480822446),(1010,129754184671371),(1011,132502896615563),(1013,1288059732078305294),(1014,1121530463943147702),(1015,139104396050640),(1016,1445681871819423758),(1017,1771099121151404851214),(1018,1121523864993988761),(1019,1139547611231568050),(1020,292760366138703886),(1021,3514721),(1025,3481935),(1028,139103322218696),(1029,87420771614766),(1031,2629943),(1032,2398324453952576495638),(1033,1544765462205054998),(1035,3449175),(1036,2810143),(1037,3247018808627060531226),(1038,170976138674190),(1039,1292563332980850710),(1041,1040432131183337622),(1042,3579064714900986707990),(1043,7626800096939443895885715120914528),(1044,1139547611231617208),(1045,9187573042176412975271),(1046,842260551895695494),(1047,102815008776326),(1048,102816149790886),(1049,1139547611231699122),(1050,133606502359210),(1051,292760367212576782),(1052,4169401058206027431950),(1054,1139547611231748312),(1055,2744607),(1056,1085494517078286505),(1057,9150670557827942449320),(1058,869295345141883022),(1059,842274297670213779),(1060,132505715417264),(1061,3481969),(1062,129753781854347),(1063,1654957),(1064,1135039063399211180),(1065,7084382987553988771984),(1066,126456051392551),(1068,1693488165703065656),(1069,842260551895736336),(1070,132506319282349),(1071,292760367212609550),(1072,10551929466763308425241),(1073,138550948733084),(1075,13872496542762075086873),(1076,824254950418817166),(1077,15167873163),(1078,15167774859),(1080,139104396001450),(1081,102816149790862),(1082,36574175493948579860906031),(1083,139104597450972),(1084,34154552728568326877552662),(1085,292764765796057110),(1086,139104060407989),(1087,11745468558),(1088,96218677321870),(1089,8006792252681929171110),(1090,7416487435123968778406),(1091,1080959577744744497),(1092,1121498024121827481),(1093,824254950418858126),(1094,1085494518957596873),(1095,9150670557827942711496),(1096,864793395117564060),(1097,1116998273120706712),(1099,13872496542762007986201),(1101,9335174029561080512725),(1103,8486326530506415587462),(1104,1094477526070509718),(1105,1094477526070542490),(1106,1085495067505270953),(1107,436899747295928368),(1108,1585320401323089945),(1109,1121530462063894697),(1110,136905573990569),(1112,1139547609419391129),(1114,1094498968359362743),(1115,134156727935186),(1116,2066283061724846407694),(1117,1121528813870252208),(1119,3579064711052628934726),(1120,3247018815222519611406),(1121,13577312604388730871887),(1122,1094477526070411403),(1123,623993417178057513059625566343),(1124,1085494518957400233),(1127,34156139369260889183813712),(1129,16980074664),(1130,139102114128042),(1131,1288077325875011598),(1133,29058670648),(1134,23689961528),(1136,207996898847095434571656912911),(1137,1950088878576943126),(1139,111225344855148633803726895),(1140,69520909405732027682111622),(1141,1585335794821431325),(1142,8486331036855090659496),(1143,1585329197751697425),(1144,1288077325875011610),(1145,13208413754460270772294),(1146,824256049930616982),(1147,9335174031209408135340),(1148,869295345343209638),(1150,1121523315976634537),(1151,1040455771153162409),(1152,1121529913046130869),(1153,8966162581944348033224),(1154,8560329705974331457736),(1155,1040455772629491847),(1157,1139547611231781084),(1159,1121529911972389045),(1160,9298276039463033012434),(1161,175929981149209),(1162,136905574064312),(1164,11437373169657520209951),(1165,36574175471427284195876889),(1166,129757540368588),(1167,98417969029258),(1168,193528073035864),(1169,1121528814205984976),(1170,1445717610041507888),(1171,544999332492353561),(1172,1288072926217846801),(1173,11806425149669825175577),(1174,101167352135815),(1175,1121530462130938039),(1176,186368428949510),(1177,1094475876803010707),(1179,9298253519815964197066),(1180,12618009843415447429145),(1181,792729753094414482),(1182,4464503924087350042638),(1183,23018872888),(1185,129757540491469),(1187,176478126538832),(1189,139103053611165),(1192,9298276039463368556754),(1193,133606502359242),(1194,1139544311555875029),(1195,1139544311555596466),(1198,227059754549262),(1199,127008761258150),(1200,238046348001302),(1202,133053122240658),(1204,9187577559523157213353),(1205,1139544311555645621),(1206,12618036865563303231567),(1207,9335169527061703000269),(1208,1094477526137757862),(1209,8560329705972183711912),(1210,132506319446221),(1211,132505379938449),(1212,136903762043084),(1213,8560329705974532849870),(1214,136903761952921),(1215,1044962122311000233),(1216,139104127451336),(1217,101717107900569),(1218,842273746773524627),(1220,1121529912375042229),(1221,355820107844632593),(1222,1139547611097399465),(1224,1139543212446982356),(1227,292764214429433881),(1228,1121529911972421813),(1229,73450729886136926427529384),(1230,1121528813937164464),(1231,116562125742280),(1232,1017924578943811722),(1233,1121528814205477009),(1235,1121529913046393045),(1236,1094477525197996179),(1238,1049465169229701263),(1239,1044962121035997319),(1241,1121523315305160857),(1243,1288077324264349710),(1245,1139547610493157557),(1246,2066283061724846432270),(1247,1950089428668301334),(1249,4169432588351825379376),(1250,9150679567226287751366),(1251,129755929501835),(1252,4612122915974116999197),(1253,9150404794861318774800),(1256,102816284008602),(1257,133606166577322),(1258,102816283836555),(1259,544988887400325145),(1260,1445681871819456526),(1263,102816485294234),(1264,133605831155925),(1265,792729753027223687),(1266,8892272006913349509262),(1267,133606166700245),(1268,1085463729074946190),(1269,119311374639250),(1271,124258639757450),(1272,1040428282691272873),(1273,571996609764109550677930729494),(1276,1135012671227568284),(1277,6899906535768877908119),(1278,98416425255046),(1279,8966135548799832473746),(1280,1896081971361939512),(1281,1040432681274695830),(1282,8523413684433464967302),(1284,136347026006119),(1285,69823804979450584575099014),(1286,34154552728566677006131222),(1287,127008760782983),(1288,8486511180284925698087),(1291,12322934001327489499150),(1292,927828394320977935),(1293,75263897389755017530163356),(1295,13577312602188029493265),(1296,12617969311018801094687),(1298,132506319167658),(1299,15168020650),(1300,15168135341),(1302,7600923336362504347663),(1303,824256600088977543),(1304,102816283992218),(1306,69823103782471361639809159),(1307,8966158068998334627974),(1308,133606166544550),(1310,133606233923750),(1311,101716571013289),(1312,121510397894802),(1313,139104597278893),(1314,9335169526511208620205),(1315,139103389049005),(1316,139103388950701),(1317,55617339719546414907514894),(1318,136349643186265),(1319,1085495068646342832),(1320,36574175471427282584936465),(1322,139104396050608),(1323,128106460790951),(1324,138553498763357),(1325,1017926778034184330),(1327,102816753770665),(1328,123709286932626),(1329,1040455770549117063),(1330,96768768532615),(1331,1040432681274704047),(1332,828762948562706598),(1333,132506319184045),(1334,9187577558973266985127),(1336,13577348635934797389872),(1337,111225640025577860217970735),(1338,132503232192657),(1339,134705611301043),(1340,29058670640),(1342,139104395952309),(1344,977399328988913830),(1346,133606166700233),(1347,7896161342680993431751),(1349,139104530260141),(1350,8892380109249002995888),(1351,138550948642846),(1352,1121523865061171383),(1353,1008923974476701785),(1354,1117015867252736089),(1355,9187577550725185020087),(1357,8929061902373466046630),(1358,128104850071694),(1359,238046347968526),(1360,554662729721712285920464666768),(1361,1121496924677357718),(1363,114912791191690),(1365,101167351849095),(1366,9150666051479267508390),(1367,1062973769357050028),(1368,8966180596340978229422),(1369,136904768422069),(1370,1135039062660710570),(1371,133056746537130),(1372,711654513434615946),(1374,12953542824),(1376,1085495068780265643),(1377,73450729886136926427553966),(1378,842273747646120104),(1379,136903694680245),(1380,13872496542763753201720),(1384,842270998262898835),(1385,842274297670353043),(1386,896317493198766215),(1387,1094477526137757831),(1388,6899911046515666509959),(1389,828762948696760467),(1390,1017916331868340363),(1391,1135039062660751530),(1394,8523238036351483216022),(1395,69823804974949733793865862),(1396,1040437629345456297),(1397,136901614297260),(1399,824254950418882710),(1400,12416549031),(1401,100617260728470),(1402,869296445190471852),(1403,1761358),(1404,8892199934474763706503),(1405,85765866643483),(1406,1288115259294605326),(1407,139101174399144),(1408,16980123816),(1409,1139547611231748280),(1410,139104932995265),(1411,12322780866295170981919),(1412,100949106358957323512569887),(1413,11437373169657520111647),(1414,797233352721899662),(1415,36574175471422335386771481),(1416,175929444278319),(1417,226503757848601),(1418,1288072927291629590),(1419,2398328957001978265617),(1420,136901614207129),(1421,1099011913835569335),(1422,792729753027199111),(1424,98967926202513),(1426,1040432681274515591),(1427,74962256293718159898493070),(1428,9335156016812308357286),(1430,11843372707403870634032),(1432,932341891634380939),(1433,8523413693231168536719),(1435,932345739992227975),(1436,1121530463808970936),(1437,1121530462734844057),(1439,1094498968627724434),(1440,96768768655375),(1441,963885233048445062),(1442,1751930493697449994),(1443,1139543212379472041),(1444,8523413689380864647334),(1450,36574175471427284128694297),(1451,117658415185998),(1452,1085489020795486384),(1455,1139547611231740086),(1457,139104395854000),(1459,1292559484488859662),(1460,1139544311555612853),(1461,1139544311891157173),(1465,1085497264984948905),(1466,1085495617529675945),(1469,175929981149239),(1470,136345952133207),(1472,2064626),(1474,4612231005115496538168)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2083882,get4 s2083882 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2083882 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22b4173c4430fed 0xea428b81a5060a 0x127c2dd8319063a 0x1462199c4a50aea) (w 0x10a42178999115a 0x91c2ba80350666 0x1cc01a831f00e6 0xcce3c88b10848f)) (q (w 0x5b445081b70bb5 0x145c18c81ff034a 0x127c1d883a9041a 0x91c18e82450de6) (w 0xd418f84a500e6 0xa6c15b403580e6 0x8360d28ac500e7 0x8340d88a3f0571))) (q (q (w 0x91e4718684848b 0xd6636f83b30df5 0x2b521ccc2770349 0x15dc456439d804a) (w 0xec640c8440875b 0x72a1d9c9bf0cc5 0x26b411941cb803a 0x115c39044338462)) (q (w 0x59a236c76b0ebe 0x1dc498446f80da 0x8e4533871480ef 0xce45888337057a) (w 0x2b625580ac8937 0x59a24ec83f142d 0x128e03584a196ce 0x31620d80c50c7d)))) (q (q (q (w 0x2f400980430b99 0x2c540b28229044e 0x4e03c878f0f52 0x2f649182171175) (w 0x3a408f80b902c5 0x1e642eb80b08173 0x5260a489d48163 0x17d225ac3db128d)) (q (w 0xf6c2ec44fb859e 0x15cc31182728a43 0xf161d383c48a77 0x1a6a2b9cb4709a1) (w 0x6f43e5459d94f2 0x216042819a8b57 0x2b422dbc07f0f69 0x22040d245c784fa))) (q (q (w 0x6a20fcc1f910fe 0xb8415b41a98ad6 0xae01587428bb3 0x25a216ac2d5056d) (w 0x25f40e445f389fa 0x18065ba89908393 0x160c311c29b0b41 0x18fe58a87148b07)) (q (w 0x19160d281f113d1 0x168414d88ad0c5d 0x3c41d9843c8c5f 0x1b5c33343b38356) (w 0x125e24b896e8c93 0x19661dd883f1251 0x1cca2a1c5430b49 0xcdc3a04345868a))))) (q (q (q (q (w 0x19dc338c7990ccf 0x144c1d3891c8d0f 0x1c45a28162874f 0xb840d88a688d13) (w 0x24141bb84e28d1b 0x1a5e25387508d2b 0x1b7e22f80ef0879 0x21fc30d81b50349)) (q (w 0x274c4f7804f15ba 0x1b9e0fd84a7099e 0x2ab45998a9d09c9 0x1684328847a8ddf) (w 0x9fc56d80f28de7 0x1c0e14a85668dfb 0x7c4513470f8542 0x6c4026809a8e23))) (q (q (w 0x14743044717908a 0x1c7e1f9854e8e33 0x15262a484df0461 0x12ea393c4f50aa1) (w 0x19ac2ca833b0a72 0x17e43c7879f0c62 0x1cb614d8ab28e53 0x120a397c01f06d5)) (q (w 0x1c4455a47358002 0x1e44ec471183f6 0x27c239bc2410faa 0xe8e0d281b50746) (w 0x72e11981cb0461 0x99a180c301066d 0x25f4414473b8482 0x1d6625480008e9f)))) (q (q (q (w 0x1cba3aec7fb11dd 0x1c9c11a84e706ee 0x1692273c4f5036a 0x1a2c2a145a592fa) (w 0x1e2c2f945438b02 0x3dc06d4581915a 0x154207bc16502ce 0x190430f45f392ee)) (q (w 0x135c05f8273099a 0x15c40d582a70556 0x1e7c31386a70b22 0x9ce0368658817f) (w 0x3a153c45d0975 0x30421d83430812 0x12ec335864d0cba 0x133c4f7400f86aa))) (q (q (w 0x29a41888af48183 0x10fc02e87048687 0x67c29788428813 0x133612b89f08877) (w 0x2af40d081b10685 0xc3c18881a504a6 0x110420c840c8687 0x174c4734419887e)) (q (w 0xe540fe851a8a5f 0x1bb417f887a8ae3 0x2c422c8c0ed0586 0x77c3f7452f8a5e) (w 0xc543a045d396c6 0xb0c076879c8c3f 0x14fc1c687188c83 0x8cc0e987ca8cb3)))))) (q (q (q (q (q (w 0xc545c0468b83f6 0xc645c04719802a 0x1bc2397c519002a 0x545c0825704a2) (w 0x27c42688a5a8ec3 0x7ec12a808900fe 0xf3452d47638d16 0x27c4268851b10da)) (q (w 0xc740d2868b03f6 0x1d9600a8b810632 0x14742dc85a50839 0x1dac1d585a58a2a) (w 0x1723b3c1fb09a2 0x39c501877b8956 0x19c04b87050ff2 0x18dc42587670d16))) (q (q (w 0x77c18a87410672 0x28fc3b282390ec2 0x7ec18c831d034a 0xeea3b3c0151702) (w 0x1d4432cc3df0cb2 0x18dc326884b0ece 0x1d8419c876d0c62 0x1d8c36387650472)) (q (w 0xc740d2868b00ce 0x2e0418a87410632 0x1cbc00a4761802a 0x9243b6472f9702) (w 0x1d043b18a550d8e 0x8c418a872f03b2 0x540fd8b810472 0x1c1404b83968ecb)))) (q (q (q (w 0x99c1d5851b10da 0x27c40d3872109a2 0x1b840fd82310902 0x5434587650ec2) (w 0x18c43268658812f 0x1c8232cc6371096 0x59432081310bee 0x23c04a87050012)) (q (w 0x1d9410f87511016 0x1b8400a868b00ce 0x18c432c878f0ec2 0x1b1c34580670eca) (w 0x95c3b680150ec6 0x1cbc3b28339012e 0x25e5c080150c3e 0x740ea82af0389))) (q (q (w 0x1c843bd88b88bef 0x19c04b87050142 0x1966256875e8c3f 0x1d6439086e101e2) (w 0xcec318814f0552 0x1c643a082410e42 0x29543b6861f0e2a 0x25c39781db03c6)) (q (w 0xa1c00280071702 0xa1e13682bd0526 0xf7c3b584ef0c75 0x7c363875109d2) (w 0x1d0412080830126 0x20e04b87150e32 0xf7c28e869b0a7d 0x13c36385170162))))) (q (q (q (q (w 0x2404681ff00fa 0x25c38a82410106 0x5438c874100ce 0x29543b640838ee2) (w 0x76c0f180830527 0xaf45c0872f05c2 0x5413e80970bee 0x29ca041c2870562)) (q (w 0x183c0d781ed0412 0x89c02185cb0c16 0x3a43c787a902ca 0x1e74318869b01d6) (w 0x9043ea86650162 0x78c3b88a550eda 0xaf40e782e103b6 0x1b8439780b18546))) (q (q (w 0x25c38a82fd1702 0x5438c874100ce 0x20c38282870562 0x20c16f872e8107) (w 0x292c3b64083850e 0x2402785170a46 0x2aac00441af9556 0x1c12104c27d03fe)) (q (w 0x9f41048067035e 0x1c5438c87410106 0x6be00a8b81012e 0xce43b686af0c6d) (w 0x145c11f851d0a46 0x23403e804f0d8e 0x25c38a8b810012 0x6bc55587190e82)))) (q (q (q (w 0x20c00a827d0412 0x23616189bc80fb 0x4ba0d7c07d12c9 0xb1430f40a98152) (w 0x2354054897d0ee2 0x33c06580990142 0x1b840d78005000e 0x25c5c08705011a)) (q (w 0x9b438c874100ce 0x20e03e87210106 0x1d6437083e70cb1 0x1f4390826d0e82) (w 0xc1404180970e32 0x7a41f6407d802a 0x2361eb838e8107 0x1e3c0b281310bc9))) (q (q (w 0x2661208b110c62 0x19c04b8715002a 0x1c1403e87190e82 0x13e02783c48143) (w 0x134442f8239168d 0x13c28b851303d2 0x25c38a872f0ba6 0x148c38c874100ce)) (q (w 0x2843b681af9702 0x82619981648143 0xf7c1dd81f30a7d 0x193442580930ea2) (w 0x18dc417885b0612 0x90458885e50c62 0x1f405081af0eda 0x5403387190e82))))))) (q (q (q (q (q (q (w 0x184203ec0970e2a 0x294023839b040e 0x174c3b640478776 0x11c1e983df0127) (w 0x17c42f08059085a 0x18c431986370c9a 0xbf411f833910be 0x1bdc0b080970e2a)) (q (w 0x4c439781cf063e 0x1d04370882f0016 0x2e00a8b81062a 0x1474291853f0ed9) (w 0x2e041dd838d0a2e 0xf6c0be8768808f 0xf4c2e9876d00b3 0x19344258115008e))) (q (q (w 0xc2419c86310c6e 0x1b1c5c083150e82 0x2e00a872f0016 0x9043b6857310e1) (w 0xf0c55340a18472 0x2e0429185d30a2e 0xd3c0b48026814b 0x1d4403283b9005e)) (q (w 0x147428b838d095e 0x1934005807d0a7e 0x1db431b884b0c62 0x1c540508339014a) (w 0x2e0418a8741012e 0x20bc39781bb0612 0x164032402f802a 0x25c38a84af0ea2)))) (q (q (q (w 0x2943b6800b005e 0x1d0404b87150142 0x1cbc1848b81062a 0xc2c1cb400b802a) (w 0x134428a85290a36 0x5418481610016 0x2e04b87591702 0x1da41ed82a70ebd)) (q (w 0x1fec254842d095a 0x58412083390c72 0x1b1c53a8b46805f 0x10b41d3898b09a2) (w 0xc6404b87150616 0x148c00a83150e82 0x1db45c0872f0ba6 0x7a43ac86e1005e))) (q (q (w 0x1c540a4800b061a 0xc543a08161012e 0x24a005cb81002a 0x117425d83d307b6) (w 0x10b425687690ebe 0xce431c87fb0952 0xc1405081610dc2 0x5418a87410016)) (q (w 0x2e0404b87150e5e 0x24e2005c0970eb2 0x21e431885590cba 0x3b443c402f9256) (w 0xeec1e0875080b3 0x13441c6806b09d2 0x21c428b86c707a6 0x2e042918a750ba6))))) (q (q (q (q (w 0x2c38280970e2a 0x2c1a049c1d303be 0x24c1a7876d011a 0x10c3b5804709d2) (w 0x59432581ab03d2 0x1e4009883710be 0x1c8438280970e2a 0x1cbc0e981df0632)) (q (w 0x212c318864d0f1e 0x545c083390c6e 0x1c643a082390016 0x10743fa805c8027) (w 0x1b842ab851d055a 0x136c0f488710a2a 0x6ac3e684d104ce 0x1c1404b871509a6))) (q (q (w 0x1cbc0ef81db0e42 0x18c43c6814f0f52 0x2e0419c86371096 0x1d0411c800b0ede) (w 0x26cc3b840438e32 0xf9c48c86e1058a 0x102422084550ab2 0x1dac3ef836501f6)) (q (w 0x1c84382834f0086 0x18c432e814f0e5e 0x8e4005876f0672 0x4c3a887190e82) (w 0x235443885a48087 0x1f3413381e90dc2 0x13a4268876b0356 0x212c00987510086)))) (q (q (q (w 0xce431886370f52 0x1cbc0ed81df03a6 0x25c38a8b810472 0x1c643a0800b0e0a) (w 0x26ec0d240138e42 0x9c433e819d0406 0x1fcc15682bf0582 0x1fd43af805d1616)) (q (w 0x291c0d282e90e42 0x1b8412084d309a2 0x4c52a876d0e76 0x1c540d5800b0e0a) (w 0x1c8438c8741012e 0x10e00a8b810ede 0x6ac03c86150431 0x2362538000808f))) (q (q (w 0xab42ab80470ea2 0xbc43fa875f00ba 0x90439d86e10086 0x2c3828a550eda) (w 0x6ac00987190e82 0x1dbc39080970e2a 0xb0c15540439702 0x2a7c342404781da)) (q (w 0xab42ab84d70127 0x129400040a58356 0x1e4052805d022b 0x11c370808d0ea2) (w 0x2c382804309da 0x1c540d587190e82 0x10e3b78721012e 0x17407681150dc1)))))) (q (q (q (q (q (w 0x1c840058705012e 0x23604b8000808f 0x11c08d86c7031e 0x1c1402186290baa) (w 0x29604b87150016 0x2063b680810ea1 0x294370873b162a 0x1754023811b0d8e)) (q (w 0x1c145c080430c52 0x4c38c87410016 0x1c8404b87150356 0x2c543ea80808087) (w 0x1c5458b86c71702 0x1d040058705012e 0x53c2ea86310e32 0x6ac00982ab0c52))) (q (q (w 0x1d0416280970e2a 0xbe2023c7210e32 0x20611f806b0fe2 0x29627684ef0525) (w 0x2d8c1fb871f1239 0xe8447041158a46 0x199431d846308c2 0x1db412086b110ea)) (q (w 0x1b1c2528769022a 0x2940d582c50102 0x10c3b8804700ba 0x1c545c084d309a2) (w 0x1d040058705012e 0x10e00987210e32 0x1d430280db0d11 0x1bdc0ad80f7091e)))) (q (q (q (w 0x18c418f83750f1e 0x107c12087d50c76 0x1dc44d986f0808f 0x11c16182c50dc2) (w 0x1c545c08015063a 0x2c3a08705012e 0x2c42023c4550e32 0x12e433b80818f32)) (q (w 0x1c543a0876b008e 0xba023c719012e 0x2bdc370875f00ba 0x25c38a83db0002) (w 0x12cc39087410e0a 0xbe3b787190016 0x1e6449580010dc1 0xbc02384bb0cee))) (q (q (w 0x1c5438c87410966 0xbe3908043012e 0x174023c0790ff1 0x1c1412084a50d2e) (w 0x1c5438c87410016 0xbe0178769012e 0xbc3b68b470e5d 0x4c5c080430ed6)) (q (w 0xbe0c786c68027 0x11f423a847f0e69 0xba021c09708f2 0x90453c869b143e) (w 0x263452381a4805f 0x13b401740a581be 0x1c5425387510b46 0xb8c021808d012e))))) (q (q (q (q (w 0xbe38c87410026 0x1db427884d10149 0xb8c02185a3005e 0xbe0098b81002a) (w 0x7fc03c80a10ff1 0x129c00481a50ea2 0x4592831901ce 0x1c5426882a5108e)) (q (w 0x1d040058705012e 0x5418e89830e32 0x772021cb810026 0x125c2df83f1031e) (w 0x54021808d0a46 0x10e01787191702 0x193428d838d1611 0x29cc3e9869103d2))) (q (q (w 0x1e448e875f0a3a 0x13bc34b84a7094a 0x2c941b5408d8eda 0x1dac3e084a5094e) (w 0x1c542c2834b011a 0x1d040058705012e 0xc744c187710e32 0xbc0218013002a)) (q (w 0x2b9c397408d9702 0x2960098983164a 0x2943b5859d14e5 0x129c252891d0a3a) (w 0x90400a831d0ee2 0x1c643a080430eda 0x2e0401780970e2a 0x25c000808d068e)))) (q (q (q (w 0x1a5c0738046805f 0xbc26882a50002 0xc74021876d0482 0x1c1404b87151702) (w 0x4c38c87410016 0x4d4104402f802a 0x10e03c831f0dee 0x1734325812d0df1)) (q (w 0x19dc32a8b810086 0x3a40758a790d36 0x1e43fc80ef0ebe 0x1c5438c87410482) (w 0x2c3828015012e 0x17a021c02f0dc2 0x78c274868f078e 0x6e40ed80b103c2))) (q (q (w 0x14ac268820d15ca 0xe5428b8291094e 0x1c5417e8b8103fe 0x54009807d012e) (w 0x2c382802f0dc2 0x22023c7190e82 0x2b944c281e1146a 0x1cbc02fc19f0372)) (q (w 0x54009804700fa 0x2960db8008811b 0x1dc417082b915a6 0x1dac5238b0f041a) (w 0x1c545c0808d09a2 0x11c38c8741012e 0x1da457b875f08ba 0x4c0218751094e)))))))) (q (q (q (q (q (q (q (w 0x23601786e1002a 0x176415c827d0149 0x2a8c0d240a585c2 0x692052c0a5158a) (w 0x17c57280df8536 0x2943b88b0f0ed6 0x17c0fa808c80bf 0x2bdc3b4875f08ba)) (q (w 0x54009807d094e 0x1c643a0802f0dc2 0x1d4402380970e2a 0x20433140478086) (w 0xe7c1f28407087a 0x117407388a90976 0x129c3b4824108e6 0x1d7c3fc807500e2))) (q (q (w 0x1d440238af701ce 0x1c543b782410086 0x1c1401786e1012e 0x10e38c87410016) (w 0x11e18e85d30349 0x5422e84bb07a6 0x1db401786e11702 0x13ec3b8405f8086)) (q (w 0xfd426184bf0a86 0xc6402f8769008e 0x1d0401786e1002a 0x2e04021876d0e32) (w 0x59c3c7866b0c62 0x29d202fc00b0e0a 0x1b1c3a8871f0632 0x1c5400a806b00f2)))) (q (q (q (w 0x148c0058705012e 0x1f65c080430eda 0x1fe40ff80a111a5 0x1d7c087810b0012) (w 0x25c38a80e700be 0x2c38280150026 0x1f45c087190e82 0x6940588ae48103)) (q (w 0x11c1d384d1063a 0x1c5417e84ab0632 0x1b8400a8013012e 0x1d040058705005e) (w 0x10c3b685230e32 0x4e040807d1702 0x4c3af80ef00bd 0x1c1401786e100fa))) (q (q (w 0xec446b400b8016 0x1e2c5ac401381f6 0xbe13f800a802b 0x692021c851074d) (w 0x1dda023c4fd10ba 0x1b2a02fc3d90d92 0x44a03ec7090946 0x184a040c0010956)) (q (w 0x7ec28a408d83fe 0xc3c0d881a4812f 0xad418883890143 0xb6455e40a5805e) (w 0x12ac01a40a5814a 0x6c416c8a68806b 0xc840d280b184a6 0x9dc00540e98646))))) (q (q (q (q (w 0x3de2568b5681d7 0x122085c29505a9 0x1b82052c0a501d2 0x12ac185875f136e) (w 0x136c4b0868481d3 0x2960528388822b 0x120a08dc24f0e29 0x22ec218884907ea)) (q (w 0x10fa096cb390066 0x5a622e815b81e2 0x1bd20bec44b06dd 0x1bac35c86d30252) (w 0x6763288a968253 0x59c36c85cf0251 0x6be34b80a48253 0x6ee01280231141))) (q (q (w 0x2bc200ec01d00ad 0x18c202bc8a30422 0x1b6a0eec66712ba 0x18c419b874b112e) (w 0x7862fc878f0f3e 0x9fc15b80570575 0x6a60d486de80af 0x12da04cc0790131)) (q (w 0xbc15a41f388b6 0x8fc03580b68407 0xd5403685d080d7 0x6dc1708202816f) (w 0x1c1435b8740840f 0x7840d4874a8413 0x69436d873f05c2 0x1e3c40b8631066e)))) (q (q (q (w 0x6a615e81630bf2 0x786077893f0879 0x1a62106c5750ac5 0x142ee4219806a) (w 0x25e10d809684cf 0x9d2040c4a70101 0xd1c34e427185da 0x2b606b80ac84eb)) (q (w 0x139a01bc349006d 0x8c0be40d784ae 0x206257808082fb 0x7e201bc3fb006d) (w 0x94c38b408b8116 0x8fe11f84a283f3 0x2c7213ec4f11339 0x2ec29d4287812a))) (q (q (w 0x47c154828f084a 0x117c07882c710ce 0x1a8c331862b0bd6 0x13bc2e040bb8cba) (w 0x117c0f0428f8356 0xa4e24e816683c3 0xa8e16280fb0411 0x1c12152c2391681)) (q (w 0x2da158c0a502fe 0x1b84363876b01de 0x1c5205bc3b70ebe 0x69c05085c70b8a) (w 0xadc15a811301ce 0x9fc03682d3125a 0x2c02486c70622 0x64c0bf8191035e)))))) (q (q (q (q (q (w 0x294050c4a50562 0x1e42b78714857f 0x174c57f42c180ce 0x185c0d3806e85a7) (w 0x55c2ae85fb11f2 0x2c438a8aaf0252 0x16f4191833d034a 0x5fc0c883b7062a)) (q (w 0x129415881930316 0x14d415f80a50982 0x6e4594406f835e 0x2c20280b7116e) (w 0x69422f893d07be 0x14ac3af86e10d8e 0x64c0bf819100de 0x29425282bf0562))) (q (q (w 0xafc19081af0ee2 0x1db419f8b6280df 0x1bc05284c7057e 0x1bc03686c680df) (w 0x2940c982b1035e 0x2c657d873280df 0xb7427c8b0302e9 0x15d40ce40b780de)) (q (w 0x1bc19082dd1536 0x4a416d800a8253 0x1bc05082dd062a 0xc8c05b81a48253) (w 0x2840948321062a 0x98c1cc40a1814a 0x24ba05bc0a104ba 0x153c26483f50aee)))) (q (q (q (w 0xa5414481a50436 0x28412c8343014a 0x1294089412980de 0x26c0038129056e) (w 0xedc0c9817f03f2 0x2aac0528191035e 0xb92089c06f05ba 0x1bc16e85a707f2)) (q (w 0x4a60508259014a 0x4a405b802f08cd 0x2de050806f160a 0x844050811313d1) (w 0x2c1401780488227 0x1542094c06f0142 0x2940508a910992 0x24520abc06f016e))) (q (q (w 0x55c27e81a50542 0x1bc16e80a50142 0x67c08988ec814b 0x2dc094827d014a) (w 0x1be03782dd0142 0x1244cd84d1008d 0x11e3a4819f0346 0x11c10d82150a99)) (q (w 0x20a400a890a808f 0x68c023831d0606 0x86c3a48215033e 0x8443e18516808f) (w 0x28610d82150a9e 0x10042b3807f0ad9 0x130c1e480a1084e 0x8542a685970a9e))))) (q (q (q (q (w 0x27a411881bd0436 0x1fe10a80470422 0x26a050c3c90a9d 0x15dc004893312ee) (w 0x2843f281bd0b42 0x8444f4823100fe 0x85410d80470a9e 0x11c1088ab6808f)) (q (w 0x122023c7490436 0x12203fc3490d02 0x166403f81970652 0x1bc02382e30a9a) (w 0x217203fc21b042a 0x14c03f88a309a2 0x1d241088517154e 0xf0c10d82150a9e))) (q (q (w 0x8542a782110a2e 0xa9c372407f8436 0xee43af83550eea 0x18c431c864d0ff6) (w 0x1cfc22e88be814b 0xcdc3a186db06fa 0x1bc1db84ad014a 0xaa052c3d3071a)) (q (w 0x117437040b780de 0xcdc05b41138976 0x1da408986770f32 0xaf405280f707a6) (w 0x13c4f4871500fe 0x86c28b82150a9e 0x1d2402382e30422 0x1c12023c07f0952)))) (q (q (q (w 0x21b4345407f895a 0x85c14a81a4814b 0x7f443688350466 0x4e42758009036a) (w 0x133c209844d0aca 0x29452d40b7916e 0x69427a897e814b 0x1af42ef40f794d6)) (q (w 0x7c404b8a490182 0x133c07b81a50a7a 0x15342868a3e812f 0x153c55385168227) (w 0x149c0f887e704a2 0x55e0468a5a8253 0x8ca0bac5331239 0x152a0bfc86d15be))) (q (q (w 0x14941d3854f0b16 0x104125419d8756 0xbf40f686070c3a 0x304003803b13fe) (w 0x8ac11481e9040a 0xef432a87990bae 0xff40518af700f2 0x74c1a7872707a6)) (q (w 0x232451e87a7034e 0x1c540d281cf09ea 0x14d407b85270002 0x103c25289a70692) (w 0x1c141a584ab123a 0x234024403b895a 0xec49b83970083 0xee1a584ab12aa))))))) (q (q (q (q (q (q (w 0x14cc109804113dd 0xd2c255891d12aa 0x28e00f84528083 0x25540d7c27f0091) (w 0x22e439041ed8d42 0x3b439041f980f2 0x44422942058dc2 0xc144f7800306da)) (q (w 0x7b44ff80a50002 0x2b40208527034a 0x12b4255891d0076 0x27841a58349094a) (w 0x281201dc40f0d42 0x24442c4844d016e 0xb42020c27f0076 0x2b60da897f03be))) (q (q (w 0x6941a680a51415 0xec2558a4709ba 0x114a020c04104fe 0x65a05bc5630b2e) (w 0x640d280690622 0x6625284ad0082 0xc4403485b70331 0x6942528001095a)) (q (w 0x405680190fba 0x2c5200cc4a50032 0x1d44076826d103e 0x1c8427581a70956) (w 0x1c541b486e104fe 0x129400c81390002 0x30200cc4ad0e0a 0x694518886b03ea)))) (q (q (q (w 0x113427184eb03b2 0x6625580190ad2 0x10600c88330091 0x208c15b800105f5) (w 0x14ac24540ad80de 0x69402085df012e 0x113427184eb03b2 0x10600c84ab0ad2)) (q (w 0x7dc41a852b0091 0x6e40d281c30012 0x1134209828509d6 0xae209cc0190082) (w 0x1394275859908a2 0x111c27085a2832f 0x7b405b84e283db 0x158c0cb82b3055e))) (q (q (w 0xae422884ea816f 0x2a2c0d284170372 0x10401d80b70b12 0x1dc205bc1390ac6) (w 0x1b8439089bd058e 0x1c145578a9d00ce 0x6940f2812f1652 0x65e272857504da)) (q (w 0x65c0cf819d1559 0x65e4af834d0aea 0x78c0d2832305e9 0x13942758447032e) (w 0x32c01d84ad0956 0x6405b89ff019e 0x4e42b185750082 0x6d410080c08083))))) (q (q (q (q (w 0x29240e240cb833e 0x12ac02080cb034a 0x2dc4ff8007000a 0x302020c0190272) (w 0x10402440b783e2 0x86c48e40198032 0x1060cf8505068e 0x32e3b482c90ea1)) (q (w 0x37209cc8550455 0x2401380670196 0x15a42278413089a 0x1fc197808d060a) (w 0x20ac38a800114b2 0x79455a81e90b2e 0x166402081a503be 0x12b425280190fda))) (q (q (w 0x87448e40cb8956 0x19c50c80b500c2 0x2d6102829280c3 0x230c34d85d70271) (w 0x2d41c685130a3a 0x18406e870515ee 0x7940ef80cb0ed2 0x2ad402181a503d2)) (q (w 0x12ac00087150082 0x13b425684a50032 0x72a020c7ed0b32 0x1860d2804383e2) (w 0x2d625581570091 0x1cdc3a040418082 0x12b457b876d0e0a 0x2ad40f482bd05da)))) (q (q (q (w 0x1af410040cb833e 0x168c2218569060a 0x1c540cf8ab50196 0x7d402440cb816a) (w 0x32c0d28a27034a 0x247c4f740418082 0x1624248808d02ae 0xec25580410bbe)) (q (w 0x32e10381a48083 0x27bc00487e303ea 0x376046827f0ce6 0x196c06e806f0659) (w 0x12ac01d80190082 0x1cca020c6130422 0x2d402040dd95fa 0x7c40bf89ee8083))) (q (q (w 0xd8c01b819a816b 0x4138834d12f2 0x69401d84ad094a 0x1040ce891d0a4e) (w 0xa0c2b441398956 0x175c09541578826 0x27450c8677004e 0x113c3b4803702be)) (q (w 0x244401883630886 0x55c0048139069a 0xec4f7820103d2 0x67448e8527034a) (w 0x1c5425280010956 0x122013c4ad0082 0xc6013886b118a 0x2bdc04ec20503f1)))))) (q (q (q (q (q (w 0x12b42ef870504da 0x9c40cd412b857a 0x151c1c181e70256 0x110c22680370072) (w 0x129400084ad0e2a 0x69401d834d09fe 0x12ac0ce891d0a4e 0x6401881cd0082)) (q (w 0x1f1201bc0270006 0x25e42d1845303b6 0xc408880371222 0xc003834d09fe) (w 0x12942568001004e 0x149c0d280190076 0x12ac020819d123a 0x7444bb819a804f))) (q (q (w 0x12442c481c904e2 0x95c256803b094a 0x149c0d28027014a 0x12ac020819d123a) (w 0x2416f80848063 0x196c25284ad14d2 0x6c411a806f0b6a 0x69401382570062)) (q (w 0x12ac0ce891d0a4e 0x74c47a40278082 0x14003809a8063 0xe61468420806f) (w 0x8cc21985f3006d 0x41c577404184ae 0x7aa042c4a50002 0x86c0d241118886)))) (q (q (q (w 0x1e4c413412b9216 0x1dc209cc7770ef2 0x2b243ad41578b1a 0x2bec139417f8eaa) (w 0x144c1c687050d8e 0x65e0c683d90b72 0x66e1028a4d0f7d 0x71603f86c515f6)) (q (w 0x9c2488751032e 0xc9439984ab095a 0x7143994197804e 0x73633886a8838b) (w 0x7963b58ac90ee1 0x1c820e6c76d039a 0x7343b88741058a 0x640cb84910ad6))) (q (q (w 0x16fa0cbc4a50ed2 0x29342c9419d833a 0x1da43b587510eda 0x14ac0d280850ee2) (w 0x12ac0ce891d0a3a 0x28c44541cd894a 0x188408784850abe 0xe4c0d28009010a)) (q (w 0x16f4289848b0422 0x7341a383ab0a52 0xd425281970cb6 0x9c0ce80190076) (w 0x444095403b8956 0xd401d820d00b6 0x110c456403b804e 0xd42ba820d0256))))) (q (q (q (q (w 0x16437440a3804e 0x16639587850e96 0x26f2087c52f0d3d 0x44638d86db145a) (w 0x43c318814f0275 0x1da402c8111066e 0x438a864900fe 0x9b4255819d014a)) (q (w 0x6405186730aca 0xc5425685bd0a3a 0x1294013803b006a 0x12c586893a80b3) (w 0x2087c30d0296 0x12ac01d84a5014a 0x1db439b817e8223 0x1d0419b86350f3e))) (q (q (w 0x4ae324856b033a 0x16e409581e90a29 0xc5403f80a50e2a 0x28c01d84ab004e) (w 0x2d543a340198032 0x1cf43a2874b0db6 0xb1c52840a38e86 0x1c3436a870b0d76)) (q (w 0x4ae38387090df6 0x6602c81110031 0x157c00c87bb1141 0x6601d844f00b2) (w 0x9c18285b90a29 0xec00c85690ac6 0x166205870c8033 0x9c01d80190a31)))) (q (q (q (w 0x9e120876c8033 0x192408e88dd0145 0x153c282403b9086 0x167c23484710f86) (w 0xbcc3b4803b0b42 0x133c42780610002 0xc6c4fc821b14b2 0x157413f88d30622)) (q (w 0x640d284a50956 0x162450d84528077 0xd1c1a5856706da 0x241cb8ab90826) (w 0xc6c42780f500a6 0x12b425584cf0622 0xec518831d094a 0x162201dc019034a))) (q (q (w 0x133c03040538862 0x3d601d80488147 0x242a088c1a50646 0x854051411d8436) (w 0x640d284a50002 0x10ec0e287508147 0x4742558329042a 0x640d284cf006a)) (q (w 0x1da401d80a301ea 0x1f9447640a3894a 0x5b42958215099e 0x224c521855d056e) (w 0x1b1a09dc035023a 0x1e403682c10236 0x4ee09d80488237 0x8543f281270011))))))))) (q (q (q (q (q (q (q (q (w 0x156c0a682b70c42 0x290c194852b0aba 0x4ec000810701ea 0x69401d81110146) (w 0x6401a84a5095a 0x5b433d82ba8077 0x28e01d81b110d2 0xdb207ac25513c5)) (q (w 0x220c2424107910a 0x12ac17b810708a6 0x95407a8181094a 0x1d0458986e0820f) (w 0x1c140b3878f0e42 0x15ec08380e701fe 0x19c48585bd0656 0x8c411a81fb0a1a))) (q (q (w 0x133c256819f006a 0x3d400484130146 0xec12a85c30032 0x16443d5873881ff) (w 0x1da4324876d0dc2 0xf6c3b587410e42 0x41e3b4876d0ea2 0x1c1408381810655)) (q (w 0x12b40cf84a50956 0x7545818a55034e 0x6426780ff03b2 0xec12a85c30146) (w 0x1c1c41c870a820f 0x1b4425d41118e02 0x1e3c3cf866b0272 0x115408881650bf2)))) (q (q (q (w 0xe5c1a3836d08a6 0x15ac2dc8609071a 0x26a42b381311572 0x7ec3ee8067063e) (w 0x2c0c52a810710e6 0x12ac07f81d503b2 0x28c26784ad094a 0x6407a80090826)) (q (w 0x28e01d82550b86 0x1240fd81431351 0x3d4004819f0662 0x28c01d82550b86) (w 0x154428684328147 0x11a41d640ff8a9e 0x4464e88048820f 0x242c08388ab1301))) (q (q (w 0x49e01d80350aea 0x1b2c4e581a70601 0x92411886bf0d9e 0x1d043b686790472) (w 0x133c2de851d0a1a 0xcdc3d08ac88277 0x1b3c36586cd1396 0x12ec0ab81e482cb)) (q (w 0x212c3fd81390a82 0x18d431b86390f3e 0x5943b682490672 0x49c09d856b0e82) (w 0x129400c84cf006a 0x16cc3ae41398146 0x92419c86790c72 0x1dcc3b686c70277))))) (q (q (q (q (w 0x129409c87410ed2 0x76c4b841398146 0x14da0abc1b10902 0x2bac34682b503be) (w 0x1dc20b2c1b1033e 0x5fe3b586e11236 0x17c3b68019099e 0x5943a084ab094a)) (q (w 0x17c09c80850ed2 0x28c00c803b0956 0x14345b94085894a 0x95c0d885fd14d2) (w 0x115435287708273 0x21dc3e8856b08a6 0x1da40fd80350092 0x1534532801f09da))) (q (q (w 0x8d428685110136 0x12b42558231009a 0x2074156404d894a 0x9b42b0845301ce) (w 0xdfc390811102cb 0x8cc1fe893b00ce 0x1c1428685250082 0x6cc52a854d0f8a)) (q (w 0x12b402681a703b2 0x95c09c80ff0802 0x64267803b010a 0x10625280a30956) (w 0x6427e81131339 0x102026c03b04ae 0x4e407f804d07a6 0x133c01d808504ae)))) (q (q (q (w 0x23740af40418032 0xc34136809c809b 0x1c5457b819b0262 0x12425280010c92) (w 0xb2a042c4ad0e0a 0x1d4c39186e31422 0x1c142868085013b 0x1c542558a550a9a)) (q (w 0x432484cf095a 0x280439840a3894a 0x8ec2fc80c30b92 0x128458a81f90b62) (w 0x1d44102819b00f2 0x12404282fd03d2 0x12ac3828741013a 0x432484ad0e2a))) (q (q (w 0x1ac3614085894a 0x1ae38e87550e7a 0x1afc367823d0d95 0x30e19b898b0c6a) (w 0x1d2c0d580ed0c49 0x30c38d87450db6 0x1bfa035c64900d6 0x7a403587010186)) (q (w 0x174a028c64900a2 0x15ac2bd805112ee 0x28c276808510ee 0xec0e780350956) (w 0x12940008019099e 0x14625680410e2a 0xad4196855d10ed 0x67c0ec81e312e2)))))) (q (q (q (q (q (w 0x50c0db80f880d7 0xcc4196850d1146 0xd40358a550a9a 0x1ae01d819f0032) (w 0x21dc024405180a2 0x133c56185a70aba 0x8143ce408583b6 0x21432487050e82)) (q (w 0x14411c82651432 0x6401d80350956 0x10438a84a50002 0x20c28b4051895a) (w 0x152c2f287c30262 0x15744bc85250092 0x9942cf85a31432 0x12b4255823903b6))) (q (q (w 0xec08384fd0032 0x2c5c3634083824e 0xddc2ad845301ce 0x14944bc834d115a) (w 0x15442a682bd12ee 0x1c143a08083133a 0x12b402087150032 0x14401d810709fa)) (q (w 0x39c3fc8a8e80a3 0x9940188ac31432 0x12ac035823903b6 0x129401585d3099e) (w 0xf4c25680410e2a 0xc600c803b00a2 0x1ae2a781df0a95 0x1d32041c5f502cd)))) (q (q (q (w 0x17e438d874b017e 0xbf458a80830ed6 0x12ac324875100f2 0x12410284ad0e0a) (w 0x154c27684fd0e0a 0x1040008715099e 0x642e984ad094a 0xec02883d30062)) (q (w 0xf7402686c08107 0x1363248705013a 0x2bdc02689790b45 0x20c2a881db04ca) (w 0xf4c03585250062 0x133c01d84ab00a2 0x10400087150032 0x1d02018c4ad094a))) (q (q (w 0x1904370404d804e 0x1c143a0804d0e42 0x2ac382404d895a 0x2c3a026c4ad009a) (w 0x1d5c36e875b022e 0xf6c0bf40518eaa 0x402687148107 0x13601884a50082)) (q (w 0x12ac02880830ed9 0x133c3b484a50056 0x13401880010032 0x49c0208715094a) (w 0x22b45368a808083 0xad4224882a80a3 0x2bac028855d0bb2 0x14601d819f0032))))) (q (q (q (q (w 0x12446281ff1099 0x159c2c4834b0a66 0x1040cf844f02da 0xc402680510076) (w 0xec3de8019099e 0x13402081af009a 0x1a2a020c1550063 0x1360b3871500ce)) (q (w 0x19dc2ff8205162a 0xcbc52c8a4d096e 0x1fc0208af7033e 0xec018806f04e2) (w 0x1062528769094a 0xc942bd89770329 0x12b402085d310ee 0xc401d8035094a))) (q (q (w 0x163c25d87788083 0x17e43c7879f0cd6 0x114c22a870501ba 0x41404d8067003e) (w 0x15ac2ad84ed153a 0x148c43b8a550fca 0x9c401a84ab062a 0xf4c2568183031a)) (q (w 0x1bc252800101fe 0x98c0208019099e 0x1c8200fc0310076 0x1f14292846b02ca) (w 0x2be4304810f034e 0x13c01b84330462 0x1c1434581fb00ce 0x3fc200801f10c6)))) (q (q (q (w 0x104000818d0306 0x12b42558263099e 0x1bc01d8019094a 0x2824467401f8062) (w 0x1dac3b6816508aa 0x1c1452c805f0e42 0x7643fa81a700ce 0xd1c1b6851d00de)) (q (w 0x43c3ee87e50a66 0x12b40c6868b006e 0x7ec11881b3003e 0xbac0c1819f065e) (w 0x401d803104a6 0x12ac00c84cf094a 0x372020c4a50ed2 0x1dac03684db0f36))) (q (q (w 0x69c38287510d8e 0x114c1a6834f110a 0xed42ad857b08d6 0x144408280630b7a) (w 0x132c01a81fd0a1a 0x6341ff8183033e 0x133c00f84ad0956 0x94c1758041062a)) (q (w 0x6401d84a50002 0x113c1bc404f8062 0x38c23585670716 0x17b429485b9069a) (w 0xdc04d82850fca 0x8cc0ec81d70366 0x10418a804f0462 0xbac129818307fe))))))) (q (q (q (q (q (q (w 0x12b42558001031a 0xc4037803b094a 0x293431e4037803e 0x374020c78f0cd6) (w 0x39407380d8809f 0x1574020857b068a 0x19c119850d0b7a 0x3d40048413009e)) (q (w 0x1db43a887690b86 0xc940ca807f029a 0x129401b80350956 0xc541298127003e) (w 0x12b401d80310032 0x1da403c804e806b 0x12ac03f876d0ea2 0xc9400f84a5006e))) (q (q (w 0xd40188715024e 0xb3201ac031062a 0x77c1898a590d66 0xbb40cf882b0b46) (w 0x21cc03387ea8083 0x19dc38a85ff04a6 0x10422a84bb0442 0x1bc10287210092)) (q (w 0xb1c5aa40418dc2 0x1b840208771009f 0x1c843b5876d0da2 0x7c255806f0ea2) (w 0xec01a8031006e 0x1fc00c84cf094a 0x160a00cc4a50ed2 0x7e00c829505ce)))) (q (q (q (w 0xc600c83210ee5 0x642d7830f0091 0x63436340318062 0x110c227812e806b) (w 0xee3878018806f 0x6401d829f006d 0x66405780190536 0xee2528031095a)) (q (w 0xc425284ad0331 0x8cc0fe80088083 0x104c01b80a9005a 0xa6c14f8443089e) (w 0x400c82950ace 0xa84020803b094a 0x1a1c25b402d8032 0xc432486f9149a))) (q (q (w 0xde2528a59005a 0x18c43c7820502c5 0xc64399866715f6 0xc400c8649006e) (w 0x188a016c02d00fe 0x7c02489990886 0x7e00c802d0af2 0x7c00c83170091)) (q (w 0x7e00c801f064e 0x6413b844f00e5 0x6600c870f003e 0x7e28984350a35) (w 0xb639280fb0e11 0x2d7a018c65d02a5 0x684396850516d6 0x11fc4588888806f))))) (q (q (q (q (w 0xbb40ae832a8077 0x168a020c29b034a 0xf7c1b9405188f6 0x1d3c194803a80bf) (w 0x197a01dc3470416 0x252c194803b0082 0xee00585750032 0x543a08239114d)) (q (w 0x2c24380370642 0xa42e7401588aa 0x5e403386c70e0a 0x160454e818d0eda) (w 0x2c0c00a81a50656 0x120c39a884f1632 0x127c10586f70752 0x6422a842f0076))) (q (q (w 0x1ccc3b4800b0aea 0x226c0e38336802b 0xea41948215093e 0x2c0428b81a50e82) (w 0x121c2dd862f0536 0x22b43b48219099e 0x5441482bd0aea 0xbbc37040158016)) (q (w 0x1e642ff8667014e 0xd5427684d50d0a 0x1c1441e86f7057a 0x12f424c86f30ea2) (w 0x1dac00a84a70952 0x1ccc00c875f099e 0x2c2ba82190996 0x95c0e840158092)))) (q (q (q (w 0xc6018896c8053 0xee2bc89010fd9 0xda020c6530e25 0x160c39683850a46) (w 0x91c26b40379216 0x1dac39080f10356 0x1db2031c26d0dc2 0x1a1403fc7991622)) (q (w 0x12ec03f86768107 0x6c1e883d30ed2 0x13541aa87510102 0x148c22a876b0106) (w 0x5f4037802b0502 0x8c438a80630572 0x142c3fb81df0a1a 0x120c21380450996))) (q (q (w 0x25f4276847b070a 0x643af890b0a52 0x22b427c81d90b36 0x5408e8037034a) (w 0x11600580490aea 0x1b8439083e70e81 0x643af87f704da 0x15d4456852912fa)) (q (w 0x2c0c48582e105da 0x47401b81a5008a 0x18e0058049002a 0x1b843b583b30e41) (w 0x8c438a8063080a 0xb8451e805b0a1a 0x2c0c15e81db03aa 0x242c294897d008a)))))) (q (q (q (q (q (w 0x22b422a80190ebe 0x5408e8037034a 0x5600580490aea 0x8f439040378ee2) (w 0x87c53988ed0d26 0x11601b84ef09a6 0xb1411c89250669 0x13bc26987210396)) (q (w 0x2cc43a8405b806e 0x110453883550472 0x1a0c3c686610d22 0x2407381a709ae) (w 0x24b431682b7056a 0x1434022871500b6 0x69414a89570996 0x14ac28e80190ebe))) (q (q (w 0x1d0401b84ef080a 0x11629581a50642 0x1dac267829512ad 0x1c0c29581a5008a) (w 0x14ac0d2857d0eda 0x13dc40440458a46 0x18e2ba88ac80b7 0x2a026c8610099)) (q (w 0x193c479407f8aa6 0x132c3b58355077e 0x213c28a8835071a 0x84410a821b0582) (w 0xa6c0224083806e 0x20c19581a110fa 0x12943af84c10eda 0x148c022c6970016)))) (q (q (q (w 0x22441fa854e8107 0x114041887d092a 0x12a438284c10016 0x20e2548704808b) (w 0x29f424a83f505a5 0x1aa042c4c10a46 0x11943b6406b87ea 0x26e3b586c700da)) (q (w 0x133c55781b50ddd 0x200c0c9809a813b 0x27404dc3450bf6 0x1ac34b819106b2) (w 0x15ec19185b9034a 0x12943af84a70aea 0xc8403784a90106 0x133c248409d808a))) (q (q (w 0xd5412d40a380de 0xd6407d802d031a 0x1d7c05180850136 0x1bc25480830162) (w 0x11419084a5013a 0xb600584a70ea2 0x1d4423781890d8d 0x1d7c077802d094e)) (q (w 0x1b8427d8083094a 0xb40c58741006e 0x148c24a8600808b 0x1b8416187408107) (w 0xb40c28044810b 0x11647b800a805b 0x26e262802d0632 0x2c18c80830349))))) (q (q (q (q (w 0x14b40354083805a 0xc640d280830696 0x17458a406b805a 0x198c1ab84188107) (w 0xa8c46d813301b6 0x1c14390805d058a 0x26438a409d8ebe 0x183404e827f02ae)) (q (w 0x1db437b85ad0c06 0x154c17e87050ee2 0xc5403585af0d2e 0xc7c2548319034a) (w 0x1294016809b0016 0x1ae01683150e82 0xb6035831d0059 0x1452035cb2d0675))) (q (q (w 0x26e2a6854f0a92 0x18e414806301bd 0x204ec8ff1559 0x1f744e840a38396) (w 0x18e08e8062814f 0x2a629189430b7d 0xd32055c0190015 0x1d02057c9e7150a)) (q (w 0x129c01540bf80de 0x2542d5402b80de 0x1b1c58b842c8187 0x36e51c800a81b3) (w 0x2ae206ec1c306ce 0x2c45088a30636 0x80c16b81a503ea 0x52a071c2070006)))) (q (q (q (w 0x2b5c02b82d700d2 0x8410380050006 0x1c12071c0e30016 0x162072c06f0352) (w 0x221c03e86c70946 0x1c540f4850d0a9a 0x4c40724059952a 0x1ef407380591146)) (q (w 0x1413f8b3f05f6 0x4071889310a6 0x2b5c14d8ad700de 0x12bc25380c301ba) (w 0x142c1af4059817e 0x141c281884307de 0x224c0f18853167e 0x7456b827f00b2))) (q (q (w 0x406e80e30016 0x1bc25784a70186 0x5640a54059800a 0xc1e885111146) (w 0x12bc0dd8087000a 0x1de4358877680fb 0x1e643ea876c810f 0x1dac04384bb0cee)) (q (w 0x2a5403e83d307e6 0x129c00082bd167e 0x1405f8ad704fe 0x374005871500b2) (w 0x1f40de851e80fb 0x2b5c005405980b2 0x28c418d814a80fb 0xbc0018005095e)))))))) (q (q (q (q (q (w 0x81c03e82d7034a 0xfa409d407d80b2 0x12ac03e8014810f 0x1b843e780008187) (w 0x37601b82bd059e 0xfac43b821109b1 0xe741e882770aba 0x1f40378aab125a)) (q (w 0x148c28b85130032 0x80409c81a481c7 0x394107843a81cb 0x145c4a980e30536) (w 0x1f402485230a26 0x2c06180030032 0x454a86b481c7 0x2fc25380c30c32))) (q (q (w 0xa6c13b892c81cb 0x191455880e481db 0x174c5b180ed034a 0x148c07183cd0786) (w 0x2fc024803701ba 0x2c253801900fa 0x16542f386a880fb 0x38e12089c2817f)) (q (w 0x13b427789af0ed5 0x39601b807d0eda 0x2fe167845f017d 0xcec38a8239166d) (w 0x165435487990faa 0x3743b4875f08b6 0x1d0407284a70032 0x1bc005876d006e)))) (q (q (q (w 0x12ac02c407d80fa 0x15a02cc0c300fa 0x2cfc03ec0d501a2 0x692061c27f116a) (w 0x35438780dd90fe 0x171c18682670f7a 0xe541e680090a22 0x6406184cf00b2)) (q (w 0x213c0d240e584fe 0x1bf4066829d0f7a 0x249a066c00704fe 0x69c11240ed9526) (w 0x2bac3b689710482 0x1b8407687711346 0xac382823f0d8e 0x7a428681a50e2a))) (q (q (w 0x28c407380fd0e1e 0x33402b88a313a2 0x129c2578b1b0ad6 0x6406180e504fe) (w 0x9142ed402b80fa 0x23a44f2853280fb 0x1c3c20a83490696 0x2040ab822f034a)) (q (w 0x231410d804b00fa 0xac004830703fe 0x6406184cf01ca 0x37a015c00b00b2) (w 0x7c415d82b70362 0x129c056404b8502 0xac00a8059113e 0x12c100819f0346))))) (q (q (w 0x24005802b0502 0x1ef40d2404b80b2 0x145c2958af280fb 0x12c00482810092) (w 0x372040c0590056 0x227c0ea829b079a 0x20402c82bb056e 0x1640048281099e)) (w 0x2da4295807c8103 0xa0402480810a2a 0x164015804b0012 0x4b8016)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15033811097),(5,242),(7,282281462375986494279235788823),(8,1771099121151404851217),(9,3210102802481504575502),(10,2039994),(12,1990871),(14,1094477526070321287),(15,124258371403944),(19,131945757810735),(20,1121528812326477993),(21,13893066935),(22,2072801),(23,12550856883),(24,34155954870290006558785615),(25,1121528813870317752),(26,12953264144),(27,1523832),(28,34456525938062699905761286),(29,136905506963637),(30,932341341542989959),(32,129661463581753731118129226),(33,8486322025807343886504),(34,1139547609419382956),(35,1121528812662087853),(36,2064570),(37,113811735625866),(38,708158225988695854670416125974),(39,36574175471427284128686105),(40,1121523865665241272),(41,1135043461982658740),(43,1094477526070411414),(44,13893034119),(45,9335174025712856998109),(46,117659958239255),(47,2292167327157782956148870212624398),(48,8486322028006434267304),(49,1139547611231650008),(50,113259361722383),(52,102816418168989),(53,37783101264010968750817328),(55,1581239),(57,100617462104214),(59,12507248283389276577802),(61,23575750664013640577925126),(63,115),(65,10552501480542980923423),(66,105563317280823),(67,563012082338373649),(69,842272098110136459),(70,1135039062660833419),(73,197364417740814),(75,74962366974171607375143080),(76,56523849616824347482513439),(77,8892393620045468917930),(78,74962256293718160569720998),(79,963870386419859607),(80,1085497266461343887),(81,69521499588938100039286937),(82,1017926778034184361),(83,8965959889170763694214),(84,1139543212044296398),(85,215),(87,133606166700236),(88,102265050619931),(90,9298240001318822731949),(91,8966158064598207799434),(92,86448526675474818955157523),(93,849264348114804446113095409689),(94,1121528813870252205),(95,36574175475925385258328089),(96,1094501716869857418),(97,1094498968627798199),(98,28110587807869520008265734),(101,9187320822455069933703),(105,6715006691735744274458),(107,72846304045474638944657577),(108,5313013609737172148246),(109,15503769766),(112,6899906536868456636566),(113,34155991763778153507987503),(116,157244055552014),(117,12282405043),(118,67707741789496453070594073),(121,8965959894120512241802),(123,1085494518957375663),(129,4464548965584940310583),(132,1094475325906346131),(133,100617461899414),(134,100615985488010),(138,31133455732188015038251030),(141,95113057656847),(145,134702188298408),(146,1085497266461565104),(148,132504977006765),(149,5030631862445970836599073125040158),(150,75264524642103368145567896),(155,31133086873890275574669337),(156,1085492317048397993),(160,2139948428184489377798),(161,102814874558598),(162,8265105211560008229007),(164,102816283877515),(167,3383607),(171,1094477526070583465),(173,12617969311017995788313),(180,12618009843414642122777),(186,9298240001318822969516),(187,10671562768),(206,1139543212044173492),(228,1121528812057993369),(229,8486322025807343861928),(238,864777993632038926),(240,36573216146142265327476761),(249,1585333595798208599),(257,102816686727334),(260,864777993632038934),(273,3288653839),(294,106114953126063),(308,69520134529876093897367686),(309,8855301948225745174700),(312,136905372475561),(314,1117025214175879373),(323,932341891634372743),(325,76169411027718040785748122),(327,36574175471421784959868953),(328,124258371461259),(331,130881457249631660283256854),(338,96218407903247),(339,1585320400987488281),(389,1695774),(416,4169432588351825109009),(424,436896997912944662),(428,963870386419859479),(448,136903225057464),(456,85770296369245),(465,8523413674537390538922),(466,73450766901234358413500550),(469,15168282794),(497,1040455771018895529),(513,1080987070167130256),(524,103375628089502813068115986),(534,639006),(539,1612413468081176614),(540,1121529912375025817),(555,108202698242195238399959087),(556,8597191663976556691608),(562,100949475365900790123339790),(566,108207347321653600325328943),(571,1121528813937500377),(581,129757540204718),(584,9003105606937009897652),(585,4575211411229903487004),(589,1441278886633414721),(593,1771099123350428106769),(602,1445717609303179343),(614,1085494515534741673),(633,9150679567226287792326),(656,4169401058206027399182),(664,9187564032779745624237),(682,1819518576525467666),(696,124258706907275),(707,98967926169768),(724,1523837),(736,4464580488031405129753),(746,3514655),(751,9298276039463032750258),(753,139104395731121),(756,3514649),(757,3547417),(759,1121529912039489715),(767,3547423),(770,213310893555784),(772,129755929600175),(777,138554573078698),(779,3481903),(781,16309305525),(787,3449143),(789,3547447),(790,116010826260627),(798,1585329197751664719),(799,1288125156241432598),(801,222656742391880),(803,67707483715253095864959119),(811,3187027),(814,3383639),(820,1099011914909532372),(822,571996609764109550677863374870),(826,9187573055923462799541),(831,1661885444017373222),(837,102816082632846),(838,1121496924341788841),(842,8560329705974331482318),(843,1843278),(848,133605831123122),(851,3449191),(853,138553633120426),(854,9187573055923462873301),(856,36574175471422335386845231),(858,72846488431799447537066040),(859,292764764185247766),(872,131955220553809),(875,1116992773347090489),(879,12618117929806504124441),(883,1094501718145065135),(886,2066283055127776673814),(887,614090803558139187331616596134),(903,16309174453),(904,1135039062660833455),(915,1085494517749383337),(916,86744892178375571109584952),(922,8265118743802991411374),(932,136905372786861),(966,3383655),(967,3383583),(972,3547457),(975,3449209),(977,36574175493949131160223792),(978,299616552525258935523852427281),(979,133606233923782),(986,842269349196734606),(988,3088743),(990,100617260703894),(991,3579064711049407315990),(992,9150666051479267770566),(997,102816082608270),(1002,1441214007528063023),(1004,1585329197751664657),(1006,1094477525801844870),(1014,1121530463943147702),(1021,3514721),(1025,3481935),(1031,2629943),(1032,2398324453952576495638),(1033,1544765462205054998),(1036,2810143),(1037,3247018808627060531226),(1042,3579064714900986707990),(1046,842260551895695494),(1047,102815008776326),(1048,102816149790886),(1050,133606502359210),(1054,1139547611231748312),(1056,1085494517078286505),(1057,9150670557827942449320),(1063,1654957),(1066,126456051392551),(1068,1693488165703065656),(1070,132506319282349),(1073,138550948733084),(1075,13872496542762075086873),(1078,15167774859),(1080,139104396001450),(1081,102816149790862),(1083,139104597450972),(1085,292764765796057110),(1087,11745468558),(1093,824254950418858126),(1094,1085494518957596873),(1095,9150670557827942711496),(1099,13872496542762007986201),(1105,1094477526070542490),(1106,1085495067505270953),(1107,436899747295928368),(1115,134156727935186),(1120,3247018815222519611406),(1123,623993417178057513059625566343),(1124,1085494518957400233),(1129,16980074664),(1131,1288077325875011598),(1133,29058670648),(1134,23689961528),(1137,1950088878576943126),(1141,1585335794821431325),(1144,1288077325875011610),(1145,13208413754460270772294),(1150,1121523315976634537),(1153,8966162581944348033224),(1155,1040455772629491847),(1159,1121529911972389045),(1161,175929981149209),(1166,129757540368588),(1167,98417969029258),(1168,193528073035864),(1177,1094475876803010707),(1179,9298253519815964197066),(1183,23018872888),(1192,9298276039463368556754),(1193,133606502359242),(1199,127008761258150),(1205,1139544311555645621),(1208,1094477526137757862),(1209,8560329705972183711912),(1210,132506319446221),(1213,8560329705974532849870),(1215,1044962122311000233),(1217,101717107900569),(1220,1121529912375042229),(1227,292764214429433881),(1228,1121529911972421813),(1229,73450729886136926427529384),(1230,1121528813937164464),(1231,116562125742280),(1232,1017924578943811722),(1236,1094477525197996179),(1250,9150679567226287751366),(1251,129755929501835),(1252,4612122915974116999197),(1256,102816284008602),(1257,133606166577322),(1259,544988887400325145),(1263,102816485294234),(1268,1085463729074946190),(1269,119311374639250),(1271,124258639757450),(1273,571996609764109550677930729494),(1277,6899906535768877908119),(1278,98416425255046),(1279,8966135548799832473746),(1282,8523413684433464967302),(1286,34154552728566677006131222),(1287,127008760782983),(1296,12617969311018801094687),(1298,132506319167658),(1300,15168135341),(1303,824256600088977543),(1304,102816283992218),(1307,8966158068998334627974),(1310,133606233923750),(1312,121510397894802),(1314,9335169526511208620205),(1315,139103389049005),(1316,139103388950701),(1319,1085495068646342832),(1320,36574175471427282584936465),(1322,139104396050608),(1323,128106460790951),(1324,138553498763357),(1327,102816753770665),(1328,123709286932626),(1329,1040455770549117063),(1330,96768768532615),(1336,13577348635934797389872),(1339,134705611301043),(1342,139104395952309),(1346,133606166700233),(1347,7896161342680993431751),(1350,8892380109249002995888),(1354,1117015867252736089),(1358,128104850071694),(1360,554662729721712285920464666768),(1363,114912791191690),(1366,9150666051479267508390),(1370,1135039062660710570),(1372,711654513434615946),(1376,1085495068780265643),(1377,73450729886136926427553966),(1379,136903694680245),(1388,6899911046515666509959),(1391,1135039062660751530),(1396,1040437629345456297),(1399,824254950418882710),(1409,1139547611231748280),(1413,11437373169657520111647),(1415,36574175471422335386771481),(1421,1099011913835569335),(1424,98967926202513),(1427,74962256293718159898493070),(1437,1121530462734844057),(1439,1094498968627724434),(1441,963885233048445062),(1444,8523413689380864647334),(1450,36574175471427284128694297),(1455,1139547611231740086),(1457,139104395854000),(1460,1139544311555612853),(1461,1139544311891157173),(1469,175929981149239),(1470,136345952133207),(1474,4612231005115496538168)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2083882 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1dac27681b91479 0x1b8454a8b0f017e 0x129c00c80010ebe 0x1d0401b800b002a) (w 0x1f638a806f0056 0x144c00f85230eda 0xac0248b690ae2 0x20602583950016)) (q (w 0x3641f985230d69 0x3bc1678b0f0eda 0xedc38a80010dc2 0x116c25787050092) (w 0x643af84a70ed2 0x1e8a056c0370016 0x9dc27782b7057a 0x147429181a50eda))) (q (q (w 0x8cc28b8239042e 0x2b4047888b03fa 0x643b4875f08b6 0x204267876b094e) (w 0xdc3a08049072a 0xac037804b0016 0x69c33f8a708097 0x8cc11b84cb0472)) (q (w 0x13bc04781fd0ae2 0x2fe2b580ec8103 0x34407e85670dc2 0x204066c009019e) (w 0xdc02580590a3a 0x129c056800b0032 0x206037802b0e82 0x2c03780cd0e81)))) (q (q (q (w 0xe544e340cd806e 0x16404080cd019f 0x2b400580190096 0x1bc0158741094e) (w 0x4e42be81a48103 0x27f406885690ace 0x291429180cf0012 0x1dac05680810eda)) (q (w 0x1d04025801500b2 0x1bc015800b0092 0x254c2c381248103 0x133c29188711192) (w 0xe5406640ad96d6 0x64025805912a6 0xac0058081094e 0x6c41f18b488097))) (q (q (w 0x12c29581a500fa 0x133c5b580ad0eda 0x2c01580490102 0xc04782688057) (w 0x16613c800a8097 0x1f650781c1164d 0x2060e1809d0571 0x168a047c4b50fa9)) (q (w 0x2cfa04ec4fd114a 0xc3c12640ad84ee 0x203c15640cd90e6 0x36622d88ea819f) (w 0x10fa06ec2430945 0x1f2a06fc35508b6 0xaaa072c0210036 0x117c0ad40ed858e))))) (q (q (q (q (w 0x1362ff804c81eb 0x2b0204dc5270135 0x35e06b84cd09ea 0x3e611983cd0a35) (w 0x20f206bc25701ad 0x80a02dc06300b6 0x3743634063837e 0x1c2206ec7050eda)) (q (w 0x1bec385870d051e 0xf7441240fd8daa 0x28f400540ff86aa 0x41e2528358820b) (w 0x238a087c5690015 0x1192088c68504da 0x19402f406d80da 0x26a4005405f8ea2))) (q (q (w 0x2f433a81a480cb 0x39c0d381148227 0x45613f82b712e2 0x46c07789830dc1) (w 0x45415e81dd0412 0xd5438280c30996 0x129c3a880190ebe 0x174162820881df)) (q (w 0x3bc02441158e42 0x1d0400c811501df 0x266a08ac705005a 0x7ec14581a10536) (w 0x59a08bc8a304fe 0x198c3c7841900ee 0xb1419b88db0c62 0x4cc08b872100ba)))) (q (q (q (w 0x45409880b1026a 0x1d443b5877106aa 0x1d0400c85530ebe 0x1bdc0168705094e) (w 0xb4077876a80ef 0x132c052806081df 0x8e423684d50e2a 0x168c21c833909da)) (q (w 0x12415e86a70c62 0x1b842fc878f08aa 0x265c478881b0412 0x1c8401684a70e82) (w 0x1dac1aa870500ba 0xcc2030c0190ebe 0x10e41458a771452 0xaf4042847d1676))) (q (q (w 0x274438a40a5805a 0x21ec3c7826d0106 0x2c405283370c62 0x1c8402e80610262) (w 0x6403b87050e82 0x2c2030c4a70ea2 0x1c140168131022e 0x18603080ef00c2)) (q (w 0xb400c80c30091 0x247203bc061099e 0x105403e834b0a8a 0x2cfc4ff8a3d0bde) (w 0x640028a630382 0x1514119407d899e 0x7f443687c1123a 0x19a400483490696)))))) (q (q (q (q (q (w 0x133c04b829904f6 0x6451b8a57036a 0x133c2798174814b 0x456016804881df) (w 0x186c42e84f50349 0x9c1134117899e 0x3042fd81e90c2e 0x1a5c04680790106)) (q (w 0x1c54267802d0032 0x1c9a013c4a70dce 0x69451e869503a6 0x186c013885d022e) (w 0x133c2538019022a 0x1d04382806100ee 0x9e0a280008033 0x12a418d83110031))) (q (q (w 0x25442bf88b680c3 0x20e41a800a80ef 0x2a060c4cf0075 0x15e4005411b84f6) (w 0x4962be800a823b 0x2a093c5650015 0x159c00541338ac6 0x4e6267800a826b)) (q (w 0x2a09dc7dd0015 0x10440054145881e 0x54e209800a829b 0x2a0aac5770015) (w 0x2544005415b921e 0x57e356800a82bb 0x2a0b1c7a70015 0x1a8400541659266)))) (q (q (q (w 0x5d64a9800a82db 0x2a0bec6690015 0x2714005417f9312 0x62e3f6800a8303) (w 0x2a0c6c9370015 0x177c0054193950a 0x65e481800a832b 0x2a0cdcac30015)) (q (w 0x2c0c00541a99636 0x6c64cc800a835f 0x2a0d9c9ff0015 0x2dac00541b792d6) (w 0x71659f800a8377 0x2a0e3cb5f0015 0x3cc00541cd93a6 0x73e248800a81e7))) (q (q (w 0x2a0e8c61b0015 0x22dc00541dd874a 0x7962f7800a83c7 0x2a0f5c8a30015) (w 0x1c3c00541ed8dce 0x15e02b800a83f3 0x2a00ec01d0015 0xec00540b7816e)) (q (w 0x25e04b800a8077 0x2a0abc1570015 0x2bc00540ad815a 0x29e053800a815f) (w 0x2a061c0c30015 0x28dc00541098212 0x16e02d800a83fb 0x2a089c1130015))))) (q (q (q (q (w 0x1f400542058872 0x296052800a80fb 0x2a077c0ef0015 0x640054117822e) (w 0x186030800a8033 0x2a03bc0770015 0xb1401b400b8182 0x48c15a40c18e42)) (q (w 0x81e0d181a1053a 0x25ca104cb7d0ed1 0x4e4388420b8e22 0x83e2f18a54841b) (w 0x5be0f7816f13d1 0x84604881c1046d 0x42096c25f0259 0x129c20140118486))) (q (q (w 0x16f4024421787a2 0x401e80e50a1e 0x8404f8217094e 0xac08c801b0046) (w 0x34420a842b1482 0x1240728000842f 0xac08c809f10ee 0x85c25384150856)) (q (w 0x5b2072c0d11482 0x2cc1e84217852a 0x459082170a22 0x4532803d031e) (w 0x6c20a80e5031e 0x46404f80210046 0x4200dc02b01a2 0x1c14363876d10aa)))) (q (q (q (w 0x12bc255801a8023 0xf607880ec8037 0x68c16b8ad90405 0x2ce05584b0813f) (w 0x7ec0db8a470745 0x8d2068c139041a 0xa940b340e584ae 0x3b63cc85ff0676)) (q (w 0xa6409180610509 0xe5c08b89a08233 0x5f41a4834b0302 0x129c05581c50232) (w 0x70c0b181d90272 0xc00280db0382 0x129408c81c482cf 0x76409c81670316))) (q (q (w 0x36c0e1800502c6 0x7140f280a48233 0x3ba052c1390366 0x46c005816d151a) (w 0x2dc4f781a5045a 0xb40f680a5000e 0x281405584c7094e 0x36c0b181d90272)) (q (w 0x143c24540a58232 0x2ac06189a113de 0x69402a86aa816f 0x2dc00380ad003e) (w 0x4e405584a7005a 0x2940df816303b2 0x14ac0ae401f81b6 0x6e4157812300a2))))))) (q (q (q (q (q (q (w 0xeac1a6895f0106 0x44c10540518272 0x6cc016815d11fa 0x1c0e2841500a2) (w 0xdec1b0839702fa 0x7341a6835d06ee 0x7c09c83ab015e 0x57c02d861280a3)) (q (w 0x4e402883ab015e 0x241ca819680b7 0x67c5568509004a 0xdaa052c1390a66) (w 0x51425383970006 0xd2400f83ab039a 0xdaa057c13900a2 0x289425388c70156))) (q (q (w 0xd2400f83ab0106 0x2bc03b813900a2 0x2ac05240af80b6 0xeac0e68083015e) (w 0x4e40288349003e 0x129c1cb405180b6 0xeac0e68051000e 0x2a1a028c02d0272)) (q (w 0xd744cf405b888a 0x12942cb8196814b 0x4e402d813302ba 0xa1202dc02d003e) (w 0x9401185990572 0x65c030810f000a 0x6940be8a8706d6 0x4e401d88fd094a)))) (q (q (q (w 0x22011c05b003e 0x574543836902a6 0x29448e83470046 0x154016801f0272) (w 0x247201dc05102ea 0x4e401d834b094e 0x45c11a89a08077 0xc50780250a8a)) (q (w 0x7c055836b032e 0xd2c0c684a70692 0x14401d850f005a 0x2ac54340258272) (w 0xb400f802302ba 0x1c1004023804a 0x48c4b981c50186 0x293c0be81d3045a))) (q (q (w 0x257c1bd8361031a 0xb400f8139068e 0x14401d82130a1e 0x129c0114007804a) (w 0x6d40724007800e 0x8e01580b2803f 0x7fc0fa8ad90011 0x21fc4ef81a4804b)) (q (w 0x69201dc1fb0d16 0x67c021405183e2 0x1560a6834c8087 0x20bc0b2802513f5) (w 0x32c1708203056e 0x960cf81a1005e 0x1c5401280990e09 0xbc0ab87410ea2))))) (q (q (q (q (w 0x9600a806f0056 0x10143c68437021d 0x1da431e80310cd6 0x1c1421684a906aa) (w 0x1b82018c0ab0ebe 0x10fc23e8663009a 0x1d7c1db83550962 0xe2026c16108aa)) (q (w 0xab4585807100ea 0x17fc315871511ae 0x10fc098866313a2 0xe202dc2fd1036) (w 0x235c1568b0b007e 0xe62ff862b11e2 0x14e406380cf0671 0x1d0432b84d7081a))) (q (q (w 0x43c0c386050996 0x1bdc1f086c70912 0x12ec3ec84b7080a 0x19dc342843d11d6) (w 0xd4c1ad80390cc6 0x13434b876900b6 0x2ac3af803100ba 0x1dcc0d3801505fa)) (q (w 0x7642d18455035e 0x16e0ea80250e42 0x23455a8711123d 0x67c3b5805b14ee) (w 0x167c0d780150a6a 0x1cd202dc1d503b2 0x16c10680070326 0x6bc2d1859f02aa)))) (q (q (q (w 0x14d405581d903aa 0x13e4082405b802a 0x44257805e80e3 0x20443a082610d8e) (w 0xe1c07881e70472 0x439a88550dc2 0x1dac29a875f0e2a 0x21c36340118e42)) (q (w 0x8c412982550e82 0x2ac3b4801103f6 0x41c02640118ee6 0x12a434b847d0e0a) (w 0x1340aa8010809b 0x2ac01281af0b3e 0x16c038876b002a 0x1c8442a8a0c8023))) (q (q (w 0x3c452f871500bf 0xbc43a087210dc2 0x168a043c2ed05c2 0x16c03880870022) (w 0x46055875f002a 0x135c07881110269 0x1cd442a86e1084e 0x2ac3af87150002)) (q (w 0x62c26587210ed6 0x943b5804d0b2e 0x140427680ab00e2 0x16c00881df1062) (w 0x1d446b404d802a 0x23ac33b85ff0072 0x5ec0c387050dee 0x17c1a087410d8e)))))) (q (q (q (q (q (w 0x437080f108ba 0xbf4055875f0ed2 0xe638a88550e42 0x1e422b805d0125) (w 0xe425486970e0a 0x1c5402680450ee6 0x1c8427681df1062 0x1c43b580250022)) (q (w 0x67c0d0801500b6 0x272008c0ab0ebe 0x9627e84c708ee 0x8e43fd89210aa1) (w 0x3c415588110c52 0x1d043908855010a 0x16a201cc6e108ba 0x6bc3b9899d0336))) (q (q (w 0x2ac3af803905c2 0x443b6827109fa 0xf1c39340398e2a 0x58c0e988fd12f6) (w 0x13f405581050272 0x1da40008038808b 0x114008876d004a 0x12ea012c0110eda)) (q (w 0x1b84042845d11ba 0x131c1d787690392 0xa42a6872107a6 0x1d0401282570d1a) (w 0x443b6827109fa 0x29a008c0ab0ebe 0x524079402582e2 0x652014c165005e)))) (q (q (q (w 0xeac1a640398272 0x6940aa84f703ea 0x4e4008818b12e6 0x960488024808b) (w 0x4e40828859024d 0xaa4155826d034e 0x1ca026c6270f3e 0x2a453e405b81d6)) (q (w 0x1ce04f80ca80e3 0x1d603b812503c5 0x2c07b80b50349 0x4425781c70272) (w 0x1dc10a804280ef 0x1fc1028011034a 0x11743b886e10002 0x12b43af876908b6))) (q (q (w 0x1a2021c4550952 0x1c40ce4069862e 0x19c098803a80e3 0x42201dc8d711e2) (w 0x6ac01e4087837e 0x2360ac81ea807b 0x1da00cc4a90031 0x2ac0ee407780fe)) (q (w 0x198c2ff803a8127 0x27aa04cc0fb087e 0x5fc0ad82d70c5a 0x27e0c28018813b) (w 0x81c1a48a610269 0x9ac0ed8587111e 0x372052c4c700de 0x1cc052854f0312))))) (q (q (q (q (w 0x2340f481f50a1a 0x80c01780c30032 0x1403780e70042 0x45425284c70952) (w 0x62002c007043e 0x454037805702b2 0x743e54005800a 0x4540028715037a)) (q (w 0x2e40068140800b 0x2d2006c03f0242 0x4e44b9401d9492 0xfe0d6807a8043) (w 0x15e1e987fb054d 0x1174039c0ab0ebd 0x2b1a03dc7690dc2 0x117c3b8408d8536))) (q (q (w 0x2a600a80a580e6 0x640d281431461 0x1bc002817f005e 0x2340d240058022) (w 0x1840d240af8252 0x1e4009840503f2 0x1b1a009c07306aa 0x1db4401824f00da)) (q (w 0x2bc2fd81cb034a 0x1c5401d81fb011a 0x1d44003876b0026 0x4403984a70e42) (w 0x2a43828005800a 0x1ec2548455014a 0x124a009c6e100fe 0x15c31c4061873e)))) (q (q (q (w 0x15e2918b7b0d6a 0x20a02dc05b05f5 0x24c0d2852b03ee 0x22001c0030376) (w 0x23c0408715010e 0xc038876d021a 0xe25787510272 0x1ad41e9800f1049)) (q (w 0xd545aa876d0a46 0x1d0416780030ed6 0xdc039806f0ea2 0x4c03f8023095e) (w 0x1ef402d40038092 0x1bc0a4810d0052 0xe0118003005e 0xa9c33b87991225))) (q (q (w 0xb3c29186b507a6 0x15ac20281a8801f 0x198c35486df112e 0x25a02dc2cf11b6) (w 0x12bc0558087015a 0x12bc05580d70272 0x12bc05581390dde 0x2fc0f1406d837e)) (q (w 0x1c616781e1080a 0x1e61678b8513ad 0x1c12001c0030ed1 0xfa038c0ab00e2) (w 0x235c2e0813f027a 0x17c2778a5111e2 0x15c3b687330e52 0x1dac02487210e0a)))))))) (q (q (q (q (q (q (q (w 0x2cc1ac83b700e2 0x2ac3af86d7006e 0x19ba01fc0130006 0x13c31e876b009a) (w 0x1c8402b80f10eda 0xfc25787510092 0x1d7c00986d7006e 0x204a01fc0ab0006)) (q (w 0xd3c478816905fe 0x4e4026866d0bf2 0x1a8a026c2c701e2 0x1db2027c6a9052e) (w 0x1654276820f09de 0x1ccc026876b009e 0x3c402480130e0a 0x4e44f9404d858e))) (q (q (w 0x37c1a7876b009f 0xb1c078805782d2 0x15541ea864280bf 0x12dc433842304de) (w 0x1a8c08f82a9054e 0x2ec2f5862b0cd6 0xd4402f86630cba 0xb1c02684af0ea2)) (q (w 0x12439085af01e2 0x4c01f80370e82 0x2ac001875f00fe 0x210c1e48a9c807f) (w 0x1362918b6314aa 0x1c540448b2110e5 0x1c5202fc0fd0256 0x1db439486b10076)))) (q (q (q (w 0xd3c027876b00be 0x2ec00781690632 0x1dc403c87210ee6 0x1fc00980b306b2) (w 0xfc17e80ab0ebe 0x15a007c0030dae 0x1d4439080f10176 0x3c257877100f2)) (q (w 0x2ac3af807f0026 0xc36b803f05fa 0xe4148813a801f 0x13c0e883670796) (w 0x15ac43340398272 0x4ec3cf8405026a 0x19c04a85f91182 0x1d7c02580cd0076))) (q (q (w 0x36400640578156 0x17a42ea87fb01d2 0x215401e86ed0c52 0xe43b580570e2a) (w 0x1c143a083150ee6 0xd643b88721058e 0xc3af80130166 0x3c01f82fd0156)) (q (w 0x9b44098168801b 0x13c0e88195069e 0xe616380f10272 0x19ac0c38391096d) (w 0x37c07f865d0d8e 0xc543b980390ed6 0x1d44390874101e2 0x3c3b8800d095e))))) (q (q (q (q (w 0x4c001875f007e 0x18fa001c7690156 0x16c382400d8076 0x1bc3a084a9022a) (w 0xc03987710e42 0x3440c80f4801f 0x1243b5875106aa 0x129c254802d0e0a)) (q (w 0x3c003877101e2 0xe370800300e6 0xe04550400d802a 0x2ac05e812d0066) (w 0x584011400f8006 0xce055809c805b 0xb400c80690019 0x6603f80030022))) (q (q (w 0xa6c21384590b3d 0x2ac00a81b1011a 0x12016c003023a 0xb400a8005898a) (w 0x1bda01cc07f0006 0x1dcc04289c90636 0xc743a087690e42 0xe40d28013002a)) (q (w 0xc03f80110032 0x64002800c8033 0x262002c07f0006 0xaaa006c71506aa) (w 0x1c1200cc0ed034e 0x2c0014039800a 0x8427680e28077 0xc00980770e2a)))) (q (q (q (w 0xf63a480028043 0x18f433b87990935 0x10b4009803d0eda 0x8201ec4a90ed2) (w 0xbcc007876d0da2 0x6943a08769007a 0x4401c84a90076 0x3e03f80050006)) (q (w 0x8600188d30029 0x8544278aa70a61 0x540178149008e 0xc0088033034a) (w 0x1484111806a8067 0x1db436882bd0062 0x540198029005e 0x10b43b5877306aa))) (q (q (w 0xc00980ab0ebe 0x3c00280210e82 0xe403f80030022 0x8601c84a90ed2) (w 0xd54161893f02d1 0x1d04216876b0e42 0x3c01080ab0ebe 0x1c142548769000a)) (q (w 0x16002830b000a 0xb40d283110029 0x14001807f0022 0x2c03b8044801f) (w 0x3a005c07f002a 0x4dc0064007800e 0x1c1400a876b0ea2 0x12a425380070e42)))))) (q (q (q (q (q (w 0x1d7c0018013001e 0x1b84055800500de 0x9440f8809a8007 0x292456f80f8800b) (w 0x213c1e6887e800f 0x3e1718062801b 0xa003c1f1000d 0x64400140138306)) (q (w 0x1bc02880a28043 0xa6001800104b2 0x2c401580c101a5 0x2cc055875f0e82) (w 0x223402a80088057 0x1d42b88975120e 0x18ac00c402d8272 0x7c1e788408033))) (q (q (w 0x25fc0ef8b488063 0x4e400381a5036a 0xdc400b80c4800f 0x10fc51082ab0976) (w 0x123409f814f0ff6 0x1adc3188639127e 0x5e1628b7b0206 0x29140d282570099)) (q (w 0xdc420d80608067 0x10fc51084bb03e6 0x5c00c86630cee 0x1ccc3b88209058a) (w 0x1d043b4872100ba 0x2ac3af80030002 0x54011802b02a2 0xc8402440178e0a)))) (q (q (q (w 0x140d24019802e 0x2cc00180010062 0x2cc00c80070032 0x218a002c0030002) (w 0x40c180290066 0x5c00280b30006 0xfa401a40058032 0x174104876d0f7e)) (q (w 0x2c4002875f0006 0x1da4055801700de 0x1c1400b80030306 0x5cc0014005802a) (w 0x5e09c81d0800f 0x25c03e81b503f9 0x12bc00b806d0156 0x660018001000a))) (q (q (w 0x8e00181010215 0x9d424f842903f1 0xa600c804914fa 0x1e01480070009) (w 0x40248a450655 0x5cc00380190006 0x23ca003c0050006 0x13bc1aa85950f72)) (q (w 0x1d443b5876d0182 0x742014c741006e 0x12bc3af80290996 0x10c00380ab0032) (w 0x1a0a011c0050046 0x145c479838d0082 0x7c429583550996 0x1d443b5876d003a))))) (q (q (q (q (w 0x1d7c0018001006e 0x6400284af0156 0x2bbc0d28769000e 0x1400180010202) (w 0x1e940bb401d8046 0x1d0401b876b0eda 0x132c0e7856b0006 0x6400380430052)) (q (w 0x2ac3af8005095e 0x1243b48023003a 0x54002800302f2 0x401680b2800b) (w 0x86c05040078006 0x6940f7825113d2 0xc0008031000e 0x1406880b3000a))) (q (q (w 0x692003c0030002 0xc000800502de 0x1c9c0488b42802b 0x5400f82571082) (w 0xc00080ab002e 0x19200ac007095e 0x7bc1088009028e 0x1bba00cc08b034a)) (q (w 0x5c00c81b50272 0xc00080ab002a 0x1e00384af000a 0x229c11c86470469) (w 0x11542cf8a5909be 0x81408e82e90632 0x2cc3a0800503a2 0x560018001000e)))) (q (q (q (w 0x6940cc80270f69 0x1400080ab002a 0x1fc00380110006 0x4003800f0016) (w 0x440348003000a 0x1e002807f000e 0x6c0a580e10095 0xa844e8813501aa)) (q (w 0xc0d081a300b2 0x3e10a81ca8017 0x36005800d0349 0xcc406a85b90269) (w 0x24053813b0c12 0x2c3458095079a 0x340ab804b033e 0x1400180010166))) (q (q (w 0x5ac4e84015800e 0x20b40f5401780b2 0x3c001802f145e 0x5c04581a503de) (w 0x22c012868a801f 0x1c00a8017001e 0x3e0018001000a 0xc000800d0165)) (q (w 0xc6c007400d800a 0x3c18b81a5000a 0x50c0534015800a 0x55c025868b012a) (w 0x1c00780b3002a 0x5cc0018001000a 0x1e3b48003001e 0x3e003830f0009))))))) (q (q (w 0xc440078ae90349 0x1400380030002 0x4d4029812e801f 0x2ae406a80c903ae) (w 0x2409d89d11062 0x441758253050e 0x3c025800d0016 0xc54037807f0166)) (w 0x400280070026 0xc00381790006 0x404f80028003 0xc01080008007))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h45 h55 h59 h61 h80 h94 h95 h109 h117 h119 h123 h125 h128
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3997 u45 45) u109 109)
  have u81 := (R (R Z3998 u45 45) u109 109)
  have u33 := (R (R Z4083 u45 45) u109 109)
  have u97 := (R (R Z4084 u45 45) u109 109)
  have u50 := (R (R Z4125 u45 45) u109 109)
  have u114 := (R (R Z4126 u45 45) u109 109)
  have good : Claims4 f s2083882 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R Z1070 u81 81),Z2062,Z3488⟩,⟨Z330,Z1277,Z2270,Z3787⟩,⟨Z544,(R u61 Z1467 61),Z2693,Z3969⟩,⟨(R u80 Z814 80),(R u98 Z1837 98),Z3003,Z4157⟩⟩,⟨⟨(R u65 Z128 65),Z1130,(R u34 Z2134 34),Z3560⟩,⟨Z352,(R u94 (R u82 Z1332 82) 94),(R Z2378 u109 109),Z3854⟩,⟨(R Z590 u16 16),(R u94 Z1539 94),(R (R Z2778 u50 50) u53 53),(R (R Z4040 u45 45) u109 109)⟩,⟨(R u82 Z907 82),(R u34 Z1917 34),(R (R Z3120 u123 123) u128 128),(R u82 Z907 82)⟩⟩,⟨⟨(R u1 Z207 1),Z1191,(R (R Z2196 u47 47) u59 59),Z3635⟩,⟨(R u1 Z421 1),Z1399,(R u111 (R u80 Z2465 80) 111),Z3903⟩,⟨(R Z643 u45 45),(R u34 Z1720 34),(R (R Z2884 u55 55) u64 64),(R (R Z4069 u45 45) u109 109)⟩,⟨Z962,Z1985,Z3318,Z962⟩⟩,⟨⟨Z288,Z1225,Z2235,Z3722⟩,⟨Z498,Z1429,Z2630,(R (R Z3930 u45 45) u109 109)⟩,⟨Z724,Z1780,Z2958,Z4115⟩,⟨(R u82 Z1010 82),Z2025,Z3395,(R u82 Z1010 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u18 Z1083 18),Z2068,Z3496⟩,⟨Z336,(R Z1286 u81 81),Z2341,Z3813⟩,⟨Z550,(R u94 Z1481 94),(R Z2699 u114 114),Z3975⟩,⟨(R u80 Z818 80),(R u98 Z1841 98),(R Z3017 u114 114),Z4166⟩⟩,⟨⟨Z141,(R (R Z1154 u31 31) u55 55),(R u98 Z2148 98),Z3578⟩,⟨(R u80 Z384 80),(R (R Z1364 u31 31) u59 59),(R u127 (R u111 Z2418 111) 127),Z3864⟩,⟨(R u80 Z608 80),(R u94 Z1546 94),(R u117 Z2787 117),Z4047⟩,⟨Z934,(R u98 Z1936 98),(R u63 (R u61 Z3128 61) 63),Z934⟩⟩,⟨⟨(R u65 Z225 65),Z1202,(R u111 Z2203 111),Z3661⟩,⟨(R u65 Z437 65),Z1407,(R u80 Z2479 80),Z3909⟩,⟨Z658,(R u98 Z1736 98),Z2904,Z4076⟩,⟨(R Z966 u81 81),(R u111 Z1993 111),Z3324,(R Z966 u81 81)⟩⟩,⟨⟨Z302,Z1229,Z2252,Z3756⟩,⟨Z513,Z1436,(R (R Z2645 u119 119) u123 123),Z3938⟩,⟨(R u80 Z751 80),Z1792,(R (R Z2964 u123 123) u125 125),(R (R Z4124 u45 45) u109 109)⟩,⟨Z1023,Z2031,Z3437,Z1023⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u94 (R u82 Z1107 82) 94),Z2100,Z3525⟩,⟨Z343,(R u18 Z1303 18),Z2345,Z3826⟩,⟨Z559,(R u94 Z1528 94),(R u117 Z2745 117),Z4017⟩,⟨(R u80 Z822 80),(R u117 Z1881 117),(R (R Z3093 u59 59) u64 64),(R u80 Z822 80)⟩⟩,⟨⟨Z177,(R (R Z1177 u95 95) u119 119),(R u98 Z2157 98),Z3614⟩,⟨(R u80 Z397 80),Z1370,(R u111 (R Z2430 u109 109) 111),Z3872⟩,⟨Z618,(R u94 Z1552 94),Z2795,Z4054⟩,⟨Z948,(R u98 Z1948 98),(R u61 Z3183 61),Z948⟩⟩,⟨⟨(R u65 Z237 65),Z1212,(R u111 Z2214 111),Z3684⟩,⟨(R u65 Z447 65),Z1414,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3917⟩,⟨Z671,Z1751,(R (R Z2910 u119 119) u128 128),(R (R Z4104 u45 45) u109 109)⟩,⟨(R u18 Z981 18),(R Z2007 u119 119),Z3333,(R u18 Z981 18)⟩⟩,⟨⟨Z314,Z1251,Z2257,Z3761⟩,⟨Z522,Z1440,Z2678,Z3946⟩,⟨(R u111 Z765 111),(R u34 Z1800 34),Z2978,(R (R Z4131 u45 45) u109 109)⟩,⟨(R u117 Z1053 117),Z2045,Z3452,(R u117 Z1053 117)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u94 (R u82 Z1119 82) 94),(R u34 Z2119 34),Z3542⟩,⟨Z347,(R u82 Z1323 82),Z2371,Z3831⟩,⟨Z564,(R u94 Z1533 94),(R (R u117 Z2751 117) u125 125),Z4034⟩,⟨(R u80 Z827 80),Z1905,Z3112,(R u80 Z827 80)⟩⟩,⟨⟨(R Z188 u66 66),Z1182,Z2170,Z3618⟩,⟨(R u1 Z411 1),(R (R Z1392 u95 95) u123 123),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3896⟩,⟨Z624,(R (R (R (R Z1630 u16 16) u30 30) u31 31) u64 64),Z2878,Z4063⟩,⟨Z952,(R (R Z1979 u47 47) u55 55),(R u94 Z3221 94),Z952⟩⟩,⟨⟨Z249,Z1217,Z2228,Z3701⟩,⟨Z455,Z1425,(R (R Z2619 u55 55) u59 59),Z3924⟩,⟨(R u94 (R u80 Z700 80) 94),Z1765,(R u61 Z2931 61),Z4111⟩,⟨(R u82 Z1000 82),Z2016,Z3341,(R u82 Z1000 82)⟩⟩,⟨⟨Z320,Z1268,Z2265,Z3771⟩,⟨Z530,Z1445,Z2682,Z3960⟩,⟨(R u80 Z809 80),(R u98 Z1827 98),Z2995,Z4139⟩,⟨Z1063,Z2054,Z3463,Z1063⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1076,Z2063,Z3491⟩,⟨Z331,Z1280,Z2271,Z3791⟩,⟨Z546,(R (R Z1468 u30 30) u31 31),(R Z2695 u114 114),Z3970⟩,⟨(R u80 Z815 80),(R u98 Z1838 98),Z3004,Z4162⟩⟩,⟨⟨(R u65 Z129 65),Z1135,(R u34 Z2135 34),Z3561⟩,⟨Z353,Z1341,(R Z2379 u109 109),Z3858⟩,⟨(R u80 Z597 80),(R u94 Z1541 94),(R u117 Z2781 117),Z4041⟩,⟨(R u82 Z910 82),(R u34 Z1922 34),(R (R Z3122 u123 123) u128 128),(R u82 Z910 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1192,(R u111 Z2197 111),Z3637⟩,⟨(R u1 Z423 1),Z1400,(R u111 Z2466 111),Z3906⟩,⟨Z650,(R u34 Z1723 34),Z2897,Z4070⟩,⟨Z963,(R u111 Z1986 111),Z3319,Z963⟩⟩,⟨⟨(R Z294 u66 66),Z1226,Z2240,Z3724⟩,⟨(R Z510 u66 66),Z1430,(R (R Z2641 u119 119) u123 123),Z3931⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z1781,(R (R Z2959 u123 123) u125 125),Z4120⟩,⟨(R u82 Z1011 82),Z2026,Z3397,(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z1088 18),Z2080,Z3505⟩,⟨Z340,Z1288,Z2342,Z3816⟩,⟨Z554,Z1490,(R u117 Z2732 117),Z3977⟩,⟨(R u80 Z819 80),Z1850,Z3071,(R u80 Z819 80)⟩⟩,⟨⟨(R Z164 u2 2),(R (R Z1155 u31 31) u55 55),(R u98 Z2151 98),Z3579⟩,⟨(R u80 Z388 80),(R (R Z1366 u31 31) u59 59),(R u127 (R u111 Z2425 111) 127),Z3866⟩,⟨(R u80 Z609 80),(R u94 Z1547 94),(R u117 Z2788 117),Z4048⟩,⟨Z935,(R u98 Z1937 98),(R u63 (R u61 Z3137 61) 63),Z935⟩⟩,⟨⟨(R u65 Z231 65),Z1208,Z2205,Z3670⟩,⟨(R u65 Z440 65),Z1410,Z2488,Z3912⟩,⟨(R Z666 u109 109),(R u98 Z1739 98),(R (R Z2906 u119 119) u128 128),Z4077⟩,⟨(R Z967 u81 81),(R u111 Z1995 111),Z3325,(R Z967 u81 81)⟩⟩,⟨⟨Z308,Z1230,Z2253,Z3758⟩,⟨Z517,Z1437,(R (R Z2646 u119 119) u123 123),Z3940⟩,⟨(R u111 (R u80 Z754 80) 111),(R Z1794 u97 97),Z2965,(R (R Z4127 u45 45) u109 109)⟩,⟨Z1037,Z2040,Z3439,Z1037⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1109 82),Z2106,Z3536⟩,⟨Z344,(R u82 Z1316 82),(R Z2354 u45 45),Z3828⟩,⟨Z560,(R u94 Z1529 94),(R (R (R u117 Z2747 117) u119 119) u125 125),Z4019⟩,⟨(R u80 Z823 80),(R u117 Z1888 117),(R (R Z3094 u59 59) u64 64),(R u80 Z823 80)⟩⟩,⟨⟨Z184,(R (R Z1179 u95 95) u119 119),(R u98 Z2160 98),Z3615⟩,⟨(R u80 Z399 80),Z1381,Z2435,Z3874⟩,⟨Z619,Z1606,(R Z2805 u114 114),(R (R Z4055 u45 45) u109 109)⟩,⟨Z949,(R u98 Z1950 98),(R u61 Z3185 61),Z949⟩⟩,⟨⟨(R u65 Z238 65),Z1213,(R Z2220 u123 123),Z3686⟩,⟨(R u65 Z449 65),Z1421,Z2594,Z3918⟩,⟨(R (R Z694 u16 16) u30 30),Z1754,Z2912,Z4105⟩,⟨(R u82 Z997 82),Z2011,Z3335,(R u82 Z997 82)⟩⟩,⟨⟨Z315,(R Z1260 u17 17),Z2258,Z3762⟩,⟨Z524,Z1441,Z2679,Z3949⟩,⟨(R u80 Z804 80),(R u34 Z1801 34),(R Z2990 u50 50),(R (R Z4132 u45 45) u109 109)⟩,⟨Z1057,Z2047,Z3458,Z1057⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u94 (R u82 Z1120 82) 94),(R u34 Z2122 34),Z3543⟩,⟨Z348,(R u94 (R u82 Z1325 82) 94),Z2374,Z3832⟩,⟨Z565,(R u94 Z1534 94),(R (R (R u117 Z2752 117) u119 119) u125 125),Z4035⟩,⟨(R u80 Z828 80),(R u34 Z1910 34),Z3117,(R u80 Z828 80)⟩⟩,⟨⟨Z194,Z1184,(R (R Z2191 u47 47) u59 59),Z3619⟩,⟨(R u1 Z414 1),(R (R Z1393 u95 95) u123 123),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3897⟩,⟨Z626,(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R Z2880 u55 55) u64 64),Z4064⟩,⟨Z953,(R (R Z1982 u47 47) u55 55),(R u94 Z3223 94),Z953⟩⟩,⟨⟨Z261,Z1218,Z2229,Z3706⟩,⟨Z460,Z1426,(R (R Z2620 u55 55) u59 59),Z3925⟩,⟨(R u94 (R u80 Z709 80) 94),Z1766,Z2946,Z4112⟩,⟨(R u82 Z1007 82),Z2019,Z3352,(R u82 Z1007 82)⟩⟩,⟨⟨Z323,Z1271,Z2266,Z3773⟩,⟨Z531,Z1446,Z2690,Z3964⟩,⟨(R u80 Z811 80),(R u98 Z1828 98),Z2997,Z4154⟩,⟨(R u117 Z1064 117),Z2056,Z3464,(R u117 Z1064 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1077 18),Z2064,Z3493⟩,⟨Z332,(R Z1282 u81 81),Z2275,Z3792⟩,⟨Z547,(R u94 Z1478 94),(R Z2696 u114 114),(R (R Z3971 u45 45) u109 109)⟩,⟨(R u80 Z816 80),(R u98 Z1839 98),(R Z3015 u114 114),Z4163⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1151 u31 31) u55 55),(R u34 Z2137 34),Z3572⟩,⟨(R Z377 u16 16),Z1349,(R u127 (R u111 Z2414 111) 127),Z3860⟩,⟨(R u80 Z598 80),(R u94 Z1542 94),(R u117 Z2782 117),Z4044⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1923 34),(R Z3123 u128 128),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨(R u1 Z212 1),Z1197,Z2198,Z3639⟩,⟨(R u1 Z424 1),Z1401,(R u111 (R u80 Z2468 80) 111),Z3907⟩,⟨Z652,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2898,Z4073⟩,⟨(R Z964 u81 81),Z1988,Z3321,(R Z964 u81 81)⟩⟩,⟨⟨(R Z298 u66 66),Z1227,Z2242,Z3729⟩,⟨(R Z511 u66 66),Z1432,(R (R Z2642 u119 119) u123 123),Z3934⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z1789,(R (R Z2960 u123 123) u125 125),Z4122⟩,⟨(R u82 Z1012 82),Z2028,Z3399,(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u18 Z1089 18),(R (R Z2089 u33 33) u45 45),Z3517⟩,⟨Z341,(R u18 Z1290 18),Z2343,Z3817⟩,⟨Z555,(R (R Z1499 u95 95) u125 125),(R u117 Z2733 117),Z3979⟩,⟨(R u80 Z820 80),Z1852,Z3091,(R u80 Z820 80)⟩⟩,⟨⟨Z172,Z1156,(R u98 Z2152 98),Z3591⟩,⟨(R u80 Z394 80),(R (R Z1367 u31 31) u59 59),(R u127 (R u111 Z2427 111) 127),Z3868⟩,⟨(R u80 Z610 80),(R u94 Z1548 94),Z2793,Z4049⟩,⟨Z937,(R u98 Z1942 98),(R u61 (R (R Z3149 u45 45) u53 53) 61),Z937⟩⟩,⟨⟨(R u65 Z232 65),Z1210,(R u111 Z2207 111),Z3680⟩,⟨(R u65 Z443 65),Z1412,(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z3914⟩,⟨(R Z667 u109 109),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2907 u119 119) u128 128),Z4078⟩,⟨(R Z969 u81 81),(R u111 Z1999 111),Z3327,(R Z969 u81 81)⟩⟩,⟨⟨Z309,Z1235,Z2254,Z3759⟩,⟨Z518,Z1438,Z2647,Z3944⟩,⟨(R u111 (R u80 Z757 80) 111),(R Z1795 u97 97),Z2966,(R (R Z4129 u45 45) u109 109)⟩,⟨(R (R Z1048 u17 17) u53 53),Z2041,Z3445,(R (R Z1048 u17 17) u53 53)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u94 (R u82 Z1113 82) 94),(R (R Z2112 u97 97) u109 109),Z3539⟩,⟨Z345,(R u94 (R u82 Z1319 82) 94),Z2367,Z3829⟩,⟨Z561,(R u94 Z1530 94),(R (R (R u117 Z2748 117) u119 119) u125 125),(R (R Z4024 u45 45) u109 109)⟩,⟨(R u80 Z825 80),(R u117 Z1894 117),(R (R Z3096 u59 59) u64 64),(R u80 Z825 80)⟩⟩,⟨⟨Z185,(R (R Z1180 u95 95) u119 119),(R u98 Z2161 98),Z3616⟩,⟨Z402,(R (R Z1389 u95 95) u123 123),(R (R Z2456 u47 47) u64 64),Z3875⟩,⟨Z620,(R (R (R Z1628 u30 30) u31 31) u64 64),Z2859,Z4056⟩,⟨Z950,Z1955,(R (R Z3203 u30 30) u64 64),Z950⟩⟩,⟨⟨(R u65 Z239 65),Z1214,Z2223,Z3688⟩,⟨(R u65 Z450 65),Z1423,(R (R Z2615 u55 55) u59 59),Z3919⟩,⟨(R (R Z695 u16 16) u30 30),Z1763,(R u61 Z2919 61),Z4108⟩,⟨(R u82 Z998 82),Z2013,Z3337,(R u82 Z998 82)⟩⟩,⟨⟨Z317,Z1262,Z2259,Z3763⟩,⟨Z525,Z1442,Z2680,Z3950⟩,⟨(R u80 Z806 80),(R u34 Z1813 34),Z2992,Z4135⟩,⟨(R u117 Z1058 117),Z2051,Z3460,(R u117 Z1058 117)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u82 Z1121 82),(R u34 Z2126 34),Z3545⟩,⟨Z350,(R u82 Z1329 82),Z2375,Z3848⟩,⟨(R Z587 u16 16),(R u94 Z1535 94),Z2753,Z4038⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1911 34),(R (R Z3118 u123 123) u128 128),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩,⟨⟨(R u1 Z195 1),Z1187,(R (R Z2193 u47 47) u59 59),Z3620⟩,⟨(R u1 Z417 1),Z1394,(R u111 Z2462 111),Z3900⟩,⟨Z630,(R u94 (R u80 Z1644 80) 94),(R (R Z2881 u55 55) u64 64),Z4067⟩,⟨Z960,(R (R Z1983 u47 47) u55 55),(R (R Z3224 u125 125) u128 128),Z960⟩⟩,⟨⟨(R Z270 u2 2),Z1223,Z2230,Z3716⟩,⟨Z471,Z1427,Z2623,Z3928⟩,⟨(R u94 (R u80 Z713 80) 94),Z1778,Z2947,Z4113⟩,⟨(R u82 Z1008 82),Z2020,Z3378,(R u82 Z1008 82)⟩⟩,⟨⟨Z328,Z1273,Z2268,Z3774⟩,⟨Z541,Z1447,Z2691,Z3965⟩,⟨(R u80 Z812 80),(R u98 Z1829 98),Z2998,Z4155⟩,⟨(R u117 Z1065 117),Z2059,Z3465,(R u117 Z1065 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u18 Z1082 18),Z2067,Z3495⟩,⟨Z333,(R Z1285 u81 81),Z2329,Z3810⟩,⟨Z548,(R u94 Z1479 94),(R Z2697 u114 114),Z3972⟩,⟨(R u80 Z817 80),(R u98 Z1840 98),(R Z3016 u114 114),Z4164⟩⟩,⟨⟨Z139,(R (R Z1153 u31 31) u55 55),(R u98 Z2145 98),Z3575⟩,⟨(R Z378 u16 16),(R (R Z1363 u31 31) u59 59),(R u127 (R u111 Z2416 111) 127),Z3861⟩,⟨(R u80 Z603 80),(R u94 Z1545 94),(R u117 Z2783 117),Z4046⟩,⟨Z917,(R u98 Z1932 98),(R u63 (R u61 Z3125 61) 63),Z917⟩⟩,⟨⟨(R u1 Z213 1),Z1200,(R u111 Z2201 111),Z3641⟩,⟨(R u1 Z426 1),Z1404,(R u111 (R u80 Z2470 80) 111),(R (R Z3908 u45 45) u109 109)⟩,⟨Z656,(R u98 Z1735 98),Z2901,Z4075⟩,⟨(R Z965 u81 81),(R u111 Z1989 111),Z3323,(R Z965 u81 81)⟩⟩,⟨⟨Z300,Z1228,Z2247,Z3745⟩,⟨Z512,Z1433,(R Z2643 u119 119),Z3936⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z1791,(R (R Z2961 u123 123) u125 125),Z4123⟩,⟨Z1021,Z2029,Z3412,Z1021⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1103 82),Z2093,Z3524⟩,⟨Z342,(R u18 Z1297 18),Z2344,Z3823⟩,⟨Z558,(R u94 Z1527 94),(R u117 Z2736 117),Z3980⟩,⟨(R u80 Z821 80),(R (R (R Z1877 u33 33) u45 45) u53 53),(R (R Z3092 u59 59) u64 64),(R u80 Z821 80)⟩⟩,⟨⟨Z173,(R Z1176 u95 95),(R u98 Z2154 98),Z3613⟩,⟨(R u80 Z396 80),Z1369,(R u127 (R u111 Z2428 111) 127),Z3869⟩,⟨Z615,(R u94 Z1551 94),Z2794,Z4053⟩,⟨(R Z941 u17 17),(R u98 Z1943 98),Z3177,(R Z941 u17 17)⟩⟩,⟨⟨(R u65 Z233 65),Z1211,(R u111 Z2209 111),Z3683⟩,⟨(R u65 Z446 65),Z1413,(R u117 Z2525 117),Z3916⟩,⟨(R Z668 u109 109),Z1746,(R (R Z2909 u119 119) u128 128),Z4103⟩,⟨Z970,(R u111 Z2002 111),Z3328,Z970⟩⟩,⟨⟨Z310,Z1247,Z2255,Z3760⟩,⟨Z519,Z1439,Z2652,Z3945⟩,⟨(R u111 (R u80 Z759 80) 111),(R Z1796 u97 97),Z2977,(R (R Z4130 u45 45) u109 109)⟩,⟨Z1051,Z2043,Z3449,Z1051⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u82 Z1115 82),(R (R Z2115 u97 97) u109 109),Z3540⟩,⟨Z346,(R u82 Z1322 82),Z2369,Z3830⟩,⟨Z563,(R u94 Z1532 94),(R (R (R u117 Z2750 117) u119 119) u125 125),Z4030⟩,⟨(R u80 Z826 80),(R (R Z1900 u97 97) u109 109),Z3111,(R u80 Z826 80)⟩⟩,⟨⟨Z186,(R (R Z1181 u95 95) u119 119),(R u98 Z2163 98),Z3617⟩,⟨(R u1 Z408 1),(R (R Z1390 u95 95) u123 123),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3881⟩,⟨Z621,(R (R (R (R Z1629 u16 16) u30 30) u31 31) u64 64),Z2875,Z4062⟩,⟨Z951,Z1958,Z3220,Z951⟩⟩,⟨⟨Z244,Z1215,Z2224,Z3697⟩,⟨(R u65 Z452 65),Z1424,(R (R Z2616 u55 55) u59 59),Z3923⟩,⟨(R (R Z697 u16 16) u30 30),Z1764,(R u61 Z2930 61),Z4110⟩,⟨(R u82 Z999 82),Z2014,Z3339,(R u82 Z999 82)⟩⟩,⟨⟨Z318,Z1265,Z2261,Z3764⟩,⟨Z529,Z1443,Z2681,(R (R Z3951 u45 45) u109 109)⟩,⟨(R u80 Z808 80),(R u98 Z1826 98),Z2994,Z4137⟩,⟨(R u117 Z1059 117),Z2053,Z3462,(R u117 Z1059 117)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1129,(R u34 Z2128 34),Z3559⟩,⟨Z351,(R u94 (R u82 Z1331 82) 94),(R Z2377 u109 109),Z3849⟩,⟨(R Z588 u16 16),(R u94 Z1536 94),(R (R Z2776 u50 50) u53 53),Z4039⟩,⟨(R u82 Z906 82),(R u34 Z1916 34),(R (R Z3119 u123 123) u128 128),(R u82 Z906 82)⟩⟩,⟨⟨(R u1 Z205 1),Z1190,(R (R Z2195 u47 47) u59 59),Z3632⟩,⟨(R u1 Z420 1),Z1395,(R u111 Z2463 111),Z3901⟩,⟨Z632,(R u94 (R u80 Z1646 80) 94),(R (R Z2883 u55 55) u64 64),Z4068⟩,⟨Z961,(R (R Z1984 u47 47) u55 55),Z3317,Z961⟩⟩,⟨⟨Z275,Z1224,Z2233,Z3719⟩,⟨(R Z483 u2 2),Z1428,Z2624,Z3929⟩,⟨(R u94 Z716 94),Z1779,Z2948,(R (R Z4114 u45 45) u109 109)⟩,⟨(R u82 Z1009 82),Z2021,Z3385,(R u82 Z1009 82)⟩⟩,⟨⟨Z329,Z1274,Z2269,Z3784⟩,⟨Z542,(R u61 Z1466 61),Z2692,Z3966⟩,⟨(R u80 Z813 80),(R u98 Z1836 98),Z3001,Z4156⟩,⟨(R u117 Z1069 117),Z2061,Z3467,(R u117 Z1069 117)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
