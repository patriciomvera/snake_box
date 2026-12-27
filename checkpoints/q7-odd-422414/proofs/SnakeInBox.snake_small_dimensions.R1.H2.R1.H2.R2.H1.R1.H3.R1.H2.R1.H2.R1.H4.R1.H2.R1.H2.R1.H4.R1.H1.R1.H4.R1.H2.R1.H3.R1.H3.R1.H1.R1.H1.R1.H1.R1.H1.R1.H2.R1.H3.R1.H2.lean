import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2563650 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 15906218155) (lf 132506252353743) (lf 16712016057)) (node (lf 14027071633) (lf 12685058227) (lf 53332287348821) (lf 3375425)) (node (lf 85232590957988797898440714) (lf 102816283967642) (lf 6510338139) (lf 3277173)) (node (lf 10846928735012546469894) (lf 1663051) (lf 129758144512202) (lf 128655075131446))) (node (node (lf 11208417415) (lf 3288719405) (lf 12470404365078758055954) (lf 3350935)) (node (lf 14161240211) (lf 1396146674501730326) (lf 123709622509769) (lf 3490127)) (node (lf 121508719730843) (lf 4094042145) (lf 15101305041) (lf 3539327)) (node (lf 1384489) (lf 129207314768011) (lf 1974385) (lf 126457662455886))) (node (node (lf 1155211) (lf 132503030800529) (lf 6241820755) (lf 3490079)) (node (lf 5838659603) (lf 66524279136297) (lf 51133398212635) (lf 3342685)) (node (lf 1318945) (lf 56630151012359) (lf 128108608643271) (lf 100065759117336)) (node (lf 15637749897) (lf 14832771277) (lf 134706483716307) (lf 136354072559706))) (node (node (lf 13892722823) (lf 102816619585683) (lf 47834326425623) (lf 3522863)) (node (lf 84122774184073) (lf 33539064487979) (lf 53332555767837) (lf 3391851)) (node (lf 123705863905425) (lf 7047028807) (lf 136905372803303) (lf 126454307012636)) (node (lf 102815948431499) (lf 53331750412365) (lf 136905641074869) (lf 136355548954736)))) (node (node (node (lf 9799024774) (lf 15906349229) (lf 123709085524113) (lf 2040049)) (node (lf 1812127763) (lf 12416622741) (lf 53332287348761) (lf 3522881)) (node (lf 120407060603019) (lf 4094124061) (lf 6376087639) (lf 3375481)) (node (lf 96218610196615) (lf 50033081278475) (lf 1941613) (lf 113262180548666))) (node (node (lf 84122371432583) (lf 62125695688721) (lf 118211795902611) (lf 3547567)) (node (lf 99516071190675) (lf 828762948696850582) (lf 119311441666201) (lf 3342675)) (node (lf 121508719730829) (lf 175925887369248) (lf 63229100089443) (lf 100065222246416)) (node (lf 3825606697) (lf 1053962173398212746) (lf 1657386792527724592) (lf 136353267253326))) (node (node (lf 1663115) (lf 63225610018867) (lf 7852499029) (lf 3227941)) (node (lf 84023517546404981246148614) (lf 8120639529) (lf 12765570287405265141786) (lf 3490145)) (node (lf 2214797329) (lf 127008023060679) (lf 127558852821190) (lf 119856968712216)) (node (lf 58827026571307) (lf 8707854109071898132620) (lf 134156727894226) (lf 131956428636256))) (node (node (lf 95667176423558) (lf 837769598330101906) (lf 12617996332616565440534) (lf 3326259)) (node (lf 7969822190145161576596) (lf 1414163272303001642) (lf 123709890978005) (lf 3309933)) (node (lf 1417385) (lf 5973286921) (lf 136904835915945) (lf 136349911810076)) (node (lf 129204361715851) (lf 62128917192783) (lf 136355885252788) (lf 129204361715851)))) (node (node (node (lf 4764917767) (lf 1360113478899417126) (lf 8855446076609906933904) (lf 3162371)) (node (lf 10134659219) (lf 9002857885867424759956) (lf 53332287332377) (lf 3227973)) (node (lf 837755303000948874) (lf 103916399665309) (lf 778319) (lf 3219847)) (node (lf 127004935774343) (lf 120410416455883) (lf 1639371844329504812) (lf 126456320278586))) (node (node (lf 110512261243017) (lf 7583703081) (lf 133605361377491) (lf 3490065)) (node (lf 954862087519248530) (lf 101167352037526) (lf 123709622395033) (lf 3539287)) (node (lf 8117414157133615939724) (lf 1745097) (lf 15705358563) (lf 123154966773776)) (node (lf 12416524455) (lf 7315497035) (lf 16175145137) (lf 128657222615126))) (node (node (lf 9887797121271134789642) (lf 11289668611578937106450) (lf 14295916693) (lf 3162407)) (node (lf 118207768879239) (lf 101717107875993) (lf 990912328639266970) (lf 3260771)) (node (lf 6509830161) (lf 118211393151111) (lf 127008761233574) (lf 131951596797976)) (node (lf 58827026554891) (lf 1504253957957607494) (lf 2007157) (lf 128658296356966))) (node (node (lf 1187857) (lf 1482805) (lf 118211661586583) (lf 3473719)) (node (lf 1269787) (lf 103916399648939) (lf 121510733389981) (lf 3457393)) (node (lf 1368103) (lf 13490512009) (lf 1925227) (lf 136351119769646)) (node (lf 1053944578930204810) (lf 62128917192721) (lf 1693419988130267224) (lf 1053944578930204810)))) (node (node (node (lf 13355786375) (lf 11879702695) (lf 63227757764691) (lf 3260675)) (node (lf 10403111059) (lf 31339772698647) (lf 103972048106303450790821912) (lf 3162443)) (node (lf 51129237069837) (lf 103916332482716) (lf 12986944728738600517664) (lf 3408255)) (node (lf 127005875298439) (lf 120410282221707) (lf 132507057627309) (lf 1523770))) (node (node (lf 1812045835) (lf 132503030849709) (lf 981902380739747986) (lf 3359007)) (node (lf 3691192343) (lf 66524279136309) (lf 9150593986187708924056) (lf 3490139)) (node (lf 1288081172622163990) (lf 47834058006599) (lf 1612345848116297798) (lf 133050571571216)) (node (lf 11879653513) (lf 14027432139) (lf 1666395641519816786) (lf 123159932829786))) (node (node (lf 918828891648401546) (lf 133602945179827) (lf 14832803989) (lf 3309867)) (node (lf 819738705199775878) (lf 136901614182553) (lf 1810525) (lf 3457383)) (node (lf 6509830169) (lf 1035941177416278150) (lf 66528037642313) (lf 100066027552796)) (node (lf 10994736881380184383498) (lf 14027448519) (lf 1675405039931916340) (lf 1884262))) (node (node (lf 14026940557) (lf 4094107701) (lf 972895731106496662) (lf 3391803)) (node (lf 6107127827) (lf 103366643826858) (lf 1008927827197329564) (lf 3391859)) (node (lf 30239724199943) (lf 15638143177) (lf 1630361895557480490) (lf 117659958689846)) (node (lf 4094042157) (lf 114912858316945) (lf 16712114393) (lf 4094042157))))) (node (node (node (node (lf 1138823) (lf 12685025453) (lf 123709085573265) (lf 136904835801273)) (node (lf 114908697043081) (lf 12148170901) (lf 66526426882133) (lf 3440961)) (node (lf 102814874558611) (lf 1548349) (lf 6510338135) (lf 3309941)) (node (lf 10847144907794660253702) (lf 50033081294923) (lf 129758144512170) (lf 131953610063926))) (node (node (lf 13355901063) (lf 3288719401) (lf 12470512451469814947858) (lf 3449251)) (node (lf 14161436819) (lf 1396146124410372118) (lf 136904298930391) (lf 3539279)) (node (lf 121508719763613) (lf 3825606689) (lf 15101304993) (lf 83572547584016)) (node (lf 3288670247) (lf 981897982156300426) (lf 62129454063665) (lf 128656685744206))) (node (node (lf 13624254603) (lf 1080961229026328744) (lf 7852433491) (lf 3522847)) (node (lf 3691175943) (lf 66524279136281) (lf 12765570287955625001034) (lf 3318163)) (node (lf 2214830105) (lf 12027736550504451858438) (lf 128108608643239) (lf 102264782405656)) (node (lf 8560118009301034123400) (lf 15906513101) (lf 134706483716275) (lf 1785946))) (node (node (lf 13892968593) (lf 133603213631667) (lf 12617996333166656897094) (lf 3211569)) (node (lf 119309428007061) (lf 33539064487963) (lf 53332555702301) (lf 3457387)) (node (lf 123156108116112) (lf 5973352521) (lf 132506789404873) (lf 128653330300956)) (node (lf 129205167038635) (lf 62127843434573) (lf 136355885498580) (lf 1966192)))) (node (node (node (lf 1105927) (lf 8707709976289488486540) (lf 132505178546321) (lf 2040033)) (node (lf 3422740499) (lf 16443187381) (lf 66526426882121) (lf 3547567)) (node (lf 120409073885339) (lf 4094074909) (lf 6376087631) (lf 3424633)) (node (lf 127005338443943) (lf 58829174300683) (lf 62129722712141) (lf 117660227125306))) (node (node (lf 92919001325703) (lf 3288702993) (lf 133605361361107) (lf 3383707)) (node (lf 99516339658901) (lf 101167352135846) (lf 136903762043033) (lf 3359063)) (node (lf 6936696433977169445004) (lf 175925618933792) (lf 194620672491619) (lf 102264245534736)) (node (lf 7046832169) (lf 1679437) (lf 1657386792259289136) (lf 1687630))) (node (node (lf 11476885643) (lf 63225878470707) (lf 14564368595) (lf 3260709)) (node (lf 100615582834835) (lf 8120639513) (lf 121510733439179) (lf 3514795)) (node (lf 270361) (lf 118210990497927) (lf 127558852821158) (lf 123155503644696)) (node (lf 58827831877675) (lf 1695823) (lf 134156727894194) (lf 133055940280416))) (node (node (lf 113259362467974) (lf 1089971177462849682) (lf 119311441748167) (lf 3359031)) (node (lf 7969822186296669536392) (lf 1414163272303001626) (lf 123709890977997) (lf 3342701)) (node (lf 1482921) (lf 14027399367) (lf 1080992019110232232) (lf 1277980)) (node (lf 129205167022219) (lf 53331750412305) (lf 2039929) (lf 129205167022219)))) (node (node (node (lf 4765048839) (lf 166029477404714) (lf 8855446076609772716176) (lf 3187075)) (node (lf 10403094675) (lf 1499191) (lf 66526963769417) (lf 3293509)) (node (lf 981870491076804746) (lf 103916399599773) (lf 1843297) (lf 3416479)) (node (lf 100617059360903) (lf 129206509478091) (lf 132507057873101) (lf 128655343566906))) (node (node (lf 900812294115631238) (lf 7583703057) (lf 120410953375891) (lf 3522833)) (node (lf 1237015) (lf 100617260679318) (lf 136904298930329) (lf 3211609)) (node (lf 8117414155484147122316) (lf 1745101) (lf 16242229475) (lf 126453501706256)) (node (lf 11342766217) (lf 6241787981) (lf 1085497268139327664) (lf 131955757547606))) (node (node (lf 86321394720907) (lf 11289920815357093109778) (lf 14832836821) (lf 3211559)) (node (lf 118209782161559) (lf 136901614297257) (lf 120960977617050) (lf 3309923)) (node (lf 794657) (lf 127007486173319) (lf 1908841) (lf 133051108442136)) (node (lf 58827831861259) (lf 1504253957890457670) (lf 66528306159701) (lf 131956831289446))) (node (node (lf 10035389090458612408332) (lf 3825639475) (lf 118761685926086) (lf 3506487)) (node (lf 3959660571) (lf 103916399648923) (lf 123709890928797) (lf 3482023)) (node (lf 30239724216359) (lf 14564335817) (lf 1630362445917470794) (lf 1425454)) (node (lf 3288703019) (lf 101553901283135817486237712) (lf 1693419988130267192) (lf 3288703019)))) (node (node (node (lf 1237127) (lf 11745452199) (lf 63228026200147) (lf 3285391)) (node (lf 12013723795) (lf 30239992635415) (lf 123709622509781) (lf 3293515)) (node (lf 103914386186389) (lf 103915929829532) (lf 12986944728738600452128) (lf 3441023)) (node (lf 819750800968704134) (lf 129207314800843) (lf 131957302050988) (lf 117661569302606))) (node (node (lf 2885902347) (lf 97318524493969) (lf 1089988771796639890) (lf 3408159)) (node (lf 5838675991) (lf 3825655849) (lf 1794139) (lf 3539291)) (node (lf 157236471267354) (lf 56630687899719) (lf 1612345848116297766) (lf 136349106503696)) (node (lf 15637815465) (lf 14832738507) (lf 1666395641519816754) (lf 126458467762266))) (node (node (lf 11745239179) (lf 102816485367955) (lf 16443416725) (lf 3359023)) (node (lf 963853893275631750) (lf 1116994424628740264) (lf 53332555817045) (lf 3211625)) (node (lf 88521223381137) (lf 1035945575462789254) (lf 13282160193960348811304) (lf 102265050841116)) (node (lf 102816082665643) (lf 13893198023) (lf 136905641320661) (lf 131957099724906))) (node (node (lf 10805715081) (lf 7852204085) (lf 118761685827734) (lf 3522875)) (node (lf 3959644171) (lf 103366643826842) (lf 1008927827197264028) (lf 3424627)) (node (lf 56628540203047) (lf 14564270217) (lf 130307900334251) (lf 119858981978166)) (node (lf 7315365933) (lf 123709085573321) (lf 16712114361) (lf 7315365933))))) (node (node (node (node (lf 1204359) (lf 15906250925) (lf 123709085556881) (lf 1121530463204868280)) (node (lf 7674638256168252833928) (lf 16443154611) (lf 53332287348809) (lf 3473729)) (node (lf 120407060603027) (lf 4094124085) (lf 6510338127) (lf 3342709)) (node (lf 10847144912192706764806) (lf 58829174317131) (lf 129758144315562) (lf 136351656640566))) (node (node (lf 13356032135) (lf 3288719377) (lf 120410953392339) (lf 3482023)) (node (lf 7748434236364146507923) (lf 101717107957911) (lf 123709622509721) (lf 3342673)) (node (lf 121506572181645) (lf 175925887434800) (lf 1013430876934635680) (lf 85771570872336)) (node (lf 3825541159) (lf 1053955576194228362) (lf 1657386792527921232) (lf 131955220676686))) (node (node (lf 1269899) (lf 1080961228892078224) (lf 6241853525) (lf 3178789)) (node (lf 5838659591) (lf 3825639449) (lf 12765570287955625000986) (lf 3375457)) (node (lf 270365) (lf 118211393167559) (lf 128108608413863) (lf 113259898847256)) (node (lf 1400875) (lf 15906611405) (lf 134706483585203) (lf 126458870415456))) (node (node (lf 13892968587) (lf 133602945163411) (lf 12617996333166656897046) (lf 3277107)) (node (lf 6789122479188201341064) (lf 33539064422427) (lf 12839352759550854397980) (lf 3178861)) (node (lf 123156108083344) (lf 7047094345) (lf 132506789404841) (lf 131951865233436)) (node (lf 102816082649227) (lf 53331750412361) (lf 136355885498548) (lf 1982578)))) (node (node (node (lf 2617319431) (lf 1433647) (lf 8855378520966094717072) (lf 1974497)) (node (lf 5570224147) (lf 12685058197) (lf 66526426882073) (lf 3178821)) (node (lf 120409073868947) (lf 4094009373) (lf 778331) (lf 3449251)) (node (lf 100616656707719) (lf 58829979607051) (lf 62129722712109) (lf 119859250413626))) (node (node (lf 92919001391241) (lf 7583703085) (lf 120410819158163) (lf 3211529)) (node (lf 117108525703317) (lf 101167352135830) (lf 123709622493337) (lf 3424599)) (node (lf 8117288054694580748428) (lf 178126521466952) (lf 194621209395299) (lf 113259361976336)) (node (lf 7046897705) (lf 5436448843) (lf 16175177937) (lf 119861129461846))) (node (node (lf 13624369291) (lf 63225610002451) (lf 14832804051) (lf 3309861)) (node (lf 118207768879251) (lf 101717107974297) (lf 120410684874907) (lf 3539297)) (node (lf 6509830169) (lf 127007083520135) (lf 1044962122311188646) (lf 126454038577176)) (node (lf 32438747488267) (lf 12322848423588720623686) (lf 134156727763122) (lf 136354475212896))) (node (node (lf 113261375783050) (lf 1089973376486105234) (lf 119311441748119) (lf 3408183)) (node (lf 7969822190145161576584) (lf 1414163272302936090) (lf 123709890977949) (lf 3285391)) (node (lf 1482925) (lf 14564270279) (lf 1117020816129196200) (lf 123156980039726)) (node (lf 837765199746654346) (lf 62127843434513) (lf 66528306077785) (lf 837765199746654346)))) (node (node (node (lf 1122439) (lf 166029477404710) (lf 1728595) (lf 3195139)) (node (lf 12013707411) (lf 31339772796967) (lf 53332287234073) (lf 3342661)) (node (lf 981886983751221386) (lf 103916332548268) (lf 53332555800657) (lf 3359103)) (node (lf 127005875364007) (lf 113813212455051) (lf 132507057873069) (lf 131953878499386))) (node (node (lf 900812294652502150) (lf 91882494582086001678942224) (lf 133605092909203) (lf 3211543)) (node (lf 1677910035) (lf 1515577) (lf 136903761928345) (lf 3359067)) (node (lf 8117414157133615890572) (lf 14228750536) (lf 16242262243) (lf 128652524994576)) (node (lf 15637749927) (lf 7315529805) (lf 1990771) (lf 136353804124246))) (node (node (lf 112711552835723) (lf 102816619602099) (lf 16443449557) (lf 3309863)) (node (lf 118209782145171) (lf 136901614297241) (lf 120960977551514) (lf 3342691)) (node (lf 2214830097) (lf 127008023044231) (lf 66528037642343) (lf 136349643374616)) (node (lf 10994520702001000833034) (lf 114912858300615) (lf 66528306159669) (lf 133056342933606))) (node (node (lf 10035389090458612408328) (lf 4094074931) (lf 972895731106496662) (lf 3522871)) (node (lf 6107144219) (lf 103916399583387) (lf 123709890863261) (lf 3506545)) (node (lf 56628003282983) (lf 15638077641) (lf 1630362445917470762) (lf 102266795671606)) (node (lf 4094009387) (lf 123709085573325) (lf 1693419988130136120) (lf 4094009387)))) (node (node (node (lf 1368199) (lf 96768768688294) (lf 63228026216531) (lf 3293443)) (node (lf 14161207443) (lf 1396146674501828646) (lf 136903762043093) (lf 3359055)) (node (lf 121506572230805) (lf 4094107697) (lf 12986944728738332016672) (lf 3473791)) (node (lf 1035923583082487942) (lf 120410416439435) (lf 130307833036972) (lf 119860592590926))) (node (node (lf 5033385995) (lf 132503030849705) (lf 1089990970819895442) (lf 3440927)) (node (lf 47832447000599) (lf 3825655833) (lf 51133398278219) (lf 3178845)) (node (lf 157236471267350) (lf 56630687948871) (lf 1612345848116068390) (lf 1179664)) (node (lf 12416524425) (lf 15906480331) (lf 1666395641519685682) (lf 128657491050586))) (node (node (lf 13892722827) (lf 133603213615283) (lf 9003002018649834406036) (lf 3457327)) (node (lf 963870385950048390) (lf 1116994424494424216) (lf 53332555817037) (lf 3342697)) (node (lf 123705863938201) (lf 5436416071) (lf 13282196222757367775272) (lf 119857237147676)) (node (lf 96218878664843) (lf 114363102478534) (lf 136905641320629) (lf 136355146301546))) (node (node (lf 11879456905) (lf 7852236853) (lf 118211594469526) (lf 3277117)) (node (lf 6107127819) (lf 103366643761306) (lf 995415378645057692) (lf 3506547)) (node (lf 56628003266567) (lf 15638012041) (lf 130307900137643) (lf 123157516910646)) (node (lf 11879686315) (lf 132505178595529) (lf 136905641107641) (lf 11879686315))))) (node (node (node (node (lf 1204363) (lf 12684992653) (lf 132505178579089) (lf 3129438)) (node (lf 1204243) (lf 12685090997) (lf 66526963769431) (lf 3506497)) (node (lf 102814874558603) (lf 4094124077) (lf 794719) (lf 3252619)) (node (lf 100617059377319) (lf 58829979639883) (lf 129207784521898) (lf 1490998))) (node (node (lf 9740205152083657170950) (lf 7583703087) (lf 133605092925651) (lf 3514795)) (node (lf 86321931657363) (lf 100617327796375) (lf 136903762043081) (lf 3162451)) (node (lf 121508719730837) (lf 175925887434784) (lf 1859683) (lf 95667175669776)) (node (lf 2751782921) (lf 1053962173263995018) (lf 1657386792527921200) (lf 133054732320846))) (node (node (lf 1400971) (lf 1466419) (lf 7852466261) (lf 3195173)) (node (lf 5838921751) (lf 8120639541) (lf 12765570287955624935450) (lf 3440993)) (node (lf 6509830173) (lf 127007486189767) (lf 127008828350631) (lf 117657945423896)) (node (lf 32438747504683) (lf 14832738445) (lf 133605898215603) (lf 128657893703776))) (node (node (lf 13892968583) (lf 133603213598867) (lf 12617996333166656798742) (lf 3309875)) (node (lf 7969714099905612644488) (lf 32439015923739) (lf 12839366271999003951132) (lf 3244397)) (node (lf 160532187676712) (lf 7047159881) (lf 136904835915977) (lf 133051376877596)) (node (lf 129205167055019) (lf 62127843434569) (lf 134706416484532) (lf 2031736)))) (node (node (node (lf 2617434119) (lf 26941189349415) (lf 8855446076609906966672) (lf 16644964576)) (node (lf 3422773267) (lf 16443220149) (lf 66526963769429) (lf 3195205)) (node (lf 120409073868939) (lf 11658617006051033448476) (lf 778327) (lf 3187075)) (node (lf 127005875314855) (lf 12175328519691929477130) (lf 1639370194860736556) (lf 123157785346106))) (node (node (lf 110511187435657) (lf 3288670225) (lf 133604958691475) (lf 3326221)) (node (lf 954862087250813074) (lf 828762948696850582) (lf 136903762026649) (lf 3490135)) (node (lf 8117414157133615939732) (lf 1679561) (lf 133606435250403) (lf 119856431841296)) (node (lf 11879653543) (lf 6241755211) (lf 16175177905) (lf 123159664394326))) (node (node (lf 13624500363) (lf 63225878437907) (lf 16443416787) (lf 3326245)) (node (lf 100615582834823) (lf 136901614297269) (lf 120960977617098) (lf 3162467)) (node (lf 270353) (lf 127008023109831) (lf 127558852591782) (lf 128653061865496)) (node (lf 58827831894059) (lf 1504253957957607498) (lf 133605831098546) (lf 1835104))) (node (node (lf 113261375783046) (lf 1089973376620322962) (lf 119311441649815) (lf 3424567)) (node (lf 7969822190145161560200) (lf 1414162721943142426) (lf 121510733455517) (lf 3375473)) (node (lf 12081004712) (lf 15638012103) (lf 1117024664621220008) (lf 131953073193006)) (node (lf 1053937981860438154) (lf 62128917192781) (lf 66527500640313) (lf 1053937981860438154)))) (node (node (node (lf 11208302727) (lf 166029410254886) (lf 50033618231379) (lf 3227907)) (node (lf 14161191059) (lf 31339772796951) (lf 66526963769369) (lf 3211591)) (node (lf 1286173) (lf 103916332548252) (lf 12986944728738600517712) (lf 3383707)) (node (lf 127005338427527) (lf 129207314784459) (lf 130307900154029) (lf 136351925076026))) (node (node (lf 1138699) (lf 97318524526737) (lf 133605361344659) (lf 3244315)) (node (lf 1677910023) (lf 3825655861) (lf 9150593986187843240136) (lf 3391835)) (node (lf 2214813719) (lf 1630279) (lf 1892455) (lf 131951059927056)) (node (lf 12416589993) (lf 7315628109) (lf 64329148424243) (lf 1753174))) (node (node (lf 112710479126669) (lf 100617462112403) (lf 16443482325) (lf 3244331)) (node (lf 118209782145159) (lf 136901614280857) (lf 120410617757850) (lf 3424615)) (node (lf 6509830173) (lf 963883583378350214) (lf 66527500754985) (lf 1245208)) (node (lf 10994736874783114616842) (lf 14027448523) (lf 1675403390463148084) (lf 136354877866086))) (node (node (lf 11879456909) (lf 7852171315) (lf 118761685926038) (lf 3359035)) (node (lf 3959644179) (lf 102816351084699) (lf 1008927827197329612) (lf 3539313)) (node (lf 56628540153895) (lf 14027399305) (lf 1630362445917274154) (lf 113261912113206)) (node (lf 7315234859) (lf 132505178595533) (lf 1693419987324829752) (lf 7315234859)))) (node (node (node (lf 1630343) (lf 1450033) (lf 63227757748243) (lf 3326211)) (node (lf 12013756563) (lf 1396146674501828630) (lf 119311441764505) (lf 3457359)) (node (lf 103914386186381) (lf 4094107681) (lf 15101305049) (lf 3506559)) (node (lf 1035927981128999046) (lf 129206509461643) (lf 131957301805228) (lf 123159127523406))) (node (node (lf 5033517067) (lf 132503030849681) (lf 5973385299) (lf 3473695)) (node (lf 3691175955) (lf 8120639543) (lf 51133398278171) (lf 3244381)) (node (lf 157236471218198) (lf 47834057990151) (lf 1612345298024710182) (lf 85772107743256)) (node (lf 15637881001) (lf 13758980237) (lf 1666395090623021106) (lf 131956025983066))) (node (node (lf 11745239175) (lf 133602810945683) (lf 1761367) (lf 3506479)) (node (lf 48929945346057) (lf 1531963) (lf 53332555816989) (lf 3359083)) (node (lf 123705863938193) (lf 5973286983) (lf 13282196226605859799080) (lf 123155772080156)) (node (lf 129204361732267) (lf 1712209) (lf 134706483601589) (lf 1917034))) (node (node (lf 14026940553) (lf 12416622771) (lf 1777753) (lf 3350935)) (node (lf 6107389979) (lf 846779546229620890) (lf 1008927826794610844) (lf 3178869)) (node (lf 56628540137479) (lf 8560262142083443769480) (lf 129207851638955) (lf 126456051843126)) (node (lf 12684992683) (lf 114912858284177) (lf 16712016089) (lf 12684992683))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1db23f4c43108e5 0x1c9a3b6c7310452 0xf32393c233044e 0xcd23f5c3e90a0a) (w 0xcdc29c47ed86e6 0x18e638b86388fdf 0x1fce09c87f18d02 0x1fd63e285550f99)) (q (w 0x1a023fbc4970e99 0x26417d47f98e2e 0x1a2631486888ff7 0x1ff636b870d0c79) (w 0x1fde3eb87f70f89 0x190419586270d0d 0x200607882fa8fff 0x1a0c401c70d0e15))) (q (q (w 0x201607f878e8d07 0xcd2403c52f0a91 0x1c5c32d48098952 0x1c2c38686c69017) (w 0x2036283851c8e17 0x15542f8480f82a6 0x204e31c86c49023 0x189c40ac71f0c0d)) (q (w 0x4f440cc641102f 0x18ac38a86069037 0x1c2240ec7090c57 0x204c407481f8e2e) (w 0x1b1438b87149043 0x209628e88238c0e 0x17d233bc7170ced 0x189436c4827903a)))) (q (q (q (w 0xab2415c53f1053 0x208409c482d8362 0x196e3fc865a9043 0x133a40fc81f0cd5) (w 0x6d42b7482f8736 0x20ce21884ce9063 0xfe61fc83ff0669 0x190a1cac3950669)) (q (w 0x1c1c37346438c52 0x163e0b3858f0c92 0x1bd4318c6cb0c61 0x20de0bd8210906b) (w 0xbf241cc2630559 0x98c17c483b81e2 0x20fe113832a907b 0x210630386290e41))) (q (q (w 0x210e32e86f30c7d 0x181a422c0cb0559 0x34423d471b8e36 0x212607f813a908f) (w 0x212e1ce804509a9 0x63c2a781bf0555 0x213e0e78212909b 0x21460a9814f0e61)) (q (w 0x14742f7c5ef0b55 0x1a0436286ef0656 0x21560cb854e90a7 0xa7242bc2670011) (w 0xa2c2f44859857e 0xdac1b9847a90b7 0x217e421813a90bb 0x4f2400c3031001))))) (q (q (q (q (w 0x218e0a688618172 0x1a02432c27f04d1 0x6542a548678cee 0xca43f8813c90d3) (w 0x21b616880e490d7 0x1a1c437c6cb0d91 0x21c6379869e8d0f 0x197c350c6cb0d41)) (q (w 0x188e311866e90e7 0x19be08281090011 0x1b1435ac7170d69 0x21de389867890eb) (w 0x22337c66f0f19 0x19bc43cc103020e 0x21ee1fd83348cdf 0x21ea43ec34f07b9))) (q (q (w 0x210433a487b89d6 0x202624f88089083 0xcd243fc6250cb9 0x143c3db488187ea) (w 0x19ae38b866a9107 0xca2442c6830be9 0x19ac34048878d12 0x222e31386729113)) (q (w 0x1ab2446c6410542 0x223e31e86ad8e1a 0x1c24355c7170d55 0x224e311863c9123) (w 0x2256320888b0545 0x181c32e86f30e39 0x198244bc2150cbb 0x65415946618c52)))) (q (q (q (w 0x1de424387849133 0x1aac362489b8efa 0x189e31386408d57 0x19063be82bf0f99) (w 0x199244ec2d50559 0x186e32582530c36 0x193a44fc68d0659 0x1352310c1670c42)) (q (w 0x12c17c464f873a 0x202c36248a185f6 0x229621984769147 0x160a453c1e70b09) (w 0x1c5c34e48a98a5e 0xf44455c6c50d3b 0x22be38986b6915b 0x1f8a458c52f0b9d))) (q (q (w 0x21c431f45618ac2 0x62c2b2854e9167 0x116409380b0916b 0x12403448b7851a) (w 0xe7426748b987ba 0x22f60ca854e9177 0x1c5245fc3090ed5 0x1c5630383290ff2)) (q (w 0x1f1a3fcc7ff0279 0xa0c05848c18a52 0x1d7c07a87b89187 0x854421813c918b) (w 0xfdc2cc85b2918f 0x127c21484769193 0x1c7e365871e9197 0x233606582610559)))))) (q (q (q (q (q (w 0xdfa467c6250de1 0xf0c2cf437f8ac6 0x1b7e38b86de91a3 0x135a38bc2250655) (w 0x1c3437d48d3882a 0x5a40b682da8df7 0x135c1dd83a491ab 0x1c4c33648d789a6)) (q (w 0x1c242fb466d8df2 0x9fc14382fa91b3 0x2376387861091b7 0x237e0b380010c8a) (w 0x17d2470c1c903a2 0x1c4c37c48e38ba6 0x23960e782168df3 0x1f721bdc37b0065))) (q (q (w 0x196c19448e7857e 0x1844000465b8426 0x207c2fb46118c26 0x113427f46138542) (w 0xaf415f875491d3 0x1e5c0e7877091d7 0x23b61fe83348ee3 0x19ea477c24b05dd)) (q (w 0x5ec29f46298c52 0x23c631286708cf7 0x23ce025804d0b0d 0x23d602380490b0d) (w 0x236247bc2bf0655 0x189434248d98aaa 0x10cc26b46258de2 0x33423a4685821a)))) (q (q (q (w 0x43426944759012 0x1b8e37986e28de3 0xbaa36cc8f10db1 0x1c4c37048f18496) (w 0x23e629485788dc3 0x1a9a47dc62905d1 0x1a62353c68d0e1e 0x13a443d46998e1e)) (q (w 0x23f61cd84d690f7 0x23fe3b782250e6d 0x23fa480c20d044e 0x126c19a48ff8e4e) (w 0x240e23e8477068a 0x11f423b836d06b1 0x241e1a2847a920b 0x10c426b49098942))) (q (q (w 0x1b5e38686d69217 0xcd2386c82d0339 0x13ac267482d89d6 0x243e2298334921b) (w 0x11ea488c34507b9 0xdb423b4913804a 0x245e1dd84d2922b 0x91248cc09909a5)) (q (w 0x128419a491b82da 0xd4423e491d8936 0x248612382b2923f 0xcd2491c16905b9) (w 0x13a44164925889a 0xf561ea8472924f 0x1b6629e86d90541 0x672440c3fb1101))))) (q (q (q (q (w 0x1c3415949298362 0x446e868c9257 0xa3c2f4468d865a 0x24b613182b291bb) (w 0xd5a497c2630601 0xccc27d493186da 0xfc428e44f989f2 0x1bd636586f489f7)) (q (w 0x211a499c43108ed 0x115c2e449359012 0x24e621584d3126f 0x11f249dc39b07b9) (w 0x186c0b34915922a 0x35406b80088c37 0x245e48b84d6927b 0x14ca49fc2630b9d))) (q (q (w 0x95c15649418a8e 0x2516389863a9287 0x1c624a3c8230a31 0x181c2618949915e) (w 0xe0c1c4868c9297 0xdd41b5854e929b 0x254629785c8929f 0x134c267804d0749)) (q (w 0xa7c449813c92a7 0x2216442832692ab 0x1ada4abc3c50b39 0x1c7430346b7928a) (w 0xcd2379c6f30e3b 0x131a4a2c4b1095a 0x1ae24acc38701ea 0x7740b74817902e)))) (q (q (q (w 0x7760cb818b0012 0x256e142828f05f1 0xfac09d88130a39 0x257e079813892bb) (w 0x258619a84250745 0xd604280150069 0x181a4b1c34f08f9 0x6f401947198e32)) (q (w 0x207640e85f692cb 0x172a364c6f50d91 0x210414f46f584c6 0x222e44586ae9083) (w 0x1a7e1e986f30d3d 0xbf2379c8190271 0x224c14f49678606 0x25ae1f485a492d3))) (q (q (w 0x152a4b6c1eb125d 0x14724b7c18f0aca 0x13644a3497187ca 0x1c4e389871892e7) (w 0x1c7e303871f0d5d 0xb44158497588ce 0x54c4a34977831a 0x1a5634a832c92f3)) (q (w 0x25d2357c6cb0d5d 0x18a43904975818e 0x19d24bdc60705de 0x8c23b46758d16) (w 0x5644a3497d88e6 0x260600f83dc92ff 0xa7a28bc8230a2d 0xc0c41d4983818e))))))) (q (q (q (q (q (q (w 0x25f41ac84729077 0xf744c0835a930b 0x26260a98518930f 0x6724c5c3e90b51) (w 0x263615582ad0042 0x13144c7c8750a35 0x4e24c8c0ff02a6 0x1b0c3814993818e)) (q (w 0x1c0e19685d70d26 0x149c4cac5550a71 0x26660db82b0932f 0x1b1e36386ad08c9) (w 0x152a4cdc09d0559 0x267e2b4899d831e 0x26862ee82590b95 0xd5a348c6910659))) (q (q (w 0x15244d1c54b004a 0x269e1a98550934b 0x20c62a488310aa1 0xbb433cc7130cf1) (w 0x1c4e14782fa85db 0xbba2fec5fd0559 0xcdc23c42ef81fe 0x26ae1c989869353)) (q (w 0x15aa486c3971219 0x3fc263456b836a 0x11f406984b8935b 0x1a4c19649af88e6) (w 0x26c61cb84ce8d27 0x17242e782850bd1 0x208e411851a9367 0x1472353c6a70659)))) (q (q (q (w 0x1b2c35c48ad915a 0x1b2e08784d68d73 0x11724dac0030745 0x19e417549b7815a) (w 0x26e624d89848cf3 0x160c2c0804f0745 0x1a0e34183269377 0x252630389490989)) (q (w 0x224dec4e9105d 0xd3c23949bf8136 0x270e4df84769383 0x230a4e2c2bd0655) (w 0x115c46e48c3812a 0x218e2838862938f 0x25da465c0cd1195 0x14444ae4977819e))) (q (q (w 0x2086283882092bb 0x230ec61d0001 0x1854000461f8c3e 0x185e30b80008c2b) (w 0x59a000c6190001 0x191c0b346198c8a 0x191e32481668c8b 0x59a324c64b02cd)) (q (w 0x1a3c19641678c9a 0x181e3908606865b 0x1b3a319c68b0c65 0x1c3c328464b8e1e) (w 0x185638886148c9b 0xcb2322c7110c89 0x1c1c30b432d8e22 0x191e38386468c2f))))) (q (q (q (q (w 0x1b42328c7070d21 0x1bb4000468b8dda 0x192637686488003 0x1872347c6c30d35) (w 0x1b0c349461d8d86 0x18be33f862e8d23 0x187a334c67f0cd1 0x143c4c9461f8cfe)) (q (w 0x1a4e0a8895c8cff 0x1a4234dc50f12e9 0x2192361c48b0906 0x5c0ce42a5854a) (w 0x1b3e00e82b2802f 0x172a368c309064d 0x24aa376c4390146 0xc6a383c005013a))) (q (q (w 0x7fc0f7470f83fe 0x284388c30105f6 0x18ac3404721800e 0x199e30e866690cb) (w 0x257618480f305d5 0x24da4bac391130d 0x113c2e74937889a 0x1241d349938b96)) (q (w 0x30430f43a787ba 0x1a324e4c13d018a 0x25624e5c33f0672 0x219419549cd902e) (w 0x274604e8438939f 0xc9a4e9c35508f9 0x8042cf49d590ca 0x16044ecc58713af)))) (q (q (q (w 0x2776059847a93b7 0x25324efc01d0011 0x156a19cc33f0672 0x2219fc6450db6) (w 0x26400446db8092 0x1144c0800893c3 0x206409d44cd899a 0x278e07884d49033)) (q (w 0x19fa4edc39b13b5 0x105423b49e581e2 0xcac31285aa93cf 0x1c1e05187068c4b) (w 0x252a4f4c01f08f9 0x1a9c211494b870e 0x145e1f485168847 0x130a353c5270b7d))) (q (q (w 0x188437549eb882a 0x27b613a83268dd7 0x130c19b841508e5 0x27421e47eb8fd6) (w 0x15224f7c47b08e6 0x15224f8c3490ac6 0x14bc4f849f38692 0x211e1aa884693eb)) (q (w 0x16024fbc52f1365 0x9ec2eb49f98a5e 0x11ea2ebc5f10bee 0xd242a745f181a6) (w 0xecc1d783cc93f7 0x27fe19b854893fb 0x1392500c29704a1 0x160235fc6510d7e)))))) (q (q (q (q (q (w 0x274a501c593072e 0xcdc23d49d381ae 0xedc1d78572940b 0x282631086dc940f) (w 0x1462505c34908e5 0x4244854a0d8d0e 0x284601681c2941f 0x161a509c8c301d5)) (q (w 0x28561d084d50096 0x285e2a8836f0a95 0x26ea363c6c70a31 0x286629789f90776) (w 0x9aa50dc35508f5 0x287618082fd0502 0xcaa50fc247053d 0x41c17e4a218d02))) (q (q (w 0x22512c1eb1447 0x292513c0d1019a 0x28421d4a29814e 0xe5c4868a2b89aa) (w 0x27aa486c33309d6 0xcf423149eb8702 0x1c860518720945b 0xd244f74a2f8876)) (q (w 0x2cc4f34a318662 0x28d61c084d49467 0x28451bc3a509a9 0x28e64a9843b000e) (w 0x2c251dc2630555 0x28f607680ef0122 0x28fe27884ef0669 0x16042c383c513ad)))) (q (q (q (w 0x191c32b81d693af 0x191e34c889e83af 0x66a32bc34b08f5 0x1a662a58549004a) (w 0xacc158827f04d9 0x107c06084689483 0x29162c985809487 0x1276253849d0669)) (q (w 0x161c2cb804b03d9 0x159c2a444a78b02 0x27ce2b389f2948f 0x12be25a84af0669) (w 0x12d622983c10fd9 0x4f23f6ca2b099d 0x134a06fc07501be 0x27c1354a2b820a))) (q (q (w 0xf42524c2f905fa 0x1bec2dc4a4b867a 0x154c2a44a4d8e36 0x294613082b2949f) (w 0x179a529c41508f1 0xb40764a55851e 0x1c7c20e8a2c94af 0x17f62fe85ca8e3f)) (q (w 0x28b613181e305f1 0x1faa52cc4370b9d 0x133a3f5c69d0d6a 0xcd252dc3c5077a) (w 0x13644f14a5d8782 0x297e13182fa93c7 0x29862ee825d0b99 0x1862376c6ed0b91))))) (q (q (q (q (w 0xd3c2a44a638c96 0xf741b6898694cb 0x29a6225882e94cf 0xcd2535c3910fd9) (w 0x8040f64a6d8726 0x8d4322866294df 0x198e00d847a846b 0x1740044a7186a2)) (q (w 0x16fc13b85d894e7 0x113c4174a758b72 0x1b242d44a7788ae 0x29e651f84d48d93) (w 0xe7c53dc0470b0d 0x29a62298a6894fb 0x291253fc34707b9 0x2842664a458726))) (q (q (w 0x13361cd882f09aa 0x1882385c70b0a31 0x14ea540c22d0462 0x4f22abc55702ee) (w 0xeec4874a83818e 0x2a1e087896c950b 0x2a2621a80d508ed 0x109c545c5db0b91)) (q (w 0x10dc08684d6951b 0x2a461c983dc951f 0x2442476c3f711d9 0xcbc4d5491187fa) (w 0xcbc19984b69357 0x2a4e1a283a6896f 0x249254ac2670601 0x121c28e49258776)))) (q (q (q (w 0x11f41ed84d0952f 0x74e0e985789533 0x153a54dc4371455 0x10f254ec19906a6) (w 0x2744e04a9f8896 0x258a550c34f08f6 0x20c2551c0a10132 0x291a552c54906f2)) (q (w 0x6bc0cd4a47868e 0x17dc2d1832a954f 0x21bc40186810a3a 0x147640a871b0c56) (w 0x118a2d1c41d08c9 0x215c17d4aa9883a 0x236631588d89557 0x19a612886690d29))) (q (q (w 0x2ab61bc81bb0add 0x167a557c52f1061 0x22558c5e902da 0x11ea559c021013a) (w 0x79417e4ab586a2 0x2ae6252847a956f 0x10cc23e83db09ad 0x2af616587849577)) (q (w 0x11f423f83371159 0xc02456c50508ee 0x14bc2c34abf83ce 0x3dc07d861e9583) (w 0x88411186189587 0x3e407e861c958b 0x13d42798334958f 0x2b2e1da85909593)))))))) (q (q (q (q (q (q (q (w 0x2b3618282c5064d 0x2b3e110822302cd 0x2b4617e82810601 0x86600e8219154d) (w 0x2a9e22a844b0b91 0x2a9a569c1e705f9 0x112c21c4ad58a5e 0x25062da894095af)) (q (w 0x133a416c4531059 0x152a56cc4d50142 0x112c4e84adb8316 0x146443a84c293a3) (w 0x160c1de83a290eb 0x99c17d4add8b0e 0x4c4049813495bf 0x2b8e0da819e95c3))) (q (q (w 0x27664fc852f13b1 0x2b9612e85dd0b95 0xbe2573c18b0439 0x162574c2fd013e) (w 0x166096812f040e 0x81e07a850d0275 0x1d2a575c3470669 0x2bb615e86410956)) (q (w 0x2bbe19a845309a5 0x1342578c1710429 0xe741ee84b5008a 0x194033800895e7) (w 0x2bde1fe83dc95eb 0x2bc257cc5d10c09 0xe041ee4af18cc2 0x11cc559847a95f7)))) (q (q (q (w 0x154c0b8861295fb 0x1f3a309c5490aa2 0x6c0044aff8a0e 0x2c0e140831a9603) (w 0x2a7c23d4b058406 0x13542268a5c960f 0xa141344a5d89ae 0x2412584c5cf0b92)) (q (w 0x10c42e74b0b8866 0x172414285ce961b 0x7d446f4b0f8862 0x2c3c13485ce9623) (w 0x79450e42698862 0x245c1b68aee9627 0x2bba58ac47d08ee 0x6541584aef922e))) (q (q (w 0x15440da819a962f 0x2bb43be4b198a92 0x247c225847a95db 0xf142cf435186a2) (w 0x161c53785809637 0x2c761bc854e94df 0xcd258fc34f0aa1 0xd3c58c4b218692)) (q (w 0x6c413682ac9647 0x676520819d02d6 0xa72592c6f90b79 0x89c4e24b278496) (w 0x2ca61c08578938b 0x2cae1bc836f08f5 0x167a596c20f05d1 0x745204b2f8412))))) (q (q (q (q (w 0x11fc5024b31833a 0x7400f8550940b 0x11dc1a48aee9667 0xc0c32d4aef88fa) (w 0x2cd621a85348cb7 0x2176197885d1525 0x1352549c0230aa1 0x2cde365843b089a)) (q (w 0x1f1259cc44d0875 0x2742e64b3b82f6 0x2cfe1a38b1c967b 0xd6a490c1711241) (w 0x1744442435b86da 0x160c1de85869683 0x2d1632e82169687 0x119259dcb3b0ef9))) (q (q (w 0x2e43fc4b47818e 0x2d2e2ca85829693 0xf3a5a6c0c712a9 0x2cbc17e4b4f87d2) (w 0x181a597cb430b06 0x187432c48fb91f6 0x21bc37e41d583aa 0x87402289de8dfb)) (q (w 0x2d4617e8ae913bf 0x2d4e0c980cf0565 0x2d562e5899310b5 0x135a385c70b0be9) (w 0x285c1ab4b578146 0x2d6e297855096b3 0xbe25aec52f0a95 0x6c410e4b5f850e)))) (q (q (q (w 0xcdc2a84b61836e 0x2d96226843896c7 0x1e925afc27f16bd 0x1daa5b3c3eb07e2) (w 0x125c39f4b6989be 0x1a741e74b6b8ed2 0xf361c383cc96db 0xaca5b7c4351209)) (q (w 0x10a419a4b718326 0x2da65b487c28853 0x1dfa5b9c33d0eed 0x1244854b758a52) (w 0x2b760f38adc96ef 0x13f25bcc1e70b0d 0x1f3a5bdc32f0662 0x25f406c4b7d96d2))) (q (q (w 0x102419a4b7f88ee 0x42426a4405880a 0x13c2c04b818742 0x340134b838b06) (w 0xcbc208400d86d2 0xfa428d4027881e 0x10462aa85a6881f 0x28025c2c02f01cd)) (q (w 0x131a139c2730116 0x102c19a4a01870e 0x2e1e08584d28817 0x10f44f7800506b1) (w 0x6fc1bc856e9713 0x73c2ba46038c06 0xde41b688069717 0x2e3e2b4854a971b)))))) (q (q (q (q (q (w 0x2e461ab80050871 0xac2439c8730429 0xccc1d14b938c02 0x164c2b18334972b) (w 0xc5c0b683188ac7 0x14a4415871c862f 0x20ae1ba856e8633 0x2e5e243848d0e95)) (q (w 0x2e5c3aa84890f99 0x1ebc24b8746972f 0x1f7a3dacb970f6a 0xdbc4c24b99870e) (w 0x14c42e74b9b88e6 0x2e7e023821c973b 0xac4155809b04d9 0x2e8e12d82fa9743))) (q (q (w 0x20b25d2c3bf0261 0x11b44e844a18942 0x274622b8a54905b 0x26b2006c1a70019) (w 0x143c5a341a78a1a 0x168e28485a2935b 0x25625a3c0d716e1 0x144409d49598a16)) (q (w 0x2126286884896e3 0x2a0a521c50f1485 0x141c40a4a838a1e 0x1c7e285871e974f) (w 0x27224bac32f12e9 0x144434f49c98a1e 0x2eae2888a4a9753 0x1b6036800300dd)))) (q (q (q (w 0x2d3a037c5091551 0x14142074aa98a0a 0x2c4e0038b12881f 0x252a28bc5050a2d) (w 0x17a42e5494b8a16 0x6c4f44b4f9326 0x2eb60c98a4093d3 0x134a5d7c0230a9d)) (q (w 0x14bc4d14bb189b2 0x14a429d49a3900e 0x1eac1f5873c9767 0x1eac19e87d8976b) (w 0x2ee61ac847a976f 0x15ba5ddc0a10b9d 0x1f9a5dec54b142e 0x14ca5dfc7d90aaa))) (q (q (w 0x13c0f64bc18b8e 0x6025e1c5830b02 0x28242ae41818ca6 0x1cc41f6879e8abb) (w 0x160c5a1859e9413 0x2d665ac8550978b 0x2f1e29a85c709ad 0x44a5e4c3870af1)) (q (w 0x77c10e4bcb8132 0x2f3e022806a979b 0x2d525e8c0d30559 0x63c2984bd384c6) (w 0x2f561318a3b169e 0x1d25ebc4f51239 0x9540b74835906a 0x113e22785e697b3))))) (q (q (q (q (w 0x17ca2f3c6490cf9 0x2d5c17d46498aaa 0x10c42e4467d821a 0x2f6e218897c96af) (w 0x135205bc0b70c3d 0x63c2994bdd8216 0x2f861d086ca97bf 0xc045ec831305f9)) (q (w 0x2f9601182b097c7 0x98c51d80210559 0x6345ec82ac97cf 0xdb44874be98042) (w 0x153a487c47708fa 0x2fb62988beb86aa 0x2fbe00e801b0561 0xc025f8c0450601))) (q (q (w 0x95418d4bf38132 0x2f14102858297eb 0x606322818097ef 0xab2322c38109ad) (w 0x6541554bf981aa 0x2ec620a8bb097f7 0xa7a5fec10d13bd 0x2d840b74bff8496)) (q (w 0xb4c0b74c0196be 0x1c4c37a4c03859e 0x12c027890a8e27 0x11cc26583dc980b) (w 0x30260ed8ae8980f 0x1d7212bc2570555 0xe1c3dc475d81e6 0x3fc3ae4c0b8f3e)))) (q (q (q (w 0x31c05c87468ebb 0x1b660bd86d88e8f 0x1d1c3a080bb0ef1 0x1de645182128e8f) (w 0x228e3c2817b0fad 0x1fa258ac4311629 0x2e6a1bcc36f06f2 0x150404d8009073a)) (q (w 0x24dc5ed87e90b9a 0xde419a8a8508ae 0x134c48b8b151216 0x31c15043798862) (w 0x303606388949737 0x7ac2c38bc10601 0x24fa5e0c6cb021e 0x2a3c21b83010afe))) (q (q (w 0x17ec37a4c0f821a 0x10c44f44c1197a6 0x305611383289827 0x305e15e814b064d) (w 0x2fde2c185af17ed 0xab260ccbe90561 0x2cf260dc265167a 0x1fc0194b3d937e)) (q (w 0xe1c3e8437786ee 0x30761e883cf067a 0x213c3c0817b0fa1 0x6dc12147d1842a) (w 0x30860a5874c983f 0x17324e7c2bf139d 0x26c23b4c2384c6 0x248a613c0a3184b))))))) (q (q (q (q (q (q (w 0x8245a8492382da 0x79c2c18bc517ee 0x30ae1338a589853 0x256a616c3a10b0d) (w 0x28ec5a78ab303d6 0x1bd4131893f1072 0x124c4b8483997a6 0x30be2da8ba092e3)) (q (w 0x2b6a618c197134d 0x40c5d14c338aca 0x60e00781829747 0x26fa61ac1e517e1) (w 0x2e7c58b82ab003e 0x15445de81bb037e 0x2261bc869032a 0x40c17d4c398206))) (q (q (w 0x15540bd853a9877 0x2ca60e28b28987b 0x2b622bac6e30ae9 0xe845e04c3f8736) (w 0x31061ce8ab29783 0x1352621c39b1301 0x1842594c3011652 0x62c5c74c4581f6)) (q (w 0x311e2a9854a971f 0x3126283815313a9 0x312e2c983930b09 0x31362c983970b09) (w 0x313e2e789930871 0x29aa4bac3f512e9 0x1842535c33309d6 0x745714c518186)))) (q (q (q (w 0x176622185d895c7 0x19e2629c64d0c31 0xd842af4c558496 0x311262bc53b0a7e) (w 0x316630c8c4581ee 0x23ea628c0bf18a1 0x17642df48fb839e 0x192c382852b0b76)) (q (w 0x16ea2ecc6190c42 0x1b4c0b3852b0baa 0x1c1642182128c97 0x161262dc52f16b1) (w 0x1acc24c4c5d83be 0x8142c2432d865a 0x101c205449983fa 0x2e7c00d89be880f))) (q (q (w 0x102e0ca8b170556 0x22359c5290b7d 0x6fc4ce4c5f8196 0x1bae3758590933b) (w 0x15e2630c2270e29 0x318e29487190dc2 0xaaa62bc6dd18ad 0x1d62632c281050e)) (q (w 0x199c1294c67857e 0xc44189816e84a7 0x23de11288f698d3 0xc02511c1e51445) (w 0x402387c2fb0e1e 0x85a080c6170c6e 0x94a30bc13d1086 0x8bc195408f811e))))) (q (q (q (q (w 0x31c4b4867e84a7 0xc3e2f3830e8c6f 0xc022cbc5970b09 0x179e0f382fd1606) (w 0x165a421cbb51045 0x2ed454b496983c6 0xfa439b4a978fce 0x153a5b3cb670e5a)) (q (w 0x1a0438b4c6b8ad2 0x2af43a04c6d8c56 0x78c5a5474191d6 0x225e0bd889691d7) (w 0x181c55ec643040d 0x1c5e15a871698df 0x11923b1cc6f0ec5 0x251c37986af097e))) (q (q (w 0xfa441244bf902a 0x1cec15f872898e3 0x202e405821298e7 0x2b3a4c5c2271315) (w 0x138434a4acf8d22 0x2bc415844e189c6 0x2bc61638ace89c7 0x21ce0bd88731495)) (q (w 0x206c30380b309c5 0x292e0c78ba089c7 0x18ac27186810e2d 0x1c5e5ef8ba089c7) (w 0x2e860b882b50561 0xcaa5efc2e50425 0x1dea5d0c2151742 0x81a63ac7ad018e)))) (q (q (q (w 0x1408942078c4e 0x4340044c778006 0x31ee142816e98f3 0x4b2105c3030415) (w 0x1dc43ee4c7d80ae 0x295e1688a568ee3 0x2f42064c6350191 0x273a31ac2cd04b2)) (q (w 0x8942714c7f844e 0x2b14326818489c7 0x320e168816e9903 0x152a5b1c52716c5) (w 0x6640044c858362 0xc440b74c878a62 0x319e63387689913 0x322e3bb82bf0f51))) (q (q (w 0x5a373c6e70b21 0x2cb459340178366 0x293c4b54b2d8496 0x6442a8496b866e) (w 0x323620c868c949f 0x2562177c1cf05dd 0x11fc529495989be 0x3f41c684c894a7)) (q (w 0x323e0fe816e871b 0x1aea648c17b1765 0x1aee4ac8147157a 0x1f6a4acc02101cd) (w 0x1e6255ec795039e 0x284c5e84c939092 0x51c4af4a1381a6 0x32561d0800892bf)))))) (q (q (q (q (q (w 0x12fa50fc0c7143d 0x1cfa25fc4890176 0x1f4a0a6c14d028e 0x125c3cb4c97867a) (w 0x190c31980de9933 0x1d5c24b87e681bf 0x326664c87429937 0x32763ab84890f6d)) (q (w 0x4ac0988459015d 0x4ae1cd8a6e815f 0x1c5a41cc52f1071 0x2a9c4d9471782d6) (w 0x324e64987c2993f 0x32863cc80ff0f85 0x2dae64c895f16d5 0x1342651caa508f5))) (q (q (w 0xd3c6514ca58212 0x1e640e787de9947 0x28c4620887c994f 0x2a94418882b1382) (w 0x31065de834f14ca 0x2db2525c16b1495 0x11ea5b6c6c507d6 0x11bc4984ca9869e)) (q (w 0x32c4a1446f8046 0x63c0dd854a9287 0x217e42f82129957 0xccc1cb89d70fd9) (w 0x32be0f58008995b 0x2092658c39d0011 0x12243d94cb3976a 0x541bb47b38ea2)))) (q (q (q (w 0x2e8e1888ba286ef 0x257a1e6c50b0799 0x14341c645078a0e 0x1fee04d87fa871b) (w 0x1c4a4afc511118d 0x14144b8471384aa 0x25c61338c0e8a0b 0x2d3259ec0051679)) (q (w 0x142460e450f8a1e 0x2d36288881a8a13 0x1a7a5eac16b17a9 0x140c54b469f8a16) (w 0x37e0a480de8a07 0x28020a4c50118dd 0x280c65645018a16 0x51e0a381488a17))) (q (q (w 0x28da0a4c3eb079d 0x235c21d844d0666 0x27a400f8b069403 0x2a5e100816e946f) (w 0x2eaa0fec1fd03dd 0x2efc40e4b0790e2 0x307619e87ba981f 0x225e2c2091789)) (q (w 0x6545de4c6f84c2 0x1e2c243878e995b 0x303e60787e28f17 0x1f3c65ac4870f6d) (w 0x50e0a1875e996f 0x1f7a4eec33713b9 0xfc439e4cb98a52 0x328c0da8c409977))))) (q (q (q (q (w 0xcd2620ca65163e 0x11fc4f34a0b9416 0x1e2e3c5879693cf 0xcdc2df89210a7d) (w 0x248623b847b082a 0x13ea5fcc26117f1 0x76c0b74cbd82a2 0x33062948920997f)) (q (w 0x2dde60289df16ed 0x842452c0d51149 0x1c4c5a74211844e 0x98c4b68c058a62) (w 0x98c386892c92db 0x98406a892a8e1b 0x23344948a509987 0x34c66049298196))) (q (q (w 0xacc0518a409983 0x331e0848a78998b 0x1d22664c5130c1d 0x1eea665c73f028e) (w 0x196a0a3c761028e 0x196e18082fb038a 0x1b1a3b0cc6f05f5 0x135c26a841509b2)) (q (w 0x6762da819c8d8f 0x3336053815b01c9 0x11fc24384770f6d 0x2cc0698b6a999f) (w 0x7a60f48c2c96d7 0xc02668c0d514a1 0x33560f38cd384c2 0xdee074837b01c9)))) (q (q (q (w 0x131252cc26514b1 0x205435c894713ce 0x2ee24f3c6f30166 0x2ee621e83310896) (w 0xc0417e8b4b17e9 0xcec3464bf583d6 0x168c03780c50182 0x137426d86af0fca)) (q (w 0x335e40a886f0a32 0x314060835d0d19 0x335c3ea85a300de 0x137426d88250d5e) (w 0x1edc40a886f0a32 0x1f0c4b68037196a 0x332c66087668d1b 0x279c23f849701ea))) (q (q (w 0x1b5c37d8b69128e 0x2fd438d81470ec6 0x51e3468cc90a66 0x1b9a3b1c05d0e79) (w 0x15cc2bc86510392 0x1d8c3d583870a0a 0x205443785a10a52 0x1f943ec87190dc2)) (q (w 0x136c26e84e30fbe 0x206a328c773128e 0x14a449086e78166 0x11fc38d86fb0dae) (w 0x113409947638fbe 0x2f6421e84510626 0x56c495847714ae 0x1d4c099c05301a6))))))))) (q (q (q (q (q (q (q (q (w 0x1cca39cc0070e72 0x1ce43b187f70266 0x194423f849709c6 0x1c66485130ee6) (w 0x5ba099c1470d1a 0x19465941478472 0x1941ac44e380b6 0x11dc23d843d0662)) (q (w 0x1c271847f0dce 0x23d2099c1330d1a 0x1f0c4b681330a66 0x138e66180088267) (w 0x16fc1ae85d50cd1 0x10742318087149a 0x1f943ec80090a52 0x136c26e87df0f6e))) (q (q (w 0x20543578947104a 0xa4c65b871b0df6 0x107435946518a26 0x194616f86508cd3) (w 0xd7438a8af1064d 0x1d8420e84630606 0x136c26e87b70fca 0x20543578947104a)) (q (w 0x144c65b862b0d02 0x1a3609984e30ee6 0x1944359ccd50011 0x1d82328c68d0266) (w 0xad443283270606 0x4cc328800917f2 0xc040f38c048ca3 0x12fc3ab468d84c6)))) (q (q (q (w 0x138c00487b71252 0x1f0c09986510d1a 0x12fe5dc89048267 0x324a129c2c904a5) (w 0x1a3640a86518c4e 0x61c10e41338266 0xb3415646e7847a 0x1d4e55b87608e73)) (q (w 0x2cda3b1cbb708c5 0x2ca23b3c0070092 0x98429484d90dc2 0x1f943ef89470e32) (w 0x4cc3b380090fb2 0x10541cd87628ecf 0x136435784d309aa 0x1d8e3db8947102a))) (q (q (w 0x1b6a3b3c1330ece 0x136426984d50866 0x1d9e3b38133128e 0x1f943ef8cc11935) (w 0x1bec65a87d58fb2 0x1d9c23f871b0dae 0x32d45e084e28fef 0x1d9e09987670fee)) (q (w 0x1d9c35981e71859 0x1d9e09985330fee 0x1f946538c630fbd 0x10cc00447f78fb2) (w 0x13541c087f690cb 0x1d9c3b9894709b2 0x10cc64a47f78266 0x1d8c4b984d309aa))))) (q (q (q (q (w 0x1fde09987f70ec7 0x293423d85ed0fdd 0x1f7c3ab852901a6 0x135c20a87d90fca) (w 0x17b638d86d708fe 0x1f9465388f90fbd 0x1b842f683810fb2 0x121c3db84970e32)) (q (w 0x229464a84d68bdb 0x1fbe23f84870f6e 0x241d088f514dd 0x121c3db88a50bda) (w 0x1dcc29987f708fe 0x1baa2f6c1330ece 0xb840e583270592 0x16fc2bc85730baa))) (q (q (w 0x135420a8381149a 0x1b8426c83b309a6 0x209429486810df6 0x18ac38d8719128e) (w 0x1f643f287990fbe 0x266a0e5c7630b42 0x1d9c0e547638146 0x1f520e5ccc90266)) (q (w 0x7a438d86d70df6 0x121c3db88a50012 0x14cc2f681cb08fe 0x25b400441cb8266) (w 0x118c6588bb68bdb 0x1edc24388150d5e 0x135420a84370862 0x1d9e09981cb09a6)))) (q (q (q (w 0xbec21b89c71845 0x26ca3eac2630bda 0x1fbc5b5853109de 0x189c3db843108ee) (w 0x251c40a847f090e 0x136409981cb0faa 0x23b41ee41338ece 0x1d9e4f084768397)) (q (w 0x4ce09980f11031 0x2eea3eac0a10011 0x54c09947ef813e 0x1fde2948bc88267) (w 0x323240cc93709ed 0x4cc3f348f9883e 0x248614382a8920b 0x2f9a494c199134d))) (q (q (w 0x98c426496d97a6 0x266e48e8afe92e7 0x1d12288c5110f55 0x14343e149a78296) (w 0xd4421e891e8a1b 0x1451b4351800a 0x27860f28300923f 0x2cda235c46b07b9)) (q (w 0x240a4f3c007021e 0x133a214c9090852 0xe6426743d587aa 0xccc1de87ec9207) (w 0x28de06a8b0a877b 0x295e1cc810f09a9 0x2255bc2270429 0x10cc3784aa19542)))))) (q (q (q (q (q (w 0x240e481895295e3 0x292a585c4251101 0xe4448e499d933a 0x133a594caff1497) (w 0x11ae2888b2908d6 0x2ca64258ad90011 0x2421989190851 0x1d9c269442995fe)) (q (w 0x2ca41c884288ecf 0x11ac288884b14e2 0x2c2c1ea44299106 0x144421483f51336) (w 0xe744f343d595fe 0x14341ea888287eb 0x301c1a2833487ab 0x2bfc27484eb0a3e))) (q (q (w 0xf52214c3d50a22 0x220c2148aff0a42 0x24944eb43d58a1a 0x2162214c9371366) (w 0x10ac4a9446b82f6 0x11ac3e944eb8666 0x14363b7846b8f06 0x2c2288cb210fd1)) (q (w 0x1dbe07380ed0512 0x18aa1e1c3c30b01 0x14043e1488387aa 0x198a48cc7df0f56) (w 0x5143924663803e 0x3fc2624925829e 0x10544a5499b87aa 0x2bfe0a9879e93cf)))) (q (q (q (w 0x1d2a585c1530f8d 0xf5440b4b298296 0x52c39f4b378a02 0x2ee61ea894696d7) (w 0x14bc1e2893709f9 0x2e43f94bbb9432 0x13da3f9c3d5182e 0x146a5e9c32f0662)) (q (w 0x2db61ea83eb16da 0x2fd63d589e71309 0x2d161ea817b1689 0x2062602c1530f71) (w 0x206650c852f078a 0x1a3240bc8171231 0x54c346c3d505be 0x17a250cc60d0f9e))) (q (q (w 0x27ac4ec427184e2 0x265a4f5c3d513ee 0x5dc1504997866e 0xf9421141778582) (w 0xa92160c43f07c2 0xf5441142a58136 0x2eec3ae8816980f 0x1f7a3aec3d509b2)) (q (w 0x1c644a588af13d6 0x1054305881787aa 0x1d7427984f51416 0x28643e187ab09b2) (w 0x54c4c781a68ebb 0xf543f5498f87aa 0x1f7c1c3898e8fd7 0x1d743e7881907d2))))) (q (q (q (q (w 0x1f8c3e187ab09b2 0x265c239475d9432 0x246420a838113ae 0x1b5c07f899b034e) (w 0x1f9c38c871b115e 0x1f643f187c309b2 0x1d7450c860b07aa 0xfa420a8990834f)) (q (w 0x69c5e987cf130a 0x1f8c3d587c309b2 0x69e1ea875d1432 0x5145b5475d8a3e) (w 0x25fc28b8750931f 0x1e741f487be92ff 0x25fe1ea897e9323 0x1f7c29889e71365))) (q (q (w 0x11fc26c8978932f 0xf543ae81a70f9e 0x1d760a7872c834f 0x1b1249ac34b1269) (w 0x1d7a3f5c40f0fd6 0x39a4f3c153028a 0x18624f5c0a7019a 0x35c32b4a19858e)) (q (w 0x2dae11383248caf 0x285c23d80211631 0x1c52616c52f0692 0xf544ea471587aa) (w 0xf544e687de93ab 0x273626c87ab0ed6 0x1e62646c1450ed5 0x11344dc4c95834e)))) (q (q (q (w 0x24b4489870c9373 0x32c633180089227 0x261421a858503d6 0x13f41e283bb192a) (w 0x2dec27c8bbb1372 0x1f0c27c851f139a 0x26e65fa87de89f3 0x27363a882bd0f05)) (q (w 0x2dfa5ddc25d197d 0x6c50d4bf5984a 0x2aae5118aaa984b 0xbea32ec3d50cb9) (w 0x1f3a5ddc2fd1776 0xf5430684d91086 0x2421a85cc9087 0x62c5738b9f05e2))) (q (q (w 0xc4c18889c702de 0x17c30488791556 0x32544218cb3847e 0x32cc428484389f2) (w 0x13e43068c951086 0x32ce42b87109087 0x14624d4c4151351 0x1b1426183cf0582)) (q (w 0x18fc31c88af10e2 0x108a160c3d50c76 0x10fc046849307c2 0x252c4a38823169a) (w 0x1eac3ef87cf0fce 0x18342da84d908be 0x35c496442387aa 0x12c61c443f8332))))))) (q (q (q (q (q (q (w 0x108a249c83d14be 0x1e3a211c7c30c12 0x114c13844c382a6 0x5e423985cd011e) (w 0x21041508337048e 0x140409b80fd07a6 0x22bc3118871082a 0x1c6438d871d1296)) (q (w 0x1f1c3be8641070e 0x18342da84d90f3e 0x69c0a983d50ee6 0xc02047c8430846) (w 0x4843888271808e 0x23c131843f0926 0x210c30684230986 0x182460281a709f2))) (q (q (w 0x1eaa047c4230c1a 0x14c449b84d9132e 0x1df2047c08f0847 0x14061ea87c5112e) (w 0x23a2fec82d0bf9 0x282a047c7c30c12 0x208e27984f517ae 0x13cc26c88170f55)) (q (w 0x205e411841509ea 0x208e5118c391555 0x13e404788170c1d 0x20b61f487da902f) (w 0x2404382c10279 0xf545b6873700b6 0x2e642da845f0fd6 0xb6401680ee8583)))) (q (q (q (w 0x1f3c0a982c08fd7 0x136423b897d0166 0xa440b742c18c16 0x4740ed86010ad2) (w 0xbec17c835510aa 0x210e2e085c71046 0x7742b48bed0011 0xc4c180816f03ca)) (q (w 0x171c42181210622 0xb043d541dd886a 0x2152160c79903ba 0x2d9c456484386aa) (w 0x2b9c06c81530476 0xc4c178816f0f9e 0x99c3d588431046 0x12ac2fc85ff0b9a))) (q (q (w 0x1e640ee8a610582 0x17ec51d42c18c16 0x7741608c23032a 0x62c63541dd8f32) (w 0xd540cb85508583 0xc4c5c7816e915b 0x77457288ad1046 0x205c04781a70f32)) (q (w 0x41c42b41dd89f2 0x2dfa4a3c2f905fa 0x22842e1860505b2 0x29840b787fb03de) (w 0x30ec00448a188ee 0x251c45081e110ae 0x11cc2a0897d0926 0x69c27c81dd0f32))))) (q (q (q (q (w 0x28344e248a1902e 0x1e943bb874502b2 0x1d3a4a3c3d50f3e 0x2f243c087db138a) (w 0x1b3436286890dbe 0x7140a087cf0a32 0x2408382fd015e 0x265e1ea847f0a4e)) (q (w 0x265e4cb810315bd 0xf4c1e883871059 0x265c4a3482d87aa 0x182c26c84930ee6) (w 0xf1c255847f14c2 0x1e6445089e9093a 0x23c27c881703ba 0x21e417d48a1834e))) (q (q (w 0x1b144c487ce932f 0xf5407884c50d6a 0x265c331847f05f6 0x1e6445084150b8e) (w 0x69c27c88170c16 0x1c38848a189b2 0x224c4cb7f17ea 0x262421a85c704e2)) (q (w 0x196a138c1a70f32 0x170c016890110a2 0x9c416c860501de 0x69c3cc85690ee6) (w 0x300c0c782aa805b 0x1e64016827184c6 0x2f243ef402d834e 0x1b7c18081c50cb7)))) (q (q (q (w 0x1b7e1ea85190d8a 0x36423e83371059 0x1b1434e86df04ce 0x1f6a34ec3d50a32) (w 0x105443a8387182a 0x146436686890d3a 0xf54181852702a6 0x11fc25589470f9e)) (q (w 0x48c0938121005a 0xc440b782710ee6 0x182c3cc88a10626 0x13640d3808f09f2) (w 0x153a016c1dd102e 0x15a401683550322 0x2284188831302de 0x13e440b81a70f32))) (q (q (w 0x17146428604805b 0x215a0c8c56916fe 0x21e417d82fd008e 0x2bf42a842718f32) (w 0x9c6138800306aa 0xc040c887eb00d9 0x32cc0b78047000e 0x5ba036c31315ca)) (q (w 0xc4c572806d133e 0x2bf42b4854c80db 0x1b4001835502de 0x48409383130246) (w 0x1b63cc8ae504e2 0x2d220c8c8791965 0x1f24576874b044e 0x1d42138c3d50efa)))))) (q (q (q (q (q (w 0x15361ea878310c2 0x2bc0a0897f04e1 0x2b940c88879000e 0x124c23f8773128e) (w 0x52c13840af8956 0x251c4bf81918e96 0x1364057843f0ee6 0x12ac23f83c70c16)) (q (w 0x190c60a854c815f 0x54c28c86cd0d12 0x12ac23f87730322 0x17f449f427187aa) (w 0x2bc181827104c6 0x24dc27b879900da 0x205c30581dd005a 0x23c27c81a709b2))) (q (q (w 0x1f0c211802d8f86 0x2be0f2800880db 0x1f3a036c60b00d9 0x26e423f87e30a2e) (w 0xb403687ab17a6 0xc02016c4d9011e 0x2d1c2498121015e 0xb43e1406d84c6)) (q (w 0x87c1818b50805b 0x171c56e408f864e 0x208c51182f912fa 0xc407741a783ce) (w 0x300403685c717ea 0x2cbc54a830102de 0x48418881270626 0x247419a8523034e)))) (q (q (q (w 0x13e427984f50c1a 0x229a018c02d03ce 0x2612036c3c50776 0x13dc093c44d08a6) (w 0xc45e9881900da 0x30b2018cc95005a 0x69e297842917ae 0x7763f088a3156d)) (q (w 0x714180812105f1 0x11ac0bd8247042e 0x27aa138c7d30f06 0x24d43998009005e) (w 0x149c61e8c21029e 0xc0c51283a313ae 0x13e415f8c7f064a 0x1b5c3158681005a))) (q (q (w 0x1e1c1ea82270e36 0x2f5c27a8c9504e2 0x1c6c31187731592 0x18340d3871d10fe) (w 0xf5427c802d0062 0x1c7443f877303ba 0xb4018860d034e 0x69e29183d509f2)) (q (w 0x2a2432b88790bd9 0x69c41c8bd71592 0x69e64a802d09f2 0x7764c284351961) (w 0x87c4e781530a01 0xafc40e85530b66 0x25e43e6427187aa 0x77423f878704e2))))) (q (q (q (q (w 0x16140f583d509b2 0x13dc1e083c50776 0x1dcc5e98c95024e 0xb40d388190062) (w 0x5ba138c1a70c1e 0x24b425c818d0c6a 0x7ac271893d1226 0xf141dd89690b0a)) (q (w 0x20645e9812709ee 0x115c61143c7805a 0xf1c1384423889a 0xc664a8031034e) (w 0x5ec3c141a78c16 0x2d143c142718fa6 0x7ac0ee43c78fa6 0x54c3bc840e83bb))) (q (q (w 0x251c1e38191044e 0x13640ee847f0956 0x18242c281c50ee6 0xf140188c9500da) (w 0x206409384f70776 0x1b60d38bd3005a 0x300c5f38bf9195d 0xeec2c28c9512d2)) (q (w 0xc409384f7078a 0xb40d3881917a6 0xf5438d402d80da 0xf54446813c8063) (w 0xf5411987f880db 0x69e1ea89ce8323 0x1f32047c08f0655 0xf544a441dd82a6)))) (q (q (q (w 0x297c025883c878f 0x26140938b888097 0x2f5c5184429805a 0xf54385446b9592) (w 0x2d1c06a80088973 0xf5409c44e38566 0x4f61ea813c8273 0x1462231c3d508c5)) (q (w 0xf5409d44f787aa 0x4fe1ea813e8277 0x1312263c3d5098d 0xf5428d44c587aa) (w 0x119e1ea846689f3 0x1192234c3d508d1 0xf54264446587aa 0x14061ea88528993))) (q (q (w 0xf421e7c3d5079d 0xf541e943d187aa 0x145e1ea886a87a7 0x231a28cc3d51035) (w 0xf543fc451b87aa 0x17161ea89548a9b 0x210227dc3d509f5 0xf5441345ed87aa)) (q (w 0x181e1ea86068bfb 0x2052315c3d50e31 0xf5438e463587aa 0x1a761ea897a8caf) (w 0x27f236fc3d50de5 0xf5441246f387aa 0xc661ea83188e17 0x19e238cc3d51499)))))))) (q (q (q (q (q (q (q (w 0xf5447d467987aa 0x1c761ea8c628e37 0x21ca3bcc3d5112d 0xf5417647eb87aa) (w 0x37e1ea80de85db 0x31823fcc3d518fd 0xf5462a481587aa 0x20661ea885e902f)) (q (w 0x236240dc3d5181d 0xf5430b482587aa 0x5261ea81488c2f 0x4ca40ec3d51039) (w 0xf54636413387aa 0x20e61ea8c70904f 0x1b1a28ec3d50a39 0xf5465e46c787aa))) (q (q (w 0xf561ea89049083 0x18d2429c2611601 0x249c2144207840e 0x2186357846690bf) (w 0x5ba435c02517c9 0x11a2439c6ed0bba 0xcf42344875911e 0x67e00e819e911b)) (q (w 0x1ec244bcae30439 0x21f2284c3870a12 0x6c48f48a18722 0x23664ee83d0918f) (w 0x4b247dc81309f1 0x8cc28b490580a6 0x11ae276846a9227 0x124624884950d29)))) (q (q (q (w 0x87c24ac40b0ee5 0xca460a8327056a 0x2d640ef8534923f 0x251e11b805f043a) (w 0x16a24a4c7f10275 0x1b1437784f9076e 0x35c55a43ef87de 0xf8426e84f892ab)) (q (w 0x11dc142844e92d3 0x3cc09d4285855a 0x25e60858be2889f 0x36a382c7050279) (w 0x20324bdc003000e 0x2c424bfc6390d8a 0x22401d800f034a 0x4f409d82150426))) (q (q (w 0x261613c86430cc2 0x28424c4c43312c5 0x265e0c7856505a2 0x15724dcc8ab09f1) (w 0x2614194455d835a 0x2e824c2c6890656 0x18124e2c6890cc2 0x220c3624285850a)) (q (w 0x27763218606939f 0xddc07349e9827e 0xc94441868086ef 0x27f644186ee864b) (w 0x1a72505c21f0e29 0x22ac1e84a0d839e 0x28461f4880d1157 0x24ea511c3030e29))))) (q (q (q (q (w 0x84a518c37306da 0x9845f94a4d8452 0x2ad645784c89557 0x2ade086809d11ad) (w 0xac4156819318dd 0x2b962fd85cc95c7 0x1542588c2d30559 0x16545974b49832a)) (q (w 0x10741e34b6d8b06 0x2e26357806e96ff 0x1f725d0c41d0991 0x8f43b94bd78a52) (w 0x2fb61dd83a297cb 0x5ba5f9c2150ee5 0x1e525fac2d905ae 0x92c3ca4c0385f2))) (q (q (w 0x223e4478464981f 0x2dc2616c6e50b21 0x4ea459c3cf1166 0x220c5104c3981e2) (w 0x1e443bc87749443 0x107426247d18fa2 0x30f620e84689877 0x1d7e3c786d10ebd)) (q (w 0x1df43a588c50fe5 0x231618189d48fe7 0x16aa62ac4d909f1 0x79c04749fd93fa) (w 0x123405d846498c3 0x31ae357863498c7 0x17ba636c2330b51 0x17be32b8a21119e)))) (q (q (q (w 0x31c638c24b0bd9 0x11a6635846898ff 0x1b7a642c6750c0d 0x11841e94c95818e) (w 0x2882230c6a1027e 0x14241e74caf844e 0x2c96592862a8a13 0x2752658c8710cad)) (q (w 0x31843b94cb3856a 0x31f627a8c7c996b 0xae01580cf10d9 0x2ee2436c0b30dbd) (w 0x32fe26c8cbd88fe 0x90a3eac7d514c1 0x195a660c16b02da 0x67c10e4ccb8dc6))) (q (q (w 0x33564148656833f 0x28c1354cd78a76 0x336e1f884f899b3 0x203230dc2750c35) (w 0xcdc18c4cdd87d2 0xcfe0d5833e99bf 0x4ea670c2bf13a9 0xe5c5ee4ce393ba)) (q (w 0x10741c384c899cb 0x339e3bd87770f02 0xf72674c6610fa1 0x189c09d4ceb8776) (w 0x1204242869499db 0x33c6119871499df 0x5560aa83090e29 0xcf4430c8610c69)))))) (q (q (q (q (q (w 0x1d043a3854c99e7 0x33de0a987c899eb 0x1f2267cc1450da1 0x87c5104cfb9992) (w 0x320a67fc21d19fb 0x16c1224c83859a 0x1144294d01973e 0x2acc298893e90a7)) (q (w 0x7940f38a3b032a 0x97e12f87e49a07 0x14922bccccb0af1 0x31d42334ccb928a) (w 0xafc3cb4d0580de 0x11fc34d87869a0f 0x153c67486069a13 0x342e10f80cb0432))) (q (q (w 0x14d4418881b0fcd 0x5c432e82149a1b 0x34341328d0f8566 0x39415a81b705b6) (w 0x12c423f821f1a16 0x33a2686c4b3155a 0x86429a86070aa2 0x38c04b82ad0b9a)) (q (w 0x2ba46858d0d1186 0x17a4556821f15c2 0x31f2071c4b3095a 0xc5418d80a70206) (w 0x1f44a280e30406 0x1841ed81fd0012 0xe4c1df8cc10ee6 0x12c44a28a850c1a)))) (q (q (q (w 0x32c46a40e380c6 0x7f607780e7183e 0x7f422c80a709f9 0xeec030800900fa) (w 0x38c30685250c16 0x38e02480630806 0x32c0fe80951a1d 0x307c46a87730012)) (q (w 0x184660802f147a 0x182c27684e9124e 0xe744a2860d0a4a 0x87c20180e30722) (w 0x26463e40e380c6 0x307c0048ccd014e 0x14944a283c9040a 0x2405381fc8433))) (q (q (w 0x1f403b82190a3e 0x182c306898100ba 0x86607180630806 0x3b460f8d0f11a9) (w 0x147c0fe8091012a 0x1dcc306860b043e 0x2ba438b8d0883fb 0x6bc2a5852f0af6)) (q (w 0x90c60f831b0b36 0x1edc1ad83c9040a 0x14942528945155a 0x1dc19b800903fa) (w 0xf74660805d00fa 0x100c306860b1302 0x1de10c80e300c6 0x255a03ecabf0ee5))))) (q (q (q (q (w 0x92c34e40e38412 0x81611e8ae683fb 0x146210cc3730825 0x2774424435b818e) (w 0xefe62c813a8777 0x30c15b82bb060e 0x146451087150c86 0x1c8446b44138c0e)) (q (w 0x2e1222cc007021a 0x326466e44ad82b6 0x13f60678c5e8967 0x16c573853315b9) (w 0x15ee0f3823b00c6 0x3ae075807b01d1 0x1b6234ec2cd02dd 0xe044f147178aaa))) (q (q (w 0xb3412a82ac9093 0x31c43a8a829187 0x1f3c55487aa90eb 0x135447484d692af) (w 0x244e0a7891291d3 0x2e7c10f8a230ea5 0x16c42880450036 0x51c10e49e3854e)) (q (w 0x278a12ac2550dce 0xe1c2bc49e38c16 0x1e84334879a947b 0x1e863ce87a70f46) (w 0x1f123d3c1531651 0x2d343cf48c19182 0x12262448722950b 0x1ab45dc8bb108c9)))) (q (q (q (w 0x3c464e8b298062 0x2cc3db81530dbe 0x1f3c63780d7019e 0x2ec664e870a970b) (w 0x1f943e18c9d0b45 0x1edc3e780310d5a 0x2e1406b80cf0166 0x30f25c2cc6f04c6)) (q (w 0x182c5c24c1f867a 0x1ece3d987c8970b 0x1f8a61ec4df180d 0x2cc5a64c5f844e) (w 0x20545a687a498fb 0x33065a687aa9933 0x32624f1c9e31709 0x2cc28c4c998166))) (q (q (w 0x1dcc3048c98999b 0x11417e830313c6 0x54c3e74c99970a 0x32663058c9919d3) (w 0x28265b38a090f91 0x2d9e5c280471931 0x205264cc0471709 0x20ee3f186df1076)) (q (w 0x3426087810716f9 0x32643b980b31075 0x2d9a41dc9e30c12 0x182c41d885100ba) (w 0x79c2c1483b970a 0x1ce612c873893c7 0x2d9e3cc844f0ed5 0x15725c2c2370ee5))))))) (q (q (q (q (q (q (w 0x2c444394c9986ca 0x264c04e876310b6 0x98c37a893f189e 0x6c446d816e9623) (w 0x6545998b589a17 0x343e05e84669a1b 0x146e3e4876d0a35 0xac22a2c5450ad5)) (q (w 0x1054231456b9076 0x109c02481ca8edb 0x24aa688c34f1382 0x4cc3aa80d3186a) (w 0x98c54480091a22 0x1edc24387e69513 0x2a26304847f1512 0x2fc6131804717e1))) (q (q (w 0xad42e884b90fcd 0xab45b481531846 0x26408688790142 0x2d0225cc00904c6) (w 0x28ec59e82b502a6 0xc0c13181951132 0x14bc5884b4194be 0x117c5a0871112e2)) (q (w 0x24bc52f81ff04c6 0x10d406a847c9623 0x2c443f34b41869e 0x2425c8b410f6e) (w 0xf54544860917e2 0xaca544c7cf0c12 0x2c4659e8c1b1a16 0x7fc18188850ba2)))) (q (q (q (w 0x2425c892f14be 0x98c24b82cb17e2 0x98c588415982b2 0x125e52f892f03fe) (w 0x2a2430481590fcd 0x28424b41598f9e 0x8c49644979846 0x6c36744b9804a)) (q (w 0x1eac0ac86cf84c6 0x7fc3fd41598c1a 0x1fec00448859556 0x24bc0ff8d0a9513) (w 0x1a420183a69623 0xc9a60dc8991162 0xddc29249499292 0x216c22a89490282))) (q (q (w 0x271c07880930c1e 0xb7415a83031622 0x2424b828b0bf6 0xacc15681b117e2) (w 0xccc60d409384c6 0x151c2fd860f10b6 0x297c604810d0e1a 0xa2c2e0816f0126)) (q (w 0x6c45f88009092e 0x304413182b3055a 0x28ea049c263055a 0xa2e49f8c111566) (w 0xfe403c84230259 0x1e9c09e40798102 0x261c19885e90c16 0x85c32f862700f2))))) (q (q (q (q (w 0x1dcc0f7857f00d2 0x28ec6818171031e 0x244065893d0166 0x22140b78aab038a) (w 0xa3c04c82630e1e 0x2a241458009092e 0x1a203ccbf10126 0x14bc2bf89870806)) (q (w 0x50428c406983de 0xccc034806300b2 0x271c2f4860f0662 0xa3c38780790bf6) (w 0x2aac04c8091110a 0xa2c49e8009092e 0x2fc404980b31512 0x56413186cf0f56))) (q (q (w 0xacc5888a5e80d3 0x2ff203cc263055a 0x121c27b408185ea 0x5662b582aa8127) (w 0x22e20c6c18d05a6 0x89c55e41ef80ba 0xb760038b3c8517 0x330a1bbc2cd1285)) (q (w 0x1451b4423800a 0x9061208996892f 0xef22b5c04b1511 0x22ec48143bd878a) (w 0x17ee19789348b83 0x1da386c007156d 0xcc4093407782c2 0x58600181ee824f)))) (q (q (q (w 0x4ca0f7c45f1a09 0x53c0c841338bd6 0x22160038b768323 0x206a45dc1e716d9) (w 0x12945ed481b8bd6 0x24d62558bda9207 0x27824a1c33d10e9 0x1a1c0494949821e)) (q (w 0x2236063888c8d0f 0x1eb2444c88910b1 0x142628483d1183a 0x1dca4cbc0b30279) (w 0xdbc2a24187830e 0x1516583865686df 0x1f143e588c119ad 0x117c64e880c8f97))) (q (q (w 0x5340a1874a938f 0x5360a987c48287 0x131626286b70275 0x1ade3a480b90ef5) (w 0x2b9a4f0cca11231 0x173a51bcadb0376 0x2662544c43504ce 0x11408a4999835e)) (q (w 0x14003806a9557 0x2ade5cc87c29567 0x255a55ec0b90dbd 0x255e3d587e3156e) (w 0x5460a883eb180d 0x1dd256dc6a1079d 0xafc3f04b079a0e 0x20e43f04b118f06)))))) (q (q (q (q (q (w 0x17a259ec7a90f9a 0x25fc09d445588aa 0x2db640489ea92ff 0x51a45fc8bf0f31) (w 0xcf42314147847a 0x135459c84d696ef 0x160454b85869673 0x2a5e1ce8cc68b03)) (q (w 0x14cc2df82471131 0x1e925ccc5b50a4e 0x31c3bf4bf1992e 0x283e1d08a0e8eff) (w 0x1e52355c6ab08c5 0xe843b34c0987d2 0x1d9e419843112fa 0x118c4d68b730efd))) (q (q (w 0x23fc38a477f88ca 0xec0f981d69067 0x24420ebc2eb05d2 0x2f6c3db42eb8092) (w 0x9ba5b9c47f090e 0x31ac2d1426f8136 0x10d45a08b9c9837 0x14a44ca4b4184ca)) (q (w 0xa240734b9d867a 0x1245f6428981da 0x1186313846097db 0x31c3138b710eed) (w 0xbb260ec6df0c6a 0x32c428442ed839e 0x30d60a7872e8a13 0x240439b814f1309)))) (q (q (q (w 0x3276492813a992f 0x2c4225cc4b906ad 0x2ad260ac327182a 0xe1c315863508c2) (w 0x1eb45ce87ba956b 0x2a823ddc7c10f7a 0x1ef6538887d0092 0x2dba538c90b0059)) (q (w 0xed42b94aa1800a 0x69429d43ad875a 0x251439141a5835a 0x16aa0d6c8510296) (w 0xda61b38369106a 0x20d613280991131 0x11da5b7c52f0fdd 0x270a661c427093e))) (q (q (w 0x270e2138993154e 0x2a9e3c985290f21 0x1c2a5bacb750f01 0x73c41b4cd7890e) (w 0x29a451883349a07 0x157e36e855e9463 0x113a682c65903b1 0x2afa227c6070c86)) (q (w 0x10044804abf90ae 0x53c39b44018806 0x34460a7873c9a0f 0x149257acaf50ee5) (w 0x2a92258c4b107f6 0xcd22a4c5490bfe 0x335a56acad5171a 0x28fc5154b8d87be))))) (q (q (q (q (w 0xa44ac4d13885a 0x181c330821292b3 0x345e4c286069a2b 0x338a68cc2251309) (w 0x112c0734d1b81e2 0x33f615a8cfc9a3b 0x1f0a68fc60102b1 0x209c39e4d21883a)) (q (w 0x19c3b98851104f 0x2882691c2b50c1a 0x2142692c9011a22 0x34943b94d278c16) (w 0x2fbc15a8d2300ce 0xacc0df8bd89a47 0x52c3aa4d258562 0x34a630587a68eab))) (q (q (w 0x29ba691c0611a45 0x34643034d2b8726 0x34be65382129a5b 0x82a5d6c0051759) (w 0x82e1958327043e 0x3472698c06110a1 0x27403c4d1d88a2 0x98c49f8c4f0142)) (q (w 0x240868cd29a67 0xe7c023858499a7 0x27404c88fc9a6b 0xf041e285b29a6f) (w 0x76c11c821c8783 0x17c3b943c58326 0x34ee30589e69a73 0x288269ec3e9180d)))) (q (q (q (w 0xf7c56d4d3f8466 0x246a56dc5250c6a 0x17bc385491b82d6 0x121c5dc45ef844e) (w 0x350e19b88749a83 0x2a4a64fcc9f12f9 0x6fc5de4a938042 0x7042b74d458a96)) (q (w 0x32c41e841c186fa 0x209623f882486fb 0x2e6a6a3c6431505 0x18da6a4c0310c46) (w 0x236c074463781e2 0x352e05080970e1e 0x352c05280a90e1d 0x2a65e28582814b))) (q (q (w 0x1cf25e2c5f912a1 0x9646274d4b8466 0x1f1c59b879e9a9b 0x34fe0a78d3e966f) (w 0x4aa316c6150c59 0x234264412b91ea 0x18d435c80f90dbe 0x13644dc83ce9a9f)) (q (w 0x26e626b84d30702 0xe043628c55099d 0x3c409d88b30c72 0xed42c748b39372) (w 0x1b7c171829e876b 0x163e30386750172 0x343a161c2c30541 0xb5c14849b9891a)))))))))) (q (q (q (q (q (q (q (w 0x30409f42d78156 0x9fe13f889898ab 0xcfa61ec1571879 0x354628e8d0f86ca) (w 0x354e0c981950265 0x153a57bc34715ed 0xf320d7c1bb035e 0x80c60041bb9962)) (q (w 0x275417185ec879b 0xf3417c4d558dbe 0xf360ca821d17f6 0x7c400480cb1245) (w 0x102c12c814683e3 0x198410b492397f6 0x8743b94d578c0e 0x236646c813c9ab3))) (q (q (w 0x227a5adcb5b0fc9 0x1f926adc4db09ba 0x2b543b34b0d961a 0x2cec063851a9abb) (w 0x6a410a451b8efa 0x18f431181731736 0x1d5a6afc63f10fe 0x16742d94d618172)) (q (w 0x173e2e787e48b3b 0x2244ac8950279 0x359602f8d6380b6 0x1f9254aca950fc9) (w 0x237456f4aa19542 0x99c3f785cb1326 0x15bc0df80ee9acf 0xc8c40e41c18382)))) (q (q (q (w 0x1bbc2ac83e70b56 0x1dca1f3c48b1106 0x53c399455980b6 0x2ee05d81909ad3) (w 0x6460a7814b0e45 0x13126b5cb490ee5 0xe2426444c581ea 0x3e462a438981fa)) (q (w 0xce619c83ce98ab 0x177e4fb85df12a1 0x6a412582b703ad 0x254611c8bcc8353) (w 0x2f361ce8a3f1949 0x21ec1a2806502c1 0x1f92652c84b124e 0x10c43f248a99152))) (q (q (w 0x9b62da826c8863 0x1f9212cc2590fc9 0x17743f2425d84ba 0x172e2e587e48bbb) (w 0x1f922e4c5c90fc9 0x14bc3f245cd8b9a 0x178e2da85e28a5f 0x14d242bc8570fc9)) (q (w 0x170c3f245358b6a 0x171e2e387e48b87 0x10f2135c5b504d5 0x109c3f2443d8b6a) (w 0x10ae21587e4884f 0x10ea217c42f0fc9 0x10dc3f2443b8b6a 0x10d621a87e4886f))))) (q (q (q (q (w 0x1792131c2630fc9 0x176c3f245e58b6a 0x99e13387e48bb7 0x1f92132c2650fc9) (w 0x16d4299490b9216 0x24fe49f87e48a67 0x1f9249cc9390fc9 0x24b43f249b39366)) (q (w 0x27de4fb87e4925b 0x1f924f7c5b513dd 0x201c3f249f593ea 0x24de49b87e4900f) (w 0x1f924c9c9930fc9 0x27e43f24a8d951a 0x1fa63f487e493f3 0x1fb251cc5b51471))) (q (q (w 0x1bb43f247ed8b6a 0x2a3e54787e48ddb 0x1f92486c5b51219 0x2a6c3f24aaf955e) (w 0x9a613487e49537 0x2902587cb0f0fc9 0x27643f24a418b6a 0x2c4e2da8b1293b3)) (q (w 0x2cc252ac5b514a9 0x16d44e84b318b6a 0x2b7e56f87e493a3 0x1f925aacb550fc9) (w 0x268c3f24b4f969e 0x2f6e5ed87e49347 0x1f925abcb570fc9 0x1bd43f24be797ce)))) (q (q (q (w 0x20f641e87e48deb 0x1f9251dca3b0fc9 0x308c3f24bd597aa 0x298653087e49847) (w 0x1f92584cb090fc9 0x1c4c3f24c139826 0x28b651687e48e27 0x1f92499c9330fc9)) (q (w 0x2c543f2437986f2 0x304660887e4962b 0x1f924b8c9710fc9 0xb743f24c2b9856) (w 0x26864d087e485bb 0x29aa627cc4f0fc9 0x2b043f24a6b8b6a 0x29262da8a489583))) (q (q (w 0x142a620c5b51881 0x29643f2450b8b6a 0xef62da83bc94b3 0x3312463c5b5118d) (w 0x16d41a84cc58b6a 0x12fe2da84be86a3 0x1f924b6c96d0fc9 0x16d44ce4885910a)) (q (w 0xfd62da83f4933b 0x1f923f7c7ef0fc9 0x10fc3f2402d805a 0x208e41187e4887f) (w 0x1f92275c4eb0fc9 0x124c3f2404b8096 0x2eee5dd87e48927 0x28ba288c5110fc9)))))) (q (q (q (q (q (w 0x24bc3f24a2f8b6a 0x28062da8a00925f 0x1f92142c5b50509 0x21cc3f24ae595ca) (w 0x251e2da894690e7 0x15ea3eac7d50fc9 0x22c43f2457b8b6a 0x2d765ae87e49163)) (q (w 0x1f9252fca5f0fc9 0x16d43d0406980d2 0x1e603c87e48f43 0x28722b5c56b0fc9) (w 0x16d454f4a1d8b6a 0x1f2e2da87ca953f 0x1f9249ac9350fc9 0x2a2c3f246cf8d9e))) (q (q (w 0x2ce62da8b389517 0x9ba4b9c9730fc9 0x1d9c3f2426f8b6a 0x29c653887e48ecf) (w 0x1f925b9cb730fc9 0x2d043f24a0f941e 0x2a2654487e49683 0x1f9225cc4b90fc9)) (q (w 0x2dbc3f24d4d9a9a 0x2b5656a87e496df 0x1f925d6c5b51759 0x2afc3f249039206) (w 0x270e4e187e4957f 0x1f92543ca870fc9 0x20d43f24cc39986 0x33662da8cd8906b)))) (q (q (q (w 0x1f9264fcc9f0fc9 0x2f143f24d339a66 0x11ae2da846a978b 0x1f922dac9230fc9) (w 0x35743f2492398b6 0x35766b387e498b7 0x1f9239cc7390fc9 0x1c9c5f945df8bbe)) (q (w 0x1f9664d87ce8e4f 0x2b7e56f80af05f9 0x20725f9c43111ad 0x8dc0b74d67857e) (w 0x14a42ba4d6d8476 0x121c3e045758cae 0x226463a4d6f8f72 0x4540984c758166))) (q (q (w 0x15545d9411595c2 0x16a464c85a695c3 0x35c626c8bb89933 0x1e543c788390f11) (w 0x28361258a0c9ae7 0x18446bac0fd0275 0x1c2c5dc835d1ab6 0x189c60d80c1018a)) (q (w 0x10142924d778c6a 0x49605681251af3 0xb6a6bdc2030629 0x20c6654d7d850e) (w 0x20e0178ac900ae 0x15c4a2812501cd 0x332e12385cc824b 0x1d1a6bfc4150b91))))) (q (q (q (q (w 0x22026c0c0b31952 0x1ef623987bd084e 0x1a6251ac4ed1469 0x14bc61446999852) (w 0x1d6c0ab878e9b07 0x5a40ed819e82af 0xafc34185f29b0b 0x1a0e0a282068be7)) (q (w 0x60e14f81830539 0x2cb21b6c36d1639 0x223c09e43218642 0x1fbc04d8b14911f) (w 0x332a134c269161a 0x112438c4b1d8ba2 0xd9435f47198832 0xa0c04a826a965b))) (q (q (w 0x16fa141c2fb025e 0x12243984b6396c6 0x332e05989c48913 0xc9a6c3c05f0011) (w 0x1a1e3438d89857e 0x7624f1c9e30ee5 0x13b45c341d983ee 0x36360b88b9a9b17)) (q (w 0x14726c7c0670265 0x2eb26c8c2bf090e 0x35c1a84bad81ae 0xd461f88c6c81af) (w 0x2142636cab91ac1 0x31ac2324d9394e6 0x119444885f69b2b 0xbac1ca81ca9123)))) (q (q (q (w 0x255404e8a7285d7 0x1e9c28c439588da 0xf7406980b31102 0x50409689249b2f) (w 0x1140208ccd1b33 0x365c2268451072a 0x11b44aa809d0012 0x255404e86da872b)) (q (w 0x36a1cac39508da 0x13f41ca809d0036 0x11b6276884a81b7 0x1b6e0018c8d1b26) (w 0x3662425c0031b25 0x4b26cbc0450082 0x365a021c043009a 0x50442585250806))) (q (q (w 0x2b5c5b2843908a2 0xe5406d8ccd0db6 0x1054234404d813a 0x2cc3db833701b7) (w 0x2412026c04d08e2 0x6c06e439582b6 0x1462026c04d013a 0x32dc3f346db90a2)) (q (w 0x1b6e05986da9097 0x241604e806114e5 0x1b6a539cab10b95 0x27458046db920a) (w 0x2b5e15f8d54920b 0x20ce17e83031065 0x23d26ccc05d10a1 0x365c28c4d9b8a66))))))) (q (q (q (q (q (w 0x100c440852108a2 0x13423880b302c2 0x241403289050db6 0x148615a82aa809b) (w 0x340a36dc4cb16c9 0x1f143c787c90452 0x19843be87c70e62 0x1732482c607180e)) (q (w 0x10f40164d9791ba 0x367642585f6887b 0x1fb619983970fd9 0xbea05ec0bd0585) (w 0xb0e181831f143e 0x56219cc33907a1 0x287e0b682cf17d2 0x1cc09d811900a1))) (q (q (w 0x18bc31a86310c4e 0x16a42c6858b0d2a 0x1461148369088a 0x3c044862d0019) (w 0x85409e813b00ea 0x1984321863301be 0x13ec27c80510dee 0x1ca006c9cf0452)) (q (w 0x293401c865f0c62 0x3411481d11032 0xe614c8a20801b 0x1464e0804d1951) (w 0x29a40e54073893a 0xcd422b8c5a80eb 0x14bc4fa8a0316ae 0x1441a7807481bf)))) (q (q (q (w 0x128c02840758736 0xda62ca8c5c8233 0xda61b486e702dd 0x13409c80f111f9) (w 0x258426944578166 0x12d443e44a3872e 0x28943b0459580a2 0x18b6321813c8b53)) (q (w 0x64c0f48c790d65 0x287c0c6816e8c5f 0xcc421c89f6831b 0x182c2a48aaf15fa) (w 0xc5ad852f0c1a 0x23d457e4631800a 0x14bc5ad860d0a92 0x2ac410d85828c67))) (q (q (w 0x15bc19783310dda 0x201c0da860d0c16 0x18c42978b1916b6 0xcc44fb45838c66) (w 0x31ec5a5860b155e 0x6d429785c90b9e 0x2aba2e4cb5b100e 0x35340b7860b1696)) (q (w 0x6d42978331084e 0x160c2e48b5b100e 0x159c1538a728c67 0x10e419a856308f6) (w 0x2d0c56a85c90c66 0x201c5ad852f1152 0x27622e4c0070b06 0x264c2b1856f065e))))) (q (q (q (q (w 0x27e42c082591342 0x6d429785c9009e 0x17262c18b5b100e 0x7b4132816d169d) (w 0x2a9457e8d330012 0x160c0ca86310a5e 0x182c30685c916b6 0x264c13280088c67)) (q (w 0x1ef455886ec8cbf 0x2d0c1d18ad50ac6 0x182c31988a91582 0x18c42c185c90cbe) (w 0x27da2b1c52f100e 0xe8c00384390c16 0x2b0419a83470692 0x10e62b1852f1686))) (q (q (w 0x94004839f1345 0x167c0b48bbd0ade 0x109c30680258a5e 0x2d0c56088a9085e) (w 0x14bc21c83310ac6 0x1a64584439f8c16 0x11dc5de856f054e 0x18342cf802502d2)) (q (w 0x2d0c56a8ac11152 0x10e44c983310ac6 0xe7e1cf860b0a5e 0xe7c00383db0745) (w 0x14bc2b18b431582 0x10be1a38a6c873f 0xd5421cc4350011 0xcbc30589f71722)))) (q (q (w 0x158c297842f1376 0x10be1cf89f9009e 0x10bc19983db1375 0x10be2b1852f13f2) (w 0xccc2c1c60d13b1 0x17261cf842f0afa 0xd5421a88f50011 0x14bc30589f71722)) (w 0x318c5c90ac6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(6,34156102444238195503923217),(11,126455515504777),(18,2765619115073187683853327991137435515696070770),(19,1080987069898670224),(21,6752269527285920596103),(22,995415378846400626),(24,420),(26,515043509127709532471063355532),(28,247724370401951767),(33,8117481711128026448011),(37,846779546564911218),(38,14161666199),(40,127008090284239),(44,544755278406032920444406988938),(52,102816619053134),(54,252231818252910614),(55,12618090910408166268998),(57,1121523315238363340),(58,8892389116448727556303),(59,1013423727491358865),(60,842273745968218226),(62,1058448728715903022),(64,8080525187430506422427),(65,68007981018575742002372745),(71,11806758476523107713056),(73,12987052816778924843040),(82,4381463517766556177396218415202451),(84,1080993118353334442),(87,842269349062525062),(91,1841985993033531402),(93,508954590406975505),(94,11437526309087280939033),(100,118477903405421912725274630),(107,8043748803868984664179),(109,116004315774998),(111,8892389116448727556210),(113,130307833176253),(117,7969822186296669536401),(128,27202970889757340920266758),(138,544759510679549847462585925770),(140,1121523315909517519),(146,557121380504172481232485064840),(147,1035949424760234190),(149,8670987648569691291822),(153,1035928528602734689),(156,157232310468630),(157,19193397274),(158,19193397270),(159,19193348118),(161,123155772538913),(163,132503232192687),(164,1504255607157899281),(166,126458870415393),(168,53332488609809),(170,32438814482449),(171,1008908581581832225),(172,1121499123901980838),(176,936862535235518603),(179,222104838832168),(187,11437526317883373985814),(192,16322417233370934451429382),(193,767611684168065468537604784168),(195,100616656707630),(198,1121499123834781831),(200,10201727009),(206,569508639874179046496250413171),(207,8486322025807343861928),(210,1612345298024603689),(211,66524144861216),(212,6368961373794408245402899765927982),(214,977393278989377552),(215,127006882013353),(221,481935193277063238),(224,614090803631881119930512515220),(229,1085484072322023622),(233,13355924648406880313355),(234,17531121683048928624328710),(235,6368939076971017257972522568499240),(236,10994750418568285085706),(238,136354475212833),(244,1058470171944280203),(247,103371201177185291808202822),(248,5030616993865876554747850454548614),(254,517946396431958042),(258,1085494515534741673),(259,6107168797),(261,96722773211589328304013344),(264,1360149213027319846),(268,8855446081008154804368),(282,33851841631294956146851856),(288,8892371075658583056529),(297,1441218403963764753),(298,72844680538322124993282214),(299,828762948898177171),(300,100617462112370),(302,102816485367922),(303,99517816004722),(305,102816619585650),(306,100617327632498),(307,102816350888050),(308,8338914727845095194738),(309,819754100241612915),(310,837768498751094899),(311,837769598262763635),(312,8855473083357954695207),(313,1378133375638200343),(319,8523229028602338467990),(321,544750443698991235197847158899),(322,616564265231618840321659682931),(324,7969808679346279465096),(325,8855491099951259574315),(338,102266997989527),(352,1121523314097250473),(353,93698650796019503876988961),(363,75264635128894884081279129),(366,134150553231474),(373,8892299034010014236811),(374,481918149437284378),(375,11585037213481465954351),(391,2250764014361208225820),(395,12685099164),(396,517972787932479526),(400,6369444173129775730842979851952161),(402,4026990640),(406,36271058496239748084465688),(412,100948663637102303665315858),(415,33853797224871843798065196),(424,1657386792527863825),(429,5838921760),(436,72846451511323793389117610),(438,127008157278374),(439,131957033328807),(443,100617461899411),(444,1049459124130234482),(445,455612715245090992391564951686),(446,5369356358),(447,72846304000435343800713352),(452,1558295504352829451),(454,1558304301049856011),(458,66496713050082214595928203),(463,8671010169867101094002),(467,8634058125577939419334),(470,1630361895557537869),(474,4021867634162894471208),(477,6107389984),(478,1067473522573025395),(479,86440373052458056282275846),(480,1085495068377850032),(481,1058470171273437386),(482,8892172917275381571719),(483,50583642456090),(486,8523238035801391882410),(487,183623811194954),(488,183623811194950),(489,183623744045126),(490,1117019163707097185),(499,4464621020429662363681),(503,15200626076826045120544),(506,8080637788417044865139),(508,116562259992721),(512,1013424829015400495),(514,123709286916241),(515,132505379938449),(517,1040432681274704047),(519,12987016787981905813536),(520,13577348635934797389872),(521,32439284400160),(529,8486470650642897944723),(531,118211795902578),(532,69521389070625237620080840),(533,120410819158130),(535,8707921675712034717810),(536,120410953375858),(538,118211661160562),(539,120410684416114),(540,968389927623508082),(541,963886882650996851),(542,66801195282514881545879698),(543,8523364138790316728434),(551,3959685149),(554,136355885293748),(555,10552596076484711604256),(556,8634062628076712738963),(560,15827698274045411278874),(561,1540279456911474758),(562,1540279456911474710),(563,1540279456911376406),(564,47834259308566),(565,8523409193480435769459),(566,1013430326574424203),(567,119310837670039),(570,7933045819780329840787),(580,8264825971336050040848),(584,1837521980254421017),(585,6936818045460960821362),(586,1040432681274703918),(587,8486488680436113793171),(588,129206173704365),(590,136903762043084),(592,1013431426891849943),(593,4766911016672049768654339180806282),(595,71032730754029767500349595),(598,65289410557456870878118033),(599,136903761952921),(600,8302025738900263403673),(601,7140022254965532469084536254709792),(602,14832836817),(603,1117015867454570701),(604,64685132308770368613965938),(607,569518312461471699435135221875),(609,123157785034785),(610,414381199000338461),(611,1558296054712582170),(612,1558295504352788506),(614,1058466873409667279),(624,1837521980522823709),(625,7932924208295196278922),(629,8634067138824910782578),(635,1585320401323098144),(636,1585320401323032608),(637,12987016787981636993041),(638,100615582834826),(640,124523824041332732282142752),(641,106394622638968621897539616),(642,12987052816778052313120),(643,1288082823701569558),(644,8634112174271494750287),(645,8670987648570161209459),(646,767595368392434672892147269682),(647,391843957598208032),(648,69823546729544850863652978),(651,32988570320918),(652,262166),(653,39881505382408466216070057238125207584),(654,4464621025927824343072),(656,100617260679225),(663,129208120270962),(665,15436898419),(666,15705333875),(674,56630687957071),(676,1080990919330308294),(678,30789547065366),(683,13208413748962376736809),(684,9731924014),(686,36271648864101102483046444),(687,15053083657681976754216),(688,136904835915888),(689,8671010169867101323378),(693,6936818045460558168178),(698,517973337956999210),(700,58830449360938),(701,71032435525044950306791539),(704,1058470170803470504),(705,8671010169866161832050),(711,2250768520160596983833),(714,1040453024387555530),(715,1058458625931321514),(718,72846414752957380297097388),(721,12618090910408166268950),(724,71031328720404924974973062),(730,8892371076209278574706),(736,1053963273782313099),(737,134705409581170),(738,252231819058216982),(739,124808731189362),(740,8671010169867101446258),(741,134155586650226),(742,134154512908402),(743,124258908258418),(747,113652751966364216383438932),(748,7504788693721075031186426613301288),(749,136905641074802),(750,136905640812658),(751,9150643533480057020530),(753,136355885252723),(754,136355884990579),(755,8670811983992618975386),(758,30790016974870),(759,4464621025927287398432),(760,972895730301067417),(761,4464634540573118095392),(765,118210990121095),(766,66528238829624),(769,131957033476281),(771,432),(776,213856219643910),(777,571996609764109550677930729494),(778,216055242899462),(779,211692274780995606),(780,213308745809960),(781,34456636623030742931537938),(782,222652312666118),(783,224851335921670),(784,224853617901608),(785,3449143),(786,4169432579003828797472),(787,3514655),(788,3547451),(789,416),(790,29058400278),(791,71032730817071915745009831),(792,71032915311551294578688114),(794,428),(795,5718882506807559208992),(796,3383583),(800,1117015865104793657),(801,3547423),(802,120410617364555),(803,181974812164168),(804,13872496542763753201720),(805,8195009592078595304595239553302568),(806,3186983),(807,990912328437547147),(808,235859875414048),(811,424),(813,13356496605560697380906),(814,303),(816,3547439),(817,14497276039),(819,168776242905094),(820,111829881547431942942285874),(821,3383607),(822,3039543),(823,707150362641645626),(826,3547447),(827,3383611),(828,32989308665882),(829,13208332681418425950255),(830,986399381686542483),(831,1288077325875019802),(833,745501),(834,986406529451647123),(835,36573585126071830688751648),(836,3547457),(837,3285347),(838,14630215712),(839,3318091),(840,222656742391880),(841,436897547668373521),(842,224306009833544),(845,48384350666807),(846,833266547921584281),(847,50033081270342),(848,3514703),(851,1666456664415027250),(853,1589819052812550214),(854,3449175),(855,3514711),(858,3383643),(859,981884784526180375),(860,3514715),(861,481938492550144029),(863,3431499767861029175324),(865,1824024375511933004),(867,542278793642921171429886263318),(868,1589832798117167152),(869,986403780672577675),(871,102816619225202),(872,1441184320109936669),(875,3449191),(876,31435871654542306642878486),(877,995413179554685074),(879,2147696662),(880,3416427),(881,3481963),(883,1085468127255675049),(885,4132561606655254822952),(886,9003029041347177382002),(888,990912328639144083),(889,1504253408134668358),(890,1099002566443196530),(892,3416435),(893,3449203),(894,3039585),(897,4317051569790144544820),(898,216198623455870998),(899,1035943925054292115),(901,53332220182560),(902,8634062628076712550547),(903,842272098311438490),(904,8633918497494601515146),(905,8338770595064497520754),(906,4026925088),(907,299615645461810701747874029590),(908,517967839459205205),(909,481918149437308975),(910,517972787932512298),(911,4243215057748501389391),(912,1053958323832209555),(915,1360182754642108454),(924,824258247879999602),(928,136351656902713),(931,117659959230487),(937,6936818045462168944774),(938,136349643374625),(942,113259361976353),(943,96722330548270654896406560),(945,116010826260627),(947,8670960626972531286130),(950,1540347076943732806),(951,534854175943384603354314457224),(952,9150639005139001606187),(956,56628540211247),(959,103371644007166285533864018),(965,9150593984536695742522),(976,7505070978810781986970028349177906),(979,15033630753),(985,8855446079355061403737),(986,1117015867252736089),(989,59487983428382150590640564383324520527),(997,70730646958599258543751206),(1000,91282533493061179851276335),(1002,75262532168530987465097330),(1010,136354475475033),(1012,986407080079966322),(1013,31133049948876931300982831),(1014,8670960626972396986483),(1015,124255217016946),(1016,2629919),(1017,554663030772336848386302378016),(1018,9150621011627119288416),(1019,109412029908202684592807978),(1020,544997681010171936),(1021,103366643605651),(1022,2941215),(1023,157783677075488),(1024,102816283074587),(1025,3449209),(1026,1008908577555570715),(1027,1058473471284658290),(1028,119311441690777),(1029,227052372746282),(1030,1585320401054597152),(1031,193520556769360),(1032,13872496542763753201752),(1033,2892063),(1034,62126433886240),(1035,517946946456313882),(1036,216198623455871002),(1037,1080990362527006776),(1038,66527433523256),(1039,3088695),(1040,3579064711049474424854),(1041,6936818041062914310258),(1042,977347647177023544),(1043,79168595681312),(1044,3481959),(1045,1117024664621293736),(1046,100954161428872561898938438),(1047,1058466873409683663),(1048,9150666051479267770566),(1049,72542449042881121841446944),(1050,8523220017003292156018),(1051,11142297321521979711530),(1052,508960090113040416),(1053,1121499123834839191),(1054,846779546565165170),(1055,1441214006924009504),(1056,1585329197751664657),(1057,1044962121572802695),(1058,828762948696744083),(1059,1040450275608043655),(1060,120402764980251),(1061,136354475982937),(1062,1040440377856114857),(1063,1360145915297792047),(1064,15033565217),(1065,842273747645980823),(1066,1044962120431952007),(1067,842271545871089778),(1068,1396182408629731366),(1069,136355885252793),(1070,8634058129426230091926),(1071,69521536658088626178605256),(1072,48384350666774),(1073,157236672782361),(1074,986406530055225478),(1075,2629947),(1076,1044962122311065775),(1077,109413756493959),(1078,10133700634),(1079,3514721),(1080,3481935),(1081,616562451916671906465533198450),(1082,391858252256043040),(1083,3416379),(1084,102814874558598),(1085,1013431426891784399),(1086,1040449725382910154),(1087,3481903),(1088,123709286916303),(1089,413),(1090,8080642274973436698738),(1091,238048294338592),(1092,1445722004530806822),(1093,2810167),(1094,12618036865013211848759),(1095,396364601467600918),(1096,36573843362474465589395478),(1097,2547999),(1098,247725469846470678),(1099,8597218666330316988586),(1100,1040432131183337622),(1101,9150593984536427307062),(1102,1121496924475826326),(1103,213310893555784),(1104,8523382168583667310797),(1105,9150620988537844391975),(1106,986407080079843475),(1107,1062978718233223343),(1108,1062978720179241074),(1109,194069171658822),(1110,1040455773166362759),(1111,3416411),(1112,1058472920119394418),(1113,8080619713538214715424),(1114,1085494517078286505),(1115,121508719665298),(1116,7674777888649368436870),(1117,8670987630975357657242),(1118,1044962120432017583),(1119,12483526717),(1120,8634112177563386011744),(1121,842273747780182166),(1122,12684034080),(1123,119861196939379),(1124,8892375592454766067885),(1125,118211795427475),(1126,842274297670213779),(1127,3481969),(1128,131957301846188),(1129,120410080493651),(1130,136351858475181),(1131,8634062630277010899082),(1132,100955858448327420332859424),(1133,102816753819802),(1134,136355885252797),(1135,1918659564040838266886),(1136,32340684347767820887670790),(1137,13872496542212319518776),(1138,1360145915297783846),(1139,1117021357562339383),(1140,8265127745504016564378),(1141,1085496717980688557),(1142,132505379938511),(1143,11585073224686030372890),(1144,11585073225236054728730),(1145,129207784136843),(1146,15772434571),(1147,11806461172968749006865),(1148,34759827421229969580310534),(1149,1292586425543950368),(1150,1058466323049865370),(1151,131953073455153),(1152,131951059410991),(1153,8302021239695461113970),(1154,326709956828486495913371982854049432461344),(1155,972895730905194646),(1156,1013428127551529110),(1157,986406529451376754),(1158,8670983144970533838963),(1159,995413729243398294),(1160,1085485721589465289),(1161,62126433681425),(1162,118211594494102),(1163,120410617782426),(1164,12766200861180407021594),(1165,131953543487632),(1166,123709622509772),(1167,11806956639300933353504),(1168,6973693518111768363158),(1169,71032915262005098922950770),(1170,10470162465),(1171,123709890977992),(1172,1040455772629557383),(1173,8486326530506415587462),(1174,842273746773524594),(1175,842273747041992818),(1176,977398780709625990),(1177,986407080079573106),(1178,9187464955233519591538),(1179,124259646742642),(1180,1017933926604423282),(1181,1058466322915647686),(1182,118209782145162),(1183,1017928977057505394),(1184,124807925784691),(1185,3800421137437027655712),(1186,123709622419609),(1187,571992983282041853086264336499),(1188,986391134678147211),(1189,481935743771099215),(1190,27506161805062804009533446),(1191,127007620407462),(1192,1085496714558021798),(1193,8634067138824709456076),(1194,972895730905047175),(1195,12323506033806444019918),(1196,65288156192370657376477319),(1197,134702725243050),(1198,172627285393437),(1199,2914801762269296590870),(1201,1040449725517127830),(1202,900821639964467334),(1203,102815746965565),(1204,12986944727088460570656),(1205,911193692718559914615343013959),(1206,9150602976892342558834),(1207,1085494518957400233),(1208,8670956105778502721650),(1209,8523287577596651708530),(1210,8486515704233438339277),(1211,100616656593031),(1212,8080516178031825715357),(1213,117657945956491),(1214,118761685926023),(1215,436897547735531546),(1216,114363102478471),(1217,1396163716999209010),(1218,238047489024032),(1219,8486466158589753508040),(1220,8523382168583599734931),(1221,13577312604388260962351),(1222,8486331036855090659496),(1223,10470228001),(1224,8855419053355559501905),(1225,124259109585010),(1226,13208413754460270772294),(1227,19194372128),(1228,100617193595030),(1229,1558296054712647739),(1230,8523413677836462268531),(1231,1121523315976364201),(1232,1121520564311597170),(1233,71032952232058840738758770),(1234,8560329705974331457736),(1235,113259898847265),(1236,972895727079022663),(1237,8671005660219488985293),(1238,1540279456911474743),(1239,614085967264501865862003212471),(1240,1058466873409683661),(1241,1117016966630621298),(1242,981897982156300423),(1243,73752592536779443454320793),(1244,12618117929805699014681),(1246,8670983144970466771151),(1247,98416425255046),(1249,8338896712343852466290),(1250,15975704609030874193952),(1251,12987192428367037726752),(1252,1842129483596038154),(1253,26297235985448724523532298),(1254,1080963976328511545),(1256,134705007009907),(1257,1040449725516931207),(1258,4026990624),(1259,1080993118353596618),(1261,8855495625552529318092),(1262,287),(1263,792729753094414482),(1264,12766200861180407791708),(1265,1062978719843835950),(1266,1288114711418036256),(1267,15033663521),(1268,213014),(1269,65289927079803932852248712),(1270,1441182670641324064),(1271,8043753311868605218931),(1272,1085494518957662409),(1273,1121523315976626377),(1275,9150643533480191475826),(1277,1044962121573015718),(1278,62129386946608),(1279,127558852821063),(1280,579422134970316159343226077299),(1281,1085496717980950733),(1282,118207567044679),(1283,1630361895557636173),(1284,1080987069696835665),(1285,11878760480),(1286,4243233054552609906714),(1287,8670956121169920614514),(1288,4169401058206027399200),(1289,534855084556336815274632355976),(1290,1058470172011749515),(1291,127008761258150),(1292,1747463179698798632),(1293,1040450275608019079),(1294,6899902032168378056819),(1296,3758489632),(1297,12683968544),(1299,118207768879242),(1300,63475173277808086433841299),(1301,990912328638898323),(1302,8670816494190054449266),(1303,70730056608798486438461555),(1304,1058466323519627468),(1305,118761684885527),(1306,1013430323218956363),(1307,1040455770481967273),(1308,579422437386274564424498511987),(1309,842274297670320242),(1310,481939042305957930),(1311,121510733349021),(1312,6863013045421294633075),(1313,1540294300318351379),(1314,1085496717980852429),(1315,1121523315976560841),(1316,6936818044912748806259),(1317,8302021240799134081227),(1319,1040455772025462919),(1320,842273746773524627),(1321,968382781602865235),(1322,134704403030131),(1323,990912328303599755),(1324,1017933924591100018),(1325,130306826453197),(1326,986403230916870298),(1327,846779546565034098),(1328,1121511768487010418),(1329,195166803951656),(1330,1044962122311327951),(1331,8486479672687237652682),(1333,8302021239149329752179),(1335,8670987639222433071242),(1336,8154429267762761384050),(1338,112443752355270242096283730),(1339,1103511116020621519),(1340,986399382491603098),(1341,129207784521867),(1342,129207784562827),(1343,1040445877025063113),(1344,224857711607857),(1345,157236001693728),(1346,1008919572671365142),(1347,8670956105778502656114),(1348,1017931725836279922),(1349,1121520566325100658),(1350,1121520566459342962),(1351,986399381619105906),(1352,1058460275534569670),(1353,127008760848519),(1354,842266599142613106),(1355,986402131270672523),(1356,66499000721098271890817174),(1357,990912325082046578),(1358,1044962121035997319),(1359,981904029939548275),(1360,8486470661086043594866),(1361,1040449725315375251),(1363,8634112156672665083962),(1364,1504264404458922058),(1365,119859250946194),(1366,1117024664621359281),(1369,13825630352),(1370,481935193746825242),(1371,128657490829387),(1372,1013428126947156118),(1373,8080642292014457733267),(1374,30238717460505),(1375,71031291772857637833588850),(1376,1058472919582457970),(1377,224854087524358),(1378,213308745850927),(1379,222657211752454),(1380,123709890822301),(1381,1639371844329545772),(1382,1441184319908610073),(1383,3099395317540793491503),(1384,102816485294234),(1385,1058449279075868826),(1386,1058472920589369458),(1387,544967994196099094),(1388,120960977551507),(1389,8302025743845313601610),(1390,71032730812578761746538634),(1391,6936818041062712983666),(1392,108203325485551235583762470),(1393,6899911046515867697290),(1394,1121511768352768114),(1395,1040428282691272873),(1396,103366643761299),(1397,1040448076048335047),(1398,8265118744350733107257),(1399,8523382168583801094294),(1400,990912328974688403),(1401,8080651300866537078923),(1402,13892730926),(1403,1085494517682487497),(1404,1121523865061097589),(1405,114363102445643),(1407,123159127375905),(1408,10134634634),(1409,103915862720668),(1410,103915862761628),(1411,1116994974383554617),(1413,128657893703713),(1414,1017933926738837618),(1415,1017933926738862194),(1416,1117024661197946937),(1417,6899902034917157068915),(1418,986406526230118514),(1419,1040432681274695830),(1420,8523413684433464967302),(1421,131957301944492),(1422,115456573587507),(1423,1040455773166624934),(1424,1040449725651321031),(1425,69823804979453883109982342),(1426,63779392602162),(1427,11437499272096421175334),(1428,66194370657973198062354454),(1429,128107534688406),(1430,31737734264651877200789532),(1431,8855495625550381531290),(1432,69520097640890996886749299),(1433,15503999111),(1434,1053967121804583059),(1435,70730425516595134570651674),(1436,8080637785666051260531),(1437,8486511180284925698087),(1438,74962256262181963698995232),(1439,1040450824827379878),(1440,8634044614227690414194),(1441,129207784546474),(1442,56628540203050),(1443,968374537145409671),(1444,1040455772025577647),(1445,1085496717980573866),(1446,5301862422),(1447,1117016964482875506),(1448,846779546095444138),(1449,824256600088977543),(1450,1117016964818419826),(1451,1099002568590942322),(1452,8523413693231168536710),(1453,1058472919313989746),(1454,1058473471284396146),(1455,102816753819818),(1456,101716571013289),(1457,111834161457776018038775858),(1458,995415378779332754),(1459,157242646298656),(1460,119857237205085),(1461,1441214007192518703),(1462,64987289796530653948436616),(1463,1058472916428152946),(1464,157235464634394),(1465,8080281956762583310425),(1466,8634112154473641828406),(1467,12618036865563303231567),(1468,1058470170803527855),(1469,121510666248348),(1470,123159933321309),(1471,517964540790104090),(1472,1058466873409249419),(1473,129758144512139),(1474,97318390079534),(1475,990912328639144093),(1476,15827824379233628250182),(1477,13355929156955920621615),(1478,941318849084186656),(1479,1121523315976298665),(1481,1121524412602171542),(1482,981901830581215370),(1483,1117015863091470423),(1484,111834013960417611940257874),(1485,1396163716999208998),(1486,886401642377635721902182555727),(1487,96768768655499),(1488,12765664862997775466522),(1489,102816485187731),(1490,66498484158208914712928410),(1491,3506273),(1492,5302206534),(1493,1504258906229702735),(1494,7932937721842857205875),(1495,1044962118284271751),(1496,963853889651212320),(1497,13208386729564038815782),(1498,113259362132049),(1499,126457662332999),(1500,53332488683552),(1501,6936818041063652671602),(1502,9150666051479267508390),(1503,136354877808745),(1504,1058472370967634059),(1505,8707921672960638042284),(1506,9187537021627946123378),(1507,8634098664021563957402),(1508,13355924648408021327914),(1509,981870491076845706),(1510,8080619774019407945867),(1511,113260100714630),(1512,968375087236792473),(1513,123160135155913),(1514,74962034734607802572284018),(1515,9150638968851158327395),(1516,842273747646120104),(1517,986407080079450226),(1518,990912328102273181),(1519,11142108172536653406235),(1520,1058466323049701515),(1521,6899906535768945041562),(1522,132503030800430),(1523,842274297670066290),(1524,6899911046515666509959),(1525,1044962121572728967),(1526,121510666289355),(1527,12349530247),(1528,8855473096552094556231),(1529,70730241089747271422132338),(1530,136901614207129),(1531,129207784317098),(1532,968376736571383955),(1533,1040432681274720431),(1534,8080516174183870578843),(1535,11437499272096421175318),(1536,842274846889312426),(1537,8855283929978474725434),(1538,123159932780577),(1539,53332488618016),(1540,8855274878243026100282),(1541,8265123242997524987979),(1542,1292580925502537766),(1543,8855274888140710928435),(1544,1017916332539568242),(1545,120410952753266),(1546,96723216235194864068059168),(1547,175925887426585),(1548,6899911046515666370695),(1549,517963990832963606),(1550,927841584635183130),(1551,103367400792108542871592982),(1552,126454038577185),(1553,1098993770350174322),(1554,127008090284167),(1555,118761685672083),(1556,1080993118353318063),(1557,1017933924859535474),(1558,1747458235386396716),(1559,6863017558368784269427),(1560,1040455772629491847),(1561,1085494518957334697),(1562,119856431841313),(1563,9150666051479267631279),(1564,19194404896),(1565,12765664863547799822362),(1566,53332421509149),(1567,1058466873409659027),(1568,74962256293718162583183475),(1569,1058466322915647623),(1570,213858971246598),(1571,127008760971369),(1572,6510051384),(1573,1085496716705767594),(1574,1085496717511073962),(1575,8338910223695174844530),(1576,213858702778378),(1577,162181455118376),(1578,157236270391315),(1579,1010267275345448851108805279782),(1580,2176950012070290743302),(1583,16106528815),(1584,11806974655902626807840),(1585,1540297598853333017),(1586,103916131229862),(1587,1116992773615460380),(1588,103916399558813),(1589,343),(1590,8302003215950900813847),(1591,842273747645841542),(1592,517946396499173398),(1593,1116992772810154000),(1594,69823509827029160740732951),(1595,119857237680263),(1598,10134085664),(1599,517961789863297079),(1600,252556090431464459462022324230),(1601,101717107900569),(1602,311),(1603,8634098644228005576842),(1604,851283145454321821),(1605,1117005969499996217),(1606,1277985),(1607,98967926169768),(1608,108203104088588605979025455),(1609,157244794028064),(1610,47832447057946),(1611,1950190589711351855),(1612,7464223873909382567510261274902572),(1613,136349643186265),(1614,157240632934426),(1615,9150602992287317287026),(1616,14631256091),(1617,74962256293718162583183510),(1618,1013430327111704715),(1619,128655343083563),(1620,1040450275608486038),(1621,1040455771018895529),(1622,74962256293718160435437736),(1623,62126165450784),(1624,335),(1625,12415631392),(1626,11806974655894640771104),(1627,123159664599129),(1628,128650578813027),(1629,79172421296209),(1630,119303521927200),(1631,121510598287392),(1632,13824688150),(1633,968391028141899890),(1634,7785363769252576936051),(1635,986399382491603083),(1636,16644964449),(1637,15975704552955713945623),(1638,1237024),(1639,945838393240854617),(1640,968376736504135827),(1641,8080516178031825469574),(1642,359),(1643,544988887064903712),(1644,950359589014364275),(1645,12987016787981905428497),(1646,12987016787981637378080),(1647,896279554946818086),(1648,66524480462880),(1649,262170),(1650,8670960626971792859293),(1651,7018293144695921571928420030791706),(1652,1835041),(1653,995409880751382726),(1654,28789964826),(1655,1837521980254511180),(1656,62126433763345),(1657,463919145969901590),(1658,9150548930945953955872),(1659,131956428636193),(1660,175925820325917),(1661,136355549806704),(1662,12416589856),(1663,788223404418727968),(1664,8855225379884650250379),(1665,91277847448039477437923375),(1666,14905446625006609326090),(1667,131951059927073),(1668,1008909131271200861),(1669,842274846687944858),(1670,8523413693231168676015),(1671,33853797224876791600390188),(1672,1179681),(1673,986405429805555859),(1674,3221610538),(1675,3221610528),(1676,238047421792273),(1677,1269792),(1678,7859263322892843270280),(1679,1121524412870746278),(1680,119854485659731),(1681,13893034119),(1682,8597025012095827361942),(1683,16711286817),(1684,16711352353),(1685,71032730763038616022532234),(1686,3154378769),(1687,1360215742808981551),(1688,123159194951713),(1689,8338910223695779127410),(1690,129758144356491),(1691,1058466322848080019),(1692,9731891246),(1693,16711385121),(1694,508960090381475872),(1695,7583760401),(1696,544988887400505376),(1697,896264160105914400),(1698,9150666051479267647654),(1699,238050106335264),(1700,47832514355238),(1701,9664602161),(1703,50032745381907),(1704,164714113776224859876553575772544569802784),(1705,824254950284402785),(1706,265743168031686678),(1707,3154460710),(1708,96768433111086),(1709,1747449987975569480),(1710,1117016964952383602),(1711,1292580925502513193),(1712,10200997911),(1713,96217066512518),(1714,11745247377),(1715,66527433523255),(1716,126453501706273),(1717,1040455772025577518),(1718,98967926202513),(1719,9150593986729276547159),(1720,121502545149984),(1721,72543814246066556087255072),(1722,157236269940747),(1723,34760196392146838867206176),(1724,8302025743848803926161),(1725,103916332548273),(1726,1116996623853338792),(1727,134155586125907),(1728,8523368653384993406999),(1729,8855495628299160641650),(1730,8486344547104082747565),(1731,96217066512522),(1732,1441218405239021600),(1733,1013430326775996573),(1734,1396207699544703031),(1735,8486434619646318420065),(1736,4464621025927757226016),(1737,1008920125783457825),(1738,48384350765078),(1739,9150539939142346096754),(1740,123159194984481),(1741,129208052441203),(1742,113648177637759674756169784)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563650,get4 s2563650 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563650 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10bc2be832f0b05 0x182c2f4457d873e 0x34ac699819b02d6 0xcd453e83530436) (w 0x18c4297834f0dda 0x17241cf85630afa 0x5ac2b485e88337 0x160c4398bbc8b07)) (q (w 0xd3c0cd86ed0a96 0x15f419a8631148a 0xe7c21782010b92 0x254a0cdc52f0ac6) (w 0x2d405b420189fe 0x2de6448bba816b 0xd601a82030485 0x21e2121cabd0e95))) (q (q (w 0x26a42df439f8d9e 0x1ffc09d442f8a72 0xca442989668a73 0xad434082ab0562) (w 0x87c09d85390c72 0x158e0ca81e7043a 0xcfa2bec92105f1 0x17262fb85f50baa)) (q (w 0x310a318c4ed0a49 0xf0e4ed839b0786 0x7ac0f18be90011 0x109409384d28c67) (w 0x1a6621283348cbf 0x44626a8ad90221 0x243a265c4cb121d 0x32ec3f146b38d32)))) (q (q (q (w 0x1bb644186c5101a 0x271c3d983f10911 0x122644186c50dda 0x137626e84db0e05) (w 0xcdc1a7869b0f6d 0x1c0e06a89888ddb 0x10e623b8a1b0871 0x154c3f38d670f0d)) (q (w 0x2d6c0cc85ff100e 0x286c1aa847f100e 0x1c2c26f89908ec3 0x270c4fb47b39772) (w 0x1ef62978007086a 0x243ffc52f11e9 0x2f123dec7610f7a 0x1ffc0048439086a))) (q (q (w 0x11f221cc7610f7a 0x286c1aa85490b8e 0x220c3408c148f7b 0x1e946458cae8fff) (w 0x24861138d1690e7 0x85c0e282e11805 0x9c4588829d048e 0xc431189210f06)) (q (w 0x1ffc181865710fe 0x85c01d813a85c3 0xa8413a8ac518a2 0x188c43f86270a1a) (w 0x195c31a87ff034e 0x1e0c10682710062 0x2cd2286cb110fc2 0x1841fc80091522))))) (q (q (q (q (w 0xd3c225880900ba 0x258c65187511952 0x2a0c05980b90f6e 0x18d431387830a32) (w 0x1f843c181a71202 0x14bc64343f98a1a 0x297c699892d0206 0x1a7a286c0cf0096)) (q (w 0x122e2458483129a 0x356a4b0c3eb19ad 0x189c1f28d7518a2 0x259e31a870b1772) (w 0x14546ad835f0375 0x5a411e859c8a2b 0x167612b8c2e847b 0x224e14f88930271))) (q (q (w 0x2d6a4c4cb2b13f5 0x247410c49a986aa 0x8661ee847300ba 0x863b080211351) (w 0x1d8602884ab1881 0x5744f581bd01d1 0x29220dec0a7094a 0x2aca4d4c31303c6)) (q (w 0x113c3ca457b8af6 0x208c3b949bb8eca 0x27063058cf69047 0x2d224e1c0c70bd9) (w 0x350c49d49c787b6 0x197632e884e9277 0x273e32b887f11c9 0xa8a487c0cd121d)))) (q (q (q (w 0x20c09249d9818e 0x18ec43b895c8107 0xc8c19041258a0e 0x12f625e8b768643) (w 0xce631a86a10671 0xce2283c4150d4d 0x5ec05e46a787be 0x276e6968772817b)) (q (w 0x6f401983711571 0x13720dec0cd13d6 0x17dc27b827706ca 0x18e440186c50bea) (w 0x4e441088930c7a 0x9de06684768273 0x32321b2c39f125d 0x19c3b9439f9592))) (q (q (w 0x17f458e85ec89bb 0x200640089d49043 0x26a221ec43d16c9 0x50c3f9489382da) (w 0x14454f89628287 0x12ac2528cfa8fe7 0x27ae0cc8a409353 0x5ac0df826d055d)) (q (w 0x121c39841bf9056 0x1ab411284630fce 0x1dcc3db80310e2a 0x2a5c4938c8d117e) (w 0xf2c0348609068e 0x17420a890b09aa 0x135c21581cb066e 0x1c92157c39d00ca)))))) (q (q (q (q (q (w 0x34b439547259a5a 0x3234392844f1057 0x2f7c19447258ee6 0x1cc4099873a93eb) (w 0x27e600182250c12 0x1a2433089f50275 0x27ee31a86070c4e 0xf2c03489f91056)) (q (w 0x1c942768d930ee6 0xc02e8065055e 0x13541e58069000e 0x13b46c942af873a) (w 0x20ae0038003191a 0x325c4fd83f10e55 0xf2c0348607180e 0x19447f87730f9e))) (q (q (w 0x20ac15784d900ba 0x1c92157c39d09aa 0xabc276805d00ca 0xf2c034839d09aa) (w 0x53c4ed42af808a 0x1c96032805d0e56 0x181c3308225109d 0x1c943ef80650ee6)) (q (w 0x2bca392c05d0e7a 0xd3c02882eb0896 0x20ac1fa87249057 0x18344284725855e) (w 0x4f40598b3091ff 0x19431a862711fe 0x1c9402e82af000e 0x23262b688c893f3)))) (q (q (q (w 0xc045818b0502d2 0x28fc02386b305fa 0x182426a8911009a 0x27e41fa810f0d96) (w 0x1ace157839d0e4a 0x14cc41580451671 0xe7400386b311ea 0x55439b46b3855e)) (q (w 0x240440a87950eca 0x1acc02e80650ee6 0x2ce20aac8bf191a 0x672392c39d000e) (w 0x1c00184d7009a 0x8620cec2af073a 0xe745e6832f068a 0x676084819c8433))) (q (q (w 0x5540848725055d 0x4c4140826c8e4b 0x1d843018165055a 0x2204026853514ca) (w 0x174020844b1702 0x1442ca887d0432 0x424032819d0e4a 0xabc1ce800702aa)) (q (w 0x364c41941558d66 0x1c652805d008e 0xabc1fa80030d66 0x249a0aac155021e) (w 0x1940aa41659212 0xc9c1198c7282ab 0x67630386890e2a 0x114468e896501d1))))) (q (q (q (q (w 0x336c39442198896 0x1dca136c7830efa 0x11b46cc42818a36 0x33d2157c05d124a) (w 0x58448083710ede 0x1834305851f0a46 0x554003800301ba 0xabc02e80650ee6)) (q (w 0x13a443d892709da 0x1340b241618c9e 0xe74327816109ae 0xf7c50e890482c3) (w 0x17400381cb07ba 0x14cc47a8425008e 0x242c26a84d90b2a 0x1dcc1578161073a))) (q (q (w 0x2d9a0b2c15500ca 0x28741fac6350c4e 0x1c0b28345152e 0x242c157804702aa) (w 0x5961ce84d7073a 0x1e0c3c083f10019 0x2ee2006c35b0e52 0xcdc30488751136)) (q (w 0xabc02e800d0396 0x10540b287b702c2 0x135c26a844d09b2 0x1943b98155073a) (w 0x11b61ad877c801b 0x1edc0b082af001a 0x24a006c15502ca 0x18243c2889b0d56)))) (q (q (q (w 0x23b40e5893b066e 0x1364226800d0f6e 0x59426b841509aa 0xe740aa82af02c2) (w 0x2a0c1ef88fa8397 0x8a4364451b9276 0x1ca43c1826d07e2 0x1edc3b981cb0a36)) (q (w 0x3402385850b12 0x135c20a84d509b2 0x174157816102ca 0x72e1ce815500ca) (w 0x1df414088ed1275 0x11340068ac10396 0x135c26a8b39082a 0xabc0b081650f6e))) (q (q (w 0xe74003805d008e 0x1e1a006c06502aa 0x1140064155992a 0x3461f8008801b) (w 0x5965da880c82c3 0xf9413e81f9067d 0x17f440e8c491442 0x1edc0e5c15319ae)) (q (w 0x134a114c787057e 0x2a24134426d8862 0xabe65889568503 0x1cf21ceca0507a1) (w 0x32340a78ac91af2 0x5040a58757094a 0x11366748333065e 0x25c19a834b0011))))))) (q (q (q (q (q (q (w 0x232c004434b815a 0x12b407383350032 0x1f3c55c84770696 0x20240a08c8d02a6) (w 0x3444226814b0eae 0x39c03f85248033 0x50464680ad09e6 0xf1a03fcd11128a)) (q (w 0x328455b863508c2 0x2f8c23b84990f6e 0x10f45f682db02de 0x1dc0db8c8f0f56) (w 0x1364053811d010a 0xa2407680830f86 0x18c4305852501ce 0x3444202802f191a))) (q (q (w 0x1de4a28141066a 0x2b427980450729 0x1de03f8076823b 0x1dc03fc14b0ead) (w 0x15cc0fb81d480ef 0x2eca0dbc3871792 0x126446441d599aa 0x34d40f6860902d2)) (q (w 0xfdc2c98c4b10fa 0x1e20fbc393065e 0xd2e0348c7d1a36 0xc440b7860b17a9) (w 0x233424986330626 0xfde1b28a3b17ce 0x124c085843f0a19 0x78c0ff853114be)))) (q (q (q (w 0xb341688b4f02de 0x1f3c1b283f705aa 0x52c0a98c8d0eae 0x333444c41ff84c6) (w 0x2f9c2b582ac87ef 0x7fc1a5443f84c6 0x1edc1f5854483ff 0x17d42db829e8697)) (q (w 0x40c2d4444d857e 0xc1c18687990ed6 0x50438a430d8606 0x124e328863488c3) (w 0x124c68383ed0e79 0x2eac69f87328a1b 0x1edc249850d1a0e 0xe8a286c6350d42))) (q (q (w 0x182c24c856f065e 0x153c30689991a4a 0x79c367821d0a66 0x7c0c9800315ba) (w 0x66a1d1c0670036 0x143228fc00513d6 0x124c0c8875d1572 0x147c3068bef056a)) (q (w 0x17c00d801f0746 0x2ec3ab43a380ce 0xad43db873d0fc6 0x14360ef8cfe8177) (w 0x14340b789770175 0x2b6a05dc2b50326 0x12641c08397128a 0x13b40b781df043a))))) (q (q (q (q (w 0x6443ae892512ee 0xacc12c80bb0282 0x64c609860d17de 0xe8c033805f0036) (w 0x6c0c98a408177 0x5ba05dc0bb000a 0xf1437382550afa 0x3c42b143c58326)) (q (w 0x249461482fd0a66 0x2d840b789790406 0xe8c1e2891b0d9e 0x79c10e805f0036) (w 0x2ee5f781930176 0x20445bb85d11afd 0x74e1c581d28747 0xa5e33c82970dbd))) (q (q (w 0xb6616c84af01dd 0x22ca1c5c4d916fd 0x37407643c587d2 0x12be19e8ba88933) (w 0x14363a88bf11371 0x1e0a28fc5ff1559 0xd9c2ae4523981e 0xca41958cdd04f2)) (q (w 0x2c5a1b3c6810d8a 0x219c6c4427f84fe 0x200409d454591e2 0x157631a86270532) (w 0xf841e783af180d 0x27b21f0c6350d42 0xf4a128c251058a 0x13041e742c58682)))) (q (q (q (w 0x32630a80c88983 0x31444b3848f113d 0x158e31a86271aea 0xc1418381a30469) (w 0x15ce6c481a710b2 0x15f60cc83550aa1 0x97e12f85dd0b99 0x71e0e381cd11bd)) (q (w 0x11720e6c6150d2d 0x117626c8b7d084a 0x1e3a1ccc39914f1 0x24ca2c9c7c70cba) (w 0x296c40445b79012 0xf222fac9330862 0x27f2301c3db07b2 0xc00c464f977e))) (q (q (w 0x5ba00cc7a701a2 0x129433146518406 0x35ea00cc01900fe 0x14c1ca81310156) (w 0x19e600c80088cbb 0x13b4084804909a9 0x19e66468ce90cf2 0x10cc4c784a504ed)) (q (w 0x1a5c2768a2a8d2f 0x19e667486790866 0x323403f811d0809 0x10144658756823b) (w 0x47400c80090296 0x205c18f8c70823b 0x33a408e8d10863f 0x109e2138472823b)))))) (q (q (q (q (q (w 0xd1434bc04d08e5 0x149456486ab9212 0x214449284a50d67 0xe7a364c1410322) (w 0x4740a085250d56 0x1c960318772873f 0x7f21cfc39f19d1 0x309c495473381e2)) (q (w 0x2c9c21a84768e6f 0x3a43c382b502f6 0x50406680a70e6e 0x1baa074c7730032) (w 0x9d40ba8307132a 0xc6417685290aea 0x2c2c5a081cf05de 0xc436b862b10ee))) (q (q (w 0x7dc4d4417581fe 0xe4c5378527132a 0x130c4d7833702ea 0x241d58679180a) (w 0xcd408e86c900ba 0x1b5c00c84a9093e 0x5340ee87730062 0x2d0a0bac39f094a)) (q (w 0x2d1429f81c50a4e 0xc436b8a91066e 0x239458541cf82f6 0x5d43c3817b039e) (w 0x130c3b986070cc2 0x12a424f8335029a 0x18c1cf84a5023a 0x266a0bac11d0d92)))) (q (q (q (w 0x4b431a84d90d72 0x17400480a70142 0xcd402b8175082a 0x12a44f384c3180a) (w 0x5041cf84a5093e 0x47436486790032 0x5ac0b4831482eb 0x17408a8063006a)) (q (w 0xd619784f500ae 0x183401a891d0d65 0x1b240ba87a7131e 0xd608e86790282) (w 0x275a08ac8dd05b9 0x220bac52517da 0x358c3b941cf80a6 0x73c042821f0fa2))) (q (q (w 0x5d6303866102ea 0x275c0e7c38107a5 0x34c0ba875d13c2 0x1a8435c8b6d097e) (w 0x27bc31a833706e2 0x217c093832f16f6 0x1294292860d09b2 0x47433c80190282)) (q (w 0x33a4299807f006a 0x5d60668aa0824f 0x7de0428aab0cb9 0x87c6b687790ee5) (w 0x14c05580e1010a 0x33a4252852481c3 0xd403f8127005a 0xd608e86790282))))) (q (q (q (q (w 0x50406980e10f0d 0x49e02981f681c3 0xd6409680e108f5 0x12ac0a68d931556) (w 0x24093802f00a6 0x1e9c33c89e70032 0x47401a860b10a2 0x17421440e18282)) (q (w 0x6400480e117a6 0x1e9c25588510cf2 0x3a2070c0350c16 0xd6403186070cea) (w 0x334053847b095a 0x130c0a684ab01c2 0x182c3d389e710a2 0x33a201ac019006a))) (q (q (w 0x11ac64640e1894a 0x19e40a08525005a 0xd601a8051023a 0xb54142836f1481) (w 0x33a2074c0d30be2 0x8fc3b94035806a 0x1fc0708034823b 0x2940178ac8806b)) (q (w 0x28c04b852501ce 0x232c23b84050142 0x129401a8141019a 0xbe67480190012) (w 0xbc49281bd0011 0x33a400c8141094a 0x1144202401980fe 0x10f2017c525025a)))) (q (q (q (w 0x2b2427684f30d56 0x2b4202402f805e 0x2872052c3950a4a 0x2b24355802d008e) (w 0x362c23b80d3014a 0x5040838053005e 0x129400c8007006a 0x53c3ab873d19d2)) (q (w 0x31ca003cc8d0296 0x28cc1e34019829e 0x2cc499402d8dbe 0xec01e8578805f) (w 0x11e12582a2806b 0x1dca052c2390ee5 0xb043b940cd83b6 0x49e2d187c081c3))) (q (q (w 0x1dca0dec3070651 0x1fc4541408f811e 0x2eea0edc77318c2 0x119205bc0b70626) (w 0x200c31186ad089a 0x9d640984f683ef 0x2e22142cd830ee5 0x4ea160cba71aee)) (q (w 0x10ac54542dd806a 0x4ec01e84ae85db 0x1bcc1f28b7711f2 0x31432186ad10e2) (w 0xc432b8bb90e16 0xbbe19e8cf30c0e 0x195218acb790ee5 0x20143dc436f8c3a)))))))) (q (q (q (q (q (q (q (w 0x6a618e81a88727 0x7dc093439597fe 0x267465641278d5a 0x17dc40f8b26873f) (w 0x31c02343e58aa6 0x10a61f48baa808f 0x3612160c4870581 0xe2c29242398472)) (q (w 0x1bc234847f026e 0x107431a86af0282 0xe2e33f8ce680df 0x4e606382bf0271) (w 0x226221ec16306f5 0x28a20f8c1f104ca 0x10dc13280cb020a 0x1136063878684cb))) (q (q (w 0x852232cc530305 0x15ca145c2170516 0x11fc46c446b8496 0x13ce008869e8953) (w 0x174c18285f30309 0x1a5456286530ab6 0x187c30886150dba 0xf4a27ac223001e)) (q (w 0x1a3c30e838f0022 0xb9e10b82e70c96 0x14bc21c82a516a9 0xa945998356854b) (w 0x6542da8b49142e 0x33a424942a58a5e 0x29022adc60d09ef 0x251c34e45739566)))) (q (q (q (w 0x8fc0ca82410816 0x31c21c87b68483 0x7c400445a38166 0x2e7c02f821d054a) (w 0x7c611f81950b6a 0x25fa2f9c60d1809 0x33ac1d345f787be 0x1f3c09c87868c2b)) (q (w 0x239209cc7e71096 0xf92329c55102e2 0x2c7c532847f02e2 0x183457f43e580a2) (w 0x19e63068ce88cbb 0x1862347c0b31131 0x156c3f1469d98a2 0x8cc1f885008d57))) (q (q (w 0x1ab649087248a03 0x1ace23f80510f15 0x1e3a364c9210ee5 0x1acc3cb8b070a3a) (w 0x14ac38c84e68dbb 0x184430f86bd0daa 0x2e64059813e8a57 0x10743038643073e)) (q (w 0xfc29546d581fe 0x3140608213109e 0x1b543b9822713d2 0x1ae437c84c9075e) (w 0x18d43158b7f0cc2 0x5140a9855b0c0e 0x1aac3cc80ff083a 0x14dc24980070f6e))))) (q (q (q (q (w 0x3fc18f403f8f86 0x1c3db80c70f32 0xc7e15f8c708183 0x31c060878d0f82) (w 0x1c3db803f0f0e 0xd9c2d5403f8926 0x14bc61b40c187d2 0x14ae11389fa86cf)) (q (w 0x26d2355c6dd0f29 0x7144918ac11686 0x198410a821302e2 0x1f243b982270c0e) (w 0x1c0cd852f06ce 0x2ad43d546d582a6 0x1e6407f86d50fbe 0xfc00387b70ab6))) (q (q (w 0x27a236ac7c30926 0x1e1c063879901fe 0x124c36a80070f6e 0x66c67440ff8f86) (w 0x1f7a01fc493007e 0x89c3038661109e 0x3fc0318d108dab 0x89c69740ff8926)) (q (w 0x181c33080ff0ee6 0xfe2ad803f0fc6 0x338c0a888490291 0x1a843c4878f0e56) (w 0x6542b940ff8c6a 0x13d41734149999a 0x18d435080fb01ee 0x88c30386610a32)))) (q (q (q (w 0x14141f08ce30442 0x1cc4396873b02a3 0x5243b989fb044a 0x18ac36286f901fe) (w 0x15c425d85371106 0x5ba07fc5a1007e 0x2cc11a827f0342 0xc9c316830d060a)) (q (w 0x254415a80090656 0x654205805f00b6 0x1c42d0820d047e 0x5443d541498d12) (w 0x1a244fa88830d8a 0x5463e786070cc2 0x1f9c0a4877319c6 0x181c31586f90f32))) (q (q (w 0xfc25d853701fe 0x1e1a07fc5a10ae2 0x8fe3f38149834e 0x1c2c32186a10951) (w 0x60a13fc6070c6a 0xb9e32a864b0cda 0x286c186c86508ed 0xdc07d869308fe)) (q (w 0x2fc06182e70c3a 0x143c2e287b70166 0x92c15f822b045e 0xfc29b87870e7a) (w 0x3fc3cc823f0fce 0x1cea117c7ab0ae2 0x1be40a8423f9a5a 0x8fc0a8cce30c56)))))) (q (q (q (q (q (w 0x14dc3cc87cf045e 0x16842b8803f0976 0x2e042518a78845f 0x8fc0788538847f) (w 0x1edc3b58989147e 0x260c4ae81710166 0x19ac33b885917fe 0xafc125832b0d02)) (q (w 0x68c6428b26847f 0x16841838305046a 0xb9a193c2bf00e2 0x3c0d181f30c3a) (w 0x19dc42c8bff05d2 0xc9c6c486810cd6 0x15c429b80fb01ee 0x19ca173c2bf0496))) (q (q (w 0x8d40d18b2719da 0xb9c2a28307060a 0xafc03885a1047e 0x15c425d81510f0e) (w 0x3fc11787990fce 0x1c629b803f0b42 0x3402060c6ef0181 0xfa42f740ff82da)) (q (w 0x1c6038860e82db 0xc1c182823108c9 0x72c6228a18845f 0x27ec06282230442) (w 0x8d6243851919c6 0x14dc3f382a50ee6 0x37c3db85a10f32 0x146211fc071007e)))) (q (q (q (w 0x1edc11f82a5889a 0x1c6038803f01be 0x37e24388390469 0x302038c0710c1d) (w 0x1f3a0dec681037a 0x23cc1bc407180e2 0x2c3415389bf16ba 0x8d629784390042)) (q (w 0x23f2038c0710f55 0x22646628a41013e 0x3c42fb409f832a 0x28fc53c84cd047f) (w 0x35c408842a78736 0x1d43db8487054e 0x1f3c1cd8af7001a 0x446038803f0fce))) (q (q (w 0x27c0338d370011 0x24843ca409f801a 0xb9e29587e2854f 0x27c174c773054e) (w 0x27e01f80710222 0x2792088c9210f91 0x31c0fb86c70c7a 0x1acc3ba80750f6e)) (q (w 0xafc31b43278736 0x22fc3c38a790496 0xde4343878686f3 0x133411f84d486f3) (w 0x1edc1bc848709b2 0x2bdc04f832700ea 0x1f9c038803f0736 0x105428d40758f9e))))) (q (q (q (q (w 0x4943b4810509ae 0x13642ca87b7018e 0x1b24033800902c2 0x1e143e687e10496) (w 0x8fe006839b0f2e 0x1eda0fbc0c703ed 0xe6c26c85951a82 0x1dcc2f783f8864f)) (q (w 0x13340b083df00ce 0x1d411f87cf064e 0x19e01f8071013e 0x2421b8b6f11f9) (w 0x19c297812b1862 0x19e01f8071001a 0x113c3b540718c1a 0x135203ac03f09da))) (q (q (w 0x19c3cc80751a36 0x33f42ce4075807e 0x2ec2bf8009043a 0x1dca04fc39f032a) (w 0x1c4033809f05ce 0x1e6401f80750742 0x11ec079886c80eb 0x13b425083490ed6)) (q (w 0x1e1a04fc03f124e 0x1dac45f80f30a8a 0x12941aa830c843b 0x31c40598d611572) (w 0x8743c38b81057e 0x1e6404f803f00ce 0x27e03a87e700ce 0x2b5a10ec35b0ee9)))) (q (q (q (w 0x31c18f423f818e 0x27c3db821d0f0e 0x27da03ac0750fce 0x14bc27489d70db6) (w 0x940b48bc2813f 0x6645ad8a17177a 0x8d45378009072e 0x28541b3852f14b2)) (q (w 0x8d452c8071013e 0x1d4297803f00ce 0x19e15287b6804b 0x1d4012852f04d2) (w 0x21ec53f4025807e 0x18340df4071924e 0x20bc02684cd187e 0x1c40b08199153a))) (q (q (w 0x31c4f440718736 0x9204fc78700eb 0x190463f41bf99d2 0xffc1ee421d8f0e) (w 0xa468e4235868e 0xb9e1a6837e854b 0x253c45e81710e4d 0x21fc206837506d6)) (q (w 0x341c0d686570a4a 0x13b4306814f0282 0x1c48681450ed6 0x6b60df803f004a) (w 0x344c00480cf13d5 0x25142928409080a 0xc7e03f8024861b 0xc7c2768b810619))))))) (q (q (q (q (q (q (w 0x5143b58141035a 0xfc0128007121a 0x31c439541ad837e 0x31c2186c7870032) (w 0x2ebc073431f8e82 0x704004802912b2 0x102420280ad1a26 0x13b45c089450a4a)) (q (w 0x31c1868799063e 0x1edc0a081ad0f0e 0x5143b5860d029e 0xfc0128007121a) (w 0x3c403a40ad837e 0x1c426a878700eb 0x1c3db80ad0736 0x6fc0a2876b09da))) (q (q (w 0x22038c03f004a 0x13b454d8b811666 0x940a281bf0ed6 0x96038852f007e) (w 0x1e243c78d3d0f29 0x3cc478878680e3 0x181c4ea862918ce 0x1f3a056c799117e)) (q (w 0x1b143f380e78126 0x14d44f887b71106 0x103c3e741ad804a 0x220c36287ab0fc6) (w 0xfc1fa8a3f035a 0x28e20d6cce909b2 0x1a620dfc33113e2 0x70608484d30732)))) (q (q (q (w 0x134c186c4711989 0x338c5a48d5301e2 0xdbc0c2431f8a6a 0x3dc42781a3001e) (w 0x338c5a688e501f6 0x1984149853702a2 0x1342007c7ab0c0e 0xcdc186879f039e)) (q (w 0x2d240ca831f01e2 0x1f9c007877319c6 0x6b429a85a10976 0x9431a86a1007e) (w 0x2d24435835682a3 0x3c6ce8773056a 0x5444d285530fce 0x168425d88830e12))) (q (q (w 0xfc01287990a6a 0x3c19781be801f 0x6b40128535007e 0x1da4125895c801f) (w 0x1e1a0a8c7970f0a 0xfac13f41bf9b12 0x9fe2358786839f 0xf8407d80f709e9)) (q (w 0x9fc5a688e519c6 0x1b143408505039e 0x198401886231106 0x1e643e781490c0e) (w 0x14dc3d587df0fce 0x73e012800f0b42 0x37c66b83eb04fd 0xc431188830d02))))) (q (q (q (q (w 0x1eac3f387990f9e 0x168400781cf0f6e 0x202c0de400f8a6e 0x1f343f08771044e) (w 0x6f63b987a90f2e 0x1e243c7816d0f29 0x1f6c27a88e482db 0xf8407d80f7044e)) (q (w 0x338c5a6850513f6 0x1b1430386610a6e 0x24843d241cf9106 0x6f40b68111039e) (w 0x14d429b839f0ee6 0x22088c00f004a 0x11ec21983490382 0x1edc0e0c8ad08ee))) (q (q (w 0x146423f80b3018e 0x1e140de8b3d02a2 0x181c31485350a6e 0x13841858a80837b) (w 0x135402983a4839f 0x56c33783ab0262 0x22b40e7875b0d7e 0x11143b9872b0606)) (q (w 0x14040d38d890f16 0x1c40b685050966 0x1e3c3ca87751ae6 0x1a0429a84bb0f12) (w 0x338a029c8830d8a 0x68c038c619188a 0x2c9c18383050186 0x2c440d38d891aaa)))) (q (q (q (w 0x188c44186810f06 0x25ac37941318062 0x45c35f415b876e 0x20e4222815b015a) (w 0xfc25d8505081e 0x220c37786c50a6a 0x9409886350d42 0xcac125822e815b)) (q (w 0x322c3bb88731892 0x188c4418681015a 0x2b629b81310062 0x69c125822f1b11) (w 0x2b43be86410ff2 0x188c0de80530262 0x44444180310d02 0x9401f8537001e))) (q (q (w 0x311c6ce400f835a 0x164c472832302e2 0x54c29a82410ee6 0x181c33088830e12) (w 0x8743db4053800e 0x164a056c0070986 0x1f241cf8773044e 0x2c2c0a980ad00a6)) (q (w 0x1e9c26181dd10a2 0x3e0128535001e 0x24a400687030011 0x3c43b684d080a7) (w 0x2d2467189c7066e 0x273a056c6350d5e 0xb2416389fb1902 0x1b445968d9c8223)))))) (q (q (q (q (q (w 0x31420c81110766 0x194c19b886108c6 0x13643ef80ad0ee6 0x14dc2438cd70126) (w 0x181c33086890976 0x1abc44187090d8a 0x1f9c3cc82930c6a 0x14d400780530f6e)) (q (w 0x4c63e7803f004a 0x20740fc85d51a1d 0x1c2c0d38d890bfa 0x1e3c3598775160e) (w 0xafc1f2415b8a6e 0x7dc3c3416d8f0e 0x5b43db8031090e 0x5b43db821d0a6a))) (q (q (w 0x181c344813102b6 0x9429a85a10fce 0x1ab4394415b801e 0x121c0fb87830a02) (w 0x260a0b6c8830062 0x5b43be86410496 0x188c09886ab0fce 0x56c62087b70062)) (q (w 0x3e00780250a6a 0x4c60ca859d0011 0x258a007cce9001d 0x56e0068431127a) (w 0x3cc184829719f1 0x220b6c8830d02 0x6f654d81ad8b82 0x2cc23f82750279)))) (q (q (q (w 0x13bc27889150a22 0x274c0de84d9147e 0x34c39f41bd8862 0x3c407982cb162a) (w 0xfc45f8ce313aa 0x6f43cc87e7001e 0x1f3c007803f004a 0x7c45da8cd6837b)) (q (w 0x1dcc06f87aa839f 0x1e640078537039e 0x1f3c3f381bd0f6e 0x2ca42e3868e81bf) (w 0x338c26c80f109a6 0xfa43f141bd9772 0x33a406f860e839f 0x11fc19f881c81bf))) (q (q (w 0x21bc49987ab0a0a 0x2e9c0fc80b3060a 0xafc0a48d551892 0x30c09e41f18f0e) (w 0x168429b81f083ef 0x14dc11487aa843b 0x1f9c3db848701be 0xfc3cc821d0453)) (q (w 0x168406f87e7001e 0x8be58a87b6843b 0xba10ec21d0f9d 0xafc28e8d5508fe) (w 0x1e1a017c78703e2 0xbc3db82291b22 0x3c01f85370f32 0x74a017c0df0fce))))) (q (q (q (q (w 0x59c134861d0a4e 0x2fc3db86e1060a 0x275411682310186 0x104c28c823f0c56) (w 0x1e7c3be86410f92 0x87401787c70f1e 0x1f9c0078025007e 0x2ca2017cce901be)) (q (w 0x1f7a06fc6df01e2 0xad42da87730222 0x2cb20b3c2930a6e 0x17f440e8cf90892) (w 0xecc06f80c502ce 0x220c66b8bb90d02 0x943cc84870976 0x1f3c01f815b0f6e))) (q (q (w 0x59e00787e7005e 0xc7458b89850ee5 0x1e5428e891f056a 0x2cc44186810c0e) (w 0x56c3db848701be 0x13640de80ac83a7 0x14ac3ed40ad9772 0x28846a8881c837b)) (q (w 0x312418283070222 0x2b43b981bd0222 0x335c06f80c503a6 0x14dc0ad87b7090e) (w 0xbc149803f004a 0x1f3c0b387e7001e 0x34c41328008815b 0x3c05687a713ce)))) (q (q (q (w 0x2b601f802f001a 0xafc4b180b31041 0x1443c3843108fe 0x121c22680de8223) (w 0xfc00781110f6e 0x37e056802f0fce 0x1df4088823f0f6d 0x2b401780df0f1e)) (q (w 0x33a401f800f0fce 0x2b12017c60d001f 0x2b609d89f5188a 0xa9c09d8c5f13e9) (w 0x1984017839f0ee6 0x18d430386810c4e 0x37e01285351106 0x13b445f891f1375))) (q (q (w 0xfda088c8830d02 0x30dc07884d30b8e 0x183408882e919c6 0x37e01f80df001e) (w 0x44630386610515 0x4440b8899d1779 0x183429a839f0ee6 0x1cf2088c00f004a)) (q (w 0x1b543f1415b9aca 0x2a6c0ad87730f32 0x3234276860d029e 0x37c007803f0222) (w 0x25143ab40df804a 0x56e201873c8223 0x54645f81bf02a1 0x35843db84a50381))))))))) (q (q (q (q (q (q (q (q (w 0x1dcc28c80b3018e 0x13b43c387e70ff2 0x1a0431487e302a2 0x14d401788830c0e) (w 0x37c0078025007e 0x35842528932805f 0x8fc6aa87b70166 0x1e643c387e7057e)) (q (w 0x37c007803f005e 0x5461ad87b6805f 0x1e620b3c2bf0fcd 0x31c3c3816718e2) (w 0x37c3c380070f6e 0x160c2b741bd805e 0xcdc20a854f0b9a 0x11fc1b6869b135a))) (q (q (w 0x5c439e84050c62 0x1abc31182471736 0x13ac31a80310bda 0x18340b3814f018e) (w 0x1e1c0de8c8d09da 0xbc0a080070f6e 0x9406f803f001e 0x13b40ad85248383)) (q (w 0x53c0078141191a 0xfe01f81c1005e 0x15bc2e6816b08a9 0x1bb44d6854f082a) (w 0x91c5cd8171167e 0xc42f686af0c46 0x74e23f80c70c6a 0x18340b381c1007e)))) (q (q (q (w 0x1c3db8787037a 0x3e00780df005e 0x4ca017cb370f71 0x2b34064403f975a) (w 0x310c5c687b681bf 0x14cc0958133007e 0x706294842e837b 0x17c0f8c34b0e79)) (q (w 0x37a01fc133007e 0x3ec07b80ad095e 0x29bc6608ce30702 0x189c299803f0ee6) (w 0xc14986610c6a 0x181c099800b0fb2 0x1f9c3d588830d02 0x18646228b7080bf))) (q (q (w 0xc14183817f0346 0x1e1c1258d8910b2 0x1eac3f381490fb2 0x220c340879900be) (w 0xc431186350c4e 0x316202fc7cf001e 0x94c11583050186 0x9fc6c4839511de)) (q (w 0x161c0a481c50f0e 0x4ac1cd81bd041a 0x14cc3f387990926 0x188c44186810ae2) (w 0x3c30386290062 0x332402f85a10f9e 0xfc3d5405f8f9e 0x164201fc7d91b1e))))) (q (q (q (q (w 0x31144fd86e50442 0x2e2c2bc83b119c6 0x2c01f8773194e 0x1f7c29485a10266) (w 0xfe31586e10fb2 0x18841dd86a90841 0xc1418380bf0886 0x17b44c185bf0b76)) (q (w 0x92c15f8d890aae 0x1b5c37d803f0f0e 0x14a401886890cea 0x1f643f387df0c0e) (w 0xfe007805f0f32 0x11fc42585f10fc9 0x20e403087aa815b 0x2b63f38133015a))) (q (q (w 0x14746ce80b314a5 0x92c15f85ed0b7e 0x1cf419b80ad0f0e 0x14a45df8501132a) (w 0x1f643f387df0fc6 0x1bec36b88830e12 0x3c3cc803f0062 0x2ffa01fc7cf00be)) (q (w 0x183401f405f9ac2 0x16ac0fd83b4815b 0xb1c164831d0822 0x229464940df8aaa) (w 0x1e1c3db80bb0012 0x189c3ab805f091a 0x1e6401886230c6a 0x20fc3b988f508fe)))) (q (q (q (w 0x17e29988830d02 0x20c2568ac90269 0x2ec00480cb014e 0x311409d408382be) (w 0x20c3c38b2702fe 0x1cf430c88f500be 0x34fc118847f0ee6 0x37c510881b107e)) (q (w 0xc0c45f8305060e 0x220c37786810a66 0xc431186350c4e 0x15c43f187d90f32) (w 0x16c422800880bf 0x1d5c39e80bb048e 0x8cc3c3877303ae 0xad416382cb0592))) (q (q (w 0x275438a8d89102a 0x1f9c01f857100be 0x181c31488830d02 0x2b43f18799001e) (w 0x4c1648070807f 0x16e3cc8307060a 0x17e1d6858b0b49 0x2a04223835f0d29)) (q (w 0x16c510881b0c92 0x1e644418709060a 0x1f7c294899515c2 0x1f8c01886d70fb2) (w 0xb24116818080b7 0x1c546c48815058e 0x4c02f805b13aa 0x1f7c2948ae1132a)))))) (q (q (q (q (q (w 0x1f643f18bbf007e 0x1a0437786d70dc2 0x3c44180310c56 0x1ba201fc0ad0fce) (w 0xd8c565848f0d22 0x16e6038bb9075a 0x17e1f484c1081d 0x22038c60d0f89)) (q (w 0x2dcc298890f141e 0x13bc5dc89b30fca 0x10c4136891709b2 0x276c1f940838a26) (w 0x118c3d5833b1b1e 0x1e1c20a86a516ee 0xecc06384d31392 0x335c0498b2909b2))) (q (q (w 0x144c04187b71096 0x189c44186c501e2 0x1f642d086350d5e 0x29e30687ce8107) (w 0x3ec079876b0106 0xfc65087990fce 0x12c419a4083801e 0x57425787ab0722)) (q (w 0xe043db8c630eae 0x135413684150856 0x33243e784ed09a6 0x1abc04187d90ed6) (w 0x1e6407987e70c6a 0x3c401f800f1942 0x2cc063822e807f 0xfe01f8ce28107)))) (q (q (q (w 0x103c23f84d90ecd 0x186c14f40ad99ba 0x32543db40df82ee 0x2024483833481ef) (w 0x307c062848a826b 0x189c38f833d18aa 0x29ba0a4c6350d5e 0x576428805d00c6)) (q (w 0x1af430880c5027d 0xe3438c824f09ce 0x5743e388c10cd2 0xe041d7814915fe) (w 0x189c35c86fb1742 0x51431a803116fe 0x1e3c007814d0a66 0x1edc20e815303ba))) (q (q (w 0x30141c9803f000e 0x1a9a0aec03f02a6 0x315438f806f088a 0x1f043d4833d16fe) (w 0x18d431387b70fae 0x3c3ec415f800e 0x5dc0a487c282ef 0x32840af80070f6e)) (q (w 0x1eac007803f02ba 0x100c533852482bf 0x60600381410322 0x604258815b130d) (w 0xe040a780070282 0x1edc5bf8ba109b2 0x1f0c31a86b9000e 0xfc007815f1942))))) (q (q (q (q (w 0x12bc3db415b82ba 0x1b0c2eb415d800e 0xf1c26384170706 0x18d435c88830e12) (w 0x57e34587010da6 0x1bcc0ae86c30979 0x1abc35086d302be 0x1c3db833d0c6a)) (q (w 0x5761c3815c82bf 0x1eda0c0cce9007d 0x14b20dec00707ce 0x2edc4ca815d02be) (w 0x1edc3f185550f56 0x183401886d7000e 0x6040bb87e71942 0x56e007803f02b6))) (q (q (w 0x213c03b89ab0fbd 0x4fc3b980b3044e 0x1e6439e840300c6 0x18d4313814f0fc6) (w 0x183400386070cc2 0x3c01f81811942 0x22031c7c302b6 0x28d4257415b854a)) (q (w 0x3c43ec87ab191a 0xfc00387b7001e 0x2cc03b415d80c6 0x2e743ef89e90fda) (w 0x323430684ed0fc6 0x1edc3f387d90f56 0x1c01886d700c6 0x6040ae800f007e)))) (q (q (q (w 0x18c41ef8baa82bb 0x265429383a308fe 0x1f9c3ec87ab176e 0x574646860d0fc6) (w 0x1c2403187b70282 0x18d435786a11106 0xfc00380310dae 0x18c20aec181001e)) (q (w 0x25d439e84030222 0x5040c0876b02ba 0x5140a7800f000e 0xfe031803f0296) (w 0xf8427240638c12 0x8c419541118d82 0x5766048788829f 0x2a820a7c2bb029d))) (q (q (w 0x10a43db40d581aa 0x5de0cc8bea82bf 0x30ba0c0c9d709a9 0x2eb4300813101fe) (w 0x261437b40ff8ad2 0x3fa098c2270b56 0xfa40988773032a 0x3fe01f85530ac2)) (q (w 0x65445e830d1165 0xe3c222864683af 0x203c27c835f075e 0x1b3401b83d1079e) (w 0x10cc4c280090d46 0x75c3b98227078a 0x3fc0bb81cf0fc6 0x124c2b880630976))))))) (q (q (q (q (q (q (w 0x11dc321899681ff 0x28441e8847f0d46 0xcdc186856107d2 0xfc29a81951692) (w 0x73e03187e282ef 0x1dcc0e783e90261 0x4c607f855302ee 0x261435189ff07a1)) (q (w 0x1dcc3f183e9044e 0x3fc098853510d2 0x8c42ec40ff80c6 0xc1418382e30182) (w 0x17ac2b887e3123e 0x1a0403187990a6e 0x338c01886fb1106 0xedc2bb40c1807e))) (q (q (w 0xb9435f87df070a 0x247c2078481090a 0x1a0425d87e31072 0x338c07988830d8a) (w 0x18ac37080c10f6e 0x18c3cc849301fe 0xf143f140c18f56 0x3ce01f84310c12)) (q (w 0x2d745ad80231725 0x16041d080090332 0x14bc4cf8a591342 0x171c50488b281ff) (w 0x9640b78d0d046e 0x15a4300840b17f6 0x22f400f83568263 0xe62098c6090262)))) (q (q (q (w 0x24843f141098212 0x4c40ccc77302ef 0x304079803f0c12 0x22ac20741318926) (w 0x73e26c87e307d2 0x2fec44c82d512f5 0x254c21b85c70012 0x22f419b834d039e)) (q (w 0x6642b3832f10d2 0xfc07f86090262 0x1eac24980c101e6 0x3ce67782ee8183) (w 0x281c24880b50279 0xdc0f48793154e 0x2eb407480090e86 0x11fc6038533092e))) (q (q (w 0x18d4313815d0e16 0x1dcc35086e102be 0x1e5415386350c56 0x20e205ac03f0f22) (w 0x2cc3f183e9073a 0x18c31a86a10a32 0x31456180f281d3 0x189c1f085190276)) (q (w 0x3a43db87d90c6a 0x3042498063016a 0x2f6c0d640b58f56 0x103c056847f09b2) (w 0x3543f184311072 0x124c05a86090182 0x2d601f88830d8a 0x1f8c1f48bab0fb1))))) (q (q (q (q (w 0x18d435080b50f6e 0x2d601f86090182 0x1eaa060c8850ee5 0x4ea05ac7cf016a) (w 0x18d431381f71586 0x3a4222811081d3 0x220c3628839081e 0x2d43c340e982da)) (q (w 0x1e6407487e281e7 0x18c07980e98976 0x1e1a079c7ab0926 0x2c82074c7ab01d2) (w 0x3fe23b847b084a 0x3fa088c3ef19dd 0x12dc56a41319012 0x5b62528d6082bb))) (q (q (w 0x9ec47e81c70e65 0x5e40b98415083e 0x1bec02385bf0b76 0x92c01885ed0c46) (w 0x7458c4047818e 0x20c28c401d8aa2 0x2ee2041cce301e2 0x136428d41738882)) (q (w 0x18746824199882a 0x2d143bc803b03e6 0x2aa20d6c0bf0186 0x4d201ec13b007a) (w 0xcd41a288090d2e 0x71e62685b6826b 0x57a0e7c43304ed 0x19142bc40ad815a)))) (q (q (q (w 0xc437d85bf082a 0x2f42aa875082bf 0x75e0ef8772817b 0x1dca0efc1e70ee5) (w 0x65c3b941938326 0x6260c48772832f 0x7b20f3c8550ee5 0x7943b941e9841a)) (q (w 0x6560ca877283cb 0x1dca0f6c21b0ee5 0x62c3b9406580ca 0x7ee11d87728317) (w 0x1c8210dc20d1171 0x834383421d841a 0x8ae10684a68453 0x1dca116c8b50ee5))) (q (q (w 0x834495422f914e 0x8de58987728463 0x2c8a11dc20d1631 0x2b9c3b9423f841a) (w 0x93e5a887728483 0x1dca129c9df0ee5 0x2b743b9425996c2 0x9d65a9877284cb)) (q (w 0x1dca13bcb470ee5 0x8344c6427b90d2 0xa2e600877284ff 0x1dca14bcc330ee5) (w 0x8345e142a597fa 0xb266568772854f 0x4aa171c20d0845 0x1b9c3b9412b841a)))))) (q (q (q (q (q (w 0xba63a9877285cb 0x1dca00bc20d002d 0x2e3c3b942ef9776 0xc2e10687108613) (w 0x1dca186c8ad0ee5 0x138c3b9431f9086 0xcae44b8772864f 0x1dca19dc20d145d)) (q (w 0x2b4c3b9433f95c6 0xd3645d87728697 0x1dca1adc9470ee5 0x83422c419f833e) (w 0x816102877286c7 0x1dca1b3c9490ee5 0x2fec3b940818102 0x95612a877286db))) (q (q (w 0x1dca0a3c1470ee5 0x2afc3b9436f946e 0xdfe41a877286f3 0x1dca1c1cc290ee5) (w 0xf343b943858bce 0xe3e6a98772871b 0x1dca057c0af0ee5 0x30c43b9439398ea)) (q (w 0x8e611c8772872b 0x1dca1cccd870ee5 0xda43b9439d95be 0xe7e317877286d3) (w 0x1dca05bc0b70ee5 0x15ec3b9423d847a 0x2ee05d87728747 0x1eda00ec20d0039)))) (q (q (q (w 0x141c417420d800e 0x222c28643ad8256 0x4d205ec7d3017a 0x2a0c3db41359986) (w 0x2c942a98af8875f 0x11dc19b84150a7a 0x19d415180b308f6 0xece01886d70c0e)) (q (w 0x7e418280c3077d 0x190c6248a211aaa 0x311436f43b58c0e 0xecc30c829902fe) (w 0xebc38a84ab060e 0xaf415b81a90eae 0x1f8c0a783b5056a 0x190c31487cf0fb2))) (q (q (w 0x15c444186070d02 0x53e3cc824b007e 0xe6c1e189d702c1 0x14cc095849282ff) (w 0x33a40a787cf01e6 0x220a7c03f0c16 0x2b43d541a989ba 0x1b143e787d90fc6)) (q (w 0x2b631a86a11106 0xe6c47e819909a9 0x53c04184928333 0x53e01f860b19d2) (w 0xece33f80f10331 0x1d5a1dac0b90c59 0x18c0a743b7826a 0xaf42c78c16829f))))) (q (q (q (q (w 0xeee44186810eae 0xc1c18281a308c9 0x19d44ea8a21164e 0x5ba0d1c24b0c0e) (w 0xa2446a81b18362 0x940a7428981da 0x1b14207875e804b 0xa4444182b50d02)) (q (w 0x344c3d5845d062e 0x178413780910fc6 0xc3419a80ff0012 0x5fc00389f3093a) (w 0xa46674815084df 0x2e0c184816f04de 0x94304859f054e 0x22137c293029e))) (q (q (w 0x2b64479822b061a 0xe5c285818113ae 0x6060a7826f1406 0x7f42df80f111a5) (w 0x7f601886fb0496 0x11ca115c0f30f1d 0x174420a86050a82 0x2ffc2dd85bf056a)) (q (w 0x181c33a85270496 0x60411580310df6 0x3fc0598073000e 0x3fe0a78025093a) (w 0x9be3c784c30765 0x149c0e2857f03f9 0xe6c0f48584854f 0x3cc3e74305801a)))) (q (q (q (w 0x3fe07f8290860f 0x13740b085950521 0x5860a780ff072e 0x1c153c2a70455) (w 0x6042c281610522 0x8aa0b0c0ff072e 0xc437d85bf0496 0x296c00388a1082a)) (q (w 0x53c0b083bd11a2 0x58607f81810a4e 0x7f46638157054d 0x161418281c503d2) (w 0xe5c19781810a4e 0x1e220abc16101fe 0x16fc291824b1316 0x220c01886ef0df6))) (q (q (w 0x296c45084150f9e 0x55c2c483bd11a2 0x149c0a7829302c2 0x9430480ff0302) (w 0x277413740ff89ee 0x414092876a82af 0x92c3e78199018e 0x1cc00487b702ae)) (q (w 0x341cd859709ba 0x3fc0eb8025029e 0x1bf440640738926 0x165423f83df075a) (w 0x3fe1cd805110fa 0x92c07f80470f6d 0x1f3c09585270f32 0x3cc0a7807309ee)))))))) (q (q (q (q (q (q (w 0x162464c40478f9e 0x182c674804680e7 0x168c28c4047804a 0x182c674814f008e) (w 0x12ac0e74025804a 0x1e6400483bb008f 0x544006803f09ba 0xa4c07487ce81ff)) (q (w 0x3a6674849301fe 0x3a6074860b007d 0x5ec681831d164d 0x1f7c3ec824b0e36) (w 0x198433a80e90f32 0x1c8a074c0250c0e 0x2bb43a8872509f6 0xebc028876108fe))) (q (q (w 0x1b1429a8293060e 0x9430386431106 0x1e6429b81a3057a 0x3a4007860b01d2) (w 0x3c07440ff99d2 0x5dc007c0ff0c16 0x3fe01287de81d3 0x3fc5068bdf0e35)) (q (w 0x1e6412586070cc2 0x3a43cc8321001e 0x3c30386750c52 0x3a62558050801f) (w 0x3c14982691925 0x9430386430a62 0x3e3038643075e 0x3cc1dd80e902a1)))) (q (q (q (w 0x1f3c007860f0f32 0x3e01f860b19d2 0x96303864305b9 0x1e1c007c063001d) (w 0x229465f8a9881d3 0x3c4004868d0866 0x146409d87cf0166 0x181c3218d2300ca)) (q (w 0x2102074c0e90f32 0x1b1439e82330222 0x4ec07d88831392 0x1f3c3f186070c86) (w 0x1e6407487b70e4a 0x3ee392885081d3 0x18c01f860b01d2 0x3fe1138d1481d3))) (q (q (w 0x3a411389fb0f31 0xfc3058ce90fc6 0x10d412f406380c6 0x3c079877c81d3) (w 0x18c05a400f80c6 0x3e01f860b001e 0x18e06781930561 0xfc3058ce9001d)) (q (w 0xfe69c8132801f 0x1f743d189610e69 0x135c1148b38816b 0x1f7c5db831881e7) (w 0x7c43ec41058fb2 0x49616f800e8223 0x4ae0078c391439 0x1941cd8a8f0351))))) (q (q (q (q (w 0x14cc1c1414f801e 0xc54299814e82af 0x3a0a7c00f0736 0x53c056415782ae) (w 0x34e41bc40ad82ae 0x2b464688510216 0x2b600781571782 0x136438e80930fb9)) (q (w 0x19f405186f10702 0x2a0c3c34157801e 0x314437f41618f6e 0x3c420a86df14ea) (w 0x15e41c084d5099e 0xf429484d9088a 0x1eac3ec8839081e 0x190c44186c50f0e))) (q (q (w 0x1bec32b88710c0e 0x336446b403d8062 0x3c5688301046e 0x66629487d88303) (w 0x2bc34283810af2 0x19c00781c509ba 0x68e67480ad0fbe 0x3a0ebc25b001d)) (q (w 0xc4400741e984ba 0x78e0f1800e83e3 0x3a0f5c1eb001d 0x215c00741df83be) (w 0x43e087800e83fb 0x3a086c10d001d 0xbdc007410b8216 0x92e179800e8457)))) (q (q (q (w 0x3a083c107001d 0xbe400741038206 0x97617e800e84b7 0x3a12fc2ff001d) (w 0xc04007426985f6 0x98e131800e84df 0x3a066c0cd001d 0x99c00741e583ca)) (q (w 0x986130800e84cf 0x3a148c2f1001d 0xc4c00741e183c2 0xb7617a800e854f) (w 0x3a16fc1250cdd 0x24fc00742f1919a 0xbd6496800e85e7 0x3a17bc95b001d))) (q (q (w 0x2a3c007421d843a 0x8be117800e85f3 0x3a17dc6f1001d 0x2ba400742fd952a) (w 0xc06597800e85ff 0x3a182c6cb001d 0x29440074237846e 0x93e127800e860f)) (q (w 0x9ca132c265001d 0x2e1c0074273824a 0xc4e46d800e8623 0x3a18acb5f001d) (w 0x2f8c007431797b2 0xc865f0800e863b 0x3a1cbc7fb001d 0x20f400743ad8dea)))))) (q (q (q (q (q (w 0xece51d800e875f 0x3a1ddc67d001d 0x298400743bd9846 0xf0e5e0800e877f) (w 0x3a1e2cc19001d 0x28b400743c78e26 0xf46608800e879b 0x3a145c28b001d)) (q (w 0x25c400743e59746 0xfbe615800e87cf 0xc3a152c2a5001d 0x494080430f824a) (w 0xfce43c800e8203 0x3a171c2e3001d 0x25b400743f597f2 0xba6174800e87ef))) (q (q (w 0x3a1fcca57001d 0x12c00743ff9046 0x23e047800e8097 0x3a177c2ef001d) (w 0xc2c00744098e1e 0xcee19d800e8617 0x3a205cbdd001d 0x24bc007440d99a2)) (q (w 0xcfe19f800e8823 0x3a209ca49001d 0x1f4007434b8696 0xd361a6800e80fb) (w 0x3a20bc70d001d 0x1f54007441992f2 0x108e634800e8843 0x3a212c9e3001d)))) (q (q (q (w 0xd8c007442994be 0x10be65a800e86c7 0x3a220c853001d 0x1a4007444395e2) (w 0xd9e1b3800e80d3 0x3a040c081001d 0x20ec007415982b2 0x95612a800e888b)) (q (w 0x3a223cd0b001d 0x15ac007407980f2 0x113650e800e8893 0x3a227cd09001d) (w 0x230c007445591d6 0x1176367800e88b3 0x3a232c973001d 0x12e4007446b9512))) (q (q (w 0x1216692800e8903 0x3a1bcc379001d 0x334c007448b950e 0xe0e1c1800e891b) (w 0x3a1c2c385001d 0x34cc00744919a3e 0x128e6ae800e8927 0x3a1c6c38d001d)) (q (w 0x2f9c00744a795a2 0x2be057800e8953 0x762141c283001d 0x8e400741d9824a) (w 0xe761ce800e8473 0x3a256cd8b001d 0xb0c00744b199ca 0xa16142800e8587))))) (q (q (q (q (w 0x3a1cfc39f001d 0x63400744b398de 0x2de05b800e831b 0x3a1b2c365001d) (w 0x1a1400744b78c66 0x12f62d4800e8973 0x3a260c893001d 0x7fc00743a38746)) (q (w 0x6de09281b683ff 0x94221fc43f001d 0x76c0074251824a 0x3e2ae800e83b7) (w 0x6b206fc12501bd 0x49430d41ad824a 0x130e05687de824b 0x130c3e7803d0fc5))) (q (q (w 0x68c0e2860f0bd6 0x33c4394403d99d2 0x2dd42df41a38f06 0x22e05f808b011a) (w 0x146407880b31575 0x181c321813b0256 0xf4303864302c2 0x23468d8180811b)) (q (w 0xf667480ad007a 0x2b429883ef0351 0x2fca046c1e5007a 0x11a2095cb0d0456) (w 0x3c446b8415176e 0x181c32180c70cfe 0x79409587b70f0e 0xf4056808d0a62)))) (q (q (q (w 0xa0464f8008811b 0x13740fe44c38862 0x14c4033800d161a 0x1702263c03d015a) (w 0x10c426185e9126e 0xb62261cb0f16ae 0x48c3f4816f06e2 0x80424e8335054e)) (q (w 0x245c00180d9116e 0x9745f98b1504da 0x20e43d542018862 0x2f6c49a847f0486) (w 0x804078810f03fa 0x2c3458784c305da 0x14c43f187870502 0x131c046803d015a))) (w 0x3d80ce 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(3,1761313),(6,14698537099),(7,801670972859219991),(11,126455045496879),(12,1116992772810154017),(14,1040455772025569327),(16,1058472920454586482),(18,58830449016843),(19,1080987069898670224),(21,6752269527285920596103),(22,7969961764346053001242),(23,70730425570698803507068954),(24,420),(26,58830448975883),(28,247724370401951767),(30,72544035688078382144536608),(31,8486326512360916525102),(33,8117481711128026448011),(35,1121516718168154259),(37,103366375071858),(38,14161666199),(40,127008090284239),(41,8523413695980551921847),(44,544755278406032920444406988938),(45,60150021258161001077572885187320447008),(47,871610737132246594920365948955),(49,828762947018874926),(50,13892673582),(51,14362787872),(52,12281856078),(54,252231818252910614),(55,68009751716821545016410145),(56,132506587021408),(57,7464513553994379998260925821222956),(58,10402586679),(59,123708749561889),(60,100615649935474),(62,129204562903086),(63,1245217),(64,986392234055393326),(65,120404174102560),(69,111834272426507672301527059),(71,1441245343005392928),(73,12987052816778924843040),(79,12214525978),(82,132503030833198),(83,1974368),(84,1080993118353334442),(86,8855495627751888216110),(87,94018043166766),(90,614088989246703207151989088288),(91,756691059396722734),(93,1058469619772219438),(94,39881505337833555902650275569460502575),(96,8080642274971020574766),(100,25993897478173524536410118),(102,11611234350),(106,8486470661088258187378),(107,8043748803868984664179),(109,116004315774998),(111,51510039290508992974820609392738746386),(112,1121523314097201198),(113,130307833176253),(115,12987516700734683537440),(116,1121514516863148146),(117,7969822186296669536401),(121,569518614656015118688978886703),(123,117651435421722),(125,123159194222625),(127,7583686698),(128,3320540048901900681222),(129,10537361555),(130,8634112167667781263398),(131,10537361547),(132,986401031759044747),(133,14698127515),(134,14698111123),(135,14698111115),(136,1035945571703857231),(138,9150539927594923614322),(140,1121523315909517519),(142,132503030603822),(146,4206132396423546994706),(147,1042420474522404676952757035030),(149,579424250775008486667003707506),(152,8523382168583398432918),(153,1035928528602734689),(154,7933032308978427805810),(156,5030592243527460593187955388186650),(157,19193397274),(158,19193397270),(159,19193348118),(161,67707889498576275437781052),(163,132503232192558),(164,4464630036425815547983),(166,126458870415393),(167,1058472370967797806),(168,14361747488),(170,100061396860954),(171,32155801632225168865669863075408700842833745362976),(172,136901547188390),(173,527426233476203905599208038538),(174,74962071826276326110314610),(175,66194370739048437453832234),(176,157244525559840),(178,12987435648586110140448),(179,16643465271),(182,1013429227598831639),(185,436897548071493664),(186,8486470661086244921458),(187,16106512416),(191,1080993118353580239),(192,579422134675060176569446064174),(193,767611684168065468537604784168),(195,100616656707630),(196,92919940833326),(197,127004935774254),(198,136901479989383),(200,10201727009),(201,100616522227758),(202,127005875298350),(203,127004801294382),(204,126451555590243),(205,1058472921126355058),(206,9150404794864540024864),(207,8486322025807008301102),(209,8855256889681630380064),(210,1612345298024603689),(211,66524144861216),(212,113809252499502),(214,3911173644627768205335),(215,127006882013353),(216,101716906573991),(219,7342497225312352008637223834566662),(221,481935193277063238),(222,544997682620997665),(223,1441251944437350432),(224,61484056442545548688442609629353795634),(227,596758131408097923638817374322),(229,299615343193583924727434043448),(230,179771359182854),(231,986407080079597715),(233,5030631862747944149651495550648375),(234,517972787999858726),(235,12148170899),(236,1342132619454013450),(237,8670361558601087434784),(238,136354475212833),(239,15771983918),(240,11611234443),(241,15772000427),(242,11476754478),(243,1044962120431624238),(244,12148170866),(245,15771984011),(246,11476983854),(247,103371201177185291808202822),(248,12685058205),(251,157233854021639),(253,97318121644078),(254,98415552807026),(255,1499250),(258,1085494515199189038),(259,6107168797),(261,96722773211589328304013344),(262,704545),(264,1360149213027319846),(268,527426234951974958342899630214),(269,7674777888647355088943),(270,128657021624367),(276,1035943925054070831),(277,12013887643),(278,1085494517078237230),(279,129758144315438),(280,8486326530504804843567),(282,1040445326933696657),(283,819739803905843246),(284,1085493966248714286),(285,8523413684433464639535),(286,72846414752957380297039918),(287,69823804979453883109654575),(288,1040428282355720238),(293,12685041819),(295,103365905563694),(296,96725355219765863794286610),(297,792727003308638254),(298,8892154900677513232430),(299,828762948898177171),(300,101716235460654),(301,12617924778),(302,12617859226),(303,103366039781530),(304,12282388627),(305,12282388594),(306,8670987648019867975726),(307,12013690994),(308,12617924762),(309,819754100241612915),(310,990912328974418034),(311,11946770586),(312,8855473083357954695207),(313,168229104672791),(314,824256598612434990),(315,968374537145081902),(317,1044962122311065646),(319,8486331036855090610223),(321,66497856874319423049252979),(322,1080993118688264238),(324,614083548195174838264646516872),(325,101716369686574),(328,12685041835),(331,1085494518957285422),(338,986385086827159598),(339,12684992669),(343,1080992568463540430),(352,4464630033127280664608),(353,11437674927875386957857),(354,1504258905692782599),(356,74962256293718160435380270),(363,75264635128894884081279129),(366,12684976283),(367,86322065752154),(368,9150666050926557913120),(369,1035946124077326383),(370,1085468126920122414),(371,72846304000435343800205447),(372,846777345595457582),(373,8892299034010014236811),(375,846769099258085422),(376,101167351931027),(377,124258908299378),(378,100616455241842),(379,16443154602),(380,120410080436338),(381,120960977617043),(382,93468824330354),(383,12617859219),(384,1080993118353178778),(386,120410617757835),(387,100616455241875),(388,1121523315976249390),(389,1053940179675463727),(390,1040455773166034990),(391,274748167525040156),(392,120960977617053),(393,12416622746),(394,12416622762),(395,100617327837352),(396,517972787932479526),(398,824252201572737178),(399,1044962121572474926),(400,129207314825355),(402,4026990640),(403,7932924208294592069678),(405,8597218666330316947502),(406,36271058496239748084465688),(412,3357699280767577350162),(413,8634040113378720899119),(415,828762946817572910),(421,129205233991726),(422,1058470168857100334),(424,1657386792527863825),(429,571992983282032842037309366318),(433,1053962723153567791),(434,100616723734642),(435,120408469757998),(436,72846451511323793389076526),(438,1040432681274720302),(439,1040455770146414638),(443,100617461899411),(444,8670663344861400154158),(445,455612715245090992391564951686),(446,5369356358),(447,8523220006007638736942),(449,131957167767598),(450,1058440480902299694),(452,1558295504352829451),(453,57494912166266088324436146942078353434),(454,1040432131183296558),(455,824250549150687278),(457,69823509827029155036119063),(458,1040455772629164078),(459,12617703571),(460,80274080743470),(462,846761401334513710),(463,8670987648568080523310),(465,71032435610610043215306798),(467,8634058125577939419334),(470,134155586691186),(471,103366375325810),(473,101167352037490),(474,238047958663193),(475,7933032308978226184216),(477,120410080772243),(478,134154512949362),(479,136903292002418),(480,1085495068377850032),(481,129208053096587),(482,828762948294066311),(483,1017914133247639666),(486,1058449278807416946),(487,183623811194954),(488,124257230577778),(489,183623744045126),(490,1117019163707097185),(496,53331616178208),(498,12147990675),(499,1058466321237434482),(503,124259511984242),(505,10537361542),(506,118209849516179),(507,1117016964683849842),(508,120960977576075),(511,846763050601955374),(512,1013424829015400495),(514,123709286916241),(515,132505379938449),(516,98967993155738),(517,120960977551517),(518,118209782268051),(519,12987016787981905813536),(520,100616723710066),(521,846776797584769139),(523,1053962723153600659),(524,986388935117963421),(528,9187293785461324038258),(529,12684951709),(530,129758144512046),(531,972895731307823218),(532,103366375194738),(533,120410819158130),(535,1441281077133295648),(536,120410953375858),(538,118211661160562),(539,120410684416114),(540,1058472920454709362),(541,963886882650996851),(542,4543715363933071692003986176606342),(543,103366442541170),(544,100617327698071),(545,120960977658003),(546,136901480046743),(547,101716369662106),(548,846777345394131058),(550,819748601005752435),(551,123155705323613),(554,132506923581613),(555,10552596076484711604256),(556,100617461899414),(558,12282028146),(560,10805018672),(561,1540279456911474758),(562,1040440377856041074),(563,1540279456911376406),(564,47834259308566),(565,124259243548786),(566,1008906378532282400),(567,119310837670039),(570,7933045819780329840787),(576,7896134315035445354610),(578,1049439330035351702),(580,594278926598772041047759052832),(581,1058466321237368946),(582,986388935117717638),(584,136904835522726),(585,1017933376915955826),(586,1040432681274703918),(587,8486488680436113793171),(588,4381530368342877992106098234032262),(590,136903762043084),(592,1013431426891849943),(593,136354609651826),(595,12148097178),(596,101167351783538),(598,123709756686493),(599,56630687948874),(600,1058466873409642653),(601,100617327558790),(602,14832836817),(603,8670798477591716356242),(604,120410953302163),(606,8670816491989286207622),(607,569518312461471699435135221875),(608,1058445979601313907),(610,414381199000338461),(612,1558295504352788506),(613,8154447287109207810198),(622,13892640814),(633,409871001766256647),(638,100615582834826),(641,106394622638968621897539616),(642,12987052816778052313120),(644,8634112174271494750287),(650,117269752542751101043810383),(651,32988570320918),(652,262166),(655,131957033476273),(656,100617260679225),(663,129208120270962),(665,15436898419),(666,15705333875),(668,30789547065370),(676,1080990919330308294),(678,30789547065366),(683,13208413748962376736809),(684,9731924014),(687,15053083657681976754216),(689,2454411749915450809180565459435543),(698,517973337956999210),(700,58830449360938),(702,1040455773166428295),(737,134705409581170),(739,124808731189362),(740,62476170258213150600719049684406378540),(741,134155586650226),(742,134154512908402),(743,124258908258418),(749,136905641074802),(750,136905640812658),(751,9150643533480057020530),(753,136355885252723),(754,136355884990579),(758,30790016974870),(761,132505781616673),(762,8744743097464490475634),(765,118210990121095),(766,66528238829624),(769,8707854108522142294156),(771,432),(776,213856219643910),(777,571996609764109550677930729494),(778,8634071641874446803142),(779,211692274780995606),(782,222652312666118),(783,224851335921670),(785,3449143),(786,4169432579003828797472),(787,3514655),(792,8302021240248908120221),(794,428),(796,3383583),(800,1117015865104793657),(801,3547423),(805,8195009592078595304595239553302568),(806,3186983),(807,1117019159009034288),(808,103915929870504),(811,424),(813,13356496605560697380906),(814,132504976212001),(815,8486488680436583743642),(816,3547439),(817,14497276039),(819,168776242905094),(820,111829881547431942942285874),(826,3547447),(828,1974305),(829,13208332681418425950255),(831,1288077325875019802),(833,745501),(836,3547457),(840,222656742391880),(842,224306009833544),(846,2029376059480614297610),(847,50033081270342),(848,3514703),(855,3514711),(858,3383643),(859,981884784526180375),(860,3514715),(861,481938492550144029),(876,31435871654542306642878486),(879,2147696662),(881,3481963),(893,3449203),(898,216198623455870998),(906,4026925088),(907,299615645461810701747874029590),(910,517972787932512298),(911,4243215057748501389391),(914,13892722734),(924,824258247879999602),(928,136351656902713),(931,117659959230487),(938,136349643374625),(942,113259361976353),(945,116010826260627),(956,56628540211247),(959,103371644007166285533864018),(976,7505070978810781986970028349177906),(979,15033630753),(985,72543592885088743304986653),(986,1117015867252736089),(989,59487983428382150590640564383324520527),(990,72544072541012140537995378),(997,70730646958599258543751206),(1013,31133049948876931300982831),(1015,124255217016946),(1017,69823509831548701609443443),(1018,9150621011627119288416),(1019,109412029908202684592807978),(1022,2941215),(1023,9150666024530091565088),(1027,1058473471284658290),(1028,119311441690777),(1034,62126433886240),(1036,216198623455871002),(1037,1080990362527006776),(1038,66527433523256),(1042,977347647177023544),(1043,79168595681312),(1044,3481959),(1046,100954161428872561898938438),(1048,9150666051479267770566),(1051,11142297321521979711530),(1052,508960090113040416),(1059,1040450275608043655),(1062,1040440377856114857),(1064,15033565217),(1068,1396182408629731366),(1069,136355885252793),(1070,8634058129426230091926),(1073,157236672782361),(1079,3514721),(1080,3481935),(1081,74962256181103973447884832),(1087,3481903),(1088,123709286916303),(1089,413),(1091,238048294338592),(1092,1445722004530806822),(1094,12618036865013211848759),(1095,396364601467600918),(1096,36573843362474465589395478),(1098,247725469846470678),(1101,9150593984536427307062),(1102,1121496924475826326),(1103,213310893555784),(1105,9150620988537844391975),(1108,1062978720179241074),(1111,3416411),(1112,1058472920119394418),(1115,121508719665298),(1120,8634112177563386011744),(1122,12684034080),(1123,119861196939379),(1127,3481969),(1128,131957301846188),(1131,8634062630277010899082),(1134,136355885252797),(1136,32340684347767820887670790),(1137,13872496542212319518776),(1139,1117021357562339383),(1140,8265127745504016564378),(1142,132505379938511),(1145,129207784136843),(1146,15772434571),(1147,11806461172968749006865),(1151,16174415905),(1152,131951059410991),(1153,8302021239695461113970),(1161,62126433681425),(1163,120410617782426),(1164,12766200861180407021594),(1165,131953543487632),(1168,7583686688),(1171,123709890977992),(1172,1040455772629557383),(1176,977398780709625990),(1178,9187464955233519591538),(1180,1017933926604423282),(1184,124807925784691),(1185,3800421137437027655712),(1186,123709622419609),(1189,481935743771099215),(1190,27506161805062804009533446),(1194,972895730905047175),(1199,2914801762269296590870),(1200,4464548962835624099857),(1201,1040449725517127830),(1204,12986944727088460570656),(1207,1085494518957400233),(1210,8486515704233438339277),(1211,100616656593031),(1213,117657945956491),(1214,118761685926023),(1216,114363102478471),(1217,1396163716999209010),(1218,238047489024032),(1224,8855419053355559501905),(1225,124259109585010),(1226,13208413754460270772294),(1227,19194372128),(1228,100617193595030),(1233,71032952232058840738758770),(1234,8560329705974331457736),(1235,113259898847265),(1238,1540279456911474743),(1240,1058466873409683661),(1241,1117016966630621298),(1243,73752592536779443454320793),(1246,8670983144970466771151),(1247,98416425255046),(1248,136905304703009),(1249,47832514355250),(1250,15975704609030874193952),(1253,26297235985448724523532298),(1254,1080963976328511545),(1256,134705007009907),(1258,4026990624),(1260,1396163716932059174),(1262,287),(1267,15033663521),(1268,213014),(1272,1085494518957662409),(1273,1121523315976626377),(1280,579422134970316159343226077299),(1281,1085496717980950733),(1284,1080987069696835665),(1285,11878760480),(1289,534855084556336815274632355976),(1297,12683968544),(1299,118207768879242),(1304,1058466323519627468),(1310,481939042305957930),(1311,121510733349021),(1313,1540294300318351379),(1314,1085496717980852429),(1315,1121523315976560841),(1317,8302021240799134081227),(1319,1040455772025462919),(1322,134704403030131),(1324,1017933924591100018),(1326,986403230916870298),(1329,195166803951656),(1330,1044962122311327951),(1333,8302021239149329752179),(1336,8154429267762761384050),(1339,1103511116020621519),(1340,986399382491603098),(1341,129207784521867),(1342,129207784562827),(1345,157236001693728),(1346,1008919572671365142),(1350,1121520566459342962),(1353,127008760848519),(1357,990912325082046578),(1361,1040449725315375251),(1369,13825630352),(1370,481935193746825242),(1371,128657490829387),(1372,1013428126947156118),(1378,213308745850927),(1379,222657211752454),(1380,123709890822301),(1383,3099395317540793491503),(1386,1058472920589369458),(1392,108203325485551235583762470),(1394,1121511768352768114),(1397,1040448076048335047),(1399,8523382168583801094294),(1402,13892730926),(1405,114363102445643),(1407,123159127375905),(1408,10134634634),(1410,103915862761628),(1413,128657893703713),(1414,1017933926738837618),(1416,1117024661197946937),(1418,986406526230118514),(1421,131957301944492),(1423,1040455773166624934),(1433,15503999111),(1436,8080637785666051260531),(1437,8486511180284925698087),(1442,56628540203050),(1445,1085496717980573866),(1446,5301862422),(1447,1117016964482875506),(1452,8523413693231168536710),(1453,1058472919313989746),(1454,1058473471284396146),(1457,111834161457776018038775858),(1460,119857237205085),(1461,1441214007192518703),(1463,1058472916428152946),(1467,12618036865563303231567),(1470,123159933321309),(1471,517964540790104090),(1474,97318390079534),(1482,981901830581215370),(1483,1117015863091470423),(1485,1396163716999208998),(1486,886401642377635721902182555727),(1488,12765664862997775466522),(1490,66498484158208914712928410),(1496,963853889651212320),(1500,53332488683552),(1502,9150666051479267508390),(1503,136354877808745),(1507,8634098664021563957402),(1509,981870491076845706),(1511,113260100714630),(1512,968375087236792473),(1515,9150638968851158327395),(1522,132503030800430),(1527,12349530247),(1528,8855473096552094556231),(1530,136901614207129),(1531,129207784317098),(1538,123159932780577),(1539,53332488618016),(1541,8265123242997524987979),(1542,1292580925502537766),(1545,120410952753266),(1549,517963990832963606),(1550,927841584635183130),(1551,103367400792108542871592982),(1552,126454038577185),(1554,127008090284167),(1555,118761685672083),(1558,1747458235386396716),(1562,119856431841313),(1564,19194404896),(1565,12765664863547799822362),(1566,53332421509149),(1568,74962256293718162583183475),(1569,1058466322915647623),(1573,1085496716705767594),(1574,1085496717511073962),(1575,8338910223695174844530),(1576,213858702778378),(1578,157236270391315),(1579,1010267275345448851108805279782),(1583,16106528815),(1585,1540297598853333017),(1586,103916131229862),(1589,343),(1590,8302003215950900813847),(1595,119857237680263),(1601,101717107900569),(1606,1277985),(1608,108203104088588605979025455),(1613,136349643186265),(1614,157240632934426),(1621,1040455771018895529),(1625,12415631392),(1627,123159664599129),(1628,128650578813027),(1630,119303521927200),(1632,13824688150),(1633,968391028141899890),(1636,16644964449),(1637,15975704552955713945623),(1638,1237024),(1639,945838393240854617),(1643,544988887064903712),(1644,950359589014364275),(1647,896279554946818086),(1648,66524480462880),(1649,262170),(1652,1835041),(1667,131951059927073),(1674,3221610538),(1675,3221610528),(1676,238047421792273),(1677,1269792),(1680,119854485659731),(1681,13893034119),(1683,16711286817),(1684,16711352353),(1688,123159194951713),(1692,9731891246),(1693,16711385121),(1695,7583760401),(1698,9150666051479267647654),(1699,238050106335264),(1700,47832514355238),(1701,9664602161),(1703,50032745381907),(1707,3154460710),(1708,96768433111086),(1709,1747449987975569480),(1711,1292580925502513193),(1712,10200997911),(1716,126453501706273),(1717,1040455772025577518),(1719,9150593986729276547159),(1722,157236269940747),(1724,8302025743848803926161),(1726,1116996623853338792),(1728,8523368653384993406999),(1732,1441218405239021600),(1734,1396207699544703031),(1737,1008920125783457825),(1738,48384350765078),(1739,9150539939142346096754),(1741,129208052441203)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563650 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf2046c2bf0bd9 0x134154403d99d2 0xe044ea84d7056a 0x9a42bc81710606) (w 0x1f1c3fa88c10f96 0x2bc66484b3021a 0x1f8c1e580691a46 0x57a100c1e5038a)) (q (w 0x1ebc19382470456 0x23043e58b9d02e2 0x1f1c3e281e5038a 0x1d2a121c6571052) (w 0x9d420a87af18c6 0x296417980090256 0x18d4357824304c6 0x33243e6879f0fea))) (q (q (w 0x1f8c05685310402 0x1232100c1e5007a 0x2092121c00d1a46 0x2cc064847b0596) (w 0x4ec28c8089006a 0x265400987af066e 0x1f1c4608ae1173a 0x33243e687c50f3e)) (q (w 0x181c32b86431052 0x2e5a009c7e30526 0x243d78b7704ea 0x18d43578cc90f8a) (w 0xbcc1b38b0d082a 0x4c034826314b2 0xf429882010486 0x61c0ac4013815a)))) (q (q (q (w 0x7b412b40ad85a6 0x634057816f059e 0x4c0c6c0ad019a 0x4340044201807a) (w 0x34e45048bb084af 0x434004827704ea 0x804121826f06ce 0x156439e4275807a)) (q (w 0xca415a8233067e 0x1f8c12e830313aa 0x346c4418681088a 0xf400982750402) (w 0x18c05740138f9e 0x2b416a841905e2 0x4c3d389e70c1e 0x36243f34013807a))) (q (q (w 0x220c340803d8f0e 0x1ea2100c2690606 0x226c24387d7111a 0xf213ac7b70efe) (w 0x346c100403d8606 0x121c0ab87d68503 0x13644418bb90d8a 0x11b43db80a305f6)) (q (w 0xbec48b84cb0f6e 0x2bc4df80a30776 0xa4411581e5038a 0x1f720abc1df0502) (w 0x13740ab42cf8e3a 0x1f1c460815e82af 0xbb65eb87d685b3 0xbce2df8cb90fb1))))) (q (q (q (q (w 0x235c20a80310df6 0x91c0f281df02ae 0x1e7a0abc2810456 0x9d43be87c51286) (w 0x4ac20a87b718d6 0x55c0fe84dd11ae 0x79429882810456 0x282c040412b83be)) (q (w 0x55e12d826f0606 0xc6c09481230109 0x101c2778384810b 0xbec6ac81b3010a) (w 0x2acc051814702de 0x2161a5844d094e 0x55c04285af0549 0x4c11c8533084a))) (q (q (w 0x76a094c14f0256 0x1b34281877d0c82 0x2460987b7110e 0x434040821f023a) (w 0x96c13783670606 0x6241e183788103 0x51c0b78d5904a6 0x4a404081e904ce)) (q (w 0x4ac0098239029e 0xcac1eb823c8103 0x51c0b784d7122e 0x604253826f0146) (w 0x346c094c239089a 0x8f6040812b0026 0x9d41b982890e95 0x31ac2d9812318c6)))) (q (q (q (w 0xf04071833509fe 0xc1426a84150856 0x30402487b701ba 0x6cc3f3800900ca) (w 0x94c127832b0312 0x99c0a3816f1ab2 0x20411e815703d2 0x20600982390256)) (q (w 0x34e403e808506f1 0x279c428810b0ab2 0x4c11c81df029e 0x235c19e80da810b) (w 0x1564063872515fe 0x279c428814d0216 0x2041068787010a 0x1f3c08887aa8103))) (q (q (w 0x2043048012810b 0x954299839e8103 0x36e0ef807d0822 0x2400d81930551) (w 0xc5c12d831b062a 0x43c08682a5014a 0x77c172841901b6 0x103422383f481b7)) (q (w 0x94062866681c7 0x1ebc28c89d504e6 0x4cc3e388c105b2 0xf2c0348d230fce) (w 0xba418181c50c12 0x3400480e3010e 0x36c6918243019a 0x9607d80810026)))))) (q (q (q (q (q (w 0x198c16c847f02c9 0x2bc13b8d39048e 0x71444186c5092e 0x32cc3b1408781b6) (w 0x280400282e90606 0x36c0f288d7010e 0x35641c787ce810f 0x21e30480870fce)) (q (w 0x182413183c7169d 0xc5c51182688223 0x21c10f80a517ca 0x33a406d85310222) (w 0x960408013004a 0xaca043cd230011 0x8ac05781930036 0x204012810d04a6))) (q (q (w 0xc5c13b808481b7 0x36c052811d17ca 0x43c0868009010e 0x4e0408013004a) (w 0x6a2012c30304b9 0x3c66f408185fa 0x21626e80ae801f 0xbfc57a408788d6)) (q (w 0x446479826481b7 0x48e3ce87bb0f7d 0x4ae28c80c70345 0x55e088823704c9) (w 0x12ac23d8c27001d 0x2cc3ef87570012 0x190c28c886309ba 0x19429983830c0e)))) (q (q (q (w 0x183c03387d90f0e 0x2f2c00d83f2801f 0x77c68d808082cb 0x19a0c4c00f00ca) (w 0xcd2043c531010e 0x166c23d885d0c06 0x47c15385f9009a 0x173c62789930242)) (q (w 0x1fbc12581130b96 0x14c4043808101b6 0x4c032800f0312 0x353c0db400f8c1e) (w 0xa641af853e810f 0x17c26d86df065a 0x1eac41c840f12d2 0x1a8436287c30fb2))) (q (q (w 0x220c32b88290c6a 0x181c344842f057a 0x1f8c22f83830a4e 0x4c00787870bd6) (w 0x17e3c381510c1e 0x103c6a786110a29 0x2adc41c8d7503ee 0x181c32187df0f56)) (q (w 0x1f8c3e188830d8a 0x4c007805f0f0e 0x11d2007c7cf02a6 0x129c22683db19b2) (w 0x1d5c61c81df00fa 0x1edc31c813d0172 0xafc21781db0d02 0x161c3c381df1896))))) (q (q (q (q (w 0x17e0ef87e70a66 0x4f405981350d6d 0x76c34087b70c72 0x312c3bd82bf085e) (w 0x2e41db40db83be 0x1a0431c813d0166 0x44e3f382bf085e 0x312c08981390f6d)) (q (w 0x36c032808101e2 0x3c0ef87e700be 0x3c30487870026 0x14cc0ab405f81f6) (w 0xafc344842e8103 0x18243c387e70c0e 0xfcc1bc40db801e 0x279c42885591a72))) (q (q (w 0x4c02f808101b6 0x30c563813a80bf 0xafc0c1829f0caa 0xc3a040c6750c86) (w 0x68466785fd04fa 0xf94134816f19b2 0x7e415f811707e6 0x36241818397034e)) (q (w 0x15d206dc6070d12 0x1f7c3ec852900b6 0x16e32b86e316d2 0x7e426e80af01b6) (w 0x16840e281a71b12 0x44e11c86070d12 0x1a2408982bf011d 0x17c00787e70c0e)))) (q (q (q (w 0x1eda089c7870026 0x2bc5b4846b0126 0x23c18184dd07fe 0x181c34482bf1b12) (w 0x14c43f388830d8a 0x1e1c089801300be 0x21443e7800f0c12 0x36c05740938e4a)) (q (w 0x1edc0e2805b118e 0x36240fc8d47011e 0x8e42d082bf034e 0x1e1c3f386070d12) (w 0x16e02f8013001e 0x14146a7856301bd 0x1f7c3d5838712d2 0x1b1430386750fb2))) (q (q (w 0x69c6c481f91106 0x1f9c3038689057e 0x4c02d87870f86 0x16e3e7805f0126) (w 0x1f7c55b8529010d 0x35d432b86e30fb2 0x16a043c6070c86 0x12ba007c00f0c12)) (q (w 0x5346028aff070e 0x3c02dc20d1616 0x3e009805f0126 0xf5202fcd2307a9) (w 0x1f3c02f82650006 0xe00780130a66 0xa1c42d8b9506d1 0x2f2c05082ad077a))))))) (q (q (q (q (q (q (w 0x31dc30780450012 0x10441d783650796 0x77c001806904c6 0x1f3a001c00f0026) (w 0x1ec202fc00f00be 0x25843d6408f816a 0x1e6a049c79d0e5e 0x106c4a540b58582)) (q (w 0x187c30886951ab6 0x25a46ba85051a9e 0x23c04980b5070e 0x220c36286070c86) (w 0x4cc01f800b118e 0x4c3f3803f10a2 0xfe02f8003001e 0x35d40db83410d3d))) (q (q (w 0x1e7c0a4820d1a9e 0x1f1c3e688c11816 0x1b8c01f87c50f72 0x17c30386570c86) (w 0x12a01fc0130006 0x9dc06a800911ba 0x124c1d683cb1326 0x14c401f806904c6)) (q (w 0xe00780130006 0x1f7c01fc6090705 0x9e4187404b8a66 0x1c5461e858d034a) (w 0x8cc1f883511a7e 0x20a444186ef0e7a 0x1f0c39285290cae 0x18243ec804b0fc6)))) (q (q (q (w 0x1f3c009800301f6 0x6ec1a080868097 0x1f7c3e187ab07d2 0x12c00987e30fb2) (w 0x17e0018533007e 0xe1c29482c5036d 0xc304805e811f 0x1b8c6ba808e80bf)) (q (w 0x353c32b86270d42 0x1f1c605879f0c6a 0x16c02f87c50f72 0x4c299803f0096) (w 0xe00781ff0006 0x2dfa007c2cf0fad 0x333423c401389be 0x110c5258927068a))) (q (q (w 0x19c00184330972 0x1c940ce403f815e 0x129c20987e30606 0x13740a7803f0252) (w 0x2bc21988d6807f 0xf4134404b83be 0x235c44180a30d02 0xfc11b81df015e)) (q (w 0xc6c66c84ac807b 0x129c209826f069a 0x14cc001803d0302 0x6640af403d807e) (w 0x6fc1818269048e 0x220c34087df0fce 0x1422681c503be 0x10ac269403d807a))))) (q (q (q (q (w 0xc841bc403f89d2 0x12844be89b30a62 0xc01f843104da 0x2c140b4819e80b7) (w 0x12426a84ed0636 0x1dfa02fc26f094e 0x23e31a847f0d5e 0x19a049c8dd0b95)) (q (w 0xe0a01ec03d00b6 0x702051c5330c1a 0x206c040847f0aaa 0x1f7c3f38787057e) (w 0x75c4df816f0342 0x1f0c0338201048e 0x79406680af0fc6 0x1bec32b88290c0e))) (q (q (w 0xf400180a30062 0x206001860d09ba 0x1f0c3ef87f70fb1 0x195c37181c50f56) (w 0xc01e80810146 0x1f9c01281be807b 0x2d644186810103 0x1c94095403d807a)) (q (w 0x2bc235816081ab 0x37e148809281b7 0x6c28c801f18d9 0x189c06d87870006) (w 0xf40ef85310c6a 0xf668d80b500ce 0x36e0dc81b31ab1 0x96a07bc0f70f0d)))) (q (q (q (w 0x42c64640938126 0x91c046878681f7 0x8343f3807d018e 0x642046c03d0f0e) (w 0xa2c0b780e503f6 0x5040f8811b054e 0x1e1c03a820c8227 0x12b2046c03d011a)) (q (w 0x25d46468077009a 0x34fc39e4077800e 0x35a43348ae1052a 0x20a437d87250fc6) (w 0x1f0c32b80310fce 0x18343c3820d0fbe 0xc01e808d00ee 0x14c425181a880ef))) (q (q (w 0x1de03b8065011a 0x1f8c3f38b9d0fb1 0xc30687df0f56 0x195c414803d041a) (w 0xe9208bc08d00ee 0x47e0f280df174a 0xe941dc808f0a49 0x105408f825d00be)) (q (w 0xfc27684ad0816 0x14c410681410006 0x45c0468077191a 0x34e4057405f807a) (w 0x91c0b3898280ef 0x181c33a84a3189e 0x1e1c106800700be 0x45c0468531007a)))))) (q (q (q (q (q (w 0xf4106878700ea 0x1eac60f87d8807b 0x71412e405f8f86 0xc305803c811b) (w 0x23e3058002807b 0xc1e580a300d1 0x366c25940a3807a 0xc05d807d0822)) (q (w 0x2208bc1df007a 0x2ec087c10d021e 0x47e08b803d0006 0x47c088853303fd) (w 0x28e08b80a3007a 0x61c0268cb30551 0xc0c0018423095a 0x348c00684b305d2))) (q (q (w 0xddc0574111807a 0x348c00684b304de 0xb2c3ab4117807a 0x1d8c26b8381001e) (w 0x102418989d5022e 0x2bc0e282e90606 0x348c00684b304de 0x44401e83cb00d2)) (q (w 0x134183400f8146 0x323421184ad030e 0x9bc057860b001e 0xc00682e90966) (w 0xaaa007c03d1a46 0x5bc03281870966 0x7c415389d5056a 0x348c1748d230606)))) (q (q (q (w 0x81c3e14111807a 0x3e088800f0ed6 0xad41658bd10ead 0x44612f830313aa) (w 0x1c9415582d10321 0x45e148816f030e 0x45c13780650965 0x323417481f1054e)) (q (w 0x3e01e8d23001e 0x9dc20a824705e5 0x1bec0f2804b11ae 0x16e01e805b0062) (w 0x61c1b884231425 0x129455c82b106b2 0xb2c3ab806301a6 0x97418189d5056a))) (q (q (w 0x1c32f805b0fce 0xaca02dc03d0006 0x12cc20b8763088e 0x235c066803d015e) (w 0x45e00780a303ca 0x45c0028a0107ed 0x16c298803d03ca 0x280208bc0a3001e)) (q (w 0x9bc1308b390092 0x3c02d81170822 0x275202dc03d0146 0x38c05741178a42) (w 0xf4066805b118e 0x10a44c980de81c7 0x14c401e80e304c6 0x81c3b540df8146))))) (q (q (q (q (w 0x1f0c08b81870846 0x2adc26440e38606 0x83402f841d026e 0x1eac31a86b90d5e) (w 0x124c071805f8f86 0x38e01e82690a62 0x124a08bc3ed0a11 0x28c298803d010e)) (q (w 0x16c06f80e2810f 0x21a071c0a3001e 0x17c07184b30016 0x37c24987c30f56) (w 0x28c007853103ca 0x12fa005c05b007a 0xb2c3ab806301a6 0x944ea4063856a))) (q (q (w 0x1c088826100c6 0xc5a031c4110fce 0x12ca043c1fb170a 0x45c39e8d390ab2) (w 0x18c13782470f42 0x2c20880310df6 0x1f8c051800f00b6 0x1834001860b007a)) (q (w 0x2cc159400b8006 0x2bc0c980fb0dbe 0x2c11580f1021a 0x40c64e400f807a) (w 0xf469180af0e4a 0x338a02dc00b01e2 0x189c007805b00be 0x28c00580f10c6a)))) (q (q (q (w 0xfdc3f78008801f 0x28c298803d001e 0x2a007c00b03ca 0xac0c8405b9a36) (w 0xa9c0b780091a72 0x50401e811b03e2 0x96c00581070206 0x3c02d81450ed6)) (q (w 0xac1308af48057 0x2adc5d0405f807a 0x83407d81230f42 0x91c02f805b000e) (w 0x1ae441486fb0056 0x3c431a86570062 0x24a005c0a30016 0xf400582631326))) (q (q (w 0x183400780a30a62 0x802001c08f0006 0x1c9402c400b99d2 0x323427684ad012e) (w 0x14d40018c4114d6 0x30d2007c14100fa 0x1c9419b83d900de 0xf940b7818b0aa2)) (q (w 0x323429a80cd0006 0x8040f2807d001e 0xc62087b70016 0x2e042807d0a6a) (w 0x14421a849b1b2d 0x1edc18180d4801f 0x3e134800f0057 0x1c9400c8d4b0649)))))))) (q (q (q (q (q (q (q (w 0x2bc30787e3001e 0x2c13484dd0606 0x2ccc057400b8006 0xf629a8003001f) (w 0x36345ac405980fa 0x14d400187e7057e 0x1c03e86070cea 0x141008787041a)) (q (w 0x235a02cc00b00b2 0x2adc2bc405b886e 0x1cf403b805b0fbe 0x1f9c15f83250466) (w 0x1e1c18181e5038a 0x7c45a7852700fa 0x1eac3f18269191a 0x9bc00580590402))) (q (q (w 0xf60ef803c8017 0x35843db84a5184d 0x1e1c15f85ed1306 0x19d4307803d0fce) (w 0xf600582470c0e 0x1ef202cc0e50321 0x644e1405f8036 0x17c3db80670f0e)) (q (w 0xf40fe826700ee 0x2c123800303ca 0xf60fd82408033 0x181c34480190101) (w 0x5bc2608c8c80bf 0x5c44ec4063894e 0x14d43038675177a 0x2c123800300c6)))) (q (q (q (w 0x17c3c3820d0032 0x25404d805880c7 0x96406d826b03f6 0x504031816b0482) (w 0x64005800300be 0x18e09587b680b3 0x64400f89310931 0x36c57a81fb035e)) (q (w 0xa9c0b7824104b2 0x17c0a08007191a 0x16417e81e904ba 0x2e001800b0032) (w 0x280200cc1ed163d 0x79400180af061a 0x1f3a02cc1df0a6a 0x3a02fc7c30582))) (q (q (w 0x14d414b816f03ae 0x80406680030016 0xf940b7408183be 0x214469c8297015e) (w 0x14d4040860d13ce 0x2c00181df019a 0x1edc160877c8103 0x19e404080b4810b)) (q (w 0x7c11640818016 0xc14881fd05de 0x28f42f9408f83ca 0x2d3c32e805b0a4e) (w 0x21440f8872500ee 0x9a41008c8d1616 0x7140ef81e5011e 0x23e00580810c1a))))) (q (q (q (q (w 0x1d043a387b51121 0x22dc1e0843d0aa6 0x23a43db80dd082a 0x35f406084d709aa) (w 0x2564448d888127 0x1ddc3bd86bb0ef9 0x12404980950f02 0x65c0fe855900ca)) (q (w 0x22a4646876b02e2 0x1f9c10482a71ab2 0xc0c0b78147048e 0xbf412e84a704de) (w 0x204306808f040a 0x3da005c0030016 0x77c29a80031882 0x3a040c00b01e2))) (q (q (w 0x2c29a8003021a 0x5b436f400f83be 0x11fc3c387b30f9e 0x40c050876b08ee) (w 0xc18680af0132 0x20429a800b01e2 0x1eda047c00f03be 0x1ae4007808f0716)) (q (w 0x3c404086350c4e 0x832007c1df0016 0x3c40078081813e 0x30743db400f8016) (w 0x434057830d072a 0x2c0788003011f 0x1df2049c1df0a6a 0x31c1c987590026)))) (q (q (q (w 0x35ba009c7b70dbe 0x18f409388af1876 0x25633f80c70c76 0x2543c280850ef5) (w 0x40c30687b716fa 0xc1ca8019015e 0x77c29a800b01e2 0xba00cc093001e)) (q (w 0x2845be8477197a 0xc3405780990206 0x2c07880030c1a 0x24c00781df0a6a) (w 0x17c3f340198032 0x17e3db860d005f 0x6600780930032 0x279c428810300ed))) (q (q (w 0x2c00780190c1a 0x18e436280e6801f 0x1edc3c387e70cfe 0xed43c3401996fa) (w 0x2a03bc7570c0e 0xffc64640859a36 0x196c3e1409389ba 0x40c62785270f56)) (q (w 0x195c3718007038a 0xb7404981df0456 0x214646800b01f6 0xc0c095400f801e) (w 0x7c2d881e68127 0x25e26e810e812b 0x1e1c6708303049d 0x104a04cc00f0fce)))))) (q (q (q (q (q (w 0x59400a891b0226 0x41c1f982530732 0x2c646810b0206 0x323204fc085001e) (w 0x40c12940a387e6 0x183447f89e7023a 0x3c0058085013e 0xb6c28f80ec813f)) (q (w 0x64448d81af0a9e 0x34e400d801f002a 0x40c1f98253032e 0x2c0428141191a) (w 0x94a00ac00f0006 0xc5b7852f17ee 0x2a8c08180188037 0x137403280970012))) (q (q (w 0xc00a860d01e2 0x1ad448c40198016 0xd9c22783290d02 0x173418180a10012) (w 0x5bc0f482f704b6 0x3c404c821f014a 0x5400d860d040a 0x2c007809f0006)) (q (w 0x25412940198032 0x6200dc003000a 0x3c00a801b0146 0x32ac24a400b8016) (w 0x3e0ca82c91a8a 0x234458d84610a49 0x11bc024822f0c1e 0x26640d78bef137e)))) (q (q (q (w 0xc0c101816f0516 0x21c48d821f04ba 0xe341308af51ab2 0x654007853503be) (w 0x189200ac0030016 0x2144504854f0aa6 0xac405d801f056a 0x2bd400a8441179e)) (q (w 0xe3410f808704c2 0x65429a81df1ab2 0xc005800f0fc6 0x241988114801f) (w 0x5bc232845d0902 0xecc17a84290626 0xc9c06680690796 0x560f2819504c6))) (q (q (w 0x541bf845d0011 0x3c131838d03ca 0x22007c0030016 0x12140118c65072e) (w 0x25bc2a58d6b02de 0x77c06681e50a6a 0xc005800f032a 0x294145836c8033)) (q (w 0x65400c8d5904aa 0x3e001800b001e 0x79400a837f1601 0x3c13182f5071a) (w 0x2e001800b032a 0x218c35b882d0e89 0x146431386a10f0e 0x3e0ef86350f9e))))) (q (q (q (q (w 0x17fc0778d810a31 0x1c942a5803302c6 0xc4c1f2860b03da 0x2bc0eb8269051a) (w 0x291c066830902de 0x77c29a80030016 0x7940258066802b 0x3d40164019802a)) (q (w 0x301c3d9899108fe 0x3d44c8401b8f9e 0x6c0098023980e 0x5400c8b7d0f9e) (w 0x75c30583e50ed6 0x14d4184816f015e 0x334001800b03be 0x31c6908468802b))) (q (q (w 0x1643db83370f0e 0x65c1ca830d0aa2 0x77c29a8003000a 0x182c1f289e68033) (w 0x77c29a830902de 0x5400580cd0006 0x23a00ac019015e 0x5407881df0a6a)) (q (w 0x14d459940198006 0x2a8c00d402d83be 0xfcc3b58b7d0026 0x3c400c802d015e) (w 0xc00a860b0456 0x2a4c07240138016 0xfcc5fa80290156 0x5044f387a710a2)))) (q (q (q (w 0x5bc00a860b0026 0x77c06685350612 0x1812009c00b0006 0x13fc2a184531966) (w 0xf40b7842306b6 0x35446b806b0706 0x245c57789d10f6e 0x26c66c830309a6)) (q (w 0x9bc11b825d0c16 0xc00584a7089a 0xa9c12e40158026 0x661a780e102de) (w 0x11fc0f788870d61 0x167c1998a550c0a 0xcdc1ed821f045e 0xa2c07085690482))) (q (q (w 0xd2c26083030846 0xdbc211825c8037 0x1edc00d802d8a6a 0x4c001800b0032) (w 0x30345414019802a 0x1dec20e84c48037 0x2ee43e7401b8036 0x4640288b7d08fe)) (q (w 0x6403380030016 0x6600984a7002a 0x130422683a302dd 0x1664ec87868097) (w 0x4c001804b0059 0x1eda016c019002a 0x5c44a0847d0036 0x1dac5828b7d1ab2))))))) (q (q (q (q (q (q (w 0x91c66c89bf0c16 0xe0c03e834b046e 0xb400a80130016 0x5600a8019055e) (w 0x129c00a860b0015 0x104a00acd1b0026 0x384122891b0406 0x65c6ac8d39003e)) (q (w 0x130401e816e8033 0x6e30589e710a2 0xb600587251a4d 0x108c12f824700b1) (w 0x834303867502e2 0xdbc0168b591a76 0x54003801b0a6a 0xc00580130032))) (q (q (w 0xb61f98d3a8037 0x2c0098019002a 0x4c253801b0006 0x4c00c8015005a) (w 0x1eda009c0030016 0xd3c01540158126 0x66001800b01c2 0x15c0e1807b0259)) (q (w 0x244c39e401b83f6 0xcd405980910036 0x2b942fc85db08ee 0x29c421a83490b9a) (w 0x15a40c580e10fc6 0x3a00dc0030016 0x182c06681c317ea 0x3c0fd8014801f)))) (q (q (q (w 0xd5c1b880cd02de 0x6402d83a90036 0xe740fe83030636 0x7940098285015e) (w 0x38419b85690316 0xc00580cd02de 0x3c1aa8066801f 0x2c066816f01c2)) (q (w 0x29c41e4400f8006 0x170c3028931093a 0xc24070856904b2 0x97415384230b36) (w 0x156401380410092 0x9bc0fe80650c16 0x171c4f940158006 0xc2138473066a))) (q (q (w 0x2a3419a4019893a 0xf2400c85470692 0x225200cc00314e2 0x152430080ed0e8e) (w 0x1e1c1ab89a50066 0x91c5e388e9065e 0x5c400c80dd055e 0x2c140b482091ab2)) (q (w 0x9c00a81630636 0x1942ac80490082 0xa14005860b03fa 0x3c12e826f05fa) (w 0x194200ac0130006 0x65c00f8d5901c2 0x2c007825d002a 0x182c6748d1b0006))))) (q (q (q (q (w 0x12240a1400f8016 0x563db816306f6 0x1c943e7802302a9 0x2743db8b7d002a) (w 0x182c00480e9086e 0x129c0f28313077e 0x1dac177828d0606 0x2c007816b016e)) (q (w 0x198c03140158026 0x34e400f81e70bfe 0x5ac1778303002a 0x4c005800f0006) (w 0x660228420802b 0x19c18f85ff1849 0x2c00780150032 0xb5a00ac0130006))) (q (q (w 0x5464687a703e2 0x182c00781e90bba 0x2c304800b0026 0xd2c18e8b04801f) (w 0x124413d401380fa 0x2b46ac80130a6a 0x2c0ca818d0822 0x14e2009c00f0006)) (q (w 0x87c16a82b51a52 0x4c078818d1ab2 0x3c0ca800b02b2 0x2efc64840038006) (w 0x2e3c387d90fbe 0x3e1388b111735 0x1e1c00780ff0005 0xc431182e1041a)))) (q (q (q (w 0x4ea009c1c50006 0x1ffa00ac519035a 0x660098003004a 0x3c00585330601) (w 0x188c00c820d0f0e 0x4c32b80311052 0x20dc3ec400b8006 0x23432b887f044e)) (q (w 0x1f8c3c388150606 0x714137400f8006 0xc3058b3a8027 0x84412380128033) (w 0x31c0a980190546 0x195c43f8787041a 0x270400180310c46 0x16ea005c00b001e))) (q (q (w 0x3242ea866504a2 0x30b2000c8e10002 0x15e40be83b10c22 0x195c43f82170aea) (w 0x18d43138014801f 0x1f642b880030027 0xae414e40158f0e 0x1a7428c40198492)) (q (w 0x155c6ab81d10392 0x195c41487df0a52 0xc4311817b0032 0x74430f8c568033) (w 0x2d1404580c30356 0xc437d85190ef2 0x195c414817b0a76 0x168400c82ed0fba)))))) (q (q (q (q (q (w 0x543c380030fb2 0x187c2af40158016 0x85400883610356 0x52008c31903aa) (w 0x1de200ac00b0c12 0xc431182a10646 0x660bd820d018e 0x6e00a87870006)) (q (w 0x6c00fc15300e1 0x30e4005c0150016 0x8fa00ac6350c4e 0x8e001801b9666) (w 0x317c012c0390429 0xc30385190cc2 0x85c14d85be804f 0x245c29381c5082a))) (q (q (w 0x181c3308a03189a 0x1d5a015c0310df6 0x2cc001802b0262 0xc3c124864a8057) (w 0x1f9c3418ac71b12 0x884111802b0f86 0x1bec09d802501e2 0x30c31386890cc2)) (q (w 0x18d430380310172 0x15c429b80030a32 0x9c00a860902a2 0xae0bb8002804b) (w 0x227c004803718a1 0x172423f848f108e 0x2e43ab85370a0a 0xeac48b8433014e)))) (q (q (q (w 0x1d5c05985a10262 0x7341a1402d8172 0xf4c1e78d7506ba 0xb2019cab70f86) (w 0xc15f81a70442 0x220c384863510de 0x1a8429b87e70066 0x146406180bf1506)) (q (w 0x18d4313813b01e2 0xde4708216805b 0x2a0c3db86090059 0xac3d586350c4e) (w 0x542016c025002a 0xb401285350046 0x56200ac787002a 0x2d32011c2d3031e))) (q (q (w 0x1eac012c6071996 0x543f18003044e 0x63c0f1816e805b 0xab4159826f0626) (w 0x190c4cb89c48073 0x106304802c807b 0xd4007820f0021 0x181c33080890a52)) (q (w 0x19340c280368023 0x16f201bc223158a 0x1a442e9848f02e6 0x1f9c1f085050c96) (w 0x1bec31a886f0f9e 0x88c01c82470062 0x9405980f10442 0x15c429b8b4d19c6))))) (q (q (q (q (w 0x13cc01940458006 0x1722024cab70f86 0x1f9c64d87570596 0x2ee423f80ea8097) (w 0x2c410584d9056a 0x1541fc810903c2 0x4c40b783330b32 0xd8c004804b08b2)) (q (w 0x1f9c39e85050092 0x25bc29b85a10f9e 0x18d443786a10c4e 0x2cc44187090d12) (w 0x181c5a68ce30112 0xc01282250442 0x14d42be89f108be 0xb1c01b4049808a))) (q (q (w 0x1edc65b81cb018a 0x19843e787e70fbe 0x22401280490c0e 0xa4c0228b4d19c6) (w 0xb429b80410b42 0xb43068003002a 0x174c56740258f56 0x25dc64d40378baa)) (q (w 0xc4c01b85fd02de 0x141468b83c5056a 0xf8405980f110de 0x4cc5a68ce30c6a) (w 0x14cc00187e708aa 0x543d5860d0f9e 0xde0128041005a 0x1f5c4c282210021)))) (q (q (q (w 0x181c6718b4d0fba 0x4141a080008023 0xd4007820f0632 0x261429482210446) (w 0x22400887d90fbe 0x16841498b4d19c6 0xc437d86070d12 0x5401b87ab0006)) (q (w 0x60208025005a 0x3e001860902ed 0xc3038c5f0079 0x9600a86090023) (w 0xc00684b30615 0xd60068257005b 0xde00182e30011 0x12cc0048aa30071))) (q (q (w 0x1cf428c805d0166 0xe630380031a32 0xab4159810d088d 0x123425981e30012) (w 0x1edc017800d08ae 0x183431a86270072 0x34c3f9402f9a46 0xad416583f50eae)) (q (w 0x1f9c028847f103a 0x14d40298a650aa6 0xd402f4039805e 0x14d44948039006b) (w 0xac0128015005e 0x28c406b402f8002 0x14cc53e803712aa 0xc22b8230806f))))))))) (q (q (q (q (q (q (q (w 0x17c53e8d230966 0x291401b86350c4e 0x4012802f0a66 0x209a01bc02b002a) (w 0x240308bef056a 0x1f3a01cc2e3001a 0x35c30687e70266 0xbc01580030072)) (q (w 0xbe00a8001004a 0xdc0178d230069 0x9400080150056 0x5630587ce8003) (w 0x93420f8b631485 0xec0b881790202 0x31c09f8d15042a 0x198431a86af0c4e))) (q (q (w 0x83401886fb0c0e 0x270411381450976 0x169a012c0030002 0x153c32c855303b2) (w 0x5c40bc83370c3a 0x345410a80fd08d2 0x301409f841d18aa 0x198431a8627018e)) (q (w 0x83444186ef0c0e 0x270411380250c16 0x15c400180010f0e 0x272c1f18338804b) (w 0x315423483890906 0x1f9c3d5841d1836 0x1ae431387c30fc6 0xb0c192402f8c6a)))) (q (q (q (w 0x5bc527823a806b 0xcdc66c826f0afe 0xa0c23484c103e2 0x12b427684150816) (w 0x5043b5810b0c1e 0xc1068787018e 0xde0008145004a 0x1f0411382bf0069)) (q (w 0x19d410680030f7e 0xdc01740358c0e 0x8343c380c7004a 0xd8c22640258002) (w 0x279c0858d15038a 0x944e082270c16 0x113201bc0030002 0x8742058a01009e))) (q (q (w 0x42c30784ad09da 0x1c00180370ed6 0x960008145004a 0xbc00081530029) (w 0x8343c380c7004a 0x19e400040158002 0x1daa00ac015004b 0x20400040378216)) (q (w 0x5600a800b01e2 0x71420c80230c1d 0x279c3e482271a2a 0x984137402382a6) (w 0x112c29a857f0876 0xcdc1ef85250a92 0x1c0a083d3079e 0x18d435087ab0702))))) (q (q (q (q (w 0x1dac25684ed0816 0x40a280370046 0x562011c003002a 0x5c4307803985aa) (w 0x1e9c3e48227042a 0x182c0a986070cc2 0xee0018001002a 0x238a01ecc8d0001)) (q (w 0x13244a682b50906 0x4dc06281710562 0x31540de82150166 0x1f9c62f802f083a) (w 0x1ae431387c30fc6 0x198444187090c6a 0xec017c20d0c0e 0x400a80030046))) (q (q (w 0x8e00086790f56 0x42c257838101e5 0x1c0a689e715fe 0xf3c4d3403b841a) (w 0xf7c211800912ee 0x1144318812f0086 0x8a421d83810896 0x42c25684ed01e6)) (q (w 0xec31a86a1007a 0x5400080070282 0x3b201dc0030046 0x11fc16a8039002e) (w 0x307c38f81dd0166 0x2bfc3d38c050292 0x18d43578141029a 0x182c0174017841a)))) (q (q (q (w 0x54011803b002e 0xbe3d580030002 0xdf41ef806f002d 0x197419e803b0be6) (w 0x54011802f003e 0x56000820d0006 0x5e085823514f1 0xc44216804d02b5)) (q (w 0x340a08a3f066a 0x7e3d389e710a2 0x14d400f8a470c1d 0x5400b839b0722) (w 0x5e00089e710a2 0x2c0bf8d310059 0x279c08580170a66 0x20c200bc0150002))) (q (q (w 0x874198800906a6 0x102c1cd85350676 0xf430584ad09da 0x3400080070006) (w 0xb200bc017002a 0xf4085800b1a46 0x5400b853302fe 0x18142b4816e802f)) (q (w 0x91c1348bf503e2 0x149c2dc85bf0ba2 0xc437d84c1003a 0x83420e8469066e) (w 0x14d4030823a803f 0xcdc4f480f1003e 0x31c4d6846908fe 0x279c42880150f0e)))))) (q (q (q (q (q (w 0x1abc602841d0f4e 0x410680030c6a 0xbc46c9401f802e 0x5400f8d3105aa) (w 0x7e30780010f4e 0x30d401a806105bd 0x345420083dc8047 0x91c13781c50afe)) (q (w 0xc437d85270b7e 0x27a4078801d0a6a 0x8c20e8469066e 0x8343c380c70006) (w 0x400a860b002e 0xbc200ec01f007a 0x1d2415380091906 0xb7c0a584bd00ba))) (q (q (w 0x26da011cd23186a 0x100c44081910432 0x1bc56480b308fe 0xcdc1a3846908c6) (w 0x18d435780150282 0xb6000820d083a 0x5bc2df82471099 0x63c0b7402f8a4e)) (q (w 0x1794016802f0aa2 0x182c25e82a703e2 0x107401886fb1a46 0x7c01e801d0046) (w 0x41068015002e 0x74691803d07e6 0x7c40974023802a 0x2b242f185e508b6)))) (q (q (q (w 0x182c0a08347005a 0xe9a016c001002a 0xbe418832f07f6 0x1f0c01783f30059) (w 0x182c00b80230a6a 0x54691801f007a 0x33a4000401d803a 0x1e1c03a800a803f)) (q (w 0x2e000820d003a 0x40c13781c501fd 0x23d400487e30966 0x8e0018d230a66) (w 0x2e82016c6150a49 0x11fc60d813715f6 0x100c0378337005a 0x83431a86b90282))) (q (q (w 0x86c19b806e805f 0x2404683864f07be 0x348c3e18023005e 0x7c305803d0016) (w 0x834001801d002a 0x601280170002 0x14bc21c846b01b1 0x3c403c400b8042)) (q (w 0x409e813b0166 0x89c2a6401593ba 0x22a200bc7e30e8e 0x7d413c88cf00e6) (w 0x1c1428b863f038a 0x89c29b8001027a 0xaf43bb401d8006 0x744e6401f8e8a))))) (q (q (q (q (w 0x2c3a38003002e 0x17ac30487a70002 0x5e3d38016803b 0xcc40b785651345) (w 0x14bc22a89b30bbe 0x8c20a888e8047 0x743a087b5002e 0x1d1c3db80030f4e)) (q (w 0x21ca00bc0010016 0x35e200ec003169a 0x13b4258893915aa 0x50464681910216) (w 0x96000819b0a5e 0x182c012860d0039 0x40058747002e 0x5e3d3802a8017))) (q (q (w 0x1e1c036817b0fb1 0x2e4009874c805f 0xc01787870006 0x18243a040138ae2) (w 0x2c3d380170026 0xbe6b08786802f 0x2d32009c00b0025 0x4c00f802f805e)) (q (w 0x1c5c30680bc8027 0x1d54610833d0db2 0x269c3a3860b0e82 0x4c003820d0f0e) (w 0x2e001800b002e 0xa3c0548b4b02dd 0xecc21f84b7031e 0x22c41d683d10ec6)))) (q (q (q (w 0x4e00082630a5e 0x5e00587a70029 0x1d4200fc0150015 0x714001814b01fe) (w 0x7c646800106ca 0x2e00580170c1a 0x5e03f802f0f55 0x4200fc7a7002a)) (q (w 0x7c00b80070c1a 0x1e44bd830a800f 0x4600082630006 0xdc3a78ab50e91) (w 0x338c106814b028a 0x44078800100d2 0x1e0058017000e 0x2baa005c52f02fd))) (q (q (w 0xc0fe823b1326 0x4600083cb00d2 0x2d6c0f481b502dd 0x141a98c4f100e) (w 0x1a403b40058022 0x4600080070796 0x342768a9b0011 0xd1c56440178002)) (q (w 0x18340e98525005a 0x5040128061002e 0x100c3c38c8d041a 0x1e9c30587410322) (w 0x400383cb00d2 0x5ec6a440178022 0x83400180171842 0x1e9c30587410f0e))))))) (q (q (q (q (q (q (w 0x1c1e580690022 0xc840fe40078002 0x14bc2188b0d0042 0x1ff433d40118002) (w 0x5e5f887d31506 0x298a00fc9210f05 0x1b429681f3056e 0x2a0c6af861712be)) (q (w 0x1e941388017018e 0x12c200bc0030002 0xc84004402589e2 0x24d42188047005b) (w 0x7a017c001000e 0x183c017800302a2 0x31c5a687a8803f 0xcdc3588466805f))) (q (q (w 0xafc24386131a8e 0x14bc304802f018e 0x1edc0638a850002 0x29ea017c01f0022) (w 0xb9c19a40358742 0x2401180290856 0xf7c1f58729006a 0x1df43c2877719ae)) (q (w 0xfbc50187b7005e 0x4297801102ba 0x8e00f8609000e 0x15b42d9821f1031) (w 0x173425a85e902d6 0x3c40e2822b1362 0x330c2fa81c71012 0x3444be85fb162a)))) (q (q (q (w 0x421881750012 0xc1e18609000e 0x8e00f802300ce 0x29dc2c2822b0b99) (w 0x23b42d68a5d0856 0xbe4004898107fa 0x7c011839b001a 0x23141e6401f8002)) (q (w 0x25dc15a82cd02de 0xf9c24580090952 0x7e0038001003e 0x72011c0270f0d) (w 0x257c3d4401d818e 0xafc2a640279146 0xc6a013c227004e 0x12dc0b5816906ca))) (q (q (w 0x32c067844904fe 0xc44e82d50072 0x4c0008263000e 0x1824009c0230c1e) (w 0x21c41e987aa8047 0x2d740b882a30ce2 0xe040b782470aca 0x11c453d85df0b9e)) (q (w 0x2cc11d8009066e 0xc21c802108d6 0x86000852f08aa 0x843db80c71981) (w 0x863c380230026 0x6c5228a7d0009 0xc29784550042 0x16009801f0002))))) (q (q (q (q (w 0x1f640bd812510b1 0x188c05f82210446 0xc428c81a713aa 0x400187e7057e) (w 0x8c00287870027 0x182c002c00103fe 0xc01380168037 0x6c00e4017818e)) (q (w 0x1edc306800b0f0e 0x2e00280010022 0xb2008c42b1379 0x240c2528431039e) (w 0x5a00ec0070002 0x2200bc7870c1a 0xbe400888811886 0x1edc00b839b001a))) (q (q (w 0x15c4000800b003a 0xb82005c01b000a 0x2c0cd80030c1a 0x5400d80050002) (w 0x1a005cce9000b 0x1ce40d8400d89fa 0x78c00682f5055a 0x4131836503d6)) (q (w 0x182c005400d800e 0x24043f58d688023 0xf7c20288070eba 0xcd4318837506d6) (w 0x102c01f89450736 0xc276810b004a 0x18343c3820d0282 0x3234003800d0016)))) (q (q (q (w 0xb0a00bc001000a 0x188c4f4832501e2 0x1f4c15f8031044e 0xc10680c70fae) (w 0x183400880170336 0x323400687870016 0xc00c80050002 0x14646800d0f0e)) (q (w 0x1e1c0008082800b 0x2fc43880328017 0x117c3d586570186 0x14dc31a86270a32) (w 0x1cf2005c0050016 0x220c34087e711ee 0x258c21a800900c2 0xd3c24f82eb144e))) (q (q (w 0x1c001800b00a2 0x5440158001001e 0x1e1c00780130f0e 0x266748007802a) (w 0xf3c3ae400b8c16 0x18c41ef8881080a 0x195c6ca887108fe 0x102c20a842b0702)) (q (w 0x50410684ed095a 0x240008007191a 0xadc0bc88e0801b 0x84c10a88e70576) (w 0x3e43f1822716d6 0x220c32b887f0d02 0x14001860d13d2 0x8343c380c70016)))))) (q (q (w 0x2daa002c009000e 0x143e087bf057e 0x1a044f480f10586 0x3401886231106) (w 0x1e1c10680c70016 0xc00480070c1a 0xc00081fe8007 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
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
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h32 h55 h59 h61 h62 h71 h79 h95 h96 h97 h123 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3980 u62 62) u79 79) u126 126)
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have good : Claims4 f s2563650 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1109 82),Z2045,(R u128 Z3115 128)⟩,⟨(R u71 Z388 71),(R u82 Z1319 82),Z2224,Z3614⟩,⟨Z643,(R (R Z1499 u95 95) u125 125),(R u63 Z2385 63),Z3847⟩,⟨(R Z938 u17 17),Z1852,(R (R Z2747 u119 119) u125 125),Z4045⟩⟩,⟨⟨(R u65 Z128 65),(R u32 Z1184 32),(R Z2086 u33 33),Z3328⟩,⟨(R u65 Z450 65),(R (R Z1366 u31 31) u59 59),Z2254,Z3686⟩,⟨Z707,(R u32 Z1620 32),(R u128 Z2475 128),Z3886⟩,⟨Z970,Z1898,Z2859,Z4108⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z1227,(R u34 Z2122 34),Z3465⟩,⟨(R u15 Z525 15),Z1403,Z2285,Z3749⟩,⟨Z777,Z1765,Z2623,Z3923⟩,⟨(R u82 Z1012 82),(R u98 Z1942 98),Z2946,Z4131⟩⟩,⟨⟨(R u71 Z333 71),Z1273,Z2185,Z3543⟩,⟨Z593,Z1452,Z2342,Z3803⟩,⟨Z821,(R u34 Z1802 34),Z2678,Z3955⟩,⟨Z1057,Z2013,Z3007,Z4163⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u82 Z1120 82),Z2055,(R u128 (R u127 Z3295 127) 128)⟩,⟨(R u1 Z417 1),(R u82 Z1328 82),Z2230,Z3619⟩,⟨Z653,(R u32 Z1503 32),(R u63 Z2394 63),Z3858⟩,⟨Z949,Z1867,Z2753,Z4053⟩⟩,⟨⟨Z172,Z1192,Z2094,Z3339⟩,⟨Z488,(R Z1388 u95 95),Z2258,Z3706⟩,⟨Z717,(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2499,Z3901⟩,⟨(R u18 Z981 18),(R Z1904 u97 97),(R (R Z2883 u55 55) u64 64),Z4112⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z1239,(R u34 Z2134 34),Z3491⟩,⟨Z536,(R u32 Z1412 32),(R Z2302 u61 61),Z3762⟩,⟨(R u15 Z782 15),Z1780,(R (R Z2641 u119 119) u123 123),Z3930⟩,⟨Z1027,Z1955,(R (R Z2959 u123 123) u125 125),Z4137⟩⟩,⟨⟨(R (R u71 Z347 71) u79 79),(R Z1282 u81 81),(R Z2196 u59 59),Z3561⟩,⟨Z614,(R (R Z1469 u31 31) u61 61),Z2356,Z3816⟩,⟨(R u82 Z906 82),(R u34 Z1814 34),Z2682,Z3959⟩,⟨Z1065,Z2019,(R (R Z3017 u114 114) u126 126),Z1065⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1151 u31 31) u55 55),Z2062,Z3317⟩,⟨(R u65 Z434 65),Z1337,Z2236,Z3635⟩,⟨(R Z665 u79 79),Z1532,(R u63 (R u15 Z2402 15) 63),Z3868⟩,⟨Z953,Z1880,(R (R Z2779 u50 50) u62 62),Z4059⟩⟩,⟨⟨Z187,(R u32 Z1200 32),Z2102,Z3397⟩,⟨(R Z510 u66 66),(R (R Z1392 u95 95) u123 123),Z2267,Z3724⟩,⟨Z721,(R u98 Z1736 98),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3909⟩,⟨(R u82 Z998 82),(R u34 Z1911 34),(R u128 Z2903 128),Z4119⟩⟩,⟨⟨(R Z272 u2 2),(R Z1256 u17 17),(R u98 Z2152 98),Z3498⟩,⟨Z547,Z1428,(R Z2324 u111 111),Z3771⟩,⟨(R u15 Z786 15),Z1790,(R (R Z2646 u119 119) u123 123),Z3936⟩,⟨Z1039,(R (R Z1983 u7 7) u55 55),Z2965,Z4153⟩⟩,⟨⟨Z353,Z1288,Z2211,Z3577⟩,⟨Z618,Z1478,Z2364,Z3829⟩,⟨Z917,(R u98 Z1829 98),Z2700,Z4032⟩,⟨(R Z1074 u81 81),Z2031,(R (R Z3092 u59 59) u64 64),(R Z1074 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u71 Z1161 71),Z2067,Z3323⟩,⟨(R u65 Z443 65),Z1349,Z2247,Z3661⟩,⟨Z680,(R (R Z1550 u96 96) u126 126),(R Z2458 u64 64),Z3882⟩,⟨Z963,Z1887,Z2795,(R (R Z4064 u62 62) u126 126)⟩⟩,⟨⟨(R u1 Z199 1),Z1212,(R Z2112 u97 97),Z3460⟩,⟨(R u15 Z518 15),Z1398,Z2275,Z3739⟩,⟨(R (R u15 Z747 15) u31 31),Z1751,(R (R Z2615 u55 55) u59 59),Z3915⟩,⟨(R u82 Z1008 82),(R u98 Z1932 98),(R (R Z2933 u59 59) u61 61),Z4124⟩⟩,⟨⟨(R Z296 u66 66),Z1265,(R u98 Z2161 98),Z3524⟩,⟨(R Z559 u79 79),Z1440,Z2329,Z3789⟩,⟨(R u32 Z796 32),(R Z1795 u97 97),Z2664,Z3944⟩,⟨(R Z1048 u17 17),(R u71 Z1991 71),(R (R Z2991 u50 50) u62 62),(R (R Z4157 u62 62) u126 126)⟩⟩,⟨⟨(R u71 Z383 71),(R u18 Z1299 18),(R Z2220 u123 123),Z3591⟩,⟨(R u15 Z631 15),(R (R Z1495 u95 95) u125 125),(R Z2378 u126 126),Z3835⟩,⟨Z934,(R u98 Z1839 98),(R (R Z2726 u55 55) u61 61),Z4039⟩,⟨(R u18 Z1087 18),Z2041,(R u128 Z3109 128),(R u18 Z1087 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1113 82),Z2046,Z3117⟩,⟨Z392,(R u82 Z1322 82),Z2226,Z3616⟩,⟨Z650,Z1500,(R u63 Z2388 63),Z3848⟩,⟨(R Z940 u17 17),Z1854,(R (R Z2748 u119 119) u125 125),Z4046⟩⟩,⟨⟨(R u65 Z129 65),(R u32 Z1187 32),(R Z2088 u33 33),Z3333⟩,⟨(R u65 Z452 65),(R (R Z1367 u31 31) u59 59),Z2255,Z3688⟩,⟨Z713,(R u32 Z1623 32),(R u128 Z2477 128),Z3895⟩,⟨(R u18 Z971 18),(R Z1900 u97 97),Z2878,Z4109⟩⟩,⟨⟨(R u65 Z227 65),(R Z1230 u96 96),(R u34 Z2125 34),Z3467⟩,⟨(R u15 Z529 15),Z1404,(R Z2297 u61 61),Z3756⟩,⟨(R u15 Z778 15),(R Z1770 u33 33),Z2624,Z3924⟩,⟨Z1021,(R u98 Z1943 98),Z2947,(R (R Z4132 u62 62) u126 126)⟩⟩,⟨⟨(R u71 Z336 71),Z1274,(R Z2191 u59 59),Z3546⟩,⟨Z607,Z1453,Z2344,Z3806⟩,⟨(R (R Z827 u79 79) u96 96),(R u34 Z1810 34),Z2679,Z3956⟩,⟨Z1058,Z2014,(R (R Z3012 u114 114) u126 126),(R (R Z4164 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨Z88,Z1126,Z2056,(R u128 (R u127 Z3296 127) 128)⟩,⟨(R u1 Z420 1),(R u82 Z1329 82),Z2231,Z3620⟩,⟨Z654,(R u32 Z1512 32),(R u63 Z2396 63),Z3860⟩,⟨Z950,Z1868,Z2756,Z4054⟩⟩,⟨⟨Z175,(R u32 Z1196 32),Z2096,Z3341⟩,⟨Z497,(R (R Z1389 u95 95) u123 123),Z2259,Z3716⟩,⟨Z718,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3902⟩,⟨(R u18 Z983 18),Z1905,(R (R Z2884 u55 55) u64 64),(R (R Z4113 u62 62) u126 126)⟩⟩,⟨⟨(R u65 Z237 65),Z1248,(R u98 Z2145 98),Z3493⟩,⟨Z541,(R u32 Z1413 32),Z2307,Z3763⟩,⟨(R u32 (R u15 Z783 15) 32),Z1781,(R (R Z2642 u119 119) u123 123),Z3931⟩,⟨Z1032,Z1958,(R (R Z2960 u123 123) u125 125),Z4138⟩⟩,⟨⟨(R (R u71 Z348 71) u79 79),(R Z1285 u81 81),Z2198,Z3572⟩,⟨Z615,(R (R Z1470 u31 31) u61 61),Z2357,Z3817⟩,⟨(R u82 Z907 82),(R u98 Z1826 98),(R Z2696 u114 114),(R (R Z3960 u62 62) u126 126)⟩,⟨Z1069,Z2020,Z3071,Z1069⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z1153 u7 7) u31 31) u55 55),Z2063,Z3318⟩,⟨(R u65 Z437 65),Z1341,Z2240,Z3639⟩,⟨(R Z666 u79 79),Z1534,Z2435,Z3875⟩,⟨Z960,Z1881,Z2782,Z4060⟩⟩,⟨⟨(R Z190 u66 66),(R u32 Z1202 32),Z2103,Z3399⟩,⟨Z512,(R (R Z1393 u95 95) u123 123),Z2268,Z3726⟩,⟨Z722,(R u98 Z1739 98),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3912⟩,⟨(R u82 Z999 82),(R u34 Z1916 34),(R Z2908 u119 119),Z4120⟩⟩,⟨⟨Z275,(R Z1260 u17 17),(R u98 Z2154 98),Z3500⟩,⟨Z548,Z1429,(R (R Z2325 u111 111) u125 125),Z3773⟩,⟨(R u32 (R u15 Z787 15) 32),Z1791,Z2647,Z3937⟩,⟨Z1043,(R (R Z1984 u7 7) u55 55),Z2968,Z4154⟩⟩,⟨⟨(R Z377 u7 7),(R u18 Z1290 18),(R (R Z2217 u111 111) u123 123),Z3578⟩,⟨(R u15 Z621 15),Z1479,Z2368,Z3830⟩,⟨Z922,(R u98 Z1836 98),(R (R Z2721 u55 55) u61 61),(R (R Z4033 u62 62) u126 126)⟩,⟨(R u18 Z1077 18),Z2034,(R (R Z3093 u59 59) u64 64),(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u71 Z1167 71),Z2070,Z3324⟩,⟨(R u65 Z446 65),Z1355,Z2250,Z3668⟩,⟨Z703,(R (R Z1552 u96 96) u126 126),(R Z2459 u64 64),Z3883⟩,⟨(R Z964 u81 81),Z1892,(R (R Z2801 u114 114) u126 126),Z4103⟩⟩,⟨⟨(R u1 Z211 1),Z1214,(R Z2114 u97 97),Z3462⟩,⟨(R u15 Z519 15),(R u32 Z1399 32),Z2276,Z3741⟩,⟨(R (R u15 (R Z748 u7 7) 15) u31 31),Z1754,(R (R Z2616 u55 55) u59 59),Z3916⟩,⟨(R u82 Z1009 82),(R u98 Z1936 98),(R (R Z2934 u59 59) u61 61),Z4127⟩⟩,⟨⟨(R u71 Z329 71),Z1267,(R u98 Z2163 98),Z3536⟩,⟨(R Z560 u79 79),(R Z1442 u96 96),Z2330,Z3794⟩,⟨Z814,(R Z1796 u97 97),(R Z2670 u50 50),Z3945⟩,⟨Z1051,(R u71 Z1997 71),Z2994,Z4158⟩⟩,⟨⟨(R u71 Z384 71),(R u18 Z1303 18),(R (R Z2221 u111 111) u123 123),Z3596⟩,⟨(R u15 Z632 15),(R (R Z1496 u95 95) u125 125),(R Z2379 u126 126),Z3837⟩,⟨Z935,(R u98 Z1840 98),Z2733,Z4040⟩,⟨(R u18 Z1094 18),Z2042,(R u128 Z3110 128),(R u18 Z1094 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1115 82),Z2052,(R Z3121 u123 123)⟩,⟨Z405,(R u82 Z1323 82),Z2228,Z3617⟩,⟨Z651,(R u32 Z1501 32),(R u63 Z2390 63),Z3849⟩,⟨(R Z941 u17 17),Z1855,(R (R Z2750 u119 119) u125 125),Z4048⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1190 32),Z2091,Z3335⟩,⟨Z455,Z1370,Z2256,Z3696⟩,⟨Z715,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R Z2483 u111 111),Z3896⟩,⟨(R u18 Z972 18),(R Z1901 u97 97),(R (R Z2880 u55 55) u64 64),Z4110⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z1234 u96 96),(R u34 Z2128 34),Z3488⟩,⟨(R u15 Z530 15),(R u32 Z1406 32),(R Z2299 u61 61),Z3758⟩,⟨(R u32 (R u15 Z780 15) 32),Z1777,Z2630,Z3928⟩,⟨Z1023,(R u98 Z1948 98),Z2948,Z4135⟩⟩,⟨⟨(R u71 Z342 71),Z1277,(R Z2193 u59 59),Z3559⟩,⟨Z612,Z1455,(R Z2354 u62 62),Z3810⟩,⟨(R (R Z828 u79 79) u96 96),(R u34 Z1811 34),Z2680,Z3957⟩,⟨Z1063,Z2016,(R (R Z3013 u114 114) u126 126),(R (R Z4166 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1129,Z2060,(R u128 (R u127 Z3298 127) 128)⟩,⟨(R u1 Z421 1),(R u82 Z1331 82),Z2233,Z3632⟩,⟨Z663,(R u32 Z1514 32),(R u63 (R u15 Z2398 15) 63),Z3861⟩,⟨Z951,Z1872,Z2757,Z4055⟩⟩,⟨⟨Z184,(R u32 Z1197 32),Z2097,Z3352⟩,⟨Z498,(R (R Z1390 u95 95) u123 123),Z2262,Z3719⟩,⟨Z719,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3906⟩,⟨(R u18 Z985 18),(R u34 Z1906 34),(R u128 Z2899 128),Z4114⟩⟩,⟨⟨(R u65 Z238 65),Z1251,(R u98 Z2148 98),Z3495⟩,⟨Z542,Z1423,Z2320,Z3764⟩,⟨(R u15 Z784 15),Z1782,(R Z2644 u123 123),Z3934⟩,⟨Z1037,(R Z1979 u55 55),(R (R Z2961 u123 123) u125 125),Z4139⟩⟩,⟨⟨(R (R u71 Z350 71) u79 79),(R Z1286 u81 81),Z2200,Z3574⟩,⟨Z616,(R (R Z1471 u31 31) u61 61),Z2359,Z3823⟩,⟨(R u82 Z910 82),(R u98 Z1827 98),(R Z2697 u114 114),Z4025⟩,⟨(R Z1070 u81 81),Z2021,Z3085,(R Z1070 u81 81)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z1154 u7 7) u31 31) u55 55),Z2064,Z3319⟩,⟨(R u65 Z440 65),Z1343,Z2241,Z3641⟩,⟨(R Z670 u79 79),(R (R Z1548 u96 96) u126 126),Z2446,Z3880⟩,⟨Z961,Z1882,Z2783,Z4061⟩⟩,⟨⟨(R Z191 u66 66),Z1205,Z2106,Z3424⟩,⟨(R u15 Z513 15),Z1394,Z2269,Z3733⟩,⟨Z723,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3913⟩,⟨(R u82 Z1000 82),(R u34 Z1917 34),Z2912,Z4122⟩⟩,⟨⟨Z283,Z1262,(R u98 Z2157 98),Z3505⟩,⟨Z554,Z1430,(R (R Z2326 u111 111) u125 125),Z3774⟩,⟨(R u32 Z791 32),Z1792,Z2652,Z3938⟩,⟨(R Z1044 u17 17),Z1985,Z2969,Z4155⟩⟩,⟨⟨(R Z378 u7 7),(R u18 Z1293 18),(R Z2218 u111 111),Z3579⟩,⟨(R u15 Z622 15),Z1481,Z2370,Z3831⟩,⟨Z924,(R u98 Z1837 98),(R (R Z2722 u55 55) u61 61),Z4034⟩,⟨(R u18 Z1081 18),Z2039,(R (R Z3094 u59 59) u64 64),(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z1177 u95 95) u119 119),Z2076,Z3325⟩,⟨(R u65 Z447 65),(R (R Z1363 u31 31) u59 59),Z2252,Z3680⟩,⟨Z704,(R u32 Z1617 32),(R Z2460 u64 64),Z3884⟩,⟨(R Z966 u81 81),Z1893,(R (R Z2804 u114 114) u126 126),Z4104⟩⟩,⟨⟨(R u1 Z212 1),Z1215,(R Z2115 u97 97),Z3463⟩,⟨Z522,(R u32 Z1400 32),Z2281,Z3742⟩,⟨(R (R u15 (R Z749 u7 7) 15) u31 31),Z1763,(R (R Z2619 u55 55) u59 59),(R (R Z3917 u62 62) u126 126)⟩,⟨(R u82 Z1010 82),(R u98 Z1937 98),(R (R Z2935 u59 59) u61 61),Z4128⟩⟩,⟨⟨(R u71 Z330 71),Z1268,Z2166,Z3540⟩,⟨(R Z564 u79 79),(R Z1446 u96 96),Z2331,Z3800⟩,⟨Z816,(R u34 Z1800 34),(R Z2671 u50 50),Z3951⟩,⟨Z1052,(R (R Z2005 u111 111) u119 119),Z2995,Z4160⟩⟩,⟨⟨(R u71 Z385 71),(R u18 Z1306 18),(R (R Z2222 u111 111) u123 123),Z3602⟩,⟨(R u15 Z633 15),(R (R Z1497 u95 95) u125 125),(R Z2380 u126 126),Z3840⟩,⟨Z936,(R u98 Z1841 98),Z2736,Z4041⟩,⟨(R u82 Z1103 82),Z2043,Z3113,(R u82 Z1103 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u82 Z1119 82),Z2053,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z406,(R u82 Z1325 82),Z2229,Z3618⟩,⟨Z652,(R u32 Z1502 32),(R u63 (R u15 Z2392 15) 63),Z3854⟩,⟨Z948,Z1866,(R (R Z2752 u119 119) u125 125),(R (R Z4049 u62 62) u126 126)⟩⟩,⟨⟨(R Z165 u2 2),(R u32 Z1191 32),Z2093,Z3337⟩,⟨Z486,Z1381,Z2257,Z3697⟩,⟨Z716,(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2488,Z3900⟩,⟨(R u18 Z973 18),(R Z1903 u97 97),(R (R Z2881 u55 55) u64 64),Z4111⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z1235,(R u34 Z2131 34),Z3489⟩,⟨(R u15 Z531 15),(R u32 Z1407 32),(R Z2300 u61 61),Z3760⟩,⟨(R u15 Z781 15),Z1778,Z2636,Z3929⟩,⟨Z1025,(R u98 Z1949 98),Z2958,Z4136⟩⟩,⟨⟨(R u71 Z345 71),Z1280,(R Z2195 u59 59),Z3560⟩,⟨Z613,Z1464,(R Z2355 u62 62),Z3813⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1813 34),Z2681,Z3958⟩,⟨Z1064,Z2017,(R (R Z3016 u114 114) u126 126),(R (R Z4167 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1130,Z2061,(R u128 (R (R Z3316 u96 96) u126 126) 128)⟩,⟨(R u1 Z423 1),(R u82 Z1332 82),Z2235,Z3633⟩,⟨Z664,(R Z1525 u62 62),(R u63 (R u15 Z2401 15) 63),Z3866⟩,⟨Z952,(R Z1877 u33 33),(R (R Z2778 u50 50) u62 62),Z4056⟩⟩,⟨⟨Z185,(R u32 Z1199 32),Z2100,Z3380⟩,⟨(R Z509 u66 66),(R Z1391 u123 123),Z2265,Z3722⟩,⟨Z720,(R u98 Z1735 98),Z2525,Z3908⟩,⟨(R u82 Z997 82),(R u34 Z1910 34),(R u128 Z2900 128),Z4115⟩⟩,⟨⟨(R u65 Z239 65),Z1254,(R u98 Z2151 98),Z3496⟩,⟨Z546,Z1424,(R (R Z2323 u111 111) u125 125),Z3765⟩,⟨(R u32 (R u15 Z785 15) 32),Z1789,(R (R Z2645 u119 119) u123 123),Z3935⟩,⟨Z1038,(R (R Z1982 u7 7) u55 55),(R (R Z2964 u123 123) u125 125),(R (R Z4140 u62 62) u126 126)⟩⟩,⟨⟨(R (R u71 Z351 71) u79 79),(R Z1287 u81 81),Z2205,Z3575⟩,⟨Z617,(R (R Z1473 u31 31) u61 61),Z2362,Z3826⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1828 98),(R Z2699 u114 114),Z4030⟩,⟨(R Z1072 u81 81),Z2025,Z3091,(R Z1072 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z1155 u7 7) u31 31) u55 55),Z2065,Z3321⟩,⟨(R u65 Z441 65),Z1344,Z2242,Z3644⟩,⟨Z671,(R (R Z1549 u96 96) u126 126),(R Z2456 u64 64),Z3881⟩,⟨Z962,Z1886,Z2789,Z4063⟩⟩,⟨⟨Z194,Z1211,Z2109,Z3445⟩,⟨(R u15 Z517 15),(R u32 Z1395 32),Z2270,Z3735⟩,⟨(R u15 Z725 15),Z1746,Z2594,Z3914⟩,⟨(R u82 Z1007 82),(R u34 Z1922 34),Z2922,(R (R Z4123 u62 62) u126 126)⟩⟩,⟨⟨Z288,Z1264,(R u98 Z2160 98),Z3521⟩,⟨Z558,Z1436,(R (R Z2328 u111 111) u125 125),Z3787⟩,⟨(R u32 Z793 32),(R Z1794 u97 97),Z2656,(R (R Z3939 u62 62) u126 126)⟩,⟨(R Z1046 u17 17),(R u71 Z1988 71),(R (R Z2990 u50 50) u62 62),Z4156⟩⟩,⟨⟨(R u71 Z382 71),(R u18 Z1297 18),(R (R Z2219 u111 111) u123 123),Z3589⟩,⟨(R u15 Z630 15),Z1490,(R Z2376 u126 126),Z3832⟩,⟨Z926,(R u98 Z1838 98),(R (R Z2724 u55 55) u61 61),Z4038⟩,⟨(R u18 Z1083 18),Z2040,(R (R Z3096 u59 59) u64 64),(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z1182,Z2080,Z3327⟩,⟨(R u65 Z449 65),(R (R Z1364 u31 31) u59 59),Z2253,Z3684⟩,⟨Z705,(R u32 Z1618 32),(R u128 Z2473 128),Z3885⟩,⟨(R Z967 u81 81),Z1894,(R (R Z2805 u114 114) u126 126),Z4105⟩⟩,⟨⟨(R u1 Z213 1),Z1218,(R u34 Z2119 34),Z3464⟩,⟨(R u15 Z524 15),(R u32 Z1401 32),Z2283,Z3745⟩,⟨(R (R u15 (R Z750 u7 7) 15) u31 31),Z1764,(R (R Z2620 u55 55) u59 59),Z3918⟩,⟨(R u82 Z1011 82),(R u98 Z1938 98),(R (R Z2938 u59 59) u61 61),Z4129⟩⟩,⟨⟨(R u71 Z332 71),Z1271,Z2170,Z3542⟩,⟨Z574,Z1447,Z2333,Z3801⟩,⟨Z818,(R u34 Z1801 34),(R Z2673 u50 50),Z3952⟩,⟨Z1053,Z2011,Z3001,(R (R Z4161 u62 62) u126 126)⟩⟩,⟨⟨(R u71 Z386 71),(R u82 Z1316 82),Z2223,Z3613⟩,⟨(R u15 Z634 15),(R Z1498 u125 125),(R Z2381 u126 126),Z3842⟩,⟨Z937,Z1850,Z2745,Z4044⟩,⟨(R u82 Z1107 82),Z2044,(R u128 Z3114 128),(R u82 Z1107 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
