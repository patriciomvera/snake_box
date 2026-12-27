import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 352291) (lf 113813212455051) (lf 8255135803)) (node (lf 25840603750411) (lf 15906218125) (lf 133055269986450) (lf 85771570872336)) (node (lf 99516339658901) (lf 12416622741) (lf 4722803383716721328160) (lf 11678277678)) (node (lf 837756402512576650) (lf 12953559213) (lf 1974385) (lf 117660629778496))) (node (node (lf 13355786375) (lf 30239724216359) (lf 14832738445) (lf 974959)) (node (lf 113810124955787) (lf 35737416622097) (lf 4353854987594686316566) (lf 136349106503696)) (node (lf 47832447049751) (lf 66524816023607) (lf 1908841) (lf 15704342563)) (node (lf 8117414155484147122316) (lf 35737953509409) (lf 4501537041969656250418) (lf 13825163342))) (node (node (lf 1812062219) (lf 1400875) (lf 1712209) (lf 3178789)) (node (lf 114908697059465) (lf 106114751733905) (lf 66526963769369) (lf 136349643374616)) (node (lf 48932092911641) (lf 1116998273120665752) (lf 4501501009324950503466) (lf 11677769774)) (node (lf 18144022470681) (lf 11953940565911115726914) (lf 16712114389) (lf 786522))) (node (node (lf 42333143965709) (lf 8633913991695816810658) (lf 941365585509941392) (lf 3162439)) (node (lf 5570224147) (lf 133602810945683) (lf 14832803997) (lf 10940039198)) (node (lf 32437673631771) (lf 1548349) (lf 15906726093) (lf 16107044918)) (node (lf 53328528744465) (lf 5973352521) (lf 66528306077785) (lf 16241279077)))) (node (node (node (lf 1204363) (lf 1400995) (lf 128656552321162) (lf 15906611389)) (node (lf 43432789794823) (lf 26941189316623) (lf 14832804051) (lf 9664118800)) (node (lf 954862087519248530) (lf 16443154581) (lf 106994141352965631956762658) (lf 12483584058)) (node (lf 86322065875085) (lf 7084401006900703232156) (lf 132507057660081) (lf 12885737536))) (node (node (lf 13355901063) (lf 92370185240710) (lf 4058707078566841499718) (lf 8658034801)) (node (lf 113811198828687) (lf 62126769446953) (lf 14430126230) (lf 95667712540696)) (node (lf 118208171548823) (lf 66524816023593) (lf 66527500754985) (lf 16241279011)) (node (lf 17044242358287) (lf 576496490458251296) (lf 133605898215603) (lf 128656685744206))) (node (node (lf 9597722763) (lf 58827831894059) (lf 62127843434513) (lf 3326245)) (node (lf 114910844559501) (lf 7084346957107568115856) (lf 51133398278171) (lf 10469425180)) (node (lf 101715094462613) (lf 67624059232283) (lf 130307900137643) (lf 133052584837166)) (node (lf 18144022437905) (lf 14228750536) (lf 1117027414004367540) (lf 16107044954))) (node (node (lf 95118293049483) (lf 1417261) (lf 1728595) (lf 3318163)) (node (lf 10403094675) (lf 1089970077883973778) (lf 6510338135) (lf 105563719991326)) (node (lf 50029859659795) (lf 35738221977629) (lf 132507057627309) (lf 12482797626)) (node (lf 88521357631633) (lf 15638012103) (lf 4722911483302723125304) (lf 16241279078)))) (node (node (node (lf 1105927) (lf 1384611) (lf 14027432139) (lf 15839494332)) (node (lf 96216999387275) (lf 495421800352890894) (lf 14832803989) (lf 113259361976336)) (node (lf 30238650343447) (lf 531455546046595094) (lf 827491) (lf 14362001443)) (node (lf 121506572230797) (lf 1532079) (lf 132506990543024) (lf 136352327729216))) (node (node (lf 110511187370119) (lf 15637749927) (lf 114912858300615) (lf 8657969217)) (node (lf 7600842271574581174406) (lf 106114751783081) (lf 53332287348809) (lf 113259898847256)) (node (lf 711652314142883974) (lf 136901614280857) (lf 136904835670185) (lf 11677384750)) (node (lf 423355959239426062) (lf 12953526449) (lf 133605831098546) (lf 14362034262))) (node (node (lf 10403045515) (lf 129204361732267) (lf 132505178595533) (lf 3277107)) (node (lf 7674638247921714299016) (lf 8855301943827497287824) (lf 4501428942933745877066) (lf 117658213859356)) (node (lf 6789122479188201341064) (lf 549472143847866410) (lf 1062978719843958954) (lf 548918)) (node (lf 53328528793617) (lf 98530627489893313900199942) (lf 8121147447) (lf 835680))) (node (node (lf 112711552966797) (lf 11879686315) (lf 102158438020455122562727954) (lf 3178861)) (node (lf 12013723795) (lf 4094074931) (lf 6376087631) (lf 10603937822)) (node (lf 87421711769747) (lf 103916399665309) (lf 7584211023) (lf 12483035194)) (node (lf 106113677893785) (lf 15638012041) (lf 16712106168) (lf 136355146301546)))) (node (node (node (lf 2617434119) (lf 1482921) (lf 14832771277) (lf 1056879)) (node (lf 113809185431687) (lf 1450033) (lf 48934106587159) (lf 9664512016)) (node (lf 47830836371475) (lf 31339772813337) (lf 4353927054535982596166) (lf 786467)) (node (lf 6936696433977169445004) (lf 1581121) (lf 67627683438643) (lf 15704342595))) (node (node (lf 900812294115631238) (lf 12416524425) (lf 936862535504150670) (lf 3285391)) (node (lf 2951695242168969052172) (lf 132503030849681) (lf 66526963769429) (lf 10201382936)) (node (lf 963857191810515078) (lf 136901614182553) (lf 1925227) (lf 113261375242286)) (node (lf 10671579279) (lf 581699) (lf 136905641320661) (lf 128657222615126))) (node (node (lf 13624369291) (lf 129205167055019) (lf 132505178595473) (lf 3178821)) (node (lf 1204243) (lf 63225878470707) (lf 1810525) (lf 128653330300956)) (node (lf 828750302635278472) (lf 12685107379) (lf 13429734148748914294828) (lf 786486)) (node (lf 35736342732817) (lf 118211393151111) (lf 7986798679) (lf 16643981408))) (node (node (lf 17043571204107) (lf 11879686285) (lf 133605092909203) (lf 3252619)) (node (lf 14161436819) (lf 12685058227) (lf 6375989279) (lf 131951999451166)) (node (lf 711654513434574986) (lf 12685107357) (lf 7449960495) (lf 131953878499386)) (node (lf 864779649745649808) (lf 58829979639883) (lf 8255332443) (lf 864779649745649808))))) (node (node (node (node (lf 1138823) (lf 417827) (lf 129206509461643) (lf 16443613405)) (node (lf 43432789794827) (lf 8707709976289488486540) (lf 1744981) (lf 86871082516496)) (node (lf 117108525703317) (lf 16443187381) (lf 4722803383716452892704) (lf 442403)) (node (lf 1286173) (lf 12953559197) (lf 62129856716849) (lf 12885639232))) (node (node (lf 10134610055) (lf 56628540153895) (lf 15906480269) (lf 974943)) (node (lf 113811198697611) (lf 62126769446959) (lf 118211661586583) (lf 85772107743256)) (node (lf 87421443301523) (lf 31339772715033) (lf 66528037642343) (lf 15704809578)) (node (lf 8117414157133615890572) (lf 292766964886405152) (lf 134706483716307) (lf 13825212494))) (node (node (lf 2885804043) (lf 32438747504683) (lf 53331750412365) (lf 3227941)) (node (lf 114909770817679) (lf 132504104607913) (lf 103972048106303450790821912) (lf 86871887822876)) (node (lf 3246879176145877778452) (lf 1531963) (lf 4501501008774590709802) (lf 11677777966)) (node (lf 18144022470673) (lf 1679561) (lf 16712114357) (lf 827482))) (node (node (lf 86321394720907) (lf 8633859947400709554314) (lf 1080978823360118928) (lf 3342667)) (node (lf 3422773267) (lf 133603213598867) (lf 14832738461) (lf 95668115193886)) (node (lf 50029859676187) (lf 35738222026805) (lf 15906726061) (lf 16241279030)) (node (lf 53330676293657) (lf 5436416009) (lf 4722911483303528562776) (lf 16643981413)))) (node (node (node (lf 1335435) (lf 1466531) (lf 1679437) (lf 16376496348)) (node (lf 43433863536647) (lf 495422350444281894) (lf 16443416787) (lf 102264245534736)) (node (lf 1237015) (lf 9002857885867424759956) (lf 106994141370980030466244642) (lf 12885426211)) (node (lf 103914386186389) (lf 1581243) (lf 132506789224625) (lf 128655746220096))) (node (node (lf 13356032135) (lf 95668720124038) (lf 4058707078566841499662) (lf 8658034785)) (node (lf 6420178585566483398790) (lf 62126769446929) (lf 14430027926) (lf 10200989720)) (node (lf 118207768879239) (lf 66524816023577) (lf 136905372803273) (lf 16241680498)) (node (lf 3468132018089646800910) (lf 576496490189815840) (lf 134156727894226) (lf 131955220676686))) (node (node (lf 10403029131) (lf 58827831861259) (lf 62128917192781) (lf 3162411)) (node (lf 114910844559497) (lf 8855301943827497320616) (lf 51133398212635) (lf 102265050841116)) (node (lf 101715631349911) (lf 32439015923739) (lf 129207851638955) (lf 136351119769646)) (node (lf 35736342749209) (lf 1630279) (lf 8121147507) (lf 16241279066))) (node (node (lf 112710479093899) (lf 4094009387) (lf 50033618231379) (lf 3162467)) (node (lf 12013707411) (lf 8929061900174174208146) (lf 6510338127) (lf 10603749406)) (node (lf 32437673615371) (lf 35738221912093) (lf 1080994218401956012) (lf 113262180548666)) (node (lf 88521357598865) (lf 13490512009) (lf 136905641238713) (lf 16643981414)))) (node (node (node (lf 1006706695) (lf 1417379) (lf 14832738507) (lf 134156258083004)) (node (lf 113809185431691) (lf 11879702699) (lf 16443416725) (lf 117657408552976)) (node (lf 47830836387863) (lf 531454995955236886) (lf 860261) (lf 14362632278)) (node (lf 103914386137229) (lf 1532063) (lf 132506722107568) (lf 14362001475))) (node (node (lf 92919001391241) (lf 12416589993) (lf 114912858300559) (lf 8657838145)) (node (lf 7600842271574514024582) (lf 132503030849705) (lf 66526963769431) (lf 117657945423896)) (node (lf 963857191877664914) (lf 106115288604825) (lf 136355549880488) (lf 102266258800686)) (node (lf 423355409148067854) (lf 12953460897) (lf 2007157) (lf 14362083414))) (node (node (lf 11476787339) (lf 102815948431499) (lf 114912858316945) (lf 3309875)) (node (lf 7674638256168252850316) (lf 1466419) (lf 4501428942933745877018) (lf 10469720092)) (node (lf 720660063086346376) (lf 549472143847866394) (lf 129758144315562) (lf 13825065014)) (node (lf 53330676293663) (lf 118211393167559) (lf 7986896999) (lf 15704342624))) (node (node (lf 918828891648401546) (lf 12684992683) (lf 133605092925651) (lf 3342701)) (node (lf 14161207443) (lf 4094107701) (lf 6376087583) (lf 10603986974)) (node (lf 87421711769739) (lf 12685107381) (lf 7584210991) (lf 12483076154)) (node (lf 106113677893777) (lf 1044949476249747592) (lf 16712007864) (lf 133057014022256)))) (node (node (node (lf 4765048839) (lf 1482925) (lf 15906513101) (lf 1056863)) (node (lf 113810124972175) (lf 35737416622125) (lf 4353854988144777773126) (lf 128652524994576)) (node (lf 47832446984211) (lf 66524279136309) (lf 4353927054535982596134) (lf 1335392)) (node (lf 8117288054694580748428) (lf 35738222010417) (lf 4501537042520553046098) (lf 16241279043))) (node (node (lf 900812294652502150) (lf 15637881001) (lf 114363102478478) (lf 3293443)) (node (lf 79724190736521) (lf 106114751766673) (lf 53332287332377) (lf 128653061865496)) (node (lf 1253401) (lf 864792845361676440) (lf 61030076604459) (lf 117659421818926)) (node (lf 10671546511) (lf 614467) (lf 136905641320629) (lf 131955757547606))) (node (node (lf 13624500363) (lf 129204361715851) (lf 132505178579089) (lf 3195205)) (node (lf 1812111379) (lf 92487031319405306755432466) (lf 53332555817045) (lf 131951865233436)) (node (lf 828750302635262088) (lf 12685107371) (lf 16175177963) (lf 827446)) (node (lf 53328528777233) (lf 113263121064070) (lf 7986798647) (lf 835685))) (node (node (lf 25840603766799) (lf 15906250925) (lf 133055269994707) (lf 3187075)) (node (lf 7748434236364146507923) (lf 12148170901) (lf 53332555800609) (lf 133051511095326)) (node (lf 837756402579759250) (lf 106115557138589) (lf 7449927759) (lf 133053390143546)) (node (lf 864779649745617040) (lf 58829979607051) (lf 8255332411) (lf 864779649745617040))))) (node (node (node (node (lf 1204359) (lf 811043) (lf 128656686547147) (lf 16443613373)) (node (lf 43433863536651) (lf 1433647) (lf 5973385299) (lf 10939924496)) (node (lf 117110136348821) (lf 12685058197) (lf 1859683) (lf 1335350)) (node (lf 3394471143134332141580) (lf 12685058205) (lf 132507057856721) (lf 12885688384))) (node (node (lf 13355835527) (lf 30239724199943) (lf 8707854109071898132620) (lf 909407)) (node (lf 113810124955783) (lf 62125695688721) (lf 14430126278) (lf 86871619387416)) (node (lf 118207768879251) (lf 66524279136297) (lf 62129454243881) (lf 16107044899)) (node (lf 1302559) (lf 576496490458316848) (lf 134706483716275) (lf 13825253454))) (node (node (lf 5033287691) (lf 58827831877675) (lf 62128917192783) (lf 3260709)) (node (lf 97316510998665) (lf 132503030800529) (lf 51133398278219) (lf 10940022812)) (node (lf 3246879176145877778440) (lf 67624059232307) (lf 130307900334283) (lf 128654538260526)) (node (lf 35736342749213) (lf 1745097) (lf 136905641074869) (lf 835674))) (node (node (lf 95117487743115) (lf 8633913990596238000266) (lf 1080978823360086160) (lf 3342675)) (node (lf 5570256915) (lf 837768498751226002) (lf 121510263619740) (lf 10603642910)) (node (lf 50031738724379) (lf 35738222026797) (lf 16175177933) (lf 16643981366)) (node (lf 53330676293649) (lf 7047159881) (lf 4722911483303528562744) (lf 15704342630)))) (node (node (node (lf 1335443) (lf 1859747) (lf 5436448843) (lf 16376496316)) (node (lf 43433863667727) (lf 495422350444281870) (lf 14295916693) (lf 105562780467216)) (node (lf 17044108140563) (lf 531455546046693414) (lf 15705333922) (lf 12886237248)) (node (lf 121506572230805) (lf 1581231) (lf 132506990739664) (lf 131954281152576))) (node (node (lf 84122371432583) (lf 3825541159) (lf 4058707078566841466894) (lf 8658034753)) (node (lf 7600842263877932630150) (lf 106114751783085) (lf 118211594469526) (lf 102264782405656)) (node (lf 118208171532435) (lf 106115288703129) (lf 136905372803241) (lf 16643981347)) (node (lf 423355959239458838) (lf 12953559225) (lf 134156727894194) (lf 133054732320846))) (node (node (lf 11476770955) (lf 90068884478223274941366282) (lf 62128917192777) (lf 3244331)) (node (lf 6493974569610265067656) (lf 8855234388183685070992) (lf 67626206978075) (lf 105563585773596)) (node (lf 101715094462601) (lf 67623924949019) (lf 129758144512202) (lf 12482723894)) (node (lf 53328528793625) (lf 56630687899719) (lf 8121147495) (lf 16643981402))) (node (node (lf 95118293082253) (lf 3020251149) (lf 63228026216531) (lf 3309923)) (node (lf 14161191059) (lf 1089973376418857106) (lf 6510338079) (lf 113260301500446)) (node (lf 50029859659787) (lf 11658617006051033448476) (lf 7584211051) (lf 117660227125306)) (node (lf 106113677910161) (lf 15638077641) (lf 16712106216) (lf 131957099724906)))) (node (node (node (lf 1543626759) (lf 1482915) (lf 15906480331) (lf 1056891)) (node (lf 87420906365063) (lf 97318524510351) (lf 1098999269653364884) (lf 9664413712)) (node (lf 47832447000599) (lf 1515577) (lf 893029) (lf 737315)) (node (lf 121506572181645) (lf 1433759) (lf 1085497268139327664) (lf 737347))) (node (node (lf 110511187435657) (lf 11879653513) (lf 114912858267791) (lf 3162371)) (node (lf 44532435656719) (lf 106114751783057) (lf 53332287348761) (lf 10201284632)) (node (lf 963853893275631750) (lf 136902151184553) (lf 131957033337000) (lf 105564793733166)) (node (lf 10805829783) (lf 106115288670369) (lf 13724904574675183108148) (lf 14362124374))) (node (node (lf 13624270987) (lf 129205167038635) (lf 132505178595529) (lf 3277117)) (node (lf 7674638256168252850312) (lf 32439284441139) (lf 4501428942933745811482) (lf 10469769244)) (node (lf 828750302635278484) (lf 549472143847800858) (lf 129207784521898) (lf 14362001462)) (node (lf 35736342732825) (lf 113812943986823) (lf 7986896983) (lf 16107044960))) (node (node (lf 918828892453707914) (lf 15906218155) (lf 118211795902611) (lf 3285391)) (node (lf 12013756563) (lf 7852204085) (lf 6376054863) (lf 10604036126)) (node (lf 102814874558611) (lf 103916399599773) (lf 7449960551) (lf 12483084346)) (node (lf 106113677861009) (lf 1663051) (lf 136905574121656) (lf 136355548954736)))) (node (node (node (lf 9597689991) (lf 98967590600866) (lf 14027432077) (lf 1007735)) (node (lf 113811198713999) (lf 62125695688749) (lf 4353854988144777773078) (lf 131951059927056)) (node (lf 30238650327047) (lf 35737953558569) (lf 4353927054535982366758) (lf 835619)) (node (lf 8117414157133615939732) (lf 35738222010401) (lf 4501537042520553046066) (lf 16643981379))) (node (node (lf 1138699) (lf 15637749897) (lf 114363102445710) (lf 3326211)) (node (lf 97316511015053) (lf 132504104607917) (lf 66526963769417) (lf 131951596797976)) (node (lf 31338296188951) (lf 1116998273120764072) (lf 4501501009324950700106) (lf 11677679662)) (node (lf 720663361889681550) (lf 680003) (lf 16443662549) (lf 133055269191766))) (node (node (lf 7453250302387237781643) (lf 129205167022219) (lf 132505178546321) (lf 3293509)) (node (lf 1812127763) (lf 102816485367955) (lf 53332555817037) (lf 133051376877596)) (node (lf 1269787) (lf 12550758555) (lf 132507057873101) (lf 835638)) (node (lf 53330676293661) (lf 117661167575174) (lf 7986667575) (lf 15704342629))) (node (node (lf 43432789811215) (lf 12684992653) (lf 117661972979858) (lf 3219847)) (node (lf 86321931657363) (lf 16443154611) (lf 4722803383716721393744) (lf 136350046027806)) (node (lf 837756402579759242) (lf 12953559221) (lf 7449927727) (lf 136351925076026)) (node (lf 864779649611399312) (lf 99740291179273090748661770) (lf 8255266907) (lf 864779649611399312))))) (node (node (node (node (lf 1335431) (lf 1368227) (lf 113263389532298) (lf 16443482301)) (node (lf 25840603750407) (lf 26941189349415) (lf 6241820693) (lf 95667175669776)) (node (lf 954862087250813074) (lf 16443220149) (lf 63229100089443) (lf 12482723875)) (node (lf 121506840682651) (lf 12684992669) (lf 132507057856689) (lf 12885729344))) (node (node (lf 11208417415) (lf 56628540203047) (lf 1695823) (lf 576527830432464990)) (node (lf 113811198697607) (lf 35737416572945) (lf 118211594469526) (lf 10939990040)) (node (lf 87421443301511) (lf 66524279136281) (lf 66527500755017) (lf 16107462768)) (node (lf 18144022454287) (lf 576496490458316832) (lf 134706483585203) (lf 13825261646))) (node (node (lf 2885902347) (lf 32438747488267) (lf 53331750412305) (lf 3309861)) (node (lf 114908697043081) (lf 132504104607889) (lf 67626206978131) (lf 95667980976156)) (node (lf 84122774184073) (lf 67624059232299) (lf 130307900334251) (lf 131953073193006)) (node (lf 53328528793629) (lf 1745101) (lf 16443416757) (lf 15704342618))) (node (node (lf 112709673787531) (lf 8633913991695749628042) (lf 1080978823225868432) (lf 3211609)) (node (lf 10134659219) (lf 1089973376486105250) (lf 6510338139) (lf 102265185058846)) (node (lf 32437673615379) (lf 35738222026781) (lf 16175177901) (lf 105565599039546)) (node (lf 88521357631641) (lf 14027399367) (lf 4722911483303528431672) (lf 16107044966)))) (node (node (node (lf 89070240874630) (lf 10773348927599370633250) (lf 6241787981) (lf 16376365244)) (node (lf 87420906365067) (lf 495422350444249102) (lf 16443482325) (lf 9664225296)) (node (lf 17044108140551) (lf 531455546046693398) (lf 16242204834) (lf 13825761358)) (node (lf 103914386186381) (lf 1581215) (lf 132506990739632) (lf 133053792796736))) (node (node (lf 92919001325703) (lf 7046897705) (lf 4058707078016750108686) (lf 8657969249)) (node (lf 7600842271574581174410) (lf 132503030849709) (lf 53332287348821) (lf 105563317338136)) (node (lf 118208171532423) (lf 136902151184565) (lf 132506789159081) (lf 16644333688)) (node (lf 423355959239458830) (lf 12953559217) (lf 134156727763122) (lf 136353267253326))) (node (node (lf 13624254603) (lf 90068884532266470469812234) (lf 62128917192721) (lf 3326251)) (node (lf 7674566190327676371080) (lf 8855301943827497320592) (lf 67626072629275) (lf 113260167282716)) (node (lf 101715094446217) (lf 67623924883483) (lf 129758144512170) (lf 12885426230)) (node (lf 35736342749201) (lf 56630687948871) (lf 8121147479) (lf 827488))) (node (node (lf 112710479126669) (lf 4094042157) (lf 50033618214931) (lf 3342691)) (node (lf 10403111059) (lf 3825639475) (lf 6376087639) (lf 117658348077086)) (node (lf 50031738740763) (lf 12953559227) (lf 7584211047) (lf 12482986042)) (node (lf 88521223381137) (lf 14027399305) (lf 136905574121656) (lf 133056611369066)))) (node (node (node (lf 2617368583) (lf 1417385) (lf 13758980237) (lf 1056887)) (node (lf 96216999387271) (lf 792729753094504590) (lf 1761367) (lf 9664462864)) (node (lf 30238650327059) (lf 35737953558581) (lf 958565) (lf 1335386)) (node (lf 121508719730837) (lf 105565599940766) (lf 1990771) (lf 835651))) (node (node (lf 900803498022609030) (lf 15637815465) (lf 114363102478534) (lf 3187075)) (node (lf 44533509529617) (lf 132504104607919) (lf 66526426882073) (lf 10201333784)) (node (lf 963857191877664902) (lf 136902151184537) (lf 136355079848104) (lf 11677491246)) (node (lf 10805829775) (lf 869298094524989600) (lf 16712114419) (lf 14362132566))) (node (node (lf 11476885643) (lf 102816082649227) (lf 114912858284177) (lf 3350935)) (node (lf 7674638256168252833928) (lf 32439284424723) (lf 4501428942383386017818) (lf 10469818396)) (node (lf 828746454143238280) (lf 549471593488007194) (lf 1941613) (lf 737334)) (node (lf 53328528777241) (lf 118210990497927) (lf 7986896951) (lf 16241279072))) (node (node (lf 1171471) (lf 12685025453) (lf 133604958691475) (lf 3309941)) (node (lf 14161240211) (lf 12416622771) (lf 6376054815) (lf 128653464518686)) (node (lf 102814874558603) (lf 12685107373) (lf 7449960527) (lf 128655343566906)) (node (lf 864779649745649816) (lf 50033081294923) (lf 8255332459) (lf 136355683172466)))) (node (node (node (lf 10134560903) (lf 1368103) (lf 15906611405) (lf 1007727)) (node (lf 96217938911371) (lf 35737416622121) (lf 4353854988144777674774) (lf 133050571571216)) (node (lf 47830836371463) (lf 35737953558553) (lf 4353927053985891008550) (lf 1335398)) (node (lf 8117414157133615939724) (lf 35738221944865) (lf 4501537042520552914994) (lf 117661569302606))) (node (node (lf 2885787659) (lf 8560118009301034123400) (lf 113813011087502) (lf 3350935)) (node (lf 114908697059469) (lf 132503030833297) (lf 53332287234073) (lf 133051108442136)) (node (lf 48932092846103) (lf 1116998273120764056) (lf 4501501009324950700074) (lf 11677728814)) (node (lf 1318945) (lf 811075) (lf 16443662517) (lf 136353804124246))) (node (node (lf 1155085) (lf 6862972516324592599178) (lf 1080978823360118984) (lf 3342661)) (node (lf 3422740499) (lf 133603213615283) (lf 53332555816989) (lf 136349911810076)) (node (lf 17044376608787) (lf 846779546229620890) (lf 132507057873069) (lf 15704342582)) (node (lf 35736342700049) (lf 1646665) (lf 2039929) (lf 16107044965))) (node (node (lf 43433863553039) (lf 15906349229) (lf 133055135768722) (lf 83572547584016)) (node (lf 117108257235091) (lf 12685090997) (lf 4722803383716721393696) (lf 11677319203)) (node (lf 837755303000948874) (lf 106115557073053) (lf 7449731119) (lf 113262583201856)) (node (lf 319523) (lf 129206509478091) (lf 8255266875) (lf 319523))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fe634b82a50e7d 0x1fee15282ab0e69 0x1fec34382a30d19 0x1ff62b884288ff7) (w 0x11142b884eb0851 0x15bc2b887a68fff 0x1d0c04e86989003 0x10ea401c56f0ae6)) (q (w 0x1292402c43f07ce 0x173428c48078796 0x1f9c2b987429013 0x15bc2be87469017) (w 0x1ec146480b9016 0x203e15083aa901b 0x1f62408c2270a3d 0x6b2409c7d10a46))) (q (q (w 0x139c0e9881582de 0x205e3e686fd0efa 0x1fd43ea84c10d79 0x206e02980aa9033) (w 0x27440ec4530875 0x74c2768502903f 0x1f140b787749043 0x209630086269047)) (q (w 0xc32413c56f0c4d 0x17442f248298642 0x20b6011843c9057 0x20be22984570791) (w 0x126a418c4010791 0x89c14548338796 0x20de15183aa906b 0x13a40e981211029)))) (q (q (q (w 0x20ee1b386da9073 0x20f622781e10a05 0x12aa41fc82f086d 0x17fc3b748418256) (w 0x173c3db48438bfa 0x15d43f348458b9a 0x13a43d848478ada 0x17643df484989ce)) (q (w 0x1f02422c8450fd6 0x212642487b309de 0x74c425c16f035d 0x173c2ee8764909b) (w 0x17342e8875c909f 0x1d942ed87ea90a3 0x13b4378485190a2 0x13cc379485389ce))) (q (q (w 0xa3242ac8530f82 0x73c34b48578492 0xb8c007485983a6 0xf9c255485b8416) (w 0x217e291851c90bb 0xf9c1ed84510791 0x218e08881b090c3 0xbdc1724865839a)) (q (w 0x9cc13a860c90cf 0x21ae2ad858c90d3 0x1532436c5b70b5d 0xe34371486f8ab6) (w 0x4a40a94871871e 0x1bcc31986e890e7 0x1abc31986b690eb 0x6ae27681aa90ef))))) (q (q (q (q (w 0x1dc243cc4ef0de1 0x1e0a43dc7670c66 0x3a43ec7c10c66 0x5d40bb87178e2e) (w 0x1c34007487f8ede 0x1c6e38d800e8e1b 0x5cc384c709001d 0x18fc32f488182e2)) (q (w 0x1e82441c6490782 0x1e82442c73d0152 0x1e8a443c7170142 0x5ea444c71b0142) (w 0x1d4a0bdc17d0012 0x1d3a0bec7af0ba2 0x1bba445c7810bba 0x3a446c6e50bba))) (q (q (w 0xc843df47058e0a 0x1d92447c7810eaa 0x22463ac87550966 0x1f62449c573051d) (w 0x22563ac87850642 0x191416d86390ca1 0x1946389821c8c73 0x1bf2389c6590781)) (q (w 0x1bf244bc6ef0b9e 0x192244cc6e50ba2 0x17c231fc20f0c7e 0x28438646498b6e) (w 0x28404f87389137 0x226e44d877e813f 0x22763a785d10f21 0x227e3ac85d10fb1)))) (q (q (q (w 0x1402450c5b70b59 0xf4c21e48a389d2 0x229e23684d2914b 0x1bf2454c5b70bd9) (w 0x1f62455c6f30c56 0x1642456c6290c5e 0x18ac3c848af8aca 0x18b43ec48b18f0a)) (q (w 0x1d92458c8b10c66 0x55a459c7590c56 0x65c08448b5824a 0x2aa45bc3050922) (w 0x22e621e843700aa 0x210c3bb86010f8d 0x21e643c86ee9087 0x21e427b84f30f61))) (q (q (w 0x1bd42bd86ec90f3 0x1fa423687c49177 0x1dd41b386d6917b 0x1cd42bf877e917f) (w 0x230e380800e9183 0x1bda387c70f001d 0x231e37d88c58a0e 0x232636a81630f81)) (q (w 0x232e3e8862b0fd5 0x682466c8610b25 0x12a2467c4e3070e 0xfb429b48d188ea) (w 0x1fb2469c5910b1e 0x1fd246ac5750ade 0x22b645687d50c56 0x235e3f685790e8d)))))) (q (q (q (q (q (w 0x235c2b9856d0e89 0x1cec259874a91af 0x1cfc2bc87d291b3 0x9cc13f855291b7) (w 0xf141e3846691bb 0x2386124835491bf 0xcfe1a08219067d 0xd4a1a0c61b101d)) (q (w 0x14c06648e385b2 0x86c19e48e5809a 0x8cc16448e7842e 0x26c1a0869491d3) (w 0x139c3d08783110a 0x89c3e2434189d6 0x13042f348858eae 0x23b611d83f291d7))) (q (q (w 0x23be097812d001d 0x89c478c2d90625 0x23d6124829091e7 0x23de3d184f10f81) (w 0x190447cc67b0c69 0x247dc20f0002 0xf7231ac6370c6a 0x141c29f463787ce)) (q (w 0x23ae19388ea91fb 0xd4247fc0290879 0xc9c188490185b2 0x241618f83109207) (w 0x18de21f86370875 0xc3a483c88f074d 0xd841d3490985a6 0x243614c83aa9217)))) (q (q (q (w 0x243e18f83210d81 0x24463be82490e95 0x244e39883210e69 0x23dc27384eb0f41) (w 0x2456113831091ef 0xa4248bc4550791 0x8342874919844e 0x14c02a85548a1f)) (q (w 0x2476113828e9237 0x153a48fc3210755 0xd9c1d349218ab6 0x249616c830c9247) (w 0x182a493c3610c1d 0xc8437449298ab6 0x24b603b828c9257 0x166a497c2d90b41))) (q (q (w 0x44418745e18bc2 0x4942534931864e 0x24ce16c830e894f 0x182a49ac5b30c1d) (w 0x204249bc611060e 0xb0406649398a0e 0x24f622a843c9277 0x221a49fc3610751)) (q (w 0x109c052888909ce 0x139c3b8488791ee 0x139c3e249418ede 0x139c3e349438fa2) (w 0x123c30849458fa6 0x25262e0860e928f 0x252e3a382a10d39 0x252a4a6c2850546))))) (q (q (q (q (w 0xc9c3c8494b8ff6 0x25460858312929f 0x10ea4a9c3d30955 0xf4c1e4495580a2) (w 0x256629185e492af 0x226a4adc3d3086d 0x14da44dc77f014a 0x25762c68591046e)) (q (w 0x257e3c284e70f05 0xe224b0c4890791 0x3dc254496385f2 0x259e0db843a92cb) (w 0xb3e1688217059d 0xc3a168c2270a35 0x14842f94969862a 0x25b617b833a92d7))) (q (q (w 0x17b42f8823b0a69 0x1894311851c92df 0x25ce0dd843c92e3 0x1962353c6a7001d) (w 0x23e61e0800111f2 0x25d616a82d711f5 0x25de034837f0331 0x16b2108c211001d)) (q (w 0xa9414749798a0a 0x220e441820e92f7 0xeaa4bec2270625 0x13bc39e497f8c36) (w 0x13ac39f49818e76 0x113c28149838e72 0x6f402c843e930b 0x123c2d549878142)))) (q (q (q (w 0x262e1b383a89313 0x17b24c6c615074d 0x8ec2f8498f8a62 0x1ec34449918bda) (w 0x24d24cac7311327 0x18e4107493589b2 0x265e30087c88c73 0x108620c842101a1)) (q (w 0x23aa4ccc35b0c19 0x44c0d648eb8ba2 0x1804453499b89ee 0x267631683a6914f) (w 0x163a4cfc5b30bc5 0xfac01d49a18586 0x269611c89a38042 0x23e24d3c16f09a9))) (q (q (w 0x1352235c46f08d6 0x11be2fe83f902c6 0x6b24d4c07d035d 0x13042f449ab82c2) (w 0x7401d49ad8a46 0x255200ec0d701a6 0x8e401c495580b2 0x26be2e686268473)) (q (w 0x15324d8c80b0e86 0x10f24d9c3ff0ac2 0x7944c249b58136 0x127a4c2c7350d0e) (w 0x58c0d649b7822a 0x1f4223842a9373 0x26ee03e81b08857 0xbdc4dec55f0439))))))) (q (q (q (q (q (q (w 0x26fe2f8899112de 0x18a44e0c55b0e8d 0x2716090849e9387 0x13fa4cdc1cd1335) (w 0x6b24e3c6c709be 0x130427f49c98242 0x273629085189397 0x189a4e7c1cd0d51)) (q (w 0x274e3a189d18af6 0x275637188150e65 0x275e26f83790d8d 0xf024ecc4d90c1e) (w 0x554354465f8cbe 0x5424edc13d037e 0x16f42d549dd805a 0x13cc0e689d493bf))) (q (q (w 0x148c40449d58dc6 0x278e3a3880b13c3 0xb7c4c889bd12dd 0x17c24f2c701137b) (w 0x12a407889bd10ce 0x1d0a4dec5b90b5e 0x21c439a49e393c6 0x27a62ad89e293cf)) (q (w 0x14024f5c4a50796 0x14144f549ed8882 0x26f43a585bd0b56 0x16142f649bd8e02) (w 0x10dc2dc896f13d7 0x4844b449ef87ba 0x30c06086e302a2 0x1d0c2ec84670136)))) (q (q (q (w 0x4e2061c2d30ab6 0x1c04078800f013e 0x275406186a8813f 0x1c04007885b01d6) (w 0x140a4b4c6e30242 0x25a4049868703a2 0xcfa4b4c4410dc6 0x87401b823f071e)) (q (w 0x157c2c285890186 0x3c23380eb05c2 0x27c4b480a10136 0x109c38087310456) (w 0xf1c2d788d90e76 0xf7421b843f0b7a 0x2094399403793de 0x260401b873e813f))) (q (q (w 0x27a01bc73d137a 0x13c42dc85d913ca 0x16e42d787430af6 0x15ec29185188187) (w 0x17641e789c10b13 0x16ac28289e8904b 0x1d0c39c83cf0b7a 0x129439d80c30e96)) (q (w 0x1cf401b873907b6 0x30e1c986e2806f 0xdc4b4c54513bd 0x26f61e78428806f) (w 0x12a24e0c16506a5 0x10da4eac4a50052 0x13f24efc43b004a 0x8c21f49e58882))))) (q (q (q (q (w 0x27be2ad896e93d3 0xf2c4f789e10e95 0x277c2338099087e 0x202c3a38743078e) (w 0x27bc3a549f18ab6 0x1d0c4f88739104a 0x16ac28289d50e76 0xde4b480370b7a)) (q (w 0xf2c336850b13c5 0x26432e843d0cd2 0x113c22586870782 0x1bfc39b8441089a) (w 0x26fc2d7466d8e82 0xdc4e1874b0b72 0xf6c25240378e02 0x26c37146ff93aa))) (q (q (w 0x277c1ee48258d0e 0x111427e4969886e 0x270e2b083c8937f 0x5bc2694037806e) (w 0x27c60e986e293df 0xf244f9c48b12dd 0x126a4fac0370ac2 0x42c4ed49f7879e)) (q (w 0x17a424e8503062a 0x1ce44b4844113b7 0x123439d88d913ee 0x148c2b083c908e6) (w 0x18bc4fa874b0b9a 0x1d0c01b84690e8e 0x27d62ad873f09ce 0x1d1a4f9c9f3006d)))) (q (q (q (w 0x100c00789db0cda 0x236429189f70e72 0x1d1c31789f30e96 0x11a429c85970e02) (w 0x123423b848309ce 0xf24239873b0bb2 0x156c3a18037082a 0x140201bc73f13ea)) (q (w 0xdc39e4477838e 0x19ac33d8658806f 0x236427f46598782 0x276e0d686e28cdb) (w 0x1b8a4f9c5b70c15 0x23bc09289cf939e 0x279a477c701001e 0x25ba4fac1d103ca))) (q (q (w 0x5bc1ab49f78b6e 0x27ee08881ac93f3 0x25a24fec02d019d 0x19741e049ff87fe) (w 0x141440388088cbb 0xf2401b83ff0a9a 0x267c2d548078e96 0x148c2e686290a0a)) (q (w 0x1bfa4cfc7470e86 0x1d2c291880b100e 0x201e3a1874713ee 0x21c41c181d1138d) (w 0x106434389850c22 0x18a41ff896908a6 0xf3c4cf89e2930b 0xdc46c89850e72)))))) (q (q (q (q (q (w 0x1cf43a587470e86 0x178a4c0c9810e76 0x261629185cd0c52 0xf2440389810e7d) (w 0x794412480793ee 0x494354482583a6 0x8724c0c4c10952 0xbe446e858d0a5a)) (q (w 0x16bc30684130832 0x27a4cfc5b713e6 0x18442bd835b0c56 0x1ce42a9873f1306) (w 0x173422884110832 0x1c044cf874b12ba 0x201c1e48743006e 0x201e31584fc8e03))) (q (q (w 0x1402380c7010e79 0x110422c868713ea 0x1ccc30089c09307 0x13841b083590d8e) (w 0x484187499f8c1a 0x27364e685ec938f 0x14624d3c601134d 0x59426a49e3879e)) (q (w 0x16f438049f78c02 0x16262e685889403 0x182a501c1030929 0xb4c3808037133e) (w 0x1c0639e8a010b5e 0x153c2a6805b080d 0x201c26c860a933f 0x281626c85009403)))) (q (q (q (w 0x2802503c5210b1d 0xeaa500c95d0882 0x8342864a09863e 0xbae10582ea8a1b) (w 0xba2115c2070455 0x82412f42e98416 0x986104826084bf 0x98a132c20904c9)) (q (w 0x81c11442638412 0xbb610582ec8453 0xb92173c20b05cd 0x82413342e58416) (w 0x200e401880084cf 0x252a433c20b10cd 0x221c42a494b8732 0x936100824c910f))) (q (q (w 0x208228bc5170b69 0xeec1fe45b58c66 0x93e100824e87fb 0x156216dc20305b5) (w 0xef423845598a2a 0xf461dc83d088e3 0x142a284c2050a11 0x13b4432450b840a)) (q (w 0x219609288d09043 0x23aa467c071119d 0x13cc40a48eb8c56 0x24d61b089349417) (w 0x213241ec62f1079 0xd04429484d89da 0x214e274849e8683 0x26a2506c63309fd))))) (q (q (q (q (w 0xef423549a989f2 0x283e27681ac88d7 0x2712508c4e709a5 0x18ac4d649c58bba) (w 0x26de25a89b6935b 0x201a509c5dd0c4d 0x18ec00048078966 0x631e80008c77)) (q (w 0x83a31ec641041d 0x191410746418c86 0x83e323820e8c87 0x19aa1e0c65b0781) (w 0x19ec33046458cf6 0x192e33d864a8c8f 0x19021e0c67d0781 0x19d432146418cf2))) (q (q (w 0x18ee334863a8c87 0x193a32dc6690cb9 0x195c000464f8cae 0x81e103800e8003) (w 0x3a10ac215001d 0x824007420d841a 0x82e105800e8413 0x3a109c213001d)) (q (w 0x1c7c00746578dc2 0x1986395800e8cbb 0x3a334c727001d 0x1cbc007466b8d8a) (w 0x19e6391800e8ceb 0x872007c685001d 0x2c10e4007800e 0x36006821c8017)))) (q (q (q (w 0x142a10ec3bf0a11 0x144410e4509877e 0x14262888508843b 0x2722285c5d11051) (w 0x13cc4d3467b89ee 0x1a160e889a88cfb 0x229a362c4f71389 0x17344d646e189de)) (q (w 0x1c8e2ee89b68e3f 0x230a393c4f5100d 0x10da395c43b00a6 0xfe44de472f8796) (w 0x15d431348078aea 0x2c003820a9053 0x269e1958922914f 0x13424d6c5fd0c4d))) (q (q (w 0x3e42d649b787f2 0x107c2c849bd88fa 0x27262b2895c938b 0x149e29385291105) (w 0xd4a294c5db0e61 0xfe426b488382de 0x194e31d8652942b 0x19ea50bc1150939)) (q (w 0x12244c44a1982c6 0x16b424585b09313 0x28762bb89ac9437 0x102250fc5770c4d) (w 0x288621e843700aa 0xb92511c5d10e61 0x26b43a24a2585f2 0x9fc2b54a2791ae)))))))) (q (q (q (q (q (q (q (w 0x14c1314a298c1e 0x243648685909457 0x230a332c0010cc9 0x28b6005800d000e) (w 0x28be16984690b5d 0x25e2518c5d10c4d 0x4840d8497985a6 0x28d62fc86269467)) (q (w 0x28b251bc5710c4d 0x134a51cc32f066a 0x15d44f14a3b82ca 0xc1ee843c947b) (w 0x25a42048a3f80aa 0x290e1bc860e9483 0x267a522c10b0955 0x11a424d4a478ab6))) (q (q (w 0x292e283853c9493 0x293608981c10359 0x10a2527c5fb0c4d 0x1cc2528c57707f2) (w 0xbfc5164a538bae 0x28a6514860a94ab 0x12a252bc15d0cf5 0x287c3a24a5988d2)) (q (w 0xc1e1838610943f 0x41a52dc5f909a1 0x29760d1819f01d2 0x153252fc0250959) (w 0x168c5004a618826 0x280638080370e96 0x28b2531c1dd1419 0x10644944a6584ee)))) (q (q (q (w 0x1842533c5a312ba 0x1d1a4ebc4d913ae 0x10444ae49bf937e 0x29a601b899f0a9a) (w 0x1cc2535c57b0e85 0x292a536c73305b2 0x4a42544a6f87f2 0x138427183c894e3)) (q (w 0x1cd41c1861114e7 0x29d60e381d30d8e 0x280e2de84731405 0x19ca53bc23d02b1) (w 0x78c35446738c7e 0x1294079847e94f3 0x143c4cf4a7b8956 0x29fe23484d294fb))) (q (q (w 0x1632540c3c3133d 0x163a541c3e907ce 0x12aa542c59107da 0x11cc2544a878252) (w 0x2a2e16385929513 0xbd62f482f50a2d 0x145e2de84730b55 0x16b217ac2f50bc5)) (q (w 0x288c4e945e38b7e 0x7744f349d38e96 0x11a42d549e7838e 0x2a3e1bd800a951b) (w 0x273a548c417019d 0x23be477812f0256 0x273e085812913b5 0x97a4edc2c7076d))))) (q (q (q (q (w 0x16d40614a9384e6 0x30e399838b0e6a 0x29922dac2fd05c9 0x184454285bf0a5e) (w 0x1d1c2ad892910d6 0x98a532c441088a 0x163254ac27500b6 0x29943934a978882)) (q (w 0x299639e855b13ae 0x109c5328a0114d1 0x1ccc46c873b0e96 0x1d142fc87490c02) (w 0x28064e9873d0bfa 0x1d1c22286010185 0x274c46c873d1402 0x168c5408a688187))) (q (q (w 0x2432500c55b1252 0x1c9c371844103a6 0xe2c1c987351226 0x1cec3a589bf0ab6) (w 0x1d14300873311b2 0x13644e9873d0bfa 0x2a0c25240c38186 0xc9c38f47278ab6)) (q (w 0x196c33b82f494cb 0x148c27e84dd09b6 0x14241fb865885eb 0xfde22285890ffa) (w 0x1cd448981c7074d 0xd841bc836f0d8e 0xf2c1fb45898c22 0xbd425c84a50cb3)))) (q (q (q (w 0x1c9c3a18747088a 0x1cdc3a0870107be 0x196e3a487450e7a 0x180439989d709f9) (w 0x16243714677888a 0x196425545898252 0x12e426086a90b12 0xdc3a18677097a)) (q (w 0x28043a387370e82 0x1d2c30e80c30cb6 0x17e43a485fd0e8a 0x274c39e86010e66) (w 0xb7c2d64589884e 0x14023fec5bf0cef 0x74c1d385e5126a 0x244e1c587351226))) (q (q (w 0x13ee26684fb139d 0x5dc0318379033d 0x279c0e886c70d0e 0x1ccc27d8501037e) (w 0x230c09486e30c02 0x1d2423c84ab1082 0x1304354873d0bf2 0x1d0c17a84b90cb2)) (q (w 0x1d1c222858907be 0x1cdc3a0865b1402 0x30c30e874b084e 0x17f43a285f90e92) (w 0xf2217ac9d30e7a 0x1c04534847314ce 0x168c30643df8ab6 0x13944cf837909f7)))))) (q (q (q (q (q (w 0xf7c1e183c50e4e 0x244c37143df8ab6 0x130425586a90252 0x1d2c3a1852309fa) (w 0x1d141ef874709b2 0x12e41fb45898e92 0x1d043a189bf097a 0x17e42fe874b0e6e)) (q (w 0x11142c483cb0e8e 0x187421383df0e8e 0x17f43a286010e66 0x274c39e85f90e92) (w 0x30e17a84d90186 0xbd609581251185 0x29ea1efc4fb133d 0x29621fbc3c507ce))) (q (q (w 0x39c08444fb8216 0x1cfa073c15902b6 0x110445140c38186 0x1904326824c8b13) (w 0x193609784aa8c83 0x274232cc4450a01 0x17ca32dc7430ba6 0x159430548a38466)) (q (w 0x24d61c98a6c9227 0xf224dfc55d0a99 0x8cc51649cf8a56 0x270e4e1861093a3) (w 0x18424e9c3370be5 0x183a4f3c56306ee 0x29662e18a0186e6 0x1d22533c46914e1)))) (q (q (q (w 0xe1c3084a69946a 0x1402540c56314db 0x228c2c74a9983ca 0x562451c55b0a5a) (w 0x170c5164a9b8066 0x29e653c8734953b 0x1d2439e85f90cb5 0x2a7e13882c88cb7)) (q (w 0x2a861c283871459 0x183a529ca530e91 0x136426f86c71542 0x137c54086c69547) (w 0xafc3434aa589b2 0x2a9e22084470b22 0x2832294c5290e85 0xafc2ca4aa983c6))) (q (q (w 0xe040ee87349557 0xbfc5508a2d0d8e 0x2abe0858a0e955b 0x16ba558c4190791) (w 0x29e2559c5bb05be 0x29e65168a390662 0x274255ac06d0199 0x27462c685930abe)) (q (w 0x27cc306837909c9 0x29e42804ab78b6e 0xf0c1e28ab70ac6 0x18043a2873312de) (w 0x264439f873d0bfa 0x189c2c085b70be2 0x29ac294873f088a 0x1832535c0c30cb6))))) (q (q (q (q (w 0x29e45568ab98ace 0x287e2948a1e9577 0x156c3068aa714a9 0x1cf42fe8a1e954f) (w 0x2aec2808aa70e8a 0x264439f8a6b0e8e 0x30c32d85b70be2 0x183c13f8a54943f)) (q (w 0x17c450f84d913e6 0x30c32d85b71322 0x196e4de85aa8187 0x126c26883f50e5d) (w 0x1d142ba87428937 0x26f61ff83c88e5f 0x146250fc27504bd 0x20b42554a558a0e))) (q (q (w 0x17044b7482d87b2 0x24c21f4a6b878a 0x2af624583c8954f 0x2afe04c80931185) (w 0x1832560c5c10791 0x29e45568ac38ac6 0x97c2e18998958b 0x16441388403145a)) (q (w 0x156c451854f0a9a 0x202c28780c30e72 0x29a4405898314d2 0x1cfc061873914a6) (w 0x1cbe5298a690e5e 0x20a24ccc4b5142d 0x1cbc39e4a178bee 0x28d64058a348e5f)))) (q (q (q (w 0x28d2534ca990d0d 0x1d24397874b0b96 0x122c4944a998e7a 0xf141e98a7a958f) (w 0x2b2e029843a9593 0x13fa566c4030aaa 0x11d4254898111de 0x15741e48acd1186)) (q (w 0x1ce43a5882d12ba 0x2b244c1850f0186 0x126a477c0c30e72 0x1cec46c846d13ca) (w 0x1cf42fc8a9911de 0x1cbc3a585cb0e7e 0x126e06187390e92 0x130425582f50d51))) (q (q (w 0x23be1ff89be85eb 0x1d0a4c0c0ff01f5 0x126c3a285f71052 0x1d24397874b0b96) (w 0xe041be8a2c8937 0x20a61e284e48e5f 0x1c024c1c3830c1d 0x27c439a49bf87a6)) (q (w 0x17c44c88ac493cb 0x33a4f8c5b709fe 0x11e43068abf0502 0x16ac53c8aad07e2) (w 0x17c42f6899112de 0x110422786870a1a 0x1ce427f84fd037e 0x27c42db87470186))))))) (q (q (q (q (q (q (w 0x29e639f849b0e96 0x27961c5839313c9 0x1cc42ee89f1144d 0x20cc21e49f18e7a) (w 0x1cf2419c0c30e72 0x27c439d4a27935a 0x126c39f874b14f2 0x13fc4f2809e93e3)) (q (w 0x1cf43a185cd1016 0x10da04fc73f13e2 0x100c21d49e587d2 0x29e655f88c313e3) (w 0x1104227882d0d0e 0x11cc2dc85aa9533 0x26fe4df84a4955b 0x115c21e83d514f1))) (q (q (w 0x19dc5164a79957e 0x1ccc55b85630a8a 0x10dc39e86270c02 0x14a41e183e907da) (w 0x1ce44058a6b12de 0x16dc2f689910186 0x1d1233bc74b0936 0x14a433b88d7144e)) (q (w 0x19de1ff881c8a53 0x29a453c8abf0792 0x1804399838b0e6a 0x11e439e8a990c4e) (w 0x30c39c89bf08e6 0x146c00d83d0903b 0x1cf42fe89b08037 0x288c405881d0e8a)))) (q (q (q (w 0x27c29485df11b2 0x27e24d873f0e8e 0xf4631385750e89 0x245a294c3ff086d) (w 0x20b4395481d88a2 0xdc1e4855308a2 0x1cae4df847908e6 0x12a246bc45512b5)) (q (w 0xf0c4ff491788f2 0x17cc2dd89d092b7 0x100c39549b18bda 0x20b44d888c30a56) (w 0x11cc40e89bf08f2 0x3c4433472b937e 0x26c611985929187 0x26fe49484890e01))) (q (q (w 0x27cc4df850d1311 0x14ac22889eb0792 0x13fa4dfc5b70bda 0x16dc2f889911576) (w 0x164413b860c93a3 0xbdc2b28a2d13ff 0x143428b85ad0792 0x14ac4c885f10e56)) (q (w 0x1cae4df85b70bda 0xcc4516856713fd 0x1cac39d84b50d52 0x17c44c889bf13a2) (w 0x126c39f874b0b6e 0x1cae0618739013e 0x28824dfc1211415 0x13fa4e8c3c307a6))))) (q (q (q (q (w 0x10f421b805505ea 0x143428b83c885eb 0x257401b8a278aca 0x25724f6c9ed0bbe) (w 0x27b43364a698ab6 0x289c4ae49ed8bbe 0x29d2513c45914d2 0x26c51086e30aca)) (q (w 0x2722371c459087a 0x14342d54a7588b2 0x29d41e485bd1492 0x1cec46c86e30796) (w 0x11642e88a69144e 0x27b44fa86870e62 0x1b8e06187390bbe 0x1b8c22a83d305e9))) (q (q (w 0x177c33680c30e72 0x19b62ad8a8485eb 0x209439a8a21058e 0x27b622a83c3087a) (w 0x20942df8a8d1065 0x14341628735145a 0x21ac4668a8b0ace 0xf54541873b11b2)) (q (w 0x17444f683d307d2 0xbd44fa86870e62 0x177c37183c508aa 0x30c39c809f0e56) (w 0x258204fc49b0e7e 0x100c12f42f58826 0x2a944eb854d0a9e 0x28d41e8849b8ab6)))) (q (q (q (w 0x1d242fc87430a1e 0x27c39f873d14a6 0x17ca1e8c0c30e72 0x2a7455146878672) (w 0x106c1e446e3954a 0x1b8c4c780368e57 0x17343a585b713e6 0x1d1a01bc73d09b2)) (q (w 0x16dc2ad874b130a 0x1ccc4ec89d70b66 0xf4404f873f0c02 0x115443546e38e86) (w 0x168c55087010a5e 0x126c2ad89290c22 0x126e26f86c709b2 0x1b8c40580370c4d))) (q (q (w 0xf4439e849b0e86 0x30c39c873f013e 0x16dc4c88aa2806f 0x1c062e6874b0dc7) (w 0xf242b289f312b9 0x1cce286851713a2 0x1d0c2ba87010c4d 0x17f439f809f07a2)) (q (w 0xde39e80370e8a 0x202210ec21d0a85 0x12f425985090036 0x1d1c40589ad0a46) (w 0x1d0c1e885970186 0x12f438986470c8a 0x137426d87410e6e 0x1cca00dc09f0e7e)))))) (q (q (q (q (q (w 0x288c00d849b103a 0x236426086a91406 0x30c39c86e30e96 0x137c36383d109b2) (w 0xdc39f809f0e7a 0xde236849c8037 0x129204fc1710379 0x662061c3d308f2)) (q (w 0xf4c25243d186f6 0x191e2e185f08937 0x184430785651581 0x1b1e295852d0e5e) (w 0x28e451685c30be9 0x16342c985670586 0x183415e8a9c8dc7 0x17c2380c72f0b22))) (q (q (w 0x1c0430185671472 0x1cd4371852d0d8e 0x1d1c315874b0c66 0x123c1e446e38c5e) (w 0x1b1c39784190c1a 0x1b1e1f685850a5a 0x1cbc51685c30c19 0x1c062c789a1057a)) (q (w 0x1c042b38a390be5 0x18cc39a86e30d8e 0x18bc3a3862b0e96 0x59437046c78e7e) (w 0x1b8e2df860e8dc3 0x6a380c5bf0c19 0xcd42f9401b8d8e 0x1cbe13d860c8d8f)))) (q (q (q (w 0x1ca399c5050a35 0x3cc1034735882e 0xf642554207804e 0x1d0e2fe875e8e83) (w 0x1c123a2ca6709a5 0x154c3af474b82e2 0xcae19587649013 0x1402412c1290d55)) (q (w 0x1304412483389be 0x1d2a412c7651122 0x2340d7474b82e6 0xa8c1d448d98ea6) (w 0x261626f8a6292c3 0x293a457c45b115d 0xffc40f49d78ba6 0x269411e85f2903f))) (q (q (w 0x2c38249d99346 0x1d4a4f6c007001a 0xe5437249f58af6 0x289e0b786849447) (w 0x10fa51aca0b0e99 0xd841aa4a398146 0x293e17c860e9493 0x1022529c0a90879)) (q (w 0x5d40ce4a638822 0x8d44d14a6786f2 0x68a534c0cf01a6 0x72074c19f01d2) (w 0x7606b823d07e2 0x29d613b827b0c21 0x1c12118c2310451 0x16b253cc0990126))))) (q (q (q (q (w 0x1642546c2df0b76 0x175401b4a9984ee 0x2a761fc84d4806f 0x2a8607789550e09) (w 0x2a8e196833313d9 0x2a960b184f3035d 0x10ea55dc1db0d85 0x92429f4abf8156)) (q (w 0xf6404c843c9583 0x2b3617e82e8958b 0x12aa567c5210a35 0x2412103c4a5040e) (w 0xabc4694ad1844e 0x18941474ad3842e 0x1186208846095ab 0x82a56bc12f0e35))) (q (q (w 0x16d42d54ad981e2 0x298c21e4adb8b62 0x9ae13588fa94c7 0x1a5256ec39510a9) (w 0xa8c15087c908b2 0x1ad40f18a0895bf 0x2b8621e8adf150e 0x186c57081bb0955)) (q (w 0x2b863ab838f12be 0x1a5429b823d01a9 0x219438b4ae38b26 0x105402789d90792) (w 0x10ec2c880d301aa 0xa8456f87c90d2a 0xd044bf82990546 0x2b961e983d912be)))) (q (q (q (w 0x1c5c08481730379 0x122c0768309110e 0x1ad40948a7102aa 0x1d5c18a831f0be2) (w 0x2b841ec838f12be 0x21243e08add0e7a 0x1c5a573c85511ee 0x29c40de80f702e6)) (q (w 0x1ad4369809b0252 0x7940f181dd0d2a 0x2b7c57187c895d3 0x25fc14c82a30542) (w 0xf4c4af8ae50682 0xc8457387cc8683 0x2b841ec8ae90682 0x21541c7875712be))) (q (q (w 0x1cf43e0884911ee 0x78c35a434195ba 0x2b8e12487d295bf 0xe3c42a4ae586aa) (w 0x262e0ec898a95cf 0x2b52574c0fd02a9 0x26c34b82a100ee 0x2b9c4af885511ee)) (q (w 0x2b741a084e70e7e 0x2bae11387d095ab 0x1d6456e873f15aa 0x6f256ac34109ce) (w 0x21240968ad512ca 0x255438d4ad590aa 0x1a5c576c459158a 0x2bbe15182a10faa))))))))) (q (q (q (q (q (q (q (q (w 0x10f44aa83d90e35 0x29c4246815495e3 0xc5418f86b715e7 0x5cc36a81d912fe) (w 0x11441e487410e36 0x2bbc3ac8aed0d2e 0x2b7439f8ae712be 0x21540de8af110ba)) (q (w 0xd042738ad5110e 0x1a5a576c84911ee 0x25fc1e481d908a6 0x17cc4b783150916) (w 0xf2c4b888130a42 0x1f5456e873f044e 0x261c0b986d50952 0x2174573895f15de))) (q (q (w 0x2b5444381bd15e2 0x2b7439f884911ee 0x139c57688550eb2 0x1d0438d87d10682) (w 0xd04273884911ee 0x24544a1481395aa 0x42c56e873f0c46 0x204c09486b7063e)) (q (w 0x1d64573895f1092 0xd061a084e710aa 0xa843ea84590d2d 0x262c36a46238546) (w 0x2b8c3b848138ee2 0x261e1f685f2910f 0x262e2aa8a1f0a99 0x287e359812d0d4d)))) (q (q (q (w 0x20d256ac3cb0a3d 0x107c2724ae38492 0x1a2a573c60f0c1a 0x25fc4af4aed854a) (w 0xd040df8855071e 0x192e325863c92ff 0x119a577c2a31411 0x139c3ab4af18832)) (q (w 0x139c34a4af58eb2 0x139c35a4af78d2e 0x139c39e4af98d6e 0x186c577473d8e7e) (w 0xe3c4af8341037e 0x139c409473f90aa 0x25ac4b848138c36 0xc5419083cb0f9a))) (q (q (w 0x204c3e0897f15c2 0x2be40f381eb15ee 0xd0411382a30e7e 0xe3c4af839315ea) (w 0x1cfe56e873d10aa 0x250a39ecadd0e79 0x139c3e4473f8e7e 0xa6414548138faa)) (q (w 0x10544a285910492 0xf24430843b07fe 0x2bdc0f58af890c3 0xea41d382a1063e) (w 0x1cf41a081bf0c36 0x249c42a838f12be 0xf4c430848b0912 0x250c11384a90956))))) (q (q (q (q (w 0x18941c987411282 0x204c39e885515ea 0x144447d461b8e7e 0x89c28e4625877e) (w 0xd040da861a8e7b 0x254c1e4461b90aa 0x204e1f484aa8e7f 0xd4230dc61b11ed)) (q (w 0x6dc30d48618492 0x4d20dbc34110aa 0x21221a0c0030012 0xf5449e41b7836e) (w 0x212608a89028c37 0x17c242ac2a10751 0x141c2ce48f78b82 0x240e295858c91f7))) (q (q (w 0x229c2b183770c19 0x17c44c8886705ee 0x16dc2d685ab01f2 0x153c20a8554924f) (w 0x1fc0468682927b 0x1bb403d86909283 0x2340d849419282 0x251657587589287)) (q (w 0x254e09085dd0939 0x1e1437481d10d19 0x25ae2ee899892bf 0x1ec24b8c55f0a9d) (w 0x257a4bfc7570bba 0x26660df80d710b2 0x2b763bf808d0dd1 0x2b8600580070cc1)))) (q (q (q (w 0x3400580070e11 0x2bd6244847e95d7 0x34003800b0cad 0x2c006870c95ef) (w 0x111c2804af9800e 0x1e241e7878095f7 0x2bfe244847c95fb 0x54a4a3c9470b91)) (q (w 0x159c5694b018062 0x2c162b1854e9607 0x1eaa508c4691421 0x1e32583c447089e) (w 0x1304351471f8e3e 0x130435a4b098dbe 0x130441e4b0b8f9a 0x2c362ad858e907b))) (q (q (w 0x1832587c4750791 0x141c3ae4b118b6e 0x35420e80749627 0x107c2b54b15819a) (w 0x14fe282853e8ad7 0x15ae306856b0c1d 0x2c5e25489d50261 0x24604b80910cad)) (q (w 0x106c1f6858508bd 0x2ac62478ab088bf 0x25c258cc55f0aa5 0xf0c2324b1b84a2) (w 0x8cc2c7446388c6 0x24c04c865688cb 0xafc1628af68133 0x2c7e01a8152963b)))))) (q (q (q (q (q (w 0x2c8637d85f90de1 0x24a2591c6330755 0x1842183c55b060e 0x1402558c60d1562) (w 0xaf437481e50c66 0x1a0c37981b70882 0x184426c8a8508ba 0x9dc5424b258ace)) (q (w 0x20ca592c567164a 0x1bcc378863303ba 0xe0436186e9036e 0x11045928ab1070e) (w 0x180451d48338ace 0x170c1b9860c9477 0x2c9e3198626964b 0x1bec19785d30dd2))) (q (q (w 0x15d40db8a8d0be2 0x17f437a850d0dee 0x170c37886f30dee 0x2aa2594cb250ab6) (w 0x170c2f64b2b836e 0x2cbe2c385ec965b 0x1672598c633074d 0x1294377459d918e)) (q (w 0xf9c25a859b08d2 0x1bd41e48503118e 0x163c2c985650882 0x6dc379863303c6) (w 0x1a9437285f70bae 0xce411986fb0dd2 0x16cc2db85c1066a 0x228c4c885f30dee)))) (q (q (q (w 0x166e5948af70a5a 0x1b9437a82d90b39 0x1bec2fd85b31146 0x16762cd86e70b6e) (w 0x1bec2ce85d70dc9 0x26422cec9910b6e 0x248c36148c78b82 0x18cc0f1860f14e6)) (q (w 0xcc437486a50de6 0x170c18a82ff065e 0x156c3064b298a56 0x2cb459485f09667) (w 0x1b9c2ce8af70b86 0x170c305459b8b36 0x2ca622e83c88b3b 0xf6a596c5d30a31))) (q (q (w 0x2cd623f8a7b000a 0x164259bc0f905c9 0x1640c048339066 0x29cc1c386129673) (w 0x12cc25b86b69677 0x1b0425a87d8896f 0x130435944b7896e 0x3e41754b3d8f66)) (q (w 0x1efa175c2fd0b4e 0x28ea59ec4b7167a 0xfa437f4b3f89be 0x108c0394b41894a) (w 0x68c308804b1687 0xaf457b4b45833a 0x3c42da4b478586 0x286c23984a90b56))))) (q (q (q (q (w 0xf0c20488048b6b 0x27ee0e089fa9693 0xe2327c64f0cc5 0x794379466387d6) (w 0x56a42cc8590d06 0x32c5504b4b818a 0x6640aa815b003e 0x27b2550c3b71696)) (q (w 0x10ea5a6c2c3057a 0x26540678753082e 0x2d3e3988077011a 0x10f25a8c5610c21) (w 0x2d3c3a982c11346 0xecc03b808d132a 0xe3c372838d0e62 0x265422987529347))) (q (q (w 0x20225a7c731011a 0x106c14682410492 0x1cc45a785730822 0x27b415d84669013) (w 0x1d8440483c90b8a 0xe3414c83ed0b16 0xe2c3a6838f0dca 0xec42f982370be2)) (q (w 0x2d4e0cf86c89013 0x6bc5aac15d02c2 0x1a2416681d104f2 0x275c3b14b57932a) (w 0xe2c3a689ed0b76 0x18bc1c687310ae6 0x28125acc75d0ec2 0x1a245ab81d1089e)))) (q (q (q (w 0x18bc5ac8a058576 0x1b941c683af0ec2 0x17c41c5874d071e 0x6dc1d885f3046e) (w 0xf225abc3b30eb2 0x2d5c5a6852b0b8a 0x17161d885f30be2 0x1d5a5a6c5c31699)) (q (w 0x26ac3644b579096 0x1d4c0aa8aa10216 0xebc5ab808d1346 0xb3418485c50e62) (w 0x6dc5a682370436 0x17c42f983b31012 0x1b941c5874d0762 0x6ca404c38d071e))) (q (q (w 0x42c3a9815d011a 0x1bc0aa8aa10332 0x71c0e686c90d56 0x86c18482cd1012) (w 0x2d3411b85c5075e 0x17cc1d981b70eb2 0xe3c37283b10be2 0x27b22e2c38d0e62)) (q (w 0x1d8431785c5140a 0x8dc0db8759169a 0xec41d985f10be6 0xe3c372838d075e) (w 0x2d4a2e2c38b0e9a 0x17c0ae816109b2 0x17e05c81af0a02 0x2e615d82c113d9))))))) (q (q (q (q (q (q (w 0x26541c58b570e99 0x2e41c6838f0dca 0x281608581589013 0x20245a6c1d10eb1) (w 0x2e4344838f0dca 0x2d4e27987569013 0x29363aa8a4d0d55 0xd4a5acc01f0071)) (q (w 0x4040ad4b5b82c2 0x44c42e875496bb 0x2343a94b5f8216 0x2d8e0b7875696c3) (w 0x42c5af81590d55 0x2d743644b5f87de 0x6b40e681c70d56 0x2d965a983ef16be))) (q (q (w 0x2d9453984770d91 0x1d341d8844116c6 0x1b945a988090716 0x1d6426c83b3071e) (w 0x1d4a23bc5c51166 0xbd421d4b658876 0x1dc04684a90ea6 0x2d9e0d681af0216)) (q (w 0x1cc403b808d16c9 0x2d961c786e5071a 0x111c3b082c70d11 0x22425b4c5010cb2) (w 0xe3439884ff16ce 0x13641c786e516a6 0x11dc2e288b30eb2 0x22e40798a7896cf)))) (q (q (q (w 0x20b421e84a50956 0x2da4448875307a6 0x1b945a9838d09fe 0x22cc3ac84d9071e) (w 0x2d8c5b384770b8a 0xe3c372838b0e9a 0x55408581b288ef 0x1d4c0cc808d02ba)) (q (w 0x1b240808aa11696 0x7340e386890d56 0xec43ac847703a2 0x20241c68731075e) (w 0xecc1c786e516a6 0x5545a58b5888ef 0x8640808b5d0346 0xe344ef8abe9543))) (q (q (w 0x3a459c49df871e 0x1d4c4aa89df0e6a 0x1b941c586890d0a 0x5743ac821b071e) (w 0xf244d181ae8d0b 0x1aac0ae81cd020a 0x1b945a988090eb2 0x2040004735871e)) (q (w 0x43408781af0cbe 0x140c0d6840f089a 0xf2424181cd09fe 0x1d8439a81a300de) (w 0x1d440ae8685058e 0xe34398875b0e06 0x2a8435584c11166 0xe3c3728b531012))))) (q (q (q (q (w 0x11dc3ac83b1075e 0x43e2e287650766 0x1a243ab8a270ea5 0x105c037806b13be) (w 0x6740cf81050792 0xe2c3a683af021e 0xe3c3728b531012 0x4161d984770eb2)) (q (w 0x2d4c0aa84a91499 0xebc184860e821f 0xe3c3728b531012 0x2d945ab444d88ee) (w 0x183c2e383c9082a 0x41436481c70c22 0x20241c5874d075e 0x1d641c786e516a6))) (q (q (w 0x11ec087410588ee 0x2343a9843d07a6 0x6b40d7810b00ee 0x4141e2838d0e62) (w 0x183c2df81c702c2 0x1b945a988090eb2 0x11dc1d983b1071e 0x43e1c5874d075e)) (q (w 0x10f41e9899b0ea9 0x2d2c35581cd11b2 0x5740258073017a 0x43c364819d0346) (w 0xe3439883af0762 0x1b945a988090436 0xecc23b8759071e 0x41622681050786)))) (q (q (q (w 0x106c30785c70791 0x6cc5af810f8c22 0xebc1d880c916aa 0x2d4c404838b0e9a) (w 0x23408284770766 0xe3c372838d0e62 0xe3c5a686e48193 0x1a245b189a8889b)) (q (w 0x1d340648689089a 0x3261c786e50716 0x17a2e3c57910ad 0x1a2422687591166) (w 0xe2c3a683af0532 0xe3c3728b530b8a 0x17e08284410766 0x17c087c457021d))) (q (q (w 0x1b945a98809075e 0x1d4c0828477071e 0x43c4ca405f8192 0x414064875300be) (w 0x1b945a9880908ee 0x17e1c6838f075e 0x1c12064c33116b9 0x56a082c123024e)) (q (w 0x2bd2087c53707e2 0xe5449a444d81ee 0x171642c895e88ef 0x229a04cc09b0131) (w 0x11544814685801a 0x202627b89528e6b 0x2c6201bc4ef006d 0x13c4237425184a2)))))) (q (q (q (q (q (w 0x201e278880688df 0x28ca425c4f31095 0x81431244f789ee 0x215e31786588c4b) (w 0x1c8a42cc5ff1581 0x6944cc472389d2 0x23663178a36914f 0x149a481c4ef09ad)) (q (w 0x18ac28145278a26 0x254e316890c926b 0x2be05780030161 0x2c60998005026d) (w 0x25aa099c4e11405 0x13ac42b413789d2 0x215e2bc885889d3 0x2bba42cc4e71309))) (q (q (w 0x13ac46c495f8c62 0x23662788a1c89d7 0x20da4b5c5d3142d 0x7d405849858c62) (w 0x8c52f41ed83da 0x266e2b789e09333 0x101a015c02b0461 0x16c31b49a38822)) (q (w 0x10ec1fa890293bf 0x27860eb86cc9207 0x153c2a6805b04bd 0x186e052861a9407) (w 0x1e8a1e6c3cd08d5 0x195a224c6970892 0x1fda235c0a70146 0x19d250bc7e90a46)))) (q (q (q (w 0x2876003800b001a 0x289e00184030c6d 0x5e2419c5671065 0x108c03a4a3381de) (w 0x159c4a38ab8946f 0x2c006820c949b 0x190c32a4a5f800e 0x14d41f689e48c87)) (q (w 0x279627486f88cab 0x16ba4a3c9470c19 0x15bc37a4a7f94fe 0x2afe1e786ec9543) (w 0x17c2560c32f14bd 0x4bc50f4aef8676 0x343534a1f892e 0x19e257ac0070016))) (q (q (w 0x2ce6006800b000e 0x2d2e00680070411 0x3400580070e1d 0x1e9c1138752969b) (w 0x17bc302858e96a7 0x2d5e29685f296ab 0x2d7e2b28ab10b21 0xb425b1c5c10792)) (q (w 0x2d962bc85070bb6 0x18342b288f70791 0x2d8e2f9852b16c6 0x2d9e30685870bdd) (w 0x2da62be85790fc9 0x212c5b5c1610da5 0x141c51e4b6d835e 0x2d9c5b14a3d8ba6))))) (q (q (q (q (w 0x2dbe283885696cf 0x175c16c88fb0cb9 0xe2c38485f700be 0x2b8410489211672) (w 0x297c006800b000e 0x2d9c2d985b70b86 0x2d8e5b182bd16ae 0x2d9e16c85fb10c1)) (q (w 0x2d9c516c38d1459 0x2bac1b089211672 0x2284570820906de 0x2c0038a5f0d0a) (w 0x2d8c1be8381001a 0x2d8c1be838113da 0x2dc603d828e96cf 0xd522f7c5b70bdd))) (q (q (w 0x17ec4714b738bfe 0x2dae0b78b6a91c7 0x2d9c161852d16a9 0x17ac3064b5596c6) (w 0xcbc2b38a2c96c7 0x2baa5b3cb55066a 0x2d9c32e8b6f0716 0x1c59c88a10cc2)) (q (w 0x297c0058685001a 0xcbc2ab855b0ace 0x24925b3cb55066a 0x2bac5bac5db044e) (w 0x19744508ae10716 0x297c4f683150416 0x2dde5aa832f066a 0x2dda5bcc36f0c19)))) (q (q (q (w 0x2d5419a832f000e 0x2d5419783350016 0x2d5419a832f001a 0x2d5419a832f145a) (w 0x163c2f58ab8945b 0x28b41c082bd16aa 0x17dc3bb4a2d96ce 0x176c3f44b558bf6)) (q (w 0x48408886b296cf 0xb642eb830e96ef 0x2df6315850096f7 0x19ac38d84df0e2d) (w 0x2dfe005800d000e 0x2c00680070e35 0x19ac0ed800e9703 0x2e0e005800d000e))) (q (q (w 0x68c0ce804b00e5 0x2e1e2eb8924970b 0x2e260b2816f0d85 0x1d525c5c1630d95) (w 0x2e365bb86ab0226 0x7260e481cd0d2d 0x19725c7c00b001d 0x2e46005800d000e)) (q (w 0x1f425c9c62b0c4d 0x1d643b887d315c6 0x345704ae396d2 0x1b9c03d891c95c3) (w 0x1faa5cac68b0eea 0x1aea5cbc765044e 0x11642c949cb9396 0x2e6e09083109733)))))))) (q (q (q (q (q (q (q (w 0xa3c145804304d5 0x2e7e18a83b6973b 0x25e24fdc16113f5 0x1794285851b0b66) (w 0x2c1612a8b0492f3 0x2e8633785090a35 0x2e8e18f81cb074d 0x82216bc2d70625)) (q (w 0x4c25d2c1250256 0x2e9e00480030662 0xa3a5d4c5c31161 0x6c25d5c57f011a) (w 0x17743de4bad80f6 0x1fec3c64baf8bae 0x89c3f247fb929a 0x253614785c70ebe))) (q (q (w 0x2ec62bf85790f51 0xb2a5d9c2330595 0x2ed606980cf046a 0x2ede19883391699) (w 0x12a25dcc5731239 0x15ec2164bbb81e2 0x9ec0694bbd879e 0x1dc4254bbf8502)) (q (w 0xa3c021824e9783 0xc6c31f424f8516 0x223c4ce463f864a 0x2e8c3594bc38f7e) (w 0xffc2a94bc58eaa 0x1ec25e4c55d178f 0xfe429e4bcb9106 0x2f3e0e987b2979b)))) (q (q (q (w 0x11f25e8cbcb0ddd 0x17c25e9c5b11436 0x18d25eac5bb065e 0x21143134bd7823a) (w 0x2f6e50587b097b3 0x1942276c4ed1029 0x29ca5eec385070e 0x2f7e2b38611150a)) (q (w 0x2f863dd856f0f6d 0xc545f1c649111d 0x18cc14c83ab17cb 0x9e40cc4be78f02) (w 0x2f9e5f387b297d3 0x2f625f5c9590f6d 0x2f663c086311622 0x2df25f6c62d123d))) (q (q (w 0x23ac3df4bef888a 0x1acc3aa85b30b6e 0xe9c3c048eb8f66 0x1eda5f8cbe50c32) (w 0x2f842ad87b90aea 0xd406a4bf38c22 0x180c5428be097eb 0x2f8450885ae97c3)) (q (w 0x136453987b102de 0x187c5f8836117e6 0x2cc43d94a118f66 0x2cc65f2878106c2) (w 0x1eea5f0c62d0c4d 0x17fc3dc855b17d6 0x223c31681b717c2 0x16cc2db87bf108a))))) (q (q (q (q (w 0x2f863c0860f0c22 0x180c5428bd90f75 0x21e4300816f14fe 0x2f8426c8a730f62) (w 0x1db45f38a111662 0x18c41d54a118dde 0x2cc62db899094ff 0x2f0a5eccb8d17b5)) (q (w 0xd9c4834bc38b6e 0x28443c0876d0da2 0xbfc2f887bf0c5a 0x183c305827f0712) (w 0xd9c5e18a110f02 0x1db450886d10f02 0x1ec443c8a3a97b7 0x2f0c26c85af08d2))) (q (q (w 0x2844368836717b6 0x189a508c7810eda 0x2f0e3de85fb175e 0x2f2a5edc6330f65) (w 0x1d543de82d90bf6 0xd845f94bcb8eda 0x14b42fa4bcb9796 0x17ec5e84be18672)) (q (w 0x1db43aa87bd05b2 0x2d5e19c8b5697a3 0x6dc5e58bdb1785 0x1bbc3c087550eda) (w 0x2d6c3774bc39422 0x1d543de82d90bf6 0x1e025adc78106ce 0x26445ee4907920e)))) (q (q (q (w 0x2f4448385b70c1e 0x183c13f89629797 0x2d6c48385b713e6 0x1db45e18bcb0da2) (w 0x2d0a483c78117b6 0x6740d0861303de 0x3d4075821b05fa 0x258e17682e70012)) (q (w 0x6840f782811685 0x2407a80eb033a 0x18442d282eb15b6 0xd9c36889630c1e) (w 0x1db45e1890706c2 0x28443de40f58f02 0x1d543b682d305b2 0x2f1430b830e85d7))) (q (q (w 0x1d543778b8d063e 0x2ebc49945a58d66 0x23ac30749078f7a 0x3d43c085a506c2) (w 0x2e3418f890705d6 0x1d543b680f50d66 0x220a07ac6ef0f02 0x169637787b10c02)) (q (w 0x47431a804306ad 0x18040d681af022e 0xc7431e86b382de 0x1d5438887b50f26) (w 0x11745fa48838f02 0xaa434987bb03de 0x1acc03b863d054e 0x1c443da8793035e)))))) (q (q (q (q (q (w 0x220c1d5829902de 0x29cc3d887b30c66 0xd941b383630da2 0x1bbc3c087550b4a) (w 0xbac07a8bd910f2 0x1bbc5e786ef0eda 0x24a207ac3950f02 0x16dc30742eb8b66)) (q (w 0x2014578843a8b4b 0x3d61c680f48d67 0x1c462ed857d0c4d 0x2f5a3dac2c71731) (w 0xc544924879822e 0x18cc0db87109107 0x1ec2388c7550f66 0x1db438888eb8c02))) (q (q (w 0x1c463c080f50e76 0x2072483c5650791 0x258e2f689258b82 0x142a388c7110f6d) (w 0x18fc5d04a11844e 0x21c040863a8c7f 0x2d0e5c987be95e3 0x28b43dd862f0c4d)) (q (w 0x1d542ed857d1686 0x1ecc0db80f50e76 0x183a07ac7b70e22 0x23ac07a47118b7a) (w 0x156c2c840f58eda 0x2d0e5c686ee91d7 0xf061e086670985 0x130e138827b0aa5)))) (q (q (q (w 0x16442c98569139d 0x199e22d8b288ad3 0xbfc30645698ad2 0x19cc2ac43038606) (w 0x252653989488ce7 0x212a4e7c5c30ad5 0x1b40d14b29811a 0x211c46a87e496b7)) (q (w 0x235619083a6908f 0x2e4e3f785770f59 0xb6a5d0c3210d91 0xa8448f42db8ca6) (w 0xee41de84a08ca7 0x80c07182da975f 0xa9e15383aa81c7 0x2a8437c42db863a))) (q (q (w 0xdb6321836c9543 0x2042321c4e90ec1 0x17744e34bc3879e 0x2f2e2bf87a2978b) (w 0x2f462bb856d0f55 0x1a725ebc3f10071 0x2c1e5838691088a 0x2f662bf857d0f4d)) (q (w 0x2f6e2ee85d90eb9 0x116429682c50b25 0x2d865b086e497bb 0xcae487832b0d55) (w 0x253e487894f0d5d 0x125c5c681150d49 0x25c612a897097cb 0x17c25a5c00b1695))))) (q (q (q (q (w 0x1d3a5f3c5c30662 0x16dc32d4beb8cf6 0x2f1e2b08bc68cb7 0x1fba24cc49909a5) (w 0x15325f8c5f90bfa 0x19ec3ac4bf3937a 0x2fde2be891c97eb 0x20da4e3c321138d)) (q (w 0x12640d648378642 0x132424e449989fe 0x1f4a264c4ff035a 0x17dc3d64bf98bfa) (w 0x13dc3b04bfb8f52 0x1e842fe87a897fb 0x300646c87d297ff 0x300e2bf85730f55))) (q (q (w 0x301635083210d11 0x301e1d483a70542 0x1a32604c52f0b25 0x2be2605c77f00fe) (w 0x236437b4c0d874e 0x1b6c0b187c8981f 0x19c631a86709823 0x1e62474c8e90be5)) (q (w 0x1bf23ccc79511b2 0x1e02609c6e511aa 0x126260ac7b30c66 0x1cf224cc16f0c02) (w 0x238c3eb473d879e 0x30661b388d4982f 0x306e3d081650d9d 0x307636485d10dbd)))) (q (q (q (w 0x1d5a60fc1d30cf5 0x2c8a610c7b10242 0x103426a4b2383a6 0x1f2a206c4dd0a02) (w 0x2fc65f887c70bee 0x332611c06d033d 0x345c74c258066 0x140c04b8f800e)) (q (w 0x5bc3a64c278006 0x30ae037819a9853 0x542616c3871845 0xe140ce4c2f8202) (w 0x24443f84c318202 0x158c1c38b109223 0x30d608081549867 0x271a41bc62d106d))) (q (q (w 0x14bc5cc49c78b9e 0x5d438d4c37858a 0x18c0674c3982ee 0x30f631889609877) (w 0x54261fc9af0fa1 0x7943404c418066 0x23643af4c4383ba 0x311e2ed86f4988b)) (q (w 0x312619885bb0be1 0x18cc19084b30bd1 0x313624881529897 0x313e3f685fd0f91) (w 0x1b7a5e1c5dd1785 0xc843d74ba19742 0xc8450e4c518ea6 0x40c0ad4c5393da))))))) (q (q (q (q (q (q (w 0x1edc2ed875498ab 0x137c2744bdb97b6 0x1c006866a98af 0xe145754c598016) (w 0x343344c5b870e 0x1b3a62ec00b000e 0x5cc33c4c5f83ba 0x318e07c886698c3)) (q (w 0x1f02632c5ab0b5a 0x15845f94c019802 0x71c50c4bf38792 0x31a61bb868498cf) (w 0x176424e83cd093d 0x31ae0e386cc879b 0x1b32636c24913f1 0x137c2374c6f89be))) (q (q (w 0x5b41fd84d688df 0x17ec3b34c718bfa 0x31d61388b4a98e7 0x175c3304c77846e) (w 0x27b4003800b001a 0x175c2e9875c98f3 0x31ec5b3876298f7 0x23411388f496cf)) (q (w 0x31f60e386ca91eb 0x2d543bd85ff0fdd 0x3206090831298ff 0x1fc2237c46f0d91) (w 0x2db2641c7ed145a 0x1bc4369808d038e 0x3216428862696db 0x2db63b78b6d0f41)))) (q (q (q (w 0x1dd43bc89590ef9 0xf3c259885292b3 0xe041be8a5e90a7 0x2a8c2e88a1c990f) (w 0x1d5a644c32d0666 0x1fc2645c7cd0ba2 0x1b9a646c77d0bfe 0x1a02647c6f70bfe)) (q (w 0x15aa340c1c703a2 0x1f32648c21b06fa 0x1f12649c7f10bfa 0x2f4a64ac7e50bfa) (w 0x7443454c978d0a 0x1dac2e387a89933 0x1d342ff875e9937 0x1de412487ec993b))) (q (q (w 0x1a0455d8682993f 0x1dac04686e68d03 0x2bb657687789577 0x1bc2623cc470dc9) (w 0x1df2650c6e70c02 0x1b52651c74d0ba2 0x19ec37941c38386 0x13b60e884ec994b)) (q (w 0x329e2fc86010ef5 0x32a60e981cd0d5d 0x329c3b785fb0f95 0x74c0f186a4994f) (w 0x1ad430086ac9957 0x1d842e887f4995b 0x1ad42fc86be995f 0x1d5c300874c9963))))) (q (q (q (q (w 0x12d408984c89967 0x3452f8c968227 0x2c00387168993 0x71c3514c97801a) (w 0x75c3614cb5839a 0x1eba0ebccb50d4a 0x2a7265ac6b10982 0x13043be4a9d8bfa)) (q (w 0xb1c62e4cb78d5a 0x13a43e44cb98576 0x32d422288189977 0x1a9265ec4ff0a02) (w 0x19fa65fc1d103c2 0x1a0e65f8683039a 0x25ec3d0807f0d29 0x32fe60187c90d2a))) (q (q (w 0xeda660c4e90f19 0x2b82661c1f30576 0x1a144504cc586f6 0x1fb42ff8778998f) (w 0x280e2ad8a029993 0x1a414183b50345 0x104c02e43b586fe 0x330e1bf8cc29997)) (q (w 0x15c1bf80690341 0x269425543b5876a 0x1a540b7868a934b 0x33360d881ad00f6) (w 0x172e2e585cd0fd1 0x1fda547c37f151d 0x100c5534ccf8ba6 0x172c66787ea954f)))) (q (q (q (w 0x333e12e85548b97 0x2b0a397c72f0ad5 0x18043d04ac38702 0x265c3bc4cd18ed6) (w 0x334e1f983c8932f 0xeda13dc27b0599 0x84a66ac1f1151e 0x282c3694cd792aa)) (q (w 0x12d43dd4cd99356 0xa0451b4cdb8d7a 0x2a6054846a946f 0x287a235c2850ff5) (w 0xcdc64447fb8252 0x32261608cb8943f 0x2ef262dc37918b5 0x13c452844f589ea))) (q (q (w 0x2cfe2738b3e94a3 0x2e6a279c4f318e1 0x17446254b9b8bba 0x2f0e2bd8bc2977b) (w 0x2122526c21b1499 0x17fc43048498ba2 0x2eb60e78bac90c3 0x31b239ec57b0e79)) (q (w 0x14543394c4b8bfa 0x19ce31585e68a2b 0x25d2636c57f0519 0x139c4dc49758406) (w 0x13e627c894289cf 0xf324a1c5cd0bd1 0x13c454e43cd89de 0x13c6316865289df)))))) (q (q (q (q (q (w 0x2532329c5d90e79 0xafc2b4473d96d2 0x25360e38aa48ad3 0x16524dcc38717bd) (w 0x2afc37a4a9d8a42 0x1a2c3008694957f 0x1f04505877097bf 0x25ee03d897a98e3)) (q (w 0xeda65cc37b1701 0x2ebc3c94cdd86f6 0x1b5c0b287c48f27 0x1db42598770975f) (w 0x1f9c2bd87aa8edb 0x12cc01b48019002 0x1fbc2ba87e899bf 0x1f442bd87a299c3))) (q (q (w 0x1a5c0e186f299c7 0x15d43ba41c38d02 0x15d436c46818eee 0x15d43e34ce58dae) (w 0x70436a4ce78f8a 0x33ae1e58a4499d3 0x10ea584cb090da9 0x28ea14ac553052a)) (q (w 0x2032517c353145e 0x15dc3d34ced854a 0x1dd430087c499df 0x297c34285ac99e3) (w 0x15bc3ba4cf39586 0x15bc3e84cf58ef2 0x17ec3eb4cf78faa 0x12cc3ea4cf98ee2)))) (q (q (q (w 0x1df267dc7f50f76 0x137c3e6476d8eda 0x33fe0b284ee99fb 0x266a680c2c1076d) (w 0x15bc3f54d038796 0x32ac3744d058fea 0x7843464d079952 0x1d9c0f186ac83c3)) (q (w 0x19a42b7865c9a13 0x343624785ae9a17 0x1e82687c5fd0f05 0x27c2688c7ad0bf2) (w 0x78435749f18126 0x1c2430087169a27 0x3f40f781509a2b 0x6741c2800c9a2f))) (q (q (w 0xcc01a8a73185a 0x31ac3744d1981fa 0x346e019800a98d7 0x66268ec4730b5d) (w 0x160c1d54d1f83de 0x18043c145838a06 0x31bc3c14d218ece 0x160e2c1862698df)) (q (w 0x348e0ee81d30d85 0x74c3764c6b98d6 0x74c37a4d258efe 0x28543bf4d278f12) (w 0x195a50ac78b0f06 0x3482694c70d03a6 0xd40674d2b83a6 0x34be17d81a09a5b))))) (q (q (q (q (w 0x19e2565c05b1595 0x1ba2698c65d0aea 0xa9a699c767102a 0x27241e442a78652) (w 0x272640e89d10653 0x280c49082731499 0x834104892093a3 0xf0c20a895c9a6b)) (q (w 0xca220aca21086e 0x2b4a69bc3c708a2 0x9cc5014d398abe 0x15ec3b54d3b9242) (w 0xbf45274d3d8eea 0x34fe57e877e949f 0x10da677ccef0fc9 0x15ec3d44d41903a))) (q (q (w 0x1bda677ccef0aea 0x19fa6a1c6f50aea 0x32826a2c1e503c6 0x7743354d2b9a56) (w 0x1b340ed868c9a8f 0xd41ee41db9886 0x34762de8d1c9887 0x54a6a4c0550879)) (q (w 0x9245b94d4b891a 0x353612c82c896e7 0x2d0a6a7c11116f5 0x230c2d74b4397ca) (w 0x6f2461c4a90be2 0x28443f34be58142 0x4b448b4a118ec2 0x1a740ef86bc9aa3)))) (q (q (q (w 0x35560da84a89aa7 0xeaa3a3ca110e8d 0xf643264d578656 0x26444b685ac8c9b) (w 0x9c46a64d598be2 0x16442a7858d046e 0x356e23986fe9a9b 0x12926aec409087d)) (q (w 0xe4c3bc4d5f87ce 0x56418081089ac3 0x17443af4d6382a6 0x359e0db86269acb) (w 0x1fb26b4c94f0e9d 0x1df26b5cbd10ae2 0x9246364d6d97da 0x1e2448e874e98db))) (q (q (w 0x2fdc3ba491d95ba 0x8c2554d6f8e9a 0x6dc66c4025804a 0x1bc460786ec99b3) (w 0x27be0db89ee981f 0x303a6b8c5d111b1 0x2c2c5954d739132 0x35d63e087830d6a)) (q (w 0x1f626bbc5db11b1 0x1bca518c7591462 0x72634186b70392 0x1e2a341cd250f45) (w 0x1e0a692c7d303a6 0x7943484d7983a6 0x1e0a348c7a30efe 0x1a6a6bdc69503ca)))))))))) (q (q (q (q (q (w 0x35e43784d7d83ca 0x35fe69286f69af3 0x360637881c50da5 0x1b3435781c10dd1) (w 0x360e0e586a28383 0x1e0a4fbc1b713ed 0x78c35d4adf95be 0x6dc27f4d858f16)) (q (w 0x35966b287f09b0f 0x282a6c4ca3b0db1 0x35f43e94d8b8222 0x2bee0db8afa9afb) (w 0x351435b81df0d2d 0x1dfc2bb878a9a8b 0x1b942ed8c0e9b1b 0x35e43e04d8f8dea))) (q (q (w 0x1f442ed87589b23 0xb1415f8c969b27 0x271620c89c49b2b 0x365e3bf857b0f11) (w 0x36663d0857b0f89 0x25726cdc38d0035 0x1bfa6cec419083e 0x130c4e24d9f8912)) (q (w 0x2ec46cd4da18826 0x23d43ab4d9b836e 0x368e2ed875691eb 0x2f465e88d6b0f51) (w 0x1fb26d2c9ef181d 0x11e41724da789d6 0x36ae1528bf69b53 0x1bca6d6c08f0cf1)))) (q (q (q (w 0x13ae4f786f909d6 0x36be3d385db0ea5 0x36c63f285db0ebd 0x36a26d9c1cd09d1) (w 0x17c42d585ad065e 0x36d64f786ec9b53 0x36de3f385db0ec1 0x27f26dcc5db0d11)) (q (w 0x6dc28049fd804a 0x360e0e28d829b77 0x35ca6dec3950035 0x11143e44d7393de) (w 0x1fc5fb4dbf8f42 0x368e6d187c49b83 0x1b3c3d4836716e5 0x36225b9c77f1836))) (q (q (w 0x2b6a6c4c1b711b2 0x282c3764dc39aa2 0x269c3584dc58f42 0x269e3bf87af0d9e) (w 0x35926e3c3d71081 0x189c6458c1d19fe 0x37260db83431086 0x227c44e81dd1839)) (q (w 0x13646e48b729b97 0xe5400d8bb11162 0x272c3f84b73836e 0x272e0db88d90fa6) (w 0x233403b82991935 0x2a1c40981bd07ae 0x23361a181e70252 0x233465a8aa90d61))))) (q (q (q (q (w 0x1dfc53984d302ba 0x210c26c87a30f42 0x23360db84e10686 0x13644e589b71ac9) (w 0x36143e949b7836e 0x272c42888d89397 0x22c426c8d75136e 0x6f46d6869a936f)) (q (w 0x29cc0ae844707ae 0x23643e984d30a02 0x149a554c1b709b2 0xe9c28e829b06c6) (w 0x89c5f684b90886 0x1d5c27f85010642 0x1f343c187c10f8a 0x1e641e58aa90e2a))) (q (q (w 0x210c458885109b2 0x36b2221c1b70686 0x29cc6be81bd07ae 0x2364269878b02ba) (w 0x25d225cc1b709b2 0x22c042829f0536 0x89c48c828b061a 0x1f143ab82490642)) (q (w 0x1f0c3e687830f8e 0x21443cc84430972 0x26dc0f381290956 0x14346e18469119a) (w 0xe5400d8bb116e6 0x354445883431086 0x5f43134443836e 0x2f4445883431086)))) (q (q (q (w 0x33fc36a417d836e 0x13fe0db8cbd0fa6 0x32bc60e8c57113d 0x13fe45884fe8a4f) (w 0x29c423485271b11 0x13fe0be88b109fe 0x1f343e08bef0f91 0x13fe0db817d09fe)) (q (w 0xf2c36d87ff0da9 0x11a427784a502ca 0x272a277c3f91b12 0x3624277846914e2) (w 0x1b4c0ee87c089df 0x13fc6e584ef0f06 0x110c26c88b102fa 0x6dc4d787ae82fb))) (q (q (w 0x2aa2277c8b10f4e 0x4a425588510972 0x210c27789b703ce 0x110c5e88d511162) (w 0x14346e1846902fa 0x23c06744b98686 0x21cc38b8d7b032a 0x21741f583d70a02)) (q (w 0x2a1c22281e70252 0x1f043e48d7514e6 0x110c0be84b90f42 0x6dc45884d91aa2) (w 0x2fb 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(13,11677712430),(14,70427603630808318149271692),(18,14429577351),(21,15637995687),(27,517963990832963606),(47,12953460790),(72,6457072074813548388382),(76,932325396946477086),(79,5903674262249538740366),(84,932341339932188702),(87,927837191354318991),(88,117658348617879),(92,869293696008462390),(97,1094492920844198035),(100,9187293788211378331784),(113,282270278373146871828672757766),(115,64079857652130375701569672),(116,8117414157133615882380),(122,14362820694),(130,716156463526002742),(135,74961997827600058634412180),(137,2596440612436604687426136234516505),(153,1094492921246490777),(155,436896998114123801),(189,102265185861787),(190,5030639291295021836676088103952443),(213,3578812482531904110606),(219,95),(224,7084261378817700397089),(225,86871888756769),(228,86871620321313),(235,711654513232846881),(237,864776900026572833),(240,7084198295981418356761),(246,963876433935130769),(259,118210788909194),(260,94018043199622),(261,98416089710726),(262,124804368777350),(263,14905419600110310195234),(264,92918531571846),(265,95117554827398),(266,99515601338502),(270,876498424257900584413914808362),(276,11275657350),(277,11678310534),(280,15637733510),(284,900821639964467334),(294,10994736874783114616842),(295,737845512785097024938428432422),(296,1085496716369977517),(303,837765199746654346),(304,1053944579064430763),(305,1053937981860438154),(306,1053944578930204810),(307,1053944579064422538),(309,16616688737389691836617105506075492358),(317,8855504605810728960144),(330,71335294263840300300902575),(339,4722911454161436672017),(359,1080969475564880016),(360,35667370430758769427669039),(363,4353697344012589121555),(365,4722659247084745785361),(370,102266662445202),(371,133053390684339),(372,133052988022930),(373,132506923532405),(374,133053390676114),(378,121510196502728),(385,15839207605),(387,132506923532469),(404,1117025212967813320),(405,136349642924089),(415,136352328261784),(416,117657945956491),(438,247606446115881701997610811420),(474,584374196584054767858239045771),(480,2434136767347830231678982132613144),(486,17115838912022843758725403590038470662),(488,58337349238422802915295372),(495,73450951463253438006657212),(507,133055337078985),(510,12175328513094859710474),(518,316949525873647335261576888346),(522,9150670556726954680518),(528,8154384215269987958920),(533,33249039131134402605867025),(548,927820695659610193),(550,133055739748507),(559,130307765969102),(560,941365585442832528),(561,131955422773392),(562,1085497268139139241),(565,1080969473349263407),(567,47152055005101508593631263),(568,12470512453668838203410),(571,87418892345390),(588,2596388618048186549767325564010527),(589,118211594543305),(595,968389381894381715),(603,136349643120727),(609,129206173704365),(612,1094492369276207272),(627,3579078195460010385430),(628,508960090381475872),(629,4868169530805406426142992715341883),(630,3579078210303417303057),(632,4464404830053214715921),(633,481935193410887691),(634,463918595744325646),(635,391843406298734606),(636,355810211233259542),(637,14429085719),(644,194621209395299),(645,544971292731129894),(646,1917155),(647,1982691),(650,33853944681719847509622818),(651,133605831139541),(660,1058460275534569670),(671,8375371309099063795754),(684,1639371844329504812),(692,1121528812594897041),(693,1099010266178748588),(705,21270122678718304475098229727021170720),(708,7711315536895384674336),(717,1121528809910419486),(718,136905037152437),(722,136905506914492),(730,1094498968695120058),(738,105563720646689),(739,481917598943272974),(741,16644980855),(752,302093943945625702691460816978),(753,133605830860978),(759,136905507012792),(781,1085481323139948679),(785,7711671320714378879023),(786,29922832695026112912244742),(794,14351864145614343323654),(795,963884133267914886),(796,2312442300355490579888528234397714),(797,14942159955973048975366),(798,14315123789751604543522),(799,11053922031468704976763639736124109587891098009634),(800,2150183021712667094620374800023562),(801,8854874055127276634144),(802,3187043),(803,16711614645),(804,16712097976),(805,11031603344631304355874),(806,118211392823431),(807,2711851),(808,963869287847886934),(809,3837386685927263756335),(810,1080992017566744744),(811,711649014735487006),(812,38689795628729639025369120),(813,1121529913046384852),(814,80273610948710),(815,15052993570294320398402),(816,1089951383434608754),(817,896308694488260742),(818,12507189738243388162054),(819,132505379938449),(820,1080944184179867760),(821,702641815480746012),(822,132506923376816),(824,13466420430076284846086),(825,4464643554371925901368),(826,1116972981198831736),(827,1058459725644046478),(828,1053922586415644778),(829,391843406298734618),(830,414381198463688735),(832,128655343607866),(833,927847086958428193),(834,98968060395688),(835,136904768299161),(840,927847086018904097),(851,684627416971264024),(857,8855432564711244300430),(866,396364600662482975),(867,136904768495785),(880,4243165518152532975645),(881,133605428265141),(895,118211594535112),(896,133606502006965),(898,80273610948662),(900,837749804301860922),(902,864771402066083904),(903,927821796849270862),(904,133605428469948),(905,14315123807345938333762),(907,80273610948698),(909,80273610948704),(911,594269251760900024081905549337),(913,436896997308817433),(915,1085496717242679497),(917,130306356682952),(919,1099010266178748593),(921,8375353294700285845542),(922,1121528814205788361),(926,1053874751619325966),(927,968390482010407062),(928,118211392749703),(929,128651115585590),(930,532362277339296377109201248282),(931,8855220848243717447730),(933,716158662817660982),(950,1117010367815032890),(969,963835197752107030),(986,1085495067438227601),(1020,783705507583754289),(1021,968361341193633816),(1022,133605830910133),(1024,16107815023),(1025,78622665596944),(1026,113813011112078),(1027,3948067152569081397327),(1028,396364601467789343),(1029,16107552879),(1030,4058499894839557218321),(1031,4722659247634904252433),(1032,35667370426252419142180911),(1033,128107534688406),(1034,3468397745861227175958),(1035,74960263716537147117281302),(1036,1117024659184681049),(1037,6420237140058287759494),(1038,132505379938511),(1039,1058459725644292241),(1040,436879402505281550),(1041,102261426741275),(1042,9150301215920327696438),(1043,4722915986902954598494),(1044,121509726724252),(1045,4722911482203211235383),(1046,118211460325511),(1047,116562259992721),(1048,954876934080757899),(1049,1085464278830661662),(1050,4058747597217511890986),(1051,4464621008333423632416),(1052,29319808824925078294028319),(1053,8855139778499468304443),(1054,4464621025928226742289),(1055,954876934013632657),(1056,118210788794503),(1057,15704998011),(1058,16644751479),(1059,16108044399),(1060,544983387358937113),(1061,409860003831472142),(1062,3579078213603831308302),(1063,16643973207),(1064,2031735),(1065,36574359938868021761269782),(1066,4722659249833927507985),(1067,486447590205251631),(1068,436899197540114461),(1069,1094477525801844870),(1070,118211527385238),(1071,36574359983911165934223398),(1072,481918149437308975),(1073,3468235601431167705102),(1074,118211795427475),(1075,102266997989522),(1076,16375980203),(1077,132506923630800),(1078,136905506832562),(1079,132506923581642),(1080,12952387614),(1082,105563720523806),(1083,105563317870616),(1084,117570471175457090184601610),(1085,105565599572026),(1086,12885958746),(1087,707150362641645626),(1088,6862904954082770862138),(1089,6825826795254442287142),(1090,6040182823),(1091,1053944573828915243),(1092,5866722219609308266574),(1093,117660630048832),(1094,117658348347422),(1095,1117010368217661497),(1096,136353803870262),(1097,508933149326360590),(1098,136352327532601),(1099,1117010365936230430),(1100,136350046019614),(1101,7084265876919165763648),(1102,136352327721024),(1103,16643973216),(1104,136905506963634),(1105,136905372819625),(1106,968388282987126926),(1107,62871226962395530910769183),(1108,16712098024),(1109,136350046101534),(1110,16644964481),(1111,132504909906065),(1112,16644571265),(1113,16644055094),(1114,7932928698149116207240),(1115,121508719665298),(1116,62871780463815627174445190),(1117,113260301770782),(1118,133047752777811),(1119,837755299443515453),(1120,927847088032440384),(1121,9187577560621528006842),(1122,8633787858466026315806),(1123,16711852201),(1124,85768349671451),(1125,16644055142),(1127,923333041904107668),(1128,118211795402899),(1129,1117025214578163880),(1130,4722911454162711928864),(1131,1085485721589465289),(1132,576525630670856271),(1133,128654538301536),(1134,129206173802669),(1135,131955691233424),(1136,4501487472134567878682),(1137,517946946456313882),(1138,6494024117452704669832),(1139,136352328261805),(1140,75264192425049314269954192),(1141,132506923434160),(1142,7674750867052342616200),(1143,1085496717980852429),(1144,4353949547791886106646),(1145,35667554893671714754256918),(1146,272379151208892998393530802207),(1147,16711852216),(1148,2028448957264014187361744988487686),(1149,36876591452328371157786674),(1150,36876480744838482845556778),(1151,936862532081139847),(1152,4501523500931586908202),(1153,515045623493308057539496787994),(1154,4353724365610353369110),(1155,132507057684680),(1156,806209208243904534),(1157,851250702679736352),(1158,72846488431803294284185632),(1159,1116976274834137143),(1160,9150639005139001606187),(1161,134156593627341),(1162,4353895502947090292758),(1163,133605092409491),(1164,4058747597217444741134),(1165,129207784038539),(1166,62266763971506925524615215),(1167,4722911454162376327200),(1168,132506923581610),(1169,4722659249284775673885),(1170,1121531013564604623),(1171,136905507037410),(1172,134156593750236),(1173,7084261359569871495198),(1174,644075223075119146),(1175,36876591447815424003498039),(1176,4464643520833666670617),(1177,4353949547791953354774),(1178,4464548966684519170080),(1179,15839494325),(1180,292188609947429303470743019567),(1181,58336906516558436010918024),(1182,129207784546474),(1183,851250702679670816),(1184,927828394320977935),(1185,4722911475606074622008),(1186,6442836007),(1187,1117025764334076084),(1188,1121513418626924701),(1189,1080959577744744497),(1190,436899193714614286),(1191,1116998270905163831),(1192,680108418610380838),(1193,72846488431799445993488416),(1194,114363102093451),(1195,968390482010407111),(1196,614090801897490815151675752504),(1197,1058463574136578253),(1198,1117025214578426056),(1199,4169256924873861890073),(1200,4722875425365692899360),(1201,1121528813937369295),(1202,118207903088787),(1203,936862535503847583),(1204,963884683359764680),(1205,576523981403512926),(1206,864792845294567576),(1207,136905574187208),(1208,1085496717980688557),(1209,936862535235395735),(1210,2028404386284037923462673126735878),(1211,58337054090517623562469515),(1212,330775730749548494280787476455270182740006),(1213,4169459582458443063313),(1214,4353895502396998934550),(1215,14362271834),(1216,64383048328715367900954771),(1217,134155184119965),(1218,508942495779250208),(1219,136903225057464),(1220,133605831188693),(1221,8670987639222433071242),(1222,553978492321464352),(1223,136905573867689),(1224,16712106153),(1225,648548036309671951),(1226,783705503623798799),(1227,131953878589552),(1228,118211594018951),(1229,544997684231815238),(1230,544971293066723360),(1231,1062978719843991756),(1232,1085497268139204777),(1233,114912791191690),(1234,968375634912002185),(1235,5030547671035995252082891863580704),(1236,355801964828901393),(1237,3468253615829677219862),(1238,4722897968105995878491),(1239,4722915988552020713566),(1240,1085495067505270953),(1241,129207784562893),(1242,936862535235395729),(1244,132502963724445),(1245,3468343687822224572433),(1246,1058462474557808840),(1247,3357699267022003896351),(1248,4501415414540529975325),(1249,1058466872939839676),(1250,132505983885488),(1251,4464503914743112024095),(1252,9150670556727424483535),(1253,1053947876122378273),(1254,75264634813603872468910150),(1255,9187559541273404022956),(1256,74962330125735402235445422),(1257,136904768495769),(1258,14430126215),(1259,4722884457306845331515),(1260,136902553567369),(1261,8892199941622528737425),(1262,55616491349509745386070151),(1263,7896138802688328556678),(1264,7084252339176946802713),(1265,35667370430758769427931215),(1266,72541378784904789392359454),(1267,129207381745837),(1268,932356186828890247),(1269,1121530463809020113),(1270,98967590600758),(1271,4501419935184131153951),(1272,1058460275534078091),(1273,136905507045596),(1274,113257147588662),(1275,414381198463688733),(1276,4501415413990170116127),(1277,3468253628474060939289),(1278,64987437370481044064665735),(1279,1099010816068944045),(1280,134155184070837),(1281,8892389113697733558444),(1282,828750302635163671),(1283,132506990280809),(1284,4722659247085215547417),(1285,409860003831472150),(1286,3579091739248066830368),(1287,436866758121570326),(1288,8854982152512510246959),(1289,4722915982503632887863),(1290,579418205149367337196844482586),(1291,1117025756146180201),(1292,3357699264821437128733),(1293,133605831123122),(1294,1116991675178483832),(1295,869296444452053111),(1296,1053956675907190982),(1297,11744493598),(1298,103916332540050),(1299,1058463574068936843),(1300,1099010266179010764),(1301,1053937981860438159),(1302,16712081601),(1303,40546382799059404216483635499561623578),(1304,9150161588389833080926),(1305,711654513434615946),(1306,6862598652675005603862),(1307,130302598029450),(1308,932356186829086859),(1309,3468402267056396263453),(1310,4243233079294843084879),(1311,7896143326083259367563),(1312,8634040111179429937352),(1313,134155184070813),(1314,14430027799),(1315,1085496717980844236),(1316,851247403742085146),(1317,36876480744838482845556810),(1318,1117025764669620397),(1319,14765433011),(1320,481935193277063238),(1321,936862535235526815),(1322,35667554925223303713710150),(1323,698105774689484831),(1324,136903963140277),(1325,4243174525901812154442),(1326,544757697290793403921059741836),(1327,124806650757288),(1328,1062978719844114637),(1329,8634008583232654786698),(1330,4464621029226963197977),(1331,8117409653533988520083),(1332,62871485144761566481203340),(1333,16712073429),(1334,129757137445021),(1335,302092130261716851470801526863),(1336,118211594150041),(1337,14832697501),(1338,14765400237),(1339,8597011493599558443158),(1340,932325396946477110),(1341,133055337103558),(1342,1090000867968008396),(1343,508942495779258400),(1344,129207381631133),(1345,132506990485703),(1346,132506990485680),(1347,118210788843673),(1348,133605092925590),(1349,1085495067505336465),(1350,1121529913046163637),(1351,869298643206905995),(1352,62871706699349633019265160),(1353,851282595832750218),(1354,1067481768171782315),(1355,132506990739537),(1356,1085497266528559277),(1357,6789163015433339715729),(1358,1085497266528452713),(1359,7084346957107501006992),(1360,131951999442974),(1361,869296444452053046),(1362,409845160357371918),(1363,1058459725174284427),(1365,8892393620597372199057),(1366,1121529913046393045),(1367,680096872194629658),(1368,129756399468732),(1369,1121529911972421813),(1370,53199119357155448965939336),(1371,9187573053173408563387),(1372,134156593365165),(1373,7600896314764337471503),(1374,134704336044232),(1375,927828390495969310),(1376,9187500971938058436776),(1377,134156190752941),(1378,968388282986668167),(1379,1085496717578248403),(1380,133055337062601),(1381,114363102224523),(1382,134706416214162),(1383,8596714223584733315110),(1384,35667112000674960324632598),(1385,1117025214578155693),(1386,7342335626572483805222),(1387,7932816107058786025568),(1388,98416425255046),(1389,1094498968359354514),(1390,7600923336362504347663),(1391,864774697849143329),(1392,1089970077414260850),(1393,1053944573828923439),(1394,70726661885388345387114522),(1395,134154647208092),(1396,6789122481387425939603),(1397,837768498281513018),(1398,8855274904080005603375),(1399,9187577532581632344216),(1400,122406174417886809864421391),(1401,64987621946012021447401622),(1402,810742502202212376),(1403,810742502202261534),(1404,864790096045736000),(1405,4722803382616336891921),(1406,963875878675734592),(1407,121510397894802),(1408,7416311777694326096007),(1409,136355616514221),(1410,129207784399021),(1411,1080977169931051089),(1412,1116978479696125980),(1413,1116976276981891161),(1414,132506923630768),(1415,968389932053233811),(1416,136905507045564),(1417,63229100056630),(1418,435806883542358030672054009992),(1419,968389379210018962),(1420,1085496716369961130),(1421,1085496717980590253),(1422,8892141388778314014750),(1423,7416311777694326096017),(1424,133051511169054),(1425,436884901741330463),(1426,136905036882101),(1427,4501537039220810170433),(1428,3357663238224448061471),(1429,436899747295928345),(1430,4243246590093725286470),(1431,1121530463809020081),(1432,16712097961),(1433,134156593750204),(1434,8929192522157701841096),(1435,116010960453811),(1436,1053941280395296874),(1437,1099008064873668765),(1438,136353804386393),(1439,436899197137412125),(1440,128107534762190),(1441,963857191876878359),(1442,66497856829283426775498896),(1443,8892199937224012447774),(1444,1053956125748215946),(1445,98967590625448),(1446,927840490828922958),(1447,7711662356395339276303),(1448,129207381893308),(1449,113254932537383),(1450,128655343706227),(1451,136905372278937),(1452,900812294585450633),(1453,66497856833787026402869393),(1454,6789217058629136621704),(1455,1085480223561449648),(1456,927828388281180175),(1457,1121526065225236665),(1458,4243233079294842822703),(1459,1982583),(1460,15704383535),(1461,85765866643483),(1462,510087517066062495681774043183),(1463,4243237584543737667631),(1464,4058499894839288782865),(1466,4243215040154167599151),(1467,963853886832238615),(1468,134156257861819),(1469,517946396499173398),(1470,4464548966684787605536),(1471,810742502202245213),(1472,98967590600800),(1473,54408008319310177917214753),(1474,544755279439118145865691332752),(1475,517946396499173414),(1476,711654509138894875),(1477,6862891406993494630427),(1478,117657944973335),(1479,810742502202146832),(1480,98967590600806),(1481,1089999766509469807),(1482,460561452497193961191765311535),(1483,136347495292967),(1484,1085495067438088337),(1485,391843957598109727),(1486,1226677109833320969141501487879933566155636742),(1487,869298093987987513),(1488,1116978473857392668),(1489,4722659249834464370713),(1490,968367938397724810),(1491,9187311814154826997899),(1492,134703060787329),(1493,355810761995763743),(1494,3468280645673778593809),(1495,85768752554011),(1496,128656685785135),(1497,8855301948225745174700),(1498,4868293345967603203088656224075916),(1499,9187406391946964574286),(1500,4169428061659769200654),(1501,118211594313875),(1502,4464580493531110973495),(1503,8744693534779314937998),(1504,644064778452729887),(1505,3800470679781707800623),(1506,391843957598208031),(1507,129206509478058),(1508,1085496716705767594),(1509,113257147531311),(1510,36876296268389996135407695),(1511,963817603619627039),(1513,1094498968627724434),(1514,136905506693301),(1515,1049431081818857606),(1516,13825335343),(1517,1753207),(1518,1121528812259319953),(1519,102264246067216),(1520,1121530463808463001),(1521,8966081495708564373561),(1522,7637672709877644050571),(1523,16711590041),(1524,56826044448500371395133588),(1525,7083941572658568880154),(1526,544971292731113504),(1528,16242262139),(1529,1058470171474780360),(1530,432393395131113498),(1531,463901001410535438),(1532,128651115626587),(1533,1089999766509543502),(1534,8854941606369753817102),(1535,128656685883470),(1536,1053912689468506191),(1537,131955220668463),(1538,1116971876787626000),(1539,74958714054896727640891424),(1540,1085481872895901865),(1541,7600923328665922953231),(1542,475423383093905320340380647456),(1543,8634004054889317974046),(1544,1080949679992332315),(1545,74959230563730791508213790),(1546,117660630130774),(1547,8928656510228959256602),(1548,38690090632500386365440029),(1549,927827290380263451),(1550,136349911801884),(1551,3579060199205053390874),(1552,117653784223767),(1553,66497856833787026402918545),(1554,53198971783200660266270860),(1555,102265185853575),(1556,837719562094108699),(1557,66498483964537087903039633),(1558,8117346603139205382289),(1559,55617266144289887205113992),(1560,8117382631936224346265),(1561,1121529913650028701),(1562,6789217058629136621718),(1563,1085481323140030609),(1564,842259452384034912),(1565,62870046285209169762017416),(1566,508942496047685664),(1567,4722915988552020656222),(1568,55616823422429918951276689),(1569,7896102763995906252934),(1570,8633652752125667172406),(1571,10604175390),(1572,136905506594969),(1573,3948013091778883608607),(1574,8154420235271450837128),(1575,131957099815024),(1576,1117005962520567865),(1577,9150395803062139101241),(1578,7859141725703172726920),(1580,810742502202245148),(1581,103915124400186),(1582,1080962878159519856),(1583,7600761173241754034209),(1584,70728027219221609805037674),(1585,116010960494771),(1586,1099011914909302969),(1587,3579078225698190778397),(1588,851283145991282856),(1589,864778000343506977),(1590,3947959048583220944910),(1591,864776896872423488),(1592,837722309396783126),(1593,864793391291850816),(1594,98967926169768),(1595,128105185681579),(1596,1089970077414260855),(1597,974963),(1598,6862891410292029530143),(1599,133056611958907),(1600,4353823444802960932895),(1601,1053948423730757738),(1602,1116963084520243294),(1603,124807523311784),(1604,869293696008462448),(1605,16643973210),(1606,1117021362931589240),(1607,1053944577990287390),(1608,1099010266178789557),(1609,136355146326136),(1610,15704481894),(1611,98967590600794),(1612,6862837367096501084191),(1614,128655343706166),(1615,8855491099955487432747),(1616,102265185591326),(1617,136351925067834),(1618,5829603520688892936218),(1619,16241868923),(1620,864774697848676383),(1621,711652310518341665),(1622,102264782938136),(1624,133051108515864),(1625,12483256374),(1627,9150422813660022513722),(1628,7121294487350735511648),(1629,8854874055128015036448),(1631,8855364976074700480550),(1632,72542633163501801642131488),(1633,869295894763380881),(1634,73147133381172415805235314),(1635,9187573047673702678696),(1636,1080992565912625264),(1637,66800715464475091397607563),(1638,56220363697737690618519574),(1639,1058470170803527819),(1640,113262180917326),(1641,8560244127685135614088),(1642,58337459990950886725853323),(1643,7674777874904198037638),(1644,702593979610554390),(1645,8855401009271242760281),(1646,7121271974300937879709),(1647,4464630033127280664598),(1648,133056611369071),(1649,13825335392),(1650,128653330341916),(1651,15704383578),(1652,702614320642777113),(1653,14428987415),(1654,4169459582458711498769),(1655,15705161839),(1656,12483256422),(1657,9003105611885281968296),(1658,131953878491194),(1659,16107036768),(1660,133053390217312),(1661,1117024663345430617),(1662,1116958684795871261),(1663,3948017612972643278877),(1664,7121289990348245041297),(1665,896282853884354658),(1666,136355548954735),(1667,864778000075071521),(1668,7084387477404552478753),(1669,1080944184179867759),(1670,1094496219781808306),(1671,105561371533376),(1672,133054732394574),(1673,7084234350619175419937),(1674,837749804301860987),(1675,55616380669045303061651592),(1676,48362825755862776908226697),(1677,6641602569793717756041),(1678,133605092925618),(1679,56825306493165181198278796),(1680,105565599522880),(1681,711654509541597217),(1682,1053947873034772511),(1683,864777996719628321),(1684,58034269170230913495998497),(1685,7084387480704832512033),(1686,62871558931738411075223692),(1687,66497856869826268782346380),(1688,1053922586415644783),(1689,475425195965792621507152969750),(1690,1085496712611577990),(1691,1117025212632244424),(1692,1117025214511046829),(1693,8892389113697934983342),(1694,113262180819002),(1695,963883582840430656),(1696,1085484072322023622),(1697,128653464559646),(1698,83572547919905),(1699,47153494035810483368894497),(1700,936862535571259531),(1701,7859263322892843270280),(1702,596758434229898198144056254608),(1703,4243016880121228550169),(1704,133605092483219),(1705,8855121781696299016225),(1706,118211594166431),(1707,9150269678076404564000),(1708,9187577560622266056856),(1709,1094492921246892232),(1710,8634008583782410600586),(1711,118211594559689),(1712,131952066560058),(1713,64078972100324597892792456),(1715,70376932425838),(1716,1116998270905221177),(1717,1080992567254704207),(1718,74960263297668294092652576),(1719,837701419749728270),(1720,4722911477254536683575),(1721,41210814463258700029264646244158554171),(1723,4722848424660730241079),(1724,864777996384026657),(1725,864770299802632225),(1726,1053921484755968033),(1727,1053947876525031457),(1728,711654509071835169),(1729,702645109115854879),(1731,576514084792107040),(1733,3357573164031870754841),(1734,1053955575388168256),(1735,1053955573106606110),(1736,105563720204321),(1737,974944),(1738,1085466478122246234),(1739,113262583472192),(1740,13825335386),(1741,128656686456943),(1742,1117025213571768520),(1743,995413729444741320),(1744,1085496717645291693),(1745,974938),(1746,38884097444314884068488553973481619515),(1747,72544182802608279392100431),(1748,75264635376617605081604282),(1749,4169428061659701846030),(1750,70728027169676516144496746),(1751,13825400910),(1752,15704449130),(1753,4169401060405050335257),(1754,510079053256871386294971383867),(1755,16107102320),(1756,79172823998480),(1757,576514084792041504),(1758,10671079470),(1759,1080977166776877137),(1760,3800385093794521276433),(1762,7600770169994372972566),(1763,118210990121095)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e1436a81c50de5 0x3c42d841e798d6 0x35ca221c4a915b6 0x110a25cc3431086) (w 0x136428684b908d2 0x5f60be88b10686 0x1f1c2bb8c8b1acd 0xd0c421817d0f42)) (q (w 0x210c6d2417d9162 0x143422144b98686 0x22640e9889c89df 0x6b60db81ac89ff) (w 0x149e07e812502a5 0x1c5a3ccc1b7164d 0x1d144d347ff80c6 0x1d160db86011836))) (q (q (w 0x205436183671825 0x11a4254810b1a66 0x2e24300834309a6 0x338c61f44d3836e) (w 0x18040db87d91162 0xca436d48158f82 0x10643a28a3b09d2 0x1bfc234848909ca)) (q (w 0x1d160db88b109b2 0x1d5a414c3c31051 0x1f343c186d31832 0x205441488b10e8a) (w 0x1e841948cba8e8b 0x139420c874509a6 0x136441486ff0912 0x35a194c8151162)))) (q (q (q (w 0x5640ca88e71766 0x6dc5ec8dbc89a7 0x21ce65d87a08e8b 0x297a466c6011acd) (w 0xacc1ef899f070a 0x156c393866d1a72 0x6dc5ec88010036 0xf7c14c893e934f)) (q (w 0x32ec2ad87270cda 0x269c46687a10f06 0x138c45884d914e6 0x21440be88150652) (w 0x26de10c83888653 0x13924f7c60113dd 0x20a437f8d9d0912 0x1e0c0ee86d29553))) (q (q (w 0x1d1442888cd15b7 0x205419488b118d6 0x56c6a28d128e8b 0x297c1198235058a) (w 0xf7c1c28197070e 0x267c1e487270cda 0x138427181bf0ab6 0x22c43008c84832f)) (q (w 0x20543a281971002 0x2c9e0db817d0652 0xe5442e84d302a5 0x35ec6bc8129006a) (w 0x65c5398b2715be 0x6fc0be88150e8a 0x11e4433417d8652 0xd0c2868b410b5a))))) (q (q (q (q (w 0x5f42db85ed0c92 0xbfc46e83888653 0xd0c4148ae705ea 0x134e24486490b6e) (w 0x1d163c28a7f0fa9 0x205631786330f19 0x6dc3a28b070a02 0x351468987848a03)) (q (w 0x18c2358501164f 0xe1418081730332 0x6d4493833b041a 0xe54543812f0036) (w 0x14060db8479062a 0x2dce3e08a0b0de5 0x42c50589e51b89 0x21ce0858b7310e6))) (q (q (w 0x27963e089ef0de5 0xcc44938c3314bd 0x140443989e51a0e 0x29cc29583e91026) (w 0xca45a0846909a6 0x17b44c8864909b2 0xeda0bec17d0b6e 0x23d43e2432986fa)) (q (w 0x363c25c87a10f8e 0x134e28685ac8973 0x14063d1862b0f5d 0x21ce5c0862b1439) (w 0x1f4a47ac2c3057a 0x6c12489110c56 0x1f024f2c1b70686 0xa425b9c7cd0c56)))) (q (q (q (w 0x22cc046822713ca 0x12e445588cb0a02 0x366c1c6801b10a2 0x13bc234838f036e) (w 0x12e61a1817d09b2 0x2db2277c8ad1199 0x214427787c1071e 0xe3400d8aa91806)) (q (w 0x13be0db834302fa 0x156c1ef87270791 0x1be44cd86f4919b 0x266c3d34aa98dfa) (w 0x6cc04687af0f56 0x2aa60db8aa902de 0x1f343e4899b0f89 0xf2c282838f1552))) (q (q (w 0x12a425284430216 0xe0c46683430036 0xe3427784e309c2 0x266e0db84b902fa) (w 0x214430084eb1b69 0xb944338b5c89d7 0x16b430183de9553 0x7c401a87331552)) (q (w 0x89c29186b5197e 0x1bc43ab87c51b66 0x1e843e687c10f92 0x11a423c838f09d6) (w 0x300c1e488511336 0x138c2708383119a 0xe3400d84d909de 0x6dc1a1817d0972)))))) (q (q (q (q (q (w 0x12e608881ac87bf 0xcbc52f8ac30a19 0x16dc32489911b52 0x5f61a1817d07be) (w 0x1dfa1efc32112a5 0x20a46ce44eb98be 0x20ee41d878c89df 0x6dc3008165145d)) (q (w 0x1dfc46c878a9337 0x1a940ea86c2945f 0x1fc20e0c1c11b06 0x6dc41346c391b2) (w 0x1a641138688904f 0x2db65dd8b169553 0x10aa5ddc4891a19 0x6dc518442b836e))) (q (q (w 0x6be0db81ae9463 0x1dac3bb8d710e99 0x203c34b4bd18efa 0x13460db84d097df) (w 0xd7a609c4450fd9 0xfe46094c1984c6 0x304e0db842f085a 0x25e24c5c5051315)) (q (w 0x89c3b049798642 0x26445774c1b8fce 0x2bbe244848f1566 0x25e261fc4e90ef1) (w 0x315e11389798a46 0x2b024bcc9790ef1 0x249c324898f1586 0x1ddc6bb87749583)))) (q (q (q (w 0x1dac3b7887b18bf 0x1dba635c17d0e9a 0x1dc43be862b17a2 0x18bc62f4bd182fa) (w 0x31ac5e88a2d0ef2 0x1dc43a6876b0ede 0x13bc61f4bd182fa 0x1b2c0ee876b09b2)) (q (w 0x139262fc17d0ee2 0x1d9c4148c5f1b3e 0x32dc5064c5f82fa 0x156c5418197150e) (w 0x5f4539876709b2 0x6c1138979036e 0x1df431585d1072a 0x138c53989a70ece))) (q (q (w 0x25e60db817d0eea 0x19b41cb82b318b5 0x1b9c0e98c3f119a 0x13644bc87670ed6) (w 0x138c53984e10e9a 0x5f43b88bd118be 0x1b9c55d894c92f3 0x1dbc1c6801b071e)) (q (w 0x6dc0be86cb0ee2 0x5240cc49a792f2 0x33442e805118b7 0xa3c14c83b701ae) (w 0xd4293870900c6 0x371c27481d10d16 0x2aec6d986ad03e2 0x1dd4113838f0dce))))) (q (q (q (q (w 0x233400d87790afe 0x1d343b584d9071a 0x1384271877117a2 0x269c1c1817d14e6) (w 0x2c424bcc1b712f2 0x25bc18a855b1216 0x20a436581dd0c92 0x21ec3b385b70ee2)) (q (w 0x14ac6848c3e9217 0x297c32485ed0662 0x242c5398c33131e 0x249c2db877109b2) (w 0x16dc414896e9217 0x2b0453949a7945a 0x25e42db890b134e 0x5f60be876b17a2))) (q (q (w 0x1f32485c08d035d 0x6dc4dd46c38d86 0x218e0db886292f3 0x269e36c81dd0f15) (w 0x1eaa4ddc11109f1 0x1082560cc51130a 0x12ac1ed8021004a 0xa6423583110216)) (q (w 0x1f9c1908227123e 0x108645888510fea 0x20dc5e8c4e90fb1 0x2b0441484d90842) (w 0x190e32187588843 0x6c2778ac10842 0x13646cf839109ca 0x10860db882902fa)))) (q (q (q (w 0x79a275c4eb0f45 0x5f42108c3f8726 0x13942778cc08843 0x1dfc41484d91b3e) (w 0x5f42108c3f0f0a 0x1f6441b87d48843 0x1f2446c87ec89df 0x33bc5ff8626987f)) (q (w 0x164a313c1b710a2 0xa64085885d1026 0x6c37b891f09f2 0x35a62fc1b70722) (w 0xd423c8dc70ffe 0x217425486b503de 0xa8408581110d2a 0x1bc448f84f90532))) (q (q (w 0x22c41c98c5f11b2 0x6dc1c8801b14e6 0x108445886270d86 0x1ce2313c17d10a2) (w 0x30fa361cac10722 0x19643fa47ff906e 0xe4400d84ef0ffe 0x22c426c86270d86)) (q (w 0x13be0db885102fa 0x13bc3ab8c450ea5 0x2842277c8b110a2 0x9740bb835f05a6) (w 0x1af423c8dc70cd2 0x13e408581110952 0x1fd2313c8370df2 0x189c321465997a2))))))) (q (q (q (q (q (q (w 0x6c56083930cb2 0x136427788cd0722 0xde453984e109c6 0x13be0db842102fa) (w 0x174460081d3181d 0x74c37e46278d06 0x74c37246438fb2 0x22c431346598eb2)) (q (w 0x5f41c986590c86 0x315c3ea462789de 0x1be2361c5d10fa2 0x1b0c0e98d2718ae) (w 0x23341c8801b17b2 0x190c32c85d10c4e 0x138427184ef0726 0x1084458817d06f2))) (q (q (w 0x233466044ef836e 0xde427084e309b2 0x5f451787850efe 0x13bc44e87831162) (w 0x6dc4d646278842 0x334399891a8d87 0x1e34291828f0532 0x89c361878b032e)) (q (w 0x1c3456e80630f12 0xe44293801b1182 0x17146838dc7006a 0x29cc31381bf0726) (w 0x1e443a78785113a 0x22c40be84ef0f06 0x1ad20cbc1b70842 0x1d5a210c6bb0bfa)))) (q (q (q (w 0xe2c0cb44ef8e86 0x2ac44ae419782fa 0xd6445046278ab6 0x5f45778ae70a1a) (w 0x2b9a3a1c1970b6e 0x14346cf88a118d2 0x20a40cb85b702fa 0x230652f8cc68fff)) (q (w 0x19244c883310ffd 0x1d0e0cb85b70e86 0x297a3ffc52d0b19 0x2b9c1b983771322) (w 0x16dc0be88291b3e 0xe2c0cb8743124e 0x5dc0cc474382fa 0x371c0a4814b0416))) (q (q (w 0x22846ac82e31026 0x19242b5850d0502 0x16dc1bc85ed0a56 0x26140d586f88297) (w 0x11ac4a0891d0e8a 0x204c00e810b0b8a 0xe4c0ae81870322 0xcc45d9801b06be)) (q (w 0x151c52f839105be 0x263c0a589270ac6 0x200422f8649062a 0x29cc2db85ed0a56) (w 0x2adc1c581b706f2 0x65c3a184e309c2 0x328c4ac414b82fa 0x1dc10f829682fb))))) (q (q (q (q (w 0xeac0d883110532 0x6dc0d84187836e 0x65e0db85028323 0x13520d5c1b70365) (w 0x6dc27e41b1836e 0x87e0db849e8367 0x1272140c1b70941 0x6dc26b445f836e)) (q (w 0x10b60db842c893b 0x10ba214c1b70851 0x6dc506442f836e 0x12860db89aa893f) (w 0x296a26ac1b71425 0x6dc4eb44d7836e 0x6e0db801a89fb 0x25aa281c1b71475))) (q (q (w 0x6dc49a456b836e 0x1d160db883c8e87 0x2df241ec1b713f5 0x6dc24c48cd836e) (w 0x10360db840c8933 0x44a48ec1b71759 0x6dc4d74113836e 0x24d60db8ccc923f)) (q (w 0x28523c9c1b70f25 0x6dc2c14959836e 0x18bc51687f2836f 0x25ae1c786fa8b07) (w 0x17044c7c9eb0c15 0x1b1e29686c69357 0x1b924d6c161035d 0x1d324d7cb8d1686)))) (q (q (q (w 0xf2c10f49d7972a 0x28361e7842e93f7 0x28462af84c30b21 0x12242f8896d0b5d) (w 0xfd4214496d8b72 0xf3c10f4a138c32 0x10240048b16843f 0x285621e843b07ba)) (q (w 0x28be0d68a0b1715 0x64251dc38d0035 0x18641464a5b80f6 0x2b06675842c956f) (w 0x66a577c3950035 0xe4400d4b4380c6 0x13ee27d849c96fb 0x12ee25d84bf0cbd))) (q (q (w 0x1e3a25fc38d0f1d 0x1dc0c84b8b871e 0x77e0ef880e971b 0x6425cac0930879) (w 0x2f4603d8bad83a2 0x17cc2f8852b1579 0x30062208dba957b 0x229ac8130a69)) (q (w 0x36c47c410d821a 0x8b413540db890e 0xa3406e80470032 0xbcc0c881af051e) (w 0x2a6200cc3ab0752 0x23400c40478ace 0xc5c1b183a481bb 0x90c123863b041e)))))) (q (q (q (q (q (w 0xa3c1468221044a 0x8961c98ca68443 0x26c3d6857f1ace 0x18cc5b38171037a) (w 0x79434f83950e92 0x1bec0df81dd0dba 0x23c330426b83a6 0x199c06742f3812a)) (q (w 0x54c0818189090f 0x30fe2b98d668c77 0x329c31d8c458fe6 0x6f40b98661005a) (w 0xe543a4826b05e6 0x1a7c3198b670726 0x1afc0ee86dd03ca 0x6fc0e986fb03c6))) (q (q (w 0x18cc5b38d6684d7 0x18ee3a487f30ae6 0x121e0a38103090d 0x138453986671a59) (w 0x317e2bf8d6698af 0x18ec2438c570335 0x5cc1c98395194e 0x49c179866100c6)) (q (w 0x1b7434f826b0246 0x7740f286fb0d7e 0x9ae0df81d303c6 0xbce31584b30365) (w 0xdec0c7893b15c1 0x18bc61f418f86fe 0x9ac5c5448796ce 0x330c1608ae08c77)))) (q (q (q (w 0x51c0a48101019a 0xb1c24387f29277 0x53466a44878f1e 0x1d2424380cd0066) (w 0x1440bb8ca7097e 0x1a7c35f878f00c6 0x12fe1968ae0890f 0xaec5c5c2c102b6)) (q (w 0x56a634c93b019a 0x1b45c54c6b865a 0x12fa5c5c6dd0312 0x2e2c1db84bf8666) (w 0x7c0c78c6900da 0x3bc24386610046 0x1b7434f86bf0f1e 0x121e019815a831f))) (q (q (w 0xedc1bd819315c2 0x2b825c5c06d097e 0x2e2c16080c516ba 0x2e2e36e806d097e) (w 0xdec57082c11849 0x2e2c49d819906fe 0x5bc0d5493b8dba 0x30961c183b69717)) (q (w 0x4041e84c69897e 0x31a405e82c115c2 0xdfc62d8cc287a3 0x63c49d83d100da) (w 0x71c35f869f0dba 0x18ec37d81cd03a2 0x63e135878f037e 0xf2442e82f30f79))))) (q (q (q (q (w 0x1fdc06b84410832 0xcdc26c8491029e 0xdfc661819f0332 0x2b821e8c2bb00da) (w 0xf4425f81011536 0x6640198cc48c77 0xf4425f863b02a2 0x64c6808ae08c77)) (q (w 0x2b8249dc4bf0202 0x54401980c519ba 0xf4425f863b1276 0x7440e3869f0dba) (w 0x1e3c0df838f0df6 0x250a1e8c18f04d6 0x1ef425987e9142e 0x3340288661004a))) (q (q (w 0x1fcc18a814f01fa 0x1104179463b8fee 0x285e03b81aa9277 0x48449d815d01a6) (w 0x136422684a90f7a 0x199c06b444d8346 0x11340a781030c76 0x330c19b87f70c56)) (q (w 0x1d8c15d806d06fe 0x62c6208ae0889b 0x2b8231dc4bf06f6 0x18ec1db82c1186a) (w 0x1a7c36e844d097e 0x1e3c0df81d1038e 0x25ac1e8818f04d6 0x25aa0c7c26b0f1e)))) (q (q (q (w 0x1e3c0c786bf039a 0x2340d5418f84d6 0xf460498c3a84d7 0x66a226c631187d) (w 0x1f5a25fc06302e6 0x2b34307418f831e 0x5dc1bc825d06be 0x359a31dc009194e)) (q (w 0x116453e496b97e2 0x1fcc2ad88eb08b6 0xa6415082a30d3e 0x143c2a74a7d97e2) (w 0x158c65382551537 0x18bc0894c3597e2 0x31062b98cec9877 0xa8c14582270fd1))) (q (q (w 0x15cc1c587630f1e 0x1d8c0ab8b7698d3 0x1dc0c8810b1592 0x10f4181830907e2) (w 0x2a0c306894710d6 0x63c2ad8735103a 0x2ddc63487f296ef 0x1384120874906f2)) (q (w 0x1fda5bbc25914e6 0x622c1c62b0b06 0x1ca43cd87e114fa 0x10ba634c61f0c2a) (w 0x298c21f4c8580ee 0x322e220874294c7 0x326e097812d0e19 0x1452657c5f91acd)))))))) (q (q (q (q (q (q (q (w 0x134218cc3190646 0xc0c2f8432389b2 0x32d62cd86fc8a2b 0x101a2acc6710ab1) (w 0x13c51b46718826 0x7e251bc43b01a2 0x259e271841312ce 0x4a40ab80ed0211)) (q (w 0x12a2084c1fd14e2 0x3409688cf01da 0x11fc6aa415782e2 0x2e02084c10902ae) (w 0x22d20abcaf90c66 0x1094200821301fa 0x4240fc81fb00e2 0x2ea40ab882d12ce))) (q (q (w 0x67c0748cd680e3 0x11fc58b410989c6 0x10ec2098a7483f3 0x20b40fc80090156) (w 0xc645b741f9855e 0xe4c3a7887b16ea 0x1e243c5878f0d5e 0x9a420585810e16)) (q (w 0x2b8a0fdc50f1242 0x7e40fd86330726 0x9e4490810901ce 0x9c400d8071008e) (w 0xf2401c8157055e 0x161c2878ba9105a 0x17c440e852b0a5a 0x1c614c86490be6)))) (q (q (q (w 0x159c2f68ba902ad 0x7e639a852b0213 0x18cc1d183670da9 0x1594181815683f7) (w 0x1c411981f90792 0x16342f589ff1162 0x8cc0fc83c90aca 0x1c64588071103a)) (q (w 0x164c2c8852b120d 0x1c6458881d00e2 0x20543ea86310f09 0x2372038c07103fb) (w 0x55c25280470862 0x24a418184890c1a 0x17042f889910ab6 0xe5a13cc1fd1162))) (q (q (w 0xac19d829714e2 0x17b424484a5086a 0x9cc13b8377008e 0x26442f882ff02ae) (w 0xc660fe88b10b82 0x1e243c78b750e9d 0x159c18c860a8747 0x17c44c882ff02ae)) (q (w 0x1c40fe88b10b82 0x1f5c5ba87588633 0x18cc1d1440b8fa2 0x122430743a38816) (w 0x1d3a205c8b10b82 0x1d622f5c78f16f6 0x17ac31987d716f6 0x2f9c0558a148bd7))))) (q (q (q (q (w 0x16141c98157174e 0x21ec3068ab90722 0xc542f689910bd6 0x12a44ea810b0be2) (w 0x143428b83190816 0x7f445885c104f2 0x1c603883c5078e 0x2c94306837702ad)) (q (w 0xc662c5896284f3 0x2b2c132839104c5 0xa4c167440b84e2 0xc66458840b0632) (w 0xbfc4c882731695 0x1b8436a440b8be2 0x1e3a2c2c6330fae 0x21ec2c286cd0dc2))) (q (q (w 0x159c13982791622 0x161626c85c1042e 0x99400180a313bd 0x14b413c426184c2) (w 0xc4ef45eb8b1e 0x17aa318c2631456 0x29cc2c2826113d6 0x21f40388c1508aa)) (q (w 0x7f418c881d0b82 0x18cc3c445859162 0x9cc30946e18fa2 0xe4431846138ace) (w 0x17042c2861304c2 0x22c403881fd103a 0x14ac204896884c3 0x16442c98acb0aca)))) (q (q (q (w 0x17c417f8b4a8b0b 0x9842c281fc8c27 0x98645880710632 0xc6630689910c25) (w 0x256c1e4458590d2 0x1612309c735103a 0x1c445886130b82 0x98613081fd0ab6)) (q (w 0x1e2a2c2c58b0bd9 0xe8a309c7d30c66 0x18cc5fa43a3862a 0x20cc65a463197d6) (w 0xe542e28b890c62 0x23dc4c483a30036 0x30542ef860b14e6 0x21ec286887d00e2))) (q (q (w 0x17042c285c10bd6 0x22c422a84510792 0x11441e485c113d6 0x1b321d1c8b108aa) (w 0x7ea2c2c6151382 0x6fc2c286330c46 0xe414b81530036 0xcec43d80050452)) (q (w 0x162c169886701e2 0x10cc18a82ff04f2 0x228c2f685af06c2 0x29cc244849111ee) (w 0x24a42878ab10aa6 0x17041d189210ab6 0x1154228887d0792 0x26c20fdc2611162)))))) (q (q (q (q (q (w 0x14ac52042798a5a 0x23ac2c885930aca 0x11c17f81568747 0xe8c2c38b628b0b) (w 0x17ac084858c8bd7 0x7ec13c80710b0a 0x18cc3a741099162 0x161c2f946318eb2)) (q (w 0x24dc0238156902b 0x102420988338c22 0x143c2968a3f1242 0x205439a858d12d2) (w 0x7ec1d181090c92 0x7f413088b100e2 0x2ea419885f480e3 0x1f5c319878e8213))) (q (q (w 0x22c413c858483f7 0x55c5d4860f0be2 0x7f45ee88330ace 0x7f2130c0711162) (w 0x2cba40ac07108b2 0xe8c15f81571752 0x7f40388bdd102a 0x97c49048b59162)) (q (w 0x28fc209850f0812 0xc0c59289690c92 0xae40ab88b50e6a 0x205413083a3057e) (w 0x22c403881fd17ba 0x55c5d48514916b 0x2f7440a8591057e 0x1456458807103fa)))) (q (q (q (w 0x28ac519835f072d 0x12a404e80930136 0x12242c382f7146e 0x17b42f88be713b2) (w 0x180c0ab8a210792 0x159c2b2855b0c12 0x22d40fc8a730a2a 0x7f45ee881504c2)) (q (w 0x1e8a038c8b100e2 0x7e6038877f0c66 0x91612582450ab1 0x16aa125c6330d99) (w 0x98645888a118c6 0x141c30c86151799 0x156615f81568a2b 0xabc159859d02ad))) (q (q (w 0x1d3a2cec1fd1162 0x35a240ac6af022a 0xd9c471432b8656 0x18641e78428916b) (w 0x6f41ca80ac8853 0x18c418f8b7a815b 0x12a4085887b0d6e 0x233e31980f514e2)) (q (w 0x1adc3188ad10dc1 0x233a483c6330c2e 0x233e23684690726 0x185c3c589390f11) (w 0x12941e5801b0c32 0x24e439386fe9273 0xe5446787810e9e 0x11b423481fd00e2))))) (q (q (q (q (w 0x1c9c4838938919f 0x42c1ca801b0dfe 0x12a453880710c62 0x24e60048406920f) (w 0xe4c4338da10aa6 0x1a142ad892910d2 0x14b42d7850d05ee 0x192445485b70b56)) (q (w 0x22c44b1c07103f6 0x21f40fe8469119e 0x16345418ab0919f 0x17b453d860712cf) (w 0x22c4454848908f6 0x9dc33388e892d3 0x167430586110b82 0x7f44b4858d0b1e))) (q (q (w 0x2cd423d459d9162 0x27cc30585c108f7 0x7f42ce852b00e2 0x161458848e99162) (w 0xf2420c847b0c92 0x14ac29688e90912 0x22c40fe80710b3a 0x22c4130864888f7)) (q (w 0x98452581fa84c3 0x14342e0848914b2 0x14b41e481570dc2 0x7f430c86150a56) (w 0x161630983f91162 0x22c4454851503f5 0x156c30985850dc2 0x11ec2ab85670aca)))) (q (q (q (w 0x20ca23dc87d03fa 0x291c20884130ffe 0x145645880710a9a 0xf3c13b8a9d1659) (w 0x184449b8c1502ae 0x184c2838619120e 0x1b842cb850f0a2a 0x7f4458847b12c6)) (q (w 0x241c4038c148b3b 0x21f42ce84410fff 0x143c28a86130dc2 0x22c423d89630b2e) (w 0x1ffc43e459d83fa 0x143c28a86130dc2 0x22c423d89630b2e 0x16742968a9703fa))) (q (q (w 0xfe419181fd1162 0x233c30a85150c26 0x258c2cb850f10fa 0xc8e0fe88b108f6) (w 0x155c2ad8a6f0c25 0x11ec4b186e10646 0x186430a88b110fa 0x2b1c252432383fa)) (q (w 0x1a5c319868c88f7 0x154c12883188a2b 0x9462e08a130ab6 0xc6630983f90851) (w 0x199c37083cf04a2 0x7f443e88b10882 0x16ac51e81fa84a3 0x184c28683c90912))))))) (q (q (q (q (q (q (w 0x1b84290852b0c06 0x164c4e2859111d6 0x7f415c88b104a2 0x98452a81fa84a3) (w 0xf240ab85c114b2 0x1594309850d079e 0x1484295852d0ace 0x164c2c888eb0dc2)) (q (w 0x22c40fe86190c2e 0x24a418c86e084c3 0x98422086670b82 0x6c28a82b904a2) (w 0x21d443e808d00fa 0x946458832303fa 0x7f445889ab0ccd 0x159c2b2858484c3))) (q (q (w 0x16444758b410aae 0xc660fe80710b26 0x11743338d9f04c1 0x6c28a82b90632) (w 0x21f460a808d00fa 0xc8c0fe807110ea 0x159c536407184a2 0x341c0e5878484a3)) (q (w 0x18c2130c87510ee 0x17cc19c887710c6 0xc8c10b859b00e2 0xc6645881fd0a5a) (w 0xc8c0fe8b5704c1 0x164a18cc3191162 0x14ac22e81090ab2 0xc6445881fd14e6)))) (q (q (q (w 0xc8c13081e70b8a 0x9445f381568213 0x7f40f382610212 0x42618c88b10646) (w 0x55c52c884b10f5 0x1c445881fd04a2 0xc8c43a81090632 0x92c464426190fa)) (q (w 0x92e0d7887d02c6 0x21d4084807104c2 0x17b445842618646 0x92e539824a8853) (w 0x22c40fe84290a56 0xc8c43a810900e2 0x1c4125442984c2 0x98419188750212))) (q (q (w 0x29ec2368c1480e3 0x2a0c26183f509ae 0x170426c887d161a 0x170c0ab82610c06) (w 0x10a42db81fb0632 0x7f445880710a56 0x30544b38a7a8213 0x180c2e084d708da)) (q (w 0x1c429581fb0c0e 0x22c421485b703fa 0x1364084861307f2 0x1c60fc887d04c2) (w 0x17dc2e981099ace 0x2b845c88d3102af 0x3400580071672 0x17b42b382790b86))))) (q (q (q (q (w 0x22a4435858d0be6 0x17dc2e98d6683f3 0x2e4469888a115c2 0x2c00386851672) (w 0x159c2ad8a5f001a 0x7ee0fc852d00e2 0x1a14450815715c1 0x2484698867914be)) (q (w 0x2c0038b4b1722 0x7e42968a5f001a 0x1c45b3896a82af 0x2484157801b16d2) (w 0x16441388b110a1e 0x55e0fd8157008e 0x35ba0fdc07b035d 0x28cc60c41fd8e7a))) (q (q (w 0xe8c2548393174e 0x161c57384890722 0x29645928a730ab6 0xbdc10d81f90a56) (w 0x55c2e185f105fe 0x7045c68a148497 0x2da46b341c18b36 0x42c0e083950036)) (q (w 0x29cc24483a30952 0xbfc10d80710c1e 0x161c2e185f116ce 0x31fc29585650792) (w 0x55c5f3824b0ab6 0x17ac416830303f2 0x55c2e185f105fe 0x29cc57341c183f2)))) (q (q (q (w 0xbfc0e085a512da 0x55c2e18be70be2 0x55e0fc852b0a5a 0x17140388dbb0f09) (w 0xd842e28071074e 0x7060ab84590882 0x30320fccdbb1701 0x23dc40e424b870e)) (q (w 0x7060ab81c1062a 0x1e143b889230da9 0x159c558426180e2 0x110403881f908aa) (w 0x20720fcc4590b8a 0x7e213cc4551292 0x20720e0c1570382 0x7060ab81c1118e))) (q (q (w 0x1dba0fcc8c90359 0xbfc2f84319945e 0xc621d1c5c30647 0x12a44d7431999b2) (w 0x30040fc44298216 0x17c424483310852 0x20741d182790c1e 0x70410d85c30b36)) (q (w 0x55c22c85c500e2 0x2dfc2b3860a8383 0xd84038824b09b2 0xbfc18a85c51322) (w 0x249430785f108b2 0x7060ab81c109b2 0x7e629684650be9 0x2e045398b831b75)))))) (q (q (q (q (q (w 0x116422a832300e2 0x182430381f90882 0x92e2ba87d283f3 0x1f040b2899b182d) (w 0x9e63ac86d50ee2 0xddc13c81db1b75 0xd8430381f9070e 0x7e6220845900e2)) (q (w 0x115449289eb1561 0x156c55841f983f2 0xc8e492898e84f3 0x136419141f983f2) (w 0x267a0abc15703f2 0x1ce20fcc54d0822 0xc8e6778bd91636 0x18421d1c5fb1acd))) (q (q (w 0x159c4908da104e6 0x2ae41bb82e484e7 0x16b45f38bb701f2 0x19242db8d590b56) (w 0x36bc6b3442982ae 0x1622232c07102ae 0x1e8c3cf804709d6 0x13640a58a5f1676)) (q (w 0x2c444f983030a56 0x228c32488a90b6e 0x33bc2ad80710a1e 0x24a226bc15708ca) (w 0x14562ad854d0ce2 0x2d3429682b31619 0x248412d85150b86 0x2f6439c84d70646)))) (q (q (q (w 0xc8e0ab846519de 0x3342232c9271a21 0x2c441818a5f06ee 0x119428788a30c92) (w 0x119619181570ab6 0x1194286842917f5 0x28220abc1570646 0x21e40d643238396)) (q (w 0x1dfa214c1c50102 0x193c12644d798a2 0xe4c377424d87fa 0x145622c859087fb) (w 0x36ea2acc8451acd 0xb406a458583ba 0xff407a4097812e 0xe2c07a43fd979e))) (q (q (w 0xff61fe87810b13 0x1e7a2cecbb302b5 0x136424f45eb98be 0x184e01181528beb) (w 0xb406b80d50312 0xfe42bb842a8c63 0x15de07e819a8857 0x3d2327c02907e5)) (q (w 0xff46dd46e18722 0x1ee42ee875e8e73 0x1e7e56582628e7b 0x1ffe317844f1b75) (w 0x1cea403cbdb1acd 0x1b0c3d84833930a 0x218e15183228d87 0x261239cc4df0e71))))) (q (q (q (q (w 0x20cc3c0487587fa 0x16245f183fd0b12 0x15cc5ed8cae9067 0x1ec439d858900e2) (w 0x1cea419c8330f7a 0x20ce419831510ea 0x3d4419838b0f01 0x273a419c0f50722)) (q (w 0xb2433648758436 0x223c4868ab10cce 0x1c41fe86510b86 0x1834308848f0f02) (w 0xdcc41987bb0ab6 0x2672164c0f50ca2 0x13c434948778642 0x1cec5ed85ea90f7))) (q (q (w 0x115413c45eb8dc2 0x1ee441987bb0bd6 0x1b8439d88070af2 0x1ce41bc86d08bd7) (w 0x1ecc22080f50f62 0x17e43d845eb8bd6 0xb222f5c7bd0bd6 0x21ac12a82370716)) (q (w 0x20cc3dd892111d6 0xb2607a850f0dc2 0x201a1cdc39b0619 0x1ee22fbc7bd0bee) (w 0xb262f585f70592 0x1cec164857d0f6d 0x15e46b342c98dc2 0xb241c580708bd7)))) (q (q (q (w 0x199c43d42c981ea 0x164a2fbc3fd121a 0xeac34982990cce 0xf2429783fd09e2) (w 0x223c29685ee8d27 0xb2441987bb062a 0x223c2fb45ef8b12 0x2ae458885bd0f7e)) (q (w 0x1eec3aa83770ace 0x1e0403882c91066 0x3d41c8873b0b12 0x17dc2b286928dc3) (w 0x16f432887bf111e 0x1eec3aa85bf0b6e 0x1e0403882c91066 0x3d41c8873b0b12))) (q (q (w 0x3dc23e42c98dc2 0x2f6c36145f78912 0x1ee42bc858900e2 0x1eec164860d0ab6) (w 0x3d41c8873b1066 0x14b629688a88593 0xdcc32885ef074d 0x1e0437082c906c2)) (q (w 0x3d41fe858900e2 0x16262be88348593 0x18422f7c31f0619 0x11447c46518ab6) (w 0x140c33e80e1090a 0x6b40d78015081a 0x36ec6c383e102c2 0xc74100864a808b))))))))) (q (q (q (q (q (q (q (q (w 0x89c1d58589049e 0x1e3c2fc878282c3 0x12bc258865e849f 0x12be26f89f687c3) (w 0x1c2281c3990211 0x714491464b871e 0x5d40bb8668838b 0x1df419087668cbf)) (q (w 0x1b0e2bc81088d27 0x1b863e4816f0ef1 0x1d8c3c788370fed 0x1cee65487848e73) (w 0x234a3aac07717ed 0x359a3d8c2170ace 0x329c6b347b38bae 0x1c41c88b670f6f))) (q (q (w 0x1ee63f4856f071a 0x1f2c505816f09f5 0x9d42a4826489f7 0x8c4132c2971596) (w 0x2b1421d85930b22 0x1ee43f984590572 0x422118c09d0722 0x1efe2be87b996ce)) (q (w 0x1bec3bd83f509f5 0x10ec65387bf071e 0x1fa4118801b031e 0x13ee03d8daa8463) (w 0x28b43fb84b30fad 0x63c39c87f28f7f 0x177c1c783950036 0xe5428789d0900f)))) (q (q (q (w 0x177e40383930bbe 0x17aa403c4b31b0d 0x2d9c2ef87ef18fe 0x1c41c983950036) (w 0x15fc0ab45df871e 0x25d41cd88609067 0xa6c14f80850116 0x1fbc124828b1232)) (q (w 0x1dec5b387e10f36 0x9cc203429b844e 0x2484501854d00b6 0x143c3f4829b0ab6) (w 0x20cc3c787630726 0x55c21383950036 0x9ce2ef87f7071e 0x1fcc2b980710f6d))) (q (q (w 0xe5400d839304e6 0x1622139c38f16ce 0x1ee214dc3a9068e 0x15bc3f443478732) (w 0xe640388b671ace 0x1bec0b787ca8737 0xac13245df84e6 0x2e6428a843b087a)) (q (w 0xae22c82b9013a 0x2572132c3990d85 0x1fbc2ad8a8308ca 0x1164213843d04ca) (w 0x1fcc015801b0732 0x63c5e08b670736 0x1f2c3bd82730df6 0x2d9c670850284cb))))) (q (q (q (q (w 0x100c12d85548d87 0xf24432866104b7 0x1d0447784ab07a6 0x4443de86bf0a1e) (w 0x63c0d6867b0216 0x1d243b182730df6 0x177c13986fb00f6 0x1bec0c785df035e)) (q (w 0x99434f86c304e6 0x9963bd839b0fe6 0x7e2361c50f1241 0xa4c475855b0a1e) (w 0xd1a3dbc7f30d86 0x1eb43db801b0afe 0xd1c5c98d66868f 0xe64038839b04ca))) (q (q (w 0x2ca43e5426596ce 0x6c13986fb031e 0x311400d4347871a 0x1e3c3eb8583071a) (w 0x1b121cdcb6704ca 0x10f43de83cb0f7e 0x1ec34f84590462 0x1d8c13986fb00ee)) (q (w 0xd1c3d6838d0036 0xe6c132878f0ef6 0x8c42ef81ae8463 0x1dec13986fb031e) (w 0x12403a4231994e 0x9ce0c7890a84cb 0x8c21a3c4111521 0x143c667439b8716)))) (q (q (q (w 0x1fcc27487ad0806 0x1f5c566860d0ab6 0x18ec12e84d906be 0x63c1bc817717e2) (w 0x2c7a2c1cca70012 0x8dc43545df83de 0x17e464b463b91d6 0x17e463446c595c2)) (q (w 0x93a3bdcd11011a 0x329c3bd878f8716 0x1eb61c887488ef7 0x329a3dbc391194d) (w 0x257c3b147bf8716 0x185406e47ef831e 0x1fbc65847f78c3e 0x20ce03d80188fdf))) (q (q (w 0x1bea41ac4f90035 0x137c2c246fb844a 0xde431d86dd0882 0x156c4f3861115c2) (w 0x1f2c5f88ca70c2a 0x5843f445858fae 0x187c30a836906d6 0x29f43f085390686)) (q (w 0x329c3b187d703a6 0x156c3f9896117e2 0x1f5c0e98bf10c2a 0x1edc00d86fb1536) (w 0x295c3de416197e2 0x1984566882d06be 0x1f2c0e9877b06f2 0x1d8c36e85830fae)))))) (q (q (q (q (q (w 0x44c6584763994e 0x12a453387bd03de 0xd7c56c80f901d6 0x1a7c3b1800502ea) (w 0x183c2ad87f3089e 0x2fc430e84410c22 0x6c2c18ca706f2 0x74c3e586150f6e)) (q (w 0x58436e87d70df6 0x1bec0e986151b76 0x40436240eb8fae 0x7bc0ac81550066) (w 0x65c085813f0d7e 0x7ec18a869f035a 0x2fc430a89e70756 0x74c3db801b14fa))) (q (q (w 0x58436e87d70df6 0xf541f9413f994e 0x2b843308531006a 0x40407e85c90792) (w 0x3142ce45318206 0x6740d186610c62 0xde40f7853114ce 0x160c688869f0fde)) (q (w 0x156c3f98273089e 0x279c308860f0ac2 0x1edc00d839917e2 0x329c1bc87d70df6) (w 0x1f2c266813f0882 0x3ae07581610dba 0x4fe5f883070b09 0x10ec41785c10e71)))) (q (q (q (w 0x3444308860f0a92 0x1dc04683610d3e 0x1fcc00c83a91882 0x74c0758241027e) (w 0x1edc00d8a7d0df6 0x2fc430f86150732 0x1f5c3f0879b0e52 0x1eb2075cca70f1e)) (q (w 0x329c3df824f14fa 0x1f5c30a8dba827f 0x10ea0b0c0eb09b2 0x5842208273925a) (w 0x15243f984e91a22 0x1f5c5f8861f0ab6 0x6c09f80eb09b2 0x104c13941618482))) (q (q (w 0x2ddc41484e51562 0x2fc4653861f0ef6 0x90400d813f0f96 0x1bec075860d091e) (w 0x329c1c8816104e7 0x104e3df824e82c3 0xd841b783a9049d 0x329c09f861502c2)) (q (w 0x113e30a893e82c3 0x3ac4c886031535 0x1fcc570873917e2 0x6c22088eb186a) (w 0x5846538bf10722 0x1f5c30a8dbb0732 0x1ce20b0c0eb09b2 0x180c2f84531964a))))) (q (q (q (q (w 0xeac2988739062a 0xe4400d813f0c2a 0xe640b08ca701d6 0x23ac336827881d7) (w 0xdcc07587f304f3 0x1e3c5f88ca702c2 0x113c13940eb994e 0x2fc42ad8413027e)) (q (w 0x4fc3618bf0827f 0x9542b18a9a827f 0x8dc5d985f282c3 0xe6409f8c350596) (w 0x1fcc39c841301d6 0x104c1cc801b027e 0x3ae0c78ca70722 0x2ba09fc9850f91))) (q (q (w 0x662057c667103a 0xc84486418f82ea 0x1f3212acb250f9a 0x6c2f98273906e) (w 0x2ecc1128d91049e 0x8dc07585f90f92 0x5843df87b70596 0x17e43ab8bf1194e)) (q (w 0x199c12a416181d6 0x344212ac6151b2a 0x1f0c30f861501ba 0x3ac2fc87150f2a) (w 0x89459087b70036 0x37614c87bf049e 0x37440e850f1a99 0x1844599848f04aa)))) (q (q (q (w 0x329c6c881610ab6 0x1efc127822517e2 0x37607585f90eae 0xd841bc8d810751) (w 0x329c30a829901ba 0x17e43df824f044a 0x2dc434a40dd81d6 0x58619c823f0066)) (q (w 0x325c12ac3310be5 0x32c42878b050bf2 0x37458687c910c6 0x1edc00d82251642) (w 0x1d5c3df824f0c2a 0x329c5f880eb0bf2 0x1f244318cb10d0e 0x2c845f88615161a))) (q (q (w 0x3743df824f044a 0x17e43ab87b70036 0x166428d433181d6 0x89c30e861f0626) (w 0x42c2558c208827 0x2c8419885210826 0x1d5c3db801b044a 0x203a198c0eb0bf2)) (q (w 0x14544cf44138c2a 0x156c227c8eb08b6 0xc842098695027e 0x143c19887cd1b22) (w 0x8943db801b17e2 0x17e43ab87bf049e 0x17e43e280dd01d6 0x10c42a6413f81d6))))))) (q (q (q (q (q (q (w 0x156c475850f03f2 0xcc609f80dd17e2 0x36441398a6b17e5 0x62139c50f0f92) (w 0x9cc688808d1b22 0x1e543e18bf10c3e 0x1edc00d82a30e2a 0xcc43e482251642)) (q (w 0x1d5c3df824f0c2a 0x325a139c0eb0bf2 0x187c42f445b960a 0x6c113813f0796) (w 0xcc43e4861d0f6e 0x14c607585f90eae 0x954115816108b5 0x329c30f83e907aa))) (q (q (w 0x143c09f80dd17e2 0x1f3430a88631962 0x89c5d58d110a62 0x1f2415187570f8a) (w 0x93c07585f90662 0x2c843db801b0f7e 0x35a06ec273044a 0x18bc37940eb83ea)) (q (w 0x202c6b3413f8df2 0x1f440e686b882c3 0x72c39d42258dea 0x93e68386b70de6) (w 0x1f1a12ac00107c1 0x1f52139c7cb11f6 0x11b4139433199b6 0xda139c0dd0b3e)))) (q (q (q (w 0x122c23f43318662 0xf8611e80e687ab 0x79c2e281771685 0x11243ea445b837e) (w 0x17344134449960e 0x152630087c08a63 0x24444f2862b0ee1 0x140651685008a9b)) (q (w 0x10f22c1c08d16f9 0x224a2c2c43f0822 0x16dc39745998ff2 0x1a5c31586a08b3b) (w 0x198604e843c8bf3 0xd7a0abca2d02ad 0x2152343c37704a6 0x185446a469f8c2a))) (q (q (w 0x34401681f68d7f 0xe4454a40d181a6 0x12cc33941f786be 0x1d9c2ff878a8d87) (w 0xb0419983b68d8b 0x2b6c2fe89a68dbb 0x1ca65fc87c08df7 0xe4c6bc85fd1afd)) (q (w 0xe2c39487399086 0x109c6b547639086 0x1e3e2db85aa8ef7 0x1b72280c50100e1) (w 0x7a425f46dd83ea 0x1e6e2b7885e897f 0x104a153c62d054d 0x18bc0cb4413839e))))) (q (q (q (q (w 0x1ede2be89188f5b 0x19023bdc77b1825 0x7bc31846418402 0x1ef62ed897c8c63) (w 0x119210fc5d9043d 0x73c34f4465945a 0x44e0e68112839f 0x6da34fc5650c21)) (q (w 0x7bc62b41b78c66 0x80610082448c67 0x359a122cd0b1acd 0x1c41d4462d8c5a) (w 0x17343cd43a98732 0x14c631485308f37 0xa6a3dfc1cd1875 0x10a40d7429b8c2a))) (q (q (w 0xccc19680068853 0x1f2e687878a8f8f 0x210a3ebc98515dd 0x89c42447e18726) (w 0x1fce1c588428fdf 0x1fe61bb837314bd 0x2fc4413c50d1141 0x107c58848559926)) (q (w 0x2e3421e485f8c1e 0x20d61c8883490c7 0x24ac372487b8242 0x210c3b1887a90fb) (w 0xaae1558a7e90f7 0xda4020801701c5 0x13dc33d8b9b178a 0x17f43784017874e)))) (q (q (q (w 0x11643cf44f78dee 0x261414c8c4f1372 0x1e7e00d86150756 0x6c48e869b0ec6) (w 0xc843f084f70242 0x21543f987cb09de 0x19ec0ae835f0722 0x2ffc50c86d906f2)) (q (w 0x13dc27788430ec6 0x13da447c5fd0fc2 0x21ee27787e110f6 0x1e7c34a488f911e) (w 0xd7c1c8801b123a 0x1b4c33d837902ba 0x1f2c19088430ec6 0x13dc09088550fe6))) (q (q (w 0x2ffc44784ef0fc2 0x223c3ca801710f6 0x13bc3e5832109ee 0x1fcc421834310aa) (w 0x2fc42cb86150fc2 0xe4442140178ec6 0x18e418682890036 0x18e65f885970c3a)) (q (w 0x18e431285130a35 0x187c144829f0102 0xda41b58b7d0c3a 0xe9c421834309de) (w 0xeac64a87630c2a 0x185408b811d035e 0x1d8c0d684ef0ec6 0x7fc2858702822f)))))) (q (q (q (q (q (w 0x13ba08bc1170406 0xe4c27b411d8642 0x45e08e81171086 0x7fe36c85fd0da5) (w 0xa265f8850d0b61 0xa7e0a5880514e5 0x1a6c1b4c2a11019 0x67c0d0810703de)) (q (w 0x13428685e3053e 0xd7c515824100b6 0x11e433c81770d0e 0x187c1c8801b0512) (w 0x2fc400b82c91a3a 0x2b12312c84306f2 0x13c434d4639905e 0x6c4858bff0c72))) (q (q (w 0xb2468e87630722 0x210c2778bf1002e 0x13dc0ff85fd0c4a 0x1d02278c1170fc2) (w 0x13dc25c84210256 0xb243b184ef0fc2 0x160c0d74625802e 0x13dc421862517fe)) (q (w 0x1a522c1c7630fc2 0xa7c0cf81ef06d2 0x1c5c02d804d00a6 0x6c1af84790482) (w 0x160c1c8887f0512 0xde427884b90842 0x13bc27b834303fe 0x187c08b87e11086)))) (q (q (q (w 0x2fc400b82c90ec6 0x45e1c587ca809b 0x13602682899086 0x2fc402688271925) (w 0xa7e2698bf0809b 0x28ac02980250425 0x2b2c4028ab086d3 0x2ac4416442180b6)) (q (w 0xda421082091692 0x180c28685b108f2 0x2fc400b82c90296 0x1340ae839106be) (w 0x10ea14fc29f1086 0x32521b4c8050e56 0x2ffc046861f1232 0x7dc13a8a2b06d2))) (q (q (w 0x6c27b829f0c22 0xd7c1c883930482 0x2fc400b82c91a3a 0x13bc421804d02ba) (w 0x47608e83a6802f 0x1f2c1b087631879 0x210c00b801b06de 0x14b408e8c9283ef)) (q (w 0xd845f887630c2a 0x210c00b836f0f96 0x58c64b81f7189e 0xddc026839309ee) (w 0x5c1bc81ff06e6 0x5e42183911086 0x1b52026c07f0521 0x59424e407f82ca))))) (q (q (q (q (w 0x5961be86e2823b 0x10120fbc10b0355 0x9cc45e41ff8822 0x34243b842738b3e) (w 0x75c67486b684eb 0x164463b858c853f 0x7e649e855d03f2 0x6040bd804b0345)) (q (w 0xda62e88d6682f7 0x1bb43d0816f0ed5 0x1adc6c58770880b 0x108637987c10eb2) (w 0x16c225ccdb90d31 0x602269c47905c6 0xbbc07144f180a2 0x79a296c3130622))) (q (q (w 0x1e422c1c1bf033e 0x21f437e45b18c86 0x190e349874c8c4b 0x1d843c683210fe9) (w 0x11626f80448d0f 0x1aba0fcc1f9148d 0x1e143c487910e3e 0x1a9453286f88d27)) (q (w 0x1bcc37a86e50dfa 0x1d342ed87748dc7 0x169413f89f28e3f 0x5740f78c2284ff) (w 0x1e7e5fb86f48ec7 0x149a3f0c1251a2d 0x189453f480583de 0x1eaa406c2a30dd2)))) (q (q (q (w 0x3ea42ac6f9011a 0x5ec0ce40fb824a 0x1ebc2bd87ea82f7 0x21f61138c9490f7) (w 0xde43e586fb0d7d 0x210c277836106de 0x45e19081168d7f 0x27cc35fc6bf1925)) (q (w 0x1afa37dc72901ba 0x1a1437d86051322 0x37400b82df06ee 0xc3a342c7291086) (w 0x169c254810b022e 0x1a142d2860f1926 0x5c27782d30c3a 0x1f2a08bc84301ba))) (q (q (w 0xf24190841f16f2 0x19242d383d31926 0x42c18a84a90956 0xb4c30e8313061a) (w 0x143428b884309de 0x37400b81170296 0x45c43e8b7c822f 0x24a208bc84309de)) (q (w 0x15bc3c4441f89b2 0x2cf422f45a78f1a 0x1d7409086f48d0b 0x1bee54985528d7f) (w 0x21f629588a901b9 0x21b243fc42702ad 0x19c417a800910ce 0x192420584270aa6)))))))) (q (q (q (q (q (q (w 0x16dc599855b02ae 0x102e06e887d1086 0x21f606e85b712de 0x52c66889e301e9) (w 0x249c28285450caa 0x1484205861d0c3e 0x264406e884319e2 0x2c4406e85b71152)) (q (w 0xce4460440b81ba 0x76434b433997ce 0x7660ed86d50f0a 0x264446083871051) (w 0x21f406e85b70606 0x374324840b0c12 0x1e34222877e83b7 0x192461983388817))) (q (q (w 0x237458843399052 0x11143bc46558ac6 0x223e1c685c490fb 0x228e01681eb02a5) (w 0x32b40f1854904e9 0x2cc406e48b19a42 0x230417f8648917b 0x76c13f85a5117a)) (q (w 0x18043e641db81ba 0x345245ec1db0efa 0x231e0058007001a 0xf4c40e8d4911ad) (w 0x29cc34f83c89193 0x233e1c6824e8d3f 0xbb20c7c0fd031d 0xe4434048d581e2)))) (q (q (q (w 0x1de42b6877691af 0x56418081528adb 0x58c5c486ca8603 0x3520b1cb6b0ede) (w 0xc7c3c1426584ca 0x30a43ab48dd8d6a 0x23de59888c091d3 0x29ac47cc3d31379)) (q (w 0x109c0ab843d0876 0x241e0ee87d891f7 0x24363ec81e50d41 0x146a08dc11b05ad) (w 0x2302116c22f045a 0x16943248b3105fe 0xb5e2708710845f 0x2782388cc650be1))) (q (q (w 0x77435749119656 0x31ba351c6a30d6e 0x1b52488c91103c6 0x24443c2892383aa) (w 0x2c4c3af46a38d46 0x249665287589223 0x36a495c2490b11 0x12cc22f40db87c6)) (q (w 0x2d42496c79107c7 0x15f428f493786f2 0x9fc117493f844e 0x156c5308a46845f) (w 0x258611e8bd69293 0x27ba4b1c0fd02a5 0x12cc645496788da 0x1abc260874292d3))))) (q (q (q (q (w 0x6f24b5c7910252 0x67a4b6c095024e 0x240318107060a 0xc160b7849c820f) (w 0x20ca4bec4b30e85 0x37413948338542 0x1a7403d86f884e7 0x217e2db885e931f)) (q (w 0x105247fc02311fd 0x15243b8499d903a 0x100c56585528a93 0x1c43158c82933f) (w 0x122c2008d40934f 0x1724d5c4a5157a 0x255420080671596 0x180436940678126))) (q (q (w 0x26c62918bbc92ab 0x16ba4dcc45911fd 0x6f24deca250c0e 0x8ba4e0c173011e) (w 0x21fc0a549c58296 0x17741648b6710a2 0x11cc2dc88c2939f 0x97a461c3c90b73)) (q (w 0x15745088591052a 0x97e2288bc907fe 0x21444e7822f16cd 0xffe1e28d5a852b) (w 0x21424e7cd5f0dfd 0xb244e2cb67138a 0x11e451249d98bba 0x277e2db878f0b5a)))) (q (q (q (w 0x23ec50581bb0de9 0x204c1f6850d0216 0xb24454896f0e22 0x176c14a83430bba) (w 0x2d9c2db89d91b46 0x6ec11249e390a2 0xfb428688fb0672 0x22a44b787111026)) (q (w 0x177416489e3045e 0x27642ed82950686 0xce64288b670b6e 0x23ee1728a251a5d) (w 0x16924ecc1e91381 0xdfc00649df93be 0xe4411849e386f6 0xddc2b386108463))) (q (q (w 0x3741cd87b893cb 0x10a40af86348737 0x12720afc31d0c7a 0x3860b481ad01c2) (w 0xe6c3a4857d0fd1 0x10a60ae81fa8737 0x932118c2310735 0x6c4136803f00c2)) (q (w 0x298a01fc18506aa 0x12ea02dc43f00b6 0x1c45d14061821a 0x18a44a1410d8732) (w 0xf1446441858a46 0x1f456089788363 0x1aa42be86b8849b 0xa2a1cdc39504db)))))) (q (q (q (q (q (w 0x1c4a25dc355073e 0x12fa26dc4db09ba 0xe4c4584107820e 0x18a61cc86b71956) (w 0x1e62354c85f0461 0xe4c13a86ab0672 0x32ac1cc86290736 0x1bc534439b8d6e)) (q (w 0x26d2229c4530b0a 0x18a641783c907a6 0xd42389c9270461 0xa1e16c8b87050e) (w 0x1af23a4c98b0b41 0x18ac31786c1145a 0x1a2403e87528f73 0x1d8431787588fd3))) (q (q (w 0x1ee63dc86b690bf 0x1bf435081d10fb1 0x327c31788869193 0x153600d854d145a) (w 0x1c2443c62f134d 0x221c3e94927945a 0xa142a68070910f 0x2e422a6c0710716)) (q (w 0x1ee40384915922a 0x25e62908b648f73 0x22ac08881550f71 0x28b4459838f0766) (w 0xece17d810b00e2 0x4844d3c38f1155 0xeca4f3c0711166 0xaf4516887305ee)))) (q (q (q (w 0xc4a1d9c0710586 0x89c46549eb8c2e 0x22cc1d989eb93d6 0xece03882d3145a) (w 0x22b24f7c299156d 0x1cbc17e82e70b3a 0xece03883b30716 0x3e42ab853f0b55)) (q (w 0xb9c17285b71622 0x186430a88ad10ea 0x167644380710716 0x27aa2d5c5570a7d) (w 0xb4c25482c90242 0x167451688ab1166 0x3e4078838f0a9a 0x1cbe038838b05ca))) (q (q (w 0x26224fbc3c316bd 0x186430a83c90a7e 0x26264f588b28a7f 0x42c4f3885d0591) (w 0x10540a549899312 0x105464082c8882b 0x164c1f488cb044e 0x18342ab853f1312)) (q (w 0x27dc39782fd149e 0x221c1d982d30c2e 0x167451688ab1166 0xbf6038838f0a9a) (w 0x164c20ac9791195 0xc6229fc8b31312 0xb24090853f14e6 0x3e41db84a9037e))))) (q (q (q (q (w 0xbb446a82f7149e 0x22ac17e823105ce 0x221c2ce8a2d1166 0x1534038838b071e) (w 0x1df2176c3b305a6 0xd4217bc7710c56 0xb4c17683610a9a 0xdbc51682f70c2a)) (q (w 0x1e3a17ec2ed00e2 0x289417380f90a1a 0xbe403888ad06de 0x8c207cc2ed05fa) (w 0xa642c442ed9202 0x186448c88ca85fb 0x28b418cc8b30a9a 0x1ec18c435180e2))) (q (q (w 0x1c451688ab0bf2 0x8c45b788ca8633 0xbdc2ab888702ca 0x140416385150716) (w 0xece18c8071145a 0x1dc06a81f3146d 0xecc439823d06a2 0x1ed428a84590ace)) (q (w 0x1c45168319058e 0xfa44ce43198a02 0x21ca1a8c537078a 0xece038838106fa) (w 0xc66038838f0631 0x2dca29bc5210f69 0x28b445982d91896 0xe2c17b453f80e2)))) (q (q (w 0x192c45588870a7e 0x164217bc071145a 0x20743018873057a 0x28b450d85ad0bc6) (w 0xbdc118850d00e2 0xbde18c850101f2 0x16b440e86030b21 0x1c4161850d1776)) (q (w 0x22cc20a89a08a7f 0x232a20ac071145a 0x186430a855711fa 0x8c40388a2d110e) (w 0x140418c82f70a7e 0x8c420a854d01f2 0x140418c82f70a7e 0x17bc0f9110e))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089733908562725388294),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(11,15704932475),(12,174242850776866923983668606799832529756174),(13,1425454),(14,70427603630808318149271692),(18,14429577351),(21,1085481322133446801),(27,517963990832963606),(31,1360489752121910333479434318603987711279972369),(34,174244844618937361498595620412405403869213),(35,132505111339181),(38,4058639506428005761041),(45,1053956125547126926),(47,12953460790),(48,136129065463146919049809389030130734678022),(51,936862535705043083),(56,1572993),(63,702614324535320603),(72,6457072074813548388382),(75,62870636662092568835793031),(76,932325396946477086),(79,5903674262249538740366),(84,932341339932188702),(86,510079659085119510680716787846),(87,8892285521559649763471),(88,117658348617879),(92,869293696008462390),(97,1094492920844198035),(100,9187293788211378331784),(104,4219216619733198971018831429992583),(109,136128400686889749762659555718424179056646),(110,1982587),(112,4501415422235299274771),(113,282270278373146871828672757766),(115,64079857652130375701569672),(116,8117414157133615882380),(117,62871263855890825760309384),(122,14362820694),(124,128654873993263),(125,64987511238522682488291475),(130,716156463526002742),(131,4462655047742924050855373231497355),(132,105561304514670),(134,292766964819157017),(135,74961997827600058634412180),(137,38689980096168726517506073),(139,15705235579),(141,4353823447002319732755),(142,4501415426636164587549),(153,1094492921246490777),(155,436896998114123801),(159,131951999590430),(165,133605495595214),(171,16712081486),(175,74834913250448031857966752404938782985360821654208518),(176,1080959576671469686),(177,837756402578743323),(178,133605428306101),(189,544750443661998666759114227858),(190,74962256091002296636751928),(194,544997684231733304),(195,29080310734375971270807793811272753174),(199,56826413324833400894414988),(200,17594266599438),(203,576514084523606048),(213,17044175241230),(214,17594266632214),(215,17594266632206),(216,1085485721589457035),(217,576514084792107088),(219,302093037066712476841127903264),(224,1121528812259508382),(225,86871888756769),(226,4722659249284775665693),(228,86871620321313),(231,4538191809096831983633),(235,711654513232846881),(236,105563586428961),(237,16711630971),(239,4722659247634904195089),(240,7084198295981418356761),(243,105563720744993),(246,963876433935130769),(251,83015208484878),(252,1085496717980844212),(253,211686776753045521),(254,1053944570607689742),(255,128656887890123),(256,2271899778879121177442568313651206),(259,118210788909194),(260,94018043199622),(261,98416089710726),(262,124804368777350),(263,14905419600110310195234),(264,92918531571846),(265,95117554827398),(266,99515601338502),(270,876498424257900584413914808362),(271,463919145969901590),(272,1427397433564093841277538068119132134667599886),(274,86871619977249),(276,11275657350),(277,11678310534),(278,4353927053985890902057),(279,16712098012),(280,1982578),(284,900821639964467334),(290,72540936247717698118566006),(293,128650310377568),(294,64983821448313937288486929),(295,105563720712225),(296,132505916514461),(298,16617317561422626556905373725637033990),(301,1058470171138973835),(303,8892389103253648261258),(304,7084387479603508609056),(305,1053937981860438154),(306,4219246330294658346999938901188744),(307,1053944579064422538),(309,355810211166109718),(310,95667713073176),(313,73148645694400096562241586),(314,864793393237540897),(316,132506923270320),(317,8855504605810728960144),(319,136905506914477),(320,531472590289027094),(323,302092128416821739677337133103),(324,15704481856),(330,16174211127),(333,304564381902401096526481186848),(335,711654513232322591),(339,544971291791458321),(341,508942495779127313),(356,1753174),(359,1080969475564880016),(360,35667370430758769427669039),(363,133604958503069),(365,4722659247084745785361),(370,102266662445202),(371,133053390684339),(372,133052988022930),(373,132506923532405),(374,8928773603819270889514),(377,544988887400505424),(378,121510196502728),(379,1085496161714421807),(382,797193762584780842),(384,815239503753166984),(385,15839207605),(386,4501415426636164587551),(387,132506923532469),(401,4722659247085215539225),(404,869295895300407456),(405,136352327991353),(408,594275901996660088556036481046),(412,7986438199),(415,136352328261784),(416,117657945956491),(419,7564079388915934544008),(424,9150670556728632402088),(436,576527830633791543),(438,247606446115881701997610811420),(461,83567246057496),(465,576525631207882811),(468,35738154827808),(473,136352126795905),(474,584374196584054767858239045771),(480,2434136767347830231678982132613144),(486,17115838912022843758725403590038470662),(488,62871780292669494613074056),(490,134706416476306),(495,72846488431799445993480224),(496,576944138164639343426764243097),(497,4464643543925894299670),(507,133055337078985),(510,14362001441),(511,133605092925646),(514,927843788423544859),(517,8855365002463449587776),(518,38690127670121315522838554),(521,4538191806897808728081),(522,72846488256163461928411183),(527,134156593750109),(528,837756402310840352),(532,698083782913417233),(533,3948040130970779901969),(534,495439944778039310),(535,495439394686681102),(545,1094498968695095482),(548,131955220938833),(550,549504033309073455),(551,8892393622247847624849),(553,62569475050789542951002254),(557,66498004470788910746787873),(559,531473140380483606),(560,941365585442832528),(561,131955422773392),(562,136905372819534),(565,1080969473349263407),(567,47152055005101508593631263),(568,12470512453668838203410),(571,87418892345390),(573,8892389110401145151686),(579,6789163015433339699345),(588,316941969902793790093026131999),(589,118211594543305),(590,549489187821797402),(591,436899747295928352),(592,265729972281516054),(595,968389381894381715),(599,436899196600541213),(603,136349643120727),(604,9664651280),(605,2474726338101368071612739061293082),(607,8117283551094550700171),(609,129206173704365),(612,1094492369276207272),(616,549489738181656650),(617,1094498968694907027),(618,576527829895405623),(619,1117005970171084857),(621,117269494288334069109948482),(627,3579078195460010385430),(628,508960090381475872),(629,927847086824210465),(630,3579078210303417303057),(631,15704481846),(632,837756402512576655),(633,481935193410887691),(634,463918595744325646),(635,128653464657950),(636,355810211233259542),(637,4169428061659701960721),(638,576523981604839483),(639,9150449838557798080545),(641,67078129041473),(644,194621209395299),(645,544971292731129894),(646,1917155),(647,1982691),(650,1085497266461343889),(651,133605831139541),(659,7932820613957418115208),(660,1058460275534569670),(662,19608425295947942055127092274273533958),(664,67078330392679),(666,1080992018103337110),(667,1085481322602963049),(676,12483256416),(678,128651517878315),(684,1117010363922989166),(692,1121528812594897041),(693,70376462573671),(694,1080992565912526906),(699,66496823744058005826723980),(705,66498004475292510776819745),(706,113813212414094),(708,463901001410535466),(716,52593586324489135056011278),(717,1121528809910419486),(722,136905506914492),(723,131954281144384),(725,8744779075131332714538),(728,1116998271308333089),(730,1094498968695120058),(732,1121529912308179130),(738,105563720646689),(739,481917598943272974),(741,16644980855),(751,7416298266895443984529),(752,302093943945625702691460816978),(757,576527830432440367),(759,4353724365611158781977),(762,995348849868939296),(763,121510397894811),(764,136349106577424),(777,5903647235703502340231),(781,1085481323139948679),(785,7711671320714378879023),(786,1116998271307816990),(787,1117025214511251644),(788,7933054828629254725777),(790,549505682912428097),(792,62870636581025026764054663),(793,72845934799811251266502796),(794,14351864145614343323654),(795,963884133267914886),(796,968390482009923719),(797,132506923434153),(798,14315123789751604543522),(799,11053922031468704976763639736124109587891098009634),(800,262473513392659557448776220682),(801,1116998273186873401),(802,3187043),(803,16711614645),(804,16712097976),(806,118211392823431),(807,8560226109434778157191),(808,132506923532476),(809,3837386685927263756335),(810,1121529913650266285),(811,711649014735487006),(812,86865781112865),(813,1121529913046384852),(814,80273610948710),(815,8855279414832968810608),(816,936862535235526801),(817,896308694488260742),(818,12507189738243388162054),(819,132505379938449),(820,1080944184179867760),(821,702641815480746012),(822,132506923376816),(824,121509860958346),(825,4464643554371925901368),(826,1116972981198831736),(827,1058459725644046478),(828,1053922586415644778),(829,391843406298734618),(830,414381198463688735),(832,128655343607866),(833,927847086958428193),(834,74961296707182576905371670),(835,1117024661869035577),(840,927847086018904097),(841,9150666030033823858744),(847,1085484071852146845),(849,864776900563370017),(851,684627416971264024),(852,136902956515442),(857,8855432564711244300430),(863,86868264411159),(865,4464643554371925893176),(866,1053947878404218944),(867,136905372475561),(878,869298093518168209),(880,1080966172666748955),(881,1117024659587661854),(893,71335294236808805858263178),(895,118211594535112),(896,133606502006965),(898,80273610948662),(900,837749804301860922),(902,864771402066083904),(903,927821796849270862),(904,1121530463943147706),(905,136904970092658),(907,80273610948698),(909,80273610948704),(911,12483223610),(913,436896997308817433),(915,1085496717242679497),(916,15704481888),(917,130306356682952),(921,8375353294700285845542),(922,1121528814205788361),(924,1053947874176147489),(925,864774695634083871),(926,128657222721642),(927,968390482010407062),(928,118211392749703),(929,544988887132012576),(930,544997683828563985),(931,8855220848243717447730),(932,39050169883488129383140536749348503602),(933,716158662817660982),(938,644071375254192175),(945,66497856833785376866967579),(950,1117010367815032890),(957,72544182690003443488702478),(967,136905506963666),(969,117655663566870),(972,549504033108009025),(973,544997684231585830),(975,5829418851663157116942),(982,508960090113048608),(984,136355616522413),(985,576527830231138359),(986,1085495067438227601),(987,463901001343385614),(988,10201604120),(990,463901001544753174),(991,35667481079691416485224473),(995,869296444452053127),(997,128655746359360),(1003,716134467521413152),(1008,64986551913254707258335368),(1012,927820691699654671),(1015,4464575984431777832985),(1017,15705055355),(1019,20438908871767922594345081297543888927),(1020,124807254859944),(1021,968361341193633816),(1022,133605830910133),(1023,508960090381090833),(1024,16107815023),(1025,78622665596944),(1026,7932807100959110078600),(1027,4722911471757045719072),(1028,396364601467789343),(1029,16107552879),(1030,614076293754570188337744969758),(1031,4722659247634904252433),(1032,35667370426252419142180911),(1033,128107534688406),(1034,864774697177841687),(1035,74960263716537147117281302),(1036,1117024659184681049),(1037,6420237140058287759494),(1038,132505379938511),(1039,1058459725644292241),(1040,436879402505281550),(1041,102261426741275),(1042,9150301215920327696438),(1043,136905507029170),(1044,14832705692),(1045,4722911482203211235383),(1046,118211460325511),(1047,116562259992721),(1048,954876934080757899),(1049,21269879245223013181595660981908004881),(1050,842216563175317526),(1051,4464621008333423632416),(1052,29319808824925078294028319),(1053,8855301932278463569979),(1054,265742616665235481),(1055,954876934013632657),(1056,118210788794503),(1057,15704998011),(1058,16644751479),(1059,16108044399),(1060,544983387358937113),(1061,409860003831472142),(1062,3579078213603831308302),(1063,16643973207),(1064,2031735),(1065,36574359938868021761269782),(1066,8855364983772758269967),(1067,486447590205251631),(1068,436899197540114461),(1069,1094477525801844870),(1070,118211527385238),(1071,16107184182),(1072,481918149437308975),(1073,7674777888639838052374),(1074,118211795427475),(1075,102266997989522),(1076,16375980203),(1077,132506923630800),(1078,136905506832562),(1079,132506923581642),(1080,12952387614),(1082,1121528264315601077),(1083,544971293066715168),(1084,117570471175457090184601610),(1085,136353267253359),(1086,8855274878243026100282),(1087,16712081615),(1088,6862904954082770862138),(1089,6825826795254442287142),(1090,6040182823),(1091,15704531050),(1092,5866722219609308266574),(1093,117660630048832),(1094,117658348347422),(1095,96217871810593),(1096,136353803870262),(1097,508933149326360590),(1098,136352327532601),(1099,1117010365936230430),(1100,136350046019614),(1101,7084265876919165763648),(1102,136352327721024),(1103,16643973216),(1104,136905506963634),(1105,5866753748655930482823),(1106,968388282987126926),(1107,62871226962395530910769183),(1108,16712098024),(1110,16644964481),(1111,132504909906065),(1112,864793393238073377),(1113,16644055094),(1114,4243043903368260198426),(1115,121508719665298),(1116,62871780463815627174445190),(1117,113260301770782),(1118,12483256440),(1119,837755299443515453),(1120,1121529909959033000),(1121,9187573041627999568058),(1122,8633787858466026315806),(1123,837768498281513083),(1124,1116979578671136801),(1125,16644055142),(1126,544988887400448032),(1127,96217871876129),(1128,118211795402899),(1129,1117025214578163880),(1131,128654605410362),(1132,576525630670856271),(1133,128654538301536),(1134,864774697379110967),(1135,131955691233424),(1136,4501487472134567878682),(1137,517946946456313882),(1138,6494024117452704669832),(1139,136352328261805),(1140,102258205515803),(1141,132506923434160),(1142,7674750867052342616200),(1143,1085496717980852429),(1144,4353949547791886106646),(1145,35667554893671714754256918),(1146,9150670534185087017089),(1147,136905506586796),(1148,8670938105125499658439),(1149,66497783073830679860101260),(1151,114363102060679),(1153,515045623493308057539496787994),(1154,4353724365610353369110),(1155,1116958682647896093),(1156,806209208243904534),(1157,355810211233259546),(1158,1116971880478679073),(1159,1116976274834137143),(1160,128650578780214),(1161,134156593627341),(1162,445710404151617792330653098006),(1163,133605092409491),(1165,129207784038539),(1166,292759816382890001),(1167,576527830633791591),(1168,132506923581610),(1169,702614322790277145),(1170,711621523521404954),(1171,16712081537),(1172,134156593750236),(1173,3948067134974747607087),(1174,614076292278758616943919890454),(1175,36876591447815424003498039),(1176,4464643520833666670617),(1177,4353949547791953354774),(1178,6862837339606965542934),(1179,1058466872469971101),(1180,113263389532307),(1181,941318849084227671),(1182,129207784546474),(1183,4353895526037841174575),(1184,927828394320977935),(1185,4722911475606074622008),(1186,6442836007),(1187,1117025764334076084),(1188,1085496717980967118),(1189,1080959577744744497),(1190,436899193714614286),(1191,1116998270905163831),(1192,680108418610380838),(1193,72846488431799445993488416),(1194,85770161840156),(1195,968390482010407111),(1196,70729761370772379223457818),(1197,1058463574136578253),(1198,1117025214578426056),(1199,4169256924873861890073),(1200,128102769434758),(1201,5903665252851260743816),(1202,118207903088787),(1203,4243165518152532975647),(1204,941318849084186656),(1205,5030569953956813064871640381784096),(1206,5903674260600472608903),(1207,136905574187208),(1208,1085496717980688557),(1209,936862535235395735),(1210,2028404386284037923462673126735878),(1211,58337054090517623562469515),(1213,4169459582458443063313),(1214,544988887064903712),(1215,14362271834),(1216,64383048328715367900954771),(1217,134155184119965),(1218,508942495779250208),(1219,136903225057464),(1221,8670879544034477555811),(1222,553978492321464352),(1223,8855148803294063091727),(1224,16712106153),(1225,648548036309671951),(1226,783705503623798799),(1227,131953878589552),(1228,118211594018951),(1229,73753440528493400023326749),(1231,1062978718636040331),(1232,1085497268139204777),(1233,114912791191690),(1234,968375634912002185),(1235,136352394911774),(1236,355801964828901393),(1237,616568195162869804197345689739),(1238,265729972281516046),(1239,117658348617751),(1240,36574175471427284665638967),(1241,129207784562893),(1242,936862535235395729),(1243,7084401006900166336668),(1244,1085481319784390791),(1245,2914833287466285522969),(1246,8966113030801896980626),(1247,3357699267022003896351),(1248,5903674262249538723979),(1249,1058466872939839676),(1250,14430093431),(1251,4464503914743112024095),(1252,9150670556727424483535),(1253,1053947876122378273),(1254,75264634813603872468910150),(1255,118211594559694),(1256,74962330125735402235445422),(1257,136904768495769),(1258,14430126215),(1259,56220880431786372215734319),(1260,716158662482206859),(1261,8892199941622528737425),(1262,55616491349509745386070151),(1263,9187573047676387385530),(1264,7084252339176946802713),(1265,869298643206906003),(1266,132505916629165),(1268,932356186828890247),(1270,98967590600758),(1271,797208055699030030),(1272,1058460275534078091),(1273,136905507045596),(1274,113257147588662),(1276,4501415413990170116127),(1277,896281202939060246),(1278,64987437370481044064665735),(1280,134155184070837),(1281,8892389113697733558444),(1282,828750302635163671),(1283,132506990280809),(1284,4722659247085215547417),(1285,409860003831472150),(1286,4058747614811778531342),(1287,436866758121570326),(1291,78617161973782),(1293,133605831123122),(1294,1116991675178483832),(1295,869296444452053111),(1296,1053956675907190982),(1297,11744493598),(1298,103916332540050),(1299,1058463574068936843),(1300,1099010266179010764),(1302,16712081601),(1304,1116963084520243296),(1306,6862598652675005603862),(1308,932356186829086859),(1309,1581102),(1313,134155184070813),(1314,14430027799),(1316,851247403742085146),(1318,1117025764669620397),(1319,14765433011),(1320,481935193277063238),(1321,936862535235526815),(1325,211686776753012753),(1326,544757697290793403921059741836),(1327,124806650757288),(1329,1053956125546889354),(1332,62871485144761566481203340),(1333,16712073429),(1336,118211594150041),(1337,14832697501),(1338,14765400237),(1339,8597011493599558443158),(1340,932325396946477110),(1341,133055337103558),(1343,508942495779258400),(1344,129207381631133),(1345,132506990485703),(1346,132506990485680),(1347,118210788843673),(1348,133605092925590),(1349,1085495067505336465),(1350,1121529913046163637),(1351,869298643206905995),(1356,1085497266528559277),(1357,133056746578090),(1359,7084346957107501006992),(1360,131951999442974),(1361,869296444452053046),(1362,409845160357371918),(1363,1058459725174284427),(1364,79167991635984),(1365,8892393620597372199057),(1366,1121529913046393045),(1367,680096872194629658),(1368,129756399468732),(1369,1121529911972421813),(1370,53199119357155448965939336),(1372,134156593365165),(1373,7600896314764337471503),(1374,1121528812528042168),(1375,927828390495969310),(1377,134156190752941),(1378,968388282986668167),(1379,1085496717578248403),(1380,133055337062601),(1383,8596714223584733315110),(1385,1117025214578155693),(1386,7342335626572483805222),(1387,7932816107058786025568),(1388,98416425255046),(1389,864776896872398881),(1390,7600923336362504347663),(1391,864774697849143329),(1394,70726661885388345387114522),(1395,134154647208092),(1396,6789122481387425939603),(1397,837768498281513018),(1398,8855274904080005603375),(1399,1302574),(1400,122406174417886809864421391),(1401,64987621946012021447401622),(1402,810742502202212376),(1403,810742502202261534),(1404,864790096045736000),(1405,4722803382616336891921),(1406,963875878675734592),(1407,121510397894802),(1408,7416311777694326096007),(1409,136355616514221),(1410,129207784399021),(1412,1116978479696125980),(1413,1116976276981891161),(1414,132506923630768),(1415,968389932053233811),(1416,136905507045564),(1418,435806883542358030672054009992),(1419,968389379210018962),(1420,1085496716369961130),(1421,1085496717980590253),(1422,8892141388778314014750),(1425,436884901741330463),(1427,105563317993505),(1432,16712097961),(1433,134156593750204),(1435,116010960453811),(1436,1053941280395296874),(1438,136353804386393),(1439,436899197137412125),(1441,66496823744058005491163275),(1442,66497856829283426775498896),(1443,8892199937224012447774),(1444,1053956125748215946),(1445,98967590625448),(1446,927840490828922958),(1447,7711662356395339276303),(1448,129207381893308),(1449,113254932537383),(1450,128655343706227),(1451,136905372278937),(1452,900812294585450633),(1453,66497856833787026402869393),(1454,6789217058629136621704),(1456,927828388281180175),(1458,4243233079294842822703),(1459,1982583),(1460,15704383535),(1462,968389380619354264),(1464,4058499894839288782865),(1465,16644055130),(1469,517946396499173398),(1470,1531950),(1472,98967590600800),(1474,544755279439118145865691332752),(1475,517946396499173414),(1477,409860003764289550),(1479,810742502202146832),(1482,936862535235281035),(1483,136347495292967),(1485,391843957598109727),(1486,1226677109833320969141501487879933566155636742),(1487,869298093987987513),(1488,1116978473857392668),(1490,968367938397724810),(1493,355810761995763743),(1494,436866207761702926),(1495,85768752554011),(1496,128656685785135),(1497,8855301948225745174700),(1498,4868293345967603203088656224075916),(1500,4169428061659769200654),(1501,133605495578802),(1502,4464580493531110973495),(1503,8744693534779314937998),(1504,644064778452729887),(1505,3800470679781707800623),(1507,129206509478058),(1508,1085496716705767594),(1509,113257147531311),(1512,436875004458745873),(1513,1094498968627724434),(1514,136905506693301),(1516,13825335343),(1517,1753207),(1518,1121528812259319953),(1519,102264246067216),(1520,1121530463808463001),(1522,7637672709877644050571),(1524,56826044448500371395133588),(1526,544971292731113504),(1527,43526052304990822048587808),(1528,16242262139),(1529,1058470171474780360),(1531,463901001410535438),(1534,8854941606369753817102),(1537,131955220668463),(1538,1116971876787626000),(1539,74958714054896727640891424),(1540,1085481872895901865),(1541,7600923328665922953231),(1543,8634004054889317974046),(1544,1080949679992332315),(1549,131948911910951),(1550,136349911801884),(1551,3579060199205053390874),(1552,117653784223767),(1554,869295894964732061),(1555,102265185853575),(1557,66498483964537087903039633),(1558,8117346603139205382289),(1559,55617266144289887205113992),(1560,8117382631936224346265),(1561,1121529913650028701),(1563,1085481323140030609),(1564,842259452384034912),(1567,576527830432489519),(1569,7896102763995906252934),(1571,10604175390),(1572,136905506594969),(1574,8154420235271450837128),(1575,131957099815024),(1577,9150395803062139101241),(1578,7859141725703172726920),(1580,810742502202245148),(1581,465521373494125413362618785932),(1582,1080962878159519856),(1583,576527830432210991),(1584,70728027219221609805037674),(1587,3579078225698190778397),(1589,7121258451955640074376),(1590,3947959048583220944910),(1591,864776896872423488),(1592,837722309396783126),(1593,864793391291850816),(1594,98967926169768),(1596,1089970077414260855),(1597,974963),(1598,6862891410292029530143),(1602,644075225155715142),(1603,124807523311784),(1604,869293696008462448),(1606,1117021362931589240),(1607,1053944577990287390),(1608,1099010266178789557),(1609,136355146326136),(1610,15704481894),(1611,98967590600794),(1612,6862837367096501084191),(1613,7932964730244871307328),(1614,128655343706166),(1615,8855491099955487432747),(1616,102265185591326),(1617,136351925067834),(1622,102264782938136),(1625,12483256374),(1626,1085462078800461854),(1627,9150422813660022513722),(1628,7121294487350735511648),(1633,869295894763380881),(1636,1080992565912625264),(1637,66800715464475091397607563),(1639,1058470170803527819),(1640,113262180917326),(1641,8560244127685135614088),(1642,58337459990950886725853323),(1647,4464630033127280664598),(1649,13825335392),(1650,128653330341916),(1651,15704383578),(1655,15705161839),(1656,12483256422),(1657,9003105611885281968296),(1658,131953878491194),(1659,16107036768),(1660,133053390217312),(1661,1117024663345430617),(1662,1116958684795871261),(1663,3948017612972643278877),(1665,896282853884354658),(1666,136355548954735),(1669,1080944184179867759),(1674,837749804301860987),(1675,55616380669045303061651592),(1676,48362825755862776908226697),(1677,6641602569793717756041),(1678,133605092925618),(1679,56825306493165181198278796),(1680,105565599522880),(1681,711654509541597217),(1682,1053947873034772511),(1683,864777996719628321),(1684,58034269170230913495998497),(1685,7084387480704832512033),(1686,62871558931738411075223692),(1690,1085496712611577990),(1691,1117025212632244424),(1692,1117025214511046829),(1693,8892389113697934983342),(1694,113262180819002),(1695,963883582840430656),(1696,1085484072322023622),(1697,128653464559646),(1698,83572547919905),(1699,47153494035810483368894497),(1701,7859263322892843270280),(1703,4243016880121228550169),(1704,133605092483219),(1705,8855121781696299016225),(1707,9150269678076404564000),(1710,8634008583782410600586),(1712,131952066560058),(1713,64078972100324597892792456),(1715,70376932425838),(1718,74960263297668294092652576),(1724,864777996384026657),(1725,864770299802632225),(1726,1053921484755968033),(1727,1053947876525031457),(1731,576514084792107040),(1734,1053955575388168256),(1736,105563720204321),(1737,974944),(1739,113262583472192),(1740,13825335386),(1744,1085496717645291693),(1745,974938),(1747,72544182802608279392100431),(1750,70728027169676516144496746),(1751,13825400910),(1752,15704449130),(1755,16107102320),(1757,576514084792041504),(1759,1080977166776877137),(1760,3800385093794521276433),(1763,118210990121095)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc662c88a851561 0x1864333804d0bf1 0x8c450d88b3044e 0x14344658591082a) (w 0xbdc51680f90a9a 0x13603882c3110e 0x1056038808d134d 0x140630c86150a81)) (q (w 0x153428083f916e5 0x155c280c88705ee 0x1360388a2d009a 0x14060388a2d0a01) (w 0xbdc20a854d13dd 0x155c18c8071145a 0x28b402683b30a02 0x212c372404d80e2))) (q (q (w 0x1de4317877085ef 0x1b6c31786d48767 0x31743178b80882b 0x14fe1be88748a03) (w 0x1ec34b862f131d 0xb042804541827e 0x1f9a2cec0710576 0x6422f1c7d10c5e)) (q (w 0xe3c09f81f30a82 0x7ce0df804d00e2 0x4440f9883d0829 0xe2c1d9838f027e) (w 0x26b20f9c04d00e2 0x7d420ac4150a82 0x6fc0f987b903e2 0xe2c1d9838f027e)))) (q (q (q (w 0xa320f9c04d00e2 0x186414c859d0a82 0x1c41c7853f0a9a 0x353c3dc428d809a) (w 0xa341db8315066e 0xe2c1d9823103e6 0x134038838f027e 0x22842d58b1083e7)) (q (w 0x153430c861503e6 0x217a0f9c88701f2 0x7ce0f9828d809a 0xbb229fc38f0dc9) (w 0x153430a83b3104e 0xdbc1b0804d01f2 0x3e6146807103e6 0x13607c804d1159))) (q (q (w 0x275a07cc5bf1921 0x31d454d41f395da 0x180c30383b7046e 0x13403885c30c92) (w 0x8dc1db428d8be2 0x1c42b186050a02 0xf8428042ed809a 0xbb430883810706)) (q (w 0xa3449385c30b82 0x1c419b89d30be2 0xecc20a813e851b 0x7d40df838b071e) (w 0x28b4038828d03e2 0xcbc28041f580e2 0x1c456185f11322 0x23c4118428d809a))))) (q (q (q (q (w 0x178c113828d0b6e 0x217c1d9813f0222 0xe3c1c58617124e 0x4fe0fa87b900e2) (w 0x7220fac86d0461 0x9e2146c1bf13b6 0x90446588b305fa 0x13409f88ad1242)) (q (w 0xbb41b78d3a85db 0x22b4026828500e2 0x2b3c4d042ed827e 0x156c30c8617190e) (w 0x232c11388ad009a 0x1414038813f1166 0x1c0447a42fd85da 0xbb428782fd04f2))) (q (q (w 0x13409f88ad0ab6 0x28d43ab404d80e2 0x28ea176c6e5027f 0x1564026c071009a) (w 0xbf60268d6680e3 0x8c21b7c04d11b1 0xe3439d43b3922e 0x4541cd881487c3)) (q (w 0x14061cd86ae882b 0x1c342a0c1e5001d 0x1566425874c8a9b 0x4041f78b5902a9) (w 0x10ea2cec21916ba 0x196c5b345ab905e 0x1343d945c1908a 0xe8e02683a28b87)))) (q (q (q (w 0xda22f1c04d18bd 0xb7c1184369809a 0xb86170823085bf 0x8c22ddc5bb0461) (w 0x16b411845bf8b7e 0x16be2d782308b5b 0x8c22e4c5970b91 0x16a411845f990b6)) (q (w 0x168e2d182308b53 0xe921d5c04d0755 0x165c17443a5809a 0x11fe2cb847e85d3) (w 0x361a0cbc04d032d 0x16dc1184615809a 0x16f62de82308b6f 0x17a22f3c04d0bcd))) (q (q (w 0x1342f245e9809a 0x11ce23982308bcb 0x8c2240c5970901 0x1346dd447988f2) (w 0x6ce02681b28c2f 0x8c2173c59705cd 0x1341d342e385c6 0x143e2cb850e874f)) (q (w 0x135230cc9f30461 0x165c53d44d5809a 0x145e28b82308c57 0x8c2099c1330461) (w 0x2ab4118462f9436 0xfde2cb83f68c97 0x13f232dc5971591 0x30c11844fd809a)))))) (q (q (q (q (q (w 0x1c060268a088187 0x15aa397ca8d0461 0x2284118456b809a 0x1ece2cb8a4c8e77) (w 0x8c23dccb110461 0x165c4a345b58b6a 0x209e5598230902b 0x8c23fec7fd0461)) (q (w 0x192411845a58b4a 0x20f65e982308c93 0x203a24cc04d0931 0x134206480f809a) (w 0xb6e02682da881b 0x31e2089c04d0225 0x1340be485b8b2e 0x217e026894282fb))) (q (q (w 0x172a436c04d123d 0x13412245cb8b2e 0x21ce2cb8cf8848b 0x2742443cd1d0461) (w 0x33cc11848a18b2e 0x22b60268afa9157 0x355a0a5c14b0461 0x110c11848b3809a)) (q (w 0x232e4cd82308887 0x8c20c3c04d030d 0x13460748d59866 0x23d66a8823091b3) (w 0x8c200cc04d0031 0x13419144c98992 0x88602682208647 0x8c23c7c78f0461)))) (q (q (q (w 0x2f5411848a99152 0x77e02681de91fb 0x301a0e2c04d0389 0x1344154901809a) (w 0x11602680449057 0x372403c04d100d 0x165c5f840dd8b2e 0xf562cb83d4922f)) (q (w 0x8c213fc27f0461 0x230411846558caa 0x23de47b82309183 0x17aa0b2c1650461) (w 0x13451845eb809a 0x247e59882309233 0x8c2269c4d30461 0xb5c118492793be))) (q (q (w 0x20ce026883285af 0x2fba4a1c9bd0461 0x13461f4947809a 0x136026816092f3) (w 0x8c20b0c59704e5 0x16e4118422f845e 0x165e544823084e7 0x8c22dcc7110461)) (q (w 0x2eec11843ff87fe 0x230e46182308e23 0x8c207cc0f90461 0x301434642319892) (w 0x32cc19088bc9313 0x68c063815a9323 0x57a063c1ef0206 0xd8406386df06d6))))) (q (q (q (q (w 0xa8c30b84d90752 0x116444a85b10d0e 0xc5c18a8441105e 0x1f8c3ce872d121e) (w 0x31e1cc86250642 0x7820afc83b0ef1 0x174c17e41e183c6 0x1e7667e87d886d7)) (q (w 0xbf2487ccef05f9 0x176c17e499b922e 0x269e456877e933b 0xbf24d6c4410c2d) (w 0x12cc3e649bd81ba 0x15e400d49d18f82 0x276e67382fc93af 0x1df43ec8b3f0dbd))) (q (q (w 0x1bdc462885693bf 0x211c17e48578dea 0x1dd45b2874c918b 0x78c1cd49e78eee) (w 0x1dfc2058a5093d7 0x71c37b49ef93d6 0x2d6c55149f38db2 0x31ec17e49f78706)) (q (w 0x28261c5874e93ff 0x2846372838f0e9d 0xeda2eac5d51379 0x1d3c19b8a1380be) (w 0x28560e681d30d56 0x282250cc4d90c2d 0x52442e4a0983a6 0xedc20d89f70792)))) (q (q (q (w 0x59409980b90c22 0x124c2e441658706 0x284c307832d13ee 0x1a241c18165142a) (w 0x7443a786c90d56 0x1d6432c81c7039a 0x52a0b2c1bf0dca 0x78c50845c98c56)) (q (w 0x32cc17e4a1b839a 0x1aac50d87589457 0x28be0ee87589437 0x1d3c29f81c70eb1) (w 0x7945084a2f945e 0x1c12508c75903a2 0x4a440289c11b8e 0x3f43824805806a))) (q (q (w 0x316a4e0c9c10bbe 0x1d942f689870c0e 0x33c22083ed05e6 0x2704082808f00c6) (w 0xd43ac84d90e96 0x201653988050592 0x25b4093818d0bbd 0x4120c6ca73100a)) (q (w 0x20160de80cf00c6 0x2bc3b085310eb9 0x2e40368ab501d6 0x284c3b2832d1546) (w 0x32cc1c18a15071a 0x1b9432c8a090e9e 0x28443448035031a 0x1b242708a730eb2))))))) (q (q (q (q (q (q (w 0x2be0df8a1b145e 0x2ec4075816500e1 0x1b455a8a79193a 0x2e40a780fd1502) (w 0x1cc419689f71546 0xe0c50a838d1426 0x1b9432c8a090e9e 0x2e63ac80af037e)) (q (w 0x2543a585770e09 0x1d720b2c0bf011e 0x17cc1648891043e 0x2ecc0858129046e) (w 0xe5461681bd0596 0x1d4c3338165071e 0x5620c6c103105e 0x4141ca8a751766))) (q (q (w 0x40c333818d02e6 0x8cc0a8418d871e 0xe141c3810513da 0x3340c681a3097e) (w 0x624451418d82ca 0x18c08281bd0e96 0x228a0b2c165031a 0x18c3a58189020a)) (q (w 0x5960b280cf100a 0x25408289630e09 0x27b2082c165011e 0xcc3a58c2d1862) (w 0x6fc05c8105005a 0x28bc36440af815e 0x78c3ac40af815e 0x2bc355838f0e9e)))) (q (q (q (w 0x1b940e687588173 0x2be05786ab0172 0x2be0578a110d11 0x2eca05cc49102a9) (w 0x41606680cf0cce 0x1b920b2cbdb05f9 0x2bc1c7838b0ab2 0xb2e5118730831b)) (q (w 0x156642285cb0295 0x9e22f9c57b05f9 0xe0c2d2465986c2 0x1b9405781908b4b) (w 0x1f2c1ef8c928e63 0x1ec613b87b08e97 0xa641578dc10035 0x261e14a82fc900b))) (q (q (w 0xbf24e0c45d1555 0x21fc67749f783b6 0x28465b482fc9413 0x241e3c889070dbd) (w 0x13aa50ac3870f65 0x1ec43d94a1b8bc6 0x28be59e86a29447 0x1f42486c90d0f21)) (q (w 0x12cc34b8a31900a 0x7945ef45e78bce 0x1e22519cd210a92 0x28d60f282fd0afa) (w 0x2a0c21e87550fa1 0x1a6251bc3c9103a 0x28d417e8a3d8afa 0xa542f38691146e))))) (q (q (q (q (w 0x18342de85b30592 0x6c14c8a230ace 0xaf4519890d055e 0x159c30884e30726) (w 0x28d62b383188bcf 0xaf418c45e78bce 0x171251fc567146f 0x179e51f81d90bce)) (q (w 0x179c51ac2bf1469 0x3c405c8a2e8bcf 0x182c24489430b5e 0x76454c86670b7a) (w 0xddc1c38381067a 0x85c10d8a230bce 0x1e1205cc1bf0ace 0x1a8c58484c103aa))) (q (q (w 0x6fc57940f18a02 0x241c07886670252 0x159c0ec81e71532 0x86c1c0833d070e) (w 0x2a0c4b940f1842e 0x25742e2858d1026 0x52c2de82bf103a 0x1ecc308860d0632)) (q (w 0x3c451f81d58ace 0x154c28640b98172 0x14c02a87b3107a 0xe4c0b982e5037a) (w 0x76219ec5670436 0x754109833d146a 0x33fa19ec1bf147e 0xc843c586cd18de)))) (q (q (q (w 0xa0c036890715b6 0xe5413c84d704ce 0x242b382bf0a2a 0x28fc05c83930c86) (w 0x99c57481d884cf 0x2e444a894f062a 0xbca133c1bf147e 0x29cc30d8691088e)) (q (w 0x764486825109b2 0x22540ea82c91312 0x5fa2f3c0b9147e 0x2540168ab50726) (w 0xc2f382bf12da 0x28fc4a78267067a 0x2ac204ac0b9037e 0x19406680d3006a))) (q (q (w 0x1962b382bf011e 0x2d405b899f03f9 0x87c17984d70882 0x67c25984d90f12) (w 0x7941c9817300d2 0x1944c481d9121a 0x48c10983950036 0x159c04a810b024e)) (q (w 0x22540ea82c9129e 0x1960df8a3f0172 0x191401b83f90439 0x36343c58241043e) (w 0x1e1c385863d0f96 0x12cc13c828309ae 0x74c09083250636 0x35e403682bf0a2a)))))) (q (q (q (q (q (w 0x79c2e286250b62 0x754164856704d2 0x19451f80b9112a 0x2a64637893a80cb) (w 0x159c48388950642 0xb2405c8381070e 0x1dc2032c06501e2 0x2563b386cb03ba)) (q (w 0x14541ca8a1b0035 0x28b414a856703b2 0xddc0ed8277070e 0x28b41c381e700ca) (w 0x26f43dc40b580ca 0xafc13c851519de 0x19451680b503b2 0x270205bc567052a))) (q (q (w 0x29cc12840b98a56 0x2bba05cc5670172 0xfdc16440f18bd6 0x1ee413c859502c2) (w 0xb220b0c5b30a56 0x167c234846d14e2 0x1a2c16c860d0b66 0x3740f281e30a02)) (q (w 0x17141c985670f72 0xa5405a80b91af6 0x7560328a2d016e 0x18340b088050f11) (w 0xb643468a7302ae 0x17141c981d50ece 0x28b414a80b70172 0x1942b380b50f72)))) (q (q (q (w 0x2a04078878a843b 0x1ee406e81d5043a 0x2dc05c85c50ace 0xa540328a2d016a) (w 0x1834518816081e3 0xb641288a7302ae 0xe4c07886970ee2 0xa5405b80b90b8a)) (q (w 0x159c05a87b9145a 0x252448740b580ca 0x159c3dc80dd0a1e 0xa540ab8427070e) (w 0x2e650a80b784a2 0x1f2c16483210d85 0xbf4078c1170e52 0xe1c30685b3052a))) (q (q (w 0x2c0c00d8b690ace 0x194c1644161816e 0x27043d7814b0a42 0xdb20eac2bf0a2a) (w 0xa8416d83171256 0x75448086a1101e 0x1e443f887eb0d3e 0x6c0b087e30e5a)) (q (w 0x60c05a82691606 0x2e430882d7016e 0x1a320b0c3870ace 0x60e5f68785134e) (w 0x7565f682d10f11 0x7542be83df0f11 0x60c40e858d0a42 0x2b3c2c641838a0a))))) (q (q (q (q (w 0x15f445687af103a 0x1fac3ec86a1172e 0x6c49085050306 0xa6415f82af18ea) (w 0x85c10d816104f2 0xb5c05b80b5052a 0xe1c05c861109b2 0x159c1c38a370ace)) (q (w 0x2e61c08a3e816f 0x1dbc3b88c670dcd 0x1b9a0b0c2c90d96 0x17a20c1cb9b170e) (w 0x275c17e41d58a42 0x261a10ec2af042f 0x2da45be425181ba 0x235a133c775160a))) (q (q (w 0x99c2be801b1636 0x2b4a133c50f04a2 0x15ec2be801b02ae 0x22d43c442698ace) (w 0x2dc1348baf0dae 0x170a133c2670172 0x99c128426981ba 0x185c44a826084a3)) (q (w 0x1fc3e0426189b2 0x99e19085e480ff 0x9fc26c89ad0b21 0x1e7430b42838ace) (w 0x185a168c4410dbe 0xa54168826718de 0x148405c80b7016a 0x159c2c884410b1e)))) (q (q (q (w 0x1f64133878485a3 0x159c2c7852105a2 0x1ee2168c0b9052a 0xb92023c567008e) (w 0x143438886551272 0x55c2dc84e5084e 0x9fc2db80470832 0x94405b821b05a2)) (q (w 0x10644ae40478686 0x139412888290f72 0x9dc308860d091e 0x11e05b8567008e) (w 0x3c617e80f11925 0x99a13fc643074d 0x18443be8277140e 0xb4614a856713ca))) (q (q (w 0x210c133821d140d 0x1fc210ec77d0eee 0xbf429089d704ce 0x10641c8874b0b1a) (w 0xddc306848f09ca 0x2d414a8567043a 0x11c16880b9016e 0x16f43d88b32843b)) (q (w 0xb4410e8da109ca 0x8760238251016e 0x36843c587cb042d 0xe44306848f09ca) (w 0x8743b383770c22 0x2e405b82950ace 0xa0c3b84217808e 0x85c3dc837704ee)))))))) (q (q (q (q (q (q (q (w 0x94405a8567008e 0x9fc13b8282808f 0x85e1bb87670ee2 0xddc2c8844104c1) (w 0x159c30580b704ee 0x2e402385b31572 0x232c36a421d816a 0x182c26c82170f82)) (q (w 0x8741418ab90ace 0x11c2d98ab904ee 0x94405c80b7016a 0x6c5b480f0808f) (w 0x368420c8591055e 0x1ee42d9848f09ca 0x11c1b086110c1a 0xa5405b80b904a2))) (q (q (w 0x112c0d940478ace 0x1d3417b8756816f 0x6fc1818b5c8173 0xdbc69240f1806a) (w 0x14342e0868311b2 0x13846c880f10ab6 0x171453980350a4e 0x164a078c24f037e)) (q (w 0x66431b8351017a 0x34064830101de 0x156c2b386090812 0x13843338009000a) (w 0x138c01a852701fa 0x3205eca73186e 0x1cd415f810f0606 0x30dc05e85150b1a)))) (q (q (q (w 0x17143338a73037e 0x3c412780fd09c2 0xafc03680d6817b 0x341628c0881e3) (w 0x199c01a80bd01e2 0x6fc2e2824f14e6 0x2cc06a40bd89c2 0x2a2c29783f106a2)) (q (w 0xe3413c869f0cce 0x28b40048005058e 0xccc006410f8706 0x3bc10bc155065a) (w 0x72403980fd0332 0xe0c0578065021e 0x138427180bd145a 0x3aa05ec009037e))) (q (q (w 0xb1c33383c9006a 0x43e4b385ae81d7 0x3cc368838b0d96 0x240028ad9024a) (w 0x87407f8216843b 0x1d4075848f0da6 0x22ba10ec00909b2 0x43c0b04251858e)) (q (w 0x2b6409283fd0716 0x122424787c1042e 0x87407581c701fe 0x1d400284d9053e) (w 0x240df81c304a2 0x79c0578a2d00ca 0xdc2d7410f817a 0x2b6409283fd0966))))) (q (q (q (q (w 0x123c10b86f10216 0x75c07580ff0912 0x1d40878cb50de6 0x28b4057806504a2) (w 0x2405e81e70386 0x56a05ec1bf000a 0x2a087c7c7005a 0x346a0b0c32d0666)) (q (w 0x5841db815b06fa 0x85e248810f0cae 0xf24075803504c9 0x1bcc0eb82170cce) (w 0x70c12882c7017a 0x2bc5168065037e 0x8f40ad421783ce 0xdf42c7800b043b))) (q (q (w 0x5841db8609116e 0x1c6c0e3866a847b 0x31340118b1484c3 0x1d4130802d01d6) (w 0x19410b829f047a 0x28b41638251015e 0x2f40df81e70386 0x1f1c2f5867880eb)) (q (w 0x9e41db801b1086 0x3ae14a82c7071a 0x85e38d81d1001d 0x1f1c00382c3076d) (w 0x1cc0cc8101042e 0x2f40df818101d6 0x1d41c5838309c6 0x1ce0578a2d00ca)))) (q (q (q (w 0x56c0a583eb0c55 0x4040aa81390362 0x8f41e482c30016 0x6fc039800302c2) (w 0x1d427184e1017a 0x1ce0578a2d00ca 0x89c315818307f9 0x143411283e90b5a)) (q (w 0x199c18c8a8b0c06 0xc5427184e10792 0x2f4433838d0036 0xe2c1638279051a) (w 0x2bc03a83830392 0x177a039c07301d7 0x6540318d290046 0x2f40df88a701aa))) (q (q (w 0x1714127803500ea 0xc441138d268303 0x13fc18a810b0307 0x3240ad8153015e) (w 0xb1400d8af90202 0x3c40e981810572 0x1d42e2824f006a 0x4ac38d40c9837e)) (q (w 0x6060ca806302a6 0x6640958c3909e1 0x2e041c281010602 0x6044538633058a) (w 0x6fc127803501e2 0xf242e286670192 0x1d427084e3017a 0x161c327418180e6)))))) (q (q (q (q (q (w 0xc045ae83030272 0x3c405e82c51702 0x9460df8075006a 0x18c0a980230e35) (w 0x94445380d5032a 0x93c01a81bf0302 0xf242e286670192 0x1d427084e3017a)) (q (w 0x184c059407380e6 0x65403180990122 0x60a048c0d701aa 0x2bc312810b09fe) (w 0xae458e801b0602 0xd4078859b0122 0x6fc2e2824f0cce 0x1cc1e486f3017a))) (q (q (w 0x24603a84e109c6 0xfac09c88b90b91 0x2d740aa859d0062 0xb1c5a38101065a) (w 0x195a018c3c9056e 0xc411e83b70f8e 0xe0c07580af00ca 0x6fc0398091145a)) (q (w 0x1d427184e1017a 0x1ce2e180ae8063 0xe2c03acca105f9 0x2460188c471542) (w 0x6c04cc5730b85 0x2f643987d5071a 0x3260d28031049e 0x322075c1a5053d)))) (q (q (q (w 0x93c05781cd0716 0x25e435e40c9834a 0x175c06e80310192 0x93c1c6801b015e) (w 0xe3c28040c9834a 0xe3c01840f18d4a 0x60e19887c88303 0x4540c1857310e1)) (q (w 0x6042ea83fd015e 0x45606483fd01e2 0x2dec46e8141006d 0x9d405783fd082a) (w 0x3c608a80c901e2 0x93a0a0c5e30035 0x3c607881150726 0xdbc2d0898b0f15))) (q (q (w 0x19c464d84a908d2 0x3741ca877f0f06 0x11fc53484a4822b 0x454004808f00c6) (w 0xfdc05785d705b2 0x7841c982750c52 0x93c28087850792 0x3c427184e1037e)) (q (w 0x3241c78090822b 0x3261ca81408123 0xa1a0a0c12d15ad 0x175c0644181873e) (w 0x18a43d180af01ba 0x140408a8d4503c6 0x138c0788091049e 0x78c49140c989c2))))) (q (q (q (q (w 0x3c44f0878481e3 0x32606480f18a02 0x32208ac1d70de5 0x71c3e040918122) (w 0x71c05e40c98da6 0x26205ec38b015e 0x1b6c51d81838bf6 0xe2c05780bd0d96)) (q (w 0x1e240ee86d6817b 0x11040cb41e18fa2 0x9466a3870c847b 0x3c38d81e50e19) (w 0xbe017815084cb 0x6da13fc56f05f9 0x6a141c3210966 0x7943ff428792f2))) (q (q (w 0xabe694871a853f 0x8ba15bc5c50126 0x15f417e42bf9432 0x1bf444b83e285a3) (w 0x20c46a042db8dde 0x20bc5ca42f78362 0x24c4178438862f 0x2da4201865c8633)) (q (w 0x92c3e8431b8afa 0x1f1450587748497 0x13c02c819a864b 0xcf60f78b428663) (w 0x1f121a8c1d30f19 0x282c1b6c7c90ade 0x4e423388fe86df 0x3cc23e83c7078a)))) (q (q (q (w 0xdf640b879086ef 0x35721cfc38b0b89 0x24a401180290006 0xf1c57f813906ee) (w 0xdde079847d0916 0x42c379822f05b5 0x2c8c04080c685b7 0x22441518227051e)) (q (w 0x187c164845f19f6 0x1faa063c2c9125a 0xe2c00d80c707c6 0x44164810b0722) (w 0x1db422f40c797b6 0x11a40858601018e 0x2f6c1bb89b90592 0x2bfc240822f0272))) (q (q (w 0x1f8c12a40c781e6 0x13740b681690e5a 0x1e4c268849d0966 0x4408580c708be) (w 0x10fc1fa8bdb05b6 0xb2447f80230052 0x120411784690272 0x43a063c0f315fe)) (q (w 0x1f020b4c1ed1586 0x26120f6c7cd07c6 0xe44521801b03ce 0x15bc17e87850a92) (w 0x31c44a87d10faa 0x42c117816903da 0x10245ed848b091a 0x10fc001847d078e))))))) (q (q (q (q (q (q (w 0xddc4dc80230052 0xb2457f84810162 0x2c623480f30272 0xfcc49088c10a65) (w 0x84c10a83c9006a 0x4c41048211041a 0x20bc31c8b950a52 0x2c423984a301e6)) (q (w 0x14cc2198cd2818f 0x83469a8555127a 0x154a0b4c2090422 0x22144bd41ed8ac6) (w 0x1bc412ac6950f92 0x7445fb869885b7 0xdde03b8191015e 0x1b9437a8bb90df1))) (q (q (w 0x8fa1bbc07706ee 0xddc14c846b02c2 0xf241f681ed0016 0x154c00d822b0836) (w 0xbdc0518053086e 0x5a623981690806 0x100c1f7872b0aa5 0x7b605588b91036)) (q (w 0x85c1c88a0b0e11 0x42c05480a30e2e 0x25142cc43df81e6 0x7b417b81690faa) (w 0x42c1ef801b0156 0x4ac063847301e6 0x5a603b80b10946 0xf240f6c3ed1151)))) (q (q (q (w 0x206c20185530836 0x2ae23980ab1172 0x2a405182170321 0x3cc08581690156) (w 0x2c409580c70946 0x335457340ab80ee 0x1bca0b4cc8702c2 0x1714235819106ee)) (q (w 0x168c13d801b02d2 0xbdc05180530aa6 0x86c10a84031236 0x42c03b80ab0432) (w 0x4ac063847301e6 0x6a055c0b10946 0x1c241c8835f0852 0x153c2d686051416))) (q (q (w 0x2b6438b800f042e 0x100c32b8209041a 0x42c09580ab087e 0x31c05884a301e6) (w 0x7cc50582da8157 0x1a0b4c6e30392 0xb3c19f823f160a 0x1c4c0b4838b0ffa)) (q (w 0x1fe430641f39016 0xe2c167833f047e 0x7cc0b485a30a8a 0x42c00d880b1152) (w 0x10fc013801f018e 0x16141e483ed103a 0x20b423984a30046 0x2c407980ab0262))))) (q (q (q (q (w 0x22f43a2899682d3 0x21440848cad17be 0x20b440e88a9071a 0x31c0e4842108e6) (w 0x8c2c283c907da 0x2c441684730946 0x2ac09881690722 0xdbc67a41f381e6)) (q (w 0xe440f98aa1047f 0x724416881d02d2 0x11cc06380ab0262 0x2ae05880f30216) (w 0x31e6388163141d 0x4c4416892911bd 0x18ac24480f307aa 0x5a605884a30156))) (q (q (w 0x1240f9c1f10335 0xb3e201843f00a2 0xb3c16dc2170cad 0x2a2167c5c50386) (w 0x10f445c80770322 0x4ac167892911be 0x3cc1ea810b02d2 0x2ac3158489091a)) (q (w 0x912054c0b10946 0x85442d80dd1252 0xf5409582110426 0x2ac315848901e6) (w 0xa1a0b4c0b10946 0x2c2c0cb42458722 0x2dec37242cf8f82 0xe3465b832b1416)))) (q (q (q (w 0x2064143810b0722 0x3742e582cf032e 0x1f541228c70859f 0x29ac2e582cf0de6) (w 0x4c4562844108b2 0x374079810b02d2 0x2c425180ab0c56 0xe0c58a41698152)) (q (w 0x8c561860f075e 0x6fc098824f003e 0x9844c18d28803f 0x7c09586570e36) (w 0x1b9c0e686ac803f 0x122400f80a8848b 0x18ac0b480f307aa 0x2a9c05880ab0946))) (q (q (w 0x7e05884a30152 0x1a743ea898f1759 0x1a645e887d08153 0x1b944ce86f48157) (w 0x2c400f8d43022e 0x339c281878282d3 0x61c3b342619416 0x4fe09f82610c86)) (q (w 0x2f841c6888f18f6 0x8a41c880a300b6 0x81c08b84590456 0x61e31583c71442) (w 0x8a601383910455 0x8a4063838d03cd 0x10fc02c833d0456 0x28840c388df0126)))))) (q (q (q (q (q (w 0x42c10380270262 0x7c07983d502d2 0x18ac244848d078e 0x79a013c0b10946) (w 0x25ba063c1bf0662 0x31c09f85ed0b16 0x16c14b838d1442 0x6a02dc0a31472)) (q (w 0x42c02d80c79422 0xf5432d8169022e 0x122424683c701e6 0x9c63d84a30c56) (w 0x24ba013c01f0162 0x19e432e87090a0e 0x9c20489e90e0a 0xf1c079811708d2))) (q (q (w 0x2c463d84a30c56 0xe440634027803e 0x2c408b8c7b004e 0x2aa42964027803e) (w 0x265403d80870d1e 0xd0c01e83910036 0x31e52d84b880b7 0x31c0d6805b0321)) (q (w 0x42c18b83910036 0x128c013847302d2 0x282c6d1405b8162 0x45c42382fd0e3e) (w 0x9c02d847305ee 0x2c4251801f02d2 0x42c431405b8216 0x4fe2f5869a818f)))) (q (q (q (w 0x61e3e985c70ee1 0x4fc0e8807b054a 0x17141c6801b0152 0x7c08b810b105e) (w 0x9c23982f702d2 0x81e02d80b10946 0x2ac05484fb027d 0x2a62e2838d0036)) (q (w 0x10040278d2d0791 0x2a4049c0930632 0x7c08b810b040e 0x9c23982f702d2) (w 0xc09880b10946 0x16c05781bf01e6 0x24e41780928153 0x2a409fc3390e3d))) (q (q (w 0x6fc0578093073e 0x3cc001813100b6 0x2c401384730946 0x85c09581c880b7) (w 0x64403b8a628153 0x128c079810b0152 0x2c402d8169003e 0x5a425180c68153)) (q (w 0x9c23980a9105e 0x128c21e40c78162 0x9c23980a9105e 0xe2c38440278162) (w 0x19e432e87b70492 0x9c03b8023056e 0x16c00f80f30036 0x298a013c0c7015e))))) (q (q (q (q (w 0x16c0548027013a 0x7e05884a3003e 0x3a013c9df0f99 0x251c00d400f83be) (w 0x42c25b845e80b7 0x2a63ac85dd08d2 0x3cc57f8481045d 0xe5422c805a8163)) (q (w 0x31e13f87d480b7 0x2a624b80b10151 0x1f5c3ea805b0879 0xb2409784a31112) (w 0x1e1435b831f0152 0x7c07984270eb2 0x42c34282c880b7 0xc6c23b40a988d2))) (q (q (w 0x42c42882fd061e 0x2144054812f01e6 0x3c00d40b1803e 0xbdc52989b50d4e) (w 0x128c0588473103a 0x3cc42880a9025e 0x5a007c87f003e 0x3c30e80b19212)) (q (w 0x55c412400f8216 0x28421e8441032e 0x109c09784a30e0a 0x23fa0b4c01f01e6) (w 0xb2409a84b5047a 0x3cc00786ab02d2 0x161455e400f80b6 0x3cc09a80a50052)))) (q (q (q (w 0xc7c3534135803e 0x128c2f889ab0e0a 0xc541958135025e 0x3e00f80f3001e) (w 0x10f4220815712d5 0x109c44d805b0946 0x4d6007801f01e6 0x1d3c09a81370591)) (q (w 0x16c234800f0d5e 0x2bfc563847c801f 0x34d202dc00f01e6 0x3c201805b025e) (w 0x6a007c01f01e6 0x1fec1ca870512be 0x4bc07986691936 0x45c462405b803e))) (q (q (w 0x31ec0f68850826b 0x31ec23983c9087a 0x2842018401026a 0x3c00f84a300b6) (w 0x16e1e3847c801f 0x12045ed822f0151 0x3e079800f15fe 0x1f0436a811d0ee1)) (q (w 0x7c1c7800e8153 0x84410a84c8801f 0x3cc20184810426 0x7c0078129024e) (w 0x2a42598026823b 0x9e117884308be 0x1d3426f83671195 0x222c4bf87590d92))))))))) (q (q (q (q (q (q (q (q (w 0x6d419880270bba 0x1234245838f0726 0x42c240847d0812 0x2bfc16483f508d2) (w 0x7c007812900b6 0xb22007c11d01e6 0x42c1e584a30502 0x8bc427402788d2)) (q (w 0xb2457f8481004e 0x10fa02dc0f30946 0x7c007805b0376 0xe4c4788708801f) (w 0x3c05782270216 0x7c07983950036 0x1c34417854080b7 0x3c00f838f0c5e))) (q (q (w 0x3cc38d820d15b2 0x9c21e405b80b6 0x16c00f81bb0153 0x197202dc0f30cba) (w 0x2bc079805b0bb6 0x25bc342405b801e 0xf141c78b2708b2 0x11a428785a308fa)) (q (w 0x1c4c59e411d8bba 0x117c00f8127025e 0xb242ee84690216 0x4bc240800f015e) (w 0x47420480f3003e 0x23fc21f85850592 0x294014812f024e 0x7c079810b00b6)))) (q (q (q (w 0xcc2014c00f015e 0x115c31482f5091a 0x16141c78b2701e2 0xd04251843f087a) (w 0xa4050800f037e 0x1164514405b803e 0x100c198838f03b2 0x9c05081bf087e)) (q (w 0x2bfc1e3848d0916 0x177401480f308fa 0x7c02d81290592 0x1774054800f015e) (w 0x28402d81290592 0x3c057801f0052 0x129200fc49b001f 0x2e2c42b4027801e))) (q (q (w 0x155c29089db13ce 0x7f414c85910b26 0x37463d850f1236 0xa621a80770716) (w 0x40c0f989430331 0x110c2868bc90792 0x14c02880490052 0x1a62014c38b03e2)) (q (w 0x1f443e2877509da 0x26540c6405b8dea 0x147c44282270dca 0x1414428805b0afa) (w 0xe2c00d844304e6 0xb6464c877080b7 0x24d405782270626 0x1b9a052cc7b0156))))) (q (q (q (q (w 0x29437a86e511e6 0x116402d80a598f6 0xe2c014843b103a 0x1f9a014c3cb0036) (w 0x16e06e875d0132 0x274c3bc879b0ef9 0x1474189852105b2 0x2bc1764099844e)) (q (w 0xe2c63d805b0132 0x202c1e5801b0216 0x16e0018131071a 0xe0c53981331385) (w 0x16c1c584430a1a 0x7c1c6810b0052 0x4e40988027001e 0x16c252401f8006))) (q (q (w 0x100c286838b0886 0xc09c800f003e 0x2c10e89a08053 0xdec1bf860902c2) (w 0xf24081819903e6 0x100402780290362 0x4c40f8801f00b2 0x309200fc0030272)) (q (w 0x4c40a681f1046a 0x11fc0a540298006 0x18c1c682cc80b7 0x3354547819900d2) (w 0x4c40f8814d0052 0x25dc0b040298006 0x4c40f8802902b6 0xe2c05240298006)))) (q (q (q (w 0x6c0cf814b0133 0xedc15680691986 0x332c0cf40a583e2 0x42c04c40a980d6) (w 0x10b45a9828e8133 0x11241e483f30796 0x52c0cf806b08c6 0x6c60189410132)) (q (w 0x2c36e82370562 0x42c1db8299014a 0x52400f81f10272 0xa40818101028e) (w 0xbf2014c0030262 0xe0c014406b827e 0x1cc40d5879e8053 0xedc14c801b1282))) (q (q (w 0x1b741db82b10133 0x2960ae81f10666 0xed4055c9bd0295 0xb3413d80990292) (w 0x42c052815d03e2 0x524055817a8133 0xedc1c680988157 0x5dc1c181f10156)) (q (w 0x4e4098801f0052 0x300c51d40998006 0x2a04cc01f0132 0xedc66180cb16ba) (w 0xec406640cb83e2 0x29cc0bd40f3829a 0x2c0678101006a 0x2640798cc30196)))))) (q (q (q (q (q (w 0x294025805103e2 0x7c01481770706 0x26608580030262 0x7c4052c13f1425) (w 0xcdc2ac817a8197 0xe0c0bb81f10292 0xc098801f0052 0xe0c04c80cb0132)) (q (w 0xc098802902ee 0x7c41c580a48053 0x52c0d14099951e 0xcdc0b085cb00d2) (w 0x7c454780990292 0xccc1618c248133 0x2660f88099014b 0x2d72052c1f10149))) (q (q (w 0x1292065c0030072 0x2e140ad83eb00b6 0x40406583c3078a 0x335416382bd0016) (w 0x2aa065ca8f03e2 0x16402b8b191762 0x5841c580690332 0x29454780cb0292)) (q (w 0xa41c6801b0132 0x4e409881f1003e 0xdfc51f401f8006 0x287c48a8aa28053) (w 0x1a619683150216 0x1a204cc12b0425 0xa61c6801b0052 0x11c2034c3c700b5)))) (q (q (q (w 0xa0424280e50cca 0x10404483cf043e 0x512044c191035a 0x296207814301b6) (w 0x6c055c57d0de9 0x36e26c822e8197 0xeac43b82990cb1 0xbac13340e58642)) (q (w 0x163c336852114e6 0xeec18240f38ab6 0x1bac3ca8601077a 0x4761c883950ed2) (w 0x1cda098caaf0951 0xefc1dc811d127e 0xbf208ec7970bb6 0x4743a841358c02))) (q (q (w 0x4de0a5822e823b 0x13e20a1cabb035d 0x72c4dd414d8396 0x6365d284a882d3) (w 0x15842a385170791 0x187c42a8290836b 0x20fa0e5cc1b0482 0xe6423581cb07a6)) (q (w 0x11e410441cb878a 0x77e5d28dc70952 0x4b437c81cb0645 0x1d841c5878d0766) (w 0x96400d84d30a96 0x97406e81df0d7a 0x5341c5878c8397 0x1be435e87ab029b))))) (q (q (q (q (w 0x7b40078b1683db 0x96400d810b025e 0x72c10480dd03be 0x8241eb84ab04ba) (w 0x18420e5c25d0396 0x3740da814b06b6 0x168c0c641df8396 0x16f43398bf31032)) (q (w 0x1f543fa825d0b66 0x18743dc86870c1a 0x77c1ad81b50716 0x26020c6c0dd0396) (w 0x133c0d541b588ea 0x72e30f808d085e 0x202c1cc88510211 0xa1402641df850a))) (q (q (w 0x27e0f4809e83db 0xc1a01bc121006d 0xfd464241e99292 0x7f62ec851a83e7) (w 0x19a0f4c1e903f1 0x7e60a584e50832 0x2a92103c82f13e1 0x85e34e820710aa)) (q (w 0x79c36d8c1103f6 0xe441af801b06f2 0xe2c1c986f90f92 0x2154103898e843b) (w 0x79c1c8801b154a 0x1be410e865f0db6 0x1f240c683930716 0x87e23c84730cd2)))) (q (q (q (w 0xe4400d8413042d 0x1e3432f86db03ce 0x7d41c5821d0d0e 0x97437c87c9110e) (w 0xf2210bc21f0726 0x6344438bc70186 0x87606e82170cd2 0xe4435e814d0035)) (q (w 0x42c09681250df2 0x19a410e87ab0766 0x342096c0dd042e 0x268c20b83a90532) (w 0xc0e7869d0aa6 0x26642b086f90f1a 0xde430581e70b46 0xf240a58561127a))) (q (q (w 0x1af40958dc70b2e 0xd8437c878d02d2 0x6341af83930716 0x4b43b083910036) (w 0x5a435e40d18f56 0x1be41c8801b1082 0xe2c3c6812d0ec2 0x5e20a6c7ab0726)) (q (w 0xf5c1e48393126e 0xc0a58887029a 0xe068812d000a 0x210435e8d530e01) (w 0xe441ec86391296 0x1e343b0812d110e 0x17bc35e40d18716 0xf6400d8c1b1082))))))) (q (q (q (q (q (q (w 0xe2c3c687610722 0x2b54252412d85a6 0x14142d4801b1836 0x100c66787e70722) (w 0x344171812d0416 0x313c06e861d0c3e 0x1c4c3a387f481a3 0x2544254412d8f1a)) (q (w 0x6c60d812d0b52 0xc16987610c3a 0x37406883910716 0x11040d94003989e) (w 0x177447a87ba81a3 0x1be442a8bfc825b 0xccc1968c5c829b 0x8841d0818082d3))) (q (q (w 0x6f41ca80770036 0x6f20bcc11d037e 0x202a0c0c1eb0136 0x175c096418d872a) (w 0x1f24300818d05fa 0xeca096cd610ec2 0x24cc3bc418d824a 0x42c1d941b38bae)) (q (w 0x7c407e8486839f 0x1a740e8867a83d7 0xb842df830a842f 0x85c0f589e318ba) (w 0x1f5463386db01fa 0x1be43dd87610f92 0x3bc5f441eb825a 0x7ac1bf8155076e)))) (q (q (q (w 0x319c36d81f101fa 0x1eec3b087c90faa 0x29ca0f5c12d0df2 0x3bc0a98217806a) (w 0x1b4077c1a30332 0x278c33d81d10d3a 0x7c40f5833302d2 0x1f5463386db01fa)) (q (w 0x1be43dd87610f92 0x307c3c64169825a 0x73433d41eb8ec2 0x1eec0f581690d7a) (w 0x1d843ea812d0df2 0x1be40e781ac82d3 0x265a0e7c169025a 0x6340b440038006))) (q (q (w 0x4b437c81cd0d7a 0x3ea096c1cf0faa 0x47400040fb88f2 0x5a608e86348003) (w 0x2bc20e7c11d1739 0x47443c421d823a 0x8a608e8974843f 0x62071c11d01c5)) (q (w 0x4741004019823a 0x88608e82208403 0x112115c11d0781 0x4743fb4045823a) (w 0x8f608e8832846f 0x18212cc11d09b5 0x4740444061823a 0x29608e80a48113))))) (q (q (q (q (w 0x13208ecb6d03e9 0x1320facdb70722 0xc0fa404d872a 0x28e05186688007) (w 0xaa022c6010089 0x6940b1402b8722 0x7e004801e82c7 0x46a075c0eb0229)) (q (w 0x16c57f41158bba 0x46e2ba836a80b7 0x17aa0fac5cd10a5 0x15c421642618bae) (w 0x9ee2e7828284cf 0xbf2022c1c70089 0x8e40aa42818b96 0x266a11cc48d1a96))) (q (q (w 0x3741b5428396d2 0x15744cf825e852f 0x2f6417e425f88a2 0x1be40e987d4854b) (w 0xb433442ad8f1a 0x7bc0aa815901fa 0xc7c08881b28563 0x10e0218640859f)) (q (w 0xbae37088e30ef1 0xf403c82b10d39 0x6bc0d6810b043e 0xc5418e863d0e4a) (w 0x1af437087250fbe 0x57c1b28363059e 0xf63bc82eb0732 0x65c009816d0149)))) (q (q (q (w 0x5140d688210c2a 0x4e2608111039a 0x296454891f0a69 0x51609d8395119d) (w 0x57e22c82c711d5 0x72437b86ed0df2 0x15fc4eb813b049e 0x5141c7801b0ae6)) (q (w 0x15f40f18789039a 0x19a209dc1450036 0x1bd20a2c70f0ae2 0xe3400d857d071e) (w 0x5b40e8869882db 0x5b61c6801b0afa 0x6a158c3950b89 0xac60b682b1147a))) (q (q (w 0x1e241ca857d0035 0x5b42e282b103ca 0xb3e01981528563 0x1be2175c123013d) (w 0x74c37342ed86a2 0xe1c0d142f58ece 0x48c4b142f780da 0xc2e2f1870e860b)) (q (w 0xa5a18bc12119bd 0x15ec50642978af6 0xc6e16c89308633 0x10b218fc2a30031) (w 0x1d9a198c77b1b7e 0xc0219fc78302de 0x1b9a180c12b005a 0x4ec17e434198fa)))))) (q (q (q (q (q (w 0xd441c58ca086a3 0x7361c781cd10a2 0x175c5c3813d0625 0xce417e413d85b2) (w 0xb842dd85ae86a3 0x76c1a8824485c3 0x73409d80af0716 0x52c52e41cd871e)) (q (w 0x175c1d1436b84e6 0x60e0c180ae86df 0x1af42af850f089d 0x1ab413086bb0306) (w 0xf841c582bb0036 0xdde06e80af0732 0x2bd4197837b0519 0xcd41db428d8d8e))) (q (q (w 0x60c35643918582 0x1af41c6801b0716 0x1a940e48377051a 0x7340eb88fd051b) (w 0x2bd41c1839086ef 0x75c0e481bf06ee 0x7dc4d24377839a 0x20bc06980d700ee)) (q (w 0x1ab40b7827306d6 0xdfc03682bb1986 0xa341bb821b0716 0x75c0e486b5037e) (w 0x32b20ebc1cd0d4a 0xbf20fbc1cd0716 0x75c36085d104da 0xe340e681f7015e)))) (q (q (q (w 0x75e13480ae839b 0x52a0e6c38f0399 0x214417e41f78b86 0x90c123822884db) (w 0xc42146c35306aa 0x15f43e84353928a 0xd4a1c8c01b06ef 0x6c44f87d9064e)) (q (w 0xe6635b86f30222 0xcbc13488d51701 0x32e21c8c3910732 0x22a21cfc3b71986) (w 0xdac139882f003a 0x2e0446d806d04d2 0xe7c19783ad0722 0xe340df838b0732))) (q (q (w 0x7605781cd071e 0xcbe6c989450625 0xd4a1b5c1bf1849 0xdac18a8335113e) (w 0x2bc3798111003a 0x6c1c781cd0d6e 0xd4c00d401d871a 0x15cc13488fd113e)) (q (w 0x2e0400d82c70faa 0x23f219ac2bb0582 0xcd419387d90306 0x2e0437981110faa) (w 0xb0415d838b0ee2 0xe3400d801d058e 0x2bc0e686b7071e 0x73608b82fc803b))))) (q (q (q (q (w 0x7241c7801d01d5 0xfdc0a5401d871e 0x4ac00f821081d7 0xccc3f081590393) (w 0xcd60df801d0066 0x354037885d0791 0x40c0a78149019a 0x321b5c3b702f6)) (q (w 0x2ca17bc0fd05ee 0x1bc03183c907a6 0x9427884ab033e 0x5ec1b581030292) (w 0xe341db832d05ee 0x259468f40b38706 0x49407e800d00da 0x5ec2ef8a728293))) (q (q (w 0x16c41780d685ef 0x53c25480b3032a 0xcb40a482f70206 0xe3414340b3876e) (w 0x84c68a8c5d143e 0x2cc095801f0052 0x741db832d0292 0xe2c1c18335037e)) (q (w 0x2ce09589dc8053 0x526080812502a9 0x52410a801f02a9 0x2ce19681010166) (w 0x60c46083691439 0x1c00685731a2a 0x2cc5758c890016 0x6fc057801d0716)))) (q (q (q (w 0xad400d82bb066a 0x71c5c040298052 0x12a2059cc5915ee 0xbf20a4cd631a96) (w 0x1f542b981838a92 0xcdc44f80af016a 0x71c1c6801b003a 0x6fc15d83b70716)) (q (w 0x7401486dd0166 0x307409a80c8832b 0x1b2c15d83b7066e 0x1b7405981bf0716) (w 0x4d60ca8029003a 0x1b3c143c55f0a29 0x15e42bf86db13e6 0xe3400d81350ae6))) (q (q (w 0x2cc15d81950daa 0x4d6014801d0dba 0x1bf465085310de9 0xe2c15d83b7066e) (w 0x7436e80b3037e 0x1be20cac1350052 0xcdc09a819500ca 0x1b7405982bb076e)) (q (w 0xa400e80af037e 0x32a09ac3ad00cb 0xe0403240cb871a 0x221c07f8a24832b) (w 0x39e01980e702b6 0xa40df8af70716 0x7409a819500ca 0x1be42b983a281ff)))))))) (q (q (q (q (q (q (w 0xe2c43886f30682 0x2bc07f85d70052 0xbde2878a02826b 0xb6443086f7026a) (w 0xd041c6887101fe 0x2bc37981950716 0x2f403283610052 0x27cc3e940ff8052)) (q (w 0xb9c17b801704c2 0x3fc1c6838b0036 0x1941c08029015e 0x3fc07380b281ff) (w 0xeb40df801d0052 0xe2c032838100ca 0x6fc163832880cb 0x2ce00e8065065a))) (q (q (w 0x39e37c81c70db5 0x19419681bf0651 0x39c3ea40ff803a 0x17c460e82fc81cf) (w 0xcb40e380bd0b7e 0x39c2b9801d00ca 0xad400d80290166 0x17c448c413581fe)) (q (w 0x7419680bd0b7e 0x19409a801b0ae6 0xad401480b301ce 0x15cc13640bd81fe) (w 0x4d41b78230826b 0x1b9c2b9801d015e 0x3fc15a801b017a 0xa405980e700ca)))) (q (q (q (w 0x1524300834080cb 0x328401480650192 0x2514145402980ca 0xa61c5802880cb) (w 0x86416680311689 0xdec1db81010436 0x7419680290386 0x1a059c38d037e)) (q (w 0xbe09587c7005e 0x74092801f05b5 0x309a05ec0290386 0x8d41db40e78716) (w 0x129a07fc33302a2 0x3dc07f85270cc6 0x12c07380bd05b6 0x740df819d0346))) (q (q (w 0x552073c0290386 0x2f44f180ff8666 0x70c073837f005e 0x6fc00e80b30052) (w 0xb6c0b08154826b 0xdfc01780bd026a 0x2cc01481c301ce 0x2c02017c1bf003a)) (q (w 0xfac25540e78256 0x4d407f8038826b 0x2f4014801d037e 0x7405e81bf02a6) (w 0xe40738a728073 0x70c00e81bf005e 0x7445c0402f8052 0xb0c15e8b47171e))))) (q (q (q (q (w 0x1c00582da8073 0x2d41db8333017b 0x70c05781bf0706 0xbc07e80b30072) (w 0xe601481c3003a 0x274c19b81c914ed 0x12ac0108960816b 0x7c04c402182b2)) (q (w 0x274c05a80bd0042 0x3f405981bf066e 0xa40e1801d005e 0x1f4427d8696803b) (w 0x1f5401480af0de6 0x1d200fca3b0072 0x2bc00e88c90ba2 0xa400f816d0716))) (q (q (w 0x17445ef82fc8043 0xe2c0b6801d1192 0x7c057802103a2 0xb9200ec38f0052) (w 0x1a4200fc867185e 0x2bc09f801d0bc6 0x1f42010c01d1466 0xa63c4869903ca)) (q (w 0xe4c1ca80210035 0x73a010c12f0e82 0x327c29282f101be 0xc3418882050a22) (w 0x89c28f85890a3a 0x1f1452887e4805f 0x25641d2802f0f4e 0x110414c84c303b6)))) (q (q (q (w 0x3341a388e70ad2 0xc541e48105019e 0x11a46a583cb0312 0x12ac45181590292) (w 0x44002801d14e2 0xb46e381bd02ba 0xe5400d8bd90042 0x2bc1c9813f0e82)) (q (w 0x860df812f004a 0xe7418e87e30519 0x1074066402f8642 0x22c4035403981aa) (w 0x2bc3a0801b17b2 0x4bc00e83950726 0xf5c47640218042 0x1bc03683c9000e))) (q (q (w 0x17140df89fc8133 0x741278021003a 0x7412740b38042 0x40c04c40b58042) (w 0xb4180815902a6 0x2cc05a812b0b8a 0x79c010801d037e 0x1f4204cc021003a)) (q (w 0xbd43b840b39a4e 0x2f600e85c4816b 0xb412740df8042 0x37e010801d01be) (w 0x1c13b841b0c21 0xe418081590466 0x40c0128dc70792 0x93c06f812b02a6)))))) (q (q (q (q (w 0x742e2809903ce 0xf240348021037e 0x20bc0028dc713aa 0x6fc09581530206) (w 0x17140f3824f01be 0x1604c801d0042 0x2f2a003cd2b0a91 0x29c407840218276)) (q (w 0x960bf80f7003a 0x1fc1b388e30765 0x143c2871b0daa 0xe600e80f10252) (w 0xe412885c311e9 0x60405784eb0afe 0x6c04a8005004a 0x3c409481d9072a))) (q (q (w 0x15f40f04025803a 0xe600e83950036 0x10945df89871769 0x1a606780350792) (w 0xd8447087990f15 0x154c30c861110a2 0x1a442e83c90836 0xe42e1859703f2)) (q (w 0x2bc1ca801b012a 0x15c025805902ba 0x764012808f037a 0x6fc00e80f10252) (w 0x106c2a98ae48073 0x7e4034885d0792 0x16ac275857f11c6 0x57405783950036)))) (q (q (q (w 0x6f402b804b00b2 0x4a40ec8025011e 0x1b541b381bf01e2 0x7404a80390f0a) (w 0x12c47185968097 0xe43c286d506ce 0x23c0de80af02ba 0x2540ec8129004a)) (q (w 0x9600e81bf01e2 0xe60a0809f0e35 0x17412089450975 0xe40b980630806) (w 0x1e143b880050136 0xe5400d8377003a 0x11cc37f404b804a 0xddc1e280af04d2))) (q (q (w 0x19202bc3950036 0x27c402e86230482 0xe40ae80630806 0xddc02b809b0096) (w 0x6c00e8785000a 0x9b201cc025072a 0x2bc025c26904e6 0xe61ca803911b6)) (w 0x7409489eb1935 0xaf 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1841990940500246534),(1,131955825270896),(2,14429511713),(3,864793393640726561),(5,98967590600843),(6,98967590600851),(7,14161666199),(9,2454419179369517882660587839938585),(11,15704932475),(12,2231312664056356490545854004060174),(13,1425454),(14,14429986849),(15,460567799948254469769303048328),(16,927802549288050713),(18,7932937708647442497569),(19,118211393142935),(20,105562780778529),(21,132505044115601),(23,41208542484254076429925040173692960774),(24,132505983500321),(27,4243161012903638130719),(28,532378599055512944693662711841),(30,4868238853331764740568018046943263),(31,1360489752121910333479434318603987711279972369),(33,262473513392659557448776220687),(34,30226724568576032986357789),(35,16174653495),(37,7933059320678506676279),(38,131952066642038),(43,7932816107058248818721),(45,995412080043081874),(47,12953460790),(48,16617317561419300461217300369379508230),(51,936862535705043083),(53,102262769565751),(56,136353804140654),(57,67077927714849),(58,837756400029253662),(68,19608425387565177549578421801301827606),(72,121506236358689),(73,64080706283422559432220811),(74,864793393505976353),(75,62870636662092568835793031),(79,5866771763054372855950),(81,72543186917134474973069424),(82,1121528263040221298),(84,507612241893141447603477659787),(85,86868868063262),(86,510079659085119510680716787846),(87,442401),(88,8633630234125181313046),(89,105563720302625),(90,864793393640194081),(91,508960090381549645),(92,837756395733647374),(94,118208104366113),(97,968387732828217458),(99,1080930988697903200),(100,85767947034655),(101,106113476190238),(104,114905475416152),(109,16711041117),(110,1007731),(112,4501415422235299274771),(113,34456525915544701768908806),(114,8892389055965251952672),(116,8117414157133615882380),(117,995413729176305865),(119,465513817597054339790572494988),(121,596758129821416697581024059447),(122,14362820694),(124,1080992566382862450),(125,64986330538815023928729714),(131,4462655047742924050855373231497355),(132,105561304514670),(134,292766964819157017),(135,58337017197027276717432967),(137,4353868500592926908441),(138,391845606865551379),(139,15705235579),(141,67077927690343),(142,9187446938086566723698),(150,1080944732324888602),(152,7933045760945316683802),(153,968391028410359922),(155,136903627751538),(157,61029405171737),(158,4243016879570331901977),(159,12483223607),(160,968361341193633888),(161,510087517065621115426339807258),(162,8855364977177434046575),(165,121510464962674),(166,72543149947066438432186400),(171,16712081486),(175,1085496716705669265),(177,102265050619931),(178,14362296430),(180,1751918947952836614),(188,14525389882545827819879295774640319200737173446674),(189,544750443661998666759114227858),(190,9150666026732873007160),(192,7637668203529170501777),(193,102262501130336),(194,544997684231733304),(195,8633913948806540812302),(198,118207768846450),(199,56826413324833400894414988),(200,17594266599438),(203,53332220182560),(213,17044175241230),(214,17594266632214),(215,17594266632206),(216,1085485721589457035),(217,72542411883648703992881174),(218,64987621918987124745617555),(219,302093037066712476841127903264),(224,1121528812259508382),(226,292766415130451997),(229,37177826616394118884220950),(230,128657289822318),(231,149740858032515981467977709750960246636550),(234,1049405241550372920),(235,7718420513),(236,105563586428961),(237,16711630971),(239,1117024657171030063),(243,105563720744993),(244,132506923581646),(245,72542633231058545368358938),(246,131949583581231),(249,914309346820218950),(250,4464575989931483717654),(251,8154429267757392314423),(253,211686776753045521),(254,4058752127208774098982),(255,128656887890123),(256,277331515976455218006417620998),(259,1058462474557333643),(260,94018043199622),(261,98416089710726),(262,124804368777350),(263,14905419600110310195234),(264,92918531571846),(265,95117554827398),(266,99515601338502),(267,995381839580504201),(270,14942074387581001416719),(271,14351814606019314769930),(272,18278913343952997211766540052165967886),(274,86871619977249),(276,247605841542286926641138581510),(277,297135835857889432578000748568),(278,4353927053985890902057),(279,16711909490),(280,136901345615986),(283,2494983993135695768517623094181919),(284,527426234951974958342899630214),(286,272377034186562443665748516881),(287,8855274885936318767126),(290,6862900447730471485473),(293,15704383584),(294,64983821448313937288486929),(295,105563720712225),(298,8855085734206105837599),(300,14315123814493904920648),(301,1058470171138973835),(303,1085496716705767610),(304,549502383638896687),(305,1053937981860438154),(306,7084207329024163233825),(307,508950743660150798),(308,7718420535),(309,355810211166109718),(310,16643997806),(313,1121514519010951282),(314,864793393237540897),(316,132506923270320),(317,302093943761077187263253110816),(319,67078129066087),(320,136347630067822),(321,128650780237871),(323,8892389103251701997713),(324,15704481856),(326,2474701577789425125520500542619654),(330,16174211127),(331,7718363215),(333,304564381902401096526481186848),(335,508960090381361169),(338,113257885909039),(339,544971291791458321),(341,508942495779127313),(342,1080969474289303585),(343,7084261373319203307553),(344,79172287078433),(347,62568995426430379329896481),(351,1121458985888251936),(356,1753174),(357,3624255518),(359,6235720156976914792593),(360,67078128984111),(363,117110606110834),(367,102816485367922),(368,1121511768084078706),(369,102816350888050),(370,102266662445202),(372,98968060182643),(373,5866771764703640297614),(374,8855301933377975492641),(377,544988887400505424),(382,8188248174),(385,15839207605),(386,5903674262249740066952),(387,132506923532469),(389,62265066780993349730877487),(395,36574249231378683204657183),(396,463918595677175822),(397,36574359992890324420911129),(399,2292184662246825320349705143836686),(401,292764215570325529),(402,837725607931666454),(405,136352327991353),(407,432375804153159702),(408,594281948617983995417262080014),(412,7986438199),(414,66496713050082214595928203),(415,864793387331739675),(416,6862900449929494741025),(424,67077591752759),(425,4353863977749698699286),(436,67078330368055),(438,16107036762),(446,74960485203587713462968342),(461,83567246057496),(465,64878904459323),(467,35738154893344),(469,35737886392352),(486,17115838912022843758725403590038470662),(488,62871780292669494613074056),(490,134704335569011),(510,14362001441),(511,118211795861618),(514,927843788423544859),(517,8855365002463449587776),(518,4501442453181932240922),(527,134156593750109),(533,3948040130970779901969),(550,549504033309073455),(553,62569475050789542951002254),(557,66498004470788910746787873),(560,941365585442832528),(561,131955422773392),(562,136905372819534),(565,1080969473349263407),(567,47152055005101508593631263),(569,118211795902578),(572,118211661160562),(573,8892389110401145151686),(575,116562393710707),(588,29319845736439718850330655),(591,436899747295928352),(592,265729972281516054),(599,436899196600541213),(604,9664651280),(605,2474726338101368071612739061293082),(607,8117283551094550700171),(618,67077591982135),(619,1117005970171084857),(627,3579078195460010385430),(628,508960090381475872),(629,927847086824210465),(631,15704481846),(633,481935193410887691),(634,463918595744325646),(635,128653464657950),(636,355810211233259542),(638,63229301415995),(640,105563317084184),(641,67078129041473),(644,194621209395299),(645,544971292731129894),(646,1917155),(647,1859699),(650,1085497266461343889),(651,124259244089458),(659,7932820613957418115208),(667,1085481322602963049),(671,12952453150),(676,12483256416),(678,58033826439365945212018721),(692,1121528812594897041),(693,7718396007),(694,1080992565912526906),(699,66496823744058005826723980),(705,66498004475292510776819745),(708,463901001410535466),(715,118211795402866),(717,1121528809910419486),(721,134705409843314),(722,1121517266447605874),(723,131954281144384),(727,134154512908402),(728,1116998271308333089),(730,1017931727581429874),(731,16712114290),(734,16443416690),(735,16443154546),(737,67077927714871),(738,105563720646689),(741,16643973235),(751,7416298266895443984529),(752,302093943945625702691460816978),(753,67078128787503),(756,545000433077911608),(757,67078129016879),(761,67078128984143),(762,995348849868939296),(763,121510397894811),(764,842271545871089778),(778,53332488683552),(780,136905037152370),(787,1117025214511251644),(788,7933054828629254725777),(790,549505682912428097),(792,62870636581025026764054663),(796,968390482009923719),(797,132506923434153),(798,14315123789751604543522),(799,11053922031468704976763639736124109587891098009634),(801,1116998273186873401),(803,16711614645),(804,16711614578),(805,1121520566459342962),(806,118211392823431),(808,132506923532476),(813,118211393167475),(814,80273610948710),(816,936862535235526801),(819,132505379938449),(820,1080944184179867760),(822,132506923376816),(826,1116972981198831736),(827,1058459725644046478),(828,1053922586415644778),(829,391843406298734618),(830,414381198463688735),(832,128655343607866),(833,927847086958428193),(840,927847086018904097),(841,9150666030033823858744),(852,136902956515442),(857,8855432564711244300430),(863,86868264411159),(866,1053947878404218944),(878,869298093518168209),(880,1080966172666748955),(893,71335294236808805858263178),(898,80273610948662),(900,837749804301860922),(902,864771402066083904),(903,927821796849270862),(905,136904970092658),(909,80273610948704),(911,12483223610),(913,436896997308817433),(915,1085496717242679497),(919,1121520564580032626),(921,8375353294700285845542),(924,1053947874176147489),(925,136904365719666),(926,128657222721642),(927,968390482010407062),(928,118211392749703),(929,544988887132012576),(932,39050169883488129383140536749348503602),(938,644071375254192175),(945,66497856833785376866967579),(950,1117010367815032890),(967,136904365981810),(982,508960090113048608),(986,1085495067438227601),(987,463901001343385614),(988,136905036890226),(990,463901001544753174),(991,35667481079691416485224473),(1003,716134467521413152),(1012,927820691699654671),(1015,4464575984431777832985),(1017,15705055355),(1020,124807254859944),(1024,16107815023),(1025,78622665596944),(1027,544988887400505376),(1028,396364601467789343),(1029,16107552879),(1030,614076293754570188337744969758),(1032,35667370426252419142180911),(1033,128107534688406),(1034,1117022462577901683),(1038,132505379938511),(1039,1058459725644292241),(1041,102261426741275),(1043,1121511768487010418),(1045,544999333566021687),(1047,116562259992721),(1050,842216563175317526),(1051,4464621008333423632416),(1052,29319808824925078294028319),(1053,8855301932278463569979),(1054,1017931175476478066),(1057,15704998011),(1058,16644751479),(1059,16108044399),(1060,544983387358937113),(1061,409860003831472142),(1062,3579078213603831308302),(1064,2031735),(1068,436899197540114461),(1070,118211527385238),(1071,544992736429408312),(1072,481918149437308975),(1074,118211795427475),(1076,16375980203),(1077,132506923630800),(1078,67078330368103),(1079,132506923581642),(1082,1121528264315601077),(1083,544971293066715168),(1085,136353267253359),(1086,8855274878243026100282),(1087,16712081615),(1088,6862904954082770862138),(1089,6825826795254442287142),(1090,6040182823),(1091,118211795632242),(1093,117660630048832),(1094,117658348347422),(1096,136353803870262),(1097,508933149326360590),(1098,136352327532601),(1100,136350046019614),(1102,136352327721024),(1104,74962293205220706565341299),(1106,968388282987126926),(1109,9003069559997646307442),(1112,864793393238073377),(1113,1116976274834063392),(1117,113260301770782),(1118,12483256440),(1119,837755299443515453),(1120,1121495274805854322),(1121,9187446934790850691186),(1122,131957099806838),(1123,837768498281513083),(1126,544988887400448032),(1128,118211795402899),(1129,1117025214578163880),(1130,1121525511442636914),(1133,128654538301536),(1137,517946946456313882),(1138,6494024117452704669832),(1140,102258205515803),(1141,132506923434160),(1143,1085496717980852429),(1146,118208171499634),(1147,136901278662770),(1148,8670938105125499658439),(1149,66497783073830679860101260),(1153,515045623493308057539496787994),(1154,4353724365610353369110),(1155,1116998271174115361),(1157,355810211233259546),(1158,1116998270368808993),(1159,128656685875318),(1160,128650578780214),(1161,134156593627341),(1163,15704481907),(1166,292759816382890001),(1167,16711491698),(1168,132506923581610),(1170,711621523521404954),(1171,9187496483183851421810),(1172,134156593750236),(1173,3948067134974747607087),(1184,927828394320977935),(1190,436899193714614286),(1193,72846488431799445993488416),(1194,85770161840156),(1195,968390482010407111),(1197,1058463574136578253),(1198,1117025214578426056),(1199,4169256924873861890073),(1200,128102769434758),(1204,941318849084186656),(1206,5903674260600472608903),(1208,1085496717980688557),(1212,67078129066031),(1214,544988887064903712),(1215,14362271834),(1218,508942495779250208),(1222,553978492321464352),(1224,102262836305977),(1225,648548036309671951),(1227,131953878589552),(1229,128650780237934),(1236,355801964828901393),(1239,117658348617751),(1240,36574175471427284665638967),(1241,129207784562893),(1243,7084401006900166336668),(1245,2914833287466285522969),(1246,7919788142),(1247,3357699267022003896351),(1250,14430093431),(1251,4464503914743112024095),(1252,9150670556727424483535),(1253,1053947876122378273),(1254,75264634813603872468910150),(1255,118211594559694),(1256,136345482371159),(1259,11677851755),(1260,716158662482206859),(1266,132505916629165),(1269,83569393803297),(1270,98967590600758),(1271,4868288394206634112059699387482145),(1272,1058460275534078091),(1273,8633787881006215995425),(1274,113257147588662),(1275,136901680873582),(1276,4501415413990170116127),(1277,896281202939060246),(1279,8188223598),(1280,134155184070837),(1281,8892389113697733558444),(1282,828750302635163671),(1284,136905372811375),(1285,409860003831472150),(1288,128651048697903),(1289,869298094524858422),(1291,78617161973782),(1294,1116991675178483832),(1298,103916332540050),(1299,1058463574068936843),(1301,102262501130294),(1302,16712081601),(1305,864793392701202465),(1309,1581102),(1314,14430027799),(1316,851247403742085146),(1319,14765433011),(1327,124806650757288),(1333,16712073429),(1336,118211594150041),(1337,14832697501),(1343,508942495779258400),(1347,118210788843673),(1359,7084346957107501006992),(1360,131951999442974),(1361,869296444452053046),(1373,7600896314764337471503),(1375,927828390495969310),(1378,968388282986668167),(1385,1117025214578155693),(1390,7600923336362504347663),(1391,864774697849143329),(1399,1302574),(1406,963875878675734592),(1407,121510397894802),(1409,136355616514221),(1413,1116976276981891161),(1414,132506923630768),(1415,968389932053233811),(1422,8892141388778314014750),(1427,105563317993505),(1433,134156593750204),(1435,116010960453811),(1436,1053941280395296874),(1444,1053956125748215946),(1445,98967590625448),(1446,927840490828922958),(1447,7711662356395339276303),(1448,129207381893308),(1449,113254932537383),(1450,128655343706227),(1451,136905372278937),(1454,6789217058629136621704),(1456,927828388281180175),(1460,15704383535),(1464,4058499894839288782865),(1470,1531950),(1475,517946396499173414),(1483,136347495292967),(1487,869298093987987513),(1488,1116978473857392668),(1493,355810761995763743),(1496,128656685785135),(1502,4464580493531110973495),(1504,644064778452729887),(1505,3800470679781707800623),(1507,129206509478058),(1516,13825335343),(1517,1753207),(1518,1121528812259319953),(1519,102264246067216),(1522,7637672709877644050571),(1531,463901001410535438),(1541,7600923328665922953231),(1549,131948911910951),(1552,117653784223767),(1557,66498483964537087903039633),(1558,8117346603139205382289),(1560,8117382631936224346265),(1569,7896102763995906252934),(1577,9150395803062139101241),(1578,7859141725703172726920),(1584,70728027219221609805037674),(1589,7121258451955640074376),(1590,3947959048583220944910),(1593,864793391291850816),(1597,974963),(1606,1117021362931589240),(1607,1053944577990287390),(1609,136355146326136),(1610,15704481894),(1611,98967590600794),(1616,102265185591326),(1617,136351925067834),(1625,12483256374),(1626,1085462078800461854),(1633,869295894763380881),(1636,1080992565912625264),(1640,113262180917326),(1649,13825335392),(1650,128653330341916),(1651,15704383578),(1655,15705161839),(1656,12483256422),(1658,131953878491194),(1659,16107036768),(1665,896282853884354658),(1666,136355548954735),(1669,1080944184179867759),(1674,837749804301860987),(1675,55616380669045303061651592),(1676,48362825755862776908226697),(1679,56825306493165181198278796),(1680,105565599522880),(1681,711654509541597217),(1691,1117025212632244424),(1692,1117025214511046829),(1693,8892389113697934983342),(1694,113262180819002),(1695,963883582840430656),(1697,128653464559646),(1698,83572547919905),(1718,74960263297668294092652576),(1726,1053921484755968033),(1727,1053947876525031457),(1736,105563720204321),(1737,974944),(1739,113262583472192),(1740,13825335386),(1745,974938),(1747,72544182802608279392100431),(1750,70728027169676516144496746),(1751,13825400910),(1752,15704449130)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x175c53884750615 0x141ca85970036 0x1c32032c057015e 0x15c03289eb11a2) (w 0x19601c8005003a 0x7409e82270f11 0x124c2d74069815e 0x52c23984bf11f6)) (q (w 0x140413a89eb00d2 0x2764031801b0252 0x194004839502e6 0x19601c8025003a) (w 0x4a4280813b0095 0x12e01c80af003a 0x16d4081888302a9 0x83400d822713d6))) (q (q (w 0x197409f88810e1a 0x27640de809f072a 0xe4032809b0096 0x2bc002801d037e) (w 0x19dc33c4039804a 0x15f425d86290492 0x2204386801b044e 0x27c1ca865d02ba)) (q (w 0x740df89d9037a 0x12e04d80af000a 0x15c41780670c51 0x8d401d40658096) (w 0x41a01dc0cf01a6 0x2440a5406782e6 0x6fc094805700ce 0x140409d81f680af)))) (q (q (q (w 0x27bc4e54069803a 0x7cc21285610aca 0x66c07684ad0796 0x1c343bf81b900d2) (w 0x14044f5803b0276 0x1400e81bf15be 0x19402b89d9015e 0x9403783c30072)) (q (w 0x1a60b885768077 0xd8447188c104d9 0x6fc0cd81a302ba 0x1fe0028709015e) (w 0x15fc106873b04d9 0xe5400d80050e1e 0x6fc03780690416 0x29c204cc00513b2))) (q (q (w 0x1bc034809908fe 0x5e204cc065037e 0x2ec43c587210fba 0x26206fc2d910c2) (w 0x19402b803b09c6 0x9d201dc0250072 0x2660df870900d2 0xd8437d80df0035)) (q (w 0x3640b880e9072a 0x27aa073c01d037e 0x39c386847f14e2 0x1940578005003a) (w 0x62c30840e793b2 0xa8c6368077037a 0x1fc59c83950036 0x84433481450aa2))))) (q (q (q (q (w 0x82438782150426 0x740df870d041a 0x39c47a89d9000a 0x1044333841b0132) (w 0x74037803b0832 0x19402b89d9000a 0x37a01dc0250072 0xb640ce83610e92)) (q (w 0x11a423c80ed0bae 0x5c41ca84a90036 0x2bc00e81bf01b2 0x12a203fc9d9080e) (w 0x15fc03540df88fe 0x1fc38783950036 0x276403280af000a 0x27c05d852680ff))) (q (q (w 0x1fc38482750132 0x2764002801d037e 0x9401c806500ae 0x3464293403b8076) (w 0x52c04880df02e2 0x6fc03280570076 0x23d201dc039004a 0x3640b8857f02f2)) (q (w 0x2764025871b0f46 0x1c6401c80af000a 0x743c287710f9e 0x9401d83950036) (w 0x84134814a8097 0x8422986288043 0x5040dd850100ce 0xe5400d804b0252)))) (q (q (q (w 0x6fc05780390076 0x2f92010c025003a 0x2fdc014403982e6 0x2bc01dc01b003a) (w 0x1c6c0b881bd00ee 0x143c286970542 0x4a401c83950036 0x12e0df801d164e)) (q (w 0x20742c989610609 0x1dc01d829908d6 0x15340b881bd10ca 0x6c01c804b015e) (w 0x4a400281bf072a 0x2b201dc01d164e 0x99400281bf02e2 0x745938129000a))) (q (q (w 0x6c2bf80728097 0xec0a58691072a 0xcc40c3403b803a 0x11ac2bf84ab0796) (w 0xe5400d85610aca 0x4a40de80770d22 0x12c0b9801d164e 0x15e01281bf0042)) (q (w 0x6c2bf822f04d9 0xec00e8691072a 0x29c2032c021004a 0x118c489806507aa) (w 0x1540048057084a 0x2c9c09481bd0092 0x12c0b9803b003a 0x15e01281bf0042)))))) (q (q (q (q (q (w 0x2fdc14c859308d5 0xf2442e88130052 0x1240cd810300ae 0x6c0de80af00ee) (w 0x6fc025839502e6 0xec00e8b270252 0xf22024c0250042 0x2a1c25483d30472)) (q (w 0x12e0948005037e 0x15e14c859108d5 0xa402b87550875 0x1a420b8423083a) (w 0x6c057804b04ca 0xec02483950072 0x940108b270252 0x86002801d037e))) (q (q (w 0x961c383850015 0x17442eb822f0b61 0x141ed4039803a 0x15ec059403b87ce) (w 0x12600e80210d06 0x9a4025c4730949 0xe402482fc80af 0x8425280af00b6)) (q (w 0x2bc02480570076 0x49425540398076 0x84127803b0072 0xd440574039803a) (w 0x171422c85a7016a 0xee00e80390042 0x15bc0e9889905f9 0x2ba024c0b305da)))) (q (q (q (w 0x29ac02440578bb6 0xec02b80c7003a 0x171422c882f0166 0xe601c8021003a) (w 0xab4015c02b0035 0x2f417e856f0afa 0x8405985b10b9a 0xa5c059403b803a)) (q (w 0x17ca024c01d0d06 0x7405985b10b9a 0x74010803b0d06 0x6fc10b83d08077) (w 0x15e2e281e7049e 0x52c02b818d055d 0x15e00e824f000a 0x740f3865b14e5))) (q (q (w 0x15ec0eb405b80ae 0x2cc02b805b0d06 0x3dc6154057803a 0x3f443284a90792) (w 0xf2c4e6405b824a 0x174c25484ab07aa 0x51c012817a80cb 0xcc2ba850700ca)) (q (w 0xabc4f883d11afe 0x14024865b00b6 0x93c05985c503ce 0xec00e81bf00ae) (w 0x15c11780210072 0x8601d80210072 0x96010801d1161 0x34544ec89550129))))) (q (q (q (q (w 0x15240ee8a33031a 0x84002801d1a42 0x8406e80250252 0x8600e8021000e) (w 0x81c031814b033d 0x9601081bf02ee 0x17e40ba80fd01f5 0x93c0108005055e)) (q (w 0x9201cc01d03ce 0x740f385c506f2 0x93c09980210072 0x160a012c01d03ce) (w 0xadc01dc14b06f2 0x5dc004800500ba 0x842e2803900c6 0x662024c01d03ce))) (q (q (w 0xea02bc10106e2 0x8cc0ad8103105e 0x2c01988e5019e 0x18c02b825300a6) (w 0x79c01c81770b8a 0x6fc010801d049e 0x8cc62a882e8077 0xcc06780cd03fe)) (q (w 0x40c4ab809280a7 0x67c0cc80a90296 0x154029800b06ea 0x9402b803b0092) (w 0x6fc01c817700c6 0x17140f3824f0042 0xba41af4025803a 0xabc0bb82530073)))) (q (q (q (w 0x86c0368375031e 0x93c0108005037e 0x9400e85c503ce 0x8402b80388077) (w 0x240128379037e 0x7412781e702ee 0x89c05940098042 0x15e400e80af0516)) (q (w 0x239400d8d7f0532 0x24120825704ba 0x5dc02b800b0066 0x79c1278021037e) (w 0x2601d801d0b8a 0x3f402b82cf0019 0x241578175024a 0x93c0108005037e))) (q (q (w 0xec00e85c503ce 0x3416e81b48013 0x3f42ef80330792 0xabc2938175024a) (w 0xec004806300de 0x6fc12781e70b8a 0xe4c0108005003a 0xf2c25540058042)) (q (w 0x20bc07583c88013 0x1fcc39c400b8832 0x2ec426a875e803b 0xff400e83950036) (w 0x20f2010c0051afe 0x141c9801f0a1a 0xb40ee86d9037e 0x35fc093878b1afa))))))) (q (q (q (q (q (q (w 0xe745c340259396 0x943f2822711c6 0x6c3af896d02ba 0x35f41c98777072a) (w 0x35fc0df89cb0f16 0xe65b4801a804b 0x289417282fb1a3d 0x51c41780ce8077)) (q (w 0x26f42d740498206 0x12419e8d1f0c0e 0xe54010800f0072 0xec4ec808f0e7a) (w 0x9433c817300c6 0x35fc0df80050726 0x1e2c6be81dd0db2 0x2ec18240219396))) (q (q (w 0x960b880fd1a3e 0x164c17f823b0019 0x9f405d80bf1a2e 0x18240608590801b) (w 0x94006806902a6 0x88414c82a30fda 0xbac0c080771762 0x36409180fd02e2)) (q (w 0x1d7c00d87770042 0x77436c83950726 0x1e2c6bf89cb1afa 0x360df87dd0e42) (w 0x4e2010c0fd02b5 0x1ea2011c0231b5a 0x9641786671b4e 0x8401181510206)))) (q (q (q (w 0x1cf400e80cd01ae 0xccc1608033000a 0x341bf837b1672 0x64c0ad4021837e) (w 0x2ce419980330042 0x340df837b06fe 0xedc0628b5c8043 0x6fc0368b39065a)) (q (w 0x8e00680210dba 0x43c0aa8c610271 0x2ce40808d1f1986 0x1b7400281bf1986) (w 0xe6011800d0042 0x34c31880510cf1 0x347c0d184d901a2 0x1fc42598023037e))) (q (q (w 0xaec00283fd066e 0x1b7401c832d1672 0x35a01dc00d0042 0xec081814f004a) (w 0xe41968b390576 0x1439e801d037e 0x8c00680210dba 0x9407e80ee804b)) (q (w 0x860df80210046 0x7409d873d05f9 0x8601086bb000a 0x7401082b105f9) (w 0x3200ec0050e7a 0x3600e89f3071e 0x7617e8b691475 0xbf2010c52110bd))))) (q (q (q (q (w 0xe3400d8b690fe6 0xc9c05840239b62 0xa640ea8592804b 0x1fb40cb84410756) (w 0x8c3c5800d036e 0x6a01cc9170bae 0x2243e2403b930a 0x2a82024c71512fe)) (q (w 0x2afc391405183d6 0x15614482fc80a7 0x5a202bca0b19cd 0x27d43ae405b89e6) (w 0x18e67a82fc80bb 0x1963e9856b0fa1 0x19e3f585750fe1 0x1afc09085750ebd))) (q (q (w 0x47c02d40699a86 0x11b424c82590232 0xdf437e87f10e5a 0x12c4259876d13a2) (w 0x1a402b405b81ea 0x1d842b7875c80af 0x1d3402286c880d3 0x30843ad87030eb2)) (q (w 0x58c07a81ad0242 0x1d94034886c80db 0x169c17e406f8eba 0x1fe2bd875c80e7) (w 0x2262df83851665 0x628480010cdd 0x1d3436480450ead 0x1d32022c75b0e06)))) (q (q (q (w 0x2463be808f81ca 0x12cc49240938ece 0x1dc4b48902812b 0x25401b87591096) (w 0xde236816f034a 0x18f204ac9bf01e9 0x15c42814099843e 0x2a62b682fc813f)) (q (w 0x178a051c0a70145 0x201c07a40a78bf6 0x2c6223824c815b 0x2d624a82fb05c9) (w 0x2a205dc34b0625 0x37448740bd9086 0x2fe28781e90b96 0x11ea060c50f03d1))) (q (q (w 0x25741e48a730862 0x23bc2ad886f0cb6 0xdc07a40c58a1e 0x1d5c25786c9018a) (w 0x3741fa87590eca 0x27e201bc50f10de 0x143c06e89210482 0x3943e640c585b2)) (q (w 0x2fc0498037018a 0x245c34082fc806f 0x802049c5cb006e 0x542a1853d01c2) (w 0x8aa062ca0b1096 0x16c03083e5092e 0xf2c0cb84830a32 0x10ec21f8441103a)))))) (q (q (q (q (q (w 0x5406283f507f6 0x282c283840d00ee 0x1fc4033816f1096 0x1f8c39687cd0fd6) (w 0x245c2c085cb034a 0x146426285e0802b 0x11041e588cd0e86 0x3141fa843b087e)) (q (w 0x2e42ba8077081a 0x1d5c474875f1222 0x69403280150eba 0x245c05f85810b96) (w 0x140a02dc093006e 0x1e40d74061922e 0xe425e8259043e 0x10ec22c867d0d36))) (q (q (w 0xb64190830f1782 0x172c0b787210fba 0xd5c11180428073 0x40c0d040438a16) (w 0x10241e4804f00b2 0x2d22027cd3714e6 0x2f04027c04f0362 0x172c18d86bb0072)) (q (w 0xe60b788e306c2 0x1e410f82a70c79 0x1dc21d84590d32 0x1c744258077009e) (w 0xe42ba86b90fb6 0xc842e5830f0636 0xd941b1836105b2 0x5bc471836719ca)))) (q (q (q (w 0x10c425403999ce 0xb6448b87dd0fca 0x5bc471836506c6 0x10c29d83568087) (w 0x5bc18b80f50072 0x540308ce716d2 0xdc48b80bf0b96 0x56049805b05b2)) (q (w 0x16c00a824b0b85 0x18a00ac037122e 0xde06e80150b96 0x342a01cc0dd0501) (w 0x1d0432d84a9161e 0xc3c07a810b1002 0x1a416c8321062e 0x26cc1b6880b04b6))) (q (q (w 0x341467b850f1002 0x542e580370072 0xdc423899a806f 0x3d200ac5cb002a) (w 0xa4c13c40378cf6 0xcfc1aa40399242 0x2484120803906c2 0x31cc3b3850f1142)) (q (w 0x31cc08d4039802a 0x5401c878b0f12 0x5463985cb00e6 0xe665182fc802b) (w 0x5bc3e6886d0f89 0xacc46340438072 0x1d341cb804701e6 0x22445e861d034a))))) (q (q (q (q (w 0x3452027c0151086 0x2c56282070186 0x4cc421814b14e6 0x81c293870880b3) (w 0xcc274876b0c72 0x1646188c2d118e 0x1ab45ef813303de 0x1d343218013053e)) (q (w 0x1dcc421815d002a 0x133402786e10e0e 0x10c45e81630ede 0x1dbc26688bd015a) (w 0x2632019c7710086 0x10c01983491322 0x10e0a1801a8067 0x52c30785b302f9))) (q (q (w 0x1d3443b8361006e 0x4c356404f8efa 0x4e3be87070ee6 0x16427284730261) (w 0x20bc45283c880b3 0x221c43280b480b7 0x16402d84730b7a 0xec421881f013a)) (q (w 0xdc01dc2ab17be 0x1dc43a6876f0026 0x210c0478779009e 0x5401986430efa) (w 0x145c4e440138072 0xfa44ae40378a1a 0xf4c2cb83c88073 0x166255825f009f)))) (q (q (q (w 0xe44354061806e 0x165c02d40398ab6 0x234c07989b680c7 0x11c2ad82b904f2) (w 0xaa404c830e80cb 0x29fc1a2836306ca 0x1f0c38a861d10ee 0x2f7c03289970c02)) (q (w 0x23403e80830036 0x22f4421861d19a2 0x9b46598991035e 0x17a2032c0330026) (w 0x180430e803b1616 0x152445e85231322 0x265c0d68c2119e2 0x1804659806501ca))) (q (q (w 0x4c1368843117a 0x2572009c033002a 0x33d2019c55b0e4e 0xee00986810122) (w 0x1284032c10b00c1 0x287440e863a80f3 0x1e45d080890266 0x29cc2de892880f3)) (q (w 0xacc31d866d103a 0x20e0448a1d00fb 0x1f6403c883901e9 0x1d941b3810d0d82) (w 0x20c36f81c50f9a 0x21ec2be801b1a72 0x19e3f58d0500ce 0x297c2d189cf0c75)))))))) (q (q (q (q (q (q (q (w 0x7a40a583071252 0x1fc26b407999de 0x25a44a9407f8642 0x1e407a807f0107) (w 0x338c2ad801b15a6 0xfa03cccef17b2 0x325a01fc36709be 0x23a404480f30566)) (q (w 0x1b2203fc16f02c6 0x6b201fc689007e 0xdc03f806580ca 0x4c01d80790c42) (w 0x1452047cb03002a 0x1f462940918572 0x22543ab803f0112 0x14e414284270642))) (q (q (w 0x1d6201fc55b0122 0x1fc01f808301ca 0x1e4310861f0ab6 0x2c0c00a80130076) (w 0x3d402b808f01ea 0x4c01d81a5011e 0x22fa01fc1a5072e 0x10f202bc83b0ade)) (q (w 0x2d4203cc43b11f2 0x12ac1e983c914e6 0x200416b81ad0216 0xe9c1b08057108e) (w 0x15e034832102de 0x15c07a827b00a1 0x19c30f81a519ee 0x5bc0098069002a)))) (q (q (q (w 0x19c01f836d0076 0x4e00a80130076 0xbf201dc04f0955 0xcfc69080651b2e) (w 0x2540098015113a 0x4c3c187670e9e 0x4c44e8d2100e6 0x25c62186608027)) (q (w 0xae422c809d01aa 0x15f467b8ce30036 0x1c0028070802b 0x54003c013034a) (w 0x694059824f0b8a 0x4c0e98005037e 0x15f401585c4802b 0x1e2400385a71b2e))) (q (q (w 0x1e0d28013002a 0x1a243a988e91351 0x5643e876a8027 0xae07a80db0931) (w 0x14ac461403f826e 0x13e2c885930aba 0x76c4ff40518cce 0x142032c00700af)) (q (w 0x1c7c17e40518572 0x2132038c1db00cf 0x1f617e83390fd2 0x14403e80b10d29) (w 0x1862028c1db07fe 0x1f624c84d90ab6 0x3d403e8c210091 0x36bc17e404980a2))))) (q (q (q (q (w 0x6941cb80710092 0x126032800703b6 0xfe01f8015057d 0x1e846d1809f0f91) (w 0x76c0328049007e 0x52c493403f800e 0xae038802b0a1a 0x76c0158da305f9)) (q (w 0xae003803f00ca 0x76c0158d9305f9 0x9c413c402b800e 0xfe69d89211406) (w 0x284a024c4f91475 0x11602281f10706 0x1464eb800d11b5 0x8a006c00d0fa5))) (q (q (w 0x31ec1d140658bfe 0x98408d875c80e3 0xc4203ec02300ca 0x24ac1138299173e) (w 0x1cec23c82e480ff 0x17ac4288bdb0f1e 0x8c032850d01f2 0x1f61c6801b00fa)) (q (w 0x1aa041c00502c9 0x2047c38d1016 0x19dc02d4001840a 0x24e405807080b7) (w 0x1d5c0d28b611095 0x1a2403b805a812b 0x9cc04a81fb035e 0x6c47482fd10a2)))) (q (q (q (w 0x1f41c6880b0126 0x16940374095811e 0x3d4036849909b2 0x1d640498757012a) (w 0xa42036c38d011e 0x33c2037c1a9110a 0xd3c037808f8f7a 0x1e82037c601069a)) (q (w 0x16c5ef40939216 0x24c0d7807700f6 0x42c09080f50b2e 0x1b403786010bf6) (w 0x1f41c6801b1016 0x202c00d806f035a 0x1b4659806d071a 0x1eda037c08300db))) (q (q (w 0x4840d382270176 0x73a03ec00507fa 0xe34405409384de 0x23c00d406f80de) (w 0x141fe8121071a 0x1bc1a6806d015e 0x6c30f8254811f 0x2560378601071a)) (q (w 0xb5c41789fb0879 0x334406489d10706 0x2540d58077011a 0x141fe812117b6) (w 0x6c04781db015e 0x1bc2fd8601071a 0x28b4428406d80da 0x8c1c6801b0bd6)))))) (q (q (q (q (q (w 0x143c01f406f80da 0x23e037838d00da 0x3d4035805917b1 0x16600d810b0242) (w 0x221434a85370a35 0x1ec0008823080a 0x14e40d28191010e 0x15f4411409589f2)) (q (w 0x5ac0b38095012f 0x16409f801b02de 0x1b4037838d011e 0x23c1c68059035a) (w 0x194202cc06d00de 0x15f403840958706 0x23a2038c01b0eba 0x199c009409980b2))) (q (q (w 0x17c139804f103a 0x1d742be82fd10a2 0xe3402c80710036 0xa1a009c06f00da) (w 0x1143448aa3058e 0x6b43a989af03f6 0x16404c80131216 0x694037838d0036)) (q (w 0x98400d401380da 0x1163ac8023071a 0x143c022838d007d 0x72022c01300da) (w 0x18a00ec0131b26 0x6bc07a869700ee 0x42c090825f03f6 0x6c48581ad0f46)))) (q (q (q (w 0x11404c801d071a 0x4e03680130eb2 0xe3400d80970106 0xedc1b0828c803b) (w 0xc440008315045a 0x1e945a982c7022a 0xf72022c9410f4e 0x10f406a83e9005a)) (q (w 0x1a6416384590f6a 0x13e00281bf044a 0x144c10780930519 0xb5411681fd043a) (w 0xc4c18880010406 0x1140278227022a 0x1dc04680870102 0x2f6c0df81a50356))) (q (q (w 0x2bc00283fd0242 0x15f450b804e808b 0x6c00e804517b2 0x23c0378539071a) (w 0x48403681a503a2 0x4c057800507fa 0x1f4524807e809f 0x8c1c6801b0492)) (q (w 0xff40908bdb037e 0x8e3e880af000a 0x6ac16c807b0089 0xe3400d857d065e) (w 0x1f440118539003a 0xff40578121009e 0x4e0368013000a 0x760b1814b0129))))) (q (q (q (q (w 0x76c03040239842 0x8c027cc21008b 0x1ef465940238216 0xd34011801b19e2) (w 0x3342011c6010bf6 0x17ec085804f1216 0x9ac668404f8c02 0x8c02781ac80b3)) (q (w 0x4c032838d0036 0x1524009402380da 0xd343de87c4809f 0xff409080130c02) (w 0x6c01180af000a 0x48402c405f871a 0x8c057800507fa 0x17c009838d0036))) (q (q (w 0x1640af8bde80b3 0x194027802303a2 0x38a009c06d0026 0x21c189831105de) (w 0x19a011c041044e 0x15f451d40418026 0x10600987750082 0x1ccc4d9404f81ba)) (q (w 0x148c30f871f0e7e 0x1040ed877d0ef2 0x1dd41c6801b044e 0x48407a804f0b2e) (w 0x13e08580130e9a 0x5455d800904cd 0x48407a804f0ed6 0x1de43b881a50216)))) (q (q (q (w 0x4c3a6838d0036 0xf4c013873e8013 0x26cc28b80158792 0x6b40118190804f) (w 0x1dd400d80dd009f 0x10438f800900b3 0x1fcc009874d071a 0xc5466140098082)) (q (w 0x16cc2df882b118e 0x404635405f81ba 0xf2401a805f1156 0xb5c36e882f12b6) (w 0x1dd43bc85230706 0x76c12281bf0efa 0x744345874d000a 0x1dc4004834101ba))) (q (q (w 0xd60208013034a 0xd402fc1f50ed5 0x4840ed877d0eea 0x243a6800507fa) (w 0x1fcc02080130ee2 0x11407a40098082 0x4c3a6810b0242 0x16402080dd0012)) (q (w 0x1043a6871f071a 0xe3445040358026 0x10a022c1db0a1e 0x3d4022801d071a) (w 0x1043a681a50242 0x12400980350012 0x7600980350ed6 0x484345815f00bd))))))) (q (q (q (q (q (q (w 0x7400283fd03a2 0x1df43b8874d0eea 0x24009804103b6 0x3282004c0410fe6) (w 0x32a009c009071e 0x4c09f82fd0012 0x26004853f071e 0x1e3a009c8bb00e9)) (q (w 0x1aa00ec73b166e 0x4fc026403583b6 0x10e14282628083 0x202a022c285072d) (w 0xa145a74049850a 0x16614288a0809b 0x2a7a01fc285007d 0xa14028405f850a))) (q (q (w 0x186051801a80a3 0xff200dc0910035 0x2845134063800a 0x1d7427e874c80cb) (w 0x328413f406780d2 0x1c37a813f0df2 0x1714072406b8012 0x6e2ad86e90036)) (q (w 0x16400d88bb09f9 0x1bd437e86e70a1e 0x6e0358009000e 0x17140448b1d0a29) (w 0x156c37486f31a46 0x4c00486e901ca 0x1bf409f806b0036 0x104009c009000e)))) (q (q (q (w 0x164577401b81ba 0x6e009801b0a1e 0x1d9a020caef0025 0x1660048643130a) (w 0x10402c8bbd00c5 0x1de43be87670a46 0x16600487710eea 0x169c0048d2110d9)) (q (w 0x1ae00487890f22 0x265a036c13f03d9 0x104035806d106e 0xc840c28cf080db) (w 0x4fc25981ed132e 0x124036818300c6 0x1b6035813f0082 0x1fd4151829b12f1))) (q (q (w 0x1494114830c80df 0x7f401782470486 0x20f445e85050516 0x25b4093801f02ba) (w 0xbac33a8011005a 0x78c032809b0736 0x14031890d120e 0x2e5c151806f037e)) (q (w 0x1fd43f58d050082 0x1ac03687d90fc6 0x4c09f800900b2 0xa6c0ef40058036) (w 0x1fd415187eb0efa 0x2f0a008c0090f22 0x22c04281150002 0x1114008806309ea))))) (q (q (q (q (w 0x1ebc3fa87eb172e 0x104036877d0fb2 0x1600d8539000a 0x20744be804b0f01) (w 0xf2c290886b0882 0x141409f88110a36 0x1e24113857d007e 0x12c33340118012)) (q (w 0x21ac14c8bf71816 0xf2c69f8521161a 0x89c2be88110a36 0x1e443c280110f12) (w 0x141400d813f0012 0x460028041007e 0x7e3e88bc30f45 0x4600880e50009))) (q (q (w 0x443f588bd05a1 0x107a008c041027e 0x110440e82f30b7a 0x1e240fe852110d6) (w 0x2f0c3bf402d8012 0x1e142be8227005a 0x6c00487890f22 0x14020803f0a0a)) (q (w 0x10f2016c01100c6 0x116404d802f8072 0x8d450283108073 0x7f42908b0d0466) (w 0x15f4113808914be 0xe40148d4503b2 0x6c009813f0012 0x10401f8505008e)))) (q (q (q (w 0x140088063037e 0xb145a64029805a 0x2f0c27586910112 0x2c32025c063008e) (w 0x12cc678804b0042 0x18c19082a50012 0x7c09f803f0a0a 0x141400d83210052)) (q (w 0x18c0028041007e 0x1eba00dc02d0022 0x1fac48680391786 0x141400880630036) (w 0x240028041007e 0x2403940058026 0x4609f800503b6 0x4e46a823111ed))) (q (q (w 0x26cc535865b0791 0xd4002401b8a1e 0xb240908324803f 0x6ca010c0050036) (w 0x484010856f007a 0x14400801b0592 0x1a64401805a8037 0x2172010c29f0ade)) (q (w 0x10640058467001e 0x4b403080790262 0xdb426c816f0042 0x200467a822f04e6) (w 0x2e0028cf70036 0x2c1648121047d 0x2e008801f1542 0x2c059827f0559)))))) (q (q (q (q (q (w 0x4fc00281db0012 0x140ed81ed15de 0x109c232400b827e 0x6e002800b0023) (w 0x2e00d80c10015 0x366409b88390591 0x338c6cb8d3d1176 0x2bbc00d8009003e)) (q (w 0xa92005c0050016 0x4fc00281db0036 0x2bbc37340058016 0x6e57786e88017) (w 0x191a00fc0e50df9 0x175c46240218606 0x21d2014c00516aa 0x7639d801d05f2))) (q (q (w 0x2a2014c029000a 0x1c005402d800a 0x1c7c004802d03b6 0x2c1518d6c8017) (w 0x2e00487670ef2 0xa2016c0090089 0x1400580298a1a 0x177400280bc8017)) (q (w 0x2312005c00b00c6 0x1f5a01cc851000a 0x17fc6478321001a 0xe43628c8d1992) (w 0x24003800b000a 0x2c00280288017 0x24003801a8017 0x2c14a878b0bd6)))) (q (q (q (w 0x3600480050d8a 0x323c6a1862d0df9 0xa540048007000a 0x36577800b001a) (w 0x2da413680051085 0xd4006c00d000a 0x2c0028a088037 0x1b94002c01b001a)) (q (w 0x2bbc00480070017 0x6e0028066801b 0x34002806913ed 0xd600780a48053) (w 0xa45ed88e90262 0x1400d86e50eb2 0x140578aef001a 0x55c00382ca801b))) (q (q (w 0x14004800d084e 0x1d742be826c800f 0x32ca006c007000a 0x1a006c00d000a) (w 0x1134003401b805a 0x23da014c00d03b6 0xb611784e511aa 0x1aa427188690711)) (q (w 0x8bc139802d178e 0xb600685b70012 0x3201ccaff045d 0x1e003804900ae) (w 0xf600280090e9d 0xf400280290ec1 0x28410386b28053 0x11e4170403f8806))))) (q (q (q (q (w 0x8bc016803f0e0a 0x34326800504e6 0x1c0148bdb0036 0x1c00e800c8037) (w 0x32003c01b0a1a 0xaa003c00710fe 0x172004c0070012 0x24006c007000a)) (q (w 0x14057800b007a 0x172c053400995de 0x1c002874d0ea6 0x1d4c2bf80570012) (w 0x260048005000e 0x14428800d1455 0x340028a2a8017 0x2c0048136800b))) (q (q (w 0x2f6c0024007800e 0xe43c74005800e 0x261a18004800f 0x12005c38b0009) (w 0xdcc002400d85be 0x761af80048037 0x12014c3790009 0xe4c002402b96fa)) (q (w 0xe61ae8004805b 0x1201ec3590009 0xb8c002403f86b6 0x1161ba80048083) (w 0x12025c72f0009 0x116c0024057904e 0x16e3fc800480b3 0x1202ec9710009)))) (q (q (q (w 0xc002406193ca 0x19650080048007 0x8a002c8350009 0x2402740238012) (w 0xb2416989c68013 0x19e0f6802a809f 0x374033406998f6 0x8dc3a9406798f6)) (q (w 0x1b641b802a80d7 0x1b45cb8bab0f5d 0x1a6403d894c80db 0x1bd436b87c50fa2) (w 0x27fc5ec857d08b2 0x2d2c40a863b0052 0x143c02e89210ab6 0x284202ec02b00ce))) (q (q (w 0xac02e806f98f6 0xac00882a480bb 0x31ec015805d00de 0xb443ae405d80ce) (w 0x17606e805c80cf 0x1a402e855b0041 0x17c22e89528043 0x24842ad82790c4e)) (q (w 0x843f583210036 0x864287802b0f12 0xb44005806900ba 0xac0338c7b0056) (w 0x31ec0158a1118f6 0x164021402181ba 0x293c032801d0612 0x6c0058031060e))))))))) (q (q (q (q (q (q (w 0x8402e821b0056 0x2482010c0dd00d2 0xac0f6850f0072 0xa0c06e802118f6) (w 0x1ba2010cc7b0056 0x8f43444039901a 0x6e00d88748087 0x1ac202cc2a31165)) (q (w 0x8202ecb53120a 0x17dc00e4021805a 0x183400680570a8e 0x247c117805b0676) (w 0x3638985b70c92 0x1a4a00ec021026e 0x741958003130a 0x53202bc02b049e))) (q (q (w 0x93c1958693130a 0x7401580570592 0x154c333846080af 0x168c01f863b0e4e) (w 0x24a43088a5f0b7a 0x7a40a5830700c2 0x1e8a01fc0210ab6 0x13e435887a10226)) (q (w 0x1bcc02986e480bf 0x26bc422805f0d4a 0x93c02b803f0592 0x1dfa00ec01d0056) (w 0x1abc374874f1376 0x732029c24f0056 0x9431640579762 0xac00e8056804b)))) (q (q (q (w 0x26bc0024057938a 0x1402e8752800b 0xac02b89af17b6 0x32d2002c053049e) (w 0x257c37c8047004a 0x1b9402b89af111a 0x93c02980050d4a 0xb4015801d1762)) (q (w 0x36010800c800b 0x1e2408885db0011 0x8437486af0e9e 0x8401a401d8056) (w 0x72012c021023a 0x94015800300b2 0x1efc3c1401d800a 0x1abc3c687851116))) (q (q (w 0x32012c2c90dd2 0x306c424400d803a 0x14e3b086bd0fea 0x3419582c9130a) (w 0x3600e802b004a 0x1d3c3c487ef0f21 0xb2419589850d5e 0xcc0078812804b)) (q (w 0x3e2ad895d10d6 0x2074313803d110d 0x8443f800f08aa 0x1e140898782801f) (w 0x1d92019c6e90d5e 0x23ac4a982990646 0x7c372403d8ab6 0x1a5c0898694803f))))) (q (q (q (q (w 0x254a01ec03d08b2 0xf4360867f08b2 0x156c019801f123a 0xcac5ed89af0592) (w 0xac006800f0022 0x70401b400d800a 0x340028021003a 0x192448f833a8023)) (q (w 0x6e00680210036 0xac00d802500a5 0x140e080110592 0x1d5c0898758800b) (w 0x13dc1b4401b8d56 0x325200ec6e50dfa 0x2da401085030012 0xcc00e801b0056))) (q (q (w 0xac5b489af0592 0x140088bdb001a 0x15a44f64005849e 0x2f74010804b0c96) (w 0x2c0168004801b 0x84004802a800b 0x16c2b187b88023 0x84118891f11ee)) (q (w 0x6e0108713000a 0x19ea00ec01f0dd1 0x484010802b0046 0x460908010803f) (w 0x99c1e58a450321 0x8e56e877f0816 0x148c0118733004d 0x1240108789044e)))) (q (q (q (w 0x48400440238056 0x1e2401180258592 0x843a787850f22 0x8e00d88510056) (w 0x1faa013c2a300d9 0x84428802b0012 0xaa004c02b106e 0x16243f54027804e)) (q (w 0xec5e38241106e 0x84004810b004e 0xac01182a30036 0x2e5c00f828e8013) (w 0xac15188510fd6 0x12400482c9106e 0x2601580230036 0x1d6c38182a300d5))) (q (q (w 0x4cc27386c8803f 0x560028021002a 0x22440d684cd093d 0x1dc4c98677002a) (w 0x1d6c381802b063e 0x6401540158eb2 0x1dc0268078804f 0xac2cb803b004e)) (q (w 0x42c3ad87030042 0x10f40008d02804f 0x110400c80770102 0x224408c811f0f5a) (w 0x7c00a80270592 0x1d5c3ae87650212 0x24381875b0eb2 0x14e401080230546)))))) (q (q (q (q (q (w 0x6c428802b0092 0x6015801b0072 0x1d843f380110591 0x442886f90006) (w 0x4840e540018036 0xfc1648afd05fa 0x1d3c00d88510efe 0x43c4857d0f06)) (q (w 0x3c01240038056 0xac3a787890006 0x400d88510042 0xb441e781ca8007) (w 0x1fac3e687af0242 0xb24428802b0eca 0xc62004c01b007e 0x224430a890b0996))) (q (q (w 0x1d5c3ae875316c2 0xb2400480e50eb2 0x2600d802b007e 0xa6415085150d41) (w 0x1dc22c802e8023 0x445b8828f0d42 0x156c3f58b970afa 0xa42fa86108023)) (q (w 0x1d6442c855b0d92 0x6c00788910eae 0xc004801101ca 0x74000801b0056) (w 0x4a000c0010036 0x224a001c0050042 0x15f4010863f053a 0xac11385230bd2)))) (q (q (q (w 0x2da004c5dd0966 0x48440483cd098e 0x21c04085dd05fa 0xac2be84b30012) (w 0x156c01886108013 0x2cc0048d90801f 0x14e438587870f0a 0xab400185b100c6)) (q (w 0x40f38029001e 0x74c19083528013 0x2bc2ee81210012 0x79c00185b100c6) (w 0x1bd2004c02b0002 0x2437486f31362 0xc2d8800f055a 0x18c05781e70052))) (q (q (w 0xd409b40018002 0x1cec3c78041000e 0x428680038042 0x12c02388f6800f) (w 0x1d8c25c40098042 0x36bc046842b035e 0x14010802b0296 0x1a007c0451b46)) (q (w 0x26000850d0012 0x15e4008c4ef05f9 0x11ba009c02b0ebe 0x2f6c3ab8753001e) (w 0x3c0068042801f 0x4c5ed8b5713da 0x15e4286804b0006 0x1d6c3a787590ebe))))) (q (q (q (w 0x1401580090e06 0x166a001c0210002 0xc3728007008e 0x45c02780168007) (w 0x2da402a40059926 0xc42880010056 0x1c0028502800f 0x2144000802b16d2)) (q (w 0xac5b480110006 0x1600188510002 0x214437e84f70c59 0xc00280ab0dd2) (w 0x3642001c0010056 0xc0008d7f0bfa 0x4015805105fa 0xc03180af0bba))) (w 0xb005a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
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
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h91 h95 h97 h108 h109 h112 h114 h115 h126 h184
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u18 (R u1 Z836 1) 18),Z1882,(R u63 Z3140 63)⟩,⟨Z314,(R u82 Z1121 82),(R (R Z2116 u97 97) u109 109),Z3896⟩,⟨Z497,(R u82 Z1328 82),(R Z2459 u176 176),Z3982⟩,⟨(R Z670 u109 109),(R u126 Z1541 126),Z2859,Z4068⟩⟩,⟨⟨(R u65 Z118 65),Z922,(R u98 Z1949 98),(R u63 Z3241 63)⟩,⟨Z341,Z1190,(R Z2196 u171 171),Z3916⟩,⟨Z531,Z1401,Z2647,Z4007⟩,⟨Z722,Z1623,(R Z2938 u185 185),(R Z4104 u109 109)⟩⟩,⟨⟨(R u1 Z205 1),Z1023,Z2011,Z3488⟩,⟨Z386,Z1225,Z2242,Z3938⟩,⟨Z584,(R Z1445 u91 91),(R Z2724 u181 181),Z4026⟩,⟨Z778,(R u34 (R Z1729 u2 2) 34),(R u126 Z3003 126),(R (R Z4124 u109 109) u112 112)⟩⟩,⟨⟨Z262,Z1071,(R Z2059 u112 112),Z3642⟩,⟨(R u1 Z421 1),Z1271,(R u126 Z2374 126),Z3962⟩,⟨Z621,Z1500,(R u126 Z2787 126),(R Z4046 u91 91)⟩,⟨Z795,(R u34 Z1810 34),Z3085,Z4147⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 (R u65 Z862 65) 82),(R (R Z1903 u97 97) u109 109),(R u126 Z3223 126)⟩,⟨Z318,Z1135,(R u98 Z2148 98),(R Z3901 u91 91)⟩,⟨(R Z510 u66 66),(R u82 Z1334 82),Z2512,Z3986⟩,⟨Z702,Z1547,Z2901,(R Z4073 u115 115)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z967 u91 91) u115 115),(R Z1979 u167 167),(R u63 Z3269 63)⟩,⟨Z346,Z1200,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3922⟩,⟨Z545,Z1412,Z2656,Z4011⟩,⟨Z735,(R (R Z1630 u31 31) u160 160),Z2958,Z4109⟩⟩,⟨⟨(R u65 Z221 65),Z1038,Z2021,Z3496⟩,⟨Z395,Z1229,Z2283,(R Z3944 u91 91)⟩,⟨Z594,Z1457,Z2736,Z4031⟩,⟨Z782,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z3015 u114 114),(R Z4129 u109 109)⟩⟩,⟨⟨Z281,Z1076,Z2064,Z3756⟩,⟨(R u65 Z437 65),(R Z1285 u91 91),(R u63 Z2388 63),Z3966⟩,⟨Z631,Z1512,Z2795,Z4051⟩,⟨Z805,(R u98 Z1828 98),(R Z3096 u188 188),(R Z4155 u115 115)⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z901 82),(R u98 Z1932 98),(R (R u126 (R Z3227 u125 125) 126) u128 128)⟩,⟨Z329,(R (R Z1155 u31 31) u151 151),(R u98 Z2161 98),Z3906⟩,⟨Z518,(R (R Z1366 u31 31) u155 155),(R u34 (R u18 Z2551 18) 34),Z3995⟩,⟨Z706,(R u127 (R u95 Z1594 95) 127),(R (R Z2909 u119 119) u128 128),Z4077⟩⟩,⟨⟨Z176,(R u82 Z1000 82),Z1985,(R u63 Z3273 63)⟩,⟨Z351,Z1213,Z2228,Z3928⟩,⟨(R Z559 u91 91),Z1436,Z2693,(R Z4017 u91 91)⟩,⟨(R (R Z749 u31 31) u143 143),(R u95 Z1637 95),(R (R Z2964 u123 123) u125 125),(R Z4114 u109 109)⟩⟩,⟨⟨(R u65 Z231 65),Z1053,Z2040,Z3559⟩,⟨Z402,Z1233,(R Z2297 u173 173),Z3950⟩,⟨Z612,(R (R Z1469 u31 31) u157 157),(R Z2749 u119 119),(R Z4036 u91 91)⟩,⟨Z786,Z1768,(R u63 Z3025 63),(R (R Z4135 u112 112) u115 115)⟩⟩,⟨⟨Z293,(R u82 Z1103 82),Z2089,Z3810⟩,⟨(R u65 Z446 65),(R u18 Z1293 18),(R u63 Z2396 63),(R Z3971 u109 109)⟩,⟨Z645,Z1532,(R u63 Z2814 63),(R Z4056 u112 112)⟩,⟨Z815,(R u98 Z1841 98),(R (R (R Z3120 u108 108) u123 123) u128 128),Z4160⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z907 82),(R u98 Z1942 98),(R u63 Z3234 63)⟩,⟨Z333,Z1182,Z2174,(R Z3912 u115 115)⟩,⟨Z525,Z1397,(R Z2615 u179 179),(R Z3999 u112 112)⟩,⟨Z718,Z1606,Z2930,Z4093⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1010 82),(R Z2006 u111 111),Z3324⟩,⟨(R Z377 u136 136),Z1218,Z2235,(R Z3934 u115 115)⟩,⟨(R Z564 u91 91),Z1440,Z2700,Z4022⟩,⟨(R u95 Z764 95),(R u34 (R u1 Z1663 1) 34),Z2994,Z4119⟩⟩,⟨⟨(R u65 Z238 65),Z1064,Z2047,Z3632⟩,⟨Z406,Z1248,Z2329,Z3956⟩,⟨(R Z616 u108 108),(R u95 Z1474 95),(R Z2779 u62 62),(R (R Z4041 u91 91) u112 112)⟩,⟨Z791,Z1790,(R u63 Z3035 63),(R Z4139 u112 112)⟩⟩,⟨⟨Z302,(R u82 Z1114 82),Z2106,Z3854⟩,⟨(R u65 Z452 65),(R u82 Z1319 82),(R u63 Z2402 63),Z3977⟩,⟨(R Z666 u109 109),(R u126 Z1536 126),(R u63 Z2821 63),Z4061⟩,⟨(R Z827 u112 112),Z1866,(R u63 Z3136 63),(R Z827 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 (R u1 Z838 1) 18),Z1894,(R u126 Z3220 126)⟩,⟨Z315,Z1126,Z2117,Z3897⟩,⟨Z498,(R u82 Z1329 82),(R Z2460 u176 176),(R Z3983 u91 91)⟩,⟨Z671,(R u126 Z1542 126),Z2869,(R Z4069 u109 109)⟩⟩,⟨⟨(R u65 Z125 65),Z926,(R u98 Z1950 98),(R u63 Z3242 63)⟩,⟨Z342,Z1191,Z2211,Z3918⟩,⟨Z539,Z1402,Z2652,Z4008⟩,⟨Z723,(R (R Z1627 u31 31) u160 160),Z2946,(R Z4105 u112 112)⟩⟩,⟨⟨(R u1 Z206 1),Z1025,Z2013,Z3491⟩,⟨Z388,Z1226,Z2247,Z3940⟩,⟨(R Z588 u140 140),Z1447,(R Z2726 u181 181),(R Z4028 u115 115)⟩,⟨Z779,(R u98 Z1735 98),(R u126 Z3004 126),(R Z4125 u109 109)⟩⟩,⟨⟨Z275,Z1072,(R Z2061 u112 112),Z3670⟩,⟨(R u1 Z423 1),Z1280,(R u126 Z2375 126),Z3963⟩,⟨Z622,Z1501,(R u126 Z2788 126),(R Z4047 u91 91)⟩,⟨Z796,(R u34 Z1812 34),(R Z3092 u188 188),Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 (R u65 Z864 65) 82),Z1905,(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨Z319,(R (R Z1151 u31 31) u151 151),(R u98 Z2151 98),Z3902⟩,⟨Z512,Z1337,Z2513,Z3987⟩,⟨Z703,(R u127 (R u95 Z1583 95) 127),Z2904,Z4074⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z969 u91 91) u115 115),(R Z1982 u167 167),(R u63 Z3270 63)⟩,⟨Z347,Z1202,(R (R (R Z2221 u108 108) u111 111) u123 123),(R Z3923 u91 91)⟩,⟨Z547,Z1413,Z2690,Z4012⟩,⟨(R Z746 u143 143),(R (R Z1631 u31 31) u160 160),(R (R Z2959 u123 123) u125 125),Z4110⟩⟩,⟨⟨(R u65 Z225 65),Z1043,Z2025,Z3517⟩,⟨Z398,Z1230,Z2285,Z3945⟩,⟨Z597,Z1464,Z2745,Z4032⟩,⟨Z783,Z1746,(R u63 Z3019 63),(R Z4130 u109 109)⟩⟩,⟨⟨Z282,(R u18 Z1081 18),Z2065,Z3765⟩,⟨(R u65 Z440 65),Z1286,(R u63 Z2390 63),Z3967⟩,⟨Z632,Z1514,(R Z2802 u114 114),Z4053⟩,⟨Z808,(R u98 Z1829 98),Z3112,(R Z4156 u115 115)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u82 Z902 82),(R u98 Z1936 98),(R (R u126 Z3229 126) u128 128)⟩,⟨Z330,(R u95 Z1157 95),(R u98 Z2163 98),Z3907⟩,⟨Z519,(R (R Z1367 u31 31) u155 155),(R u34 (R u18 Z2557 18) 34),Z3996⟩,⟨Z714,(R u127 (R u95 Z1595 95) 127),(R (R Z2910 u119 119) u128 128),Z4081⟩⟩,⟨⟨Z184,(R u82 Z1007 82),Z1988,(R u63 Z3274 63)⟩,⟨Z352,Z1215,Z2229,Z3929⟩,⟨(R Z561 u91 91),Z1437,(R (R Z2695 u114 114) u115 115),Z4018⟩,⟨(R (R Z750 u31 31) u143 143),(R u95 Z1640 95),Z2965,(R Z4115 u112 112)⟩⟩,⟨⟨(R u65 Z232 65),Z1057,Z2041,Z3560⟩,⟨Z403,Z1235,(R Z2299 u173 173),(R Z3951 u109 109)⟩,⟨(R Z613 u108 108),(R (R Z1470 u31 31) u157 157),(R (R Z2750 u119 119) u125 125),(R Z4038 u91 91)⟩,⟨Z787,Z1777,(R u63 Z3029 63),(R Z4136 u112 112)⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1107 82),Z2093,Z3817⟩,⟨(R u65 Z447 65),(R u18 Z1299 18),(R u63 Z2398 63),(R Z3972 u112 112)⟩,⟨Z646,(R u126 Z1533 126),(R u63 Z2815 63),Z4057⟩,⟨Z817,(R Z1850 u108 108),(R (R (R Z3122 u108 108) u123 123) u128 128),Z4162⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u82 Z910 82),(R u98 Z1943 98),(R u63 Z3235 63)⟩,⟨Z335,Z1184,(R Z2191 u171 171),Z3913⟩,⟨Z528,Z1398,(R Z2616 u179 179),(R Z4000 u112 112)⟩,⟨Z719,Z1617,(R Z2933 u185 185),Z4097⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1011 82),(R (R Z2008 u111 111) u119 119),Z3325⟩,⟨Z380,Z1222,Z2236,Z3935⟩,⟨Z565,(R Z1441 u91 91),Z2716,Z4023⟩,⟨(R u95 Z767 95),(R u34 (R u1 Z1666 1) 34),Z2995,Z4120⟩⟩,⟨⟨(R u65 Z239 65),Z1065,Z2053,Z3633⟩,⟨(R u1 Z411 1),Z1260,Z2330,Z3957⟩,⟨(R Z617 u108 108),(R u95 Z1475 95),(R u126 Z2781 126),(R Z4042 u91 91)⟩,⟨Z792,(R (R Z1795 u97 97) u115 115),(R u63 Z3036 63),(R Z4141 u115 115)⟩⟩,⟨⟨Z308,(R u82 Z1115 82),(R (R Z2111 u97 97) u109 109),Z3866⟩,⟨Z455,(R u82 Z1322 82),Z2448,Z3978⟩,⟨(R Z667 u109 109),Z1538,(R u63 Z2823 63),Z4062⟩,⟨(R Z828 u112 112),Z1872,(R u63 Z3137 63),(R Z828 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 (R u1 Z840 1) 18),(R (R Z1899 u97 97) u109 109),(R u126 Z3221 126)⟩,⟨Z316,Z1129,(R u34 Z2119 34),Z3899⟩,⟨Z504,(R u82 Z1331 82),Z2488,(R Z3984 u91 91)⟩,⟨(R Z695 u142 142),(R u126 Z1545 126),Z2897,(R Z4070 u112 112)⟩⟩,⟨⟨(R u65 Z127 65),Z934,Z1955,(R u63 Z3244 63)⟩,⟨Z344,Z1192,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3919⟩,⟨Z542,Z1403,Z2654,Z4009⟩,⟨Z724,(R (R Z1628 u31 31) u160 160),Z2947,Z4106⟩⟩,⟨⟨(R u1 Z207 1),Z1032,Z2019,Z3493⟩,⟨Z391,Z1227,Z2281,Z3942⟩,⟨(R Z590 u140 140),Z1454,Z2732,Z4029⟩,⟨Z780,(R u98 Z1736 98),Z3007,(R (R Z4127 u109 109) u115 115)⟩⟩,⟨⟨Z276,Z1074,(R Z2062 u112 112),Z3706⟩,⟨(R u1 Z424 1),(R Z1282 u91 91),(R (R Z2377 u109 109) u112 112),(R Z3964 u91 91)⟩,⟨Z628,Z1502,(R u126 Z2793 126),(R Z4048 u91 91)⟩,⟨Z797,(R u34 Z1813 34),(R Z3093 u188 188),(R Z4153 u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 (R u65 Z866 65) 82),(R u34 Z1906 34),(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨Z320,(R (R Z1153 u31 31) u151 151),(R u98 Z2152 98),Z3903⟩,⟨Z513,(R (R Z1363 u31 31) u155 155),(R (R (R Z2537 u97 97) u114 114) u115 115),Z3988⟩,⟨Z704,(R u127 (R u95 Z1588 95) 127),(R (R Z2906 u119 119) u128 128),Z4075⟩⟩,⟨⟨Z172,(R u18 Z972 18),(R Z1983 u167 167),(R u63 Z3271 63)⟩,⟨Z349,Z1210,(R (R Z2222 u111 111) u123 123),Z3924⟩,⟨Z551,Z1432,Z2691,Z4013⟩,⟨(R (R Z747 u31 31) u143 143),(R u95 Z1633 95),(R (R Z2960 u123 123) u125 125),Z4111⟩⟩,⟨⟨(R u65 Z226 65),Z1046,Z2028,Z3521⟩,⟨Z400,Z1231,Z2286,Z3946⟩,⟨Z599,Z1466,(R (R Z2747 u119 119) u125 125),(R Z4034 u91 91)⟩,⟨Z784,Z1754,(R u63 Z3023 63),(R Z4131 u109 109)⟩⟩,⟨⟨Z287,(R u18 Z1082 18),Z2076,Z3773⟩,⟨(R u65 Z441 65),(R Z1287 u91 91),(R u63 Z2392 63),Z3969⟩,⟨Z633,(R Z1525 u62 62),(R u63 Z2808 63),Z4054⟩,⟨Z811,(R u98 Z1837 98),(R (R (R Z3118 u108 108) u123 123) u128 128),Z4158⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z903 82),(R u98 Z1937 98),(R u63 Z3232 63)⟩,⟨Z331,Z1158,(R Z2166 u108 108),(R Z3908 u109 109)⟩,⟨Z522,Z1394,(R u34 (R u18 Z2560 18) 34),(R Z3997 u109 109)⟩,⟨Z715,(R u127 (R u95 Z1599 95) 127),(R Z2911 u128 128),(R Z4083 u109 109)⟩⟩,⟨⟨Z185,(R u82 Z1008 82),Z1991,Z3317⟩,⟨Z362,Z1216,Z2230,(R Z3930 u109 109)⟩,⟨(R Z562 u91 91),Z1438,(R (R Z2696 u114 114) u115 115),Z4019⟩,⟨(R u95 Z756 95),Z1649,(R Z2990 u62 62),Z4116⟩⟩,⟨⟨(R u65 Z233 65),Z1058,Z2043,Z3602⟩,⟨Z404,Z1236,(R Z2300 u173 173),(R Z3952 u112 112)⟩,⟨(R Z614 u108 108),(R (R Z1471 u31 31) u157 157),(R (R Z2752 u119 119) u125 125),(R Z4039 u91 91)⟩,⟨Z789,Z1779,(R u63 Z3030 63),(R Z4137 u112 112)⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1109 82),Z2094,Z3823⟩,⟨(R u65 Z449 65),(R u18 Z1303 18),(R u63 Z2399 63),(R Z3975 u115 115)⟩,⟨Z650,Z1534,(R u63 Z2817 63),(R Z4059 u115 115)⟩,⟨Z820,Z1852,(R (R Z3123 u108 108) u128 128),Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R u82 (R Z916 u66 66) 82) u114 114),(R u98 Z1944 98),(R u63 Z3237 63)⟩,⟨Z336,Z1186,(R Z2193 u171 171),Z3914⟩,⟨Z529,Z1399,(R Z2619 u179 179),(R Z4005 u115 115)⟩,⟨Z720,Z1618,(R Z2934 u185 185),Z4099⟩⟩,⟨⟨Z194,(R u82 Z1012 82),(R (R Z2009 u111 111) u119 119),Z3327⟩,⟨Z382,Z1223,Z2240,Z3936⟩,⟨Z571,(R Z1442 u91 91),(R Z2721 u181 181),(R Z4024 u109 109)⟩,⟨(R Z772 u111 111),(R u34 (R u1 Z1668 1) 34),(R u126 Z2997 126),Z4121⟩⟩,⟨⟨Z244,Z1069,Z2056,Z3639⟩,⟨(R u1 Z417 1),Z1267,Z2331,Z3958⟩,⟨Z618,(R u95 Z1487 95),Z2782,(R (R Z4044 u91 91) u115 115)⟩,⟨Z793,(R (R Z1796 u97 97) u115 115),(R u63 Z3037 63),Z4143⟩⟩,⟨⟨Z309,(R u82 Z1119 82),(R (R Z2112 u97 97) u109 109),Z3868⟩,⟨Z486,(R u82 Z1323 82),(R Z2456 u176 176),Z3979⟩,⟨(R Z668 u109 109),(R u126 Z1539 126),(R u63 Z2824 63),Z4063⟩,⟨(R Z829 u112 112),Z1875,(R u63 Z3138 63),(R Z829 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u82 (R u65 Z859 65) 82),(R (R Z1900 u97 97) u109 109),(R u126 Z3222 126)⟩,⟨Z317,Z1130,(R u34 Z2135 34),Z3900⟩,⟨(R Z509 u66 66),(R u82 Z1332 82),Z2499,Z3985⟩,⟨Z701,(R u126 Z1546 126),Z2898,Z4071⟩⟩,⟨⟨(R u65 Z128 65),Z935,Z1958,(R (R u63 (R Z3247 u31 31) 63) u191 191)⟩,⟨Z345,Z1199,(R (R Z2218 u108 108) u111 111),Z3921⟩,⟨Z543,Z1404,Z2655,Z4010⟩,⟨Z726,(R (R Z1629 u31 31) u160 160),Z2948,(R Z4108 u115 115)⟩⟩,⟨⟨(R u1 Z211 1),Z1037,Z2020,Z3495⟩,⟨Z392,Z1228,Z2282,Z3943⟩,⟨Z593,Z1456,Z2733,Z4030⟩,⟨Z781,(R u98 Z1739 98),(R u126 Z3010 126),(R Z4128 u109 109)⟩⟩,⟨⟨Z277,Z1075,(R Z2063 u112 112),Z3726⟩,⟨(R u65 Z434 65),(R Z1283 u91 91),(R u63 Z2385 63),Z3965⟩,⟨Z630,Z1503,(R u126 Z2794 126),Z4050⟩,⟨Z804,(R u98 Z1826 98),(R Z3094 u188 188),(R Z4154 u115 115)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u18 (R Z900 u2 2) 18),(R u34 Z1916 34),(R (R u126 (R Z3226 u125 125) 126) u128 128)⟩,⟨Z328,(R (R Z1154 u31 31) u151 151),(R u98 Z2160 98),Z3904⟩,⟨Z517,(R (R Z1364 u31 31) u155 155),(R (R (R Z2538 u97 97) u114 114) u115 115),Z3994⟩,⟨Z705,(R u127 (R u95 Z1589 95) 127),(R (R Z2907 u119 119) u128 128),Z4076⟩⟩,⟨⟨Z175,(R u18 Z985 18),(R Z1984 u167 167),(R u63 Z3272 63)⟩,⟨Z350,Z1212,Z2224,Z3925⟩,⟨Z556,Z1433,Z2692,Z4014⟩,⟨(R (R Z748 u31 31) u143 143),(R u95 Z1634 95),(R (R Z2961 u123 123) u125 125),Z4112⟩⟩,⟨⟨(R u65 Z227 65),Z1048,Z2031,Z3525⟩,⟨Z401,Z1232,Z2296,Z3949⟩,⟨Z605,Z1467,(R (R Z2748 u119 119) u125 125),(R Z4035 u91 91)⟩,⟨Z785,Z1763,(R u63 Z3024 63),(R Z4133 u112 112)⟩⟩,⟨⟨Z288,(R u18 Z1087 18),Z2077,Z3774⟩,⟨(R u65 Z443 65),(R u18 Z1290 18),(R u63 Z2394 63),Z3970⟩,⟨Z634,(R u126 Z1530 126),(R u63 Z2811 63),(R Z4055 u109 109)⟩,⟨Z814,(R u98 Z1838 98),(R (R Z3119 u123 123) u128 128),Z4159⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z906 82),(R u98 Z1938 98),(R u63 Z3233 63)⟩,⟨Z332,(R Z1178 u119 119),Z2170,(R Z3909 u112 112)⟩,⟨Z524,Z1395,(R u34 (R u18 Z2561 18) 34),(R Z3998 u109 109)⟩,⟨Z716,(R u95 (R Z1600 u91 91) 95),Z2912,(R Z4091 u115 115)⟩⟩,⟨⟨(R Z189 u66 66),(R u82 Z1009 82),(R (R Z2005 u111 111) u119 119),Z3318⟩,⟨Z373,Z1217,Z2233,(R Z3931 u112 112)⟩,⟨(R Z563 u91 91),Z1439,(R (R Z2697 u114 114) u115 115),Z4020⟩,⟨(R u95 Z758 95),(R Z1658 u128 128),(R u126 Z2992 126),(R Z4118 u115 115)⟩⟩,⟨⟨(R u65 Z237 65),Z1063,Z2044,Z3613⟩,⟨Z405,Z1247,(R Z2302 u173 173),(R Z3955 u115 115)⟩,⟨(R Z615 u108 108),(R (R Z1473 u31 31) u157 157),Z2753,(R (R Z4040 u91 91) u109 109)⟩,⟨Z790,Z1781,(R u63 Z3031 63),(R Z4138 u112 112)⟩⟩,⟨⟨Z300,(R u82 Z1113 82),Z2100,Z3848⟩,⟨(R u65 Z450 65),(R u82 Z1316 82),(R u63 Z2401 63),Z3976⟩,⟨Z652,(R u126 Z1535 126),(R u63 Z2820 63),Z4060⟩,⟨(R Z826 u112 112),Z1854,(R u63 Z3135 63),Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z917,(R u98 Z1948 98),(R u63 Z3238 63)⟩,⟨Z340,Z1187,(R Z2195 u171 171),Z3915⟩,⟨Z530,Z1400,(R Z2620 u179 179),(R Z4006 u115 115)⟩,⟨Z721,Z1620,(R Z2935 u185 185),Z4103⟩⟩,⟨⟨(R u1 Z200 1),Z1021,(R (R Z2010 u111 111) u119 119),Z3328⟩,⟨Z383,Z1224,Z2241,Z3937⟩,⟨Z575,(R Z1443 u91 91),(R Z2722 u181 181),(R Z4025 u112 112)⟩,⟨Z777,(R u34 (R u1 Z1669 1) 34),(R u126 Z2998 126),Z4122⟩⟩,⟨⟨Z247,Z1070,(R Z2058 u112 112),Z3641⟩,⟨(R u1 Z420 1),Z1268,Z2333,Z3959⟩,⟨Z619,(R Z1498 u125 125),Z2783,(R Z4045 u91 91)⟩,⟨Z794,Z1799,Z3071,Z4145⟩⟩,⟨⟨Z310,(R u82 Z1120 82),(R (R Z2115 u97 97) u109 109),Z3895⟩,⟨Z489,(R u82 Z1325 82),(R Z2458 u176 176),Z3981⟩,⟨(R Z669 u109 109),Z1540,(R u63 Z2826 63),Z4067⟩,⟨(R u18 (R u1 Z833 1) 18),Z1881,(R u63 Z3139 63),(R u18 (R u1 Z833 1) 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
