import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s2568015 : Store4 := (node (node (node (node (node (lf 548875) (lf 12550824107) (lf 68727329366077) (lf 548875)) (node (lf 87421443301511) (lf 13960265870) (lf 3375457) (lf 87421443301511)) (node (lf 1368227) (lf 9150593986187843240136) (lf 117658213859356) (lf 1368227)) (node (lf 401449) (lf 16980484269) (lf 16643981379) (lf 401449))) (node (node (lf 13356032135) (lf 139100906021037) (lf 3547567) (lf 13356032135)) (node (lf 1286283) (lf 132505178579089) (lf 3285391) (lf 1286283)) (node (lf 1368103) (lf 13060808269526108487714) (lf 15369224222) (lf 1368103)) (node (lf 63225610018867) (lf 132506990543024) (lf 16242221170) (lf 63225610018867))) (node (node (lf 2080514063) (lf 1679561) (lf 3359023) (lf 2080514063)) (node (lf 1288047087694561294) (lf 16443416725) (lf 3342715) (lf 1288047087694561294)) (node (lf 12416524455) (lf 127558852821190) (lf 16107462768) (lf 12416524455)) (node (lf 16443154581) (lf 139104664576181) (lf 16443154581) (lf 16443154581))) (node (node (lf 7674638247921714299016) (lf 7047159881) (lf 3440961) (lf 7674638247921714299016)) (node (lf 2214797329) (lf 123709622509781) (lf 86871619387416) (lf 2214797329)) (node (lf 1417261) (lf 136905372803273) (lf 138550679928886) (lf 1417261)) (node (lf 136901614297269) (lf 136904835801273) (lf 136901614297269) (lf 136901614297269)))) (node (node (node (lf 1335431) (lf 4094124085) (lf 16980541628) (lf 1335431)) (node (lf 118208171532423) (lf 62128917192721) (lf 3514795) (lf 118208171532423)) (node (lf 434221) (lf 53332555702301) (lf 131951865233436) (lf 434221)) (node (lf 7583703057) (lf 132507057627309) (lf 15369683030) (lf 7583703057))) (node (node (lf 110511187370119) (lf 851282596235411612) (lf 3440927) (lf 110511187370119)) (node (lf 1532043) (lf 132506252353681) (lf 3482023) (lf 1532043)) (node (lf 6912532487) (lf 860261) (lf 136350046027806) (lf 6912532487)) (node (lf 133602945179827) (lf 7852679219) (lf 131956831289446) (lf 133602945179827))) (node (node (lf 87420906365063) (lf 1630279) (lf 3522863) (lf 87420906365063)) (node (lf 1318945) (lf 1540279456911376406) (lf 86871082516496) (lf 1318945)) (node (lf 11879653513) (lf 1908841) (lf 16912449571) (lf 11879653513)) (node (lf 1396146674501730326) (lf 9298276040563618513076) (lf 1396146674501730326) (lf 1396146674501730326))) (node (node (lf 99516339658901) (lf 14564335817) (lf 3547567) (lf 99516339658901)) (node (lf 88521357598865) (lf 136904298930391) (lf 117657945423896) (lf 88521357598865)) (node (lf 11611234445) (lf 8855486620552901755048) (lf 12483076154) (lf 11611234445)) (node (lf 136901614280857) (lf 136904768684216) (lf 136901614280857) (lf 136901614280857)))) (node (node (node (lf 2617368583) (lf 4094074909) (lf 3187075) (lf 2617368583)) (node (lf 84628054252200188107210772) (lf 15101206729) (lf 3342691) (lf 84628054252200188107210772)) (node (lf 1482915) (lf 1585320401323098144) (lf 10603487262) (lf 1482915)) (node (lf 7583703081) (lf 1657386792527921200) (lf 136353804124246) (lf 7583703081))) (node (node (lf 11476787339) (lf 12483739806) (lf 3178789) (lf 11476787339)) (node (lf 10537312397) (lf 1990871) (lf 3252619) (lf 10537312397)) (node (lf 127004935774343) (lf 1941733) (lf 12482723875) (lf 127004935774343)) (node (lf 4094074931) (lf 2007157) (lf 133057014022256) (lf 4094074931))) (node (node (lf 10671480967) (lf 118210990497927) (lf 3326259) (lf 10671480967)) (node (lf 2214846489) (lf 118761685827734) (lf 9664225296) (lf 2214846489)) (node (lf 1400875) (lf 66528037642281) (lf 117659958689846) (lf 1400875)) (node (lf 3825655849) (lf 2039929) (lf 3825655849) (lf 3825655849))) (node (node (lf 30238650343447) (lf 6241787981) (lf 3342663) (lf 30238650343447)) (node (lf 123705863938193) (lf 136903762043033) (lf 131951596797976) (lf 123705863938193)) (node (lf 15906349229) (lf 15839543466) (lf 133053390143546) (lf 15906349229)) (node (lf 4094124083) (lf 207816020082746) (lf 4094124083) (lf 4094124083)))) (node (node (node (lf 10134610055) (lf 8389107741) (lf 3350935) (lf 10134610055)) (node (lf 7969822190145161576584) (lf 15101206673) (lf 3506535) (lf 7969822190145161576584)) (node (lf 1482925) (lf 15101264032) (lf 10603749406) (lf 1482925)) (node (lf 97318323159184) (lf 132507057856689) (lf 131956428636256) (lf 97318323159184))) (node (node (lf 95118293082253) (lf 175925618933792) (lf 3326245) (lf 95118293082253)) (node (lf 1302559) (lf 1777877) (lf 3473785) (lf 1302559)) (node (lf 3825541159) (lf 1612345848116297766) (lf 14362001443) (lf 3825541159)) (node (lf 12685090997) (lf 139104933028083) (lf 138554706460786) (lf 12685090997))) (node (node (lf 114910844559501) (lf 127008023044231) (lf 3506487) (lf 114910844559501)) (node (lf 6509830175) (lf 66526426882121) (lf 133050571571216) (lf 6509830175)) (node (lf 12550774955) (lf 132506789404873) (lf 126456051843126) (lf 12550774955)) (node (lf 8120639541) (lf 1693419988130136120) (lf 8120639541) (lf 8120639541))) (node (node (lf 47830836371475) (lf 129756332400780) (lf 3539287) (lf 47830836371475)) (node (lf 319523) (lf 136904298930377) (lf 86871887822876) (lf 319523)) (node (lf 166029477330958) (lf 16980517101) (lf 15033172035) (lf 166029477330958)) (node (lf 12685107371) (lf 8389566525) (lf 12685107371) (lf 12685107371))))) (node (node (node (node (lf 548883) (lf 1532083) (lf 139104664527037) (lf 548883)) (node (lf 100615985504407) (lf 1622158) (lf 3440993) (lf 100615985504407)) (node (lf 1400995) (lf 8265118743802991411352) (lf 123155772080156) (lf 1400995)) (node (lf 7583703081) (lf 15906480301) (lf 16912449603) (lf 7583703081))) (node (node (lf 7305658333200028598407) (lf 139100906021021) (lf 3162391) (lf 7305658333200028598407)) (node (lf 1532061) (lf 132506252353737) (lf 3375473) (lf 1532061)) (node (lf 3691323431) (lf 16309346531) (lf 126454441230366) (lf 3691323431)) (node (lf 32439284424723) (lf 132506722107568) (lf 16643981413) (lf 32439284424723))) (node (node (lf 2080497675) (lf 1745097) (lf 3440943) (lf 2080497675)) (node (lf 1319071) (lf 1761367) (lf 3383707) (lf 1319071)) (node (lf 11342766217) (lf 127558852821158) (lf 16241680498) (lf 11342766217)) (node (lf 1499191) (lf 134706483601589) (lf 1499191) (lf 1499191))) (node (node (lf 7674638256168252850312) (lf 14027399367) (lf 3473729) (lf 7674638256168252850312)) (node (lf 6509830169) (lf 136903762043093) (lf 100065759117336) (lf 6509830169)) (node (lf 4094009387) (lf 136905372803241) (lf 12482797626) (lf 4094009387)) (node (lf 101717107875993) (lf 136905574121688) (lf 101717107875993) (lf 101717107875993)))) (node (node (node (lf 1335435) (lf 4094124077) (lf 16980476092) (lf 1335435)) (node (lf 963870386419851398) (lf 15101206733) (lf 3539297) (lf 963870386419851398)) (node (lf 10773348927599370633250) (lf 68725987057693) (lf 133051376877596) (lf 10773348927599370633250)) (node (lf 3288702993) (lf 9298240007367613317292) (lf 126458199326806) (lf 3288702993))) (node (node (lf 92919001391241) (lf 1532087) (lf 3473695) (lf 92919001391241)) (node (lf 102265185861770) (lf 8855446076609772716176) (lf 3506545) (lf 102265185861770)) (node (lf 88859811120682653817520134) (lf 958565) (lf 138549069316126) (lf 88859811120682653817520134)) (node (lf 133603213615283) (lf 16443662563) (lf 133056342933606) (lf 133603213615283))) (node (node (lf 9731956871) (lf 12027664485213765386246) (lf 3162419) (lf 9731956871)) (node (lf 18144022470681) (lf 188022327394326) (lf 10939924496) (lf 18144022470681)) (node (lf 15637815465) (lf 66528037642343) (lf 16912769148) (lf 15637815465)) (node (lf 12416639143) (lf 9150688575524852891828) (lf 12416639143) (lf 12416639143))) (node (node (lf 117108525703317) (lf 15638077641) (lf 3227973) (lf 117108525703317)) (node (lf 123705863954585) (lf 123709622509721) (lf 123155503644696) (lf 123705863954585)) (node (lf 15906218155) (lf 9150634525732254580904) (lf 15369453626) (lf 15906218155)) (node (lf 136901614182553) (lf 1024115) (lf 136901614182553) (lf 136901614182553)))) (node (node (node (lf 4764917767) (lf 8389107765) (lf 3285391) (lf 4764917767)) (node (lf 6789122479188201341064) (lf 16174948553) (lf 3359079) (lf 6789122479188201341064)) (node (lf 1417385) (lf 1585320401323032608) (lf 10940039198) (lf 1417385)) (node (lf 7583703057) (lf 1657386792527724592) (lf 138552827412566) (lf 7583703057))) (node (node (lf 1400971) (lf 175925887434800) (lf 3195173) (lf 1400971)) (node (lf 12684861589) (lf 16242098388) (lf 3375481) (lf 12684861589)) (node (lf 127005875298439) (lf 2007269) (lf 12483584058) (lf 127005875298439)) (node (lf 7852171315) (lf 66528306159701) (lf 136355548954736) (lf 7852171315))) (node (node (lf 711647915559436422) (lf 15503909063) (lf 3359031) (lf 711647915559436422)) (node (lf 53328528793625) (lf 1777753) (lf 117657408552976) (lf 53328528793625)) (node (lf 3959791659) (lf 108807456308923179341512744) (lf 123157516910646) (lf 3959791659)) (node (lf 3825655833) (lf 66527500640313) (lf 3825655833) (lf 3825655833))) (node (node (lf 47830836387863) (lf 7315628109) (lf 3359063) (lf 47830836387863)) (node (lf 123705863905425) (lf 136904298930389) (lf 133051108442136) (lf 123705863905425)) (node (lf 8707709976289488486540) (lf 1933482) (lf 136351925076026) (lf 8707709976289488486540)) (node (lf 4094124075) (lf 2072701) (lf 4094124075) (lf 4094124075)))) (node (node (node (lf 11208351879) (lf 103916399665309) (lf 3449251) (lf 11208351879)) (node (lf 10671595659) (lf 16174948497) (lf 3539303) (lf 10671595659)) (node (lf 1876141) (lf 15101198496) (lf 117658348077086) (lf 1876141)) (node (lf 131953275011240) (lf 132507057660081) (lf 133055940280416) (lf 131953275011240))) (node (node (lf 112711552966797) (lf 581699) (lf 3162407) (lf 112711552966797)) (node (lf 18144022421519) (lf 2007253) (lf 3539321) (lf 18144022421519)) (node (lf 7046832169) (lf 1612345848116068390) (lf 14362632278) (lf 7046832169)) (node (lf 12416622741) (lf 136905641320661) (lf 138555109113976) (lf 12416622741))) (node (node (lf 114910844690577) (lf 1035945575462789254) (lf 3522871) (lf 114910844690577)) (node (lf 2214830105) (lf 66526426882073) (lf 136349106503696) (lf 2214830105)) (node (lf 11611234443) (lf 132506789404841) (lf 131953610063926) (lf 11611234443)) (node (lf 8120639529) (lf 1693419987324829752) (lf 8120639529) (lf 8120639529))) (node (node (lf 47830836371463) (lf 1704134) (lf 3277145) (lf 47830836371463)) (node (lf 352291) (lf 123709622395033) (lf 10940022812) (lf 352291)) (node (lf 166029074677774) (lf 16175177933) (lf 827459) (lf 166029074677774)) (node (lf 1548475) (lf 8389501021) (lf 1548475) (lf 1548475))))) (node (node (node (node (lf 9518817198302440800262) (lf 1532075) (lf 16980541676) (lf 9518817198302440800262)) (node (lf 100615582834823) (lf 1712209) (lf 3473761) (lf 100615582834823)) (node (lf 1466531) (lf 9150562459341049888920) (lf 15369207836) (lf 1466531)) (node (lf 401425) (lf 139104396091597) (lf 123159664394326) (lf 401425))) (node (node (lf 84122371432583) (lf 139100905971869) (lf 3522841) (lf 84122371432583)) (node (lf 1302667) (lf 123709085524113) (lf 3441009) (lf 1302667)) (node (lf 56628540153895) (lf 1089997568963535010) (lf 131951999451166) (lf 56628540153895)) (node (lf 63225878470707) (lf 1085497268139327664) (lf 16644874360) (lf 63225878470707))) (node (node (lf 2080497671) (lf 1745101) (lf 3457327) (lf 2080497671)) (node (lf 1302679) (lf 188022394642502) (lf 83572547584016) (lf 1302679)) (node (lf 15637749927) (lf 127558852591782) (lf 16643981347) (lf 15637749927)) (node (lf 1396146674501828646) (lf 139104933028053) (lf 1396146674501828646) (lf 1396146674501828646))) (node (node (lf 3422724115) (lf 14564270279) (lf 3506497) (lf 3422724115)) (node (lf 6509830161) (lf 119311441764505) (lf 102264782405656) (lf 6509830161)) (node (lf 11879686315) (lf 132506789159081) (lf 117660227125306) (lf 11879686315)) (node (lf 136901614297257) (lf 136905574121656) (lf 136901614297257) (lf 136901614297257)))) (node (node (node (lf 10872766598) (lf 4094124061) (lf 139104597409980) (lf 10872766598)) (node (lf 1253401) (lf 16174948557) (lf 3162467) (lf 1253401)) (node (lf 1384611) (lf 12839492372788570325020) (lf 136349911810076) (lf 1384611)) (node (lf 7583703085) (lf 1974385) (lf 131955757547606) (lf 7583703085))) (node (node (lf 2885804043) (lf 1532063) (lf 3490079) (lf 2885804043)) (node (lf 1286173) (lf 1761493) (lf 3539313) (lf 1286173)) (node (lf 100616656707719) (lf 1876195) (lf 12214255651) (lf 100616656707719)) (node (lf 837769598330101922) (lf 16443662515) (lf 136354877866086) (lf 837769598330101922))) (node (node (lf 10671497359) (lf 15503794375) (lf 3277107) (lf 10671497359)) (node (lf 2214846493) (lf 14564384967) (lf 100065222246416) (lf 2214846493)) (node (lf 15637881001) (lf 66527500754985) (lf 102266795671606) (lf 15637881001)) (node (lf 1515577) (lf 9298262528114529304756) (lf 1515577) (lf 1515577))) (node (node (lf 116560313417877) (lf 15638143177) (lf 3260741) (lf 116560313417877)) (node (lf 88521223381137) (lf 136903762043081) (lf 15369175064) (lf 88521223381137)) (node (lf 12685025453) (lf 9150666052578913616040) (lf 126456320278586) (lf 12685025453)) (node (lf 1116994424628740264) (lf 1024059) (lf 1116994424628740264) (lf 1116994424628740264)))) (node (node (node (lf 9597689991) (lf 4094009373) (lf 3293443) (lf 9597689991)) (node (lf 7969714099905612644488) (lf 14027399313) (lf 3424615) (lf 7969714099905612644488)) (node (lf 1482921) (lf 1585320401054597152) (lf 100066161770526) (lf 1482921)) (node (lf 132503030833297) (lf 1657386792259289136) (lf 15369764960) (lf 132503030833297))) (node (node (lf 86321394720907) (lf 175925887434784) (lf 3260709) (lf 86321394720907)) (node (lf 12684861581) (lf 6241853525) (lf 3424633) (lf 12684861581)) (node (lf 819747502366670982) (lf 1892455) (lf 548899) (lf 819747502366670982)) (node (lf 7852236853) (lf 68727597867061) (lf 138554572243056) (lf 7852236853))) (node (node (lf 1187857) (lf 14430036103) (lf 3424567) (lf 1187857)) (node (lf 2214846481) (lf 66526963769431) (lf 123154966773776) (lf 2214846481)) (node (lf 3959775243) (lf 108807751456828358694338600) (lf 12214640694) (lf 3959775243)) (node (lf 8120639543) (lf 1693419988130267224) (lf 8120639543) (lf 8120639543))) (node (node (lf 47832447000599) (lf 15906513101) (lf 3424599) (lf 47832447000599)) (node (lf 725166411895472272) (lf 123709622493337) (lf 136349643374616) (lf 725166411895472272)) (node (lf 166029477363750) (lf 1851562) (lf 138550948364346) (lf 166029477363750)) (node (lf 3959840811) (lf 8389566573) (lf 3959840811) (lf 3959840811)))) (node (node (node (lf 13355835527) (lf 139100906021045) (lf 3482023) (lf 13355835527)) (node (lf 1302685) (lf 132506252353741) (lf 3211625) (lf 1302685)) (node (lf 1876149) (lf 123709555343520) (lf 123155906297886) (lf 1876149)) (node (lf 1466419) (lf 132506990739664) (lf 136354475212896) (lf 1466419))) (node (node (lf 1171471) (lf 811075) (lf 3162411) (lf 1171471)) (node (lf 157232310509590) (lf 1745045) (lf 3187075) (lf 157232310509590)) (node (lf 7046897705) (lf 1612345298024710182) (lf 15033720928) (lf 7046897705)) (node (lf 16443187381) (lf 136905641320629) (lf 16443187381) (lf 16443187381))) (node (node (lf 6493974569610265067656) (lf 1646665) (lf 3350935) (lf 6493974569610265067656)) (node (lf 2214830097) (lf 66526963769369) (lf 138548129792016) (lf 2214830097)) (node (lf 12550758539) (lf 136904835915977) (lf 133053121708086) (lf 12550758539)) (node (lf 8120639513) (lf 136905641238745) (lf 8120639513) (lf 8120639513))) (node (node (lf 47832447049751) (lf 13960265870) (lf 3244381) (lf 47832447049751)) (node (lf 417827) (lf 136904298930329) (lf 100066027552796) (lf 417827)) (node (lf 1450033) (lf 16175177901) (lf 15435874371) (lf 1450033)) (node (lf 103916399648939) (lf 8389500989) (lf 103916399648939) (lf 103916399648939))))) (node (node (node (node (lf 1138823) (lf 1548349) (lf 139104597409980) (lf 1138823)) (node (lf 118207768879239) (lf 62128917192777) (lf 3490145) (lf 118207768879239)) (node (lf 1859747) (lf 53332555767837) (lf 126454307012636) (lf 1859747)) (node (lf 925745) (lf 139104396091565) (lf 14362124374) (lf 925745))) (node (node (lf 92919001325703) (lf 139100905906333) (lf 3359007) (lf 92919001325703)) (node (lf 1532063) (lf 132505178546321) (lf 3457393) (lf 1532063)) (node (lf 6912663591) (lf 827491) (lf 133051511095326) (lf 6912663591)) (node (lf 92487031319405306755432466) (lf 1990771) (lf 16913309820) (lf 92487031319405306755432466))) (node (node (lf 9731956875) (lf 125358554317000) (lf 3506479) (lf 9731956875)) (node (lf 1302671) (lf 188022394642454) (lf 85771570872336) (lf 1302671)) (node (lf 12416589993) (lf 127008761233574) (lf 16644333688) (lf 12416589993)) (node (lf 1396146674501828630) (lf 139104933028021) (lf 1396146674501828630) (lf 1396146674501828630))) (node (node (lf 3422740499) (lf 15638012103) (lf 3522881) (lf 3422740499)) (node (lf 123705863954589) (lf 123709622509769) (lf 10201096216) (lf 123705863954589)) (node (lf 12684992683) (lf 136904835670185) (lf 123157785346106) (lf 12684992683)) (node (lf 136901614297241) (lf 136905573990584) (lf 136901614297241) (lf 136901614297241)))) (node (node (node (lf 1543626759) (lf 8389107771) (lf 3162371) (lf 1543626759)) (node (lf 48930482233367) (lf 14027432081) (lf 3260771) (lf 48930482233367)) (node (lf 1417379) (lf 1843297) (lf 138548935098396) (lf 1417379)) (node (lf 3288670225) (lf 62129454063665) (lf 133055269191766) (lf 3288670225))) (node (node (lf 1171595) (lf 1499295) (lf 3522847) (lf 1171595)) (node (lf 12684894365) (lf 1990869) (lf 3342709) (lf 12684894365)) (node (lf 127005875314855) (lf 1908965) (lf 12215148598) (lf 127005875314855)) (node (lf 1482805) (lf 134156727894194) (lf 138553901154406) (lf 1482805))) (node (node (lf 10671480971) (lf 13490512007) (lf 3309875) (lf 10671480971)) (node (lf 53328528793629) (lf 14430036119) (lf 102264245534736) (lf 53328528793629)) (node (lf 15637749897) (lf 66528037642313) (lf 12214362166) (lf 15637749897)) (node (lf 3825655861) (lf 9298276040562678857908) (lf 3825655861) (lf 3825655861))) (node (node (lf 1237015) (lf 15638012041) (lf 3293509) (lf 1237015)) (node (lf 123705863938201) (lf 119311441666201) (lf 126454038577176) (lf 123705863938201)) (node (lf 15906250925) (lf 1933538) (lf 131953878499386) (lf 15906250925)) (node (lf 1531963) (lf 942139) (lf 1531963) (lf 1531963)))) (node (node (node (lf 13355786375) (lf 8389107757) (lf 3326211) (lf 13355786375)) (node (lf 7969822186296669536392) (lf 16175079633) (lf 3457383) (lf 7969822186296669536392)) (node (lf 1876137) (lf 15101264080) (lf 102265185058846) (lf 1876137)) (node (lf 132503030800529) (lf 132507057856721) (lf 126458870415456) (lf 132503030800529))) (node (node (lf 112711552835723) (lf 175925887369248) (lf 3309861) (lf 112711552835723)) (node (lf 846764701413179532) (lf 7852433429) (lf 3449251) (lf 846764701413179532)) (node (lf 1384489) (lf 1612345848116297798) (lf 1335363) (lf 1384489)) (node (lf 12416622771) (lf 112434676543674628493180980) (lf 136355683172466) (lf 12416622771))) (node (node (lf 44532435656719) (lf 15503777927) (lf 3473719) (lf 44532435656719)) (node (lf 53328528793617) (lf 53332287348761) (lf 131951059927056) (lf 53328528793617)) (node (lf 10994520700901422022666) (lf 136905372803303) (lf 15369420854) (lf 10994520700901422022666)) (node (lf 66524279136281) (lf 1693419988130267192) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 30238650327059) (lf 14027432077) (lf 3473751) (lf 30238650327059)) (node (lf 1008894837821505680) (lf 136903762026649) (lf 138548666662936) (lf 1008894837821505680)) (node (lf 166029477363726) (lf 1941613) (lf 14362001475) (lf 166029477363726)) (node (lf 12685107379) (lf 8389566557) (lf 12685107379) (lf 12685107379)))) (node (node (node (lf 13355901063) (lf 103916399599773) (lf 3514795) (lf 13355901063)) (node (lf 12550643851) (lf 123709085556881) (lf 3342697) (lf 12550643851)) (node (lf 1026919682631073954) (lf 1859683) (lf 10604027934) (lf 1026919682631073954)) (node (lf 32439284441139) (lf 132506990739632) (lf 138553498501216) (lf 32439284441139))) (node (node (lf 17043571204107) (lf 11953940565911115726914) (lf 3309867) (lf 17043571204107)) (node (lf 157232310509582) (lf 16443449557) (lf 3219847) (lf 157232310509582)) (node (lf 11879653543) (lf 128108608643271) (lf 16107044899) (lf 11879653543)) (node (lf 16443220149) (lf 139104664576213) (lf 16443220149) (lf 16443220149))) (node (node (lf 7674566190327676371080) (lf 7047094345) (lf 3375425) (lf 7674566190327676371080)) (node (lf 6509830173) (lf 103972048106303450790821912) (lf 85772107743256) (lf 6509830173)) (node (lf 837764100167843978) (lf 136904835915945) (lf 136351656640566) (lf 837764100167843978)) (node (lf 101717107974297) (lf 136905641107641) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 84023517438318590189256710) (lf 1704078) (lf 3318163) (lf 84023517438318590189256710)) (node (lf 811043) (lf 136903761928345) (lf 102265050841116) (lf 811043)) (node (lf 401453) (lf 16980484301) (lf 16107044931) (lf 401453)) (node (lf 12685107371) (lf 8389369917) (lf 12685107371) (lf 12685107371))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9fa2dec18909a9 0x5da2dfc28304c6 0x130c24945c18082 0x109e26184268927) (w 0x171605e85c388be 0x16722e3c4b70885 0x117a2e4c5970696 0xc402945cb8986)) (q (w 0x173e147827e8b9b 0x125c1eb841d0971 0x119e21084668ba3 0x10b411c841f08c9) (w 0x17561d5836e8ba7 0x11842ebc4b70969 0x8e42edc3d70bb3 0x12d425b84a48bbb))) (q (q (w 0x178619183408bbf 0x1102177c2ef048d 0x12dc24145e38986 0x36418a4483896a) (w 0xf561a583d4896b 0x12ca2f2c4270901 0x124c25945e78986 0x149414484c88bd3)) (q (w 0x125e20e84968bd7 0x114a220c5cb0881 0xa5412345cb8bce 0x1084217428f851e) (w 0x179e0938174885f 0x8e22f6c5e30945 0x12a421545ef830e 0x21c16844a9888a)))) (q (q (q (w 0x36406a84d48be3 0xc541e983948be7 0x117c24084a30472 0x17d6082800c87a7) (w 0x112a2fbc2990501 0x7540e2444b897a 0x110410782328bf3 0xe422fdc18702ea)) (q (w 0xe420c1c18306a2 0x12a405f43518bbe 0x17f60db81ac8bbf 0xfa22ffc3790739) (w 0xde41b7460185e2 0x181629d800c8c07 0x121a303c1e30125 0x182e23286098912))) (q (q (w 0x3220dc41b08a9 0x183605185330142 0x32307c54b0019 0x14cc006453d8a7a) (w 0x1846129827a8a67 0xbd4123828b0635 0xbba309c31905f6 0x107422242e585ca)) (q (w 0x1116231817905df 0x114a30ac28b048d 0x17641ec44538986 0x1866229845e8c2f) (w 0x107c22c461b8392 0x101230ec42d0392 0x11d230fc3310666 0x18862148475896e))))) (q (q (q (q (w 0x130c23946238592 0x130e20d842888e7 0x1122297c52f0019 0x7542c844218842) (w 0xb542af44498aa2 0x10b2312c5530aa2 0x7542ce441f883e 0x104c226442d8aa6)) (q (w 0x47a209c435034e 0x47a21ac5890a76 0x10e229dc5a70a96 0xf9a20cc10b0832) (w 0xee41d744398772 0x169e19183708a97 0xf8a313c445046d 0xd5c2c546298772))) (q (q (w 0x171c22a462b8b1a 0x83c106850e88ab 0x142c1068570841f 0x174e2e980c08b8f) (w 0x18b60bc84a90181 0x18be09f81450745 0xe841cf826b06d5 0x9a413683a28c63)) (q (w 0x18d620e84a68c67 0x18de0b3817106e5 0x18e612182450555 0x7b231dc1850471) (w 0x66231ec1130232 0x954141463f828e 0x10c425e840e8c83 0xf5a321c10b000a)))) (q (q (q (w 0xecc1ec46458692 0x145c02684ce8767 0x192616e83d88c8f 0x103e208840f0009) (w 0xf6a208c26304b5 0x9fa2e5c1c90b96 0x13d2208c2830822 0x91a325c1d303aa)) (q (w 0x75c1ec464d8526 0x19260eb86488c9f 0xc92328c1270679 0xdd2192c107065a) (w 0xd2c1ed46538066 0x195e1bc83708cab 0x101220ec41d08c5 0x107425346598762))) (q (q (w 0x1022253c239083b 0xde4202465b840e 0x102c0df84048cbb 0x19861bb84048cbf) (w 0x5da331c3770815 0x49c0e246658bda 0x19a614b83168ccf 0x135a335c3c50811)) (q (w 0x128a336c187030a 0x12dc24a466f88e6 0x12de1298282892b 0xe741d0814b06d5) (w 0x19c615f824686d7 0x19ce17082e7048d 0x5d233ac16d0451 0xbe4123445588aa)))))) (q (q (q (q (q (w 0x19de132824685f3 0xc6233cc0510505 0x114c251467b8186 0xf9c0a683688cfb) (w 0xa4430a467f87c6 0x185633283928523 0x190a332c41b038d 0x32321c19f0346)) (q (w 0xa8c123410d821a 0x1a0618f83ae8547 0x1a0e18d82690631 0x13ba342c2bf0809) (w 0xa2418a4687824e 0x122624484aa8d13 0xf8a255c2e50be1 0xf9a2f8c36705da))) (q (q (w 0x1332345c3e3029a 0x104c085468d8082 0x2f431082c68827 0x1a4603980bc8d1f) (w 0xd1613582630689 0x5c620481710809 0x1a4e0e384c30181 0x8d234ac2190469)) (q (w 0xd5c1d146178c2e 0xbec17a82468d2f 0xbce17982f885f7 0xc52151c29d0545) (w 0x1a6605f82f98bca 0xdba34dc02f04fd 0x1224243469d86fe 0x122626181c6890f)))) (q (q (q (w 0x2f217cc2f90179 0xd6c1a146238c46 0x1a7e08f838b0262 0x17d21cbc39707c5) (w 0x11a422d46a182ba 0x9fc00e827a88b7 0x1a9613d825b0d47 0x2f2337c66f0589)) (q (w 0xabc12346a780fa 0x1aae1a583368d53 0xd7c1a1814107d1 0x11ae235823e8d5b) (w 0x1012357c35707c5 0xa4435246b18772 0x11be237823e8d67 0x101235ac07d038d))) (q (q (w 0xa141ca46b7877e 0x1aee1ab839c8d73 0x4d235ec1d30471 0xccc1e541358202) (w 0xf3619983cc8797 0xf220afc10302bd 0x4140d643c98666 0xf3e19983ce835b)) (q (w 0xdb21b4c32f06d1 0xcc41c5436d865e 0x41608285fc8717 0xeda1a9c32906a5) (w 0x3ec0ab432b8656 0xd56194835482af 0x4aa07ec0fd034d 0x8ec125412b81f2))))) (q (q (q (q (w 0x3fe07f8320834f 0x12125c0090d3d 0x105c0024321882a 0xede218810a800b) (w 0x42a20ac4330215 0x11b411f410b886e 0xfc626083f0847f 0x123220bc4690849)) (q (w 0x12f42114425897a 0x10c625e843a8847 0x1052219c4bd0879 0x12c42354415897e) (w 0x10ee250848e886f 0xc8211fc4a1047d 0x11fc237432188fe 0x114622e8450887b))) (q (q (w 0x32002c45d0009 0x44400641018202 0x41e083800c8223 0x32081c1030019) (w 0x14dc006410f821e 0x11a6289800c88bb 0x32235c5430019 0x13ec006446d8a82)) (q (w 0x11fe2a3800c88df 0x47a006c4cb0019 0x2c08f40098012 0xc9c11e80fe8017) (w 0x47e019837281ff 0x6b2125c3310495 0x242fa43278266 0x83411a448d8016)))) (q (q (q (w 0x8dc20e8392891f 0x12c615d83ae8943 0xc6a25ec6350725 0x130614f84bf81e2) (w 0x8e4265c5d907b5 0xe740be834909f7 0x67434045138742 0xec410386168a6f)) (q (w 0x1cc34745418816 0x151e15d84088a87 0xe2e1ba816b0715 0x12741a945fd86de) (w 0x9241414353882a 0x12761e28404882b 0x107611c841d0729 0xf2a340c1bf0815))) (q (q (w 0x1a7e202840b037e 0x1a7a35fc3850809 0x38c11a46c18d0a 0xe84135839e8d87) (w 0x1b1e191836e8d8b 0xc32364c3c1075d 0xdba186c43708fa 0x106424f443786f6)) (q (w 0x8d4305831088fb 0x1b2e1fc8234893f 0x1b361a382670685 0x17fa367c1fb0815) (w 0xeba368c26904da 0xaca369c3c10356 0xa8c18d46d5848a 0x1b5c17083188daf))))))) (q (q (q (q (q (q (w 0x1b6e1bf869e8db3 0xd0c1a080210269 0x1ab41f481cb0043 0x7341f241cb8686) (w 0x1b7e1b082468dbb 0xb8e17682e3048d 0xe0c176c03302bd 0x91a370c36f06ea)) (q (w 0x102a371c2ff05ee 0x91a372c3810c6e 0x88420546e786fe 0x87420446e98702) (w 0xdfc36746eb878e 0x102a376c2e30d9f 0xfa2377c381044e 0xde41b1839f028e))) (q (q (w 0xae01580988de3 0xe92356c6ad0041 0xc521d2c389032a 0x1c405e46f38c16) (w 0x1bde01c805c8deb 0x1ac237cc387080d 0x1bee1578247070a 0xeda0e5c3230395)) (q (w 0x57a37ec0ff084a 0x6e411446ff82d6 0x127624e82468e03 0x96c00f8017012d) (w 0x96e36d8246802f 0xc61ba803104fd 0x1062241c4830621 0xce20c6c18d0322)))) (q (q (q (w 0x302092c34d024a 0xa142ff434d80fa 0x1c0e14686108db7 0x72a326c28d0c99) (w 0x90435241cb86ae 0x1b4434282468d4b 0xee432e470586f2 0x1c2632d82368e0f)) (q (w 0xc52385c4870629 0xe1434f470d85aa 0x7ac1f4470f848a 0x9d4123435f86be) (w 0x1a2424383948e23 0x93c14047138512 0x10141ee839c8e2b 0xafc1e64717870a))) (q (q (w 0x1c6e19183ae8e33 0x1c761db843302ad 0xc4a38fc1dd0abd 0xc8c1ba47218916) (w 0x1c9604d852e8e47 0x1532393c0dd09f9 0xa6c13f472987da 0xb740ee849e8e57)) (q (w 0x5fc0c083b68e5b 0x155c005852e8303 0x10660ed84188e5f 0xdd2397c0090e5d) (w 0x155c3974731864a 0x1cce14c831a8e5f 0x13ee0c3834b09f5 0x17a61ed85e90675))))) (q (q (q (q (w 0x1cd60b6816f0815 0x1cde02580470a5d 0xe2e36383230715 0xeba39cc26d048d) (w 0xe8239dc1ab077a 0x12c13e473d82da 0x186c11c427d84aa 0x51409a461b83a6)) (q (w 0xb4209ac341068e 0x135239fc2550572 0x6142cc87418536 0x1bfc1b74743830e) (w 0x94c09a46ff86ea 0x1d1e1bb83728e8b 0x7123a4c433076d 0x61c35e41a5834a))) (q (q (w 0x110622081748d7b 0x1d2e22f84530389 0xd1a1eac2d307a9 0x1d1a3a6c01b003a) (w 0xa141c9474f82a2 0x1d4e09385968ea3 0x1ab40a082bf07c9 0xe7215fc3430042)) (q (w 0xe04246475586c2 0x6dc197820106e2 0xf9c34583e3020a 0xebc0fb84088eaf) (w 0x1ce41f241f78772 0x1ce60d68105023a 0xee41d7875703ee 0x1d5e1bf840483ef)))) (q (q (q (w 0x12341c08221080d 0xf8c08281b7065e 0x7da3acc3e70d16 0xebc3ab87590572) (w 0x8041ba41f78772 0x1ce615c83af0e72 0x1d662b783ed0b69 0x57a3adc3ed09b9)) (q (w 0xc410081ad0232 0x1ce41b7837504ea 0x1d4c2a94031875e 0x61c093861a835b) (w 0x159c1f6859e8e73 0x1d7618583108ea7 0xdc23afc0710ba5 0x1f4349476186fa))) (q (q (w 0x4140ac83748d27 0x1a2c1f381b7091a 0xebc01883e3065e 0x41606f84f88063) (w 0x1684005800908d5 0x2c0048532836f 0x2c23447638ad6 0xf623b2c5210012)) (q (w 0xc8c1a344838906 0x1da619183428ecf 0xdc23b5c4930671 0x102c1e443718702) (w 0x1db61bc839e8793 0x8ca3b7c3b9080d 0xa94123474b8e96 0x56428b42a5853e)))))) (q (q (q (q (q (w 0xd2c1c8477187da 0x98c3174773830e 0xd061b283430682 0x91a317c2bb0c99) (w 0x1a0432e47758962 0xe1c205468186f2 0x1de61f785268eef 0xe1c290862f0809)) (q (w 0x1dee15d84048c5f 0xc52151c2a3062d 0x1b6e23286090db6 0x37c11b817d073d) (w 0x102c103822309f2 0x88c08286da8efb 0xb4c1bc840b0efa 0xa7438b410586c6))) (q (q (w 0x1484082851d05e6 0x41637587650de2 0x41428b83b90ef1 0x6e4204429d8d16) (w 0xde420346db878e 0x1b6e36d83e6880f 0xa743b286eb878e 0xa741ee865c853b)) (q (w 0xe6c358877887bb 0x8d21cdc5ff0a2e 0xc5424584670dba 0xf14204820701c6) (w 0xbcc12384e10a3a 0xe6c1cf83850dc6 0x9a414282d30a42 0xf7414e81050bfe)))) (q (q (q (w 0xa761538246820b 0xa9e13682650bc1 0xe6e12b803308d1 0xdd21eec16b0d8d) (w 0x14aa1cdc3230736 0x1a841ba46dd87da 0xdec1ac82468d43 0xdb4120838a8de3)) (q (w 0xef4378c3c10de2 0x1d940d483af0962 0x1c0ad86c7026a 0xc8c1a381450a42) (w 0x57a0adc39b0bc2 0x6ac0af47178e76 0xf0c378477d875e 0x5ac3b287170efa))) (q (q (w 0xc8c1a381450a42 0xf0e0ad839b0bc2 0x5d2378c22b02bd 0x19c07e844b0302) (w 0x108422d81c9038a 0x14440ea83d70976 0xe9c0af81ef0a3e 0x54409085e10692)) (q (w 0x145429483b1035e 0x46438b877d0de2 0xc8c1cd834702b6 0x175c0ea83d68977) (w 0xc9e19384688a23 0x51425d87710ec9 0xe6c2f08323068e 0xc9e19383468a3f))))) (q (q (q (q (w 0x110a317c62f0741 0x13240c481750a22 0x1d3409980610a2a 0xdb4135826f08d2) (w 0xee4294862f0a4a 0xebc1d8851f0a56 0x5940b48159064e 0x56c1e184bb0eca)) (q (w 0x514090834902a2 0xe6c2f08323068e 0x145a030c32306ea 0xb6c27241338dba) (w 0xb6c27141458ae6 0xb6c275415b8abe 0xb5c2ce416985aa 0x13a20b4c16909ea))) (q (q (w 0x5a42c8858505ba 0x186030852682d3 0x1472065c0cb0de9 0xc9e2f984c901ca) (w 0x102a1a3c6630725 0x19cc18e439b86fe 0x102413a8670863b 0x14ba1e1c2690816)) (q (w 0x8a420544bb8102 0x20e04184ba8a23 0x1d521d2c2a10749 0x38c39642938526) (w 0x12c41e783ae8977 0x147e00380aa879f 0xe7a2f9c49101fd 0xdb2317c32f0662)))) (q (q (q (w 0xd52338c3430d9a 0x6fc1f2435588fa 0x1b76003841088fb 0xf261c383c90df1) (w 0xcb4004800b020d 0xf3615d83cc8de3 0xf5a0adc15b0aa1 0x9a41f446f58696)) (q (w 0xfac03046f984d6 0xb6c03a85ca8e2f 0xafc33b45cb83ae 0x40a15fc3570d5a) (w 0xee41f246778012 0x1f403884e88d5b 0x138c03985508e5b 0x49c2d6472d8e5a))) (q (q (w 0xa6c1d147558abe 0x1dc603e81c88ecb 0x129e0c384a70ee5 0x14da220c4410465) (w 0xf5c2fc83390762 0x14de2eb841b092a 0x8da3bec15906e1 0xfbc2cd477f830e)) (q (w 0x61402085d28f03 0x114622884ae8f07 0xf8a257c4090b25 0x66a1f1c333065e) (w 0x10405f419b828e 0x1e1e020851a8f0b 0x163a3c4c3ed0ac9 0xed437e478b87d6)))))))) (q (q (q (q (q (q (q (w 0x1e3e23386c28f1b 0x8ca361c1dd0d85 0x82c37e45d98bb2 0xd441eb46fd87de) (w 0xb6016815686a3 0x5e23c8c78b0b25 0x1b32016c175005a 0x4409547938242)) (q (w 0x1062008c17502ee 0x8dc2f7820b0412 0x10041c8412b830e 0xf413f440187ae) (w 0x1e5636682468833 0x461db84310021 0x41a218c28504f5 0x134c13f804b008e))) (q (q (w 0x164a3cbc2850512 0xfbc2c747898f12 0x1e6e023827e8f33 0xdca3cec35707c9) (w 0xbec18c479f86f6 0x134c28087a18982 0x36406a80cd0b0a 0x34427485890192)) (q (w 0x1e9614586a48f47 0xd1e2318635068d 0x19123d3c3b90811 0xde420546458762) (w 0x1c6e38d858a8f53 0x2f421481f10cc9 0x1eae13a82fa8ccb 0x1eb6358837f0dc5)))) (q (q (q (w 0x15923d7c291062d 0xec432e47b18f32 0xc6c17a82a48f67 0x29437f47b58632) (w 0x4c07f833c8f6f 0x604212842300fe 0x7240d2819f0346 0xafa0d2c127038a)) (q (w 0xafe19185e1086e 0xedc07f813b0671 0x114002840f0922 0x49c0ba817b0086) (w 0x1ee601e81788923 0x190c00285f30249 0x5fc0ba40058346 0x67c0d181f50922))) (q (q (w 0x178c22984930bf2 0x36411a83ef08be 0x1ecc3244125824e 0x5d40c381a50b1a) (w 0x178c22984930bae 0x494093845f08c2 0x161c29c85850aee 0x37c04e8500834b)) (q (w 0x7d42fc4491846a 0x124422f81a508a6 0x164422481250a36 0x161429c85870aee) (w 0x1632092c551024e 0xd843b641a58eda 0x5f40c3858d0df6 0x73435645f38b12))))) (q (q (q (q (w 0x117c19c84910692 0x5d422185e3092a 0x16140fa82310be6 0x7dc18f8551024e) (w 0x1e2409283ef0b1e 0x1eb427446438aca 0x1d2c0e681d30872 0xfbc2c786430be6)) (q (w 0x15942c48127024a 0x1fa092c7890aa2 0x19240c0800f0846 0x175c0ba817b0392) (w 0x117c23085e308a6 0x8c41d880b90922 0x67c0d181f5075e 0x154429c8587033a))) (q (q (w 0x163c2c583230b0a 0x4942c8844907de 0x36428d407f8aca 0x17e20cfc2350922) (w 0x117c229855100fe 0x16142248591033e 0x48436686a880ff 0x163c191869d00fe)) (q (w 0x1e242b2858907de 0x91a03fc1250b16 0xf14326419f870a 0xe1619181f68347) (w 0x162c03f83ef0b1e 0x1fe3c48565024a 0xc8c1d786450685 0x1dcc33e85f8824b)))) (q (q (q (w 0x11542fc4423824e 0xc8c366812108ab 0x91c0c384230b16 0xddc1bc837f0b1a) (w 0x163c204840b077e 0x16441f781f103e6 0x81c3c485510b12 0x163a211c56500fe)) (q (w 0x108c1f784af0772 0xfcc2b2807f040e 0xd2c0d2407f8f12 0x5e419d817d0692) (w 0x1bfa007c00f0026 0x4e19187230066 0x10e02280430641 0xe82022c3bf0811))) (q (q (w 0x134c15481a586f2 0x5f40c381850b1a 0x1400781c88677 0x54c2f184530926) (w 0x8cc220845f02aa 0x14e42c385770676 0x17640924005824e 0xefc3ca400f8676)) (q (w 0x1cb428d41258646 0x556169831682a7 0xc6c18c87ab0d81 0x124614b83a28847) (w 0x11042c58121001d 0x163c0ce81f5000a 0x1eda002c33b07de 0x1544093858b0646)))))) (q (q (q (q (q (w 0x3e2b283ef0b1e 0x1619d80050e95 0x140f881f308a9 0x16442248231001e) (w 0x1fc2b2833b0aa2 0x30c11840058f12 0x1ac41bf82f30632 0xfbc2c78589000a)) (q (w 0x1603f85650f12 0x3e0f081e50869 0x1fe0b2816f06e5 0xe841d183890dbd) (w 0x786150829c8187 0x6560cb81950869 0x10d20cbc16d0815 0x1a043c441f18c6e))) (q (q (w 0x162435b864c853b 0x52c2ff82a18f12 0x65c3c48379086a 0x6920cbc78906f2) (w 0x1e241bc81970542 0xc941b74197853a 0x65e3c48379032e 0xa7619181a90d91)) (q (w 0x1b1a150c1670815 0x15940cb879906f2 0x119c38441978f12 0x1b243cb8395095a) (w 0x61c00281a90782 0xddc2ea84048353 0x8dc23186350ee6 0xe260c38789040e)))) (q (q (q (w 0x5d419b8129034d 0x8dc23881f30dfa 0x119c21084930256 0x12b425181d904ba) (w 0xefc3b984a7048e 0x102c204837706fe 0x162421a8389026e 0x61c1f7858f0352)) (q (w 0xd2c2b285870a72 0x162c37285850f12 0x65c2c687890b22 0xe441bb86c68253) (w 0x492095c4630c6a 0x81c205840906fe 0xd0c1a4812b046e 0x61c2c48435025e))) (q (q (w 0x496002829d0646 0x4941c082a10b4d 0x65c09487990b1a 0x1e62092c7890aca) (w 0x1ac2094c5650e0e 0x1ab41a4839106ee 0x4be1c086b08257 0xfbc2c7812b001e)) (q (w 0x118c31a858d000a 0x61c2b28207046e 0x1e2409281290b1a 0x15943d387988253) (w 0x4963c481250252 0x4a628d822f0009 0x496092858501b2 0xc5c14c878509a5))))) (q (q (q (q (w 0x65e07786128257 0x8340ee850109d2 0x69e2c482370472 0x6a61bc85d50cb9) (w 0xa141d883d5062d 0xd2c1bb8395080a 0x162c0d4858d0ee6 0x4c092833b0b22)) (q (w 0x175c2b283ef0b1e 0x1e24231863508c2 0x4c19d81a68027 0x1e2409285650b22) (w 0x3c17984388027 0xee4358817106fe 0xbcc095400f8b12 0x146c2c4800f0daa))) (q (q (w 0x4942138005045e 0xc5a007c0130f12 0xe6c17982470df2 0x8e410381cd0cd6) (w 0x49419d8589046e 0x4c007845f0f12 0x4e1798318801f 0x4a2079c0f30f69)) (q (w 0x8d2007c00f0f46 0xfdc30b412583aa 0x4ae26187708253 0x30606084a902f5) (w 0x2fa0b8c0410c59 0x8ec16541a78b86 0xcde0c782388353 0xcee325871f09c5)))) (q (q (q (w 0xb0c396807509c1 0xf061f584f68713 0xf5627b83eb09e5 0x19da15fc357057d) (w 0x1b9c1b743f78016 0x76410a810a8883 0x61c2f7823703b6 0x11c625e842a88ab)) (q (w 0x1b21a3c3470bdd 0x8642da42c18582 0xddc23844a78a12 0xb540ea849e8953) (w 0x12be1ab83e8893f 0x36411c86190ee1 0x4a61ff8128897b 0x129e11a85ef094d))) (q (q (w 0x133a034c0690125 0xfac2b844c38eb6 0xae0f1802a8bb3 0x78e06f80e5098d) (w 0x17ce0f483bd07cd 0x17e60ea82d507b5 0x10d2212c4250301 0x8943b1421b8436)) (q (w 0x50c04c4617844e 0x5760ae83748c33 0x15ca0b2c16507ed 0x190e2b6856f0dea) (w 0x14ea067c0cf0179 0x16e229dc76307da 0x19de1f7864987da 0x176633b85d90ae9))))))) (q (q (q (q (q (q (w 0x18560a883770c29 0x19de06c80e309c1 0x1c8a33ec2dd0ae5 0x19f427243dd87ba) (w 0x16ec185850c8cfb 0x152e246854a8d6f 0x10e415c83670605 0xa1430846c18d5a)) (q (w 0x15cc1f685ba8dbf 0x1b9e12982d08dcb 0x2e00580090201 0xdd2080c1890e25) (w 0x177c0bb46f58206 0x1be61f585928bbf 0xe22160c1c10581 0x88c30b43898386))) (q (q (w 0x18be31786308c2f 0xf221aac32906a9 0x3b43d043c98232 0x18c606a878281db) (w 0x1762061c11b0185 0x5ac1fb46fb8152 0x13641f784ce82d7 0x1bf61f784e4899f)) (q (w 0x5142b2470789e6 0xc6417a86d68e13 0x6a60d4857685eb 0x1b5e2b282d50acd) (w 0x13be2c582db09dd 0x16ea389c3eb0b69 0x19cc18c471f87d6 0x1de428b429f853e)))) (q (q (q (w 0x1d8c1f781b68e97 0x1d6e3c08566836f 0x15ba3b1c03d0505 0x15ca3b9c5b107de) (w 0x1b5a3bcc5b707de 0x1d6c3bc82d50f32 0x1e0e36b85728f03 0x13ea3c2c0d70d11)) (q (w 0x1c2c1ca478983ba 0x37c06c84f88e17 0x1e5e06c84688f2b 0x9ea0edc1db066d) (w 0xbc20843378c9a 0x1e6614d879a8823 0xc923cdc0d90a41 0x1c14186ff04ae))) (q (q (w 0x1eae05784088f43 0xe723d6c2bd0129 0x1112197c32f0662 0x9fa222c5ef030e) (w 0xe240a9404f809e 0xe2606e84c482a7 0xb8430f82b104b5 0x36c07084c684b7)) (q (w 0xe261c484de8f67 0xc6237ac1070de9 0x95c14147b581d6 0xcb4198836e8f77) (w 0x2640dd806c865b 0x9d41b741bb812a 0xe263d983888f7b 0x139627280db09fd))))) (q (q (q (q (w 0xb4600e801905a1 0x131e06a80cd098d 0x19fa3d9c0d109bd 0x3343d9467f87c6) (w 0x1efe0af83728f67 0x1472128c2510955 0x12ae3ca8503019a 0xeda30ec61d0179)) (q (w 0xcec11c41d983b2 0x138406d84f88f2b 0x5442ef47b38f66 0x1f0e18f86fe8f83) (w 0x156a29bc1d50a6d 0xb22d4c5a9024e 0x37426447c58e92 0x49c29b47c789f2))) (q (q (w 0x142406f85988f93 0x154c06c85148f97 0x152e378854a8f9b 0x1f1a2e1c5c30efd) (w 0x54c28a44c7898e 0x1fc1d041538e5a 0x1884165407f86fa 0x1cb63c384d28c43)) (q (w 0x1abc25781bd0799 0x4e609c8174879b 0x1cf2357c42f017d 0x5bc34b473d870e) (w 0x1bcc31d416f8d76 0x4f609e83548f0f 0x142a008c1390021 0x149c06f8139813a)))) (q (q (q (w 0x16405b435581b2 0x1f1e13a837280b3 0xd542cd85a101e5 0x37409c85268f9f) (w 0x4e63e784d901aa 0xc6418d82b90549 0x4e427980e109b2 0x168406483550b36)) (q (w 0xcac22880fc8273 0xd5610c877e8657 0x9ea228c2dd0621 0x1702132c26904ca) (w 0x41429445c18312 0x1c6608a87188f9f 0x193412386bb0d49 0x3c418c46bb8526))) (q (q (w 0x1f4e07383188fa3 0x195a3eac2bb0cb9 0xd8c19786f107ee 0x1cd41d043f78bfe) (w 0xfde375837907ee 0x68a149c2930939 0xe5c14941a38666 0xfdc30f81a3051a)) (q (w 0x1c4068861a8347 0x146c39680be851b 0x3c116851a8527 0x21430343338f46) (w 0x28c0074397804e 0xf7c0de81ec87ef 0x86e10f821a83db 0xf6c11c838f0629)))))) (q (q (q (q (q (w 0x109c2eb845f0902 0x6e423e421f8852 0xf7e1fb8500871f 0xa3223ec2570205) (w 0x8b4002428d830e 0x71408480fc8c0f 0x117c2f18453005a 0x1cc2084c1870bde)) (q (w 0x10fc2278109074e 0x7240a880770086 0x117c2f1845302ea 0xccc2bb85390bde) (w 0x10e0c38127066a 0x16fc14782bd002d 0x173c13f82830dc6 0x13a402184490b12))) (q (q (w 0x49c19a81ef051a 0x146c396803d0aa2 0x184a03bc0050c0e 0x8b4396410981d6) (w 0xccc05f851a851b 0x5e4223841f045a 0x15440938005030e 0xa4a03bc077087f)) (q (w 0x107e0bc8447083e 0x2fc01e85cf0bf9 0xd5422f84270646 0xfcc3c583f70a02) (w 0x1dc2c5838d0666 0x11121c6c6070a36 0xabc22482470f26 0xccc19183850d3a)))) (q (q (q (w 0x164c03b858b0b12 0xaec0fd840887ef 0x91c126827a888f 0x174a223c447051e) (w 0xccc274815303a6 0x111a227c51b0aa2 0x1dc2c585890d9e 0xe36002838d0b26)) (q (w 0x111e14182570c09 0xa4a302c2890625 0xd5422f8293884e 0x28c28046578666) (w 0x141fb86570dd7 0xfde303838d0e5a 0x10d41af82bb0d3d 0xe4c1bb865f080a))) (q (q (w 0x1b5417d8317050a 0x141fb87910dd2 0x113c03b858b0b12 0xe3439686af095a) (w 0xccc0c386070a36 0xb7c14983d280ef 0x9cc130823f08f6 0x18141c98395056a)) (q (w 0x1dc2c287850512 0x113c24584ad011a 0xe34269872d0d5e 0x161c303851b030e) (w 0x10fa03bc3330aee 0x140f785510086 0x17ba021c077039a 0x111a046c333034e))))) (q (q (q (q (w 0x734054808d007a 0x146c021858b00ee 0xf5a021c0050c0e 0x125c25983390f1a) (w 0x104a03bc45708a6 0xf14148408d8362 0x18120d8c3170812 0x4ec1a9423f8c12)) (q (w 0x11242ed86948277 0xbd2130c3d10666 0xd242ee427381de 0xde41b9429382fa) (w 0xe7215ac0430b1a 0x1632149c3a10526 0x193216fc0430f52 0xd6c2ff82f58faa))) (q (q (w 0xb7a1a9c3250b12 0xd4c0028435043a 0xad40ac80430b1a 0x8641ef42b5800a) (w 0x1e421a9c333046e 0x180c3c842b5856a 0xad615a80430b1a 0xccc201864d0525)) (q (w 0x1ab2149c3b10b12 0x16340e6844906c6 0x1dda1afc2b50086 0x10c2c6838d8442) (w 0x18cc0cf439d800a 0x18a40a382b9073e 0x1db20cfc3630d5a 0x1afc17d43a1828e)))) (q (q (q (w 0x1b404b809301ee 0x18c4227806f055e 0x6540a484d30e5a 0x16241d0876d02fa) (w 0x146c15a80430b1a 0x10d41af8223045a 0xb7c1ce8005043a 0x5261df829281ef)) (q (w 0xd241ad87c90b15 0x67c2c8814901ee 0x10d41af823508c2 0xe7416f8207043a) (w 0x16342c485510666 0x3de00282b50086 0xc7c0a4c4370d51 0x49c22f84930672))) (q (q (w 0xd94224858b046a 0x1544199836306b6 0x10c2c682b50b12 0x10ec226419f8692) (w 0xce403380fd01fe 0xa4e09381c50392 0x124c22983a70e36 0xd64191814885bf)) (q (w 0x10d40b387608293 0xa4c19c81af063e 0x16240a4858b024e 0x124c2298349074e) (w 0x7bc199869508be 0x52610d85010b26 0x13a437181f90f3d 0x73422481d307ce))))))))) (q (q (q (q (q (q (q (q (w 0x16242a8819f0292 0x10c2c680f7056a 0xa4a0a4c207000a 0x106c24a83d7076a) (w 0x1d742c2419f8bae 0xf9c27482d305fa 0x1544199844903a6 0x14020fcc0f70b26)) (q (w 0xd6c2c8821b04c2 0x1634002858b0c56 0xd2407b85930086 0x118210dc1490762) (w 0xccc2248235033e 0xad41d381ef0aa2 0x164400280f70b26 0x86c103834906bf))) (q (q (w 0x86c1b181f08437 0x5240df80430b1a 0xed416f845e8293 0x154419982610d2a) (w 0x3dc2c982b503de 0x6fe1ef8349000a 0x3dc2c9826107bd 0xc8c3b041f18692)) (q (w 0xe9c230819f0b16 0x67c34a83de833f 0x6fc10081ab086a 0x154419981f10762) (w 0x3dc2c982b503de 0x141a480430b1a 0xa4a0cfc4490b22 0x84c1fc80770ba2)))) (q (q (q (w 0x1124093835f042e 0x67c09b835b0b16 0x154429c85870b22 0x164c15a83a703de) (w 0x14021858d01ee 0x60411c40778692 0x3f424d844b08ce 0x7240e280670526)) (q (w 0xc7c3b54067824e 0x8d40ac876108be 0xccc0d78213086a 0x8e421280fe81fb) (w 0x114c24b845f0672 0x161c07e806708ae 0x49c0f783330a72 0x140fc86ea80cf))) (q (q (w 0xc7c19c84990c12 0x19c0e681270062 0xd2403b83630c56 0xad41d380f70b26) (w 0x142a880430b1a 0x30c13b81728063 0x10d4123815906fa 0xc42c483bd0776)) (q (w 0xd8c0a48005056a 0x10c03b858d06c2 0x5d40a883728063 0xc7c19c849b0842) (w 0x10843e240c38e76 0x19c24d81d1039e 0x14e42c3831f0672 0x5843b0812703de))))) (q (q (q (q (w 0x49c061843502ca 0xe9c2c485510c56 0x1407b8593056a 0xe640a5817d0692) (w 0x1dc021858d0062 0x19e19180208063 0x1de01882b50b16 0x49c0bc803d0e55)) (q (w 0xd4c22f85e300ee 0x154408a81190332 0x16340be80f70b26 0x1cb420f40c38086) (w 0x5f40938333045a 0xd0a07ec58d032a 0x162c03b8323027e 0x189a03bc031056a))) (q (q (w 0x30c07e40ff851a 0x154403b80050086 0x30e3b284d280ef 0xccc02a818501fd) (w 0xc4c1ff80c3024e 0xccc24583a3050a 0x10c2c680f70b26 0x154403b8031000a)) (q (w 0x10c3b2858c80ab 0x5e2061c0770062 0x30c2698185051a 0x10842a88127000a) (w 0x12442c2405580aa 0xc4021858d00aa 0x454033405580ee 0xc8c131877480cf)))) (q (q (q (w 0xe7c13a85890bc2 0xdf41cf40c38746 0x1dc01880430b1a 0xc8c12586a081fb) (w 0x9d400280c301fa 0x162c03383a3073e 0x3dc018807700aa 0x16021858d056a)) (q (w 0xc62af86550ab1 0x762021c3ef0a99 0x8dc11a818b031e 0x19e173825a80ab) (w 0x15ca03bc5c50469 0xe1c31740c383aa 0x61c0ba40f78226 0x3fe38281a281fb))) (q (q (w 0x11aa08cc37b0d75 0x8b405280c70f42 0x8dc0f985e6826f 0x163a0a4c4670842) (w 0x8240854159896e 0xcfc2ff86488217 0x15c437f827b064a 0x5620b0c7990536)) (q (w 0x1a8c2e6415980fa 0xdcc0b082f504fe 0x17641bc81370b42 0x5960d3823682c3) (w 0x1041448471017d 0x1a6c00e810c82e7 0x1bfa0c0c27b04fe 0x70c118418b8ca6)))))) (q (q (q (q (q (w 0x2fc0f985c2831f 0x12820cac1870bbe 0x47c05083770b8e 0x1e8413f8107050a) (w 0x4e40c38195007a 0x16c409b874b0ae2 0x149a0b0c18b02c2 0xa404b4137826e)) (q (w 0x6940a585fe833f 0x15ac1cd82468347 0x69e0b083ef0a8e 0x1c1c03780270129) (w 0x1d6c06c85430d1e 0xc6434587b10f02 0x2bc3a582b9055a 0x100c306809d0166))) (q (q (w 0xfbc0d3877b0c2e 0xdfc3df402782c2 0x89c01380af848e 0x5841f7856b034e) (w 0x2ce37787be804f 0x19f4361860b0969 0x1dfa0d3c7790e0e 0x21c04b41ab8de6)) (q (w 0x1a8a0d7c2d30f02 0xbe4037819f04d2 0x6fe14286a2833f 0x183401481af033e) (w 0x2743a5830f01b2 0x67e07786828053 0xfbc0cf80290eb5 0xf2c0e081bd02c2)))) (q (q (q (w 0x16fa014c0270486 0x87c05f819f807a 0x34c33e877903ba 0x15bc04e874b0e0e) (w 0x2cc0b083ef06f2 0x1b9a069c029004e 0x190c2b2806f05a6 0x175c34880bd07b2)) (q (w 0x8e422f8461084e 0x324267819303ba 0x34c3ad868301e2 0x2743a580290e0e) (w 0xde42b780270ef2 0x2cc1d8816107de 0x183417182d08053 0x90c12082b30b7e))) (q (q (w 0xfbc013856b0052 0x904128402982c2 0x90c2b5860d0566 0x34e0b083ef004e) (w 0x69c1d982710619 0x158c2b4867d0976 0x8d423085d707de 0x1c1c068877903ba)) (q (w 0xc5c0c98750834f 0x1a0c07882e7099e 0x118c31a81a70eb6 0x17c43bc81dd046a) (w 0x1c1c068825d015a 0xfcc10386170566 0x15bc1bb80270486 0x5841f780b306f2))))) (q (q (q (q (w 0xa420480d30052 0x9c04e874a804f 0xa60e9875e804f 0x162056c0410bbd) (w 0x18841a6405980b6 0x34428e405b80fa 0x4a059c67709d6 0x16d2009c4c101e2)) (q (w 0x1e6c2ca40d3830e 0x15b41f685ae834f 0x4f612f813c835f 0xb5c0dec0750591) (w 0xa4438a86b28383 0x7c6003841083b3 0x16642de862d0a39 0x806054846a83f3))) (q (q (w 0x1a3a0b5c33102d5 0x1012039c07301a2 0x34401442098756 0x84e197836a8053) (w 0x5ca09dc3290275 0x13413f41738312 0xba403342178532 0x1040c2816480cf)) (q (w 0xadc032832a82cb 0x193c04881c70366 0x105c16d807503ae 0x11cc259847908b6) (w 0x24616a848280cb 0x1bc2039c2db00e5 0x14520d9c221043a 0x5fc09d421b83aa)))) (q (q (q (w 0x1d143a684b68277 0x16fc388827e82ff 0x14742288528843b 0x86e10d85288443) (w 0x16ca061c0c30a99 0x8fa118c55b03aa 0x8dc250846507f6 0x1f041b942358326)) (q (w 0x13fc10c8574847f 0xabc148420f841e 0xdca128c27b0497 0x5ac1ba425b8952) (w 0x8bc193416b86de 0x45c08d81b684bb 0x9c114425f823a 0x102c32f803302ce))) (q (q (w 0x9862ec837f06e6 0x9e2ec80a1004d 0xae41328261048d 0xf1c36d826384be) (w 0xe0411442698bb2 0x1764123849d0cd6 0x9a4013826104be 0x17641b881b684e3)) (q (w 0x6dc1c082a1064a 0x1764138835d06ce 0xe04150427184d2 0xdcc2ec8269036e) (w 0x176413481b70702 0xd1c1428180836f 0x139213bc5d9030e 0xa36013813907de))))))) (q (q (q (q (q (q (w 0x1c040e682770ee5 0x7ac14680270226 0x98c13883e9036e 0x1b1433a840a8227) (w 0x9a40898379093a 0x176412f8261004e 0x6de39485608227 0xe3c1b4829d0709)) (q (w 0x37426a41eb822a 0x10e20f1c1e30a06 0x46c29d426384da 0x1d4a08bc11d022e) (w 0x1054162411b81b2 0xf408ec48108e6 0x2aa134c699062a 0xa1413c803b006e))) (q (q (w 0x1d4c05c811b04d2 0xa1435240378706 0x46e12486788077 0x17ea134c02503c5) (w 0x13fc287850903ea 0x37c1d28667024e 0xf840f381e3036e 0x3241348093039a)) (q (w 0x11cc22d8481062a 0xec08d82c508f2 0x294036810f0102 0xb4c01b8133013a) (w 0x1d4c178800f05ee 0x44c1ee81af05fa 0x1a9201bc1170dc6 0xee003815f0e46)))) (q (q (q (w 0x44c01d869b0219 0x9d417683728077 0xbc401b853b0076 0xf9201bc1170dc6) (w 0x45408b864d06d2 0x9d408986c7077a 0x1a6c088403b83d2 0x1b8c01b803b0d46)) (q (w 0xde08b82ff05ee 0xa2c35282ed0e45 0x99415c82470606 0x91c1ee87a48077) (w 0x99415c803b0606 0x44c08b80370586 0xee158800e806f 0x9ea01bc113006e))) (q (q (w 0x143a036c26704d6 0xe2a040c4ff07da 0xc8c2f083570dc2 0x6241bb823e821f) (w 0x14409980d702e6 0x1d4c3ac86f50986 0x94419b828f007a 0x35e08b827b0506)) (q (w 0x8741b783ab0cfd 0x45c37a824f003a 0xdc15881f101ae 0x14ea01bc113055e) (w 0x1fc35181810222 0x45c0f880370c9a 0xde08982af0562 0x1c8c087865308f9))))) (q (q (q (q (w 0xde08980370646 0x3a601280e90129 0x11e4270878f0a39 0x2cc0a982c70d1e) (w 0x7340f28229013a 0x4543d38207025e 0x3c17986e305a6 0x1ac41bf868b05c6)) (q (w 0xdc30f81130772 0x1b8c17182f30d82 0xdfc1dc861f0d16 0x43e08980370d62) (w 0x6e41c7826303d5 0x187c1bc810f0a96 0xdc09786b10f4e 0xb5401d40378226))) (q (q (w 0x43e11187b28077 0x44e26082990639 0x45629080cd0a09 0x1a2a018c15b0061) (w 0x35426641178772 0x5ce08b854a8237 0x62626b80d50d5d 0x13820d7c1870725)) (q (w 0x16720f2c52905b6 0x37c27a84db01e6 0x79e2d280db01ba 0x4620f4c2fb0f69) (w 0xabc3264119848a 0xf8c0dc854a83d7 0x6e63d38439022e 0x7c626f80df09d5)))) (q (q (q (w 0x1c12114c0db0a05 0x994123423f8e1e 0x68c0cc42638572 0x8ac01b41a3834a) (w 0x6e609781b8834b 0x99614c82970cd9 0x9a61b7861506e9 0x91a08dc11b0a29)) (q (w 0x1aba135c2b9054e 0x149c26c826d8082 0x25615c809484e3 0xb120c4c1890a49) (w 0x1c342cb427785aa 0x8d213cc58b0b5a 0x8bc05942358512 0x69c147827c8513))) (q (q (w 0x9f6042873f045e 0x162034c1df00d1 0x5b402f828f00d6 0xc0201cc6f70072) (w 0xac011806b049e 0xe4004812d072e 0x8bc25581a700d2 0x974025802504fa)) (q (w 0x2604281a50192 0x177c011c1f302c9 0xe615e80948057 0x136c2b980230a51) (w 0x135401585668047 0x8bc28f402b8a3a 0x8ac15785d880b3 0x1a8c19682f50c9a)))))) (q (q (q (q (q (w 0x21631b87be80d3 0xa2204ac1870e15 0xabc05740098012 0x8c2ef40af800e) (w 0xf4028866d0a52 0xec05785bf052a 0x8e0048069034a 0x18d40af8747035d)) (q (w 0x1c0118315090a 0x82201dc2850012 0xabc123869d06fe 0x144336802a815f) (w 0x2bc2df8295007a 0xf402881888057 0x122c05785bf052a 0xac011803b062a))) (q (q (w 0x8e0348009050a 0x18dc1c085d50819 0x1282011c24b0046 0xc6410383770192) (w 0xae40c98409080a 0xa6414884cf0576 0x9c02c402b850a 0x132c2f740238046)) (q (w 0x1a8a01dc1dd05b6 0x35a011c22b0046 0x12c00e82510c72 0x1e35185d9000e) (w 0x54411780ad0265 0x130c00483730326 0x1d6414781d9043a 0x1c14182570d46)))) (q (q (q (w 0x1a411585d90562 0x8ac2ec82af0046 0x40c003c32d0046 0x2408383748013) (w 0x1e043374007800e 0x3c124802b035e 0x12dc14183770ee6 0xbc08f828505ea)) (q (w 0x97c32983250d36 0x1c11580370bb2 0xbc39186dc8013 0x2400382b10066) (w 0x260648318800f 0x334237401d85d6 0xd0c0a686708047 0x9bc0a7836c8057))) (q (q (w 0x122c23386ca80b3 0x13ac2e5859c80d3 0x3c408940ad8aa6 0x32c0eb8488815f) (w 0x11c235407180e2 0x94c37380870506 0x16dc16982d50b1e 0x1a8c34d846a808f)) (q (w 0x11943048315050a 0xb740ee80e30bde 0x44e351846a81af 0x16e41bc85410cb9) (w 0x101c2dc412d8252 0x12ec1d8820707f2 0x35c2d8812d0906 0x13cc07181dd05ba))))) (q (q (q (q (w 0x4b614d811281af 0x4b2099c22b02c1 0x35c2db80370152 0x149c065850a825b) (w 0x109c0a6c0a70146 0x4b42d886bd08be 0x16dc01b81330aba 0x35e27980e301ae)) (q (w 0x6643ce8719095d 0xd5c0b785ff0c7e 0xb743c3412d8d2e 0xda099c0e303ba) (w 0x109c09985b7029a 0x38c0e9863b08be 0x49c12985aa8267 0xf40e081790b1e))) (q (q (w 0xa1413d827f0492 0x117c2f184730266 0x1c2ae81d30c76 0x13640c284f301c6) (w 0x49c3dc40d781ae 0x16ac0d2855d04fe 0x117c2f18185025a 0x552096c4d90c76)) (q (w 0x4ce06b859b052e 0xdf424881810331 0x4cc1ed85130692 0x11842eb812d0b6e) (w 0x13cc26c80e10c76 0x4b606b859b052e 0x4ce0e980070ab9 0x4da096c4f3025a)))) (q (q (q (w 0xddc1b981510b82 0x118c2f18635035e 0x16c4099863b08be 0x13cc26c80e1025a) (w 0x149c0278112825b 0x9fc2ae803d0052 0x4b41428185000e 0x44a027c4d909e6)) (q (w 0x13c15481138f32 0x149a096c0d70b36 0x157410b803d0052 0x61c14c800704fe) (w 0x35c2cd812d0b62 0x1b52014c04f09e6 0x19a4027c2fb05d6 0x59206bc0290b42))) (q (q (w 0x3bc293850b0432 0x3cc18c84d901d6 0xa402781390b72 0x1dec14840eb8b42) (w 0xa1425681af06ee 0x3cc3da831704e2 0x4e406b85b101d6 0x13e2d08029009e)) (q (w 0x33a00fc01f0505 0x11c01e821f02b2 0x16dc192819503aa 0xa42b880370316) (w 0x157402781390b36 0x73425e4047800e 0x16ac00b858f024e 0x80412b8255057a)))))))) (q (q (q (q (q (q (q (w 0x173c1418263048e 0x13c2cd85a10b7e 0x1c2ae81870052 0x12c1004017808e) (w 0x9a00bc047002e 0x5e00b850b0146 0xa6c00b81130b61 0xbd200bc0170b62)) (q (w 0xffc0b240478b42 0x16e4136848b0626 0x13c09c859b008e 0x11e142801709b2) (w 0x47c23580870dcd 0x6bc16983770566 0x122c25683250d12 0x16c431c826d04d2))) (q (q (w 0x4e42cd8285008e 0x1040c28029009e 0x14a014c01709b2 0x2e413f86a30d36) (w 0xf2200bc029002e 0x4da014c1a30e7a 0xb6c0de4017802e 0x13e145827a808f)) (q (w 0x13b414882cd04f5 0xac400b405385c2 0x13b415682a2810f 0xac438340cf80a6) (w 0xc5a075c22d01af 0x12b2089c0530532 0x47e0c9839304da 0xa1408f82230cc5)))) (q (q (q (w 0xc5c18c84c501ea 0x3ac27081130012 0x14c06784f101ae 0x14c15883d480a7) (w 0x1b44342830480a7 0x1d9c00b40cf86f2 0x3ae0fb801681af 0x13ac33b809d03e1)) (q (w 0x16641a580ac8227 0x2b62ce81ad0b2e 0x135403e804103f1 0x9fa08fc553035a) (w 0x454079412d852e 0x45625587b3098e 0x12ac3d982fd0631 0x34426241338192))) (q (q (w 0x35427041378992 0x5a070c13701c2 0xebc00b41378b4e 0x53619180168273) (w 0x5a0a7c3b9002d 0xeec00b4155855e 0x57e1d3832482b3 0x5a0b0c6b1002d)) (q (w 0x72c00b41658962 0x6061d386d482df 0x5a0c4c3a70e1d 0xe9c1e44193879e) (w 0x68e3b780168333 0x5a0d2c6c9002d 0xe9c21141a78da6 0x70615f8016837b))))) (q (q (q (q (w 0x17620e5c723002d 0xe9c37d41d7874e 0x7761d3874a83b3 0xf320efc537002d) (w 0x1da400b41f1874e 0x7de1d6801683e7 0x5a0fcc3a704c1 0x5cc00b412f825e)) (q (w 0x45e08b801682e7 0x5a013c3a7004d 0x11400b41eb83d6 0x8061358016808b) (w 0x5a014c3a70051 0xe9c11f41b98372 0x5e2f980168413 0x149428e85eb0725))) (q (q (w 0xe4c09e8390842f 0x8661f58560827b 0x87610c85570dd9 0xb940a8837f06e5) (w 0x84410a87950022 0x156c3bf81870bde 0x119c21085610412 0x1554188848b07d6)) (q (w 0x13f416985570a5a 0x1c2a008c335043a 0xc52108c34f050e 0x115423286090862) (w 0x9640c38211087a 0x2a4104852f0ab6 0x155c2a7852d0aaa 0xc1c2b0855f05a6)))) (q (q (q (w 0x13f4008830b0612 0x4627e80df043a 0x19cc1f586cf0ac1 0x462ab80110aa6) (w 0xfac2ad81890ac1 0x8742af82d30f12 0x14c06d80110ab2 0x13f42ab867305d6)) (q (w 0x1e24382855a80a7 0xb4c2ab82e509c6 0x91422041898abe 0xfac2b081890482) (w 0x57c029855301be 0x155c10e80110ab2 0x98a008c04309fa 0x4600885570302))) (q (q (w 0x9a029c0f30999 0x6aa008c0110146 0x13f431280df041a 0x10c187809d010e) (w 0x156c116854d006e 0x36c27e4189850a 0x37402985528357 0x1f32029c55701be)) (q (w 0x1c92104c55701e6 0x6242a940498092 0x155c03581e101e6 0x1cbc0a3809280d7) (w 0x26c11282270106 0x12402e806b016e 0x2d41e180e88093 0xd404187250162)))))) (q (q (q (q (q (w 0x7b2024c5570092 0x3a40498409028e 0x1c9405880b50106 0x124031805f006a) (w 0x943924035809a 0xd60648209006a 0xd601a805309f9 0x27401a81ab09c5)) (q (w 0x14e06885148093 0xd601a84e30092 0x1334393809d0236 0x29c0db4035806a) (w 0x36c07984e28093 0x37c2a980dd099a 0x1f32035c55709fa 0xd42ab80ed0092))) (q (q (w 0x7840cd408380d6 0x46a02ec05d00be 0xd604180350092 0x138c029809d00d5) (w 0x1cc28a4035806a 0x14271855f013a 0x28c02180868093 0xdc2ab81970092)) (q (w 0x14e17583188093 0x3da024c0a30091 0x4dc1c3840b02da 0x4bc1c3840b02ce) (w 0x1ae1c6803680bf 0xdca039c15f0c05 0x17c035819902ce 0x79c286405f870e)))) (q (q (q (w 0x13fc06f856680d7 0x44c07182288107 0x165c06f85068127 0x2d605285328137) (w 0x3ca05bc3f9093d 0x1e5c29e40db865a 0x38e196861281bb 0x1c0458019003d)) (q (w 0x1bd40178282803f 0x7c16782830032 0xcb40aa8290803f 0x7e062801e8117) (w 0x92416782cb0009 0xcb412340c580de 0x3ce19682e481db 0x19ca07bc32d0521))) (q (q (w 0xcb41794113865a 0x4be19682e28237 0x1b620a3c32d0e09 0xcb43714167865a) (w 0x626196848c82db 0x6f20cbc32d0549 0xcb40e04199865a 0x6ae196829e8337)) (q (w 0x9ca0dec32d066d 0xcb408441c1865a 0x6c619681b08213 0xbd20f0c32d051d) (w 0xcb407f41e7865a 0x7b6196844081ff 0x7a2005c32d0015 0xcb40b941e9865a))))) (q (q (q (q (w 0x4e196801282e7 0x7aa08cc32d0231 0xcb405741eb865a 0x8061968200815f) (w 0x98a104c32d0f5d 0xcb402e4211865a 0x15dc03e81a880bb 0x7e00f86e6842b)) (q (w 0x81c3d4421d825e 0x10dc100421f824a 0xae40de4201829a 0xfb430185828447) (w 0x88a112c3ef029a 0x1172111c01f04a6 0x2a42c181e70d46 0x89e112856307d6))) (q (q (w 0x4840b286cd01d9 0x75435a8771033a 0x5340cd84370b02 0x6a423c845b044e) (w 0x70c111857700fa 0x89e11685188337 0x1c0c0a3419b8336 0x66c2b14147803e)) (q (w 0xfbc2b1419b844a 0xe7c322865c844b 0x160c0ba837902fa 0xdc1f681f50b02) (w 0x10428c417d8ac6 0x9fc14d84d1014e 0x1f41134041807a 0xdd40af80870aee)))) (q (q (q (w 0x724020817b02a2 0x12cc22d81c502fa 0xcf424d84210926 0x15f4093823b047a) (w 0x1040bd417d8336 0x49c19e849b0842 0x66c2be823d0476 0x66e0ea85808083)) (q (w 0xfac1b0815901d9 0x5b42c183e907ce 0x74c2c084e701fe 0x5443cf81cd03aa) (w 0x66c01b817d0082 0x7dc204404182fa 0x8f411d865082fb 0x72405d82268337))) (q (q (w 0x1042bf818702f2 0x36c27340bb83aa 0x36406884d10af2 0x4c2bc41f581aa) (w 0x4cc06a80d909a2 0x84400f40138a32 0x125c0cd857d0d9e 0x117c239821508c6)) (q (w 0x15fc0c381f50472 0x75411381338082 0x7c10a41f78b02 0x124c0cd857d08e6) (w 0xfac0fb8582844f 0x4bc367858283ef 0x11cc113821507d6 0x180403680ec844f))))))) (q (q (q (q (q (q (w 0x1b61f585830d9e 0x60402d819f01d9 0x139c335806d0aee 0x8dc35e81cd040e) (w 0xfac2c181f50266 0x1042bf81870476 0x8b428c822708be 0x8140e5405b83ee)) (q (w 0x58c38e406d80b6 0x8e411b81cf03a2 0x119c21085e70026 0x1b42be819b0936) (w 0x429a857b045a 0x1042bf818703de 0x116c05d85ee8027 0x1aac24d84670842))) (q (q (w 0x15fc11e823b024e 0xd42036c1d50082 0x7cc1db8349036a 0x14d42bd81210246) (w 0x18a091c0410afe 0x7cc010813f0286 0xa1402b834909a2 0xf431a83930722)) (q (w 0x70c05d817908ae 0x534020857f030e 0x15f409b83770192 0x60c04640bb80da) (w 0x178c20d84a3038a 0x10cc09180bb0886 0x58c09b815706ee 0x429a857b02a2)))) (q (q (q (w 0x15fc0c381ef0006 0x1b42be81d50082 0x139c0a086188003 0xb4c04781f30042) (w 0xec41eb83d90692 0x714037819d0272 0x3240a681c30392 0x160a001c41b0bae)) (q (w 0x10041eb83770cb2 0x4840f983490722 0x178c2eb84a30006 0x1be020857f0886) (w 0x2640e3808f09cd 0xb4c09c80c5033a 0x11d41eb83db0762 0x5340e185d70836))) (q (q (w 0x18c268408d8192 0x12941ca828500ae 0xd2402c814b011a 0x35c0f986710056) (w 0x5d40bb8121007a 0x15fc0c3800100de 0x15f40a681d50082 0x6064858100da)) (q (w 0xac1a480590119 0xc09080d703e6 0x61c000823308c2 0x5340ea80410afe) (w 0x62c0806d0afa 0x160c09b81fd02f9 0xec41fa83770272 0x1042bf83d70722))))) (q (q (q (q (w 0xdd2001c14d0b02 0x48407e802b82a2 0x18d4001834903e6 0x118423185e30bae) (w 0x534000823908be 0x16040ea806d0afa 0x1042bf81870026 0x4c406b400180b6)) (q (w 0x4e00082248007 0x15f4020c14d0315 0x125c00080130336 0x4c043405788ee) (w 0x1d408484e680b3 0x15c02c85770352 0x6000803680b3 0x15da02dc23b04ed))) (q (q (w 0x42c0805b010e 0x1642bc801300ae 0x1660a6817e8003 0x4c02b80870429) (w 0x44a000c0010a32 0x1c2a74013809e 0x8040b740018002 0x15e169801e809f)) (q (w 0x16e2fe87bd0d45 0xfac307805702be 0x95415681bc80c7 0x57403183eb0c1e) (w 0x15e02b815f03ae 0x193a031c22b03ad 0x1b621483a90bae 0xb4415685bf01d9)))) (q (q (q (w 0x1be1f581d90c1e 0x14ac065806d00e1 0xfac05180a70a1e 0x4bc1e0871f03ae) (w 0x158402b806f01e6 0x183a02bc3eb00c6 0xfac3e380a90d46 0x75a02bc05703ae)) (q (w 0x57a02bc057040a 0x18e01e818b096e 0x1b637a803d0c81 0x18e03680a900c5) (w 0xc82036c0ef01c5 0x4207406f8002 0x1f431086a68003 0x23608f851c80e3))) (q (q (w 0x194c36e815f010d 0x28408a408f805e 0x2940ee40a7814a 0x23c01981cb0152) (w 0x23c01981ca8177 0x1c612480708067 0x1405d80a70506 0x23c0178007096e)) (q (w 0x1c05480330086 0x14aa019c6f5005f 0xca047c59f01b2 0x1bc40b540a78d46) (w 0x860a680208153 0x64a05dc7ad0375 0x78a062c1070bea 0xbac3da40cb813a)))))) (q (q (q (q (q (w 0x17401b863c81af 0x26405d80390162 0x35c065802501d2 0x224063822f045a) (w 0x7e404340258192 0x96116802501e6 0xe2201cc1ab0635 0x24a02ec025013a)) (q (w 0x32402e8039013a 0x28c2554025804a 0x21c01380250073 0x2bc070405d8956) (w 0x14c01280898f66 0x96012805d0192 0x21c01283ef0169 0x1760f0827e80a7))) (q (q (w 0x24e27f80cd0a2d 0x26623480d50019 0x2be02980890165 0x2c601383ef0105) (w 0x24a00ec01d015d 0x372049c02707de 0x14c08a801d0142 0xe601c801d804a)) (q (w 0x9423487d10045 0x9404c803905d6 0x72011c0390112 0x8b408a8023013e) (w 0x444062401d803a 0x961bf81608047 0xb1a01cc2850a25 0x940b6405388ea)))) (q (q (q (w 0x266095834c8113 0x1540ed820b0215 0x1e0a000c00100de 0x1a6202ac2d3003e) (w 0x94c009406f807a 0xb4c0374013803e 0x1062037c01f096e 0x79c053409f850a)) (q (w 0x2e401380aa8143 0x2d602080af805e 0x1be308828500dd 0x82405582bb0f55) (w 0xc6a055c02f0632 0x22c05340bb832e 0x3e407e853e8117 0x1b439980e0818b))) (q (q (w 0x844055406d8192 0x2ee07880ba8157 0x2063c2670425 0x31c2ff4001807e) (w 0x199403b403f86f2 0x79c01f827a818f 0xf420a403f816a 0x11d4065c1950596)) (q (w 0x3c03e86a70852 0x15cc2d9855f010e 0x8e40da818c819b 0x15bc1f88643024a) (w 0x15a4298854d0186 0x109c22f84290bae 0x11d4065855a81af 0x31a065c0bd0852))))) (q (q (q (q (w 0x2f406b80cb03aa 0x29a065c0af016a 0x2aa06bc70d050a 0x5540f040ab8f4a) (w 0x413f84cd01b3 0x119c21780bf007a 0x2ac2a980d70916 0x1e42a685550a5a)) (q (w 0x3c065807b00fa 0x1c05a80cd010e 0x601f80b9015e 0x31c03e8087001d) (w 0x15d42dd856103aa 0x605780070002 0xfe09480b70905 0x3c2b985670f06))) (q (q (w 0x1ee057808680f3 0xb1c32181c10289 0x83c1fc85d708ea 0x1f435380770852) (w 0x30c03d800f00f2 0x1c00083f30a9a 0x600083ed016a 0x9ec12487c30d55)) (q (w 0xc9c06c80a680ef 0x1b400080b90126 0x600080b9022a 0x8e2036c3c501d9) (w 0x2a03cc1d10322 0x179405e400b8262 0xd04010407b81ae 0x8440f8402186b2)))) (w 0x82049c2230232 0x1f403d4021829a 0x124c06c8076814f 0x1de01780d70902)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16644522015),(1,1040440376916238450),(2,14362787926),(3,183),(4,15101263905),(5,1040430481513177223),(6,79174099320848),(7,14362820694),(8,119309226369078),(9,15503990999),(11,1121515066619011186),(14,1761313),(15,15503917271),(16,1085494517279670386),(17,1135043454801330290),(18,139104932700274),(19,12483534963),(20,9335169526509731971187),(21,1851435),(22,11143175525098584375334),(23,139),(24,7626800098753644282063944331755574),(25,134),(26,12214255649),(27,2039994),(28,72846488039968137544138784),(29,4464621029776047734809),(31,309521583406453126156691890208),(32,15503671410),(33,102266796138550),(34,139102516641906),(35,12618117929805699014681),(36,123707273224246),(39,136905372786802),(41,231453103939606),(42,9150625515231645474874),(43,16913195123),(44,127008022904946),(45,138554573078663),(46,14228267150),(47,16980517037),(48,127004197142558),(49,14429347855),(50,6957173539756478022558477596229657),(51,139103322185943),(52,1589839395790716960),(53,136349911810081),(54,1139547611365736648),(55,1040449717932392479),(56,896264158293786655),(57,139104396034163),(59,3772887225464815869088637049823264),(60,1441214006856851488),(61,4464548962832469975062),(63,16174940333),(64,138550948626460),(65,1008908581581832225),(66,129755057176714),(67,1761394),(68,1139547609486270578),(69,1843314),(70,4868347825001033401583770371022880),(71,1135030262003892257),(72,36574286124867380379582496),(73,1135044011470151795),(74,4169432588351825379360),(76,26296202859673312393682958),(77,1035951070067343393),(79,663567),(80,2072817),(83,4464548962834013487135),(84,12081004712),(86,614090803521236674389132181591),(88,123157785501729),(89,123155906756641),(90,15503671327),(93,123709286490257),(96,1549697656571709014030),(97,1116994974383554617),(98,166042362265635),(103,9335169526510336524440),(105,138554572242993),(107,1585333595798167584),(109,15100747921),(112,86871620321313),(117,1139547610090487922),(118,14228750536),(123,15101231313),(126,166033839439910),(127,139104932995276),(128,4169432588351824986129),(129,11476746374),(130,9335174030106943537182),(131,15234842758),(134,11342528646),(135,9334903784441547784225),(136,12147835014),(138,10604478497),(139,1139547609419292786),(140,136905372647629),(141,136904298930380),(142,194073332482135),(148,4612231005115496464416),(150,16175079566),(154,1040455772025569414),(157,33853797224871843798065186),(158,61146921975065661993044060364001869858),(163,139104396042455),(164,15975344271033375260704),(166,15504007282),(167,139104933027954),(169,963870386419859479),(170,1745010),(172,136905641074802),(173,9150548930945954291766),(175,15436898419),(178,124259109585010),(179,132506252402848),(180,1117015867252736089),(182,136903761952921),(184,1771058585456223633425),(185,9335174016363585175666),(192,14362976371),(196,98968060395688),(197,1851578),(199,12483543095),(204,9335169517710417797235),(209,1139547610761625714),(210,1139534962686836850),(211,1139534963089514610),(214,1035951071812124711),(215,202317723697232),(216,1139547610023657660),(217,1139535512979595432),(219,138550948839478),(220,139104932790386),(223,1106001),(224,132506251927705),(235,16912957555),(236,16912572531),(238,102265185525790),(239,127243907139973097386860582),(240,14228791441),(241,123155772473377),(242,9150296712869919252510),(244,123708749635737),(245,16174948466),(246,139103389253832),(252,13758840947),(260,15101264084),(264,1777868),(267,911196412728069753011326812190),(268,138550679855158),(269,1116992773749678110),(270,136904701567180),(271,11807055750379109539872),(272,871584749322576784880501506073),(280,1117024661197946937),(282,4612194978515621511185),(301,1292626559127650352),(306,15101206577),(310,238046415151121),(316,871584749544235018415329902624),(352,16442949781),(375,3481903),(380,3579064711049474465814),(409,14362001441),(413,136351656902713),(418,127007620407462),(422,10551929453568162258958),(426,1441220607818858525),(522,1163335),(526,4169432579003828797472),(531,3383583),(534,1117015865104793657),(539,16175087821),(546,508937546768842766),(553,3383607),(563,3547457),(564,86870680715294),(566,131950657454192),(569,3383639),(570,3449175),(575,136348703965304),(579,3023201),(583,1441184320109936669),(595,11807051246232075173920),(597,123155906789409),(607,123709018054801),(608,123708816728209),(626,837755302798901281),(631,8486466127797655748697),(637,4464621029226359226400),(648,9335115453075754942620),(649,72846488431799447536992288),(663,100064820248630),(670,123154564431968),(724,1080990366620844071),(738,176473763995670),(740,9150621011627119288416),(745,2066251526631850164238),(747,3449209),(751,216195874005704718),(753,3383599),(755,1360143716006101034),(756,36573843430029008950460454),(758,3023151),(759,175929444204576),(762,12013617286),(763,123708346867854),(764,13872496536165609562167),(769,16980517090),(772,3514721),(773,2892097),(775,138547727220860),(781,2029358041783033077782),(782,2066283055127843823638),(785,3247018808625517027350),(786,9150593984536427307062),(787,270242368471695374),(792,30788406132753),(794,3481969),(797,175925618802705),(800,14429569159),(803,837748149664858128),(805,136349642858551),(809,1851531),(813,16980541501),(816,16980541549),(820,16175079640),(821,139104932765884),(822,16107307057),(829,15101264031),(831,9187577558973267247304),(832,16980517045),(835,1035911480870232088),(838,819734300642762767),(841,26296202859679909463449614),(842,1441220603993653277),(849,1704071),(851,1288077325875019807),(855,238046415151118),(859,9298275991627162722397),(860,1657439569421598768),(862,1441214006856777753),(870,127008761258150),(871,16980222139),(875,8265105217604838694970),(879,15503908945),(882,138555109621880),(890,1130630),(892,138552827338838),(894,102264782872600),(900,9150548933144977547322),(902,12987052816778589241376),(905,138554572169328),(907,127004197232670),(911,138555109081203),(912,1945608371512672288),(923,100065290084406),(924,4169428061658695278614),(928,1085490669525139472),(929,123159328849969),(932,11031603344631304355874),(934,127008760782983),(935,892971),(937,138553499009120),(938,1117019163639873575),(939,16980541645),(945,1622031),(958,139103389049005),(959,175929444237344),(964,4464621029226359029785),(978,126458938441933),(985,86871888822305),(987,15168127135),(989,15503310983),(997,1080987066341130273),(999,9335137963375833579550),(1001,123709554942109)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2568015,get4 s2568015 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2568015 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x62a055c0a1036d 0x1e9410840af82be 0x7419940b7810e 0xd7403683e68173) (w 0x2f60aa820880db 0x31e0c7815f0f6d 0x1de04380770009 0x30c2f781df08c1)) (q (w 0x49c2b9834b0386 0x18d435c82808197 0x191c2f484b90492 0x2e407286d70bf2) (w 0x49c0c380cb003a 0x15bc2b980c30696 0x40e185670ada 0x47406b401d818e))) (q (q (w 0x35c00240cb85aa 0x17bc2328609010e 0x32a066c1d50386 0xbc002846d00a2) (w 0x31c0e180cd010e 0x27c20e4051831e 0x6b42e48187088a 0x7540e180510b32)) (q (w 0x13420a85e880a3 0x26c0f1834b024e 0x1f2a026c1d5013a 0x2e416a804d013a) (w 0x126c2338232809b 0xc7c2818339041a 0x17240c3818b013a 0x1342cb8599035a)))) (q (q (q (w 0x63c0e181d500a2 0x1d8c313404d803a 0x143419e820d0492 0x62c24d809d063e) (w 0x1462d981870292 0x1d54028809d00d5 0x70c00e804d0b5a 0x1c3200ec0a1031e)) (q (w 0x35a01cc2d50072 0x274040404d8c12 0x134232405181be 0x1360ea850f091e) (w 0x21c00286d7007d 0x75c0ea81c30aea 0x1404e804c807f 0x75c01f83ed010e))) (q (q (w 0x1d4c00e818f0386 0x1440c7403f803a 0x743a9803f003a 0x33a00ec01d0dca) (w 0x1f4c07381670382 0x2f405780b6807f 0x139200ec01d015e 0x7e41f7802703d2)) (q (w 0x38426087b2809b 0x2600482fd0236 0xc62028c05b0065 0x7202dc7a50236) (w 0x182c01c401d806e 0x1b7c002406b800a 0x159c02a80d7062a 0x15623286090ae6))))) (q (q (q (q (w 0x14a033c0670cf5 0x19c002870900ea 0x1540fc81e90dfa 0x15bc2f781d708c2) (w 0x2d40ee81c30186 0x20a029c3ef003a 0x1341f78053004e 0x14c00e80b503ba)) (q (w 0x6041088668804f 0x51c00e40538026 0x75c1bc821f00d6 0x70c2b980c30ace) (w 0x144202ac02707de 0x17c1bc803f0d02 0x2d428b8055004e 0x9e1f781d7003a))) (q (q (w 0x13428b403f8162 0xfc013801d016a 0x7600e804107de 0x9e0b6806d07d1) (w 0xdfc20580a50109 0x7601b801c807f 0x7a026c3770279 0x74021405585e2)) (q (w 0x189408084cc8087 0xd2c01a855300ee 0x19e00e80870abe 0xec03381e909c5) (w 0x10c043803f001e 0x15641f6834b0ac2 0xd42ad855f0a2a 0x1c000801d0a9a)))) (q (q (q (w 0x400e80aa8003 0x10c0204001800e 0x601b80070002 0x2007c11901fd) (w 0x28c000401d83de 0xde1168000806b 0x201dc2030001 0x7ec000403f840a)) (q (w 0x10e0ff80008083 0xb2033c6cf0001 0x69c000402d803a 0x1b60d9800080d7) (w 0x19203ac77d0001 0x43c000401d803a 0x7600e80468003 0x156a023c1590cfd))) (q (q (w 0x75404c40318062 0x1de38b852a80cb 0xb60b187490059 0x1f4093802b0181) (w 0xb2c1248283007a 0x1f4353842908ea 0x1be42d7852b0ac2 0x2060af83eb00ae)) (q (w 0x194c1ba86410205 0x19ac09382788107 0x12c02e817b0106 0x19b413282ef0902) (w 0x2fc2ef842b084e 0xa1402181510c06 0xbc1ba81030d46 0xa0c038800480bb)))))) (q (q (q (q (q (w 0x57c02e803d00c6 0xb43bf405d8102 0xb60c3807901fa 0xddc2f385ed0725) (w 0x1a8c1b78151050a 0x11a4292818706ea 0x174291802f0c06 0x177a02ec08102be)) (q (w 0x156c0c3815f0056 0x154c065855e8057 0x78414c80430cd6 0x1a3413f800506ea) (w 0x1cc015803d00c6 0x57c040805d0a2a 0x10e07d80c48057 0xa428980db03c9))) (q (q (w 0x146c01c851d052e 0x11943048379028e 0x4143e7821b043e 0x6ba014c02b00be) (w 0x178c31a81770e9e 0xe60c3845f08c6 0x86c02a8181004d 0x1af431d84e1039a)) (q (w 0xa1402584c90072 0xcc12b86a30506 0x9e01485250056 0xf4014c7bb0065) (w 0x9e015802700ab 0xf641eb82d90275 0x17bc1d481a10b66 0x175c03e86930ba6)))) (q (q (q (w 0xd34213845f0852 0x17e033821c80bb 0xd1415580410361 0x1a8c025801b0422) (w 0x3c01980290302 0x8e2007c02b00be 0x166421687430072 0x94c13d806f050a)) (q (w 0xac0a3801300c6 0x1982009c00f004e 0xb0432d401b8576 0x5410880970efe) (w 0x8c432580350032 0xcc0148181039a 0x117c007833500ba 0x10ac1778043084e))) (q (q (w 0x4c0028027069a 0x28401580550056 0x3dc00d81ae8027 0x35c3518553050a) (w 0x1abc24584ad0066 0x14007855f0a2a 0x4c008802b003e 0x3c050855a801f)) (q (w 0x3e01580550026 0x5440b1804d06e5 0x17bc0bb81d5039e 0x117c2a480d30efe) (w 0x10ac213863505de 0x164c3898335069a 0x183a008c05707d6 0x4401e828304ae))))) (q (q (q (q (w 0xac00783eb03b2 0x167c053871e8023 0x15c0298093000a 0xac007801107d6) (w 0x11fc0df83128023 0x4e017807b0d6e 0x9fc12b829b0019 0x1da006c02f0506)) (q (w 0x864007802b0022 0x12aa007c007001e 0x260048011806a 0xd43d94015801e) (w 0x3c06481990033 0x13dc06d84dc8037 0x3c00d8010803f 0xfac00f808e8023))) (q (q (w 0x35400a8011001e 0x4200ac00f01a2 0xfac295800f0012 0xd5426f4009802a) (w 0x129c0e984f709e2 0x2601b8008801f 0x2ea008c7570235 0x4540708001008a)) (q (w 0x12fc27c40018012 0x132422f82a90d2a 0x61c0c284530a4a 0x56295861b0392) (w 0x240a780110371 0x6e00480868023 0x240dc80250421 0x1b340058134803f)))) (q (q (q (w 0x59403a81ed049a 0x24003814d034a 0x117c23982c68017 0x1ec2d94025800a) (w 0x2b401285ef0a4a 0x960b48153000a 0x17d40c482570005 0x2c035865300ea)) (q (w 0x92001c009029a 0xc003801f0676 0x13bc163400b8036 0xc40e48755024e) (w 0x118422984730bae 0xcec0a985ef08be 0xf42fb401f800a 0x7403284d70492))) (q (q (w 0x13c42d985a90c62 0xcec00f85250ab6 0x140a9800b0022 0xfcc00480070036) (w 0x2ca005c0a10006 0x142000c00b0002 0x24000800b829a 0x44004804e8023)) (q (w 0xd42e2800e8023 0xa1416b82f8801f 0xa6402480f4803b 0x138c00e855300b6) (w 0x54c00286a3001e 0x1c01786f5010e 0x7600880010012 0x145429287390a45))))))) (q (q (q (q (q (w 0x21c0a9801d09c2 0x460088009000e 0x1a8c088810d0151 0x2401781eb00fe) (w 0x162008c011003b 0x8a00fc009000e 0x534005800d0e9a 0x54c318802f0012)) (q (w 0x4419d8001003e 0x360048061000e 0x1d5423a82db058d 0x7e1a680990852) (w 0x4b412481690c45 0x8e00380050506 0xf404c801f0d0d 0x1419d800f0046))) (q (q (w 0x4b42ad400f800e 0x1ec3c487370aa6 0x15642af815b099a 0x18c4002800f09c6) (w 0x3400080070676 0x1c008801b02a6 0x18240948220801f 0x72428e845905ba)) (q (w 0x562958529002a 0x49c00a808702a5 0x3c27085150a46 0x1c008833b001a) (w 0xdc00c80010012 0x1d5403d81ac8003 0x109c2408012801b 0xec0b2400f806a)))) (q (q (q (w 0x24001800a8023 0x10dc01080ec8007 0xc004814d0022 0xe040d14003800e) (w 0x5c08b817300da 0x3ac04480010012 0x11a005c0010012 0xfc12d40118486)) (q (w 0x121c10b40138d4e 0x8d41ff83fd0626 0x234009852b0992 0x1400881e10cda) (w 0x1a8c14280030036 0x2c028802f020e 0xfc1b940138012 0x6000816d04ea))) (q (q (w 0x16a426b807d02e1 0x6c00280130a4a 0x400881e10cda 0xbc08386a30006) (w 0x4e004800b00a2 0x8d413683ff0e41 0x133428a85610ab6 0x440f08013011a)) (q (w 0x41c35182850002 0x6c0028051005e 0x7400180090016 0x73c0164001800e) (w 0x109c30e82ef08be 0x168c2a285b30856 0x2e03e807b0d4e 0x34005842d0c39))))) (q (q (q (w 0x2e00d800500fa 0x149429482d509f5 0x3610d851d0a46 0x14bc1a581bf0129) (w 0x157c312855b0ab2 0x14006800b0aa6 0x4001802f0036 0xc4403480908007)) (q (w 0x3c353400b8252 0x1d04351400d80fa 0x34216853d0c62 0x14050802f00fa) (w 0xb54005400d8036 0x86c28e85290a56 0x6c00280a1001a 0x1332005c0010006))) (q (w 0x1a8c245829b04da 0x154c2af852f01ae 0x6c002800b0a2a 0x1c0008003005e) (w 0x4004808a8003 0x401a81148003 0x6e 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h32 h59 h61 h95 h96 h97 h103 h109 h110 h117
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u101 := (R u117 (R u109 (R u103 Z1892 103) 109) 117)
  have u39 := (R u103 Z1958 103)
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u105 := (R (R (R (R u109 (R Z2323 u101 101) 109) u110 110) u111 111) u125 125)
  have u77 := (R (R (R (R u109 (R Z2326 u101 101) 109) u110 110) u111 111) u125 125)
  have u73 := (R u105 (R u77 (R u65 Z450 65) 77) 105)
  have u13 := (R u77 Z618 77)
  have u41 := (R u105 Z2064 105)
  have good : Claims4 f s2568015 := ⟨⟨⟨⟨⟨(R u1 Z14 1),(R u95 Z1484 95),Z3195,(R u1 Z14 1)⟩,⟨Z543,(R (R (R u103 Z2009 103) u111 111) u119 119),Z3758,Z543⟩,⟨(R u82 (R u65 Z859 65) 82),Z2270,Z3950,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u32 (R u23 Z1187 23) 32),(R u117 Z2788 117),Z4099,(R u32 (R u23 Z1187 23) 32)⟩⟩,⟨⟨(R u65 Z130 65),Z1535,Z3339,(R u65 Z130 65)⟩,⟨(R u109 (R u77 Z653 77) 109),Z2053,Z3823,(R u109 (R u77 Z653 77) 109)⟩,⟨Z917,(R Z2513 u53 53),Z3974,Z917⟩,⟨Z1239,(R (R Z2909 u119 119) u128 128),Z4148,Z1239⟩⟩,⟨⟨(R u23 Z308 23),(R u98 Z1735 98),Z3536,(R u23 Z308 23)⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z2163 98),Z3872,(R (R Z749 u31 31) u47 47)⟩,⟨(R u82 Z998 82),(R (R Z2641 u119 119) u123 123),Z4010,(R u82 Z998 82)⟩,⟨(R u82 Z1334 82),Z2998,(R u82 Z1334 82),(R u82 Z1334 82)⟩⟩,⟨⟨Z402,(R u34 Z1813 34),Z3616,Z402⟩,⟨(R u32 Z794 32),Z2250,Z3919,(R u32 Z794 32)⟩,⟨Z1076,Z2690,Z4049,Z1076⟩,⟨Z1424,Z3117,Z1424,Z1424⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u32 Z1501 32),(R (R (R Z3226 u110 110) u125 125) u128 128),(R u65 Z26 65)⟩,⟨Z556,Z2031,Z3763,Z556⟩,⟨(R u18 Z894 18),Z2344,Z3957,(R u18 Z894 18)⟩,⟨(R u23 Z1192 23),Z2795,Z4117,(R u23 Z1192 23)⟩⟩,⟨⟨Z176,(R Z1547 u96 96),Z3463,Z176⟩,⟨(R u109 (R u77 Z664 77) 109),Z2057,Z3830,(R u109 (R u77 Z664 77) 109)⟩,⟨(R u23 Z936 23),(R u34 (R u18 Z2557 18) 34),Z3979,(R u23 Z936 23)⟩,⟨Z1265,(R u61 Z2919 61),Z4154,Z1265⟩⟩,⟨⟨Z331,Z1746,Z3543,Z331⟩,⟨Z777,(R (R Z2195 u47 47) u59 59),Z3897,Z777⟩,⟨(R u82 Z1008 82),Z2647,Z4015,(R u82 Z1008 82)⟩,⟨(R (R Z1366 u31 31) u59 59),Z3013,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨Z497,(R u98 Z1836 98),Z3620,Z497⟩,⟨Z808,Z2255,Z3929,Z808⟩,⟨(R u82 Z1108 82),Z2696,Z4057,(R u82 Z1108 82)⟩,⟨Z1436,(R (R Z3122 u123 123) u128 128),Z1436,Z1436⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u32 Z1512 32),Z3318,(R u1 Z100 1)⟩,⟨Z588,(R u103 Z2042 103),Z3774,Z588⟩,⟨(R u82 Z903 82),(R (R Z2458 u47 47) u64 64),Z3961,(R u82 Z903 82)⟩,⟨(R u32 Z1200 32),(R (R Z2881 u55 55) u64 64),Z4122,(R u32 Z1200 32)⟩⟩,⟨⟨(R u65 Z232 65),(R (R u95 (R Z1600 u87 87) 95) u96 96),Z3488,(R u65 Z232 65)⟩,⟨(R u77 Z702 77),(R u109 (R u105 Z2102 105) 109),Z3854,(R u77 Z702 77)⟩,⟨Z953,(R u98 (R u82 Z2586 82) 98),Z3985,Z953⟩,⟨(R u18 Z1293 18),Z2965,Z4162,(R u18 Z1293 18)⟩⟩,⟨⟨(R u103 Z344 103),Z1781,Z3561,(R u103 Z344 103)⟩,⟨(R u32 Z783 32),(R (R Z2221 u111 111) u123 123),Z3904,(R u32 Z783 32)⟩,⟨Z1023,Z2665,Z4039,Z1023⟩,⟨(R u32 Z1399 32),Z3071,(R u32 Z1399 32),(R u32 Z1399 32)⟩⟩,⟨⟨Z518,(R u34 Z1916 34),Z3651,Z518⟩,⟨Z818,Z2259,Z3936,Z818⟩,⟨(R u82 Z1120 82),(R (R (R u117 Z2748 117) u119 119) u125 125),Z4062,(R u82 Z1120 82)⟩,⟨(R u61 Z1454 61),(R u61 (R (R Z3149 u45 45) u53 53) 61),(R u61 Z1454 61),(R u61 Z1454 61)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u32 Z1516 32),Z3328,(R u65 Z125 65)⟩,⟨Z616,(R u103 Z2046 103),Z3791,Z616⟩,⟨(R u82 Z910 82),(R (R (R Z2484 u110 110) u111 111) u128 128),Z3967,(R u82 Z910 82)⟩,⟨(R (R Z1229 u87 87) u96 96),Z2898,Z4137,(R (R Z1229 u87 87) u96 96)⟩⟩,⟨⟨Z287,(R (R u32 (R Z1631 u31 31) 32) u64 64),Z3496,Z287⟩,⟨Z724,(R u105 (R u98 Z2145 98) 105),Z3862,Z724⟩,⟨(R u18 Z972 18),(R (R Z2616 u55 55) u59 59),Z3995,(R u18 Z972 18)⟩,⟨(R u82 Z1325 82),Z2992,Z4166,(R u82 Z1325 82)⟩⟩,⟨⟨Z395,Z1792,Z3578,Z395⟩,⟨(R u32 Z787 32),Z2231,Z3915,(R u32 Z787 32)⟩,⟨(R u117 Z1058 117),Z2679,Z4044,(R u117 Z1058 117)⟩,⟨(R u32 Z1407 32),(R (R Z3094 u59 59) u64 64),(R u32 Z1407 32),(R u32 Z1407 32)⟩⟩,⟨⟨Z525,(R (R Z1955 u101 101) u110 110),Z3724,Z525⟩,⟨(R u18 (R u1 Z833 1) 18),Z2266,Z3940,(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R (R u23 Z1154 23) u31 31) u55 55),(R u117 Z2781 117),Z4085,(R (R (R u23 Z1154 23) u31 31) u55 55)⟩,⟨(R u95 Z1475 95),(R u61 Z3184 61),(R u95 Z1475 95),(R u95 Z1475 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u95 (R u77 Z1485 77) 95),Z3221,(R u1 Z16 1)⟩,⟨Z544,(R (R (R u103 (R Z2010 u101 101) 103) u111 111) u119 119),Z3760,Z544⟩,⟨(R u82 (R u65 Z862 65) 82),Z2271,Z3952,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u23 Z1189 23),(R u117 Z2789 117),Z4101,(R u23 Z1189 23)⟩⟩,⟨⟨Z139,Z1536,Z3422,Z139⟩,⟨(R u109 (R u77 Z654 77) 109),Z2054,Z3826,(R u109 (R u77 Z654 77) 109)⟩,⟨(R u23 Z922 23),(R u117 Z2525 117),Z3975,(R u23 Z922 23)⟩,⟨Z1247,(R (R Z2910 u119 119) u128 128),Z4149,Z1247⟩⟩,⟨⟨(R u23 Z314 23),(R u98 Z1736 98),Z3539,(R u23 Z314 23)⟩,⟨(R u95 (R u77 Z753 77) 95),Z2170,Z3881,(R u95 (R u77 Z753 77) 95)⟩,⟨(R u82 Z999 82),(R (R Z2642 u119 119) u123 123),Z4012,(R u82 Z999 82)⟩,⟨Z1341,Z3001,Z1341,Z1341⟩⟩,⟨⟨Z404,(R u98 Z1826 98),Z3617,Z404⟩,⟨(R u32 Z796 32),Z2252,Z3923,(R u32 Z796 32)⟩,⟨(R u18 Z1081 18),Z2691,Z4051,(R u18 Z1081 18)⟩,⟨Z1428,(R (R Z3118 u123 123) u128 128),Z1428,Z1428⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u32 Z1502 32),(R (R (R Z3227 u110 110) u125 125) u128 128),(R u65 Z29 65)⟩,⟨(R Z564 u73 73),(R u103 Z2039 103),Z3764,(R Z564 u73 73)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2345,Z3958,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u32 Z1196 32),Z2805,Z4118,(R u32 Z1196 32)⟩⟩,⟨⟨Z184,(R u127 (R u95 Z1592 95) 127),Z3464,Z184⟩,⟨(R u77 (R Z665 u73 73) 77),Z2063,Z3831,(R u77 (R Z665 u73 73) 77)⟩,⟨Z941,(R u34 (R u18 Z2561 18) 34),Z3980,Z941⟩,⟨Z1268,(R u105 Z2946 105),Z4155,Z1268⟩⟩,⟨⟨(R u103 Z333 103),(R Z1768 u39 39),Z3553,(R u103 Z333 103)⟩,⟨Z778,(R (R (R Z2196 u41 41) u47 47) u59 59),Z3899,Z778⟩,⟨(R u82 Z1009 82),Z2652,Z4016,(R u82 Z1009 82)⟩,⟨(R u95 Z1372 95),Z3015,(R u95 Z1372 95),(R u95 Z1372 95)⟩⟩,⟨⟨Z498,(R u98 Z1837 98),Z3635,Z498⟩,⟨Z810,Z2256,Z3931,Z810⟩,⟨(R u82 Z1109 82),Z2697,Z4058,(R u82 Z1109 82)⟩,⟨Z1440,(R u63 (R u61 Z3125 61) 63),Z1440,Z1440⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u32 Z1513 32),Z3324,(R u1 Z103 1)⟩,⟨Z612,(R u103 Z2043 103),Z3784,Z612⟩,⟨(R u82 Z906 82),(R (R Z2459 u47 47) u64 64),Z3962,(R u82 Z906 82)⟩,⟨(R u32 Z1202 32),(R (R Z2883 u55 55) u64 64),Z4123,(R u32 Z1202 32)⟩⟩,⟨⟨(R u77 (R u65 Z237 65) 77),(R (R u32 (R Z1628 u31 31) 32) u64 64),Z3489,(R u77 (R u65 Z237 65) 77)⟩,⟨(R u77 Z703 77),(R u105 (R (R Z2114 u73 73) u97 97) 105),Z3858,(R u77 Z703 77)⟩,⟨Z963,(R u98 (R u82 Z2587 82) 98),Z3986,Z963⟩,⟨(R u18 Z1297 18),Z2968,Z4163,(R u18 Z1297 18)⟩⟩,⟨⟨(R Z347 u87 87),(R u103 Z1789 103),Z3572,(R Z347 u87 87)⟩,⟨Z784,Z2223,Z3907,Z784⟩,⟨(R u23 Z1025 23),Z2670,Z4041,(R u23 Z1025 23)⟩,⟨(R u32 Z1400 32),Z3091,(R u32 Z1400 32),(R u32 Z1400 32)⟩⟩,⟨⟨Z519,(R u34 Z1922 34),Z3716,Z519⟩,⟨Z821,Z2261,Z3937,Z821⟩,⟨Z1126,(R (R (R u117 (R Z2750 u101 101) 117) u119 119) u125 125),Z4063,Z1126⟩,⟨(R u61 Z1456 61),Z3177,(R u61 Z1456 61),(R u61 Z1456 61)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1532,Z3333,(R u65 Z126 65)⟩,⟨(R u77 Z646 77),(R u103 Z2047 103),Z3792,(R u77 Z646 77)⟩,⟨(R u82 Z912 82),(R (R (R Z2485 u110 110) u111 111) u128 128),Z3970,(R u82 Z912 82)⟩,⟨(R (R Z1230 u87 87) u96 96),Z2901,Z4138,(R (R Z1230 u87 87) u96 96)⟩⟩,⟨⟨Z293,(R u34 (R u1 Z1663 1) 34),Z3498,Z293⟩,⟨Z729,(R u105 (R u98 Z2151 98) 105),Z3864,Z729⟩,⟨(R u18 Z983 18),(R (R Z2619 u55 55) u59 59),Z3996,(R u18 Z983 18)⟩,⟨(R u82 Z1328 82),Z2994,Z4167,(R u82 Z1328 82)⟩⟩,⟨⟨Z399,(R Z1796 u97 97),Z3579,Z399⟩,⟨(R u32 Z789 32),Z2233,Z3916,(R u32 Z789 32)⟩,⟨(R u117 Z1059 117),Z2680,Z4046,(R u117 Z1059 117)⟩,⟨(R u32 Z1412 32),(R (R Z3096 u59 59) u64 64),(R u32 Z1412 32),(R u32 Z1412 32)⟩⟩,⟨⟨Z530,(R (R (R u103 (R Z2005 u101 101) 103) u111 111) u119 119),Z3729,Z530⟩,⟨(R u18 (R u1 Z836 1) 18),Z2267,Z3942,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),(R u117 Z2782 117),Z4087,(R (R (R u23 Z1155 23) u31 31) u55 55)⟩,⟨(R u95 (R u77 Z1476 77) 95),(R u61 Z3185 61),(R u95 (R u77 Z1476 77) 95),(R u95 (R u77 Z1476 77) 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u95 (R u77 Z1487 77) 95),(R (R (R Z3224 u110 110) u125 125) u128 128),(R (R u1 Z18 1) u2 2)⟩,⟨Z546,Z2011,Z3761,Z546⟩,⟨(R u82 (R u65 Z864 65) 82),Z2273,Z3954,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u32 (R u23 Z1190 23) 32),Z2793,Z4115,(R u32 (R u23 Z1190 23) 32)⟩⟩,⟨⟨Z172,Z1545,Z3439,Z172⟩,⟨(R u109 (R u77 Z659 77) 109),Z2055,Z3828,(R u109 (R u77 Z659 77) 109)⟩,⟨Z926,(R Z2538 u97 97),Z3977,Z926⟩,⟨Z1248,(R Z2911 u128 128),Z4150,Z1248⟩⟩,⟨⟨(R u23 Z317 23),(R u98 Z1739 98),Z3540,(R u23 Z317 23)⟩,⟨(R u95 (R u77 Z762 77) 95),(R (R (R Z2191 u41 41) u47 47) u59 59),Z3895,(R u95 (R u77 Z762 77) 95)⟩,⟨(R u82 Z1000 82),(R (R Z2645 u119 119) u123 123),Z4013,(R u82 Z1000 82)⟩,⟨(R (R Z1363 u31 31) u59 59),Z3003,(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z414 1),(R u98 Z1827 98),Z3618,(R u1 Z414 1)⟩,⟨(R u32 Z797 32),Z2253,Z3924,(R u32 Z797 32)⟩,⟨(R u82 Z1103 82),Z2692,Z4054,(R u82 Z1103 82)⟩,⟨Z1429,(R (R Z3119 u123 123) u128 128),Z1429,Z1429⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97),(R u32 Z1503 32),(R (R Z3228 u110 110) u125 125),(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97)⟩,⟨Z565,(R u103 Z2040 103),Z3765,Z565⟩,⟨(R u82 Z901 82),(R Z2354 u45 45),Z3959,(R u82 Z901 82)⟩,⟨(R u32 Z1197 32),Z2859,Z4120,(R u32 Z1197 32)⟩⟩,⟨⟨(R u1 Z206 1),(R u127 (R u95 Z1595 95) 127),Z3465,(R u1 Z206 1)⟩,⟨Z671,(R u109 (R u105 Z2091 105) 109),Z3832,Z671⟩,⟨Z951,(R u98 (R u82 Z2577 82) 98),Z3983,Z951⟩,⟨(R Z1282 u73 73),(R u105 Z2948 105),Z4156,(R Z1282 u73 73)⟩⟩,⟨⟨(R u103 Z335 103),(R u103 Z1778 103),Z3559,(R u103 Z335 103)⟩,⟨(R u32 Z780 32),(R u105 Z2198 105),Z3901,(R u32 Z780 32)⟩,⟨(R u82 Z1011 82),Z2656,Z4034,(R u82 Z1011 82)⟩,⟨Z1394,Z3016,Z1394,Z1394⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u98 Z1839 98),Z3637,(R (R Z510 u66 66) u73 73)⟩,⟨Z814,Z2257,Z3933,Z814⟩,⟨(R u82 Z1113 82),Z2699,Z4059,(R u82 Z1113 82)⟩,⟨(R Z1442 u96 96),(R u63 (R u61 Z3128 61) 63),(R Z1442 u96 96),(R Z1442 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u32 Z1514 32),Z3325,(R u65 Z115 65)⟩,⟨Z613,(R u103 Z2044 103),Z3787,Z613⟩,⟨(R u82 Z907 82),(R (R Z2460 u47 47) u64 64),Z3964,(R u82 Z907 82)⟩,⟨Z1224,(R (R Z2884 u55 55) u64 64),Z4134,Z1224⟩⟩,⟨⟨Z275,(R (R u32 (R Z1629 u31 31) 32) u64 64),Z3493,Z275⟩,⟨(R u77 Z705 77),(R u34 Z2128 34),Z3860,(R u77 Z705 77)⟩,⟨(R Z964 u87 87),Z2594,Z3989,(R Z964 u87 87)⟩,⟨(R u18 Z1306 18),Z2978,Z4164,(R u18 Z1306 18)⟩⟩,⟨⟨Z353,(R u103 Z1790 103),Z3575,Z353⟩,⟨(R u32 Z785 32),Z2229,Z3909,(R u32 Z785 32)⟩,⟨(R u23 Z1037 23),Z2671,Z4042,(R u23 Z1037 23)⟩,⟨(R u32 Z1401 32),(R (R Z3092 u59 59) u64 64),(R u32 Z1401 32),(R u32 Z1401 32)⟩⟩,⟨⟨Z522,(R u98 Z1943 98),Z3719,Z522⟩,⟨(R Z824 u96 96),Z2262,Z3938,(R Z824 u96 96)⟩,⟨(R (R (R u23 Z1151 23) u31 31) u55 55),(R (R (R u117 (R Z2752 u101 101) 117) u119 119) u125 125),Z4064,(R (R (R u23 Z1151 23) u31 31) u55 55)⟩,⟨(R u61 Z1465 61),(R u61 Z3182 61),(R u61 Z1465 61),(R u61 Z1465 61)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1533,Z3335,(R u65 Z127 65)⟩,⟨(R u109 (R u77 Z648 77) 109),Z2051,Z3794,(R u109 (R u77 Z648 77) 109)⟩,⟨(R u82 Z914 82),(R (R Z2486 u111 111) u128 128),Z3972,(R u82 Z914 82)⟩,⟨Z1235,(R (R Z2906 u119 119) u128 128),Z4139,Z1235⟩⟩,⟨⟨Z300,(R u34 (R u1 Z1669 1) 34),Z3517,Z300⟩,⟨(R (R (R Z747 u13 13) u31 31) u47 47),(R u105 (R u98 Z2152 98) 105),Z3866,(R (R (R Z747 u13 13) u31 31) u47 47)⟩,⟨(R u18 Z985 18),(R (R Z2620 u55 55) u59 59),Z4000,(R u18 Z985 18)⟩,⟨(R u82 Z1329 82),Z2995,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨Z400,Z1799,Z3613,Z400⟩,⟨(R u32 Z791 32),Z2242,Z3917,(R u32 Z791 32)⟩,⟨(R u117 Z1069 117),Z2681,Z4047,(R u117 Z1069 117)⟩,⟨(R u32 Z1413 32),Z3111,(R u32 Z1413 32),(R u32 Z1413 32)⟩⟩,⟨⟨Z531,(R (R u103 (R Z2006 u101 101) 103) u111 111),Z3745,Z531⟩,⟨(R u18 (R u1 Z838 1) 18),Z2268,Z3944,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1182,(R u117 Z2783 117),Z4091,Z1182⟩,⟨Z1478,(R u61 Z3186 61),Z1478,Z1478⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1500,(R (R Z3225 u125 125) u128 128),(R u65 Z24 65)⟩,⟨Z547,Z2028,Z3762,Z547⟩,⟨(R u82 (R u65 Z866 65) 82),Z2342,Z3955,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u32 (R u23 Z1191 23) 32),Z2794,Z4116,(R u32 (R u23 Z1191 23) 32)⟩⟩,⟨⟨Z175,Z1546,Z3460,Z175⟩,⟨(R u109 (R u77 Z660 77) 109),Z2056,Z3829,(R u109 (R u77 Z660 77) 109)⟩,⟨(R u23 Z935 23),(R u34 (R u18 Z2551 18) 34),Z3978,(R u23 Z935 23)⟩,⟨Z1260,Z2912,Z4152,Z1260⟩⟩,⟨⟨(R u103 Z330 103),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3542,(R u103 Z330 103)⟩,⟨(R u95 (R u77 Z764 77) 95),(R (R (R Z2193 u41 41) u47 47) u59 59),Z3896,(R u95 (R u77 Z764 77) 95)⟩,⟨(R u82 Z1007 82),(R (R Z2646 u119 119) u123 123),Z4014,(R u82 Z1007 82)⟩,⟨(R (R Z1364 u31 31) u59 59),Z3004,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z420 1),(R u98 Z1828 98),Z3619,(R u1 Z420 1)⟩,⟨Z807,Z2254,Z3926,Z807⟩,⟨(R u82 Z1107 82),Z2693,Z4056,(R u82 Z1107 82)⟩,⟨Z1430,(R (R Z3120 u123 123) u128 128),Z1430,Z1430⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u32 Z1504 32),Z3317,(R u1 Z99 1)⟩,⟨Z572,(R u103 Z2041 103),Z3771,Z572⟩,⟨(R u82 Z902 82),Z2435,Z3960,(R u82 Z902 82)⟩,⟨(R u32 Z1199 32),Z2878,Z4121,(R u32 Z1199 32)⟩⟩,⟨⟨(R u77 (R u65 Z231 65) 77),(R u127 (R u95 Z1598 95) 127),Z3467,(R u77 (R u65 Z231 65) 77)⟩,⟨(R u77 Z700 77),(R u109 (R u105 Z2096 105) 109),Z3849,(R u77 Z700 77)⟩,⟨Z952,(R u98 (R u82 Z2583 82) 98),Z3984,Z952⟩,⟨Z1288,(R (R Z2960 u123 123) u125 125),Z4157,Z1288⟩⟩,⟨⟨(R u103 Z341 103),(R u103 Z1779 103),Z3560,(R u103 Z341 103)⟩,⟨Z781,(R u105 Z2211 105),Z3902,Z781⟩,⟨(R u82 Z1012 82),Z2664,Z4036,(R u82 Z1012 82)⟩,⟨(R u32 Z1395 32),Z3017,(R u32 Z1395 32),(R u32 Z1395 32)⟩⟩,⟨⟨Z512,(R u98 Z1841 98),Z3639,Z512⟩,⟨Z816,Z2258,Z3934,Z816⟩,⟨(R u82 Z1115 82),(R (R (R u117 (R Z2747 u101 101) 117) u119 119) u125 125),Z4061,(R u82 Z1115 82)⟩,⟨Z1447,(R u63 (R u61 Z3137 61) 63),Z1447,Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u32 Z1515 32),Z3327,(R u65 Z118 65)⟩,⟨Z615,(R u103 Z2045 103),Z3789,Z615⟩,⟨(R u82 Z909 82),(R (R (R Z2482 u110 110) u111 111) u128 128),Z3965,(R u82 Z909 82)⟩,⟨Z1227,Z2897,Z4135,Z1227⟩⟩,⟨⟨Z283,(R (R u32 (R Z1630 u31 31) 32) u64 64),Z3495,Z283⟩,⟨(R Z723 u110 110),(R u34 Z2137 34),Z3861,(R Z723 u110 110)⟩,⟨Z970,(R (R Z2615 u55 55) u59 59),Z3991,Z970⟩,⟨(R u82 Z1316 82),Z2990,Z4165,(R u82 Z1316 82)⟩⟩,⟨⟨Z362,(R u103 Z1791 103),Z3577,Z362⟩,⟨Z786,Z2230,Z3914,Z786⟩,⟨(R Z1048 u53 53),Z2678,Z4043,(R Z1048 u53 53)⟩,⟨Z1404,(R (R Z3093 u59 59) u64 64),Z1404,Z1404⟩⟩,⟨⟨Z524,(R u98 Z1944 98),Z3721,Z524⟩,⟨(R Z827 u96 96),Z2265,Z3939,(R Z827 u96 96)⟩,⟨(R (R (R u23 Z1153 23) u31 31) u55 55),Z2753,Z4081,(R (R (R u23 Z1153 23) u31 31) u55 55)⟩,⟨(R u95 Z1474 95),(R u61 Z3183 61),(R u95 Z1474 95),(R u95 Z1474 95)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1534,Z3337,(R u65 Z129 65)⟩,⟨(R u77 Z652 77),Z2052,Z3800,(R u77 Z652 77)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2488,Z3973,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1236,(R (R Z2907 u119 119) u128 128),Z4140,Z1236⟩⟩,⟨⟨Z302,(R u34 (R Z1729 u2 2) 34),Z3524,Z302⟩,⟨(R (R (R Z748 u13 13) u31 31) u47 47),(R u98 Z2157 98),Z3868,(R (R (R Z748 u13 13) u31 31) u47 47)⟩,⟨(R u82 Z997 82),Z2623,Z4009,(R u82 Z997 82)⟩,⟨(R u82 Z1332 82),Z2997,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨Z401,(R u34 Z1811 34),Z3614,Z401⟩,⟨(R u32 Z793 32),Z2247,Z3918,(R u32 Z793 32)⟩,⟨(R Z1070 u87 87),Z2682,Z4048,(R Z1070 u87 87)⟩,⟨Z1423,Z3113,Z1423,Z1423⟩⟩,⟨⟨Z534,(R (R (R u103 (R Z2008 u101 101) 103) u111 111) u119 119),Z3756,Z534⟩,⟨(R u18 (R u1 Z840 1) 18),Z2269,Z3945,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u32 (R u23 Z1184 23) 32),(R u117 Z2787 117),Z4095,(R u32 (R u23 Z1184 23) 32)⟩,⟨(R u77 Z1481 77),(R u61 Z3187 61),(R u77 Z1481 77),(R u77 Z1481 77)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
