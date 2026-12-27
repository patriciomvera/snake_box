import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2574520 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 131954281152576) (lf 155655) (lf 155655)) (lf 792729753094504590) (lf 114912858300615) (lf 16712114409)) (node (lf 113811198713999) (lf 12685058227) (lf 14832836821) (lf 3473695)) (node (lf 50031738724379) (lf 102816351084699) (lf 139103053766869) (lf 3408215)) (node (lf 100617059377319) (lf 1745097) (lf 138554573168844) (lf 119856431841296))) (node (node (node (lf 10134610055) (lf 133055537627226) (lf 10134610055) (lf 10134610055)) (lf 106114751783085) (lf 62128917192777) (lf 139104664527037)) (node (lf 5570453523) (lf 12416639155) (lf 6510288921) (lf 3457327)) (node (lf 981886983818403986) (lf 68723839311901) (lf 15101305041) (lf 3514795)) (node (lf 12416524455) (lf 1646665) (lf 132506990739664) (lf 1245208))) (node (node (node (lf 1812062219) (lf 2031736) (lf 1812062219) (lf 1812062219)) (lf 7084346957107568115856) (lf 132506252353737) (lf 8658034753)) (node (lf 1237015) (lf 35737953443865) (lf 1794139) (lf 3326265)) (node (lf 1288063580033433614) (lf 139101174472861) (lf 128108608413863) (lf 3391859)) (node (lf 95669055742090) (lf 8560262142083443769480) (lf 2007157) (lf 138548935098396))) (node (node (lf 1171471) (lf 133603213615283) (lf 133605361344659) (lf 3514795)) (node (lf 83573018345606) (lf 136902151184537) (lf 1810525) (lf 3260741)) (node (lf 368681) (lf 1581121) (lf 136905372803273) (lf 3391869)) (node (lf 12684992653) (lf 14027432139) (lf 1135041812513849524) (lf 138550679928886)))) (node (node (node (node (lf 1204363) (lf 119860592590926) (lf 1204363) (lf 1204363)) (lf 96218677297294) (lf 936862535504150670) (lf 16712016057)) (node (lf 927820697673220230) (lf 12416622741) (lf 16443416725) (lf 3195173)) (node (lf 6107127819) (lf 103366643761306) (lf 139103322218701) (lf 3539287)) (node (lf 100617059360903) (lf 56630151028807) (lf 62129722695729) (lf 131951059927056))) (node (node (node (lf 13355901063) (lf 1835104) (lf 13355901063) (lf 13355901063)) (lf 97318524493969) (lf 101553901283135817486237712) (lf 139104597409980)) (node (lf 10403111059) (lf 12282290327) (lf 66526963769417) (lf 3162419)) (node (lf 10478164980977407000588) (lf 106115557187757) (lf 23757471843) (lf 3342691)) (node (lf 15637815465) (lf 5973352521) (lf 1085497268139327664) (lf 138548666662936))) (node (node (node (lf 5033385995) (lf 138554572243056) (lf 5033385995) (lf 5033385995)) (lf 8855301943827363070096) (lf 8855378520966094717072) (lf 3162371)) (node (lf 204823) (lf 94300641436780481642561560) (lf 1558296054712647706) (lf 3506491)) (node (lf 12953297041) (lf 9298010295745849426076) (lf 66528037642343) (lf 3342709)) (node (lf 3288703019) (lf 1486237360156401674) (lf 13724936101522781667380) (lf 123156980039726))) (node (node (lf 5301739535) (lf 837769598330101906) (lf 1744981) (lf 3178773)) (node (lf 1253401) (lf 1531963) (lf 53332555816989) (lf 3293511)) (node (lf 1482925) (lf 96718788228421268288241712) (lf 1080992019110232232) (lf 3408255)) (node (lf 26941189349415) (lf 14832771277) (lf 2039991) (lf 123157785346106)))) (node (node (node (node (lf 1543626759) (lf 131955220676686) (lf 1543626759) (lf 1543626759)) (lf 35737416622097) (lf 1712209) (lf 2072701)) (node (lf 14026940559) (lf 9002857885867424759956) (lf 188022394601494) (lf 3326245)) (node (lf 120407060603027) (lf 35738222026805) (lf 8265136760400524181660) (lf 3490139)) (node (lf 1035923583082487942) (lf 12027736546106405347334) (lf 13577380161132188991568) (lf 85772107743256))) (node (node (node (lf 40133852274697) (lf 138553498501216) (lf 40133852274697) (lf 40133852274697)) (lf 132503030849681) (lf 123709085573321) (lf 1056831)) (node (lf 14161240211) (lf 31339772813337) (lf 136903762026649) (lf 3359031)) (node (lf 14832345243) (lf 139100906021045) (lf 1892455) (lf 3342697)) (node (lf 32438747504683) (lf 14564270279) (lf 1666395641519816754) (lf 113260167282716))) (node (node (lf 13624270987) (lf 32439284424723) (lf 7718215763) (lf 3227907)) (node (lf 3691175955) (lf 106115288719513) (lf 121510733439131) (lf 3375425)) (node (lf 15100747921) (lf 4362592303) (lf 66528037642313) (lf 3424633)) (node (lf 7315267629) (lf 119860459298954) (lf 139104664576181) (lf 105565330604086))) (node (node (lf 3154239495) (lf 3825639475) (lf 5704933397) (lf 3244315)) (node (lf 10330573028832560988168) (lf 32439015923739) (lf 68725987057741) (lf 3359055)) (node (lf 56628003282983) (lf 106115557171377) (lf 68727060930637) (lf 3539327)) (node (lf 11142112670088899674150) (lf 1695823) (lf 136355684073654) (lf 133053390143546)))) (node (node (node (node (lf 4764917767) (lf 123159932829786) (lf 4764917767) (lf 4764917767)) (lf 35737416572945) (lf 53331750412305) (lf 14020102025498824900668)) (node (lf 3422740499) (lf 11437260579666835947542) (lf 6510288981) (lf 3244331)) (node (lf 120409073868947) (lf 68723570860061) (lf 1585337444088905808) (lf 3375457)) (node (lf 3825541159) (lf 127007486173319) (lf 132507057856721) (lf 113259898847256))) (node (node (node (lf 110512261243017) (lf 136354877866086) (lf 110512261243017) (lf 110512261243017)) (lf 106114751733905) (lf 123709085573265) (lf 8658067553)) (node (lf 10182981059645284720658) (lf 66524279136297) (lf 136903761928345) (lf 3522871)) (node (lf 157231907782670) (lf 106115557138589) (lf 1612345848116068390) (lf 3441009)) (node (lf 102816082665643) (lf 15638077641) (lf 16443662515) (lf 1277980))) (node (node (lf 15944059559947) (lf 11289668611578937106450) (lf 12470512453668838203410) (lf 3326211)) (node (lf 3691175943) (lf 136902151184565) (lf 120960977617050) (lf 3522881)) (node (lf 123155772539024) (lf 516155) (lf 13282196226605859799080) (lf 3539321)) (node (lf 11611234445) (lf 7315529805) (lf 136905641074869) (lf 126456051843126))) (node (node (lf 96216999387275) (lf 3825639445) (lf 14564368595) (lf 3522845)) (node (lf 1946378259) (lf 11584834533905444192282) (lf 123709890978005) (lf 3244369)) (node (lf 56628003266567) (lf 106115490054320) (lf 139104396091597) (lf 100065222246416)) (node (lf 97318524510375) (lf 1504246261309063238) (lf 13872528070710125199448) (lf 119859653066816))))) (node (node (node (node (node (lf 141838208024582) (lf 133053792796736) (lf 141838208024582) (lf 141838208024582)) (lf 96768768688294) (lf 114912858300559) (lf 16712114393)) (node (lf 113811198697611) (lf 12148170901) (lf 16443449557) (lf 3490079)) (node (lf 3959644179) (lf 846779546229620890) (lf 139103053766861) (lf 3424599)) (node (lf 96218610196615) (lf 1745101) (lf 131957301805228) (lf 123154966773776))) (node (node (node (lf 11208351879) (lf 136354072559706) (lf 11208351879) (lf 11208351879)) (lf 97318524526737) (lf 53331750363153) (lf 139104664395965)) (node (lf 10134659219) (lf 101717107859607) (lf 8120901705) (lf 3506479)) (node (lf 981886983818403978) (lf 68723570745373) (lf 15101272273) (lf 3539297)) (node (lf 15637749927) (lf 5436416071) (lf 132506990739632) (lf 131951596797976))) (node (node (node (lf 2885804043) (lf 2064508) (lf 2885804043) (lf 2885804043)) (lf 8855234388183685070992) (lf 132505178546321) (lf 8657969249)) (node (lf 1677910035) (lf 66524816023593) (lf 51133398278171) (lf 3359035)) (node (lf 10537345169) (lf 139100905971869) (lf 15503777959) (lf 3424627)) (node (lf 102266125508746) (lf 1663051) (lf 68727597867123) (lf 100067235512366))) (node (node (lf 1140973579) (lf 102816619585683) (lf 119860996235410) (lf 3547567)) (node (lf 100065759912082) (lf 136901614182553) (lf 53332555817045) (lf 3293509)) (node (lf 160532187676712) (lf 35738356260921) (lf 136905372803241) (lf 3416479)) (node (lf 15906349229) (lf 14832738507) (lf 1135043461982617780) (lf 105565599039546)))) (node (node (node (node (lf 9799024774) (lf 123159127523406) (lf 9799024774) (lf 9799024774)) (lf 1450033) (lf 114363102478478) (lf 136905641238745)) (node (lf 1187857) (lf 16443187381) (lf 9003002018649834406036) (lf 3227941)) (node (lf 6107389979) (lf 846779546229620890) (lf 139103322218653) (lf 3359067)) (node (lf 127005875364007) (lf 6912811079) (lf 62129722499121) (lf 133050571571216))) (node (node (node (lf 13356032135) (lf 131956428636256) (lf 13356032135) (lf 13356032135)) (lf 132503030849705) (lf 123709085573325) (lf 139104597278908)) (node (lf 12013723795) (lf 828762948696850582) (lf 66526963769369) (lf 3277107)) (node (lf 10478164998020038606868) (lf 106115557187741) (lf 1884387) (lf 3424615)) (node (lf 15637881001) (lf 7047094345) (lf 1990771) (lf 100066027552796))) (node (node (node (lf 13624254603) (lf 136355683172466) (lf 13624254603) (lf 13624254603)) (lf 1466419) (lf 8855446076609772716176) (lf 3187075)) (node (lf 3691192343) (lf 106115288719541) (lf 1558296054712582170) (lf 3522875)) (node (lf 15100780689) (lf 9298023808193998979228) (lf 62129454243881) (lf 3252619)) (node (lf 4094009387) (lf 120410416455883) (lf 13724936103172250435636) (lf 1425454))) (node (node (lf 43433863553039) (lf 1089973376620331187) (lf 5973385299) (lf 3277077)) (node (lf 31337759301653) (lf 33539064487979) (lf 68725718605853) (lf 3342663)) (node (lf 12081004712) (lf 11806492703664705601592) (lf 1117020816129196200) (lf 3441023)) (node (lf 26941189349391) (lf 15906513101) (lf 1990887) (lf 126456320278586)))) (node (node (node (node (lf 2617368583) (lf 133054732320846) (lf 2617368583) (lf 2617368583)) (lf 62126769446959) (lf 53331750412365) (lf 70926889558077)) (node (lf 7674638247921714299016) (lf 1499191) (lf 188022394503190) (lf 3162407)) (node (lf 102814874558603) (lf 35738222026797) (lf 1843297) (lf 3539291)) (node (lf 1035927981128999046) (lf 127007486189767) (lf 13577380161132188991536) (lf 100065759117336))) (node (node (node (lf 84122371432583) (lf 1884262) (lf 84122371432583) (lf 84122371432583)) (lf 106114751766673) (lf 132505178595529) (lf 25636634686)) (node (lf 14161436819) (lf 35737953558569) (lf 136904298930377) (lf 3408183)) (node (lf 121508719730837) (lf 103916399599773) (lf 57731273482279) (lf 3244397)) (node (lf 32438747488267) (lf 15638012103) (lf 1666395641519685682) (lf 119857237147676))) (node (node (lf 11476885643) (lf 63225878470707) (lf 7718264915) (lf 3260675)) (node (lf 3691175943) (lf 136902151184567) (lf 121510733373595) (lf 3408193)) (node (lf 15101075609) (lf 532543) (lf 66528037642281) (lf 3449251)) (node (lf 7315365933) (lf 5436448843) (lf 134706483601589) (lf 113261912113206))) (node (node (lf 5301723143) (lf 4094074931) (lf 6241853525) (lf 3391773)) (node (lf 12416393367) (lf 11584834534455804051498) (lf 53332555702301) (lf 3457359)) (node (lf 56628540153895) (lf 12953559225) (lf 68727060930605) (lf 83572547584016)) (node (lf 11142112670088899674126) (lf 44535523139599) (lf 2039929) (lf 136351925076026)))) (node (node (node (node (lf 9597689991) (lf 126458467762266) (lf 9597689991) (lf 9597689991)) (lf 62126769446953) (lf 62127843434513) (lf 14020102025498824769596)) (node (lf 5570224147) (lf 11437260579666835849238) (lf 8120901717) (lf 3309867)) (node (lf 120409073868939) (lf 35738221977629) (lf 1585337444088873040) (lf 3408225)) (node (lf 3825606697) (lf 113263121064070) (lf 132507057856689) (lf 119856968712216))) (node (node (node (lf 756688309946753158) (lf 138553901154406) (lf 756688309946753158) (lf 756688309946753158)) (lf 132504104607913) (lf 132505178595473) (lf 8658067521)) (node (lf 10182981059645553156114) (lf 66524279136281) (lf 1117015867454554264) (lf 3178809)) (node (lf 157234323734550) (lf 139101174472885) (lf 1612345298024710182) (lf 3457393)) (node (lf 102815948431499) (lf 14027399305) (lf 134706483585203) (lf 131951865233436))) (node (node (lf 24740957921293) (lf 11289920815357093109778) (lf 133605361361107) (lf 3350935)) (node (lf 100615582834835) (lf 136901614280857) (lf 120960977551514) (lf 3547567)) (node (lf 123158188490904) (lf 4228309039) (lf 136905372803303) (lf 3187075)) (node (lf 15906218155) (lf 5436448781) (lf 139104664330421) (lf 1490998))) (node (node (lf 113809185431691) (lf 7852204085) (lf 14832804051) (lf 3359007)) (node (lf 1946378251) (lf 103916399648939) (lf 123709890977997) (lf 3277139)) (node (lf 56628540137479) (lf 630857) (lf 139104396091565) (lf 102264245534736)) (node (lf 97318524510351) (lf 1504246261309063182) (lf 13872528070710125199416) (lf 123158187999296))))) (node (node (node (node (node (lf 1138823) (lf 136352327729216) (lf 1138823) (lf 1138823)) (lf 96768768688270) (lf 114912858267791) (lf 16712114361)) (node (lf 113811198697607) (lf 16443154611) (lf 16443482325) (lf 3522847)) (node (lf 6107127827) (lf 103366643826858) (lf 139103053766813) (lf 3473751)) (node (lf 127005338443943) (lf 14228750536) (lf 138554371571884) (lf 126453501706256))) (node (node (node (lf 13355835527) (lf 138553095848026) (lf 13355835527) (lf 13355835527)) (lf 132503030849709) (lf 62128917192721) (lf 139104127525053)) (node (lf 10403094675) (lf 12416639143) (lf 8120901657) (lf 3522863)) (node (lf 981886983751221386) (lf 95509714816837451367415836) (lf 123709823844560) (lf 3162467)) (node (lf 12416589993) (lf 5973286983) (lf 132506990543024) (lf 133051108442136))) (node (node (node (lf 5033287691) (lf 133057014022256) (lf 5033287691) (lf 5033287691)) (lf 8855301943827497320592) (lf 132506252353681) (lf 8657969217)) (node (lf 1677910023) (lf 66524816023577) (lf 51133398212635) (lf 3391803)) (node (lf 12953297049) (lf 139100905906333) (lf 1044962122311188646) (lf 3539315)) (node (lf 102266259726474) (lf 50033081294923) (lf 66528306159701) (lf 102266258800686))) (node (node (lf 1140973575) (lf 133603213631667) (lf 133055135768722) (lf 3383707)) (node (lf 100065759912070) (lf 9150418326558640242840) (lf 53332555817037) (lf 3342661)) (node (lf 1417385) (lf 35738222010417) (lf 132506789159081) (lf 3359103)) (node (lf 15906218125) (lf 15906480331) (lf 2040051) (lf 113262180548666)))) (node (node (node (node (lf 1105927) (lf 126457662455886) (lf 1105927) (lf 1105927)) (lf 35737416622125) (lf 114363102445710) (lf 136905641238713)) (node (lf 44533509398543) (lf 12685058197) (lf 5973368855) (lf 3260709)) (node (lf 85232590957988797898440714) (lf 102816283967642) (lf 139103053717661) (lf 3391835)) (node (lf 127005338427527) (lf 6912860231) (lf 62129454063665) (lf 136349106503696))) (node (node (node (lf 7305658333200028598407) (lf 133055940280416) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 106114751783057) (lf 132505178595533) (lf 139104060407996)) (node (lf 14161207443) (lf 1515577) (lf 136904298930389) (lf 3309875)) (node (lf 10478164998020038606860) (lf 139101174472891) (lf 16242229475) (lf 3457383)) (node (lf 8560118009301034123400) (lf 7047159881) (lf 64329148424243) (lf 102265050841116))) (node (node (node (lf 10403045515) (lf 138554706460786) (lf 10403045515) (lf 10403045515)) (lf 32439284441139) (lf 1728595) (lf 3195139)) (node (lf 3691175955) (lf 101717107974297) (lf 1558295504352788506) (lf 3277117)) (node (lf 15101075613) (lf 4362592315) (lf 66527500755017) (lf 3375481)) (node (lf 4094042157) (lf 120410416439435) (lf 139104933028083) (lf 131953073193006))) (node (node (lf 3154239499) (lf 1089971177462849682) (lf 6241820755) (lf 3326229)) (node (lf 48932092846103) (lf 33539064487963) (lf 68725987057749) (lf 3293515)) (node (lf 1368103) (lf 11806492703664705601584) (lf 1117024664621220008) (lf 3473791)) (node (lf 26941189316623) (lf 15906611405) (lf 1990839) (lf 1523770)))) (node (node (node (node (lf 4764852231) (lf 136353267253326) (lf 4764852231) (lf 4764852231)) (lf 62125695688721) (lf 53331750412361) (lf 68726792364093)) (node (lf 1204243) (lf 31339772796951) (lf 188021991850006) (lf 3211559)) (node (lf 120407060603019) (lf 35738222026781) (lf 1585320401323098192) (lf 3244381)) (node (lf 1384489) (lf 113812943986823) (lf 13577380161132188794928) (lf 102264782405656))) (node (node (node (lf 92918464454791) (lf 131956831289446) (lf 92918464454791) (lf 92918464454791)) (lf 132504104607917) (lf 114912858284177) (lf 8658067577)) (node (lf 7748434236364146507923) (lf 35737953558553) (lf 123709622395033) (lf 3424567)) (node (lf 8117414155484147122316) (lf 139100906021037) (lf 56631493189671) (lf 3285391)) (node (lf 1342097980676988938) (lf 13490512009) (lf 1666395090623021106) (lf 123155772080156))) (node (node (lf 13624369291) (lf 63225610002451) (lf 6107586579) (lf 3285391)) (node (lf 188423) (lf 136901614297241) (lf 120410684874907) (lf 3440961)) (node (lf 15101075601) (lf 4228341815) (lf 13282160193960348811304) (lf 3473785)) (node (lf 11879686315) (lf 6241755211) (lf 139104933028053) (lf 119858981978166))) (node (node (lf 5301985295) (lf 3557187605) (lf 5973385237) (lf 3440925)) (node (lf 7969822186296669536392) (lf 11584834534455804051482) (lf 68725987057693) (lf 3490127)) (node (lf 30239724199943) (lf 12953559217) (lf 1639371844329504812) (lf 85771570872336)) (node (lf 11142112670088899641358) (lf 44535523106831) (lf 66528305946681) (lf 138550948364346)))) (node (node (node (node (lf 11208302727) (lf 1785946) (lf 11208302727) (lf 11208302727)) (lf 62126769446929) (lf 62128917192781) (lf 14020102025498287898684)) (node (lf 3422773267) (lf 11437260579116744491030) (lf 6510288969) (lf 3359023)) (node (lf 837755303000948874) (lf 68723839311925) (lf 12987084341976316444752) (lf 3440993)) (node (lf 7046897705) (lf 1035941177416278150) (lf 132507057660081) (lf 123155503644696))) (node (node (node (lf 900812294115631238) (lf 1966192) (lf 900812294115631238) (lf 900812294115631238)) (lf 132503030800529) (lf 132506252353741) (lf 8658034801)) (node (lf 117110136283283) (lf 35737953542169) (lf 1117012018828214424) (lf 3211577)) (node (lf 157234323734542) (lf 106115557073053) (lf 15638257863) (lf 3482023)) (node (lf 102816082649227) (lf 15638143177) (lf 16309182643) (lf 133051376877596))) (node (node (lf 918828891648401546) (lf 102816619602099) (lf 120410819158163) (lf 3449251)) (node (lf 100615582834823) (lf 106115288604825) (lf 990912328639266970) (lf 3178821)) (node (lf 123158188490896) (lf 516151) (lf 132506789404873) (lf 3219847)) (node (lf 12685025453) (lf 7315628109) (lf 1135043461982863540) (lf 131953610063926))) (node (node (lf 96216999387271) (lf 7852236853) (lf 16443416787) (lf 3408159)) (node (lf 3959660571) (lf 103916399648923) (lf 139103322218715) (lf 3342675)) (node (lf 10847144907794660253702) (lf 178126521466952) (lf 132507057627309) (lf 105562780467216)) (node (lf 97318524477583) (lf 1504246261309030414) (lf 13872528070710125068344) (lf 126456722931776))))) (node (node (node (node (node (lf 1204359) (lf 138551351017536) (lf 1204359) (lf 1204359)) (lf 96768768655502) (lf 114363102478534) (lf 16712016089)) (node (lf 783705509597364358) (lf 12685090997) (lf 14832803989) (lf 3178789)) (node (lf 3959644171) (lf 103366643826842) (lf 139103322218709) (lf 3490135)) (node (lf 100616656707719) (lf 1630279) (lf 1974385) (lf 1179664))) (node (node (node (lf 11208417415) (lf 126458870415456) (lf 11208417415) (lf 11208417415)) (lf 106114751783081) (lf 101553310987325458780586000) (lf 139104597410012)) (node (lf 14161191059) (lf 12282388647) (lf 66526963769429) (lf 3211569)) (node (lf 1286173) (lf 106115557187765) (lf 23757373539) (lf 3309923)) (node (lf 11879653513) (lf 7047028807) (lf 132506722107568) (lf 136349643374616))) (node (node (node (lf 2885902347) (lf 136355548954736) (lf 2885902347) (lf 2885902347)) (lf 8855301943827497287824) (lf 8265082710607389065360) (lf 8657838145)) (node (lf 3691192343) (lf 94300641405253634983526424) (lf 1558296054712647754) (lf 3440955)) (node (lf 15100780697) (lf 7084401006900703232156) (lf 1908841) (lf 3309941)) (node (lf 1417261) (lf 50033081278475) (lf 66528306159669) (lf 105564793733166))) (node (node (lf 3154255887) (lf 133603213598867) (lf 133055538421906) (lf 3244303)) (node (lf 100065692762246) (lf 9150449853405299277976) (lf 68725987057755) (lf 3162439)) (node (lf 1482921) (lf 11806208975238779568176) (lf 136904835670185) (lf 3383707)) (node (lf 1433647) (lf 13758980237) (lf 2040039) (lf 119859250413626)))) (node (node (node (node (lf 4764803079) (lf 1687630) (lf 4764803079) (lf 4764803079)) (lf 35737416622121) (lf 113813011087502) (lf 1121530463204868280)) (node (lf 11879456911) (lf 16443220149) (lf 188022394601542) (lf 3309861)) (node (lf 102814874558611) (lf 1548349) (lf 139103053652125) (lf 3440987)) (node (lf 819750800968704134) (lf 6912794631) (lf 70926083956785) (lf 138548129792016))) (node (node (node (lf 1122313) (lf 136354475212896) (lf 1122313) (lf 1122313)) (lf 132504104607919) (lf 114912858316945) (lf 1139544861982818492)) (node (lf 12013756563) (lf 35737953558581) (lf 123709622493337) (lf 3326259)) (node (lf 10478164998020038557708) (lf 103916399665309) (lf 1982691) (lf 3309929)) (node (lf 1400875) (lf 14027399367) (lf 63228563054643) (lf 105563585773596))) (node (node (node (lf 11476787339) (lf 138555109113976) (lf 11476787339) (lf 11476787339)) (lf 63225610018867) (lf 6107603027) (lf 3219847)) (node (lf 188435) (lf 106115288719529) (lf 121510733439179) (lf 3350935)) (node (lf 12953264273) (lf 4362592311) (lf 66527500754985) (lf 3408249)) (node (lf 3288702989) (lf 113263389532298) (lf 139104664576213) (lf 102266795671606))) (node (node (lf 5301723147) (lf 1482805) (lf 7852433491) (lf 3424537)) (node (lf 10330573028832560988180) (lf 33539064422427) (lf 53332555767837) (lf 3342667)) (node (lf 30239724216359) (lf 11806492703664705568816) (lf 1941613) (lf 3506559)) (node (lf 25841409253391) (lf 15906480269) (lf 1892535) (lf 131953878499386)))) (node (node (node (node (lf 2617434119) (lf 138552290541646) (lf 2617434119) (lf 2617434119)) (lf 62126769446957) (lf 62128917192783) (lf 14020102025498824900700)) (node (lf 1812127763) (lf 11437260579666835947558) (lf 1777753) (lf 3162411)) (node (lf 120409073885339) (lf 68723839311931) (lf 1585337444088905816) (lf 3318163)) (node (lf 3288670247) (lf 127007083520135) (lf 13577380161131920359472) (lf 105563317338136))) (node (node (node (lf 110511187370119) (lf 133056342933606) (lf 110511187370119) (lf 110511187370119)) (lf 132503030833297) (lf 132506252353743) (lf 8658067569)) (node (lf 1220629) (lf 66524816023607) (lf 136904298930329) (lf 3506487)) (node (lf 1812127759) (lf 139100906021021) (lf 1612345848116297766) (lf 3375473)) (node (lf 1342104577746755594) (lf 14564335817) (lf 16443662547) (lf 126454307012636))) (node (node (lf 13624500363) (lf 63225878437907) (lf 7718199315) (lf 3293443)) (node (lf 450583) (lf 106115288703129) (lf 120960977617098) (lf 3506497)) (node (lf 105563586494608) (lf 4228341807) (lf 13282196222757367775272) (lf 3506553)) (node (lf 12684992683) (lf 6241787981) (lf 139104933028021) (lf 123157516910646))) (node (node (lf 81605370723237347941498886) (lf 4094107701) (lf 7852499029) (lf 3490077)) (node (lf 1269787) (lf 11584834534455803985946) (lf 105181121517887267174711324) (lf 3539279)) (node (lf 56628540203047) (lf 12953526449) (lf 1639378441399271468) (lf 95667175669776)) (node (lf 11142112669538808283150) (lf 43435743043599) (lf 70926620893241) (lf 113262583201856)))) (node (node (node (node (lf 13355786375) (lf 131956025983066) (lf 13355786375) (lf 13355786375)) (lf 91882494582086001678942224) (lf 53331750395921) (lf 139104664527069)) (node (lf 5570256915) (lf 101717107957927) (lf 8120967257) (lf 3440943)) (node (lf 981870491076804746) (lf 68723839311917) (lf 15101305049) (lf 3490145)) (node (lf 11879653543) (lf 126457260597382) (lf 132506789224625) (lf 126454038577176))) (node (node (node (lf 1138699) (lf 1982578) (lf 1138699) (lf 1138699)) (lf 132504104607889) (lf 132505178579089) (lf 8658034785)) (node (lf 954862087519248530) (lf 66524816023605) (lf 1117015867454455960) (lf 3309881)) (node (lf 157234323701774) (lf 139101174472877) (lf 15638257831) (lf 3506545)) (node (lf 102266259734699) (lf 15638012041) (lf 1099011914909499570) (lf 136349911810076))) (node (node (lf 918828892453707914) (lf 102816485367955) (lf 133604958691475) (lf 3482023)) (node (lf 819738705199775878) (lf 136902151184553) (lf 120410617757850) (lf 3227973)) (node (lf 123158188458128) (lf 516143) (lf 132506789404841) (lf 3375485)) (node (lf 15906250925) (lf 7315496973) (lf 1117027414004367540) (lf 136351656640566))) (node (node (lf 113809185431687) (lf 12416622771) (lf 14295916693) (lf 3440927)) (node (lf 6107144219) (lf 103916399583387) (lf 123709890977949) (lf 3359063)) (node (lf 10847144912192706764806) (lf 1679561) (lf 139104127393965) (lf 113259361976336)) (node (lf 96218744414351) (lf 1504245711217672206) (lf 13872528070709319761976) (lf 1572928))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x214610a821d0f8d 0x21443bb82130ef9 0x214e20b83f890a3 0x102a42ac3b70709) (w 0x7ca42bc40f075e 0x1d9c33d485980ce 0x1a7a42ec6d110b7 0x1524417485f8ea6)) (q (w 0x1d9c3684861904e 0x20ac25587a290c7 0x198c36c4865908e 0xdbc33086d68db3) (w 0x1d4c3a848678d06 0x17ec435c6d510d3 0x1d4c39c486d86de 0x42c3f447398ea2))) (q (q (w 0x1a763b3869c90df 0x1d44438c7530e39 0x17f4439c51b0ea3 0x21de2a485f890eb) (w 0x18ca43cc85b0e31 0x1d3243dc6650eca 0x1d9c3b2487d8ece 0x2206319871910ff)) (q (w 0x1d9c36148838a36 0x20d421287848d87 0x1cb632f872c910b 0x18cc43fc87f0e99) (w 0x21f643e86b0910f 0x2152444c3b90ad9 0x1cda445c40d07c2 0xe12446c7650ece)))) (q (q (q (w 0x1a12447c42f086a 0x1d2c39948918cc6 0x15de1be85770dbe 0xdba449c17703e1) (w 0x13a43dd48958426 0x1dbc3194897903e 0x18cc33187709133 0x1cf434046858d0a)) (q (w 0xc543dd489b8d42 0x227e1c3840c913b 0x1f1a450c4250a35 0xd743e8435786ae) (w 0xd341a787ce9147 0x229e085813c914b 0x1f12445c88b081d 0x146a3e2c351069a))) (q (q (w 0x99c00548a9893e 0x22b621c840c9157 0xa5a354c75b0d51 0xc5c1b448af856e) (w 0xe7421683849163 0x226c09e439d875e 0xd74063813e9167 0x75c0ed8628916b)) (q (w 0x22e636186d0916f 0x22ee32a868d02c5 0x1fe43fd84fd100d 0x22fe3a586de917b) (w 0x230632586970369 0x1b8632a86e106f9 0x230e403832b0fe9 0x884462c2d702d5))))) (q (q (q (q (w 0xcdc3f148c785ba 0x2a461c8c30682 0xc2413188c9837a 0x1d8c38d48cb860e) (w 0x19943af48cd8ec2 0x233e1a6836c8ccb 0x1b5c468c7210e3d 0x1bce39e86f291a7)) (q (w 0x5aa37ac7210de9 0x197435a48d58676 0x1996332867a8cbb 0x2a33dc8790a31) (w 0x1c2a46bc10f0226 0x236638c870b8ece 0x19f4362c7630d89 0x1f8c32387e891b7))) (q (q (w 0x206432387f891bb 0x2386385875e91bf 0x23060b188c10d0d 0x1a441be865b0dc9) (w 0x2396218838491c7 0x1dac31948e789f6 0x142428383848ed7 0x231616e88c491d3)) (q (w 0x23ae28183cb09b5 0x482476c65f0d41 0xe12090c1230012 0x1d9c35841238856) (w 0x23be43585fc8d63 0x1ada478c6b10da1 0x1a0c14d88f38cc2 0x23de3a9870291eb)))) (q (q (q (w 0x23ee24988f98cfe 0x19fa37fc7670dfd 0x2a407348fd8cba 0x1a8439e876c91ff) (w 0x1cf60fa86a18c66 0xe12352c6630d49 0x127c3ef49018a06 0x1bfc38c49038fae)) (q (w 0x241e3b18760920b 0x20ba341c6610d05 0x24263eb87fb056e 0x58c35e875d0d11) (w 0x198438f85188d7b 0x242e113816a8cc3 0x4e2486c22102d5 0x1954355490f91f6))) (q (q (w 0xdf232ac68d04b6 0x196c348468d8dba 0x9e4372865b82c6 0x89c486469186fa) (w 0xde40ea8304921b 0xc9c0b549118652 0x193c34481629227 0x1a2619683068c9f)) (q (w 0x1f2248ac8d306d9 0xf8c1e749179192 0xb1e35e82c69233 0x1aca35ec22f06f1) (w 0x1ace14e82f50d8a 0x1bc248dc2630015 0x1d9e38c86f18ece 0x1c3248ec44111d1)))))) (q (q (q (q (q (w 0x1c06380891f8ec6 0x248631e86451009 0x20ba491c6f30d01 0x5aa492c6390c6a) (w 0x190c41749278302 0x18fc40249298c7a 0x1904417492b8ff6 0x1ad2495c92b0c8e)) (q (w 0x4cc05f46b590be 0x21a05fc28d090e 0x4ce206840700a2 0x206a243c8fb027d) (w 0x1f0242fc83708a6 0x1d92496c317062a 0x1d96319836d10c6 0xc543db48638642))) (q (q (w 0xc84421492f8fd6 0xd7c3e349318f72 0x76c10147c786a6 0x24ce21b82250b4a) (w 0x4fa49ac5490a71 0x2062433c35310ce 0x81249bc7b501fe 0x24ee0418939837a)) (q (w 0x7d449ec89b027d 0xe742d3493f86be 0x168c1dc856a873b 0x89c10349418b4a) (w 0x3f43db49438302 0x1c843b749458fd6 0x251e342813e8edf 0x24a4415863f108d)))) (q (q (q (w 0xc9c12e83049253 0xedc1de85a69293 0x25361f0844a9297 0x165c32fc65f0e75) (w 0x20c427588188e77 0xe64206494f8f6a 0x5940b482e492a3 0x2556108836e92a7)) (q (w 0x9b24abc4010b41 0x25661828309015e 0x1b1c3a1c7530e85 0x256e1f083d08d8f) (w 0x169c2d183eb0b09 0x169a4afc1ab12bb 0xdfc1f589618ad6 0x137a4b1c9410b0a))) (q (q (w 0x206a48cc4d91232 0xc124b2c7d502ee 0x17fa4b3c1af0496 0x10b42c249698e9a) (w 0xc1a4b5c5a70b46 0x1d3a4b6c27f050e 0x6940b5496f920e 0x25c610382090372)) (q (w 0x7024b9c6b503ed 0x25d6183830d03ae 0x1a1c4bbc75b0c91 0x17f24bcc1630006) (w 0x12ac2fe497b8b8a 0x1d063b1874092fb 0x21044bfc2b70ffd 0x260e12582aa9303))))) (q (q (q (q (w 0x192632586490005 0xde2325c3af073d 0x7140e0832903aa 0x2616014840c838b) (w 0x17fa4c3c5c30b65 0x102a43ec29b10fa 0x70a325c40f0c96 0x2626104820703aa)) (q (w 0x262e15a82b70f4d 0x59c11d834906f1 0x10cc1c2498d82ca 0x198e33186ca931f) (w 0xdba365c2bb12f9 0x1d442ff497d856e 0x18aa28ec51d1323 0x14b24c9c5c1061e))) (q (q (w 0x2402296c5ed0bde 0x265626b89018a02 0x13624cbc4830bbd 0xa3c31349998232) (w 0x77c102499b8c5a 0x774102499d83b6 0x67c102499f83ae 0x268e02982089343)) (q (w 0x18b4313828f0bbd 0xbd24d3c3e5134b 0x8143e549a984a6 0x26b623e84649357) (w 0x10324d7c2cf06f1 0xa1413649b18866 0x26d62ce85829367 0x18b24dbc55d0b41)))) (q (q (q (w 0x152428e49b9890a 0x170c40b49bb884a 0x239e27c88e6937b 0x17fa4dfc4370a49) (w 0x18aa4e0c5a70a8e 0x82c2ca49c3865a 0xed41d981ac938b 0x1f341088788938f)) (q (w 0x27260f382130f9b 0x20123e6c8510f99 0x1d4c39549cb8576 0x273627d83848e57) (w 0xf3a4e7c4810709 0x6a42b549d187c2 0x7c24e9c5a10b4a 0x12cc1c246b58d6a))) (q (q (w 0x273627c89cc93ab 0x160a4ebc4a50bf9 0x2766313862b03c6 0x91612381650489) (w 0x101a091c4310245 0x25dc36e4247886e 0x25e236ec37d0006 0x178a126c24d04a2)) (q (w 0xe122f1c623051e 0x99418649778882 0x2776194830893b7 0x189a471c8e302c5) (w 0x1ad414e49df8906 0x271e4e3839e8d6b 0x2786311828f0695 0x1cfa48ac9150a2d))))))) (q (q (q (q (q (q (w 0x13f4315473f8e42 0x1f0c033877893c7 0x195632a816293cb 0x4ec43cc8790a2d) (w 0x27a6064813a93cf 0x17f24f5c7630cf9 0x170c43fc63310fe 0x2206440851693db)) (q (w 0x1b724f7c91f0ed1 0xbda1e2c3c5078e 0xf1e07e89e911b6 0xf3a4f8c1e30c4d) (w 0x27ce26c84d700aa 0xa644fac8fd027d 0x18ec190836a93ef 0xa142dd85de93f3))) (q (q (w 0x1904477836a93f7 0x27f61f6858491df 0x169a4ffc23b0b45 0x241428d4a018ab6) (w 0xd6409d4a038926 0x27ac3864a058216 0xdf445f86f88e1b 0x1b72213c4270df3)) (q (w 0xe12227c455089e 0x169a257c4b5095e 0x17fc25ac20b0a8e 0x275245fc2c506de) (w 0x10f44bb49d5895a 0x16840ef89fc92ef 0xa3c18249eb8b4e 0x3f409d4a07850a)))) (q (q (q (w 0x21cc2ff4a0986b2 0x23ea439c5490956 0x282e4f480c90942 0x102a4d0c9a10411) (w 0x145a506c055009a 0x1c7a46cc4c911b2 0x23cc383471f8e7e 0x23ce18783088e7f)) (q (w 0x145a47ec8fd0531 0x4fa381c70310e2 0x283e248887191f2 0x35c47dc8fb0275) (w 0x105428d4a1186ba 0x28560cf81909427 0x1dbe319876f0e0d 0x1da43194a178926))) (q (q (w 0x286e27388809433 0x18cc3b087630ed1 0x1b96372837c8ec3 0x1c1a3b4c35d0f85) (w 0xd7450b47078e42 0x198c3b847c381ae 0xbe631982f9143b 0x287e39186d913f1)) (q (w 0x1dc435cc6db0d71 0xaec510c6330532 0x942034a238196 0x289e21b8a258816) (w 0xe7a01ac0350125 0x4ea514c407144a 0xfac2924a2b81ae 0x22343194a2d87da))))) (q (q (q (q (w 0x1c7447b8490911b 0x1b7e36f837c945f 0x189a518c0230819 0x42c2654a338b9a) (w 0xdf6371837c946b 0x17e22bbc1d10aed 0x1c8438846e38ea2 0x28de08d84de8e23)) (q (w 0xa6250eca1d0c65 0x287c28b4a3981ae 0x287650e82f4943f 0xde251dc5070c4d) (w 0x27bc2644a3d861e 0xcac18349ef8c66 0x214e1c68852947f 0x4f2520c55b0b41))) (q (q (w 0xd843e64a4380d2 0x178e24285e28f9b 0x146a43bc63d10ed 0x18fc3654a458c8e) (w 0x228632188a08d97 0x22ba458c34d1161 0xd7451548af869e 0x1ace1aa86b29457)) (q (w 0xf1a4fbc35d13ed 0x191c48a43c786b2 0x218e31d8862922b 0x26ea439c63f10e5) (w 0x195c00149bb8c86 0x196632c80028caf 0xa326c64d0005 0x194c00146518ca2)))) (q (q (q (w 0x194e34381628007 0x58a343c68b02c5 0x1dc431941638d1e 0x18ce3b686328d17) (w 0x19ba339c7630ce5 0x1c8433b466f8ea6 0x19e636d86788cef 0x1b9a347c75b0e49)) (q (w 0x1d6c34946db8eb6 0x1a5e3ad86968d27 0x1942326c75d0c99 0x1d2c34346518e96) (w 0x1b7e3a586de8d0f 0x1ba2001c7350005 0x1c5c37646e78e2e 0x195e38b86568dd3))) (q (q (w 0x19b21bec71706f9 0x1b3c357466d8d9e 0x1b0636786c08d5f 0x27ea32cc6cf0cb1) (w 0xfac4da46cf88fa 0x1c5e31d88b08ddb 0xdf2390c6391435 0x2582392c4a30936)) (q (w 0x1cd62c281df02ca 0xd942fd474b93a6 0x1d342c986190ea7 0x286443d865f120e) (w 0xc541b5475b8c66 0x15342a788e28ebb 0x1db602981c08ec7 0x25d23b8c11f060d)))))) (q (q (q (q (q (w 0x1b42458c0090162 0x195c356496190f6 0x26d61e58a288d5b 0x28aa4fdc72502c5) (w 0x15e44e94a1b81fe 0x101c02883d0948f 0x77c2c24a49881a 0x1962525c5a10b4e)) (q (w 0x4fc526c0d5019e 0x294618f865a949f 0x702332c6650c39 0x25841b74a53809e) (w 0xdbc43585fe94ab 0x1bf632c86fc94af 0x18b252cc23502d5 0xab451e4a5b865a))) (q (q (w 0x157c0ee8240947b 0x15e42d085a50c5a 0x3dc22684d894bb 0x1a0c09d4a5f8922) (w 0x1322531c89914c3 0xb7c0b548e191c2 0x25841b54a6585b2 0x141cf840c94cf)) (q (w 0x29ae1e88a6980a2 0x15bc4e24a6d9452 0x29be47c8138938b 0x18aa538c47d0c55) (w 0x8c0054a73866e 0x29de11d816a94eb 0x29e625280c9141d 0x243e1c68069121d)))) (q (q (q (w 0x124c53dc061113d 0x29fe06e800a94fb 0x238a540c33902d5 0xe42541c5730ae2) (w 0x2762542c6590dd6 0x3dc26c4a878baa 0x2a2e2ea86269513 0x2a3607f84eb0991)) (q (w 0x143e286850f0709 0x5aa4efc48113bd 0x2692547c23d046e 0x1ccc2ba49df93be) (w 0xecc1d785a08aeb 0x16941dc85a28e67 0x2a4611f85a68773 0x17e42ff827b0b91))) (q (q (w 0xf5c1ea83f88b93 0xdfc2ae8a4a9527 0x2a5e1f283ce952b 0x13de36f871509ed) (w 0xff41fc80450791 0x165c1ee85768dbf 0x145a2bbc5490b22 0x2a6630d8715919a)) (q (w 0x2a6e18683350381 0xc1a54ec32d0611 0x145a54fc62b0b76 0x45c1834a2f945e) (w 0x2a8e140826c9543 0x4ea552c30d0612 0x6840b54aa78cf6 0x2aae08983089553))))) (q (q (q (q (w 0x2ab626d80b108c9 0x233a557c46509ad 0x123a467c31712c2 0x17d430d4ab1871a) (w 0x2ad606489469567 0x1db2458c0b31161 0xf3c26d4ab783aa 0x119400480b11573)) (q (w 0x264c1b54abb93e6 0x1a640da499390fe 0x19863308898836b 0x187255ec2d306f1) (w 0x15e431348cd919a 0x115c0678494957f 0x2b0e2b083849583 0x12c625c84b10709))) (q (q (w 0x215624083e910a9 0x5aa556caad09ad 0xc5c1b54ac5850e 0x175c198862a958f) (w 0x1cc32c86ee9593 0x2b041fe86df00de 0xa3c2f046df871a 0x2b361a2862c9597)) (q (w 0x169a567c5d702d5 0x114c5584ad18822 0x4ea3b7c76f15a7 0xf9426b4ad5818e) (w 0xfa41c24ad787da 0x2b6e2bd862895b3 0x24041c285791465 0xca41bc4add88b6)))) (q (q (q (w 0x101c1d88a2895bf 0x2b8e1e58aac95c3 0x87e10f864f0d4d 0xe12327c5d50709) (w 0xe0c57146a7950e 0x24045458384950f 0x2ae05583069517 0x2b9609e80fb149d)) (q (w 0xe7c014801f01e9 0x1c7e38f859495cf 0x124424780190721 0x2bae027840a95d3) (w 0x145a576c5c30c35 0xcfc46a47518ea2 0x2bbe1c0851091ab 0x2bc610b821b0cb5))) (q (q (w 0x4fa4b7c96f0bf1 0xf8c4e74af381ae 0x2bd61f285a0939f 0x292a4c7c42d131d) (w 0x2bde1c284330ac2 0x1cd257cc0d71409 0x274c205873587ca 0x9a6140826895f7)) (q (w 0x274a57ecaf51495 0x99c18647358e6a 0x2c06386814095ff 0x6d2355c6ab04b1) (w 0xdf43a341b58ca2 0x1b8e371851a9607 0x2c161c185791349 0x63a583c57b02d5)))))))) (q (q (q (q (q (q (q (w 0xe0c2c14b09833e 0x17fc2c6836e9617 0x234443486d10a36 0x163644c876b10f6) (w 0x123a586c4530921 0xec45244b0f88a6 0x170c4774b1186fe 0x2c4e455830691df)) (q (w 0x2c560648453141d 0x1c0626387010929 0x18aa58bc0c713ed 0x17443144b198ba2) (w 0x29de11a8a769637 0x168258ec66305ed 0x299258fc38507da 0x2cc2324b218af6))) (q (q (w 0x2c9627e89be9647 0x15e4313860b0b41 0x2ca60ef8628964f 0x233627a88cd0a2d) (w 0x1c7e212871f1141 0x172595c4f51531 0x7540e04b2d87ce 0x2cc608084c8965f)) (q (w 0x6da599c2d10ed1 0x1eaa59ac6530d2e 0x139c27487e1066e 0xf6c23a8690966f) (w 0x4b4095819b039e 0x73e27a8a1e825b 0xf6e19084f51229 0x2a0a23ac2c50fbd)))) (q (q (q (w 0x5aa2a8c5510aa6 0x19622a9c333065e 0xdaa348c103020e 0x194a48ac2bf063a) (w 0x195a50fc20d041e 0xdaa59cc1050212 0x58a15ec311057a 0xc3259dc20d041e)) (q (w 0x18b259ec3090502 0x45c1844b3f8a0e 0x8c0fe8b089683 0x2d0e11782029613) (w 0x80a5a2c4e911b1 0x12bc0ab4b478a7e 0x2d2e03e82069693 0x81a5a6c1a30ad5))) (q (q (w 0x8941024b4f8b3e 0x2d3e29f8b4e96a3 0x8225a9c083081d 0x18aa5aac9a10326) (w 0x2c426b4b578502 0x3242434b5989b6 0x120423c84d8890f 0x2d76056891896b7)) (q (w 0x2d7e29585bf0be1 0x12ee25d8381097d 0x136225fcb030b91 0x141408b8337153e) (w 0x2a0619e8a80953f 0x2262581c267060d 0x81a5b0c3530c8e 0xecc5144b638102))))) (q (q (q (q (w 0x152452b4b658a7a 0x77c3164a578426 0x68c0c94b6783ba 0x2dae0c2820296d3) (w 0xc12489c3291225 0x16925b6c309015e 0x18944fe4b6f83ba 0x2dce07f813c96e3)) (q (w 0x2a5bac90109b1 0x25025bbc083010a 0x2b625bcc165044a 0x2b6626f84db08f6) (w 0x5aa4adc95b0819 0x72c4bc4b7b83b6 0x2dfe0de8aa496fb 0x1e0a5c0c1891311))) (q (q (w 0x84c108882b0876 0x102c1d78ad89707 0x21dc4174b85881e 0x5e40b88978970f) (w 0x5e610a877a82e3 0x16ca5c4c2530b65 0x1a940f84b8b8e82 0x2e3e1298296971b)) (q (w 0x2b2a5c8c23515bd 0x170c2fd4acb8c46 0x2a6c1834b9390d2 0x119423d84da9537) (w 0x77c2c14b95946e 0x2e6623d8464972f 0x10324d8c3951361 0x2e6e2198a4b0766)))) (q (q (q (w 0xe042808a7116e9 0x2dd62bf862c94e3 0x103a5cec3e507a1 0x78c0b54b9f87a2) (w 0x2e8e1c988e89743 0xf425d0cba10b49 0x16ac2974ba587c6 0x2ea61d9839e974f)) (q (w 0x2d7a5d5c3b1073d 0x15842d04bad8bd6 0x1d4033877e975f 0x2ec61c683fc8eff) (w 0x12425d9c075128d 0x3f43d84bb581ae 0x3f43dd4bb78fca 0x13d428b4bb98fde))) (q (q (w 0x2ef606b89f69777 0x2efe2b784e114b5 0xde410181d70385 0x2f0e16887da9783) (w 0x2f0e5e183550fd9 0x29d25e2c49f11b1 0x29d61028203009a 0x114c46c4bc78372)) (q (w 0x6e45b68bc69793 0xca45e3c1b90612 0xb7616e82d702d6 0xb7616e835f1665) (w 0x2cce1ae83590f9d 0xb7646382dd1785 0xb743b4c35f0ed1 0x6e40b542dd85a2)))))) (q (q (q (q (q (w 0x2f0e4648308918f 0x2f2e1848b6d14e9 0xc22451c3531145 0xd4c3ff4bcd918e) (w 0xc0a16ec2dd179f 0x17f25e8c203053e 0x2cc26f47518ea2 0xd5e1ab87e297a7)) (q (w 0xc125eac38d0ff9 0x6841014bd7850e 0x114c5e24bd9834a 0xcd44ac4bc58c62) (w 0x2f7623d846297b7 0x2de24dcc9b90bbd 0x267c1844bdf8af6 0xb8c0b54be18372))) (q (q (w 0x2f5e13f8bd697c7 0x20422eec9b90bb9 0x1f024dcc419084a 0x1f2a5f2c4e709d2) (w 0x18c45a24be78372 0x1efc2558790968b 0xd5e3e2835697d3 0x21ca3e2c9770b4d)) (q (w 0xd543e84873884a 0x1ffa1aac8a50fc6 0x88c0b548a5869e 0xd443ff4beb8f0e) (w 0xb3c165816a97db 0x1f241ad87d697df 0x1ecc27a88248f93 0x26f44094be597ca)))) (q (q (q (w 0x2fc62e1883e937b 0x170c3c54bf39086 0x18c43a84bf58f1e 0x2fe60ea816a97ef) (w 0x1f4a5fdc5cd0c51 0x1c0c5864bfd871a 0x28be3188a2e8e07 0x160a5ffc1b914c9)) (q (w 0x3006315862907da 0x1f6a601c3310609 0x25b45544c0586ba 0x301e2f5883e9553) (w 0x14aa4a7cbe5129d 0x2c42df8c098bd6 0x13445ee4c0b9606 0x12ac38f44d18b7e))) (q (q (w 0x2f760c18b4a8e3f 0x303603e80790015 0x303e0108027040d 0x3046115822502d5) (w 0xfa447489010a21 0x14621f4c4850a1e 0x13c0e14c13882e 0x5945ec8c15840e)) (q (w 0x164a5ecc1a50342 0x30661098c178a92 0xde25a0c3371681 0x25dc54a4c1b865a) (w 0x15842d44a958702 0x18a41f4862c983b 0x307e2ad85a287d3 0x18a2610c0550239))))) (q (q (q (q (w 0x25b2611c5d70662 0xd3c4404c258eda 0x25dc2924c278c8e 0x30ae2cc86269853) (w 0xe12616c6a50e11 0x45c26c4c2f8886 0x30ce02a81249863 0x2494418863f109d)) (q (w 0x1c062298700924b 0x30d63f984a50f29 0x30de3ef84a50f25 0x1e7261cc4531661) (w 0x20ba61dc49f094a 0x30f661d87a70942 0x20a461fc4a10f41 0x88419f83789883))) (q (q (w 0x80a622c16b1887 0x1044292404f809e 0x13e0278206988f 0x312621b84450efd) (w 0x6a60d481a3040d 0x215a5cdc37f1735 0x2572625c37f07a2 0x14145244c4d8ac6)) (q (w 0x313e1de837f13d6 0x1e1a628c35f0f95 0x1c6454885150832 0x2b4c61386ff0ffe) (w 0x17a4419883f0fb6 0xef424b85e70bca 0x5ac0dc8bd09523 0x2f461bc82cf0596)))) (q (q (q (w 0x253a613c38d1405 0x21da629c4e109b2 0x12c02f4887910e 0x315e2ed838498ab) (w 0x2b2a376c1df0dd9 0x12c5964acb890a 0x10ce2198bae965b 0x2c42576c63515d9)) (q (w 0x18d448a43b7876e 0xaf61a682bc922b 0x3062588c6431825 0x191c1b54c138c7a) (w 0x31360b28c4c9833 0x27b2443c63d110d 0xdfc4da49ed8c6a 0xd361a688ce936b))) (q (q (w 0x1c7a371c63f0dc5 0xd4452b471f8c7e 0x1d6e31a875a919f 0x39245fc641117d) (w 0x229a071c0e3000e 0xd7457940e586b2 0x295e1338c0a914f 0xd32579c00916fd)) (q (w 0x1914467434d8c76 0x15de31e8576919f 0x1da5bfc1db0b05 0x2b7a605c6510cce) (w 0x134c1e84c5992a6 0x1c08e4c5b80aa 0x114c5a24c5d800a 0x317e27084d8968b))))))) (q (q (q (q (q (q (w 0xde2630c1d311c5 0x15045b44c6392a6 0x18c446645418056 0xb2c19d8378919b) (w 0x1e3a633c16b18cb 0x1ec2634c8170832 0x70a635c7750832 0x31b6101804f03b6)) (q (w 0x5ac637c2cb06f1 0x31ce1c6853898e3 0x31d6030816d040d 0x76c4cf8abd1281) (w 0x81c0c58943040a 0x2de62f78b78933f 0x31de40b838d1075 0x31e60b385ef0321))) (q (q (w 0x31ee0c581811281 0xe7a60acc150405 0x15c3254c7d9896 0x309e3188c2698ff) (w 0x320641d8549109d 0x203a641c4e90f01 0x11242924c85871a 0x11261c0838308f6)) (q (w 0x113a1b8c3710c51 0x2e040054c878716 0x1e0c20d880a9703 0x102c1e68b809913) (w 0x322e04289849703 0x323641b85491095 0x20cc647c5491081 0x2062649c5971923)))) (q (q (q (w 0x5aa64ac82d161a 0x1cd45144c97850a 0x1c0aa8089086e 0x80c0d1895c9933) (w 0x1d7c37f8c949937 0x1ee4318861d119a 0x24642d2856f1086 0x30f462980810122)) (q (w 0x15942f68c9902b2 0x250c4ae8c4d0abe 0xcb4193832b02d6 0x8bc5e8830f0652) (w 0x249c5e04bd18012 0x249e1b98339067a 0x151c20884e10a39 0x7642d185a5026a))) (q (q (w 0x2fbc151820318da 0x2af435e87f3055a 0x241178631124e 0x1e5425080a30152) (w 0x2b45e8835901b6 0x147606d80c10152 0x1f940c58c270fd5 0x1044048843b040e)) (q (w 0xcec3fa492786b2 0x1af41878ba1119a 0x15bc1ac81810546 0x1694636822f0b4a) (w 0x14743d68159124e 0x1e5411787e90942 0x30405480ad17a2 0x1692151c35901b6))))) (q (q (q (q (w 0x2336117851d98da 0x2fbc0b5828f0d79 0x224245899f1286 0x10dc290852312ee) (w 0x2332493c155045e 0x2f4415189270552 0x8bc60780c101b6 0x28c05680a90012)) (q (w 0xaa402740a3980a 0x28c1178c0f0016 0x306c64d89128547 0x6f416e86bd15be) (w 0xa8c599800b01be 0x28e1178c0f0146 0x37e21d843702b1 0x24a151c3ef00bd))) (q (q (w 0x43c00542dd8102 0x244c15286bc919b 0x301411782030302 0x244c0c082aa924f) (w 0x6e45f786bd05f6 0x28e60280a3124e 0x28c493c3590fd9 0x25243b683068147)) (q (w 0x31424cfc32702d2 0x3fc5e240a38146 0x2a40c882aa957b 0x13f452d4b33800e) (w 0x26be11d89ae9743 0x5aa5e0c57b0c59 0x177456d4bd195be 0x76c1824c278af6)))) (q (q (q (w 0x10dc2d28c518542 0x326e27e862c9933 0x327625584f517ed 0x80a191c32302c5) (w 0x1f2c11081b9054a 0x9740b54c9f97de 0x2b7e1108ade9943 0x328e42485c31089)) (q (w 0xc9c4a481f906f1 0x1b3645d86cc994b 0x22ee16f822706f1 0x2db41848055023d) (w 0x32a60648b0c994f 0x17ea655c52315c1 0x2f4c1834cad8a92 0x3e432c4bd38232))) (q (q (w 0x45c26d4caf81f6 0x5ac650899e9963 0x32d611882049967 0x32de195810f0605) (w 0x12ea2eec5dd0c51 0x129458644bb8a3e 0x177458585de9973 0x32ee1458b0b9802)) (q (w 0x2bb2269c4d3194d 0x238622984eb11c2 0x32f658581df0bb9 0x317a65fc0090381) (w 0x1d845764c5f889a 0x37c2d34cc18c6a 0x33161138b6a9987 0x17e2663c11914e9)))))) (q (q (q (q (q (w 0x18d454185510946 0x2b2c28f860e8aa3 0x1294065887c9597 0x94c14c487d8576) (w 0x332e19883069993 0x2264666c6f507fd 0x27c64f8862a999f 0x111a668c1b916d9)) (q (w 0x111e2d185a70af2 0x334e40681770fa5 0x169266ac23b06f1 0x3f43d94cd787d2) (w 0x336e09e80e519b3 0x20a440e8a91101d 0xec40ac8505189e 0x18ac2708481070a))) (q (q (w 0x166c30784b113aa 0x8fc31485790dda 0x8d466a8acf06f2 0x2b3e46a8a9186f2) (w 0x111a627c0fd0f71 0x27fa223c60f0972 0x158c0ac84470c42 0x2a441a08acf0476)) (q (w 0x1884258860e888f 0x111c2d3842d0b46 0x8ec548834102b2 0x282a223cacf0ac6) (w 0x20cc661880f071a 0x1ee43d080fd0bce 0xd0419688290fda 0x158c22380a3029e)))) (q (q (q (w 0x111e5488acf0476 0x183a25cc10b19b1 0x168c2d386210a46 0x2b3c11d8563088e) (w 0x27fe59084479522 0x18144ff83710b45 0xc121b8c4470c12 0xcb43144447865a)) (q (w 0x282e31f866093ff 0x1e9431f84ab1101 0x13a43dc4a91905a 0x2c8631f8882959f) (w 0x8125c7c359171d 0x330e00280230386 0x64a66ac0ff0f59 0x3243ca4cd99986))) (q (q (w 0x35c064879299bb 0x5dc063879e99bf 0x2e365c6868a99c3 0x338e3ef81771071) (w 0x2df2672c0d70535 0x339e0fa81f10086 0x2872674c0fd15a9 0x84c1b64a1d86b2)) (q (w 0x33b615a836a99d7 0x3252128c2510539 0x114c5c44c958e0e 0x33be1c688329713) (w 0x21444004cf187fa 0x5dc41948519392 0x33d60fa87db19e7 0x33de3228641108d))))) (q (q (q (q (w 0x2f8a67cc2b714a9 0x120c25e4cfb85b6 0x33fe4d087ca99fb 0x4f2680c183040d) (w 0x1862681c10b00ce 0x13b41be4d0583a2 0x30661628c189a0f 0x2f2a528c31d14a1)) (q (w 0x13b43724d0983c6 0x12a450944ed89e2 0x341e2788d069427 0x5f2685c25f060d) (w 0xcc40b5417d802e 0x343e23089989a1b 0x2a0a49cc0791271 0x2622541c4a70952))) (q (q (w 0x6241034d11810a 0x1d7c55988809a27 0x284c32d84ed10f6 0x21ec38c891506d6) (w 0x4f268ac87b0da2 0x41c3244d178d22 0x15d634385749a33 0x81a343cb1d0d15)) (q (w 0x10ac4da4b1d80c2 0x1cee208873a9a37 0x2b8e1c184fb15c5 0x502100c16d0401) (w 0x34761ac82f711b6 0x1af268fc0d30c91 0x143a690c28104fe 0x348e2bd862d0772)))) (q (q (q (w 0xeee1df83bb0b4d 0x2da21dfc3b91201 0x48c2924d258046 0x172e23785ca9a4f) (w 0x1f12349c6930ca5 0x7244604d298ac2 0x34ae61e887e9183 0x18aa4d4c3591351)) (q (w 0x1b0c4d44d2d8b9a 0x18f465646c38da2 0x14ec1d385589a5f 0xfb41c243a78a6e) (w 0x346229dc5a51296 0x346632985598206 0x14da68fc0cd1a3d 0x5bc12645298a52))) (q (q (w 0x6ce0d881b302ea 0x16d2698c5d5131d 0x1d2429385b10b96 0x172e329865b0d1e) (w 0x58c29385c70b61 0x1b432b47278e4e 0x6c40f8474980e2 0x34d62e7862a9a67)) (q (w 0x16542c983ab0aad 0x14ea2abc1cd03a6 0x2c4268453b8902 0x10dc2d344d18b7e) (w 0x169c2be8ac29a6f 0x10fc617457d8b4a 0xfe22bec57d087f 0x1b941e48389082a))))))))) (q (q (q (q (q (q (q (q (w 0xa1c31443898dde 0xee41f446ef8516 0x36c0054ac38b4a 0x157422185a6985f) (w 0x34e6109834c8887 0x39269dc4af0a49 0x1d2459d4d3d80ea 0x35062b283849a7f)) (q (w 0x19042a48753182d 0x1ef42e187c08ea7 0x201c39087f88f83 0x351615b87aa9a87) (w 0x96a6a3c49f1081 0x139c41146ad8d5a 0x1a44534d49909e 0x35360dc895c9a97))) (q (q (w 0x2052555c1bd1555 0x145c28c849f0832 0x354608c800a9a9f 0xd2a6a9c2b70fb5) (w 0xd2e183830d03ae 0x43632886710219 0x19c609f889b03ed 0x2cea132c265107d)) (q (w 0x214103489b8cae 0x27c00a810c9aab 0x1f2a6abc4930082 0x2743564d59840e) (w 0x356e06b87da8d5b 0x13b26aeca750f95 0x1f2a6afc51b0846 0x23f45154d618406)))) (q (q (q (w 0xc926b2c0d71ac7 0x24ec3e543258d9a 0x24ee04189a08d9b 0x1f2a4d0c4e70c35) (w 0xabc3294d679192 0x35ae5f087ca9ad3 0x4326b6c075101d 0x307a086c06f00e6)) (q (w 0x1ee26b7c1e303ba 0x8dc2be4d718642 0x35ce04282088afb 0x1a6e32b869b036d) (w 0x1af26bac061114d 0x1af43e54d779226 0x35ee03387749af3 0x353c28b849f0f19))) (q (q (w 0x1efc63588a89a9f 0x213c63488a89afb 0x353e6a78d7d09ea 0x1e1a6beca1b0f71) (w 0x13d442149b99372 0x24343e54d7f8f72 0x279e07f89e69b03 0x145c212849f108d)) (q (w 0x229c3ed4d838a32 0x21026c3c6831b0b 0x18dc4154d89856e 0x158c11e85a69b17) (w 0x88c102423d8876 0x11d43c94d8d8372 0x272c3cb44759316 0x32c3d049cb9316))))) (q (q (q (q (w 0x4fc6ab84909b1f 0x1c6444886ff13d2 0x4fa6abc0c90e46 0x6041034d9180ea) (w 0x84c3b24d938452 0x32fe65f826c9b2b 0x21e650d84e910f1 0x18b2446c88d0b2d)) (q (w 0x365e28783850af2 0x279a39ec1770e79 0x130c24849e789d2 0x22644408a630e0e) (w 0x240e08b6c8987 0xcd45e04d9984da 0x1e3415b87789783 0x36762b285a69b37))) (q (q (w 0x1b92568c54715a1 0x15c54b4d9f95ca 0x2124273881e952f 0x1e3c27387809b43) (w 0x1eec19088489b47 0x369e026811e9b4b 0x1b926d4c37d1675 0x1a32279c4f309de)) (q (w 0x19c3c34dab894e 0x36be0858a629b5b 0x1ee26d8c6471051 0x293c3724db3862a) (w 0x145c20a84f29b6b 0x1a0c4688ae5148a 0x36de2f2883e95cb 0x5aa6dccc4f0279)))) (q (q (q (w 0x340c3c34dbb93e2 0x36f62ac8a1e9a07 0xafc161831302c5 0x35c3ea4dbf86fa) (w 0x370e3418b729b83 0x5aa6e2c3a50721 0x3fc3dc4dc79996 0x247c1e984ca9b93)) (q (w 0xf4e2728a190cc2 0x47a6e3cca11b8d 0x36926e5c005000e 0x35426d2c36b112a) (w 0x1be42144d518236 0x1be608587ce8853 0x5aa6e6c5830c59 0x1a3c2944dcf8ba2))) (q (q (w 0x1a3e1a28d228a53 0x348e320821319f1 0x1d2459c80cf14c5 0x9bc59d4b3980e2) (w 0x25ce4b9829c9ba3 0x28726cac6451b29 0x5dc6394dd384a6 0x3756130830698e7)) (q (w 0x1efa6ebcc4d02d5 0xadc40a4d459a8a 0x157c0b54dd98fa6 0x3776282862c9bb7) (w 0x377e24e84151105 0x25724e0c4111381 0x20726f0c5a303c6 0x20fa6f1c84309ce)))))) (q (q (q (q (q (w 0x230c3d74de5961e 0xc14125829c9187 0x137622684dc9bcf 0x124a228c4510db9) (w 0x1722643c491190e 0x138c3a386e50a9a 0x1c844408b390cb2 0x1c40368c87019e)) (q (w 0x23dc43d874d093e 0x139444045c98ed6 0x1eba2e4c49f0b92 0x15e4520474789d2) (w 0x203c56988329673 0x321e19f8c2695a7 0xdc44204de982d6 0x37b6421883d1bd7))) (q (q (w 0x1fb26f7c63f0c72 0x32b44204d039a06 0x2102656c833107a 0x19ec5b94df18c7e) (w 0xcec600467b89d2 0x8543c34df382d2 0x18e44244df5907a 0x31345e84df78c86)) (q (w 0x59c0b4824297a3 0x37ee03a87e49bf3 0x290a0bcc1790fdd 0x3f43ba4dfd81fa) (w 0x37fe5dc82150ef6 0x3002681cd031039 0x8ec60d4e018ba2 0x381621288829c07)))) (q (q (q (w 0x130a703c23506f1 0x562261c4a10192 0x2052704c379047e 0x1dca705c7990956) (w 0x382c20c878d0956 0x1dea706c5170a32 0x12ac4274e0f80ce 0x2edc4f44e118f52)) (q (w 0x13d43df4e138f32 0x145c2738c689c2b 0x13d43dd4e178a36 0x139c7084e199092) (w 0x12843d44e1b9c1a 0x385670a884e9c3b 0x208270bce1b1c2d 0x37c2d24e1b93da))) (q (q (w 0x382c20b88649c3f 0x219628985170a32 0x1ec44048b451025 0x298c47b8a5e9c17) (w 0x29f252fc0c90ed6 0x29f63b5894711ee 0x104453e4e218192 0x138452f4a7d9106)) (q (w 0x12fa52fc4a11102 0x10841eb886908ee 0x22043b58549110e 0x19c58a44bf9642) (w 0x321e0b48c869c47 0x281252fc35f14bd 0x204c712cb0d11f2 0x297c5d987e51012))))) (q (q (q (q (w 0x17b406484a106be 0x3242508a7c9c4f 0x1c0a713ce2706be 0x297c40e883f1bc6) (w 0x297e06484a10bda 0x38a61b88c871965 0x296c650857f16fd 0x3dc2708a9d060e)) (q (w 0x17b47148a631102 0x79c7138a5f065a 0x38a606484a106be 0x2c8a715c4e10c4d) (w 0x1414618830714e2 0x355c4504b23822e 0x130c5918781103e 0x8e411d8159024e))) (q (q (w 0x297c19685ed1836 0x38a41678e2705d2 0x3a41af85130942 0x355e20b888294bf) (w 0x1dea681c35f1a05 0x4ec03387810216 0x27b44224e27827e 0x13d46404e299092)) (q (w 0x21a443f85ff0f82 0x21dc3db4e2d8ed6 0x38b471447c18f82 0x267a716c5171c2a) (w 0x2fd443b499f84ba 0x22163c688850f12 0x25a2703c33f1c0d 0xdc46f4496990f6)))) (q (q (q (w 0x37ec08588089bd3 0xd7c09f813b00ea 0x2ca65948c009bf7 0x1dea717c54912d1) (w 0x1fcc3f587ef10e6 0x38c62af895c90e7 0x1e82719c1650476 0x53c3c34e3594be)) (q (w 0x38e60ef82429c6f 0x38ee3d680ff0fcd 0x6426bfcd7f1101 0x15244464e3d8056) (w 0x390616887a09c7f 0x1eca721c1451c69 0x2102722ca09140a 0x36b46dc4e478bd2))) (q (q (w 0x108c6cf4db986be 0x1eb43bd84ef00ce 0x53c1eb835f1b72 0x1a0c24f88811106) (w 0x390c1af8e471132 0x386444044ef9c6a 0x1dfc24f8a7c9b3f 0x353a6dcc35f128e)) (q (w 0x7ca721c87b0e32 0x2e446594e499166 0x38d416881e71c97 0x109470c4e4d89de) (w 0x1d344408883110a 0x38662f9849f10f6 0x38d40a2835f029e 0x17bc7268e470bda))))))) (q (q (q (q (q (q (w 0x104439a84da9c9b 0x220444184e1129e 0xaac17e849f0a26 0x3044b581a30aca) (w 0x5141af8db91c86 0x391c2f985ef09de 0x8ec1bc814f02ca 0x386471a82d11c9a)) (q (w 0xd7c0a285ed029e 0x25ae2f78e351c8e 0x38e46dcc5e90bb9 0x79c2f68e4b1bf2) (w 0x13bc4b5832d1836 0x17b42f48cbc9c6b 0x306c71a81670476 0x38d6277896b065a))) (q (q (w 0x38d411982391965 0x25ac27781e71836 0x31aa277ca5f1c82 0x1eea4b5cc6909ea) (w 0x26e252fc775084a 0x2122634c411081a 0x1e42635c78f1c0a 0x21cc3ca4cb38942)) (q (w 0x1d344e08e1490e7 0x270643d88811106 0x1fcc3d685c31939 0xd643ca87f50fe2) (w 0x124c642885e993b 0x217e38c86ff145e 0xa8a62dc3e318b5 0x79c42841e583ca)))) (q (q (q (w 0xbd61ac82f48547 0xbca17bc35905ed 0xdc464342f386b2 0x38161ac887a90a3) (w 0x33a256ac35d15a9 0xd3c6764ce986ba 0x2256322889499db 0x255260bc63d182d)) (q (w 0xd7c64f495586a2 0x309e0b48c26993f 0x2cca224c4790891 0xd6466d4b33815e) (w 0x34a61c08d2899b7 0x1cf26b2c35d1ac9 0xd6c691473d86b6 0xbe61ac82f89a47))) (q (q (w 0x33d243ac63f10e9 0xd3c67c4cf586b2 0x33e63238a66869f 0x73a0b0c1610aad) (w 0xd6434341cf8c72 0x1a1e1ad89728aaf 0xc224b9c3371645 0x2ddc5c044d389a6)) (q (w 0x2dde1ae8ce49647 0x22525c0c3591991 0x18fc509489586a2 0x28e61ae8a389427) (w 0x32924d0c6391341 0x19041a74ca58596 0x33261a98cf8869f 0xfea5d9c35f1765))))) (q (q (q (q (w 0x26f443b4ce58832 0x221267cc811101a 0xe0c55c4885884a 0x2ae648c846508f6) (w 0x1e8c4238ca313ad 0x390660b881e9c6b 0x1e2c3c08bc50f19 0x207c5a287ba978b)) (q (w 0x10946414e43908a 0x2204441889714be 0x297e1508304912f 0x391e2ee8c8396f6) (w 0x315a725c0c10921 0x3936480862b160a 0x2536206894d081d 0x393e19d8df918dd))) (q (q (w 0x2ad2277c4ef1051 0xd7c3c387a100ce 0x394625287a0956b 0x13bc0aa81531569) (w 0x1e34252877289df 0x394e0648a08956b 0x13f45718b9714b5 0xa0463c82aa972f)) (q (w 0x32de1318cb698f3 0x39564b489ed1901 0x25a272bc8771079 0x1f2a430cc3b10c2) (w 0x1ce443b4c3b844e 0x217c4324739982e 0x2b448c8c531052 0x56461e80e10102)))) (q (q (q (w 0x303c4a38c2f0182 0xcac17f82ab0182 0x80c03081c305f6 0x1f2c0c08943009e) (w 0x17bc61d837902ca 0x29ba42fc2cf09de 0x3fc470486581fe 0x20fc42187b9103a)) (q (w 0x170c4b78aec91c3 0x20cc41e88430a92 0x2664270883f1ca2 0x384056884111c2) (w 0x80c17d82ab181e 0x5341a487cb0302 0xde4187885f02a6 0x59c27785ef1876))) (q (q (w 0x1dc242fc2cf02ca 0x32823b8c2ab01b6 0x6f43b848e18442 0x1dc6470830503f2) (w 0x1eb43f38abd0fe1 0x21041ac87710fd2 0x38644144771929e 0x564420877111c3)) (q (w 0x25323b8c22d06ee 0xa44a6ccf91896 0x2f1409c80e100d2 0x30418380f70152) (w 0x7e40de81fb0556 0x21a46508305187a 0x145c391871d1122 0x1a44a6496f987a)))))) (q (q (q (q (q (w 0x1c7444888690272 0xa4634851b0e46 0xc1c07b80a901c2 0x6f40fd82ab0182) (w 0x25ba4a6c30503f2 0x25346d1496f9bc6 0x20a44b788811942 0x228440f494d987a)) (q (w 0x31ac39087191b46 0x1fb41ac887b1102 0x210461e8829129a 0xddc1168771028a) (w 0x1bc467847718442 0x145c72184170e32 0x3dc41488811c16 0x1f400582630606))) (q (q (w 0x814030808100f2 0x38a203cc94f0372 0x1e44938a911caa 0x1e64a78c3d055a) (w 0x1e9c41180c90e05 0x5ac03c884b105e 0xb4461e894f02b2 0x20ec2e1883680f3)) (q (w 0x2fdc5fa8ca31376 0x32042e18c8c8de3 0x1c7443a88690bfe 0x368c6d088a1084a) (w 0x1c8470d46f18de2 0x1bc641486f118d6 0x32439084e7145d 0x213c3d3882308a6)))) (q (q (q (w 0x524378884b105e 0xab41688c3d00f2 0x217c3b88c6f06f2 0xc1a03cc4ef0f96) (w 0xd643f681171942 0x221471087a28de3 0x220c3a684111372 0x20a40ac86f110f6)) (q (w 0x1bc61168221187a 0xaac0de811914fd 0x32846528949060e 0x1fb41bc822102d6) (w 0xd6447047038f96 0x217c37881450e06 0x1f2c1bc822d00f2 0x2f32378c84109de))) (q (q (w 0x1c0e1ac8873022e 0x220c714874d1109 0xab40ac870310f6 0x30341024703987a) (w 0xb2c0b581b919a2 0x1dc616882ad193a 0x1dc443d87191c59 0xb2c15687030292)) (q (w 0x20a41688c3d06ee 0x2c03e81588e07 0x814184811b022e 0x22123b8c1b919a2) (w 0x220c3a68e150292 0x1fcc1ac8e051102 0x20bc423816b0ee2 0xddc1688c3d0e06))))) (q (q (q (q (w 0x217c03c86f10596 0x1e62f784ef0f96 0xaaa378c49f0fd1 0x7e40de811f0152) (w 0x1aaa381c305060e 0x1cec64546ab8006 0x152443b880f0eaa 0x1e1c41985c3121e)) (q (w 0x30441f883d1086 0x46415580e11ca2 0xc1418381f901ee 0x1cee1058ca10e06) (w 0x1f2c64f837915be 0xddc39d475589de 0x3954646473b8442 0x12943cf477192d2))) (q (q (w 0x1e942e187a890e7 0x21cc2a485fb094a 0xde41568e350ee2 0x1d5443d874d0e76) (w 0x1f2c0aa814d10be 0x2104277807902a6 0x1d5607e89e88e77 0xd644198bf3110d)) (q (w 0x2ee44f447719ca2 0x226434187710f46 0x298a3b8c7ed06b2 0x324439c35901fa) (w 0x1dc43d387f30f7e 0x1e40a9814d0e76 0x1d543fa40798bde 0x221c41f85c30f52)))) (q (q (q (w 0x367c415473b8f82 0x1a0c3a68c3d0e76 0x249c43d88331132 0x1cec0a788e08e77) (w 0x21044898a81124e 0x1cee03c885f0bde 0x1d563d18e530f75 0x1fca3b8c9130ee1)) (q (w 0x1e9c064891310e6 0x54c2f787710f7e 0x217c03c873b029a 0xb2c641894080f3) (w 0x13bc3e58e09045e 0x35e239dc079135e 0x29d4181477185a2 0x80c39d829f196e))) (q (q (w 0xb2c4a0816b03b6 0x26bc3e586bd045e 0xa7e27780790ee2 0x270441889ed1059) (w 0x8bc42080a3187a 0x1dcc3488d5e8607 0x337406480d50f3a 0x234409f813d0c2e)) (q (w 0x1d3c3ab8891120e 0x210c2e185fd0eb2 0xc0c0a48841107e 0x76c10280610146) (w 0xb2c4a0816b0ade 0x1f2c35e822f055a 0x1dc461e89af053e 0xa7e2f784ef00f2)))))))) (q (q (q (q (q (q (q (w 0x4fc62986651085 0x15bc06080e1015a 0xbec17f85a50556 0x80c030809100fa) (w 0x56448981811286 0x1e427787cb0146 0xcac1ba8373061e 0x303c6174303853e)) (q (w 0x80c02782fb0556 0xdcc3e589130302 0xa7c277830306ea 0x25040f189628607) (w 0xc0c4c683750c2f 0x199603c829f06e6 0x5ac39dc1811829 0x199419c833d0e9f))) (q (q (w 0xc0c3e585ef06ea 0xf214fc29f09de 0x263430b43038776 0x5ac0dc8a5e8673) (w 0x8bc4d786bd18de 0x91c06f8734867b 0xaac60789c70112 0x80c027856505f6)) (q (w 0x17bc0c0894312ba 0xcf41b983291226 0x8bc0aa8153029a 0x80c0ed8b78867b) (w 0x1af4637816b054a 0x13bc3e5822f135e 0x17bc19c43bb80f2 0x8bc19e83bb06e6)))) (q (q (q (w 0x1e414f814d0f96 0x13bc3e5407989de 0x1e62f68078853f 0x1eda19cce511c5d) (w 0xcf63f5879f1ca6 0x1efa1ddc7550fdd 0x13be3d387f31ca6 0xce619e83bb0672)) (q (w 0x1e12332c1a31829 0x209a3aac835042a 0x5343cf87850e3e 0x1ed238fc1450292) (w 0x7ec205475797d2 0x1f0607e82f48ee3 0xe1242fc0f709b5 0x13ee27c84fb152a))) (q (q (w 0x21ce40d8e411045 0x1ce641e87391081 0x1ce441c871f1069 0x564098862d0ade) (w 0x1704116820b187a 0x6f453f832d1652 0x329415580a91292 0x328465e8ccb06ee)) (q (w 0xcb414f82270442 0x2b5c316471f80f2 0x1c0c5cb84fd1576 0x2a44d6871f029a) (w 0x332c65285db0556 0x89c65e8b291942 0xa7c19683770442 0xb3c723470380f2))))) (q (q (q (q (w 0xcb43818c1b18de 0x2f7c638470380f2 0x1c0a38fc9af045e 0xcb414f871f0bda) (w 0x89c39d470380f2 0x1ce638189268e3f 0x10444dc8e210ee5 0x226446888831142)) (q (w 0x26e243acc3d1052 0x1e8c44180c914fa 0x1ce461e88751056 0xcec116837890eb) (w 0x310c38f816b10ea 0x21d6381829f00f2 0x26e427089b51b99 0x220c28b88970822))) (q (q (w 0xcec414889911a2 0x1e4621871f02d6 0x1962442c703053e 0x35406784f300c6) (w 0x3f45048d83027a 0x1fcc3df878d093a 0x5144428829093e 0x23443418875029e)) (q (w 0x13ce38187391132 0x1fb406486831c89 0x1e9461c879a90eb 0x138443a87910f2a) (w 0x305c4f1856f0c5e 0xcf4388820b06ea 0x54c341814d0776 0x1dac43488770b82)))) (q (q (q (w 0x310c38f88d506f2 0xcf4319865f0776 0x22643418153029a 0x5340a984ef1ca2) (w 0x1a0c14f807909e6 0x13ce38187391132 0xeec2778e2f0679 0x38bc4508784867b)) (q (w 0x30f444c88d110c2 0x220c20f88e28777 0x15342a7897b0b8e 0x20d4422882b0f12) (w 0x21a469589690776 0x1e321ddcc3d0ed6 0xeec423882f1142 0x5ac0e3833d0292))) (q (q (w 0x22644688683187a 0x71c0a68338838f 0xab416582d1059e 0x1ce444c868309e6) (w 0x127c41541c78e06 0x219465c42d1908e 0xcf637887f28673 0x5aa0e3c5ed038d)) (q (w 0x171c3b143bb8e3e 0x13ce0b6898889df 0xeea2a6ca090f6d 0xa7c1178bdf18ca) (w 0x17bc03c8703038e 0x71e0c0804e80f3 0x2f3a14fc2c5119d 0x2cec3b243bb80f2)))))) (q (q (q (q (q (w 0x22042768d0714a2 0xd641a987e28a9f 0x139c38a89a08de3 0xc2419a8dc68e07) (w 0x1c7e03c87fe8e2b 0x371a39cc2631535 0xc1a0ddc7150376 0xafc63047159236)) (q (w 0x8a45f547638586 0x2196105804e90c3 0x196c3b281d3182d 0xafc23b86e515e2) (w 0x1cdc71788870586 0x220420e842110f6 0x1ffc419849f1642 0x1fe243ac3bb00f2))) (q (q (w 0x141426c47478e8e 0x1c5619b8714910b 0x1d9243ac8751079 0x6ec187818110ca) (w 0x1da0ddc1bd0612 0x1b943338ddf0846 0x4406786590ca2 0x1d946df836e80ef)) (q (w 0x21ec368808d0846 0x108e43a8840811b 0x25522a5c54b058d 0x2d12333c35112c2) (w 0x200c3d7849f01fe 0xe2c36e486586a6 0x2c3458780d5019e 0x138c383883f10eb)))) (q (q (q (w 0x2264468851709ca 0x33c1d186dc912f 0x20dc5868b0f01aa 0x138c5908707112e) (w 0x2264468851709ca 0x225e01f87c7093e 0x21361a981bb1099 0x21d41a981bb1075)) (q (w 0x1c8427184e5109a 0x2264383803f1102 0x225c3ff849f06a6 0x6ee40e85ed00f2) (w 0x2202426c05715d5 0x7e44b148979bc6 0x238624f88969143 0x1ee422980ff11b1))) (q (q (w 0x238438a8acf107e 0x17b424f81bb0776 0x36e06d82aa8377 0x20320ddc1bb1039) (w 0x292443a87eb1a7a 0xfc5878387160a 0x1fc42e480e48e2b 0x1c1c3418715106e)) (q (w 0x104427284e309c2 0x22046f188991642 0x6ec49387cb093e 0xe8c22745c98846) (w 0x20dc2498491071e 0x1dc072438f961a 0x1a0c43a87f1089f 0x139427188990e0e))))) (q (q (q (q (w 0x79c01f87159102 0x236422787ea91b3 0x1c1c27184e5071e 0x22644408b210d06) (w 0x249c24f81e7007e 0x113e2f685c90376 0x71a2e4ca470709 0x34f440941c78456)) (q (w 0x18407248d995a6 0x253646c890f8c96 0x1fb43418b0507a2 0x13842118897089e) (w 0x1c1c43d87190a2e 0x6ec1ab87cb1132 0x25862f6849f00f2 0x139c381836317ed))) (q (q (w 0x1f8c3f887f50b86 0x127c1b1c89706b2 0xdfc1f289d28e07 0x2b4c44bca49080e) (w 0x25be2088b0f070e 0x1840468cb50f15 0x1fb44b7880301ca 0x1a0c38384e309ca)) (q (w 0x70c44c88811106 0x249c211870317be 0x6ec2278961093e 0x2bd41e8408d80f2) (w 0xe0c21685c88377 0x2362f6808c885b 0x113e11581810405 0x264a046c08d1039)))) (q (q (q (w 0x26f2381c87b0da2 0xeac2a7478b9a2a 0x1d34441878b0bf2 0xafc3b2820f041a) (w 0x153e43d86d106d6 0xc3c2a78c77091d 0x1c1c1e680570612 0x1134458800b1132)) (q (w 0x220427084d909b6 0x3284186454f8f96 0x14402b81c717c2 0x22823c5c009172a) (w 0xab40dc82ab0302 0x98c05688ef061a 0x1c7c26c800b107e 0x234465830f0846))) (q (q (w 0x13845f88a989143 0x210c465830f1142 0x108c1dd854f0f16 0x2a621ddc71f011a) (w 0x20fc421854f8b86 0xeee24f83ba8e3f 0xe2632d8389101d 0x20343db807515c9)) (q (w 0x130401f83cd0712 0x2d0423284690dea 0xc3c3b2820d00ae 0xb0c00580570612) (w 0x136c38188b1057e 0x226427083d709b2 0x1f2c3ff88811106 0x1e404683bb0f8e))))))) (q (q (q (q (q (q (w 0x18941df4389893e 0xe144c78d9c877f 0x136c582845d079e 0x71c00583bf09b2) (w 0x232c198816b0456 0x2341dd838917be 0x34143b241c78846 0xeac2768a510cb6)) (q (w 0x1d7c15f82c30bf2 0x220444189ed0e9a 0x20fc49385c310f6 0x1e40e387ff1086) (w 0x49c1a34389893e 0x11a42bd8c7909ee 0x26b423286270c56 0x36721ddc4e10c22))) (q (q (w 0xaac2e48191142a 0xe8c1dd80b308ba 0xf5c20884c1091e 0xa145ab43bb889a) (w 0xab472583ba8b93 0x138426c8703089a 0x2343ff88811106 0x108c1c488990e0e)) (q (w 0x127c03c81c706ae 0xeee0e3892686af 0x5ac62783430269 0x113c053813d165a) (w 0x70c00580610102 0x1fb440783cd081a 0xe1c26d84d9071a 0x1924234868c8f17)))) (q (q (q (w 0x1f1e004803f08ca 0x2ba40308d170dd5 0x1f1c1e783f1081a 0x641c387eb019e) (w 0x1e2c2268491091e 0x2c14226848f0746 0x10441eb84d909b6 0x220c341870709c2)) (q (w 0x2f7c1dd88991102 0x108c1ab8389093e 0x3d2046c1c7011a 0x3d20e3c3b1076a) (w 0x2040fe894b0606 0xaac3d081c7081a 0x1fda0fec2ad058a 0x17b4046430397aa))) (q (q (w 0xd5e11585a6811b 0x1fe21c4c98f080d 0x1ffa1ddc35310ca 0x2f9438f88431ae2) (w 0x1c7e04680790226 0x2384005810f0775 0x127c04680790e3e 0x127c40e807906c6)) (q (w 0x201c27a87ae86c7 0x4543788d7e8e3f 0x170c4968b2a8f17 0x210c3f687ff0f72) (w 0x1e2c0058111107e 0x1e41b1849f1aa2 0x21d43db4363811a 0x207427184e90f7a))))) (q (q (q (q (w 0x220c1eb88990e0e 0xfc08983bb1102 0x44e04680790016 0x20fc3dc84e91791) (w 0x3dc089810f103a 0x2346a8849f011a 0x1fc446c87148227 0xe3c3258ad3106e)) (q (w 0x13401f8c33103a 0x1c1c341808d024a 0x220444183d71132 0x127c08980790de2) (w 0x13dc4a687ec807f 0xdfc1d0846d07a2 0x1a0c1c3839f091e 0xf5c37888990e0e))) (q (q (w 0x1a0c46c87ec824b 0x49444b88990e0e 0x48409388810f96 0x10441b186110012) (w 0x23401f849f1106 0x108c08980790de2 0xf444874121903a 0x49644b839f06fe)) (q (w 0x204c072806f00ed 0x1fb46d7812515a6 0x2264383868309c6 0x220444183d70822) (w 0x2409081e7103a 0x108c01f86f1093e 0x1d9201fc11300f2 0xc3c1a3837d1ba2)))) (q (q (q (w 0x18ac18183a30af6 0x26b4234848f0c4e 0x283426b8aad089a 0x13840058055022a) (w 0xf5c20888990e0e 0x31b203bc8811106 0x1d9410585a7169a 0x18ac247830f0606)) (q (w 0xe0423e844d13a6 0x1f2c5918abb13e6 0x1c1c2088b0500ee 0x220444c888309c2) (w 0xfc211808d0de2 0x1de089807906c6 0xaac0d18a150b4d 0xab405480af1666))) (q (q (w 0xe7a08ac7ff0e06 0x486227840d03fa 0x1c0c09080610279 0x4545ef81c30ffe) (w 0x1a0c2088b0513e6 0x220444c888309c2 0x2a405280b10de2 0x3dc03b8009015e)) (q (w 0xd8c01f8423011a 0x192a01fc11300f2 0xfa02ac055009a 0x210401fc5ed093e) (w 0x23622b845080ef 0x922058c3cb13a9 0x6246884113834a 0x4861ec8426822b)))))) (q (q (q (q (q (w 0x2e52092c9ad13b1 0x311a0fec0090236 0xf945564303892e 0xf8455d43478706) (w 0xf3450684da86c7 0xe3c5ac800a871f 0xeee27e84fa8743 0x26a2228c2c51129)) (q (w 0xaec3d044f78d8e 0x1b1e4e6852489f7 0x1bc61c1845b13e5 0xf4238ac4a50f31) (w 0x69c01d478b800a 0x2d5201dc5a70782 0x17944ac47bd837a 0x20de21886a68f8f))) (q (q (w 0x1f42432c1b30535 0x13ec3ed48759396 0x18f431a88489143 0x13ee27d88409163) (w 0x236631a8637108d 0x1c34470c10b0991 0xd6456348ef940a 0x33244838ab2921f)) (q (w 0x7da493ca191102 0xa6a350c1770d42 0x20f215cc2b902e6 0x22c4427494d8c6e) (w 0x258631a88409163 0x207a4b7c8bb02d5 0x20624bdc809082e 0x1904420498d9a7a)))) (q (q (q (w 0x19043fc49938ffe 0x33dc40049a19046 0x8c410349219242 0x270647a813a9377) (w 0x2bba4e5c2310885 0x191c40049ed86fe 0x18f44084a158c86 0x18f441e4a2f902a)) (q (w 0x18f440f4a5f9082 0x18fc4144a6f9046 0x23840858b0094eb 0x18f441a48e186b2) (w 0x22744004a7d9072 0x29fe2f487d4913b 0x1ee2540c35119d5 0x23644584a91951a))) (q (q (w 0x1ffc31d88429163 0x2a6654687b091b3 0x2ace3c281770ef1 0x38c2463c261118d) (w 0x2aac5894abd82ca 0xc244638306958f 0x2b4e0c68b4a918f 0x2b1a572c22b1a01)) (q (w 0xb92466caab119a 0x5dc3ee4ac7828a 0x362c4184aeb906a 0x23d46c84aef9bee) (w 0x1a410e886691eb 0x5dc06388f495e3 0x23d63ed88330f42 0xcb46008b2918b1))))) (q (q (q (q (w 0x2c4e28c88289603 0x2052591c6ef02d5 0x370c44c49bd937a 0x28a41f28a6a9657) (w 0x27525a2c4370b4a 0x181c57a4b4b964e 0x28a257ac43713aa 0x32447d4b4d9482)) (q (w 0x1c1c24948fb8c62 0x10dc0588ae096af 0x2de664288328163 0x1a1a5cac22f0f95) (w 0x33bc24a468782ee 0x2f160b68d58972f 0x2ec429c80611892 0xe3420886f30e5a))) (q (q (w 0x23e647c84948a73 0xf025e4c38d0929 0x1f4a5e6c0250036 0x2ef43ec4bd5977a) (w 0x2f965de879297c3 0x2fa661485d914ed 0x27aa5f5ccd3127d 0xdc43078be90a42)) (q (w 0x167c3634be986f2 0x2fa61bc8be90ac2 0x2fce1ba8d291399 0x12525e8c37117a1) (w 0x20cc29c838d0e0a 0x14e62a3844d101e 0xd240f185a313e6 0xdd42f3837117a2)))) (q (q (q (w 0x14941c185e919be 0x5340a98bf31852 0x14e4245434997d2 0xd242ec828d0c1e) (w 0x54c66f83750bce 0x2fcc2928c290bd2 0x224409f434997d2 0x14e63188bb10dee)) (q (w 0x2fa45f989bf0691 0x16841a389d48693 0xd2430385230a3e 0x33c21a4cdb70b56) (w 0x148e09f86810de6 0x179c3188c49101e 0x104469b82e119be 0x17a430483770b4e))) (q (q (w 0x2f4601181928e0b 0x1f2a5a1cb43040a 0x168c5bd8b430e0a 0xb7c2f385e906ee) (w 0xd261a4860905b2 0x64c0278089040d 0x1fac1298be08e0b 0xf1c3db4b438fb2)) (q (w 0x18242d143c78fd6 0x2fa60eb81db06f2 0x2fa46618a651aed 0x179c0c98023040a) (w 0x35da011c371189a 0x2fa40b581c305b2 0x3134011804f0406 0xf1c3cf402386e2)))))))))) (q (q (q (q (q (q (w 0x19f448f84c8878f 0x80c692820497d3 0x20242298a9897e7 0x31cc3ea4a99902e) (w 0x114c5484bf59036 0x2fd65fa88431523 0x19f436289a914fd 0x20943cd8e530632)) (q (w 0x36dc25c83710f66 0xc661a4814d02a6 0x29fe09d8a0519a9 0x31dc1c68a8d0f6d) (w 0x131a5fbc4531532 0x91c2708c0d8786 0x125c1c38bf7137e 0x247c47b8b0d092a))) (q (q (w 0x179c53f867d0cfe 0xd241b8863108a6 0x1f9a53fc14d1b6e 0x337a18cc3490632) (w 0x54c18c8a7f0bd2 0x7dc1fe8cd28633 0x29fe31888ed0de6 0x18c433888f519a5)) (q (w 0x247c3958bf491eb 0x18c409f867d0cfe 0x23dc586896497eb 0x18c409f893f0cfe) (w 0x2ec45fb881a9867 0x334c48f86f314fe 0x4fc338867d0d02 0xc9c6eb4a7f8c62)))) (q (q (q (w 0x2ec618c837106ea 0x125c307854717e9 0x192c3bf8beb1866 0xa1408f8dcb009a) (w 0x25645b68309194e 0xdc40aa814d060a 0x16ac2f48cdf0692 0xde410581531b6e)) (q (w 0x24f40f94beb8632 0x1e025fbc631127b 0x13843808c3380ce 0xe1c1e18af5137e) (w 0x1dfc624840d0816 0x2fac0d78bf700c2 0x5545d883790416 0x36dc2f48cdf0692))) (q (q (w 0x179c18c8b9102a6 0x337c53f4bb18f96 0x19c45fa8cd294ff 0x10442d485470c62) (w 0x307c70f877f14fe 0x337c6db81af16f6 0xb641bb837312b2 0x5343e58bb105be)) (q (w 0x17a41a4837102aa 0x54c6db85ab0632 0xc6411780228633 0xb644ac40238bd2) (w 0x306a18ccc1b065a 0x2534421434994ca 0xc640dc8348929b 0xd26034813e8633))))) (q (q (q (q (w 0x146a53fc067027d 0x2ce25d8c36f11a6 0x1ec2064b39887a 0x14641ee859497d7) (w 0x2fd620e87190e6e 0x2fde20984e50a31 0x4d2491c92307f9 0x3f409e4c1f814e)) (q (w 0x311e033893c9873 0x11b6236809f0db9 0x11c00b819916f9 0x4f40fa81f3012e) (w 0x9dc44886a5027e 0x2dbe2bd8b6e812f 0x1b641b7809706d9 0x2df60d981f4812f))) (q (q (w 0x3652629c1d90381 0x1d9c1fe4c5986a2 0x2a023b3c4170a36 0x19745bb4a818642) (w 0x85442c4c618cfe 0x3284601485986be 0x256c2074c0382d6 0x2d7608c8b5c92b7)) (q (w 0xb9a634c4bd1459 0x114c4f742e792da 0x31ae6d887fe93df 0x31be12980fd1ac9) (w 0x2c3a638c2531ac9 0x3fc4614c738e0e 0x114c26648c38216 0x31e6143862a98ef)))) (q (q (q (w 0x1ffc640c6451079 0x13de27b8b889907 0x13325c4c22b0f95 0x184243470d8e1a) (w 0x3216123840b070e 0x12525d2ca691749 0x224409e4c2d985a 0x248c1a446f78dee)) (q (w 0x792491c63100d2 0x12e20580930096 0x323604782db02ad 0x285441586450ff5) (w 0x1fcc32087e2993b 0x1ccc4db8896993f 0x26fc27e843711d2 0x26de46c892b1242))) (q (q (w 0x16fc40186411095 0x1e9a651c44d08a6 0x2dc07580c101ea 0xd9c0958495055a) (w 0x1c3c36c867911ee 0xc540808b310e26 0x1ffc31886410f7e 0xe1c4d0850b09c2)) (q (w 0xecc69b820b076a 0x23a428484fd1492 0x24ac21b88d9137e 0x1a0c50d40b79242) (w 0x17b417a87df0d92 0x1efc42583150202 0x328c12587ff0c82 0x268428580b708a6)))))) (q (q (q (w 0x13f452483930a56 0x23644df88e90a12 0x2de490892b086e 0xc245b68a0d023d) (w 0x327c490892b086e 0x189430f850b016e 0x23644df84fd136e 0x312a075c9211256)) (q (w 0x3ac42681c103f6 0x15ec52483b31a6e 0x13f428488e9136e 0x24ac4908437137e) (w 0x1dc40e040eb91b2 0xd9e0ea884d07a2 0x2364283850911ca 0x183c0d28b228727))) (q (q (w 0x167c2ce898f0baa 0xf8c5a6459d83aa 0x16741b3837f0af2 0x1c3e46c8393193a) (w 0x15e42d08601157d 0x23642928367193a 0x16762ce88d88ee3 0x6a40d2864f0c1d)) (w 0x924218842b03f6 0x1dc42ce8c9d048a 0x3ac46c81d50e1e 0x48b)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289410566),(17,1121528813467476097),(26,62870636635062723996123271),(29,4888635183947949998675866315522182),(31,74961887142613322904313953),(37,586846450401634976841080094856),(39,96768768655499),(42,1035941724151701638),(59,9150620989088540393569),(60,136352395354240),(70,4243124977508542398470),(75,130870942632534541668311054),(81,16174817343),(85,846779544618852499),(88,75264524637605818181296335),(91,74962403800106310944432187),(95,121508719665298),(109,6789226075724599992467),(111,1085482423054205080),(113,12215058583),(114,157236270161934),(117,1117011468736790657),(134,27203745788116975902408719),(137,8855301948225745158288),(138,7637789816663504404615),(144,32946770737707701399781392),(145,123709286916303),(146,76473487395741841732763794),(150,47189460052425859839010432891090083866),(153,7674777888649368436870),(176,911232676960712175905661231149),(177,222104838832168),(184,31131758528153741401669642),(188,8855274904080005603375),(190,10847144907794660253719),(212,128104850071694),(217,2176963526717933445159),(218,1697298636805591089158),(221,8892375598502281568394),(226,869295894830604426),(227,7416487435122425118868),(231,37782510927659966860296221),(242,130302598029450),(254,1089991519904424075),(256,792729753094307879),(271,33851841631294956146851856),(286,1121528812259319953),(290,539807146760501824793917653121),(291,1085491219147604166),(294,17833685210871661313736710),(296,93694038682141518159069203),(306,102816619585650),(308,851282596369686674),(335,36574175471422335386771481),(337,1080969473349263407),(348,93696215596104448922165270),(350,11806492703664504217625),(355,36269877760486248263516184),(360,1117024664016519257),(366,62871780364736984255660168),(371,74960485208106159719006360),(377,1414163272303001642),(378,1414163272303001626),(379,1414163272302936090),(380,576493191252230170),(385,123709822804049),(396,626472924439766858985140256943),(401,14905532195049333653533),(402,37478951172067865624117276),(412,36574249204322996418953230),(414,1117015865373171770),(419,1090001416717295821),(420,1288072928298188817),(421,76169411027718040785748122),(422,68723839295536),(423,66524816007216),(426,105565600006207),(427,1085495067505189033),(433,73148129640482377926557899),(435,8043717278673002700971),(440,139104932995265),(446,222656742391880),(452,1085484072322023622),(455,990912328505090187),(457,557139818873667598791734550657),(462,72846340956976084891861126),(464,8117553795113699328134),(467,891425031574052344718489354278),(475,119861331747017),(476,132506990485680),(477,1085494518890602715),(479,9335137990317962666160),(482,27506161805062804009533446),(483,69520097519281709097910314),(489,4722803382066447106074),(493,37782510927659966860230685),(500,1139540462124204220),(529,9150666050926625685601),(531,29017319088589939268976656),(532,33853022367048455967801360),(534,76473708761179823164465352),(537,1121528814205788361),(543,132505379938449),(545,1085494517279621265),(547,1139516821147631786),(548,8855450582408893153424),(551,1085468127255675049),(552,11806461204855794294809),(566,28110587807869520008265734),(570,1116992773347090489),(579,396355254276530190),(599,123709622419609),(600,136903761952921),(602,132505110650929),(604,119857236893723),(605,136354274680984),(607,2596455474971368998528150712025150),(609,576514084724785177),(616,9003105606939358675099),(617,8154375214670621786268),(622,990912328102002771),(630,1837537373954220104),(631,299616854830509825973505589292),(633,837765747488931879),(635,35063091929821754662772762),(637,136349642858551),(647,139103053611165),(654,8892267494516890919078),(657,8485862605311453609998),(660,14353179240691772743718),(662,1859767),(668,4759723885764450369550),(669,1085489020795486384),(672,128106460790951),(677,2434168958625181997713866424156184),(678,10552573523844911292438),(679,316950433453550340663233151036),(680,7626495532557135621407211329585192),(681,103916399558813),(683,576493741612023834),(684,213858971246598),(698,4132561606655254822952),(699,7464233779847732961745848897241160),(702,1121528812594897041),(710,316949224232501751111798472760),(740,139102986346675),(741,7504798598752878630140239046606888),(750,9335169527061367193780),(753,136355885326525),(779,76171477306276164662591656),(793,28455206974),(804,213856219643910),(805,1035941727305842822),(806,216055242899462),(808,218254266155014),(809,213308745809960),(810,34456525915544702910005266),(811,222652312666118),(812,224851335921670),(813,224853617901608),(814,3449143),(815,3481969),(816,576514084792041534),(817,3547451),(818,8597020504648110669993),(819,576496490189807633),(822,3350805),(823,3449113),(824,2287607957414765314062),(825,3416349),(827,3514653),(828,3547421),(829,38689205305889983960424462),(833,3514655),(834,19261292606),(835,31131869222130632009891854),(836,1139516821147631770),(837,28992077886),(838,213310893555784),(839,1139543208688459933),(840,224854087524358),(841,162181455118376),(843,3186987),(845,2140020494574620327942),(846,3383599),(848,38689426536200734379425806),(850,3547439),(851,9335174029560409325768),(852,3186995),(853,17531416866987303042629638),(854,34456525915544701768908806),(855,3350835),(856,3383607),(857,18136064257745605194104854),(858,153521189446297461233054695446),(860,3547447),(862,1085473625686343855),(864,3350841),(865,11843327642267988451354),(866,3416379),(867,1013430327178821832),(869,13872496542762679066649),(870,932347939015188526),(871,136355885244595),(876,3547457),(877,3187015),(878,3099395317538511470598),(879,846851936420352986765297573964),(880,220457719136328),(881,4464634540575601393744),(882,224306009833544),(883,3318087),(884,3318091),(886,15906513073),(887,139104060121269),(888,1094495670428672206),(889,3481935),(890,3514703),(891,184172358615054),(892,837769592356388891),(894,186368428949510),(895,3383639),(896,4243165518151660650518),(897,626464155521392690510996947000),(898,569514684466392652439331405958),(899,3514711),(901,3383643),(902,1292583126337929242),(904,3514715),(906,927825094242934862),(907,11806479192865622130736),(911,9298023790046486437952),(912,563003285842886718),(914,222659225526348),(915,1000367381845531651190460612648),(917,3449191),(918,3481959),(921,132506990485703),(922,76171477306276165937881288),(924,76471457997163262328856714),(925,6863013050920530706601),(926,4722830383871055749134),(927,2810167),(928,3416435),(929,3449203),(931,8043645193034236928064),(932,222654258888719),(933,76171477306276165937889480),(935,6863013053119621095596),(936,38690090862204860565749816),(937,7627097171416228316220263823319101),(938,8855473062466562695215),(939,9150593952648576835612),(941,309521584107542002496432513086),(942,96718788228421268221132829),(944,25569525822),(945,299614435835041842712264810553),(946,576496490592567344),(947,38689795628726339617996814),(948,12215238719),(949,28186771518),(950,95669055742107),(951,38689869442725882091921470),(959,113259361722383),(965,119860459298951),(990,69520134529876093897367686),(992,1414163272303001629),(993,70374650331191),(994,1085495068646342832),(995,9187325328253854843050),(996,1008906383766847551),(998,1080959577744744497),(1051,626472924366124016022131957964),(1062,114363102224523),(1064,1139543762806513837),(1065,12322934004627232383050),(1066,14832836817),(1067,113813011112078),(1068,1360149213027319825),(1069,3383583),(1070,2629919),(1071,120960977551387),(1072,810745251450986512),(1073,562985691710357533),(1074,6287700499530611340955791393120278),(1075,4722659247634971279374),(1076,3449209),(1077,3088705),(1078,316949224343213728106862280752),(1079,1008908577555570715),(1080,188570405093390),(1081,911198831170329092483483123760),(1082,9150449851754151936057),(1083,13872496542763753201752),(1084,4722803382067185246237),(1085,27717009470),(1086,38690090808142421100380185),(1087,4722911482202137542712),(1088,576514084792107070),(1089,576514084523606078),(1090,1139531116342124698),(1091,4464634545523806371902),(1092,1117024664621293736),(1093,977397681265098894),(1094,4722875446807511941168),(1095,116562259992721),(1096,3547423),(1097,91277699689437103546294314),(1098,1441214007528063023),(1099,74962293182698311858643142),(1100,28723642430),(1101,19646963250823611354791942),(1102,8855301932278463569979),(1103,114363101986887),(1104,100065759666233),(1105,12886392895),(1106,12885418039),(1107,19193585678),(1108,1585337445699559504),(1109,1094477525801844870),(1110,1013423728900579470),(1111,11437526296992653131814),(1112,138555110064257),(1113,166580172570638),(1114,157233853964302),(1115,139104596893867),(1116,2629947),(1117,1121502422705234089),(1118,8154325639884241059904),(1119,7626978365443625745080110658600985),(1120,1918682085339187970058),(1121,7084400972809869197339),(1122,106115288629401),(1123,8965964399368870363290),(1124,842269349062525062),(1125,6936818045462168944774),(1126,8965964399368870273158),(1127,36574175471422335386845231),(1128,3514721),(1129,2892097),(1130,139101174472872),(1131,102814874558598),(1132,16913006721),(1133,2580767),(1134,1008911882130563130),(1135,1008926176184377434),(1136,3394610782212584554510),(1137,3099395317540793450536),(1139,1013431426891784399),(1140,139103322218696),(1141,1139531116141191322),(1142,3481903),(1143,414381199000559638),(1144,2629943),(1145,102815746965565),(1146,38219483505850801830627760526283948046),(1147,3449175),(1148,157785422086166),(1149,581012735140249625),(1150,10588710352276196573206),(1151,100065961238662),(1152,139103053766856),(1153,1117015865104736310),(1154,2892119),(1155,3416445),(1156,9150593972441799458873),(1157,869293696008708268),(1158,106114953126063),(1159,11806492736650255753272),(1160,869297544769192109),(1161,106115557187752),(1162,11806479223652350410805),(1163,67706745750898610778406958),(1164,986403780940742794),(1165,842273747645841542),(1166,1139543211977187537),(1167,3416411),(1168,136355549544577),(1169,4759620302422661054481),(1170,138555109933185),(1171,316950433453469273119349260348),(1172,136355549806721),(1173,136354475802753),(1174,1134992872366907451),(1175,8486340029205837258813),(1176,138548934615101),(1177,8892344067255361183910),(1178,13208413754460270542886),(1179,1008926173768187931),(1180,842269899086766219),(1181,932341341543014539),(1182,2287612463763440189454),(1183,216198623187353614),(1184,9150670557827942449320),(1185,869295345141883022),(1186,1035930179346415643),(1187,70372905107470),(1188,869297544702107818),(1189,132505715417264),(1190,16913399937),(1191,1135030266030686301),(1192,1040445877024571527),(1193,1116994424628682904),(1194,11806492703664302841873),(1195,8892393620597305336007),(1196,8929070911221921120426),(1197,981898531508961418),(1198,1135039612819210412),(1199,9298244482376448442537),(1200,16644055165),(1201,76171477306276163790143656),(1202,8486484158686758821927),(1203,103366642786347),(1204,4722911475605067776056),(1205,76169927396920719559073873),(1206,102816753819802),(1207,9187347846801613250732),(1208,6899915548466227757198),(1209,1139543761330069661),(1210,842270998531358858),(1211,132506252378321),(1212,1918659564040838266886),(1213,8855419053355559501905),(1214,96718788480624496822640688),(1215,105561236906039),(1216,136352327213111),(1217,828762947891413043),(1218,936862532081139847),(1219,13651153631026661179442),(1220,837765749099577482),(1221,1116976274834137143),(1222,86446461225628508497600559),(1223,132505379938511),(1224,13023977843318680387640),(1225,16644571265),(1226,1139531116342493384),(1227,1117027414004408500),(1228,990912328639144083),(1229,139104060407989),(1230,130303873360014),(1231,869297544702107822),(1233,788221204657979531),(1234,9335169527061367455956),(1235,76473708765677925569241291),(1236,11585073225236054728730),(1237,96768432914478),(1238,134706416476306),(1239,1085473625686335657),(1240,1085481323139809415),(1241,1103514961828012178),(1242,1035948324778795213),(1244,1080977169931051089),(1245,1085463728604979342),(1246,9298276038911934242894),(1247,1085491220020134095),(1248,2287648496958237261846),(1249,1139544860908855483),(1250,13577871088677286715472),(1251,69520577260741613749321862),(1252,1080943079768596527),(1253,1085494517279613073),(1254,123709890977992),(1255,121510599155912),(1256,114912791191690),(1257,9150670557827942711496),(1258,136904298930380),(1259,13872528070710124806169),(1260,1139544862251253964),(1261,1094477526070542490),(1262,869297544030929050),(1263,9335169527061367455961),(1264,9039899997201130422428),(1265,1139544861244612796),(1266,819750799357165583),(1267,38689205305894382006935574),(1268,157234323734553),(1269,1135039612819579088),(1270,1008927827197239452),(1271,4722884447410435112986),(1272,139104597278893),(1273,990912328639299788),(1274,170978219048974),(1275,252231819058135054),(1276,11806479192865823457309),(1277,4464512927989479342120),(1278,138554371711148),(1279,1139544861982597307),(1280,1121528813870252208),(1281,4722803380417381056534),(1282,157236270161942),(1283,134702725243050),(1284,157234122432534),(1285,544988887400448062),(1286,114363102093451),(1287,396361851346272270),(1288,48383209693210),(1289,1585333595798102089),(1290,131954281291873),(1291,576509135513174038),(1292,27918336062),(1293,157236270129181),(1294,576493741612089370),(1295,1747432393037717551),(1296,4722645736836559159318),(1297,4722911452513108901913),(1298,114363102478471),(1299,1085491219147604103),(1300,1035942277397692616),(1301,19193585690),(1302,130307229155533),(1303,1117024662808698958),(1304,936862535235461255),(1305,1139547611231781084),(1306,1558296054712582203),(1307,986403780672577675),(1308,170428060852274),(1309,1139544861982859477),(1310,106114683740217),(1311,869297544366366874),(1312,1121528814205984976),(1313,1288072928298221585),(1314,1585320401054597185),(1315,76473708761179823231574216),(1316,981899081869263046),(1317,1135039612819472588),(1318,27447713802),(1319,1842129481918169098),(1320,1842040971433844776),(1321,95669055742095),(1322,576496490592534576),(1323,1099011912359174291),(1324,1085473625149415592),(1325,1139540462862344379),(1326,5132046386646391757549858316468368),(1327,16644964481),(1328,235849405120534),(1329,70372905140246),(1330,136902151184556),(1331,576496490592567352),(1332,8486439136441965019275),(1333,69521278345119850548519112),(1334,8486484172988263006408),(1335,1117024663614005338),(1336,1139531116543705242),(1337,1139544860908806301),(1338,15033442425),(1339,132504104632497),(1340,544980639049523214),(1341,114363101405199),(1342,1117024664419311718),(1343,1288063581442719761),(1344,96718788498665283812450333),(1345,309521583996843517607345029160),(1346,30830486416546749686562822),(1347,1089992070801252557),(1348,120960977616923),(1349,9335174027361318961352),(1350,1558314196654506013),(1351,132503232192657),(1352,1558331241366708315),(1353,1504253408134668358),(1354,1135039612752502985),(1355,130305953980587),(1356,104581381537576552160452686),(1357,9334894772295564476554),(1358,1139516821147566234),(1359,1139544311085883549),(1360,986391685037965469),(1361,1089975025887764626),(1362,8929066404872709161106),(1363,38689205310393583587770390),(1364,842274846687944858),(1365,846779546028187787),(1366,1089992070801293514),(1367,8929215044004196466834),(1368,1540287703315791951),(1369,8486322008206566809616),(1370,1116976280135999504),(1371,97318457401499),(1372,8929210533253850742922),(1373,8929215044004196499660),(1374,1135039612752101545),(1375,1139544862318362829),(1376,188024206442515),(1377,1139543212715114672),(1378,103916265373864),(1379,74960522092585459421347997),(1380,1139547609687875765),(1381,75264561540101164989128888),(1382,1139540462862180509),(1383,85768417288283),(1384,132502963167313),(1385,1040428282691068039),(1386,157233853972505),(1387,130306826453197),(1388,986403230916870298),(1389,1139544862318100653),(1390,76473745663681217957617864),(1391,869297544769167533),(1392,1035947225267167434),(1393,1089994819580321997),(1394,1085463728806281351),(1395,69521204522110359302250644),(1396,103375185313602399072010312),(1397,8855473083357954695207),(1398,14020088512500852293692),(1399,138554573062273),(1400,38689795547648900397711377),(1401,8929066404873044705419),(1402,9187564039927175438539),(1403,9298280541962209190092),(1404,157236270161975),(1405,623996742093014351363391946894),(1406,1135039612819472587),(1407,1094477525197996179),(1408,626472622282310604104041676952),(1409,1094478076094660755),(1410,9335169527061703000269),(1411,1139543212782157992),(1412,100067437764751),(1413,76473708765688919074701484),(1414,1540294300586934294),(1415,1540294300586934342),(1416,1585329197751697487),(1417,1585390222727413840),(1418,4243161012901960163342),(1419,252231819058159630),(1420,1139544311153000629),(1421,1139544312226742453),(1422,96768768655375),(1423,8892375600151817486536),(1424,544988887132012606),(1426,9335137992516986142927),(1427,76473745654662473696542925),(1428,1139544862250991793),(1429,576510784243474446),(1430,111611974123661),(1431,97318457401482),(1432,12765561280206010277917),(1433,69520023853914703256576147),(1434,2140056523923073073162),(1435,57128644878783260614418486),(1436,9335174030110903509197),(1437,1819489987075645487),(1438,102816485294234),(1439,1139540463198052540),(1440,1139531114798727325),(1441,69520097636354958444396558),(1442,72846267147485090988753072),(1443,1049465718582927530),(1444,8302012226451509837968),(1445,76473745654665222677012688),(1447,8892380109248801398926),(1448,1085463729074946190),(1449,932356186829086859),(1450,8486322025257252274310),(1451,235851150311446),(1452,120960977551507),(1453,120411087610010),(1454,8080601748622493769866),(1455,9150684065326947549362),(1456,28723388481),(1457,932341891634348177),(1458,1049453076279804103),(1459,139102986313901),(1460,1049465169229701254),(1461,1040428282691272873),(1462,103366643761299),(1463,1139543210836074669),(1464,130306960498860),(1465,1288079525368012814),(1466,1139531665762648237),(1467,170428060852262),(1468,15436726343),(1469,130304208887976),(1470,6125441222701361066060018186805262),(1471,131957301805227),(1472,11437499272096421175318),(1473,67707557569739948162424879),(1474,986402131404865678),(1475,931005871208085898440947269720),(1476,132503030800430),(1477,1878064824006098994),(1478,4722645732437975711782),(1479,11437499272096421175334),(1480,1085473625619234989),(1481,127244165443939071876202552),(1482,132504104607790),(1483,1540357521901477910),(1484,133055739748498),(1485,1135039611141693582),(1486,130306759286922),(1487,8043712773423704948874),(1488,9335115474518849102011),(1489,9335092956520846581959),(1490,69521389070620839036674248),(1491,1859699),(1492,128108541304966),(1493,126458401448070),(1494,9150684072473773129906),(1495,1121528814205796553),(1496,316941969755170285813022261296),(1497,70374046162966),(1498,188022394601527),(1499,927843788289327131),(1500,1080966175620202523),(1501,12987084357369814777885),(1502,30790016974862),(1503,1139516821147066461),(1504,1139543211641364653),(1505,6936818041062713081990),(1506,96766553079847),(1507,846779546095444141),(1508,1540287702913114134),(1509,846779546095444138),(1510,8560262142083443318919),(1511,1572927),(1512,1035927981128999055),(1513,986399381686542483),(1514,7600878256385228685326),(1515,102816753819818),(1516,102266997956777),(1517,76473487157030168680571050),(1518,792729753027223687),(1519,9335169526511208620205),(1520,8486321985117426696206),(1521,1121498024121827481),(1522,6715299420763318321166),(1523,102815948431406),(1524,1292583676697788442),(1525,936862535235281035),(1526,12885418031),(1527,106115288719532),(1528,133049296560245),(1529,8597218666330316988586),(1530,15200693639617891115056),(1531,12987084341976249262157),(1532,98967926169768),(1533,1139547611231781052),(1534,927841585709244470),(1535,9187347846252192981163),(1536,1139544862250991788),(1537,9334894775044209459368),(1538,1491007),(1539,1892466),(1540,1990883),(1541,23575750664013640577925126),(1542,1558357077675171922),(1543,96768768532615),(1544,132503232192687),(1545,111225640025577860217970735),(1546,837766299459616934),(1547,13577348635934797389872),(1548,96718530118121073832067097),(1549,1139516821147680944),(1550,9187564045973885362352),(1551,66498705451566761984024716),(1552,914332989407846546),(1553,1139547610761617589),(1554,6899915549015916511403),(1555,9335169527061702738093),(1556,1085491220020134100),(1557,9335151512112900833489),(1558,166581515108374),(1559,824242854582894726),(1560,990912328639144093),(1561,981863889644150799),(1562,1116994972370542650),(1563,1116992773347287094),(1564,1288063582248083470),(1565,106114751733806),(1566,136354475475033),(1567,10201342041),(1568,15033630809),(1569,1139516820946280621),(1570,9334921797192266408104),(1571,2287612463763440189457),(1572,1085491219280551951),(1573,981898531710288010),(1574,1135044011469701289),(1575,10469466139),(1576,8744603470485026955437),(1577,95668988387466),(1578,918845935957803149),(1579,1139545409590984885),(1580,62126769537071),(1581,14832722075),(1582,102265051635847),(1583,120406858768467),(1584,157783677132838),(1585,74960522106096258035064984),(1586,1139516820879220912),(1587,9334921796642242134184),(1588,74962145586224425309110424),(1589,15033958529),(1590,1067455378080784550),(1591,517946396499173405),(1592,517946396499173402),(1593,1932107468168167494),(1594,96768767614991),(1595,1558308699096301594),(1596,1139544860908789941),(1597,74962293209700666021634215),(1598,69521278340611848713355398),(1599,8486434613047034208390),(1600,16107184193),(1601,16107700353),(1602,596755108687684506235074756633),(1603,9335169527061702779053),(1604,8265069165717538734161),(1605,936862533691826311),(1606,75262716654000419338682511),(1607,136347026006119),(1608,136354877808745),(1609,111230326025504734633918512),(1610,129666223386726824151810070),(1611,134702188298408),(1612,4888617850066578976398614174498989),(1613,1139540463198101692),(1614,131956429291649),(1615,1116998273187455034),(1616,842273747646120104),(1618,7121285486199667286183),(1619,8043694750228364476572),(1620,1540294300586934297),(1621,1035951623917658314),(1622,113648177709826065356980280),(1623,224852074258438),(1624,990912328102273181),(1625,702645111263797276),(1629,626472622319213125289305907372),(1630,76473708765688919074701489),(1631,73146727512274246242238635),(1632,4612231017210392854588),(1633,6862981525173181931655),(1634,1040437628540108969),(1635,8080516174183870578843),(1636,53330676514872),(1637,1139513522210095258),(1638,1932087675817869326),(1639,4722722307926835838990),(1640,846779546028318867),(1641,8486430115490425069607),(1643,9335137998563024797872),(1644,569508639837294579293726507175),(1645,1288149350664855566),(1646,102264782405655),(1647,12215058455),(1648,8486186851289478258711),(1649,9150620988537844391975),(1650,12322861933837510909966),(1651,50179614501320403205255507223513284614),(1652,1288061932712206361),(1654,11806492703664571342873),(1656,1504328724748296206),(1657,126447528566823),(1658,91282385702865980080119822),(1661,136901614207129),(1662,1117027412326547608),(1663,93469830922286),(1664,792729753027199111),(1665,1288149352678817839),(1668,8744598960837414461610),(1669,846779546430816403),(1670,1139514622124327080),(1671,1094495670428459155),(1673,824255500577259655),(1676,2176950012070290743302),(1677,1035951624051876045),(1678,2213875024314650247182),(1679,213858702778378),(1680,1085473625216540847),(1681,544997681681326127),(1683,1013430876934668495),(1684,1121528813467541680),(1686,1139547611231649980),(1687,13872496542763753201720),(1688,9335174032310597722319),(1689,91276187042908412123127846),(1690,1139544311153205436),(1691,1085495068646301872),(1692,563012080190840879),(1693,1013430876397731993),(1694,1288079526509109295),(1695,2398310943704054120463),(1696,1085495617529675945),(1697,76170370280882236046180414),(1698,9150404801458388541468),(1699,16643792985),(1700,9298276025712023183453),(1701,157235464822801),(1702,76171219011303095710113963),(1703,871585959134056323021737558113),(1705,100063678832697),(1706,932341891634348167),(1707,4722875442959758254142),(1708,96768164479022),(1709,1490967),(1710,792727003308638254),(1712,96768433111086),(1713,2287648496959042568214),(1714,30790016974874),(1715,842267148361449518),(1716,14314966166514163875880),(1717,842268248410013742),(1718,13824811023),(1719,1121528813870096557),(1721,932341341542989959),(1722,19194306615),(1724,1085473625686343726),(1725,702640709861343247),(1726,157240632500279),(1728,106114953125934),(1729,106394622792082213135155217),(1730,19194626062),(1731,28791193614),(1732,136343804387383),(1734,842269349196734606),(1735,10200997911),(1736,1288072928298393622),(1737,824254950418817166),(1739,9335137985368885264541),(1740,599219805427547978290001461420),(1741,9150404794861318774800),(1746,6490995067489639504846908025143343),(1747,981870491076804751),(1748,25390246441301327309316143),(1749,14315218390085811142728),(1750,9664061455),(1751,576510784243720214),(1753,85766269542459),(1754,86441295497763527455784970),(1755,2039922),(1756,9335142502161846821044),(1757,1139544860908748968),(1758,19647221518752543628550150),(1760,119858981978135),(1762,12027736552154121953286),(1764,10469728283),(1765,119857237680263),(1767,1139545412208001192),(1769,4722884429816101527578),(1770,1094478076094881946),(1772,9150512902143969075257),(1773,1085495618804547756),(1774,1139540462795194525),(1776,1135039612819316912),(1777,138553095626845),(1778,1540364119575298118),(1779,767579650770305587601245257750),(1780,9335142504910961410216),(1781,139104395731064),(1782,106111194562672),(1783,106111530041441),(1784,16644055137),(1785,1139544862251032757),(1786,131951059410991),(1788,1080963428250927248),(1789,10552519508142810587158),(1790,10551893428621245915153),(1791,72542412068313880431288347),(1792,9335147007960497430700),(1793,9335137974922652352681),(1794,27717009467),(1795,1139543209829400749),(1798,871584748658467005222938746972),(1799,837748699420811279),(1800,9298275989428407902297),(1801,86445796998759657125822526),(1802,9298275991627162722397),(1803,7140032177226189380179675566579803),(1806,1134990677303369817),(1807,8892393606851329228952),(1809,34759975017692859134582801),(1810,517963990832734230),(1811,86446239720610823045242902),(1813,139104597409885),(1815,38690090848697359949873208),(1817,1135039612752240809),(1818,7626810007715158032248881940398136),(1819,12953264144),(1820,8855504605810728960144),(1821,981886983817609243),(1822,1035937327380496551),(1823,38690090848697359413002288),(1828,2287612463763440222222),(1830,626472622208528145703354466485),(1831,76473413397076021429518480),(1832,10201538649),(1833,157234122432537),(1835,13873032473868390686808)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574520,get4 s2574520 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574520 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10ac1c285070d4d 0x167646c8c9d0862 0x70c002808318fd 0x1463f464f837e) (w 0x31aa387c1c114a6 0x3ac2ce8771886e 0x15841e88a288b3b 0x16942d3884d0af2)) (q (w 0x1914401484d9402 0x114c45e48e5908a 0x1914229881e917b 0x285446c8611117a) (w 0x16744268c82917b 0x91646c80eb048a 0x1f422cecba31491 0x1f5a401c80318e2))) (q (q (w 0x200c323882d18e2 0x21365eb89589007 0x26862b181a50b4d 0x169c2bc856114d9) (w 0x2b124dbc5a51402 0x18a2500c8d916de 0x18364db859b0c1a 0xc1446e810b1005)) (q (w 0x15ec0b585e904fe 0x280430685a10bca 0xab446c824511be 0x183607587711342) (w 0x17a45aa8c8d1821 0x90452485e7072a 0x142447484330af6 0x268430689bf0a16)))) (q (q (q (w 0x3ac3b889b7048a 0x1494635424191b2 0x166c307861f048b 0xf8c122460d91b2) (w 0x29045148a6907a2 0x26dc120860d0866 0x320c07588d90ee2 0x3fc3868a1a8483)) (q (w 0x149468d8836848b 0x179c46c8c9d09fa 0x31aa075c0eb0482 0x236412080eb164a) (w 0x158c4d0860e81d7 0x183666f84948483 0x26c2386c2db0c1d 0x307c26c4771979a))) (q (q (w 0x12cc4c941118222 0x31aa401cc6b01d6 0xe1441bc993095a 0x23761e5880301d6) (w 0x13f425685e51559 0x23640758921193a 0x2b7423248df91ba 0x24044ca8b5908f2)) (q (w 0x237446c880301d6 0x289c1d049a191be 0x2684495843709fa 0xe8646c88dd11be) (w 0x12b45148b390709 0x200c4c98c6b086e 0x1e7246ec8d901d6 0x237464148df9c46))))) (q (q (q (q (w 0x10b421b8a6a91bb 0x200c46c892b1242 0x3aa1d0c8dd0742 0x20f446e83a115ea) (w 0xe8663587ff0c8a 0x236241bc83701d5 0x5aa495c92114ba 0x157c49582251336)) (q (w 0x273c1f285a50b42 0x248425e8437095e 0x237440180eb11b2 0x3ae41b8c6b0742) (w 0x200e3dd86450f5d 0x20de3fc8645103d 0x3ae1d085e701d5 0xe863d186450f2d))) (q (q (w 0x3dc07f88eb106d 0x2c5447248dd91b2 0xf9403088371466 0xe1c203888b0796) (w 0x200c1d088dd11f6 0x18c425689d51672 0x52c292849711b2 0x222e4c980eb02a2)) (q (w 0x20dc519845311c9 0x23646558d1b07ca 0x27a433f88f70922 0x52c40188dd0c62) (w 0x32425984ad070a 0x125c07581510742 0x149444589931696 0x3272256cc6b11b2)))) (q (q (q (w 0x12ce075843b0872 0x1694399808f0819 0x187c05b8c9e9117 0x3ac47483b71116) (w 0x12cc2568c6b09fa 0x1c0440e40b791b2 0x2dc6db85e919be 0xf0c1c3815109c2)) (q (w 0xecc69b808f0816 0x23a427e85091492 0x3ac25984ad18d6 0x23c20584d311b2) (w 0x29241d98d370726 0x3ac474888b0c4a 0x31ac285850909fa 0x23e46c84b3095a))) (q (q (w 0x132445e85e511c9 0x18c44f4867d123e 0xe8441b892109c2 0x200c41b815101fe) (w 0x31ac27e850b011e 0x12cc07588d9095a 0x2eac3c58ae0811f 0x15c0fe40b79492)) (q (w 0x27544c940eb8382 0x31ac21e81fd98d6 0x16fc2968bac8727 0x12b623a88748743) (w 0x2c12259c4fd1575 0x23c40744d38a12 0x7f42848b26811f 0x31ac4c9839311b2)))))) (q (q (q (q (q (w 0x248a0fec7ff1902 0xa1c4f143938192 0xe0c353452d8bae 0x187c2d046258702) (w 0x175430089771852 0x200e2bc89f28f17 0x28ea41bcc110f95 0xfea43acc290baa)) (q (w 0x1a43c346f78dee 0x22f629284451117 0x1e1c1188d2911d1 0x22f403a80690f96) (w 0x320c4c981fd11b2 0x15842d348bd98d6 0x3ae07581be91bb 0x6fe46c84fd18d5))) (q (q (w 0x2b321c9c38d0725 0x14b46dd48e58af6 0x110454585990c1e 0x30a42ea8525087a) (w 0x31ac0df8c8303fa 0x2d0a296c8d91326 0x337c0ab83370a72 0x17a4156852d05c6)) (q (w 0x2a2c31585990c1e 0x110422285d50bce 0x14946148411087a 0x23640df8c6b1b6e) (w 0x22f44c98c8303fa 0x337c208852282af 0x18c40d282e30b4e 0x179c2f48563117a)))) (q (q (q (w 0x31aa0d2cc831326 0x158c0d2860f0f16 0x23640fe8c831326 0x23a44bb8bae834b) (w 0x31ac2bd89930a0e 0x15ec43a88d91906 0x264c63581fd11b2 0x31e430741bf9906)) (q (w 0x21d42cc816b0bae 0x114c264443d8a4a 0x2dcc33e891f0883 0x138428587b901fe) (w 0x10441fd443d887a 0x18c40df843c8a47 0x69445e81fd11b2 0x320c4c98c6b1b6e))) (q (q (w 0x6fe615860e834b 0x23c0ab81a51039 0x1fac39e87ce811f 0x2404315415799ea) (w 0x1fc438087e6834b 0x10f646d82f683fb 0x166c5148ba50c4d 0x14b64db85610c02)) (q (w 0x23c52a8daf0ff1 0x219c3ff45398416 0x14e40fe4601811e 0x1804030840b0786) (w 0xe1c2f2820b19be 0xd5416d82ad1492 0x15e41b38bd70bd2 0x18ac27089b70b42))))) (q (q (q (q (w 0x175c296860f050e 0x1f2c3428e2686ab 0x2d54136823d061a 0x14004816b141a) (w 0x17942f4840b07a2 0x1e2e22984948a73 0x18843e5895902ad 0x23b40b582410456)) (q (w 0x82c2f480610c66 0x26dc1b3857b0bca 0x27940ab47f18af2 0x18cc29c88ed01ae) (w 0x9b411e830d0f96 0x240b58a0d16aa 0x1fc420583d1000a 0x82c2f4808f1146))) (q (q (w 0x15e41b3857b0bca 0x14b42d08355136e 0x10cc54541578bce 0xe1c573860c86ab) (w 0x1fc45387788a5b 0x844296840d00c2 0x23dc34187ff0eca 0x2fcc3e5876b1132)) (q (w 0x183c245859b089a 0x2b24143828d0386 0xc3c451808f02d6 0x15ec2ea82410c56) (w 0x2c22e848a8a5b 0x904296816b051a 0x24041e685d50c56 0x15ec2f48a29070a)))) (q (q (q (w 0x5aa245c9b506aa 0x15ec31082418482 0x174088815c8a5b 0x14b4005816b047a) (w 0x15ec4da8b25071e 0x17430f824080bb 0x316c05a405d8af6 0x1843004111899e)) (q (w 0x137a120c1110816 0x2c2328a0d079a 0x18ac66f80e30482 0x9fc144828705b6) (w 0x1742eb860f055a 0x15843b885a70416 0x26d41aa848b0702 0x179c2f285e902ae))) (q (q (w 0x2f3c208866080bb 0x17421b8829011e 0x1fa43ae87b482af 0x1e82120c08f0ff6) (w 0x234452284a117c6 0x23c3ff836b0dae 0x10444f88829055a 0xa1c1878bcf086e)) (q (w 0x1384698862b037e 0x2e7a02ec05d02ae 0x1744074157800a 0xa1e6ec87f6837f) (w 0xa2625280c90921 0x125216dc21d0b29 0x2e2c50c43558e0e 0x6040278088871f))))))) (q (q (q (q (q (q (w 0xfdc24a404f9286 0x145a1fbc4cd0282 0x34043e5448b89ce 0x14e62af85a68a5b) (w 0x6e419482211795 0xe6e012839a8c03 0x80a306c5c11801 0x18923b8c20517a2)) (q (w 0x2cc13646258a02 0x219e21285188fe3 0x213642681db0bb9 0x195243ac0990ca9) (w 0x2efc2ca427384e6 0x27fa32ac42510ce 0x25bc58548a38ade 0x22f60dc8c01050a))) (q (q (w 0x23660b485d71801 0x1d4e2e0856f0ea5 0x81c2d384050a89 0xcc45038628880b) (w 0x141c2ae87c491b7 0xebc1cd48fb91d2 0x61429c82070a8a 0x34244ae439b8abe)) (q (w 0x1bd444c43af8b46 0x82c2a3886c9243 0xd1a436c5a50b42 0x2f5a491c58513fa) (w 0x1db4182492b984a 0x35341d7476d860e 0xb5e16b86bc875f 0x1eaa3b0c7610c39)))) (q (q (q (w 0x5540a687791bfa 0x11ac02286dc92df 0xf4c5988a350136 0x1a0c09e80110e22) (w 0xea407e8a631132 0x1b924c9c6611102 0xf3a4d0c499093a 0x1d3445f49a7934e)) (q (w 0x14bc2a248bf8da2 0x13d433049b78bd6 0x147c1e049cf8c72 0x285a1e0c52111d2) (w 0x1b3c18349fd871a 0x13f419689c309b2 0x135c61084d89403 0x28562f68cbc941b))) (q (q (w 0xc323aec3530eb9 0x2f3c50c4a1b854e 0x13ac3dc4a33811e 0x124a51dc84309d7) (w 0x1f8a520cb0f1b82 0x25ca522c7f3056e 0x178c26c4a53953e 0x17942dc85b7060e)) (q (w 0x29760f18b708bc7 0x29a60b2857b1281 0x7c217cc25305f1 0xe5c2a241f18426) (w 0x1dcc15d878c872f 0x29b61158b6a94d7 0x1cfe249873f1701 0xad43c685e90ef1))))) (q (q (q (q (w 0x23c44874a9f858a 0x346409e48f19702 0x34c15782b30626 0x251c52a87651122) (w 0x2b161b0808f0d16 0x347c17a83110ca5 0x15646b44acd826e 0x9345668a631442)) (q (w 0xd84047868b0cc6 0xacc0378073049b 0xdb41b78ac50626 0xd84047887b0da2) (w 0x2ae05480aa958b 0x1f2a01bc03701e9 0x29c07a4acd8412 0x12c41718465015a))) (q (q (w 0xe61c0837f0072 0x3922053c3371bb9 0x37461742e380ce 0x2b860578da695bb) (w 0x24fa1ffc07507fd 0x23e44534ae780ce 0x215429d4af581ae 0x220462f84908a77)) (q (w 0x2072591c76b11ee 0x84c3ff4b2788a6 0x1e2e1c6878a9663 0x24a1f3c3e718a9) (w 0x14241e84b3998a6 0xcd45ba4b4389fa 0x2fb444c4b4b8a12 0x2c9c2d94b4d811e)))) (q (q (q (w 0x26e4644882a964f 0x2d5662387849373 0x4fa3a8c63f0ea1 0x1a140724b6b8192) (w 0x2dd61ac8dae96e3 0x165a46cc33b11b1 0x4ea598c08f1662 0x88c3e54b8b9122)) (q (w 0x6142af89b68447 0x6e45328378973f 0x256a5d1c2051226 0x17a403c4ba58056) (w 0x2efe1d88524975b 0x289c5e6c5e90e69 0x156002805497a3 0x2f5e3188bad179d))) (q (q (w 0x103c3768c5b14b5 0x2c18380291916 0x81c6f981bd050a 0x243419680ab0412) (w 0x2f5c60240ab840e 0x2f5e1428c008413 0x215c20586ed07d1 0x296c1f28b7e90af)) (q (w 0xa14183885718b6 0x18046008207121a 0xf842064857865a 0x1734594490d881e) (w 0x1dec66e8ae697c7 0x1e440338b6a9823 0x5e46084b6b8eea 0x30460aa892882f3)))))) (q (q (q (q (q (w 0x307e5d685e914bd 0x2daa4b0c9611085 0x7d435186831872 0x30864b0807896d7) (w 0x6460c88e3d1461 0x3082518c0671569 0x24945d64ab58bd2 0xb8a612c5e9175b)) (q (w 0x18fc6f542e381fa 0x2ad4414837100f2 0x2c1c2d24c2b983e 0xddc16782cb086e) (w 0x30be67e862a960f 0x4ca629c37106ea 0x2d6c0d18c5d138e 0x17bc1c2856b168a))) (q (q (w 0x314c69b85a50af2 0xdc40a688e9137e 0x554583843702a6 0x1c4d68a0c938f) (w 0xec41ba81330c56 0x10dc28f83b71296 0x1294642451f82aa 0x2c1e21b88230f36)) (q (w 0x1322629c89119b5 0x114c629810b0e26 0x1e5461a8b1498ab 0x144583883f18aa) (w 0x28d440e4b0780c2 0x340a51acc530e26 0x42c26587131122 0x7f251aca351866)))) (q (q (q (w 0x102c1e18a3519ba 0x10dc3e5800b160e 0x240438c4a83fb 0x29241c3839503fa) (w 0x147c4df8b2509c2 0x54c0aa89c706fe 0xdc46158437029a 0x307c1048ab50bda)) (q (w 0x18d440a4087901e 0xa9449941fd80f2 0x147e16582cf02d6 0x147c49285ed190d) (w 0xb4c167807902d6 0x310c63342d38596 0x8bc1698c250a3f 0x59c0b2874e9267))) (q (q (w 0x1cea499c22f1266 0x17a44b1473b845e 0x16940f1873b0a3e 0x1af42f78933086e) (w 0x21c117880f05a6 0x2ac1554087983e 0x5ac2238ca503f6 0x180460d82271942)) (q (w 0x18045f780791162 0x21c2f48079145e 0x17b462885dc8157 0x393c167816b065a) (w 0xb4e03c88b11822 0xb4c28fca151835 0x22c4608832d1c9e 0x17a4055808700f2))))) (q (q (q (q (w 0xb2c35e81c48157 0x111c183816b00a6 0xcb442889af1942 0x17a40558087175a) (w 0x15944918b4480a7 0x7f4169cd371c3e 0x14c0a681530bd2 0x1cee055823b0bde)) (q (w 0x8ec39d82d3102d 0x14c0a6815302d6 0x1db2169c0ab0bde 0xb4c19689af1942) (w 0x2ac0438b91133e 0x306c19382d28e77 0x2e4439d822f0d7a 0x2aa169c0ab010e))) (q (q (w 0xb4c16782cb1bd2 0xddc1b98c988e77 0xdde16782cb02d6 0x1cec1bb81fd102d) (w 0x2ac043805305a6 0x2a1a029c5ed0bd2 0x11f455d40878a06 0x331a055cb0513e6)) (q (w 0x5a45ed41fd85fe 0xdde6a087c485a7 0x1cee1c2894b1851 0x160a491c49f10ed) (w 0x692499cb7f05a6 0x145a0d2c3810baa 0x98c06d494b893e 0x267e0c487ca81b7)))) (q (q (q (w 0x56e049803302b5 0x4ca4e3c07f1361 0x22543e5413397d6 0x28d619b8aa0942b) (w 0x6fa051c0a3179d 0x8c04741bf86e2 0x2a8631c8bba950f 0x2c1255ac35f1b21)) (q (w 0x18ec4874b058a06 0x224e1ad8892921f 0x27a2433c64310cd 0x18e424549e986a6) (w 0x18e61a98a7e8917 0xfa53fc3591871 0xfb41a3403f8c7e 0xfb63228a80868f))) (q (q (w 0x2d72540c64317e9 0x2439c4b078012 0x7c61a881f08e73 0x19c23e3c5e90f8d) (w 0xd744e0467186be 0x19163228af086bb 0x24f24e0c35f188d 0xd4c431493d86be)) (q (w 0x24ae0b4892a90c7 0x160231dc63b11e1 0x1409945819266 0x23c64588e348267) (w 0xce22a7c6350a9d 0x18f471f40c98192 0xe6e115839a8673 0x2e2a499c3511b49)))))))) (q (q (q (q (q (q (q (w 0x191c2c64af186a2 0x213619a884c8b1b 0x249a5aac35f16a9 0xd4c04b46478c8e) (w 0x21b6320886c812f 0x264a320c6410e05 0x23c1b6470386b2 0x17cc01f436d86c2)) (q (w 0x249e31e8e2e807f 0x1d9a1adc35b0d41 0x297c65646a18c86 0x264e3218d568ecf) (w 0x21325aec2091c25 0x89c027484d82d2 0xd4e1a98646809f 0x16121afc35f16d5))) (q (q (w 0x178c2df464783c6 0xe340348af48bc7 0x2e2e0428d0096d7 0x21f25d6c5eb19c5) (w 0x30242684bbb8a92 0x134619683071386 0x20a43a8c49f0ea1 0x2f225f5c84117b7)) (q (w 0xf2c5a44bc981ae 0x2fbe1ca840c9693 0xc6c02080130d59 0x229c5158b771472) (w 0x1b6444886b906d6 0x304603988a697eb 0x18aa58ec20b1639 0x307e1a085050156)))) (q (q (q (w 0x54c4488e530f41 0x27cc226848f0e12 0x20cc3dc84fd071a 0x2c142f787ed1052) (w 0x394402983f1183e 0x17cc03c863f02a6 0xfc427e80ab1386 0x1e2055c5f300a6)) (q (w 0x17b46134a7594ea 0x29d44204c1f865a 0x18d427e884294eb 0x30964208a7500f2) (w 0xe341c98303090d 0x26b2181c0690c62 0x307c4d788031b9e 0x270c196805307e2))) (q (q (w 0x280408c8c2514b6 0x27ca1c9cc2114ea 0x2dec5a584470d9e 0x29d402983f102d6) (w 0x30846128a5b1386 0x174454b8aae935f 0x14c1f885db1292 0x147a4a4ca5b1386)) (q (w 0xe4c4a489af059e 0x30841968a010232 0x11921c9cc2514ea 0xe4c0a68a0d0892) (w 0x55402983f1184a 0x20f2224c5ed14ea 0x37fc28fc6f70b1e 0x1f2c03a817906be))))) (q (q (q (q (w 0x2cc155804f02da 0x18c402983f1015a 0xe4c0a6815300f2 0xf0c00382cf02aa) (w 0x29d4612844916b2 0x5e428f835e809f 0x5b40c087cb00ea 0x3dc05480af0556)) (q (w 0x2d641e1804f09b2 0x18c402982cf0892 0x5340a98c2500f2 0x13e53a81550726) (w 0x5ac4cd83e513e5 0x13642f78b331886 0x2d6402983f1009e 0x269a054cc21184a))) (q (q (w 0xfc4054846108ba 0x30945ac800900a6 0x15fc1e740a99842 0xb2c1b9816b0c5a) (w 0xfc40048b590152 0x13c6108c2500a6 0x1efc07e87f2809f 0x1e22054cbb90c7a)) (q (w 0x11220bcc78d0c7a 0xc0c41c404f809e 0x1e405587a70f1a 0x55402785ef02a6) (w 0x14c53a8c251842 0x18d43c6404f8bda 0x17b441f40ab8f1e 0x1e84064881c8597)))) (q (q (q (w 0x5340a9804f0f72 0x13e42082cb14ea 0x29a2064c33b1631 0x31940b582070316) (w 0x1e40bc822f1286 0x18403a80690eee 0x14c0aa8c21009e 0x114c4c3404f94ea)) (q (w 0x1efc31e87ba80a7 0x1fbc31e87f280f3 0x13e2f4804e859f 0x32ca0c0c1810f95) (w 0xc0e4418e1d139e 0x22021afc92119e1 0x2c9a1c9c88312d6 0x17240b544498e82))) (q (q (w 0x163e4c8848a8a3f 0x1bde3cd80c70fa9 0x1dde3ca82c50fe5 0xf607a814f0079) (w 0x1fb2490c3371199 0x252640e89438216 0x10f625c843d19b5 0x24b63f6892d0ffd)) (q (w 0x25ae66d8e3b0279 0x264600380090111 0x1982342c6850279 0x9c4356499b8832) (w 0x378c588880e84e3 0x269e62c883c8d5b 0x211a4d7ca450f9d 0x29163ee8801056e)))))) (q (q (q (q (q (w 0x271631689c506f1 0x2262381c4e90e05 0x29d609e86831be2 0x2dc2557c2b7121d) (w 0x1fdc3be87e300d2 0x2c665e7808f0ff2 0x205e40484e7102d 0x137a599c2110f01)) (q (w 0xc8a5a5c4db1732 0xe1c5ab432384ee 0x35c3ec4b578d6e 0x120442a8b1e9733) (w 0x2ed45fe8b98963f 0x13b25ccc491091e 0x13b628b851b082a 0xbd417980471181))) (q (q (w 0x4b61d4812c9183 0x12521d4c0b10d8d 0x3b62298b0f01da 0x2102363c3090fd9) (w 0x25f63ff87db12fa 0x30122cbcc8f0b2d 0x4043634bb98bd2 0xb4c68146c781ee)) (q (w 0x55411087cb1122 0x1324047804f0e26 0x1ee45dc86c713de 0x2fec28581d508a6) (w 0x138427e81dd03be 0x2d9c27e881d16ce 0x7740ef8bfb107e 0x1b1e5fd883e8993)))) (q (q (q (w 0xc12389c2b710d9 0x38ea436c30915c2 0x2fa409d4ae18972 0x1ec418a87f696cf) (w 0x1f4c52187789773 0x298c44c80d70d06 0x2ff625288be97d3 0x26a260fc23b0a71)) (q (w 0x19f43628b81147a 0x1e9a51ec67f0cba 0x3086047880519da 0x1f2a37cc6f90fa9) (w 0x1d45954c258352 0x2f3c047881f0f76 0x30ce06b87de9857 0x165216dc41b05b5))) (q (q (w 0x197c41e8c398426 0x1f2c3ff8bed0c66 0x15bc027808f178e 0xcd4316857b03be) (w 0x17a44cb85250822 0x47a5e3c16913e2 0x2db41848bed80aa 0x13f42f781db066a)) (q (w 0x5a46dc8bc70a16 0x5a46dc4c43866a 0x2a7c3b94c47866a 0xc245b6811e953f) (w 0x31465b987b8823f 0x2f3c44c868300ea 0x1ffc1098873011e 0x18cc3e5865f1856))))) (q (q (q (q (w 0x13404785e9133a 0x76c08f8bcf0612 0x142c27e8c470ade 0x1360278335178e) (w 0x13440489ef1025 0x76c18480f7179e 0xcd4027808f188e 0x310c5e384fd09c2)) (q (w 0x25dc60e404d8bde 0x15ec264850711d2 0xcd45e3804d184e 0x1b6c334404d8bda) (w 0x9d401880bb0722 0x19bc07780f108e2 0x4fc53c867f0142 0x19bc0784031894a))) (q (q (w 0x4fc018867f001e 0xaec25280c7162e 0x287c6998652801f 0x942018c2af0566) (w 0x263c46e40bb81a2 0x143469a40d1870a 0x47e24f888281df 0x3752128cd650fad)) (q (w 0x82c4314275864e 0x13260a3877288e3 0x1ffa286c4191105 0x4dc6da4813809e) (w 0x125424e810909ca 0x114c58784cd098e 0x23764f487a090e7 0x3dc1b786d110b6)))) (q (q (q (w 0xab44b8896d059a 0x81c105804f011e 0x20a41628bb0933b 0x10dc61e88410f42) (w 0xaac06e8c8b0822 0x8240b3825d0492 0x35cc0dc804f011e 0x17a404282070416)) (q (w 0xa41554a798312 0x17b45a5840f0602 0x2ec60c48d73010a 0x305c5f889150aa1) (w 0x11a442088331086 0xbec1ca8cbd070a 0x82c10482ab005a 0x324a5e3c5ef0bd2))) (q (q (w 0x1d345e38c8b0822 0x1a2c43d86d90e6e 0x65411581a7107a 0x23c1048a7902d6) (w 0x82c6b981b9009e 0x17b42f78085040e 0x2ec41e581890bd2 0x2140c48209133a)) (q (w 0x26760338096834f 0x1a2c3c38bb18422 0x2f1e3e5804f011e 0x69e1048813034e) (w 0x24042f681251329 0x20ac1688b20824b 0x10bc4ec42d1908e 0x2e1c41349958876))))))) (q (q (q (q (q (q (w 0x2e1e43d874d1106 0xb415681891429 0x30f406e803301ea 0x120c24482d1170e) (w 0x104403f89950b82 0x17bc34586d90872 0x223c104804f011e 0x10ec21789010d4e)) (q (w 0x10040924483886a 0x10bc21a843b0906 0x3d416a8e14824b 0xc0c06e8033093e) (w 0x198426b8cb108fe 0x2264468851b092e 0x165a16ac04f011e 0xb40c487cb0426))) (q (q (w 0xb4461e80dd0066 0x146c43d87370bd2 0x13c047889911a2 0x1fc16a84011066) (w 0x104421d8439111e 0x10e441482090bde 0xb42708660805b 0x104421c81251052)) (q (w 0xb6027808f0412 0x49603f801f0819 0x237216acb2f1671 0x3164187830901ee) (w 0x23c10488990d06 0x1f2c16a883d009e 0x49603f812502a2 0x29541568ca10555)))) (q (q (q (w 0x322c114820b0607 0x4940c482071b1a 0x1fc027808f0412 0x4944e38bd0824b) (w 0x204c0d3802d0bde 0x10061058a54824b 0x1f2c16a88f318b1 0x10bc4308206885f)) (q (w 0x22c409825d107a 0x8a4173443580fe 0x10d44ba82ab040e 0x1034015801f0052) (w 0x1fc02781430bd2 0xb9c4e38bcc85cf 0x17b42f781171696 0xb9e40981a7005a))) (q (q (w 0x1fc4e385e915f5 0xc843db447f8bde 0x2fc449144839076 0x1d3441488411086) (w 0x20f462c848310f6 0x10d41808d730f96 0x82409282e70e96 0x25442f6804f011e)) (q (w 0x289400f83950796 0x69c03f8813005a 0xaac2f48005000e 0x49601482ad0056) (w 0xbf42ee8cbd0095 0x12a17ec587085e 0x20f2025c9d3151e 0x32f217ec1e705fa))))) (q (q (q (q (w 0x1f2c6b9820705f6 0x494529804b05fa 0xa42f482ab04ba 0x17b41ca802b003e) (w 0x204c01682ad12a2 0x1400381a700fe 0x1fc409802d081a 0x1f2a092c007034e)) (q (w 0x1b6410589331a26 0xb9c23f868b14aa 0x1fc027808f0412 0x14409802d024a) (w 0xc6c69f42e7800e 0x2bc43dd80cf027a 0xc243e580f7112a 0x56c02f81d91ae6))) (q (q (w 0x2954533820b061e 0x204c016812500fe 0x1a0c1738087000a 0x23c34586d91132) (w 0x17b40038209009e 0x2d045bf80a680bf 0x17b4173808700be 0x794200815a80bf)) (q (w 0x271c2f489d314a6 0x13c047820900be 0x17bc016812500fe 0xb9c00380051026) (w 0x30bc1878a6680bf 0x27544ef8583138e 0x13f402681510a4a 0x13c047820900be)))) (q (q (q (w 0x1c409802d024a 0x17e2f682e7010e 0x17c0c481870321 0x1c40985ef005a) (w 0x2f1a016c007034e 0x824625856b0352 0x1440985ef0bd2 0x2145e3405f805a)) (q (w 0x17e409820900be 0x1e043c680530f1d 0x8241518a5480a7 0xab4409804f011e) (w 0x81c0dc8112814f 0x1f2c04281891ae6 0x2862053c04f014e 0x3b416341138892))) (q (q (w 0x9dc2e1831f1046 0x20942fa8b0e824b 0x1d940898125109e 0x23c44c87070526) (w 0x32f452a883f009e 0x654155824b05f6 0x9241c3802902ce 0x17a40dc895b0416)) (q (w 0x2140c48d73040e 0x204c027808f0412 0x29c01685ed000a 0x23c4ce8786814f) (w 0x1a2c40987cd0f96 0x13c0478209014e 0xc140d78b8c814f 0x13c04782ab02da)))))) (q (q (q (q (q (w 0x84014895a824b 0x19c3c4415b800a 0x22644418c94830f 0x56e016815a8323) (w 0x69e41c88a9104d 0x204c4418bb10f05 0x29c21b868b0822 0x796027808f0412)) (q (w 0xe3c187824b0249 0x114c2fa8765055a 0x20b44178b830cce 0x23c10487831032) (w 0x2ec43c64125809e 0x204c0f28125093e 0x29c21b868b02b6 0x17b4027808f0412))) (q (q (w 0x2892092c5e9005a 0x143e581250376 0x17e053805f005a 0xc0a092c7351449) (w 0x5aa0adc04f011e 0x1b641b782ad14f2 0x8ac027808f0e46 0x29c04282070416)) (q (w 0x204c0c48d730372 0x252a0ddc05f0412 0x6ec42088291bc6 0x49421b804f011e) (w 0x29c04285ef1362 0xfa2092c02d00be 0xd9a0ddc6ed1a1a 0x17bc09281bb085a)))) (q (q (q (w 0x8ac6b981b91362 0x2140168189040e 0x17e2f480a700be 0x1e043b984c30f05) (w 0x4962298b66814f 0x1e0c40c88df1059 0x20bc467882a8377 0x20bc14f879c83cb)) (q (w 0x30f444182d1104e 0x23c208843b0872 0x1f2c02f8813009e 0xb140f242498412) (w 0x13ba0f2c82f0f3a 0x17f442281cd08ee 0x17fc14f8c1914aa 0x1d3434586d9058a))) (q (q (w 0x220c44083d710f6 0xb1c2618822858f 0xb4027808f1026 0x10843b142c78412) (w 0x138c62c8c130b1a 0xb1c3cd87a70f46 0x794441888107ae 0x82443d87371026)) (q (w 0x30f4016804f011e 0x1e7c162858c83cb 0x79441c8835104e 0x7964098209187a) (w 0x20e441a84510f3d 0xc3c621860c858f 0xa7c53388f10bfa 0x79443d874d058a))))) (q (q (q (q (w 0x23c34586d9058e 0xa7e4098209009e 0x212c4118ca90f4d 0xf642e2842685cf) (w 0xce460988770716 0x1e943d18b0f0426 0x22c173829f0f36 0x1d3439b8b4d0e0e)) (q (w 0x17c0f2851310f6 0xb434586d9058e 0xfc4104804f011e 0x484609429f9026) (w 0x128c24d82130672 0x48625282090f46 0x339c35585350b69 0xb040768041020a))) (q (q (w 0x22544f4809704ee 0x211c229821318b2 0x48442588230f4e 0x3414982c7053e) (w 0x1a0c04582e91026 0x1a9436c8b4d0e0e 0x1d0443d87370d16 0x23c1f882091432)) (q (w 0x794289802d009e 0x3b62f687cb00be 0x31dc0a580ff0f21 0x1e6c02f8a270786) (w 0x138c2144121805a 0x220c440838b07ae 0x48461e879d161e 0x1e945a687070e22)))) (q (q (q (w 0xfc4104879b0f3e 0x17c045804f011e 0x22fa045c587005a 0x238a090c20910f6) (w 0xf5c0e6820f0b8e 0x21fc4b484770756 0x22045908a6714aa 0x4820f2c8211032)) (q (w 0x22c027808f187a 0x2e744e941219026 0xb40028a271362 0x20ba14fc05f00fe) (w 0xa7c09088230986 0x23c12480ed0116 0xb410487cb009e 0x1264439408b8bda))) (q (q (w 0x1a0c3838711161e 0x212c411882f16c2 0x31dc0a1893681db 0x127c6f24121905a) (w 0x2d3438387110242 0x10341c383c301da 0x289402782090876 0xb402f807f0876)) (q (w 0x50c02541219026 0x79415682ab04ba 0x23c0908819093e 0x26c401980dd009e) (w 0x28941e180ed0056 0x1fc21d840d070e 0x824409802d00be 0x54404585ed0f96))))))))) (q (q (q (q (q (q (q (q (w 0x329a015c05f0116 0x1d94187814305aa 0x14409820b144a 0xcc0478209005a) (w 0x22c027805f00fe 0x3b61f38a248097 0x3b40f081d90611 0x50c6e5804b0126)) (q (w 0x17c03f8033005a 0x9dc2a540338116 0x316444a8339111a 0xa4c0d382d10426) (w 0x1a2c36c8b4d11a2 0x30e2025c04f011e 0xb440258c5903a6 0x1cdc0a880330822))) (q (q (w 0x22c074802b10f6 0x17c409804f011e 0xae2f782090f96 0x3634409820902b5) (w 0xa46c982070416 0x624016800512b6 0xae02f807f0056 0x2fe465082cd0555)) (q (w 0xae2f4802a805b 0x1242019cbb10d15 0x1408a404b8e0e 0x22e010898480bf) (w 0x23a049c98f112d 0x20c3de40ed9bde 0x1f43e54115800a 0x56e60787ca8243)))) (q (q (q (w 0x1ffa0d3c21314a9 0x1dc20e9c787043a 0x7660b281b90bce 0x7644a9814510d9) (w 0x6e456f832916a2 0x5aa0ecc04f12ba 0x2e440f0c91305ae 0x2d420f2cc4d05c2)) (q (w 0x5140dc832910da 0x104458942498982 0x1c6430e856f0b4a 0x253c33e885b120e) (w 0xc3c62884c10c22 0x6ac0d486bd00c2 0x794492824903c2 0x13040ec8209028a))) (q (q (w 0x63446b41e18c22 0x3dc09e8061040e 0x9260c6800a83cb 0x235c0428e171051) (w 0x216c38c8249040e 0x258c087892503ca 0x28fc55581ab12a6 0x7841728d210412)) (q (w 0xcac35e81ab009e 0x79630884c103b2 0x9263d084ab0b1d 0x7860f081e502b1) (w 0x244c3b88bff0d79 0x13c0f08c4d0ab6 0x78630884c103b2 0x295c33f8b931059))))) (q (q (q (q (w 0x20bc49b891715aa 0x24940f387d70f3a 0x92442041e58c22 0x80c0b6835c8493) (w 0x1e7449b81e5018e 0xa2c56982490fae 0x29940b5892512c6 0x53c0a48547009e)) (q (w 0x6ac1b982ad03c2 0x79630884c103b2 0x6e44a9855b17e5 0x7840a7804f03ca) (w 0x79630884c103b2 0x2442d2856f0ec1 0x244c2b181a9124a 0x253c0f286bd061e))) (q (q (w 0x18440ec81e10292 0x2d1a048c2090982 0x1942ac414983ae 0x75e1ac813f0276) (w 0x16242c58a830dc5 0x78615e8d1883b3 0x2a820f2c0c71381 0xaec47e4249893e)) (q (w 0x1db214fc0c715aa 0x2df417142bd90a2 0xb0653f868111da 0x4b2163c0c71569) (w 0x8ac202412d8cee 0x242115c55f030a 0xaec14d4091845e 0xb460e88574859b)))) (q (q (q (w 0xfda16ac1650cc9 0x256a16bc455019e 0x1dc202bc40f00ae 0xb9e2c18b7f02ca) (w 0x6260c4818b007d 0x169c10385410819 0x299c1768a208317 0xbb61b0808f14c6)) (q (w 0xbf616284a50c81 0x1eba181c37f148d 0x13141fd431b8202 0x23c2568a668673) (w 0x139434643598f2e 0x7a4179436789c6 0x19520f4c253171e 0xe6a1c5c7370e32))) (q (q (w 0x21341728b0b0456 0x32ec60043ab8a5e 0x1f1453a882887b3 0xa2c2e782e50356) (w 0x299402780a309a2 0x3dc03083790c02 0xfa61968bcb0602 0xfde2c1837f18d1)) (q (w 0x170415685eb0ecd 0x180453283e91802 0x4e433f886906f2 0x337c03080f7065a) (w 0x16e46004139809e 0xe345f043e9865a 0xfa40518b9f090e 0x2f945328b17186e)))))) (q (q (q (q (q (w 0xcb41bc82ad0496 0x35540128bd5009e 0x1a24463824b1156 0xab403081ff0272) (w 0xde43008bcb037a 0x1342012c04f065a 0x684180816b0ba2 0x9410341399552)) (q (w 0xde43008bcb0272 0x1a43e94025865a 0x1a440a41398ef2 0x231401242078f1a) (w 0x9619683790c02 0x89c1108e0102d5 0x961968025045e 0x886117832d1801))) (q (q (w 0x3dc027820917d1 0xc1c2eb822d1252 0x884117832d050a 0x21021f4c22702d6) (w 0x1a458a4405894a 0x298c0bc8a6f145e 0x2e842028c05107e 0x54c1fb87a119be)) (q (w 0x8b4027802507d2 0x3dc2eb85db045e 0x5ac1108285060e 0x7e442b832d044e) (w 0x5ac1108a0703f6 0x270a110c22f044e 0x49440e422791f6 0x5642218e4d107e)))) (q (q (q (w 0x4c41138cdf0146 0xa2c07b89c309c2 0xf6446283ab12da 0x8841bc804f0632) (w 0xc642f8832d004a 0x28e012804f0442 0x9405181b905a5 0x181445b4025809e)) (q (w 0xde40b481db0bba 0xcb402782d303aa 0x7542e68c628147 0x496196804f116e) (w 0x1e843ed829f1081 0x179458041318b9a 0x3dc02787690262 0xcb401283050496))) (q (q (w 0x496051812513ba 0x296c6968e3918c5 0x4c60b2832d009e 0x4941b889531721) (w 0x4f2092c04f02a6 0x3594448822193ca 0x127c2fe8759044f 0x2f6a18cc2510c7e)) (q (w 0xc140ed8a5b09c2 0x1da419683190496 0xab40a78125004a 0x19c5de4319809e) (w 0x13843a887d70f06 0x1a240ed824b14b6 0x49418c80f7153a 0xab40a780250f96))))) (q (q (q (q (w 0x89c39141db809e 0x277407b82511296 0x22dc27089290496 0x17044e18adb09a2) (w 0x494051832d03b6 0x53c012804f0ed2 0x2dda0edc2e1055a 0x4fc33f865d175a)) (q (w 0x1f7c3c680d700ce 0x28c15682e103b6 0x9402787690f96 0x360c41741db829e) (w 0x20a2113c9290f1a 0x216c38c82271296 0x28ac11042279252 0x3dc270804f044e))) (q (q (w 0x77c4ee8a5b17f6 0x76c60d8e0703aa 0xcb40278769029e 0x75609280a3004a) (w 0x210441488a10ea1 0x2fec27085c103b7 0x8cc0ef81310c52 0x940278c1b1c0e)) (q (w 0xcb405181d5024a 0x4942f282e4824b 0x5a40b280a303aa 0x173460040a3809e) (w 0x4961b880a3065a 0x175c4ac8cbf0ed9 0x28c012832d009e 0xcb40518c01024a)))) (q (q (q (w 0x259c4fb412586e2 0x2eec3c24131927a 0x1dcc3c681791566 0x1e7a0eac18700ce) (w 0x4c467181770576 0x2dda098c1d5127e 0xde40bb865d055a 0x4fc10587550cfe)) (q (w 0x4c602781d50262 0x17e42c985c11145 0x19fc34088690cbe 0x4fc2a4863d042a) (w 0x1f7c3bc87dd0fb2 0x337c0988c3713ca 0x9419687cb0ed2 0x270a098c04f024a))) (q (q (w 0x4cc3b68b430b72 0x1f4c06f82470be2 0x1f642438387071a 0xcb461b89e50f26) (w 0x53409881250146 0x37e02780250ed2 0x19fc0d7865d1bcd 0x4ce0bb813f0ce2)) (q (w 0x29ac2068b570535 0x28c4624877f00ce 0x4ce0bb813300c2 0xaec58b824b0ed9) (w 0x20e43c2879f00ce 0x28c19680df0266 0x1da43e58131024a 0x5540278cdf004a))))))) (q (q (q (q (q (q (w 0x1e646698bba81bf 0x20443e9880d102a 0x174413084d08263 0xcb45eb876c8267) (w 0x251a0eac0250146 0x49466f80df1252 0x13c0ed4221809e 0xe7c11c803483b7)) (q (w 0xfac56b8409014e 0x160c1bf83e507de 0x1b3c0ed84e114b6 0x19c0988c010b82) (w 0xcb4110806100ea 0x28c0ea816b1252 0x49401287cb01be 0x16e42f84035809e))) (q (q (w 0xcb401a876c814f 0x1f7201ac0250146 0xd2098c7a30196 0x13c3ed40358412) (w 0x76e0278cde83ab 0x121a110c0df1051 0x17c2007c067001e 0x306c11d816b0266)) (q (w 0x89e051804f055a 0x10444e184e10a29 0x6ac3b685a70b72 0x4cc0b5823b06f2) (w 0x94196804f0be2 0x1adc46882338146 0x1f2c0bb82270536 0x49461e80350412)))) (q (q (q (w 0x8840ed802501be 0x92c2e084d0844f 0x1ae443482990d96 0x8cc391871d0be2) (w 0x89c41c82bb009e 0x49461e80350412 0x89e11081db01be 0xa6c0b582ad1c05)) (q (w 0x1c8c2f886b90266 0x8840ed80a30466 0x1f2c113879f02ee 0x49461e80350412) (w 0x1f6c012804f01be 0x2f5c5854035809e 0x76e19680df8eda 0x26da110c63f0a35))) (q (q (w 0x1c1c2498227870e 0x1db412582990d6e 0xab40d081ab0467 0x1da4196823906f2) (w 0x4cc0ed4239809e 0x30f466f823902d6 0x49401a81d502aa 0x76e051804f004a)) (q (w 0x76c11f892b06f1 0x30f466f823902d6 0x28c012832d02aa 0x75401a804f024a) (w 0x8e66d68b1483b7 0x3e11c800f0f01 0x8e63c68e231045 0x19c438400f801e))))) (q (q (q (q (w 0xc663cd8773161a 0x8e2007cbb3001d 0x6ec18c800f0c7e 0x5643e5812712e6) (w 0x14c402780250ed2 0x30f40ed81d5006a 0x3e099883f024a 0x18c43e482271405)) (q (w 0x104415681a10466 0x8ec60f855f06f2 0x94196800f02d6 0xd40ea804f0146) (w 0x7546c78125187a 0x56627e859c801f 0x208a0d0c891114d 0x1254229879b094a))) (q (q (w 0x7401d41bb8926 0x26dc29088e90782 0x68438481bb070e 0x27fc2cd81590efe) (w 0xa1425d84fd0a42 0x59c4958c1b0a3e 0x337c3e581d503b6 0x17ac269883f009e)) (q (w 0x1db4092800f006a 0x366419680250146 0xcb402785eb0eda 0x3e01a80a3004a) (w 0x9406f85eb0069 0x494051800f065a 0xd607f829e801f 0x26c43bf88b303e9)))) (q (q (q (w 0x4cc1b88dcb1c9a 0x67c0b58243031e 0x1f2c0a2816d1612 0x306c105804f0ed2) (w 0xcb405188c5029e 0xee07b800f004a 0x4966e583971c99 0x23fc0e38b1f0079)) (q (w 0x236c2cd8545024a 0x1db418085c90506 0x8ec0b581330be2 0x306c0a2804f06e2) (w 0xcb405188c50076 0x300201dc00f004a 0x37c2f5876d014e 0x29c55b87c6814f))) (q (q (w 0x53c60d804f1bf2 0x9419680a3118a 0x14ba01dc03b001e 0xe2a01dc03b1812) (w 0x29e32188590d3a 0x37a092cab30d69 0x35c09285eb0bce 0xcb402780a70ef2)) (q (w 0x92c54e81af0f96 0x35c49e40a78d12 0x13c05387dd030e 0x29e54e81af0f96) (w 0x1f5c3c180d71381 0x82c3e5804f014e 0xf2053ca9d035e 0x14444f680e70902)))))) (q (q (q (q (q (w 0x15e459780eb000a 0xa1412f828313fe 0x8ec53b851f0266 0xec54e8689014e) (w 0x231460d8153029e 0x28c0078769028a 0x383a007c04f004a 0x35ec531894701fa)) (q (w 0x5543c3403b928e 0x219414f403d80ce 0x36da051c0fd0576 0x1d040bb85f30b96) (w 0x15640f781410cfa 0x5d40d8816f0ca6 0x18c43e587db0366 0x36da053c08f009e))) (q (q (w 0xbd405386130b62 0x50433e86c50e82 0x194c39485590a4e 0x5bc0f781b10cb6) (w 0x1f6c0d9817702ea 0x23c02786310f96 0x37e32180ec814f 0x3ae06f8a871051)) (q (w 0x27d45c040ed907a 0x1f6c318803d018e 0x37c414808f009e 0x23c02787db0576) (w 0x19fc32e80a2824b 0x5343dc8ce9018e 0x23c02787db0c62 0x1e82051c0df1052)))) (q (q (q (w 0x3b442080a302a6 0x37c414808f0fda 0x54c14f87a08147 0x2a746f6824b01ee) (w 0x1f6c3188611088e 0x23c06f8829009e 0x18d4011884081db 0x20f405180ed1086)) (q (w 0x37c41481af011e 0x2c5c15880a68047 0xf406382c1127e 0x1e843dc87871bea) (w 0x18c40a9814d02aa 0x1fb402787db03ce 0x297c31b8843001e 0x37c41480230b0e))) (q (q (w 0x18dc3c44023811e 0x18dc3ee403d8f1e 0x28e047804f0fc2 0x13c3ee863d0fbd) (w 0x18d43d340a7811e 0x23c49281530f52 0x4ce0ea808e81db 0x24f206fc0df1051)) (q (w 0x82c027814199be 0x1dfa0b7c08f02a6 0x1e020c3c061081a 0x1dcc3ba878d006a) (w 0x18c40b789e500ce 0xdc411f81e7009e 0x278c047814d02a6 0x325c06f80230496))))) (q (q (q (q (w 0xd6047823b046a 0x5be3f086350fbd 0x3b405589c1018e 0xd4047804f150e) (w 0x8c047823f01be 0x363c14c40358416 0x19c0f9869f0cba 0x363c4e0418f8c62)) (q (w 0x28c0a98155007a 0x82c011808f15de 0x5546fc419f806a 0x23c0278be304d6) (w 0x1e417181788343 0x23c318814d02aa 0x8c0f381a1059e 0x3c0cf80350416))) (q (q (w 0xd606f819f011e 0x23c027800f04d5 0x2c5c3d1419f84fe 0x63e0c78067042a) (w 0x8c2f280a702f2 0x23c0aa8153055a 0x1f5407b8a008343 0x25bc5b98a430f9e)) (q (w 0x1eac0aa87790c62 0x6c6047804f029a 0x1dfc3d08b170fb5 0x36dc17281ab1a6e) (w 0x5540cf85ab0342 0xab413f80df02a6 0x92c047804f06f2 0x2c5c0b7419f806a)))) (q (q (q (w 0x13c05580ed00ce 0xf20b7c08f02aa 0x5bc54380a3031e 0x5be047815302aa) (w 0x23c1bc82ad01be 0x67c01a824b0046 0x35c0bb86b2806b 0x29c16780a914fa)) (q (w 0xd0413585e50bd6 0x92c047804f065a 0x1d52054c281061e 0xf403389c10d0e) (w 0x179c0a9815519be 0x22c4125808f009e 0xd401180a90146 0x2502051ca87007b))) (q (q (w 0xca40f1826b0bd6 0xa04047804f02d6 0x2a6051803d006a 0xaec0338ce30ce1) (w 0x3b409980ab018e 0x23c027815502de 0x2a4719824b0046 0x29dc051803d011e)) (q (w 0xf401a8281011e 0x2a627e84d88147 0xc3c011843d0fd9 0x2cc1a080af0152) (w 0x28c027832d04d2 0x3592055c035011e 0x1f6c0a9815514d6 0x2a457080ab00ce)))))))) (q (q (q (q (q (q (w 0xdc413480af0166 0xf4051832d0682 0xd4125808f009e 0x554047403581be) (w 0x37c5438960807b 0x2ae21b840a8147 0x2d7c449844d1859 0xe741058b550fb6)) (q (w 0xe541d98cdf0c3e 0x5540ac83870e66 0xd4011804f1492 0x23a428384fd06e2) (w 0x28c284808f02a6 0x82c47d8cd2815f 0x1dfc063893d0ce2 0x1e6402787d302aa))) (q (q (w 0x8c057808f02a6 0x24f2057c0a3123a 0x33f466f83b1030e 0x34dc10583750c56) (w 0x54c21b8155137e 0x23c1b88023009e 0x3b6057880f0146 0x27c419d8ddb0be1)) (q (w 0x33f423c83a10c56 0x54c4df83bd097a 0x13c05780ed101e 0x23c0518371006a) (w 0x5945638e06815f 0x3b61b8804f02d2 0x24a0b7ca3d0275 0x24e2b583810766)))) (q (q (q (w 0x37a0c7c00f011d 0x54c17240af815e 0x67e047804f06f2 0x296458d808f06e2) (w 0x5020d0c08f1636 0x82c11f81530efe 0xfc406f808f009e 0x25920a0c023015e)) (q (w 0x1d433887ed11c2 0x113447d815319be 0x278c270800f0742 0x8c02785d10192) (w 0x2bc0478371006a 0x5040b580a301be 0x28c06f81a10af6 0x210409287a08193))) (q (q (w 0x54c04780a306e2 0x32441f80df011e 0x79c2bd876d0fda 0x25aa092c0a3006a) (w 0x1dfc0f986a30d06 0x177c37783790416 0x2cfc314814d09fa 0xdc401186310c5a)) (q (w 0x37c01e80af07e2 0x79c01a80a3057a 0x23540648125011e 0x6c201ac08f0146) (w 0x1a8c34187a1058e 0x54c1b8863103ee 0xb1c3d0403d811e 0x25141298c068193))))) (q (q (q (q (w 0x3c2092cd1d05e6 0x30d40d682bb005e 0x4942af87f30f2a 0x1b143378cdf078e) (w 0x5dc064867d0cfe 0x23c11d8371009e 0x1d401e813302da 0xcb41a0815306e6)) (q (w 0x2bc011808f061e 0xbe01a80a301be 0xe1c4db8ce111e9 0x13c2d3841107fa) (w 0x8c01e816d07e2 0x32434086f3055a 0x8ec03a83790356 0xbc099808f02a6))) (q (q (w 0x2bc06f80a3006a 0x1e1c10a81e4805f 0xbc41e802302aa 0x37c04781530f42) (w 0x18f43d140238266 0x3364636402f8f4e 0x23c01187cb009e 0xde45ec819e806b)) (q (w 0x37c04780230f96 0xa2c315403d831e 0xf60478379007a 0x63c28e853f0069) (w 0x254c2d385a50356 0x14841bc804f02a6 0xf404780230f96 0x254c60a403581be)))) (q (q (q (w 0x3fc1ae816d009e 0x1e401e84fd14de 0x31c1bc82ad029a 0x8c3e58153005e) (w 0xd405380df011e 0x23c01187cb004a 0x941178a5e804b 0x9604780230f96)) (q (w 0x3004594857f05cd 0x13c2f386050c52 0x941b880230f96 0x28f4674402f811e) (w 0x1bdc3f3879b15c2 0x23c02787d50f66 0x23640178c44806b 0x1f2c01283711176))) (q (q (w 0x912012c08f0046 0x54c66f402f88a6 0x8c48587ca807b 0x23c012833b067e) (w 0x23c46a80248147 0x5b425c86b2814f 0x27643138c6d068e 0xd0418780230f96)) (q (w 0x28c0478025065a 0xd2057c83f04a6 0xd0418784b909ee 0x28c0478025065a) (w 0x2ab46938362806b 0x17543018525006a 0x2b2c06b80af0b82 0xcb42f282d5107e)))))) (q (q (q (w 0xb7c0a98371004a 0x8c3e580a3014e 0x2dac5174035811e 0x812057ca7d02f2) (w 0x31e01187cb1322 0x29bc1fb8e2b11dd 0x31c16a85b71a6e 0x118422f81c319be)) (q (w 0xcb419f804f0012 0x5542268035004a 0x28c01187cb02a6 0x330c00540c7811e) (w 0x1f2c32782031276 0x94196833f0046 0x17dc40a40c9811e 0x23dc3798bb519e2))) (q (q (w 0x28ac1ae867f0d02 0x104429086f10972 0x5b42d387c500c2 0xd041018bf3040a) (w 0x2bc0a98cdf004a 0x11340aa80a3009e 0x1f2c01a808f0bd6 0x298436440f18046)) (q (w 0x148437884b905ee 0xb540d785a70f8a 0x337c06480af01e2 0xcb41a0830f009e) (w 0x11342f58035004a 0x8c3e5815302aa 0x31c04780a30c62 0xaf814e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,220453289410566),(7,16980123835),(17,1056815),(18,16980082817),(21,113812004331655),(22,3793263735438554786575352534868118),(23,517963989893177373),(24,7870322661647908724924154431004710),(25,576496490592460817),(26,9335174021307964022839),(27,65289410679054060817121415),(28,9187568535829147361433),(29,56220806644819973250605078),(30,123708011626519),(31,1035928528602734689),(37,235851150409750),(38,1139534413333717165),(39,1581239),(41,916151800548384049514617913360),(42,126457729998987),(43,981898531509198990),(46,9335174030109896728768),(47,932347389729431687),(59,9150620989088540393569),(60,1117024659453255708),(67,1139543761330233549),(69,114363102060679),(70,4243124977508542398470),(71,1572993),(72,72846045642423973819949147),(73,74962293196215708481609896),(75,15975456864322124636174),(81,16979992705),(83,16979918977),(84,1139534415481421978),(85,1085491219147604110),(87,76473524221671041434869815),(88,75264524637605818181296335),(91,8486484177936132464844),(93,11437260581316103290899),(95,121508719665298),(104,9187564032779678744752),(109,6899911046515263742099),(111,1835137),(113,12215058583),(114,157236270161934),(117,16712081537),(118,1139543209829310621),(119,1139544310683238557),(134,27203745788116975902408719),(136,66801232121941137644748947),(137,8043356940669060366386),(138,8486434621845811880075),(143,576527279267119166),(144,79724190687278),(145,123709286916303),(150,8701381527835383251056709337325594),(152,1080963976328511511),(156,927841588460568591),(164,8597223173778235056301),(171,8043712773423704948871),(172,76473081499818775266582732),(173,96767157788718),(176,911232676960712175905661231149),(177,222104838832168),(183,477898052143250222364127084566),(184,31131758528153741401669642),(190,10847144907794660253719),(192,100616656707630),(195,936857583808274447),(196,824254950284402785),(197,72845455409661261185933454),(200,599230686903379397558508437526),(210,1139547609620979900),(211,4722875425365827190831),(212,128104850071694),(218,1697298636805591089158),(223,1139547611097399374),(226,869295894830604426),(231,37782510927659966860296221),(233,105562780868657),(234,1581110),(235,1752057489169498129),(236,2535600817008984088950525611352104),(240,6490688005465813075732292052393990),(244,6369444173129812637842476311650351),(248,11142342363015744405542),(254,8080525187430506422427),(256,792729753094307879),(259,1117005966950203407),(260,63),(271,33851841631294956146851856),(272,1585333595798175824),(273,97318390079534),(277,8892371099300633370793),(286,1121528812259319953),(288,792349332072929274772731707448),(290,409872651033960477),(291,1085491219147604166),(292,1585335796432117789),(294,1318510146635915144054922046160902),(296,8264961052934377193498),(306,102816619585650),(312,34456525938062699905761286),(313,34456636623030742931537938),(314,1094480824873951386),(323,9150512907648506642489),(324,188024609194009),(337,1080969473349263407),(348,93696215596104448922165270),(357,1499250),(358,93696215411453014768295958),(360,4132561606655254863912),(361,9335142475223409205418),(362,1049440979571302569),(363,856757880895007682187455840275),(365,111225898279994890541080593),(366,62871780364736984255660168),(374,2398355985198490247190),(377,1414163272303001642),(378,1414163272303001626),(380,4722884429266077171738),(382,9335043359739870691353),(385,9335169526511208890573),(397,7084252335878412132379),(401,14905532195049669197853),(402,37478951172067865624117276),(412,100948737442090797922213902),(414,1117015865373171770),(419,133056813555917),(420,1288072928298188817),(421,76169411027718040785748122),(422,68723839295536),(423,66524816007216),(425,4612231007314788229180),(426,235850747658262),(427,1085495067505189033),(428,74960485185570012525985816),(429,4722830383870988599310),(431,8486078778644464386062),(435,1747449987975569480),(438,1441187619047702576),(440,139104932995265),(443,8892344070006086434985),(446,222656742391880),(452,1085484072322023622),(455,4722888963653842223154),(457,623984045235574551670631891006),(459,8560329705973458714759),(461,8892371099300566261929),(467,891425031574052344718489354278),(468,616566985831266862540575596744),(471,9298244508215709925551),(475,119861331747017),(476,132506990485680),(477,1085494518890602715),(479,9335137990317962666160),(482,27506161805062804009533446),(489,4722803382066447106074),(492,76473708765688919074742444),(493,37782510927659966860230685),(499,111611974221965),(502,11806479219254303776797),(511,1504245711217672239),(512,797207507151339576),(529,9150666050926625685601),(534,76473708761179823164465352),(537,1121528814205788361),(543,132505379938449),(544,1558308699163549722),(545,1085494517279621265),(547,1139516821147631786),(551,1085468127255675049),(566,28110587807869520008265734),(568,97315168198685),(570,1116992773347090489),(581,1585335794821455960),(598,1116998272919207993),(599,123709622419609),(600,136903761952921),(601,76473487328187297633517772),(602,132505110650929),(604,119857236893723),(607,2596455474971368998528150712025150),(612,1013396237485015056),(617,9335169527061703041229),(622,990912328102002771),(629,85770296336475),(630,123323420685049545634807887),(633,837765747488931879),(637,136349642858551),(646,4722803380417313882129),(647,139103053611165),(655,1139531664017686696),(657,1504317179809054734),(660,14353179240691772743718),(662,792726452680319022),(668,1085494517749383337),(669,132505983983792),(678,10552573523844911292438),(679,37783396492990289057349692),(680,7626495532557135621407211329585192),(681,103916399558813),(683,576493741612023834),(684,213858971246598),(698,4132561606655254822952),(699,7464233779847732961745848897241160),(702,1121528812594897041),(704,8929305125891811532982),(710,36574175444400737622671416),(741,7504798598752878630140239046606888),(750,9335169527061367193780),(753,73450582456313818746601626),(768,106115422871725),(779,76171477306276164662591656),(786,1139547611030315221),(793,28455206974),(796,1288065230710161425),(797,37783174906860530037088278),(800,76472675203001665288912952),(802,4169319980766807113745),(803,138554371571901),(804,213856219643910),(805,1035941727305842822),(806,216055242899462),(808,218254266155014),(809,213308745809960),(811,222652312666118),(812,224851335921670),(813,224853617901608),(814,3449143),(815,3481969),(816,576514084792041534),(817,3547451),(822,3350805),(825,3416349),(828,3547421),(829,38689205305889983960424462),(833,3514655),(834,70372905140238),(836,1139516821147631770),(837,28992077886),(838,213310893555784),(839,1139543208688459933),(840,224854087524358),(841,162181455118376),(843,3186987),(845,2140020494574620327942),(848,4169401058206027399182),(850,3547439),(851,9335174029560409325768),(852,3186995),(854,12987642854858214482017),(855,3350835),(856,3383607),(857,18136064257745605194104854),(860,3547447),(864,3350841),(865,11843327642267988451354),(867,1139547610761625714),(870,932347939015188526),(876,3547457),(877,3187015),(878,3099395317538511470598),(879,846851936420352986765297573964),(880,220457719136328),(882,224306009833544),(883,3318087),(884,3318091),(889,3481935),(890,3514703),(892,981886985562406939),(894,186368428949510),(895,3383639),(896,4243165518151660650518),(897,576514084724760605),(898,569514684466392652439331405958),(899,3514711),(901,3383643),(902,9187577554574280925337),(903,1035941725427040427),(904,3514715),(905,596758433233301089616807837751),(906,927825094242934862),(907,11806479192865622130736),(911,9298023790046486437952),(912,563003285842886718),(914,222659225526348),(915,1000367381845531651190460612648),(917,3449191),(918,3481959),(922,76171477306276165937881288),(924,9334894775044343546003),(925,8892344074404670046384),(926,4722830383871055749134),(927,34759864256161974921388054),(928,3416435),(929,3449203),(931,8043645193034236928064),(932,222654258888719),(935,6863013053119621095596),(936,544999333096554552),(937,7627097208897392872371151748735037),(939,9150593952648576835612),(941,309521584107542002496432513086),(942,11806492703664504242205),(946,576496490592567344),(949,28186771518),(950,846779546229653676),(951,38689869442725882091921470),(952,8486322025807343861928),(955,9150422813657874776121),(965,12618090917005437296662),(992,1414163272303001629),(993,70374650331191),(995,1121499673859096746),(1016,1089987120515678387),(1025,76473450488742895968469198),(1033,1499200),(1035,9298140911124588765262),(1051,132503232192558),(1064,1139543762806513837),(1065,12322934004627232383050),(1066,14832836817),(1067,5132043903511762050329466895646862),(1069,3383583),(1070,2629919),(1071,120960977551387),(1073,68723839205405),(1075,1585329197751697425),(1076,3449209),(1077,3088705),(1079,1008908577555570715),(1082,34456525915544702910005271),(1083,13872496542763753201752),(1084,4722803382067185246237),(1085,27717009470),(1086,38690090808142421100380185),(1088,576514084792107070),(1089,576514084523606078),(1090,1139531116342124698),(1091,4464634545523806371902),(1092,1117024664621293736),(1093,9664323599),(1096,3547423),(1097,11142297321521979711530),(1098,1441214007528063023),(1099,74962293182698311858643142),(1100,28723642430),(1101,19646963250823611354791942),(1102,8855301932278463569979),(1103,114363101986887),(1106,12885418039),(1107,19193585678),(1109,1094477525801844870),(1110,1013423728900579470),(1111,11437526296992653131814),(1114,157233853964302),(1116,2629947),(1117,1121502422705234089),(1118,5132048865245557208181454417551531),(1120,777444480735463047443700367400),(1121,7084400972809869197339),(1123,8965964399368870363290),(1124,842269349062525062),(1125,6936818045462168944774),(1126,8965964399368870273158),(1128,3514721),(1129,2892097),(1138,1139543211641249949),(1139,1013431426891784399),(1140,139103322218696),(1141,1139531116141191322),(1142,3481903),(1143,414381199000559638),(1147,3449175),(1148,157785422086166),(1149,9335137995815923720368),(1152,139103053766856),(1153,1117015865104736310),(1154,2892119),(1155,3416445),(1156,9150593972441799458873),(1158,113813212414094),(1159,1441220604597854264),(1160,869297544769192109),(1161,106115557187752),(1162,11806479223652350410805),(1164,986403780940742794),(1165,842273747645841542),(1167,3416411),(1168,9335146978822566682758),(1171,4464621029226359275576),(1174,1135012671697158205),(1175,8486340029205837258813),(1176,138548934615101),(1178,13208413754460270542886),(1179,1008926173768187931),(1180,842269899086766219),(1185,12482994203),(1187,70372905107470),(1188,14631256091),(1189,1585337445699559516),(1190,16913399937),(1191,1135030266030686301),(1192,1040445877024571527),(1194,11806492703664302841873),(1195,8892393620597305336007),(1197,981898531508961418),(1198,1135039612819210412),(1199,9298244482376448442537),(1200,16913465473),(1201,76171477306276163790143656),(1204,4722911475605067776056),(1205,10552519497145681166350),(1206,102816753819802),(1208,6899915548466227757198),(1210,842270998531358858),(1211,132506252378321),(1212,1918659564040838266886),(1213,8855419053355559501905),(1214,96723216019022086517801008),(1215,105561236906039),(1216,136352327213111),(1217,828762947891413043),(1219,13651153631026661179442),(1220,837765749099577482),(1221,1116976274834137143),(1222,86446461225628508497600559),(1223,132505379938511),(1225,508960090113040446),(1227,1117027414004408500),(1228,990912328639144083),(1229,4722803382616337137681),(1231,100616522227758),(1232,224306882355276),(1233,788221204657979531),(1234,9335169527061367455956),(1235,131945757900847),(1236,11585073225236054728730),(1237,96768432914478),(1238,134706416476306),(1239,9150449853955188408377),(1240,1085481323139809415),(1241,1103514961828012178),(1242,1035948324778795213),(1243,127558852591782),(1244,1080987069696835665),(1245,1085463728604979342),(1246,9298276038911934242894),(1247,1085491220020134095),(1250,7464553198301734487226637532143696),(1251,1085481323139833991),(1252,1080943079768596527),(1253,1085494517279613073),(1254,123709890977992),(1255,563003285104476189),(1256,114912791191690),(1258,136904298930380),(1259,13872528070710124806169),(1260,1139544862251253964),(1261,1094477526070542490),(1263,9335169527061367455961),(1264,9039899997201130422428),(1265,1139544861244612796),(1267,38689205305894382006935574),(1269,1135039612819579088),(1270,1008927827197239452),(1271,4722884447410435112986),(1272,139104597278893),(1273,990912328639299788),(1275,252231819058135054),(1276,11806479192865823457309),(1277,4464512927989479342120),(1278,4722830402015078105110),(1281,4722803380417381056534),(1282,157236270161942),(1283,134702725243050),(1284,157234122432534),(1285,544988887400448062),(1286,8117553796211801292946),(1287,396361851346272270),(1288,48383209693210),(1289,1585333595798102089),(1291,576509135513174038),(1293,842273747042099354),(1294,576493741612089370),(1295,1747432393037717551),(1296,4722645736836559159318),(1297,4722911452513108901913),(1300,1035942277397692616),(1301,19193585690),(1302,130307229155533),(1304,9150269686874108190735),(1305,3408064),(1306,1139531114798792861),(1307,986403780672577675),(1308,170428060852274),(1309,138548934844507),(1312,12618554831199376441414),(1313,1288072928298221585),(1314,9150666030035837517881),(1316,981899081869263046),(1317,1135039612819472588),(1318,27447713802),(1319,1842129481918169098),(1320,1842040971433844776),(1321,139102919286941),(1322,576496490592534576),(1326,15906611389),(1327,16644964481),(1329,70372905140246),(1330,136902151184556),(1331,576496490592567352),(1332,9335169526511208628397),(1334,1085494515534741673),(1336,1139531116543705242),(1337,1139544860908806301),(1341,114363101405199),(1343,157234122432526),(1344,1855545175393804336),(1346,30830486416546749686562822),(1348,120960977616923),(1349,9335174027361318961352),(1350,1558314196654506013),(1352,1558331241366708315),(1353,1504253408134668358),(1354,1135039612752502985),(1355,130305953980587),(1356,104581381537576552160452686),(1357,9334894772295564476554),(1358,1139516821147566234),(1359,684626312560058384),(1360,1585335794821431325),(1361,1089975025887764626),(1362,8929066404872709161106),(1363,38689205310393583587770390),(1367,11806479223652350386231),(1368,1540287703315791951),(1372,8929210533253850742922),(1373,8929215044004196499660),(1374,1135039612752101545),(1375,1139544862318362829),(1376,188024206442515),(1377,1139543212715114672),(1378,2914878331710708572208),(1380,1139547609687875765),(1381,75264561540101164989128888),(1382,93469629595694),(1383,85768417288283),(1384,132502963167313),(1388,986403230916870298),(1389,1139544862318100653),(1390,100615582834826),(1392,119859250954267),(1393,1089994819580321997),(1394,1085463728806281351),(1395,216198623187353617),(1396,103375185313602399072010312),(1397,8855473083357954695207),(1398,14020088512500852293692),(1401,8929066404873044705419),(1402,45084674809870),(1403,9298280541962209190092),(1404,157236270161975),(1406,1135039612819472587),(1407,1094477525197996179),(1409,1094478076094660755),(1410,9335169527061702992077),(1411,986401580642394259),(1413,76473708765688919074701484),(1414,1540294300586934294),(1415,1540294300586934342),(1416,1585329197751697487),(1420,8043708263226202521664),(1422,96218407903247),(1423,1085495068377948360),(1424,544988887132012606),(1425,66194370797589734380519446),(1426,9335137992516986142927),(1427,1666451716680081458),(1429,576510784243474446),(1430,111611974123661),(1432,13577668391508072071215),(1433,8043428983966091583535),(1434,2140056523923073073162),(1435,57128644878783260614418486),(1437,1819489987075645487),(1438,102816485294234),(1440,1139531114798727325),(1442,72846267147485090988753072),(1443,1049465718582927530),(1444,557139214373864309378048557200),(1445,1089991519904153746),(1446,28724166703),(1447,8892380109248801398926),(1449,932356186829086859),(1452,120960977551507),(1453,120411087610010),(1454,10552465453950153457742),(1456,28723388481),(1457,932341891634348177),(1458,1049453076279804103),(1459,3394610782212785913878),(1460,1049465169229701254),(1461,463915846897950737),(1462,103366643761299),(1463,1139543210836074669),(1464,576510784243720206),(1465,1288079525368012814),(1466,70374851567638),(1467,170428060852262),(1468,15436726343),(1469,130304208887976),(1471,131957301805227),(1472,11437499272096421175318),(1474,986402131404865678),(1476,132503030800430),(1477,932341891634372743),(1478,4722645732437975711782),(1479,11437499272096421175334),(1482,132504104607790),(1483,1540357521901477910),(1484,12618608887593540714578),(1485,1135039611141693582),(1489,75262753556493017099337870),(1490,8043712753078981705863),(1491,1859699),(1492,128108541304966),(1493,126458401448070),(1495,1121528814205796553),(1496,1950129011758063633),(1497,70374046162966),(1498,188022394601527),(1499,927843788289327131),(1500,7600923335263932358715),(1502,30790016974862),(1503,1013430876397707463),(1504,1139543211641364653),(1505,6936818041062713081990),(1506,96766553079847),(1508,1540287702913114167),(1513,986399381686542483),(1518,792729753027223687),(1519,9335169526511208620205),(1523,102815948431406),(1524,7600878292673944338458),(1525,1117015860675575864),(1526,8486484172435084238994),(1527,936862535436583047),(1529,8597218666330316988586),(1530,8782600305488014565921114196205597),(1531,12987084341976249262157),(1532,98967926169768),(1534,124528251687765580307742745),(1536,1139544862250991788),(1537,9334894775044209459368),(1539,1892466),(1541,23575750664013640577925126),(1542,1558357077675171922),(1544,157235464822791),(1546,837766299459616934),(1549,1139516821147680944),(1552,96723216019005593306497079),(1553,1139547610761617589),(1554,128104447197230),(1555,9335169527061702738093),(1556,1085491220020134100),(1560,990912328639144093),(1561,136351656640535),(1562,1116994972370542650),(1563,1116992773347287094),(1565,106114751733806),(1566,136354475475033),(1567,10201342041),(1568,15033630809),(1574,1135044011469701289),(1575,10469466139),(1579,1139545409590984885),(1580,62126769537071),(1584,157783677132838),(1590,1067455378080784550),(1591,517946396499173405),(1592,517946396499173402),(1593,1932107468168167494),(1594,96768767614991),(1595,1558308699096301594),(1597,74962293209700666021634215),(1598,69521278340611848713355398),(1608,136354877808745),(1611,134702188298408),(1613,1139540463198101692),(1616,842273747646120104),(1623,224852074258438),(1632,4612231017210392854588),(1634,1040437628540108969),(1635,8080516174183870578843),(1636,53330676514872),(1637,1139513522210095258),(1638,1932087675817869326),(1639,4722722307926835838990),(1640,846779546028318867),(1643,9335137998563024797872),(1647,12215058455),(1648,8486186851289478258711),(1649,9150620988537844391975),(1650,12322861933837510909966),(1651,50179614501320403205255507223513284614),(1657,126447528566823),(1661,136901614207129),(1663,93469830922286),(1669,846779546430816403),(1671,1094495670428459155),(1676,2176950012070290743302),(1677,1035951624051876045),(1679,213858702778378),(1680,1085473625216540847),(1681,544997681681326127),(1683,1013430876934668495),(1687,13872496542763753201720),(1691,1085495068646301872),(1692,563012080190840879),(1693,1013430876397731993),(1694,1288079526509109295),(1697,76170370280882236046180414),(1698,9150404801458388541468),(1699,16643792985),(1700,9298276025712023183453),(1701,157235464822801),(1703,871585959134056323021737558113),(1705,100063678832697),(1706,932341891634348167),(1708,96768164479022),(1709,1490967),(1710,792727003308638254),(1712,96768433111086),(1713,2287648496959042568214),(1714,30790016974874),(1715,842267148361449518),(1717,842268248410013742),(1718,13824811023),(1719,1121528813870096557),(1722,19194306615),(1724,1085473625686343726),(1726,157240632500279),(1728,106114953125934),(1730,19194626062),(1731,28791193614),(1732,136343804387383),(1735,10200997911),(1739,9335137985368885264541),(1741,9150404794861318774800),(1748,25390246441301327309316143),(1749,14315218390085811142728),(1750,9664061455),(1753,85766269542459),(1755,2039922),(1758,19647221518752543628550150),(1760,119858981978135),(1762,12027736552154121953286),(1764,10469728283),(1769,4722884429816101527578),(1776,1135039612819316912),(1777,138553095626845),(1789,10552519508142810587158),(1794,27717009467),(1795,1139543209829400749),(1798,871584748658467005222938746972),(1800,9298275989428407902297),(1810,517963990832734230),(1817,1135039612752240809),(1819,12953264144),(1835,13873032473868390686808)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574520 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1aca063c03514bd 0x16fc0b684b90496 0x14843108c6d1006 0x34dc2d385a319be) (w 0x14ac05780c705aa 0xd04187804f0bd6 0x29c0a98025065a 0x28c04780230f96)) (q (w 0x31b40c285f0815f 0x1f2c02782d50b46 0x29c012832d0046 0x23c05780a3006a) (w 0x363c07e816e8047 0x941a0802300f2 0x23c318803502a6 0x37c057883f0146))) (q (q (w 0x1fb4047804f0fb6 0x8e0478025065a 0xf94123402592c2 0x3ac011894c806b) (w 0x2bfc41f4023804a 0x1e62848158804b 0x1fbc400889d0ec9 0x1d4342408f8046)) (q (w 0x2cc441e40a38046 0x2be0118898814f 0x1f6a063c7050f95 0x324441e40c99456) (w 0x3ae08282d681bf 0x66c12982af1181 0x496130883e81e3 0x20fa099c5d3107d)))) (q (q (q (w 0x16fc41f41418ba2 0x5be2d585e082b3 0xdba0bcc8ab107d 0x8c1b4418f8046) (w 0x6862d5826c833f 0x145a0d5c0230a35 0x8c2fe41b18046 0x6ee01185fe8367)) (q (w 0x17ea0e1c0230bf1 0x116c41f41c78046 0x7962d5846483b7 0x20fa0f7c5ab08cd) (w 0x16f441f41f588c2 0x8162dd883e8407 0x1642113c0230b29 0x8c30e422f8046))) (q (q (w 0x8e601186188467 0x186a11dc0230a31 0x16ac2f842438046 0x9862db883e848f) (w 0xdaa133c267107d 0x8c4a342698046 0x9b62d589ac84d7 0x280a140c5ab132d)) (q (w 0x8c44042858046 0xa7e0118a208517 0x1f0a158c0231445 0x16ac4d242bd8046) (w 0xb1e011887a8583 0x1daa167c0230d15 0x8c31942d58046 0xb7e0118a6285af))))) (q (q (q (q (w 0x1dba171c5ab1575 0x16ac4ef42e78046 0xc660118e0485ef 0x2bca194c0231105) (w 0x2c0c41f433b8b56 0xd7601186608683 0x309a1b1c023154d 0x8c43e43698b56)) (q (w 0xdbe2d585dc86d7 0x2c2a1c5c5ab1595 0x8c4eb43958b56 0xe860118a1c873b) (w 0x1d921d5c023199d 0x16ac57143b18046 0x58601181608767 0x2e321decd0f107d))) (q (q (w 0x8c43c43c18046 0xfa601189e6878f 0x1cf21f5c02312a9 0x8c5d943ef8046) (w 0xf4e01183d287ef 0x353a1fec0230aad 0x8c70644058046 0x10a6011867a884f)) (q (w 0x12fa217c0231ba5 0x16ac42844358046 0x11260118968887b 0x2dd2211c0230845) (w 0x16ac1a344518046 0x11562d58b04868f 0x20fa03bc02300ed 0x8c1ad445b919a)))) (q (q (q (w 0x117e463883e86b7 0x26f2230c5ab1545 0x16ac26944658b56 0x11de0118bf688cf) (w 0x27ba04bc023012d 0x276c41f447f8046 0x120e2d58ab88903 0x2952243c5ab0965)) (q (w 0x16ac4d944898046 0x12ce011875c8957 0x27f217cc02305f1 0x8c59544b98046) (w 0x12fe01187028977 0xe2261c5ab1179 0x8c4a540398b56 0x134e0118b2289a3))) (q (q (w 0x285a26bc5ab0b01 0x8c5fa44e38046 0x21e2d5808689cb 0xe4a277c5ab1549) (w 0x8c1c743938046 0x13de2f1883e871f 0x2d2a169c5ab05a5 0x8c1af45098b56)) (q (w 0x14460118be886bf 0x299a28ac921107d 0x8c16d45178046 0x14660118b7085b7) (w 0x2712276c02309d9 0x8c4be451b8046 0x100601184008a3b 0xca077c0ef107d)))))) (q (q (q (q (q (w 0x9d441f40338046 0x69e01181a684eb 0x44a290c0231335 0x8c5d841138046) (w 0x78601181e08a4f 0x1432297c5ab0fe1 0x16ac0c8450d8046 0x8c08f41918046)) (q (w 0xf662d583d8823f 0x3562011c0230075 0x22743f7403b80c2 0x15061ae88288a6b) (w 0x257a2a5c34f1081 0xd045e1455782ca 0x156e2e181c68683 0x2e022afc5210fed))) (q (q (w 0x15ae3f686d10d62 0x315a2bfc4750911 0x1606316862b0af2 0x163e40c849f1045) (w 0xa7a2c8c1531b1d 0x23dc16a459384a6 0x11463b4595961a 0x1924084813d0b2f)) (q (w 0x2c8414583a306ce 0x1a0c2ca80cf01aa 0x21022cdc0af0e22 0xefa2cec7ff0e26) (w 0x25fc3a845ab83ba 0x21042dbc8290b6b 0x8d40ee86290b82 0xee427e84e10af6)))) (q (q (q (w 0x29a22dcc9010af6 0x16e431681dd180e 0x2b6a2dccdb70af6 0x10445d745ab8b56) (w 0x15ec5d745bb86ba 0x1f2c03583ee8b7b 0x2b0c035c20b044a 0x209c2de843f0f06)) (q (w 0x188c28081bf0b76 0x138427e85ab1202 0x16e421e88a50af6 0x1fec15a84008a03) (w 0x12c40d885a90f3a 0x140c280849710aa 0x138427e89010ac2 0x229416387190af6))) (q (q (w 0x10062f385b9087a 0x10bc2d980f709b9 0x2dbc1f087ed04a6 0x229416a87430b82) (w 0xc3c2b08a8b087a 0x16e45e0857b0c5a 0x7742d1840113e2 0x10062bd84010c5a)) (q (w 0x10041b481dd14d1 0x7a40cf44dd8b72 0x22943e58841056e 0x67e33186b90db2) (w 0x7742bd81490b45 0x16e4200836909ba 0x27c42e081c68293 0x1d6442083bf056e))))) (q (q (q (q (w 0xc3c21e8149033e 0x7742bd85a30a8e 0x1ffc2dc840106d2 0xcd43f685b9087a) (w 0x5262dc840106d2 0x67e0b4833506dd 0xd142bd850b0c59 0x23942de850e86df)) (q (w 0x104427085408803 0xdbc1b888a50802 0x19c1f7436f91ca 0x18a42e085b68803) (w 0x15ec31684e10a16 0xd161b78841068a 0xd121b7c2250f95 0x27b466b40ed81da))) (q (q (w 0x18b470382e502a6 0xdc42bd816502d2 0x524149833f046a 0x6e43b8416981da) (w 0x10cc58f416582ca 0x15ec0df880f0c16 0x15f403587868373 0x17540dc857b1586)) (q (w 0x1fb419a862d0c52 0x145c3f1406b8af6 0xda40cf89af061e 0x1ac41941b98af6) (w 0x5a445282930372 0x26a4080881c80d7 0x22941678663062a 0x1ffc0a4816900d6)))) (q (q (q (w 0x1ae07687b902d2 0x902080c5e706d1 0x23a412041b99212 0x242211ac2cf0db2) (w 0x13841ae823511d2 0x1fe211ac8a50526 0x17040e382b70636 0x151c420823513e2)) (q (w 0x26a42d183b90822 0xc3c6b781dd16de 0x3b42bd82e90202 0x21a4167866300d6) (w 0x5a4452814905aa 0x23ec11d87e881db 0x71c2e0862709c2 0x1b5436b886911a2))) (q (q (w 0x1fcc4d787e304d2 0x9a2080c5a30a8e 0x1f2a0a4c1c710d6 0x3b40804235968e) (w 0xc3c0ee8b6f0822 0x1ac2f38369033e 0x5a4452857b0526 0x3b615b814880d7)) (q (w 0x22943ff82b70a2d 0x36dc42081690203 0x22942ce414980d6 0x18a424289770b82) (w 0x52418786c70c5a 0x67e0b4806b0af6 0xc3c36381691301 0x5a6035857b0292))))))) (q (q (q (q (q (q (w 0x67c0b484e117d5 0x18b431486c70b82 0x15ec0358149061e 0x52607f80a280d7) (w 0xd7432f84e10a35 0x5f414b416985ae 0x114c574417d8532 0x8820cfc3670db6)) (q (w 0x352441741dd920a 0xa6615b82688483 0x2102172c27f06f1 0x134218dc7db0202) (w 0x8ba19fc29911a6 0x13fc618422f8822 0xadc24f858c868b 0x109410e822686d3))) (q (q (w 0xee610a8400844f 0x124451884391879 0x1f2c13582d511ee 0x17a4015808b00be) (w 0x1134060820901c2 0xb2a070cadd015a 0xb7a0f7c0ad03de 0x79423d820910be)) (q (w 0x7bc1e680c10596 0x2ba070c0ad01c2 0x91c0ed41ef86aa 0x2b4073808b0246) (w 0xf2c69d435581c2 0x8a200c409099e 0x27640d087cb0696 0x9b40a381670352)))) (q (q (q (w 0x10e421b84d50ada 0x26dc603843111ce 0x2544207890d02a6 0x38c060820906aa) (w 0x39c0108029004e 0x23a1aac0e1015a 0x1f2c598834b0546 0x59c0d487370342)) (q (w 0x103c2b484d5058e 0x183c2a385e70d4e 0x11f40ed814701e6 0x48c21b842b02a6) (w 0x1004208843111ce 0x8241aa84b702a2 0x39c010802901c6 0x1e1a047c0e1015a))) (q (q (w 0x1a0c06087ff0c72 0x25c44c442a3815e 0x35521aac60f0e1a 0xa8c3e583550b3e) (w 0x84013800501c6 0x8a151c20901ce 0x1f2c0e28461061a 0x5142cf8d5506f2)) (q (w 0x82415182e10c1e 0x135401380050182 0x9b407184b1081e 0x22c0f283810896) (w 0xa4010890d011e 0x71607080ad01ce 0x141aa81a90ad1 0x3ce079860e8353))))) (q (q (q (q (w 0x3cc2a3814f014d 0xb1c39b81a90f96 0x9b41c081c50876 0x1044013820903ca) (w 0x243407184b10116 0x2b407380290042 0x1242053cdb701c2 0x2104414849f03ba)) (q (w 0x23c22680c101c7 0x2b4073808b0822 0x38a053c0a701c2 0x22c05385e70822) (w 0x2b4073844d0182 0x2b9a045c08f01c2 0x1e1c4198177042a 0x55a047c83d0fb6))) (q (q (w 0x38407380210052 0x2b404584630706 0x22e1e68b848043 0x258a053c0cb0599) (w 0x1bf422c40e18aae 0x12e40f7846b013e 0xb7c0208073071a 0x72c59a40e384d6)) (q (w 0x1e603c852481cf 0x4fa079c3150f81 0x1b64448818f163a 0x6a630f852482af) (w 0x71603781090279 0x16920eec32f1a15 0x217413441e5887e 0x87424442158276)))) (q (q (q (w 0x136c5ac811c84db 0xa8e2368490823b 0xa745bb804104e1 0x224435c8a2b114e) (w 0xd5660a87ca859b 0x12b2200c3870579 0xb32204c36102a2 0xb3c244807103da)) (q (w 0xd4606b835104d6 0x10408280151509 0x9ac16f81ef093a 0x6ea212c4530b2a) (w 0x2a4c36e442b8a92 0xeac26384cd0082 0x114c251849b078a 0x82405743ab8412))) (q (q (w 0xb3e10482ce878b 0xd9a218c4a10355 0x10540e2843f9a3e 0x2bc194828b0d06) (w 0x1314672444b8412 0x82405786f50a42 0x118e1048d62815f 0xca2235c7310aa9)) (q (w 0xfd610484e307ea 0x82414c885d114d 0x7ce10481f2890b 0x63a0fbc20903ed) (w 0x8241b6418f8412 0x4ee104813a86db 0x4f209fc209027d 0x82414d413d8412)))))) (q (q (q (q (q (w 0x9a610482688537 0xa7214bc209052d 0x824135429d8412 0xa2e104828a84d7) (w 0x1c8224dc20913f1 0x82414f44a18412 0xac610482b0853f 0x1d6a163c209058d)) (q (w 0x82416a44b18412 0xb5e10482d685ab 0xb7a25bc209149d 0x82452142df8412) (w 0xb9e10482e6899b 0x2dca267c2091229 0x82419444d58412 0xf6e10483da8653))) (q (q (w 0xd8a1aec20906b9 0x82444343638412 0xdae104836a89bb 0x3302280c20919cd) (w 0x82450545038412 0xec610483b08a37 0xfa21e0c2090781 0x8240e743e98412)) (q (w 0xf4e10483d2839f 0x10d2214c2090851 0x82449344358412 0x112610484488a43) (w 0x16322a0c2091325 0x82432045578412 0x15ee1048d428adb 0x11fa15cc2090571)))) (q (q (q (w 0x8241a4447f8412 0x122610484888693 0x12e2126c2090499 0x82456244b98412) (w 0x12ee10484ba8afb 0x134a2c6c209139d 0x82427144d38412 0x139610484e489c7)) (q (w 0xe3a1c9c2090725 0x8241af438f8412 0x1446104851086bf 0x2d9a28bc2090a2d) (w 0x82405d459d8412 0x146610485188177 0x14722d4c20912d5 0x824018451d8412))) (q (q (w 0xce10480328063 0x44a0d3c209034d 0x82428641138412 0x64610481908a1b) (w 0x8a17ec20905f9 0x82405140238412 0xd6610483588147 0x47a176c20905d9)) (q (w 0x824075411f8412 0x16ae1048bfc81d7 0xcfa2bfc2090afd 0x8241b4433f8412) (w 0x3b610480ec86d3 0x157a14cc2090531 0x8240f7455f8412 0x164e104859283df))))) (q (q (q (q (w 0x5f20b4c20902d1 0x8242cd417d8412 0x52610481488b37 0x29a2dbc209141d) (w 0x82407140a78412 0x55e104815681c7 0x8520e2c2090389 0x82413642158412)) (q (w 0x6e610481b884db 0x1652166c2090599 0x82421245958412 0xb3c35c829a8413) (w 0x10963ee87cb15d6 0x130a01ec04f0079 0xab40c744c3865a 0xdb417781f28b73))) (q (q (w 0x1b64352813d03e7 0xbbe5a682cf0d06 0xf3400480550a11 0xff202ac5ef0596) (w 0x8746cd43fd81fa 0xb3c36c83b104d2 0x150c4d18b848b77 0x14041864b16a6)) (q (w 0x23e45154083879a 0x2abc420454381ae 0x210c3ed87ff0fda 0x21022dfc6d90b7b) (w 0x356c04745c98a06 0x17366c383c4811f 0xe241c38af50fb5 0x22c03d8061011e)))) (q (q (q (w 0x137c26d847b089a 0x20c3e58055079a 0xf340048509180e 0x20e6ad82de80f7) (w 0xb7a045c2550539 0x3dc041408f81ae 0x15602a807b0713 0x1ee1d183d708d9)) (q (w 0x10c41458041002a 0xb1c38c88b51456 0x1c1c06584910d06 0xb0c32943cd878a) (w 0x133c1d88489063e 0x26ea218c2c70da2 0xab44c1407d80fa 0xbd2236c26905ea))) (q (q (w 0xb7a179c2f3008e 0xdb214ac3a1052a 0x18c68f42f58d86 0x11ee0c787fe8743) (w 0x173e40a82bb0f31 0x17461c68ccd0789 0xa622e9c6d10a39 0x10fa2eac9a91172)) (q (w 0x1a0c46881c51426 0x332409683b0887f 0x4b65b0828b06ba 0x143e1a1850f0b01) (w 0x15b22ebc2990ffd 0xf541ae45dd89c2 0xf1437a841307f6 0x1fe408587e28bbf)))))))) (q (q (q (q (q (q (q (w 0xce619c851a8bc3 0x541d2864906cd 0x41426283f907f6 0x36ac2254367838a) (w 0xf1434181c51a3e 0xc4c0cb821e87f3 0xa641a788af0622 0x112e275850287f7)) (q (w 0x1f2a262c0810f95 0x25c16744eb8462 0x2443e5451b8426 0x178e0a287b88123) (w 0x1c64228847707f1 0xfa42f145e5858e 0x13c3ed80d7103a 0x127c6db884087d3))) (q (q (w 0x178a1f4c3e90bd7 0x3c6f1859d01fe 0x114c02787db01ae 0x178a2f6c81d07d2) (w 0x17b43f688ef09d2 0x35c40e83e908a6 0x20a1f4c04f0fb6 0x3f42f144e9809e)) (q (w 0x90a2f6c7ed09d2 0x9dc095424384f6 0xa740cc82c904f2 0x19f433980d71aca) (w 0x9e6515867f0cba 0x2e409480591c6d 0x9e412a824f0cb2 0x3a41b0866d0d82)))) (q (q (q (w 0x1f6c515867d0ce6 0x107c71b4059809e 0x1db408c88c88253 0x4ac1878307060a) (w 0x92c12789110172 0x16413c800d0002 0x1b844d086bf0cd6 0x1264170812906fa)) (q (w 0x13d424e884106c6 0x5143dc8aa10492 0x19f442d86730e32 0x35c07483611456) (w 0x210c1f4804f0fb6 0x19d2000c5ed001e 0x5ec0978b770cba 0x196c419878700b6))) (q (q (w 0x6542f3814f0592 0x2e4187832702d6 0x92c1278911060e 0x3a402787db06c2) (w 0x5143dc86c10cda 0x4c14e40599082 0x35c42d86b1114e 0xb24191824280b7)) (q (w 0x35c51c829d0332 0x1960328e368257 0x4a432e837d0255 0x1c64453823b0cfe) (w 0x16402d875f00ca 0x5143dc80f9195e 0xd8424c849f093a 0x210c074804f0fb6))))) (q (q (q (q (w 0x407b85ed001e 0x5432c40598d82 0x2ed4249804108ae 0x1c6444886ff114e) (w 0x16e06b81b10e46 0x127c02c82e11081 0x402787db00b6 0x16e24f828a80b3)) (q (w 0xc3c09783df0465 0x92c12783070172 0x195c33486bb0256 0x241c45380650c92) (w 0x1c6c44886790d72 0x2684094823b0e46 0x3ec07c828b0932 0x16402d81450f72))) (q (q (w 0x3a402787db06c2 0x3dc2f6800f1086 0x13d42f140018002 0x3c421800100b3) (w 0x3c2f640018bda 0x395a02cc0591086 0x36dc2068841131e 0x16e1c3838d101e)) (q (w 0x21a402d8c071065 0x11bc23480610e3a 0x10400186fb08b2 0x424988a7002a) (w 0x1c8c4488a2b013e 0x1bfc24883e90982 0x35c02c81b10e32 0x42f5804f0fb6)))) (q (q (q (w 0x184279829c8003 0xe167826b0d72 0x138a02cc001187d 0x1e840658059079a) (w 0x602787db0002 0x1661948ad10891 0x14740dd84110969 0x2344368874d0442)) (q (w 0xa4c5c086b70d62 0x1ffc2ab883d0be6 0x41416f405b8002 0x2e6129829c80cb) (w 0x145a074c6010f95 0x1a454c40f9855a 0x4a6071881a81f7 0x9aa095c5dd0515))) (q (q (w 0x166c639412f87ea 0xf5c151414596c2 0x1c1c1d180150082 0x138c16f826b0516) (w 0x16540c88819078a 0xa2c03d83288323 0xb7c1358041002a 0x124c1e287070922)) (q (w 0xf1425c87071016 0x2034097882680f7 0xe8c0cf407b80f6 0xa2c1948707161e) (w 0x4414412f878a 0x4f402485d08333 0x1054558808d00de 0x224447b86f31526)))))) (q (q (q (q (q (w 0xb5c145832901aa 0xe3425c82cf05aa 0x67e43788188093 0x772078c36501e1) (w 0x35c05c41b1821e 0x1f646a587848173 0x105c1ea86de8377 0x38920eec8531622)) (q (w 0x29344d0422181ae 0x4be097820907a6 0x1f4a121c2c70ba5 0x59213cc0d70092) (w 0x150441a4165844a 0x5143ff4225901a 0x2a040464145903a 0x9ee2108328811b))) (q (q (w 0x1ee03d82790449 0x20943f08af90fe9 0x9e606b878a844b 0x1be409785970a31) (w 0xf1438887d70f9e 0x28ac104819e825f 0xf14341812f01ae 0x1f6421a87de825f)) (q (w 0x351c1e3881c8413 0x8c40f2428b8f72 0x8c610583b083cb 0x2052151c5bf059d) (w 0x5f2164cb1109a2 0x3184453417d8d26 0x1eac25f87d485c3 0xfcc26543238f9e)))) (q (q (q (w 0xc8c3eb432986ba 0x6e456783288647 0x247c34186d9027a 0x2b8451983c5059e) (w 0x1b6418a82988373 0x1f9c3fc88230f66 0x17bc19181b9059e 0x1844dd82068373)) (q (w 0x129c03986dc8647 0x82c1fc805904d6 0x26bc3f984891426 0x42c08286f908ee) (w 0x714468819f0bc2 0xfe202cc3c50d06 0x11dc3f987cf1426 0x1f6a1b0c3c511a2))) (q (q (w 0x11dc4208a1307f2 0xd8e16f83c511a2 0x1f5c1bec25307f5 0xd8c3fd87e9105e) (w 0x1a0c2c38059099a 0xb3c35c86d9078a 0x1f821b1c5ef03ce 0xca412084e7087e)) (q (w 0xf14341813d05be 0xadc6e085928653 0x1f9c3fc88230faa 0x1fb21b1c5ef06c6) (w 0x1d41e2868301ca 0x5fa1d1c3630f96 0x15542e2831101da 0x1cc43728a1f0d2a))))) (q (q (q (q (w 0x5c32c86490c9a 0x641ff4017841e 0x1c9c37486570792 0x83400b81f705e2) (w 0x7cc0838103041e 0x284c2ef80a31bf6 0x20643f387f91046 0xd8c3e580750746)) (q (w 0x1bd446886d90d4a 0xf1416787410d06 0xfc42c385311466 0x661b087e8802f) (w 0x210450985e50fb5 0x365a076c3c511a2 0xa644e5830f01de 0x1fec41787d70f06))) (q (q (w 0xb7c266801901da 0x1a0c0dc85ef00b2 0x5c16786d9078a 0x14e4287816a802f) (w 0x82c208868f0886 0x1fcc3bd80970672 0x34f40cf85e1015e 0x5c3e580750146)) (q (w 0xf1416786830dea 0x243c41840178372 0xca400c87fb1212 0x247c4a182df0bde) (w 0x5c16786d91466 0x5446c74017903a 0x1663ef82070033 0x1a42c3837d0fb5)))) (q (q (q (w 0x6458c40af8bde 0x17bc02c80af0fa2 0xb3c05186d10d72 0xfc418c84510a32) (w 0x5e3f6810b002e 0x1f7c42783171351 0x5c6034059900a 0x65c0be4017903a)) (q (w 0x40e0a8877a815f 0x2922083c531025d 0x125c3ed840108ce 0x203c083843700f2) (w 0x30d203cc0170bde 0x2ed457c87ad028e 0x114c11287db151a 0x247c3418707025e))) (q (q (w 0x1e42f78a33078a 0x94200bc0170a62 0x240c24f8253056e 0x41e24f822080f3) (w 0x164364868315f1 0x301a02cc10b0fbe 0x20f400bc81d002e 0x20641b487d4825f)) (q (w 0x1fa20bec823103e 0xcf43f989af0aae 0x3941d08a0482ff 0x194c2e587451122) (w 0xacc6b2419784a6 0xbd41898311032e 0x94c0858531043a 0x8842ab87d6832f))))))) (q (q (q (q (q (q (w 0x42c4208d5300f2 0x5f42f7812f02fe 0x1fca00bc5ef002e 0x118a03cc7df032e) (w 0x1e340a884ad1b1e 0x42c129861100f2 0x354c3f987df00b2 0x16463887da80b3)) (q (w 0x17bc09787ed0216 0x301c3ff881d002e 0x104c278823a802f 0x1bc039824c80b3) (w 0x15f413582170436 0x153c19f87e080df 0x140c3fa4079893e 0x138427f84fd125a))) (q (q (w 0x4be49685168217 0xc542dd84090a2d 0x15b20bec7ab0fba 0x65e0a8817f986a) (w 0x49c0dcc2550219 0x4bc16f826b053e 0x42c322877b032e 0x1fbc3e789af01ae)) (q (w 0x211a085c4c10fca 0x3ca097c4d10592 0x1fcc3ef87bf04a6 0x1b9425384ec832f) (w 0x354a02cc0591426 0x16a103c8410bde 0x20a43ed849f01ae 0x21042f787ed040e)))) (q (q (q (w 0xa54259405b8ffe 0xb1c36880fd062a 0x16e02d8c06840f 0x134a110c3690fb5) (w 0x146a112c2df01ee 0x36f40f9424d80ea 0xeec00b41f3827a 0x3f46a2425180b6)) (q (w 0x111428b8511135e 0x11e44f18525061e 0x11544f982e308fa 0x94402d85ef002e) (w 0x5441038138852b 0x26bc23a8d4514fe 0x16c1e285170d06 0x313c2ea42c98bde))) (q (q (w 0x24b442087ed0fb6 0x9a214ac5ef052a 0x11f417142f18ad6 0xbd622a89e313e6) (w 0x9ac16f81b90fc9 0x6e60938593053e 0xbd43f6863b1085 0x12b46c782f1061e)) (q (w 0x5c14a87db028e 0x94612885ef00b6 0xb3c331810b032d 0x5c02d82510bde) (w 0x1bc00c87748217 0x2ee418a817d05b6 0x14d4316856f0216 0xb1c39b82c9061e))))) (q (q (q (q (w 0x5c27e85ef04a2 0x363c0dc401980b6 0x643ed8147095a 0x17bc02d80170982) (w 0x17bc16386d10b7a 0x2ef200cc7ff180e 0x1fb4129873f14f6 0x125c25784ad1b1e)) (q (w 0x10dc22a8b250fb6 0x17bc02d80170032 0x1b440e9851c80df 0x20f43dc86b10296) (w 0x210415b8c6f1702 0x1bc3f687db01ae 0x472037c05b0bde 0x301a085c0551692))) (q (q (w 0x17bc3ed406f80de 0x85462787ec823b 0x128c1c8417d925a 0x1a445da84950dd6) (w 0x2ddc26c8013089a 0x121435886ff01ee 0x2abc18b86d1042a 0x13fc3f688411086)) (q (w 0x47406b8d8902fa 0x16c00b853100de 0x5e3ff801907e2 0x20a46a381451081) (w 0x16e18a83fc8033 0x1be4078c4f0145 0x2104419849f0091 0x62406e846c8093)))) (q (q (q (w 0x2ee45db8b5d007e 0xb1c3688049102a 0xb3c33183c50d06 0x1bc3e58829002e) (w 0x1403b40498fda 0x28c07b84db079e 0xc3c118406f901e 0x11f4287862b0e9e)) (q (w 0x27cc47282e30702 0x1bc41440dd8a0a 0x12428280dd0f96 0x1f6c00b801908aa) (w 0xa4c076881c8033 0x263426683fa8093 0x203c024819f105e 0xb1c36887ed04a6))) (q (q (w 0xb5432e83c50d06 0x1be10387b88093 0x18ac18789810a2d 0x27cc22685b30b82) (w 0x1ba06ec2d50e86 0x1fb412980dd0a0a 0x161c00c804908aa 0x102c208811e8033)) (q (w 0x144d8842d07a2 0x39459982ee8093 0x1a0c024806100fe 0xfc02f87cb169a) (w 0x1fb400c80171082 0x2072024c8290fb6 0x1fb40248841020e 0x50c50640499052)))))) (q (q (q (q (q (w 0x16ac24787a1089a 0x10344808387093e 0x1e1c21d807f138e 0x1c02f87cb0066) (w 0x1c1c16387db007e 0x127c095405f878a 0x5c02f82b700df 0x6600c80491082)) (q (w 0x20a2024c2010f95 0x129c2bb40198032 0x105c2a08b111426 0x6400b842280bf) (w 0x2104110883c80ff 0x20a400c807f01bb 0x1fe16882388033 0x1fa072c0191085))) (q (q (w 0x1d7c27882bf0586 0xb1c1a683530a2e 0x21042e18587062e 0x20f203fc7ed01ca) (w 0x170c267823903b2 0xd34487819b1082 0x1b443af8843062e 0x643f6807f058e)) (q (w 0x18c09e40199052 0x31406181e10cae 0x58c329821f03ae 0x1fe6c78b8080c7) (w 0x13f453884af1851 0x13342d480f708aa 0x11fa061c14700d2 0x2c9427087b315c2)))) (q (q (q (w 0x10dc18184af137e 0x5443ba80c30f62 0x1a0c3d080c3828e 0x1dd2062c017078a) (w 0xb1406240e582a2 0x3b618a830f0032 0x142c39d83810b01 0x1d3c60a8c7b0af2)) (q (w 0x197403f87b90fb6 0x2f7c244820b05aa 0x1fe1e286830186 0x8443dc814b0f0d) (w 0x3b4244807f0f96 0x210400c830f062a 0x25e203fc7ed002e 0x724021801104ae))) (q (q (w 0x16c5048a7f01e6 0x198c1e286830f72 0xb0c15f83b1059e 0xd0c06240c38a2e) (w 0xb1400b8bdf0e9e 0x643ed81270416 0x1f2c10884c8818b 0xb14061814b018a)) (q (w 0x1fc28b83b10532 0x6416386d10fda 0x40a03fc8431082 0x145c1d88777043a) (w 0x14d413680e48187 0x3b62b7822e818b 0x3963dd821d01c9 0x10c00882570369))))) (q (q (q (q (w 0x29fc07981eb0392 0xf14341805b1412 0x1ee2008c2cf0cc6 0xc5416287a1028e) (w 0x1e2410c806280b7 0x18e3d1814b1392 0x18ba079c14b0f09 0x125c2e0852501da)) (q (w 0x3cc2a485211a5e 0x1ee4285806304da 0xb1c3a687370da2 0xc5418783c50d06) (w 0x16c24483130622 0x18c0a380c480c7 0x39202dc31500b6 0x1e840a383b10022))) (q (q (w 0x1fb402d8517058a 0x5c03f88410032 0xf7416840119086 0x1d7c0cd82bf0472) (w 0xb1c1a685170a06 0x1fb418b85c30b0e 0x27ea00cc0111082 0x133c16185710ae6)) (q (w 0x1b443a681c70962 0x1fbc26e82c70a92 0x70a02dc5c30fd6 0x20d42c481630e4a) (w 0x11cc2a8406383a2 0x1d34031857510ee 0xf7428b82bf0336 0x1d7c11c81d10a06)))) (q (q (q (w 0x21042e18317058e 0x64420805b069a 0x463ff8011002e 0x6620b83671621) (w 0x1fcc0a3877702fd 0xcf4095405b8a16 0x4428982cb135e 0x42c3f240638fe6)) (q (w 0x125c3ca8ab102a2 0x11340ed8c2905fa 0x1fa402d80a909fa 0x1fac3f9801100c6) (w 0x16e00b83c50e0e 0x1fcc289833d0869 0x18b43a989e280c7 0x1fa427e80c3061e))) (q (q (w 0x1d3402d87ef00c6 0x1fd43f582c70e6e 0x16e00880170fe6 0xb2a031c0d705d9) (w 0xadc03140118022 0x16c42080110fb6 0xa1202dc94901ee 0x127c20b86a1026e)) (q (w 0x16c008808280ff 0x127c10487dc80b7 0x30e0f287ca8107 0x10dc5cd87350155) (w 0x184400882a2818b 0x2cec218401180b6 0x133c03687490c92 0x43202dc2c70da2))))))))) (q (q (q (q (q (q (q (q (w 0x39614f826b013a 0xc7c04e82b904e5 0xb5428b829f0cba 0x4600887fe81db) (w 0x3ac3c580d50755 0x1bd434182e7071a 0x3561e287110e0e 0x3ae1bd83d70aed)) (q (w 0x3ce159821b031d 0x25ea072c0e505bd 0x6d2081c1ab0916 0x10bc09e81cb0086) (w 0x41e06980cd05f2 0x13ea085c49f0449 0x5343dc410d82a6 0x20a40ea80d71412))) (q (q (w 0x19740868b80823b 0x75406b811d0cfe 0x1fb460380011052 0x43638a88148003) (w 0x19fc2d688690739 0x35c45385b713ee 0x179c000411d8576 0x9ac00a89348003)) (q (w 0xb5439580d302f6 0x1074075835c802b 0x49e254827a81d7 0x20621d80810315) (w 0x19741358c750539 0x9c414d412b85aa 0x1040bb8071053a 0x11c0e4869a828b)))) (q (q (q (w 0x34c09b835b07de 0x1cdc075417b819a 0x51409f40eb858e 0x4ee44886b90276) (w 0x1dd20a2c5910331 0x8b40a687b10692 0xf1434182530256 0x10aa07ec2df01fa)) (q (w 0x203440a85cf021a 0x5340cc410d9022 0x1efc0b680a682fb 0x1843c88db71312) (w 0xc1358a0904a6 0x1ae41e28683028a 0x54c3ed8055059e 0x5f43f68199009e))) (q (q (w 0x15340718bb68007 0x13040a282df01fa 0x66400083c50d06 0x6001817d0fda) (w 0x1eac53f81550271 0x1fb40be80030002 0x66402783c50d06 0x8c0a287da8003)) (q (w 0x13c0cc817d02aa 0x13a2000c0010f96 0x6000817d15c2 0x2122001c58b0465) (w 0x90424f81030a82 0x1a32011c12f102e 0x49c21a84a701d6 0x1d5c28687b0814f))))) (q (q (q (q (w 0x13d421340e38eea 0x38e1c980e31c22 0x27aa075c22d0f95 0x2c41d485250ac2) (w 0x2143e540b1886e 0x3f60c687ca810b 0x702081c1830f95 0x6f43e5412783ce)) (q (w 0x4e60ff87ca825f 0x1f2a0a2c1fb0f95 0x8a43e5417d830a 0x60e0fc87ca82ff) (w 0x1f2a0c2cb4f0f95 0xcec3e5418b96c6 0x65e0f38a9a831b 0x1f2a0cfcbdf0f95))) (q (q (w 0xb743e541b59176 0x6f666887ca8373 0x1f2a0e0ccc70f95 0x113c3e541c99a42) (w 0x75646587ca83a3 0x1f2a0ebc45b0f95 0x79c4ba41d988be 0x7965f987ca83c3)) (q (w 0x1ce20fcc1e70e1d 0x79c3b641fb83ce 0x8061cd87ca83ff 0x1f2a103c3af0f95) (w 0x2b943e542118986 0x86e53687ca8433 0x1f2a10fcba30f95 0x215c3e541fd83fa)))) (q (q (q (w 0x8b65c587ca8453 0x1f2a117c9390f95 0x8ac3e5423197ba 0x45608a87ca8457) (w 0x1f2a11ccd550f95 0x6243e542418a2a 0x5960b287ca8313 0x1f2a128c3410f95)) (q (w 0xd5c3e5415782ae 0x79e0f3842484af 0x1f2a136ccc50f95 0x2043e5407d80fa) (w 0x4ae09587ca8103 0x14a2138c3230f95 0x152416a80a70e56 0x2ec06c8500814f))) (q (q (w 0xbac13dc177053a 0x224c02180e6850b 0x172a073c7eb07de 0x39c129831304f6) (w 0x316407981a704ee 0x1a9416386d10426 0xb543a182cf0d72 0x28ac0098d1881cf)) (q (w 0xec418988a70172 0x224403182af01e2 0xacc16786630d72 0x41a031c0630027) (w 0xc4406986530ab2 0x332424482ed039a 0x39a05cc2cf1122 0xa12069c5f31a72)))))) (q (q (q (q (q (w 0x122444982770566 0xb3c35c86a50762 0xe1c1e1840e81e7 0x4fc24a84c700c2) (w 0x1c6444886ff0e16 0x13ac04041078e46 0x1c7c2af877c8103 0xc4c18880ae84ef)) (q (w 0x1ae428b8489171e 0x1c5a057c253059e 0x1b6435c866303d2 0x43ff41e9862e) (w 0x46000801084f7 0x2104407805f1065 0x1cdc38c8829107a 0x1ffa02fc611058e))) (q (q (w 0x18e3f6800100c6 0x20f2142c21d0761 0x403187ff01ce 0x18c3ff883d1a46) (w 0x16f2073c6110002 0xa4c000883d01a6 0x9ec03182c70da2 0x1a9a069c7ed01ce)) (q (w 0x400b40e7810e 0x36dc06985e701a6 0x12c1e240178022 0x5b410583548097) (w 0x5cc05c882881a7 0xb3c35c8b8f015e 0x4e13d87ed0026 0x1ac5c780d30911)))) (q (q (q (w 0x5e00b82cf0d72 0x4e00880131b6d 0x5d418881ed03e5 0x1b445c785170912) (w 0x1ae444886a5058e 0x1fb400987ff059e 0xd9417940af8002 0x36405d80f30c92)) (q (w 0x1a940bb829d0062 0x94c16786630d72 0x2bc05cc8330063 0x4c3f680010ffe) (w 0x442f380111b6e 0x1fb400b827a8027 0x1e140a5892e802f 0x1ffc1f581770a2e))) (q (q (w 0x4c0008b8f002e 0xb3c35c82c70da2 0x51c6d940178fda 0x198c07887a10762) (w 0x1ffc00982b5059e 0x2e400087ed002e 0x43f680170ffe 0x442f380111b6e)) (q (w 0xdfc58f8abe8027 0xa4c00085bc802f 0x2be00982c70da2 0x210c419803103d1) (w 0xb3c03187ed0ffe 0x21d2000c0130002 0xa5c14d831d041e 0xb1c36882690912))))) (q (q (q (q (w 0x2ba009c2cf0d72 0x2bda000c0011b6e 0x11aa018c98f136a 0x179c057406394a2) (w 0x20a2000c7db0002 0x240407340af8846 0x42f480108173 0x4663e895a8003)) (q (w 0x216c38c81ab1051 0x1de03b88288177 0x102a069c2810351 0xd243c340d995fa) (w 0xfc0c4807c81cf 0x1e1c20c811e81e3 0x2079c841101e 0x3c000411f85d2))) (q (q (w 0x20442668788801f 0x60c11489b902d2 0x306c07b814501d6 0x2f9c10883d90d12) (w 0x5a6000832d1052 0x111c5b684ab1801 0x4196816905a6 0x37c4c0855a82d3)) (q (w 0x1d343ed88411086 0x246206fc199058e 0x2cf4186818d0a5e 0x92c09541758002) (w 0x27840ae830702fe 0x33ec01c860f09b2 0x3dc11284971882 0x22443ed8a2b01ae)))) (q (q (q (w 0x2f9c0b58567059e 0x66452980b90002 0x91c04384d71846 0x89a01cc8290002) (w 0x1e1c1d888670c2a 0xb1c39b871903a6 0x50c62040878ffe 0x2e63ed80d7044a)) (q (w 0xec42c684f50005 0x21c05c89310f72 0x1d7c3ff883d1086 0x20a401c8199058e) (w 0xe612e80008007 0x2043c25f0001 0xc9c00040b9824a 0x4ae1988000824b))) (q (q (w 0x20a1c32f0001 0x46c000417982f2 0x46608c80008237 0x208bc1170001) (w 0xcac00041a98602 0x43e08780008357 0x20f4c3050001 0xc2c00041f38612)) (q (w 0x89618380008423 0x2113c3370001 0x47c0db4229861a 0x94e08f825a836f) (w 0x212cc11f04b1 0x2f9c000425b84ca 0x4be097800084bb 0x212fc2670001))))))) (q (q (q (q (q (q (w 0xbec000426384c6 0x99e19a800084cb 0x2134c3330001 0x1b34000427b85fe) (w 0xa564b680008503 0x2151ca070001 0x2cdc00042b99592 0xb0e4cc8000857f)) (q (w 0x2012c0250001 0x28dc00042c996da 0xb6e489800085a3 0x20c6c18d0001) (w 0x65c00042dd953a 0xb9e6b58000832f 0x2174cb410001 0x2f4c00042eb9942))) (q (q (w 0xbbe665800085db 0x20dec1bd0001 0xef400041c18382 0xbce08f832485e3) (w 0x217ac5530001 0x75c00041d583aa 0x7660ec800083af 0x217cc34b0001)) (q (w 0x120400041e183c2 0xbf6583800085f7 0x20fdc1fb0001 0x81c00041ff83fe) (w 0x3a60748000840f 0x217fca1b0001 0x28d400043018f8e 0x87e10f80008607)))) (q (q (q (w 0x13920fec1fd0001 0x13bc0004305823e 0xc2627b8000860f 0x206dc0db0001) (w 0x8bc00042d385a6 0x1360268000845f 0x2185ca730001 0x1a24000427584ea)) (q (w 0x2460488000861b 0x208ac1150001 0xac000402d805a 0xc4659e80008057) (w 0x2120c2410001 0x59400043139ace 0x946128800082cb 0x218ac3450001))) (q (q (w 0x6c400043179236 0xb3608f82cc8363 0x218cc11f06a1 0x47c07640019806) (w 0x39608f80e481db 0x9ca0bdc11f02f5 0x47c09d4273823e 0x4e08f80128277)) (q (w 0x20f440781dd1065 0xb1c38c84c11052 0xf1438382d70de6 0x33fc0b540038006) (w 0x1f741428778823f 0x3343ed42858fa2 0xc8e173811e863b 0x3dc03083258622))))) (q (q (q (q (w 0x1f6c193ca2b114e 0xe00182cf1122 0x22145bf82050c5d 0x89c181850511d6) (w 0x5b40c54205822e 0x20cc053820b03a6 0x3c308851d1082 0x1ed2053c2c70da2)) (q (w 0x1f5c3fd8909060a 0x5b4053883c82db 0xc1678205001e 0x7646c0822c814f) (w 0x45c0d581d704ea 0x5e40fa8308840b 0x30ec11683038626 0x4bc12e827502d6))) (q (q (w 0x1f8412487aa860b 0x3dc51583298fbe 0x8164148205060a 0xc164208d5b0215) (w 0x3b651580d701d9 0x20d44238849148a 0xb3c44887dd1002 0x242407688308657)) (q (w 0xc143eb88270ff6 0x81416788911082 0xb1c16787191122 0x36dc05380030a56) (w 0x5fc11840a78006 0x127c03f8a1081db 0x1fe407884116f2 0x8163ed883d1052)))) (q (q (q (w 0x29e0018db7014e 0x21040b683270105 0x3c6db82cf1122 0x29c001861105d2) (w 0x45c04283248107 0xc9c02a83290016 0x210426884e105e2 0x5b419387d682db)) (q (w 0xb1c16787191122 0x36dc04180a70006 0x18402440838006 0x224406b88a7053a) (w 0xdb43ff40498d72 0x20c6db8204814f 0x4bc24140038006 0x2be05780028107))) (q (q (w 0x2ba0b6c20b08f5 0x2a001c0030bd2 0x2e2411640af8232 0x20e45e48814840b) (w 0x8c65cc8903093e 0xf3c5c483bf09b5 0x4bc095845502d6 0x13ac1d8827685d3)) (q (w 0x1c1c11842778416 0x2e544b142f1878a 0xc9e275815c860b 0xe12196c0610279) (w 0x2144c789b1136a 0x20a400582f1065f 0xc2422681f503b6 0x14ac123812f0006)))))) (q (q (q (q (q (w 0x76c099815883eb 0x4ce102832f02d6 0x2e24561861f1005 0x258a0a0c14102d6) (w 0x50420284eb01da 0x9ec118844d02b2 0x1c1c1638719022e 0x4640058133078a)) (q (w 0x14ac123812f03ea 0x1f5a099c00302ca 0xb3c44881331456 0x3612099c1f501ee) (w 0x1e0a0a0c7091122 0x1f5c413880b16d6 0x18422681410462 0x3b4102852d1232))) (q (q (w 0x5e405c81d9106e 0x4cc0d48265048e 0x1fea099c003025e 0x5e61d8814184ee) (w 0x22441b68a2b0fa1 0x100c12b41f58db2 0x5ac08f84df03ca 0xc4411480b3106e)) (q (w 0x47e0b2830702ea 0x82c5ca81f5059d 0x8a418781fd01ee 0x80c168417583d2) (w 0x26ac081800b00a2 0x97c41b816b1ac2 0x4cc12381750172 0x1032081c00302ca)))) (q (q (q (w 0xcbc4c781451756 0x23ac02e8b5b01a2 0x50c0ae40d186e2 0xa0c07a815e8267) (w 0x74099815f844a 0x356410f8193004e 0x5ac56c86090806 0x59462685a50b46)) (q (w 0x31041ed401d8102 0x20a43ff87b91086 0x57c0a1828d01ea 0x10345d48029003e) (w 0xa542ec860f0b3e 0x2e545c4814517f2 0x2d6c2c2801d0416 0x34401883810706))) (q (q (w 0x2046db8165023e 0x57200ec0030206 0x8140428081043e 0x216c368836c803f) (w 0x1ee44218a2b0642 0x2e54013c7db0ffe 0xcbc0d2801f0416 0x40c001827b0016)) (q (w 0x46408b80f700aa 0x214206401f803a 0xe1c05d84110016 0x125c3ed8a111456) (w 0x82c5ca802700ba 0x45c08c801f0382 0x40c001801d01ee 0xf94171401d80aa))))) (q (q (q (q (w 0x158c1df85a316b2 0x36dc177816b1712 0xd1c1c2401f844a 0x81c06385610186) (w 0x117400f8007189a 0x63424189190166 0x502013c1651b6e 0x2e245fc83b10362)) (q (w 0x7c013820b172a 0x2cc22e8225061e 0x63408f89190906 0x40c0018db702ca) (w 0x1da00ec389003a 0x1da00fc02b0bd2 0x7c00e40298056 0xf3c1768482803f))) (q (q (w 0xc622a812f05d2 0x67c01882ff1ac1 0x604155405d8bd2 0xbf403bc96301c2) (w 0x974097848304c6 0x20a202ec05d0bd2 0x1744208d610312 0x50c0bc405d8bd2)) (q (w 0x8945fc830f05d2 0xdbc5c482eb0452 0xb2c027805d0416 0x74001801f0bd2) (w 0x176015800a803f 0xc4c4cf832d1ab1 0xb3c44880f71aba 0x30e00e801f0232)))) (q (q (q (w 0xab415580c105bd 0x3dc0c187ff0912 0xbac105801f009e 0xc0618b8906de) (w 0x2e241b78001003a 0x6001801d0186 0x1c640718add0059 0x218c3da402d858e)) (q (w 0xc3c0f440c78ff6 0x31c13b802d01c3 0x2e2417580011086 0x30c105836f09d6) (w 0x267c02e804f022e 0x7c08d81190016 0x600e80030bd2 0xe0428ba50471))) (q (q (w 0xb7c02280cd1815 0x230c43384d50996 0x1ff43a387af002a 0xb3c44887d10ff2) (w 0xf1438882c70e32 0xafc07f812c802b 0x5414c87d50f56 0x1b64308830f044e)) (q (w 0xaf41044015859e 0x2144ad8387093e 0xfc4308801504a2 0x210441e800f022a) (w 0x5612380011052 0x5441e807f0fb5 0x35d419440159052 0xc12881ab0022)))))))) (q (q (q (q (q (q (q (w 0x413a816b1876 0x15ea00ec25d022a 0x210400fc49f0442 0x2244123801d0656) (w 0x541638719059e 0x214191401d8002 0xb601283110016 0x454016801d1051)) (q (w 0x1c64011401d848e 0x740008015058e 0x3743ff40159052 0x37c167889102d2) (w 0x127c06b8208803b 0xb7c41e8c3305be 0x7400a80f70c22 0xb7c00f8c32803b))) (q (q (w 0x400e883d0332 0x56414801501ee 0x7613580d70509 0x7bc229808d103d) (w 0x3400183870416 0x10424e801112b6 0x35c453819100c2 0x1f6c1678891058e)) (q (w 0xb3c44880c9022a 0x77440d400d9b6e 0x1f7200fc809103e 0x203c00c883504f2) (w 0x1c1c03d80c9003e 0xf1444887190dea 0x36dc00682cf058e 0x2022006c001002a)))) (q (q (q (w 0x3441440158252 0x2144d88d96801b 0xa2c113824101de 0x3400082470fb6) (w 0x2ec6be881c8033 0x5c18580b70822 0xedc3018607163e 0xfc40df84970fb6)) (q (w 0x5c00c8828802f 0xbca00bc00d0002 0x1842e1827d0976 0x151c6128195038e) (w 0x16d200cc95d12c6 0x210c04885c309ce 0x5c0068841103a 0x75a00fc7db0002))) (q (q (w 0x63c187820b0006 0x1c8c3dc86d90532 0xadc40e848b039e 0x210c04887ff093e) (w 0x340008841103a 0x1f6c00f8017022a 0x299416d8d78803f 0x101a020cb95189a)) (q (w 0x16942c283e516ca 0x1ee2022c16512ba 0x356403084290362 0x11400581930822) (w 0x454626800302d6 0x131a02ec81d02ca 0x51420583c308a6 0x28a203dc81d09ce))))) (q (q (q (q (w 0x15bc2198453181a 0x10442738db70466 0x3dc125821080ff 0x1fc1878a2b1472) (w 0x234411d841100f6 0x216c358870b120e 0x63c36886d30dae 0x1f6c6db805d0416)) (q (w 0x139c0b280410ffe 0x1ee202ec81d1086 0x184148842905ea 0x263c6ac85d9017a) (w 0x2c0c980870822 0x3134001816b008a 0x11640e811502ca 0x1ee30782a30601))) (q (q (w 0x36dc06b8453020d 0x23640e84e70fb6 0xe1c1e180d70e01 0x4540a2895b0816) (w 0x24640e84e70fb6 0x1b4c385890700fd 0x20da03fc36d0da2 0x3dc10881350506)) (q (w 0xf44596859d07c6 0x158451480d708a6 0xc3c190807b0f72 0x8ec208809100fe) (w 0xab4022820b011a 0x20408a849700ba 0x1043ff87db1b6e 0x207442184e702ca)))) (q (q (q (w 0x104046848a8083 0x3400f881d1086 0x5e4148001002e 0x1f6c4c0806f1081) (w 0x6200fc1990ffe 0xd3c14c820b039a 0xb3c36c8165056e 0x207442082c70e9a)) (q (w 0x340cc87ff0fb6 0x1f6a00cc001003e 0xc144ae8c251aea 0xb3c4488165172a) (w 0x5cc12988ae8083 0x39452886af019a 0xa6402c84cf0936 0x208c40d8825056e))) (q (q (w 0xb3c35c86d91012 0x1282022c2c70e32 0x1144208843093e 0x6402087ff0fb6) (w 0x5c0068001003e 0x1cc25b400d9052 0x11dc5cc89a10cb2 0x114c0828109101e)) (q (w 0x1c1c1638719103a 0xf1416788910192 0x40068db71052 0x5e014800d802e) (w 0xb1c38c805f0d59 0x3c40794019907a 0x3400080191082 0x6f2000c829002e)))))) (q (q (q (q (q (w 0x200bc16b04ce 0x14b2000c00d0bd2 0xe12006c16b1b02 0x136200cc12317de) (w 0x6200fc4f903b6 0x14ac1818d1b010a 0x400f8055005a 0xb60978302803f)) (q (w 0xb4020c2030451 0xc92022c2470a56 0x2c02284df00a2 0x91c295802d004a) (w 0x125c3838b98804b 0xf3c1f08525078a 0x246422684fd09b6 0x3613a800c808b))) (q (q (w 0x14626d89d10a49 0x30dc1ac82891841 0xb1c368815b006e 0xf143838b99092e) (w 0x166105851c806f 0xa5416386d1006e 0x13fc4e680bf05f2 0x1c1c5cc849700a2)) (q (w 0x1c112830f078a 0x140228919089a 0x9740068001003e 0x2bd201bc247004a) (w 0x203c5bc87db1116 0x2e40b580ed008b 0x97448c844d006e 0x91c00f8025000a)))) (q (q (q (w 0xdc0908044806f 0x940028919089a 0x24640208247003e 0x91c00f8025000a) (w 0x961328394803f 0x356201bc0610975 0x1064ae89630346 0x116092829506f1)) (q (w 0x17623082e50341 0x9aa02fc31102d5 0x44037ccdf00c2 0x1dd203dc12f0006) (w 0x3fc086806902aa 0x543ed826b05be 0x1d3412881ab19be 0x30ec0a9807b058e))) (q (q (w 0x91c12e827502d6 0x3200ac001003e 0x40a9801500de 0xbba006c25d048e) (w 0x131400e40158172 0x944187801100c2 0x7c006812f048e 0xc1058242803b)) (q (w 0x7c006812f003a 0xb3460882868007 0x7606b86b916ee 0x229c00e80611789) (w 0x1a0c001801d8fb6 0x91c00682cf078a 0x3416386d100b2 0x34dc2b28b448007))))) (q (q (q (q (w 0xb3c341801c801b 0x345c4800f078a 0x7c00a816b1712 0x91c000800304ba) (w 0x10403085cc801b 0x1fdc5b5877c802b 0xec422687fd0fa2 0x2e4147830f02b2)) (q (w 0x2e54062816b03b2 0x82c0a284eb1712 0x14ac001800d002a 0xe123800104ba) (w 0x92c3ed8049059d 0x3604080400d8452 0xc3c18887db001a 0xe001884103e6))) (q (q (w 0x1df2006c1510f0d 0xa00ac7f7099a 0xe1c4ad40038712 0x11f4161401d892a) (w 0x183c189838b02de 0x4941b9822d184a 0x7e00782db06ea 0x183c00c83810ad1)) (q (w 0x325c13f80870016 0x7c0da822502d6 0x2c44ea826b00c2 0x401e800f1a36) (w 0x1644073401984ba 0x1a0c3ed880f02aa 0xc0008019078a 0x2da41c54019831a)))) (q (q (q (w 0xdd41b984d91ac2 0x8a40f980070a5e 0x400c83070622 0x372416f40198006) (w 0x53440e87db0b22 0xc6db80190002 0x13f469340198712 0x74c431401f8c4a)) (q (w 0x1ffc41e87b91086 0x51c68d89d5003e 0xc00c800102a2 0x1ee42388842807b) (w 0xf9c4e683b50372 0x10e40a588ad0a4a 0x468d89d5003e 0x63a00fc2e7170a))) (q (q (w 0x20f40e987a1056a 0x1843ed87ff003e 0xf143418019027e 0xf466f82cf0db2) (w 0x2f240dd40198006 0x1a0c0a887db101e 0x246422683c50e0e 0x2e6200fc001031a)) (q (w 0x363c5cb403d892e 0x113440787db003e 0x6341e287071232 0x34408f40198032) (w 0x7e00080030162 0x30a41c585611399 0x1c1c01e8225052a 0x113422e80b302d6))))))) (q (q (q (q (w 0x24642418b89078a 0x640b2801f004e 0xe240008003031a 0x35c030801c8033) (w 0x20743ed84530b9a 0x6408a83c50e0e 0x203c3c58832803b 0x1c1c3ed80d7103a)) (q (w 0x36dc00c801d078a 0x3e415540038006 0xc540c080210ffe 0xc3c027800105ea) (w 0xac02a831703aa 0x117416040198006 0x2efa00ec4fd0152 0xe145c2840d0222))) (q (q (w 0xaac22e81390246 0x8a41898d1b016a 0xa540008055062e 0xc01581d5051a) (w 0x8601d813e803f 0xc00f80c10552 0xbe43ff83b10416 0x754187804f003a)) (q (w 0x1a0c0008d1b16fe 0xc5c1148313078a 0xc165802b00aa 0x6600185e90032) (w 0x2c06d818b153d 0x8740b582810302 0x145c1d882ad0416 0xc3c0a182690ffe)))) (q (q (q (w 0x75441e802b009e 0x42005c0030056 0x82c140881d006e 0xc3c3dc87ff0762) (w 0x64015804f03aa 0xdda005c00b0006 0x4ac00b845d1712 0x5142d240178152)) (q (w 0xc4c00b80c50c8e 0x75418b82291a36 0x10dc001802b00aa 0x5142d340178002) (w 0xac09780111752 0x421b88970006 0x6617582288023 0x74404985a706de))) (w 0x10dc00180170022 0x178002 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15436873774),(1,15436529710),(5,1080990368298909742),(6,15100747792),(7,2072769),(8,74962293182698311791239214),(9,309519466605533047057358880806),(10,10552465457247882313754),(11,9150670554527863881774),(12,824253301218672794),(16,1288126261591654422),(17,871585959134209482797430194273),(18,626472622134466427839134916723),(20,1117019166459158711),(21,13893034119),(22,68312389252331040823722030),(23,517963989893177373),(24,42041866001032965319858502171200741422),(25,4362461201),(26,8892398120348642025670),(28,12282405043),(31,1035928528602734689),(34,106115020226714),(37,5906251798),(38,139103321907373),(39,1581239),(40,68010194907122402755559562),(41,916151800548384049514617913360),(42,14698537099),(43,981898531509198990),(45,37783396267782814931476486),(46,7121262966002171396211),(47,94569409872026),(49,309518863618569940569451634728),(50,6107086867),(53,139104395567159),(55,12215058575),(59,41875712501563174533226263476008304686),(60,623976790389254157303955333180),(62,1085458779393286190),(65,66196289452659524124958766),(66,113809051148334),(67,12148170899),(69,11437499269896189689875),(71,450586),(75,1950094376000937998),(81,5301985306),(83,175934745837616),(84,1139534415481421978),(85,1085491219147604110),(87,120406926246022),(98,76171477306276167078764686),(105,626472622319190599046173982835),(106,544998783743385679),(108,9298244508217119465614),(112,11946770493),(116,12953428014),(117,106114751537198),(118,92918464438318),(125,856730677555827115298427904015),(126,127004801294382),(133,120404644208662),(135,10537361555),(137,119854552997938),(140,14698111123),(142,4464630028177061912590),(146,12953559221),(147,94569476735023),(151,11476754478),(152,1080963976328511511),(157,15975393834818532139030),(158,19193348110),(161,12685058205),(162,97318255845422),(164,50033081049117),(171,15975628001108501577750),(176,111234457600773039487164461),(177,222104838832168),(182,175934746796088),(184,31131758528153741401669642),(189,463901001343262743),(190,127004935774254),(191,97318121644078),(192,100616656707630),(193,97318256042030),(194,8892380109248801128494),(195,936857583808274447),(200,1008926171016658966),(203,1139508572595503151),(204,1835201),(208,819754100241612915),(211,62126769504303),(212,12013887643),(216,12147990675),(217,1693419988130136120),(219,163830185680906),(223,1139547611097399374),(225,1693419988130267224),(226,157236270325771),(227,1693419988130267192),(228,1085473625216540718),(232,1085468126920122414),(234,846777345595457582),(240,97866870767663),(243,72544035498868365467181078),(247,5503500310),(248,11142342363015744405542),(249,12617859226),(251,1360112928808026126),(252,1035941725292814383),(253,1139511321374646319),(255,103366039797807),(256,8892371099300566212654),(266,292766964886224918),(268,1085460428459401262),(269,1085494515199189038),(273,97318390079534),(274,12617924762),(276,11946770586),(277,8892371099300633321518),(279,96766755168302),(282,1049465718582886446),(286,1121528812259319953),(290,409872651033960477),(292,1585335796432117789),(294,62127709102127),(300,1378131176279400466),(301,12282388594),(302,11611234350),(304,16443400306),(305,12282388627),(306,12685041835),(309,180238),(310,1040437628204556334),(312,74962293074583327592529935),(313,4206132396423546994706),(317,12684976283),(330,12416622746),(331,1396146674501828646),(332,1441218405574606903),(333,1396146674501730326),(334,1396146124410372118),(335,30790016974870),(344,66524144877593),(348,139104932823221),(355,413),(356,12617859219),(357,1499250),(359,432),(361,1139510772894089331),(362,420),(363,424),(365,12953559208),(366,139101174317210),(367,213014),(368,30790016876558),(369,8117553797312655491187),(372,344406966280462051900908043597930692501550),(373,100617327837352),(375,139100369076378),(378,12684951709),(379,9335169523761758806131),(381,100616723710066),(384,136901815599274),(390,139101174382746),(392,12148097178),(393,94018043166766),(395,100617327558790),(396,513446095406686255),(397,136352328237116),(398,12214001683),(402,93468824289326),(403,8892339555409530683438),(406,19194306586),(419,130306826412147),(423,66524816007216),(429,463901001343385614),(431,126449206550542),(437,544992733207773209),(443,8892344070006086434985),(452,1491099),(455,63779392602162),(458,76473708756653131980701811),(459,8560329705973458714759),(467,891425031574052344718489354278),(472,4362567728),(473,1013430326574817395),(476,508963386433069073),(480,26391433527334),(482,428),(502,11806479219254303776797),(503,463901001410535438),(507,5301985302),(529,1117024664419754081),(542,1139543209829310579),(544,1558308699163549722),(549,5755947167478973161532),(562,9298276019114752237646),(563,9335169526510873321587),(577,8080601730480216293491),(578,544971293066715150),(579,76472860111863345051172979),(580,4362534960),(598,1116998272919207993),(605,6107144206),(615,1441220608355999797),(616,193522167455836),(622,544999334170386520),(629,132503030603822),(637,136349642858551),(644,986399379404505203),(647,1139543210299138205),(651,4362567736),(653,62126769430542),(654,1441288233086795824),(655,1139531664017686696),(657,1504317179809054734),(659,238048629874705),(669,132505983983792),(673,45084674809882),(677,136343804370992),(679,37783396492990289057349692),(703,1116992773347090480),(711,1117015867520663641),(731,48384014729230),(732,175934276116528),(740,1116961434782892092),(742,1490958),(747,1441257441995489335),(751,53331616178190),(779,76171477306276164662591656),(803,138554371571901),(808,218254266155014),(809,213308745809960),(811,222652312666118),(814,3449143),(833,3514655),(843,3186987),(850,3547439),(852,3186995),(860,3547447),(876,3547457),(883,3318087),(890,3514703),(899,3514711),(904,3514715),(911,9298023790046486437952),(918,3481959),(925,8892344074404670046384),(929,3449203),(932,222654258888719),(1033,1499200),(1051,132503232192558),(1069,3383583),(1092,1117024664621293736),(1097,11142297321521979711530),(1098,1441214007528063023),(1099,74962293182698311858643142),(1101,19646963250823611354791942),(1103,114363101986887),(1107,19193585678),(1111,11437526296992653131814),(1128,3514721),(1140,139103322218696),(1142,3481903),(1153,1117015865104736310),(1155,3416445),(1164,986403780940742794),(1167,3416411),(1179,1008926173768187931),(1191,1135030266030686301),(1192,1040445877024571527),(1195,8892393620597305336007),(1201,76171477306276163790143656),(1211,132506252378321),(1215,105561236906039),(1216,136352327213111),(1219,13651153631026661179442),(1221,1116976274834137143),(1231,100616522227758),(1235,131945757900847),(1237,96768432914478),(1243,127558852591782),(1247,1085491220020134095),(1254,123709890977992),(1275,252231819058135054),(1288,48383209693210),(1289,1585333595798102089),(1295,1747432393037717551),(1302,130307229155533),(1308,170428060852274),(1309,138548934844507),(1312,12618554831199376441414),(1317,1135039612819472588),(1326,15906611389),(1346,30830486416546749686562822),(1348,120960977616923),(1352,1558331241366708315),(1354,1135039612752502985),(1355,130305953980587),(1374,1135039612752101545),(1376,188024206442515),(1377,1139543212715114672),(1382,93469629595694),(1398,14020088512500852293692),(1406,1135039612819472587),(1427,1666451716680081458),(1437,1819489987075645487),(1467,170428060852262),(1469,130304208887976),(1474,986402131404865678),(1476,132503030800430),(1491,1859699),(1492,128108541304966),(1493,126458401448070),(1498,188022394601527),(1526,8486484172435084238994),(1536,1139544862250991788),(1539,1892466),(1556,1085491220020134100),(1565,106114751733806),(1580,62126769537071),(1613,1139540463198101692),(1647,12215058455),(1648,8486186851289478258711),(1649,9150620988537844391975),(1657,126447528566823),(1681,544997681681326127),(1691,1085495068646301872),(1708,96768164479022),(1709,1490967),(1712,96768433111086),(1714,30790016974874),(1718,13824811023),(1735,10200997911),(1748,25390246441301327309316143),(1750,9664061455),(1755,2039922),(1762,12027736552154121953286),(1776,1135039612819316912),(1817,1135039612752240809)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574520 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x5c00ec5e90005 0xbdc130400b8016 0x136c0288a970c4e 0x4bc48c800109fa) (w 0x273425e8050802f 0x13842e48842803f 0x3400f837f05c6 0x20f400083b1043a)) (q (w 0x4bc48c831308ba 0x13c0ea830f0ffe 0x14ac01680170006 0x120c16540178016) (w 0xc0978017000e 0x343d040178016 0x145c1d882c5043a 0x21040f9830f0ffe))) (q (q (w 0x20f40278001002e 0x9412d400d8006 0x30401040178072 0xec4156820b0556) (w 0x7e1e286830a2e 0xc3c0b581810ffe 0x13c00b822505de 0x195a00bc25d0006)) (q (w 0x1ee40b184bb00e6 0x85c0b582f504de 0x145c1d881810336 0x97441e81c5003e) (w 0x13c3ff83c50d06 0x86187881d101e 0x254189899f003d 0x1ffc112830f0042)))) (q (q (q (w 0xd7a010c003009e 0x82012c0690836 0x14a010c00b001a 0x92c175831701da) (w 0xb543a180250042 0x4bc00b82cb101e 0xc41e800b04ba 0x82c6b04017801a)) (q (w 0xbac0c087ff0762 0x1340f98229061e 0xc00b804f0002 0x5fc11182ea8043) (w 0x35844cf8316804f 0x940298027045e 0x84114824b101e 0x5c17d82d50e86))) (q (q (w 0xc41e800b001a 0x5e0268018801b 0x3600185e90019 0x5ac1878181003d) (w 0x6612e82ef044a 0x6b4315859901a5 0xddc10c801b0a0e 0xc5c15082a71586)) (q (w 0xe441b826505d6 0x13c23387ff0032 0xc000800d0596 0xaaa00cc12f04ba) (w 0x60c5c4816b052a 0x120c056826300ee 0x97400182cb1232 0x60c4b1401b825e))))) (q (q (q (q (w 0x207200fc25d0302 0x203c419802181aa 0xb2c00c801b1082 0x2e0058003001a) (w 0xc3c1d8820b0c2d 0x74400b87ff03e6 0x4006804f0016 0x2e00185e90006)) (q (w 0x326c2c183470595 0x2c13d825d0006 0x1384220400d8002 0x137200bc3c50e22) (w 0x28b44208833092e 0x5c31640198b06 0x20f407b881d0032 0x9ec12e8c010b82))) (q (q (w 0xb2c00680010016 0x5b46ac400d8006 0x18406082ab055a 0xc4c4cf813d05be) (w 0x6a407b804f0232 0x1b641e286830016 0x16e200bc003059e 0x666ac82ab0416)) (q (w 0x6e3dc83210895 0x43c189899f0031 0x18406088430036 0x21043ff813d05be) (w 0x1a0c36c8017103a 0x3dc02783c5059e 0x34001800b0352 0x1cea006c0030596)))) (q (q (q (w 0x29414885db0c3e 0xa940b583131586 0x640c0899f0306 0x4f416f80610182) (w 0xf1416786830db2 0x97407b84670ffe 0xb2c027827b0352 0xc0058001001a)) (q (w 0x30400c80148003 0x13c09e82df00c2 0xb3c36c83c50d06 0xc4c015807d002b) (w 0x2c0d480f70232 0xc0068001003e 0x3042758076802f 0x5c00882df002a))) (q (q (w 0x6a40068001003e 0x2c07b800304ba 0x82c19689aa8003 0x3841e286830762) (w 0x1ffc000800b01ee 0x2b32006c003009e 0xf14341813d00c2 0x2c00080f7054e)) (q (w 0x600e8003001a 0x240c22980d703dd 0xf143838a410b1e 0x2e187831a8007) (w 0x30ec0a9806f1ab1 0x974092816b02fa 0x2c0008199044a 0x26da005c229044a)))))) (q (q (q (q (q (w 0x2144a881671112 0xc4c0d080fd0732 0x13ec4fb400d8002 0x6640a98d5900c2) (w 0x21c0b5817d1876 0x92c3ed8d5b001a 0x36000825d0016 0xf1446880231051)) (q (w 0x17340a680fa8023 0x17407580530022 0x2c097824b0906 0x1d0c1e28711001e) (w 0x337a008c00d05aa 0x184044826b029e 0x5ac0be8c3b1ab2 0x340088007010e))) (q (q (w 0x4005812f04ba 0x28e2003c001180e 0x1ffc42087db056e 0x2c12582cf0d72) (w 0x3a40b54007800e 0x1c000826d0622 0x1f6c24287fe8017 0x7cc192830f00c2)) (q (w 0x1e00580071082 0x892005c2d300bd 0x38cc0b582db0392 0x9740038001001e) (w 0x15140c2840c801b 0x4607e8399010a 0x1ebc3fd87190491 0x229c242885b100e)))) (q (q (q (w 0x14fc6ac80611082 0x153a00ac30f1bc2 0x201c3fd871f093e 0x5ac0d88014802f) (w 0x6612e8ba70456 0x240c3eb84f50a9d 0x6e3ef87e10f56 0x103200ec9570a89)) (q (w 0x191c00e859f0a7a 0x5140c18b850796 0x6400d401d8002 0x2e9c115816b0362) (w 0x169200cc30f04ba 0x6421b83b30c8e 0x44189800d003a 0x760008007174e))) (q (q (w 0x1e415b89370429 0x5e06b894f002e 0x1efc22980ff0a85 0x15c1c380171046) (w 0x6c400d8019028a 0xc3c12e822b02d6 0xd43234017974e 0x10dc69b85a50a7a)) (q (w 0x15c29e80d88033 0x5c21b8019028a 0xc4c0068225003a 0x8ac0b582ef0022) (w 0x9740038ba70002 0x5ac0088313010e 0x97400380010456 0x2e2455e4011974e))))) (q (q (q (q (w 0x6c1938014802f 0x5c0b58143061e 0x175c138401584ba 0x14fc38485b70db2) (w 0x1f6c57e8bb501ae 0x273461484db092e 0x117400a8a9512ee 0x2464174844d0106)) (q (w 0x4bc12e80070002 0x560068011061e 0x974177820102d5 0x210c51d8aec8033) (w 0xa643698907103a 0x50c3ed88410ffe 0x34112830f002a 0x4400c801702d6))) (q (q (w 0x9740008007174e 0x662ae8396802b 0x359439184d1126d 0x35c3ff82b702ae) (w 0x23a428787db1082 0x138418980fd0032 0xc40b5851f010e 0x97400380010402)) (q (w 0x92c008800d174e 0x1d145934019802a 0x1f6c06b82b702ae 0x3442185c30ffe) (w 0xc4c42080fd0496 0x5c0b580870106 0x5412e8001000e 0x3782006c0110032)))) (q (q (q (w 0x7cc1888837046a 0x4006821b0016 0xe240008c07000e 0xde2003c0010bde) (w 0x179c003400b85b2 0x5540cc40018002 0x1c6d685cc800f 0x5ec09e400d8002)) (q (w 0x343ff401184d6 0x6bc4498832801b 0x410982d711da 0x3462c830f03e6) (w 0x3641e87db0002 0xa5a00ac697036d 0x49a00bc24f055e 0xc3421e81a10012))) (q (q (w 0x33cc000400985ba 0x22bc12a87488033 0xd6c44988411676 0x197400b82d711da) (w 0x1a0c008401785aa 0x7ac2a54011878a 0x20cc00bc0170022 0x1ffc3ed80010032)) (q (w 0x66000800d0012 0x1e1c0b5823d101d 0x6e008807500ce 0x8f440680d707ed) (w 0x6c0b585270f0a 0x1ffc3ed82cf00d6 0x3400080090032 0x6cc1d680628013))))))) (q (q (q (q (q (q (w 0x1b443a68299038e 0x3140cc4019856e 0x440308075101e 0x1ffa00dc8330002) (w 0x44038831d00b6 0x7e21d889e803b 0x210c4bf801d0535 0x21040bb82d50cba)) (q (w 0xd3c1078018803b 0x20e441d87fd0b86 0xb1c2c3801b003a 0x343ed80198002) (w 0x35c14e40098012 0x416a865d02ee 0xe9c0ce8b768037 0x1e1200ec1770a6e))) (q (q (w 0x1d4033880d047a 0x1e1c00f81ee8047 0x1d24397801d0b5e 0x161c06b801b04aa) (w 0x197416b872d0be6 0x4033806105aa 0x40088075101e 0xf1434188a68037)) (q (w 0x78c5bd8300803b 0x5ac21d82370b4a 0x19c011880d0f0a 0x400d801d00ea) (w 0x263ed800d0012 0x1e1a006c0150ca5 0x20f41dc8007800e 0x1b400640159066)))) (q (q (q (w 0xacc0f880110396 0x1b443ff8c59112a 0x5dc16b88ed058e 0x54419826f107a) (w 0x3600480010fb6 0x22a00ac1770781 0x494005401b819a 0x29a00fc23f0017)) (q (w 0x1e1c0db801f0396 0x1c403386510d32 0x7e02181770036 0x1b44004801507de) (w 0x20cc16a865d058e 0x8e00680190002 0x1c4036889b0ffd 0x1974137801b0022))) (q (q (w 0x82c005817705aa 0x3400480190046 0x1ffa005c0011066 0xb7400f8017802e) (w 0x1b4400a83ef035e 0x5dc16a865d058e 0x1d429d81be802b 0x82c00082b90022)) (q (w 0x541058045002e 0x2441981770016 0x263ed8001001a 0x2e033805b0f19) (w 0x1f6c00480f7011d 0x1cbc0b081628013 0x460f6829a801b 0x23c09b851d1302))))) (q (q (q (q (w 0xb3c36886b90bce 0x3c0048001058e 0x2ed200ac7db003a 0x1d2422b8ac11b8a) (w 0x1c1c39b800d0dce 0xf1416382b3055e 0x348c03881a718b2 0x15fc35c8010801b)) (q (w 0x72008c98b059e 0x1ffa00bc0011ada 0x20f400083f1001a 0x2400b8531003a) (w 0xe940328a84801b 0xe0c880030b1e 0x3400e8067000d 0x52c3d740078002))) (q (q (w 0x1fe43be8453048a 0x21040858828801b 0x284200cc5e701ae 0x26fc24b84791512) (w 0x10344e68385070e 0x6421b8a950766 0x6606b826b00c2 0x1b406b83f10005)) (q (w 0x5446d6400380e2 0x2ac1e1800d0022 0x18403380190006 0x1c2f3853104d6) (w 0x2400b80d7002a 0x47442040038002 0x26fc0c384970f42 0x292c4e681550a7a)))) (q (q (q (w 0x10dc54a83b302a6 0x5c00a85e70332 0x1c00180010012 0x210c548881c8013) (w 0x36453867d123e 0x1dd41e1802f0f01 0x18403380ab02aa 0x240cc814d001a)) (q (w 0x5400080070006 0x204c001c7db002e 0x204c126880e800f 0x2641e80010006) (w 0x7da006c5e90005 0x17bc0014011836e 0x27c04e8986802b 0xb7c135807100b6))) (q (q (w 0xe3a00bc2d50e86 0x16a00cc0990136 0x17146d4401b80e2 0x14241401d8b8e) (w 0x28c07b81fb007e 0x44a00fc8411052 0x65c1258097003a 0xfc2ef8a13000a)) (q (w 0xb3c03a83c511a2 0x7c41480a301ee 0x148c29240059082 0x121c28484790786) (w 0x7623380a909fa 0x5243c2814b0f6d 0x74010881b0066 0xf1437a81fb000a)))))) (q (q (q (q (q (w 0x210405180f700ea 0xc40788430002 0x1c00680150012 0x5c434b8010800b) (w 0x1a9404b820d143e 0x123429981c28013 0x7dc12c89870b62 0x2450f80470d52)) (q (w 0xf14341813d012e 0x1d0c163874d0d4a 0xb3c36c84cf05aa 0x262e180170032) (w 0x4603a88411066 0x2400b80190035 0x44406881508ca 0x5400380050c22))) (q (q (w 0xc1498001001a 0x260678064800b 0x402a831703c1 0xe52008c055015e) (w 0x5e02681ff0072 0x5e00b830f134d 0x1c400580090f01 0x210c1f687b90296)) (q (w 0x5c01986d90a36 0xb3c00884231052 0x54003883d0002 0xac0018005001a) (w 0x7ca003c003000a 0x142c0fc82c917da 0x26fc0ef8a4b14ba 0x2eac69b85a106fe)))) (q (q (q (w 0x10dc44b8ba9073e 0x5401580110052 0x140018001000e 0x8340094003801a) (w 0xc6db40058912 0xc7c0bb8012800f 0x2628b87a90f3e 0x79a005c003180d)) (q (w 0xa5a006c1a70262 0x7fc125829f19c2 0xb3c35c800100d6 0x4e09d82ce8023) (w 0x1c256800d0001 0x1ffc00182cb0016 0x145c1878010801b 0xb2c00384ad001a))) (q (q (w 0x3600587ff0006 0x3400182cb0fb5 0x338c002884e801b 0x9ca002c0030002) (w 0x1294158804b0142 0x83c00480030196 0x1428b8489041a 0xc1658007095a)) (q (w 0x2c000800d0ffe 0x1600182cb0fb6 0xfdc00040098332 0x13c3ed880f1b1e) (w 0x3c002400d800a 0x1524062883c801f 0x5dc170836b00c2 0x21043d088330576))))) (q (q (w 0x2c00680010012 0x2004c007001e 0x1f6a006c0030026 0x16002804f0012) (w 0x3418c82b71071 0x400180d70ffe 0xb2c003800b0fb6 0x54c0cc80018006)) (w 0x50002 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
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
  intro h53 h55 h59 h61 h79 h80 h95 h107 h117 h123 h128
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3976 u53 53) u79 79) u117 117)
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u43 := (R (R (R Z4119 u53 53) u107 107) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have u47 := (R u63 (R u43 (R u15 Z2401 15) 43) 63)
  have good : Claims4 f s2574520 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4075,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1176 u95 95),Z1985,(R u123 Z3099 123)⟩,⟨Z336,(R u82 Z1319 82),(R u98 Z2154 98),Z3464⟩,⟨Z628,Z1490,Z2361,Z3718⟩,⟨Z948,(R u98 Z1736 98),(R (R Z2800 u114 114) u117 117),Z3908⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4130,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1210,Z2028,Z3221⟩,⟨(R u1 Z426 1),(R u123 Z1371 123),(R u43 Z2230 43),Z3540⟩,⟨(R Z667 u79 79),Z1516,(R u80 Z2476 80),Z3763⟩,⟨(R u82 Z998 82),Z1799,(R (R Z2906 u119 119) u128 128),(R (R Z3935 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z4160 u53 53) u117 117),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1229,Z2054,(R u63 Z3271 63)⟩,⟨Z512,Z1411,Z2276,Z3587⟩,⟨(R (R u15 Z750 15) u47 47),Z1542,Z2630,Z3835⟩,⟨(R (R Z1072 u81 81) u117 117),Z1850,Z2965,Z3960⟩⟩,⟨⟨Z300,Z1268,Z2109,Z3337⟩,⟨(R (R Z560 u79 79) u107 107),Z1439,Z2329,Z3637⟩,⟨(R u18 Z890 18),Z1606,Z2690,Z3874⟩,⟨(R u82 Z1119 82),(R u98 Z1932 98),(R Z3016 u114 114),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4104,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1181 u95 95) u119 119),(R Z2006 u111 111),(R u123 Z3106 123)⟩,⟨(R Z348 u79 79),(R u82 Z1328 82),(R u98 Z2163 98),Z3489⟩,⟨(R u15 Z633 15),(R (R Z1497 u95 95) u125 125),Z2369,Z3724⟩,⟨Z960,Z1752,Z2872,Z3914⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4136 u53 53) u117 117),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1214,Z2034,(R (R Z3225 u125 125) u128 128)⟩,⟨(R u65 Z443 65),(R u123 Z1387 123),Z2240,Z3553⟩,⟨(R Z693 u16 16),Z1528,(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z3774⟩,⟨(R u82 Z1009 82),(R u34 Z1810 34),(R Z2911 u128 128),Z3939⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4164,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1234,Z2060,Z3317⟩,⟨(R u43 (R u15 Z519 15) 43),Z1420,(R (R Z2299 u47 47) u61 61),Z3595⟩,⟨(R u80 Z817 80),Z1551,Z2652,Z3849⟩,⟨(R u18 Z1077 18),(R (R Z1877 u33 33) u53 53),(R Z2990 u50 50),Z4025⟩⟩,⟨⟨(R u15 Z309 15),(R Z1282 u81 81),Z2117,Z3412⟩,⟨Z565,Z1447,Z2333,Z3649⟩,⟨(R u82 Z910 82),Z1628,(R Z2696 u114 114),Z3882⟩,⟨Z1130,(R u98 Z1942 98),(R u127 (R u123 Z3051 123) 127),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4110,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1190,Z2011,Z3177⟩,⟨(R u80 Z388 80),Z1337,(R (R (R u43 Z2193 43) u47 47) u59 59),Z3496⟩,⟨Z651,Z1501,Z2377,Z3739⟩,⟨(R Z966 u81 81),(R Z1769 u33 33),(R Z2880 u55 55),Z3918⟩⟩,⟨⟨⟨Z159,Z4140,Z159,Z159⟩,Z1218,Z2042,(R u63 Z3236 63)⟩,⟨(R u65 Z450 65),Z1397,Z2265,Z3572⟩,⟨(R u80 Z701 80),Z1533,Z2594,Z3800⟩,⟨Z1025,(R u98 Z1827 98),(R (R Z2934 u59 59) u61 61),Z3949⟩⟩,⟨⟨(R u65 Z233 65),Z1247,(R u43 Z2067 43),Z3321⟩,⟨(R u43 Z528 43),Z1426,Z2309,Z3614⟩,⟨(R u80 Z821 80),(R u63 Z1562 63),Z2664,Z3860⟩,⟨(R u18 Z1089 18),(R (R Z1903 u97 97) u117 117),Z2998,Z4035⟩⟩,⟨⟨(R u15 Z317 15),(R u18 Z1290 18),(R u34 Z2126 34),Z3445⟩,⟨(R Z590 u16 16),Z1464,Z2343,Z3680⟩,⟨Z924,Z1643,Z2767,Z3886⟩,⟨(R Z1151 u55 55),Z1958,(R u123 (R Z3068 u107 107) 123),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4124,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1199,Z2020,(R Z3199 u61 61)⟩,⟨(R u1 Z420 1),(R Z1364 u59 59),(R u43 Z2224 43),Z3521⟩,⟨Z663,Z1510,(R (R Z2459 u16 16) u47 47),Z3758⟩,⟨(R u18 Z972 18),Z1791,Z2897,Z3928⟩⟩,⟨⟨⟨Z187,Z4156,Z187,Z187⟩,Z1225,Z2046,(R u63 Z3267 63)⟩,⟨(R Z483 u2 2),Z1403,Z2269,Z3579⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),Z1538,(R (R Z2619 u55 55) u59 59),Z3828⟩,⟨Z1051,(R u98 Z1837 98),(R u123 Z2942 123),(R (R Z3956 u53 53) u117 117)⟩⟩,⟨⟨Z249,(R Z1256 u17 17),(R Z2089 u33 33),Z3327⟩,⟨(R u43 Z532 43),Z1433,(R (R Z2325 u111 111) u125 125),Z3619⟩,⟨(R u80 (R Z825 u79 79) 80),(R u63 (R u15 Z1569 15) 63),(R Z2673 u50 50),Z3864⟩,⟨(R u82 Z1108 82),(R u34 Z1917 34),Z3007,Z4044⟩⟩,⟨⟨Z329,(R u18 Z1302 18),(R u98 Z2145 98),Z3458⟩,⟨(R u15 Z619 15),(R Z1473 u61 61),Z2356,Z3691⟩,⟨Z936,(R (R Z1654 u95 95) u128 128),Z2793,Z3901⟩,⟨Z1156,(R (R Z1979 u47 47) u55 55),(R Z3092 u59 59),Z4069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4076,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R (R Z1177 u95 95) u119 119),Z1988,(R u123 Z3100 123)⟩,⟨Z342,(R u82 Z1322 82),(R u98 Z2157 98),Z3465⟩,⟨(R u15 Z630 15),(R Z1494 u95 95),Z2363,Z3719⟩,⟨Z949,(R u98 Z1739 98),(R (R Z2802 u114 114) u117 117),Z3909⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4131,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1211,Z2029,Z3222⟩,⟨(R u65 Z434 65),Z1375,(R u43 Z2231 43),Z3542⟩,⟨(R Z668 u79 79),Z1520,(R u80 Z2479 80),Z3764⟩,⟨(R u82 Z1000 82),(R u34 Z1800 34),(R (R Z2907 u119 119) u128 128),Z3936⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4161 u53 53) u117 117),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1231,Z2056,(R u63 Z3272 63)⟩,⟨(R u15 Z513 15),Z1412,Z2283,Z3589⟩,⟨(R u80 Z814 80),Z1545,(R u123 Z2640 123),Z3837⟩,⟨(R (R Z1074 u81 81) u117 117),Z1852,Z2966,Z4017⟩⟩,⟨⟨(R u15 Z302 15),Z1273,(R (R Z2112 u97 97) u107 107),Z3339⟩,⟨(R (R Z561 u79 79) u107 107),Z1440,Z2330,Z3639⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1607,Z2691,Z3875⟩,⟨(R u82 Z1120 82),(R u98 Z1936 98),(R Z3017 u114 114),Z4050⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4105,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1182,(R (R Z2008 u111 111) u119 119),Z3111⟩,⟨Z353,(R u82 Z1329 82),Z2166,Z3491⟩,⟨(R u15 Z634 15),(R Z1498 u125 125),Z2371,Z3733⟩,⟨Z961,(R u43 Z1754 43),Z2875,Z3915⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4137,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1215,Z2039,(R (R Z3226 u125 125) u128 128)⟩,⟨(R u65 Z446 65),(R Z1388 u95 95),Z2242,Z3559⟩,⟨(R Z694 u16 16),Z1529,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3787⟩,⟨(R u82 Z1011 82),(R u34 Z1811 34),Z2912,Z3944⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4165,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1235,Z2063,Z3318⟩,⟨(R u43 Z522 43),Z1421,(R (R Z2300 u47 47) u61 61),Z3596⟩,⟨(R u80 Z818 80),Z1552,Z2654,Z3854⟩,⟨(R u18 Z1081 18),Z1880,(R Z2991 u50 50),(R (R Z4029 u53 53) u117 117)⟩⟩,⟨⟨Z310,(R Z1283 u81 81),(R u34 Z2119 34),Z3417⟩,⟨Z568,Z1452,Z2339,Z3651⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1629 u16 16),(R Z2697 u114 114),Z3883⟩,⟨Z1132,(R u98 Z1943 98),(R u127 (R u123 Z3055 123) 127),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4111,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1191,Z2013,Z3190⟩,⟨Z402,Z1341,(R (R (R u43 Z2195 43) u47 47) u59 59),Z3498⟩,⟨Z652,Z1502,Z2435,Z3741⟩,⟨(R Z967 u81 81),Z1778,(R Z2881 u55 55),Z3923⟩⟩,⟨⟨⟨Z172,(R (R Z4153 u53 53) u117 117),Z172,Z172⟩,Z1222,Z2043,(R u63 (R (R (R (R Z3247 u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨(R u65 Z452 65),Z1399,Z2266,Z3574⟩,⟨Z716,Z1534,Z2598,Z3813⟩,⟨Z1037,(R u98 Z1828 98),(R (R Z2935 u59 59) u61 61),Z3951⟩⟩,⟨⟨(R u65 Z237 65),Z1248,(R u43 Z2076 43),Z3323⟩,⟨(R u15 Z529 15),Z1427,Z2311,Z3615⟩,⟨(R u80 Z822 80),(R u63 (R u15 Z1563 15) 63),Z2665,Z3861⟩,⟨(R u18 Z1094 18),(R u34 Z1906 34),Z3001,Z4038⟩⟩,⟨⟨(R u15 Z318 15),(R u18 Z1293 18),(R u34 Z2128 34),Z3452⟩,⟨(R u80 Z597 80),(R Z1469 u61 61),Z2344,Z3684⟩,⟨Z926,(R u80 Z1644 80),Z2768,Z3895⟩,⟨(R Z1153 u55 55),Z1962,Z3071,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4127,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1200,Z2021,(R Z3200 u61 61)⟩,⟨(R u1 Z421 1),(R Z1366 u59 59),(R u43 Z2226 43),Z3524⟩,⟨Z664,Z1512,(R (R Z2460 u16 16) u47 47),Z3759⟩,⟨(R u18 Z981 18),(R (R Z1794 u97 97) u107 107),Z2898,Z3930⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4157,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1226,Z2047,(R u63 Z3268 63)⟩,⟨(R Z484 u2 2),Z1404,(R Z2272 u107 107),Z3581⟩,⟨(R (R (R u15 Z747 15) u16 16) u47 47),Z1539,(R (R Z2620 u55 55) u59 59),Z3829⟩,⟨Z1057,(R u98 Z1838 98),Z2948,Z3957⟩⟩,⟨⟨Z261,(R Z1260 u17 17),Z2096,Z3328⟩,⟨Z541,Z1436,(R (R Z2326 u111 111) u125 125),Z3620⟩,⟨(R u80 (R Z826 u79 79) 80),(R u63 Z1571 63),Z2678,Z3866⟩,⟨(R u82 Z1109 82),(R u34 Z1918 34),Z3010,(R (R Z4045 u53 53) u117 117)⟩⟩,⟨⟨Z330,(R u18 Z1303 18),(R u98 Z2148 98),Z3460⟩,⟨(R u15 Z620 15),Z1478,Z2357,Z3703⟩,⟨Z937,(R u34 Z1719 34),Z2794,Z3902⟩,⟨Z1158,(R (R Z1982 u47 47) u55 55),(R Z3093 u59 59),Z4070⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4077,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1179 u95 95) u119 119),Z1991,(R u123 Z3101 123)⟩,⟨Z345,(R u82 Z1323 82),(R u98 Z2160 98),Z3467⟩,⟨(R u15 Z631 15),(R (R Z1495 u95 95) u125 125),Z2365,Z3721⟩,⟨Z950,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2804 u114 114) u117 117),Z3912⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4132,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1212,Z2031,Z3223⟩,⟨(R u65 Z437 65),(R u123 Z1376 123),(R u43 Z2233 43),Z3543⟩,⟨(R Z670 u79 79),Z1525,(R (R Z2482 u111 111) u128 128),Z3765⟩,⟨(R u82 Z1007 82),(R u34 Z1801 34),(R (R Z2909 u119 119) u128 128),Z3937⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4162,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1232,Z2057,(R u63 Z3273 63)⟩,⟨(R u15 Z517 15),Z1413,Z2285,Z3591⟩,⟨(R u80 Z815 80),Z1546,(R Z2643 u119 119),Z3841⟩,⟨(R (R Z1075 u81 81) u117 117),Z1854,Z2968,Z4018⟩⟩,⟨⟨(R u15 Z305 15),Z1274,(R (R Z2114 u97 97) u107 107),Z3341⟩,⟨(R (R Z563 u79 79) u107 107),Z1444,Z2331,Z3641⟩,⟨(R u82 Z906 82),Z1617,Z2692,Z3880⟩,⟨(R u82 Z1121 82),(R u98 Z1937 98),(R u127 (R u123 Z3045 123) 127),Z4053⟩⟩⟩,⟨⟨⟨⟨Z88,Z4108,Z88,Z88⟩,Z1184,(R (R Z2009 u111 111) u119 119),Z3112⟩,⟨Z363,(R u82 Z1331 82),(R u43 Z2174 43),Z3493⟩,⟨Z643,(R (R Z1499 u95 95) u125 125),Z2374,Z3735⟩,⟨Z962,(R u43 Z1763 43),Z2878,Z3916⟩⟩,⟨⟨⟨Z139,Z4138,Z139,Z139⟩,Z1216,Z2040,(R (R Z3227 u125 125) u128 128)⟩,⟨(R u65 Z447 65),Z1394,Z2261,Z3560⟩,⟨(R Z695 u16 16),Z1530,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3789⟩,⟨Z1021,(R u34 Z1813 34),Z2922,Z3945⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4166,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1236,Z2064,Z3319⟩,⟨(R u15 Z524 15),Z1423,(R (R Z2302 u47 47) u61 61),Z3602⟩,⟨(R u80 Z819 80),(R u63 Z1557 63),Z2655,Z3858⟩,⟨(R u18 Z1087 18),Z1893,Z2992,Z4030⟩⟩,⟨⟨(R u15 Z314 15),(R Z1285 u81 81),(R u34 Z2122 34),Z3420⟩,⟨Z575,Z1453,Z2341,Z3668⟩,⟨Z917,(R Z1630 u16 16),(R Z2699 u114 114),Z3884⟩,⟨Z1135,(R u98 Z1948 98),(R u127 (R u123 Z3057 123) 127),(R (R Z4060 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4112,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1192,Z2016,Z3197⟩,⟨Z406,Z1344,(R (R (R u43 Z2196 43) u47 47) u59 59),Z3500⟩,⟨Z653,Z1503,(R (R Z2457 u16 16) u47 47),Z3745⟩,⟨Z970,Z1779,(R Z2883 u55 55),Z3924⟩⟩,⟨⟨⟨Z173,Z4154,Z173,Z173⟩,Z1223,Z2044,(R u63 Z3265 63)⟩,⟨Z455,Z1400,Z2267,Z3575⟩,⟨Z722,Z1535,Z2610,Z3823⟩,⟨(R (R Z1046 u17 17) u53 53),(R u98 Z1829 98),(R (R Z2938 u59 59) u61 61),Z3952⟩⟩,⟨⟨(R u65 Z238 65),Z1251,(R u43 Z2077 43),Z3324⟩,⟨(R u43 (R u15 Z530 15) 43),Z1430,Z2320,Z3616⟩,⟨(R u80 Z823 80),(R u63 Z1566 63),(R Z2670 u50 50),Z3862⟩,⟨(R u82 Z1103 82),(R u34 Z1910 34),Z3003,Z4040⟩⟩,⟨⟨(R u15 Z320 15),(R u18 Z1296 18),(R u34 Z2132 34),Z3454⟩,⟨Z615,(R Z1470 u61 61),Z2345,Z3686⟩,⟨Z934,(R u80 Z1646 80),(R (R Z2776 u50 50) u53 53),Z3896⟩,⟨(R Z1154 u55 55),Z1965,Z3087,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R (R Z4128 u53 53) u117 117),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1202,Z2025,(R Z3201 u61 61)⟩,⟨(R u1 Z423 1),(R Z1367 u59 59),(R u43 Z2228 43),Z3536⟩,⟨(R Z665 u79 79),Z1513,(R Z2461 u16 16),Z3760⟩,⟨(R u18 Z985 18),(R Z1795 u97 97),Z2901,Z3931⟩⟩,⟨⟨⟨(R Z190 u66 66),(R (R Z4158 u53 53) u117 117),(R Z190 u66 66),(R Z190 u66 66)⟩,Z1227,Z2051,(R u63 Z3269 63)⟩,⟨Z495,Z1406,(R Z2273 u107 107),Z3582⟩,⟨(R (R (R u15 Z748 15) u16 16) u47 47),Z1540,(R u123 Z2628 123),Z3830⟩,⟨Z1063,(R u98 Z1839 98),(R u123 Z2954 123),Z3958⟩⟩,⟨⟨(R Z296 u66 66),Z1262,Z2097,Z3333⟩,⟨Z546,Z1437,(R Z2327 u125 125),Z3632⟩,⟨(R u80 (R Z827 u79 79) 80),(R u63 (R u15 Z1572 15) 63),Z2679,Z3868⟩,⟨(R u82 Z1113 82),(R u34 Z1922 34),(R Z3013 u114 114),Z4046⟩⟩,⟨⟨Z332,(R u18 Z1306 18),(R u98 Z2151 98),Z3462⟩,⟨(R u15 Z621 15),Z1479,Z2358,Z3706⟩,⟨(R Z940 u17 17),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2795,Z3903⟩,⟨Z1161,(R (R Z1983 u47 47) u55 55),(R Z3094 u59 59),Z4073⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4078,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1180 u95 95) u119 119),(R (R Z2005 u111 111) u119 119),(R u123 Z3105 123)⟩,⟨(R Z347 u79 79),(R u82 Z1325 82),(R u98 Z2161 98),Z3488⟩,⟨(R u15 Z632 15),(R (R Z1496 u95 95) u125 125),Z2367,Z3722⟩,⟨Z951,Z1746,Z2859,(R (R Z3913 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4135,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1213,Z2033,(R (R Z3224 u125 125) u128 128)⟩,⟨(R u65 Z441 65),(R u123 Z1382 123),Z2235,Z3546⟩,⟨Z671,Z1527,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3773⟩,⟨(R u82 Z1008 82),(R u34 Z1802 34),(R (R Z2910 u119 119) u128 128),Z3938⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4163,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1233,Z2059,(R u63 Z3274 63)⟩,⟨(R u15 Z518 15),Z1418,(R (R Z2297 u47 47) u61 61),Z3593⟩,⟨(R u80 Z816 80),Z1547,Z2647,Z3848⟩,⟨Z1076,Z1867,Z2969,Z4019⟩⟩,⟨⟨(R u15 Z308 15),Z1280,(R (R Z2116 u97 97) u107 107),Z3385⟩,⟨(R (R Z564 u79 79) u107 107),Z1446,Z2332,Z3642⟩,⟨(R u82 Z907 82),(R Z1627 u16 16),Z2693,Z3881⟩,⟨Z1129,(R u98 Z1938 98),(R u127 (R u123 Z3049 123) 127),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R (R Z4109 u53 53) u117 117),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1187,(R (R Z2010 u111 111) u119 119),(R Z3123 u128 128)⟩,⟨(R u80 Z387 80),(R u82 Z1332 82),(R (R (R u43 Z2191 43) u47 47) u59 59),Z3495⟩,⟨Z650,Z1500,Z2375,Z3737⟩,⟨(R Z964 u81 81),(R u43 Z1766 43),Z2879,Z3917⟩⟩,⟨⟨⟨Z141,Z4139,Z141,Z141⟩,Z1217,Z2041,(R Z3229 u128 128)⟩,⟨(R u65 Z449 65),Z1395,Z2262,Z3561⟩,⟨(R Z697 u16 16),Z1532,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3799⟩,⟨Z1023,(R u98 Z1826 98),Z2932,Z3946⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4167,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1239,(R u43 Z2065 43),Z3320⟩,⟨(R u43 (R u15 Z525 15) 43),Z1425,Z2307,Z3613⟩,⟨(R u80 Z820 80),(R u63 Z1560 63),Z2656,Z3859⟩,⟨(R u18 Z1088 18),(R (R Z1901 u97 97) u117 117),Z2997,Z4034⟩⟩,⟨⟨(R u15 Z315 15),Z1288,(R u34 Z2125 34),Z3434⟩,⟨(R Z588 u16 16),Z1455,Z2342,Z3670⟩,⟨Z922,(R Z1631 u16 16),Z2753,Z3885⟩,⟨Z1141,(R u98 Z1950 98),(R u127 (R u123 Z3062 123) 127),Z4061⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4113,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1197,Z2019,(R Z3198 u61 61)⟩,⟨(R u1 Z417 1),(R Z1363 u59 59),Z2223,Z3517⟩,⟨Z654,Z1504,(R (R Z2458 u16 16) u47 47),Z3756⟩,⟨(R u18 Z971 18),Z1782,(R Z2884 u55 55),Z3925⟩⟩,⟨⟨⟨Z176,Z4155,Z176,Z176⟩,Z1224,Z2045,(R u63 Z3266 63)⟩,⟨Z459,Z1401,Z2268,Z3578⟩,⟨(R u15 Z735 15),Z1536,(R (R Z2616 u55 55) u59 59),Z3826⟩,⟨(R (R Z1048 u17 17) u53 53),(R u98 Z1836 98),(R u123 Z2941 123),Z3955⟩⟩,⟨⟨(R u65 Z239 65),Z1254,(R u43 Z2080 43),Z3325⟩,⟨(R u43 (R u15 Z531 15) 43),Z1432,(R (R Z2323 u111 111) u125 125),Z3618⟩,⟨(R u80 (R Z824 u79 79) 80),(R u63 Z1568 63),(R Z2671 u50 50),Z3863⟩,⟨(R u82 Z1107 82),(R u34 Z1916 34),Z3004,Z4041⟩⟩,⟨⟨Z323,(R u18 Z1299 18),(R u34 Z2134 34),Z3456⟩,⟨Z618,(R Z1471 u61 61),Z2354,Z3688⟩,⟨Z935,(R u80 Z1649 80),(R (R Z2778 u50 50) u53 53),Z3900⟩,⟨(R Z1155 u55 55),Z1971,Z3090,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4129,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1205,Z2026,Z3220⟩,⟨(R u1 Z424 1),Z1369,(R u43 Z2229 43),Z3539⟩,⟨(R Z666 u79 79),Z1515,(R u80 Z2474 80),Z3762⟩,⟨(R u82 Z997 82),(R (R Z1796 u97 97) u107 107),Z2904,Z3934⟩⟩,⟨⟨⟨Z194,(R (R Z4159 u53 53) u117 117),Z194,Z194⟩,Z1228,Z2053,(R u63 Z3270 63)⟩,⟨(R Z510 u66 66),Z1407,(R Z2274 u107 107),Z3586⟩,⟨(R (R (R u15 Z749 15) u16 16) u47 47),Z1541,(R u123 Z2629 123),Z3831⟩,⟨(R (R Z1071 u81 81) u117 117),(R u98 Z1841 98),(R Z2963 u125 125),Z3959⟩⟩,⟨⟨(R Z298 u66 66),Z1267,Z2100,Z3335⟩,⟨(R Z559 u79 79),Z1438,(R (R Z2328 u111 111) u125 125),Z3635⟩,⟨(R u80 (R Z828 u79 79) 80),(R u63 (R u15 Z1573 15) 63),Z2680,Z3873⟩,⟨(R u82 Z1115 82),(R u34 Z1924 34),(R Z3015 u114 114),Z4048⟩⟩,⟨⟨Z333,(R u82 Z1316 82),(R u98 Z2152 98),Z3463⟩,⟨(R u15 Z622 15),Z1481,Z2359,Z3716⟩,⟨(R Z941 u17 17),(R u98 Z1735 98),Z2799,Z3906⟩,⟨Z1167,(R (R Z1984 u47 47) u55 55),(R Z3096 u59 59),(R (R Z4074 u53 53) u117 117)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
