import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2573637 : Store4 := (node (node (node (node (node (lf 155655) (lf 132503030849681) (lf 123709622509781) (lf 3375485)) (node (lf 14161436819) (lf 1531963) (lf 6376054815) (lf 138549069316126)) (node (lf 120409073868947) (lf 963883583378350214) (lf 68727597867093) (lf 1982578)) (node (lf 127005875298439) (lf 132505178595529) (lf 3326251) (lf 127005875298439))) (node (node (lf 110511187435657) (lf 102816619585683) (lf 50033349713947) (lf 105562780467216)) (node (lf 12282224787) (lf 68723570860077) (lf 1612345848116068390) (lf 123157785346106)) (node (lf 121506572181645) (lf 50033081294923) (lf 16712114393) (lf 121506572181645)) (node (lf 15637749897) (lf 63227757748243) (lf 3522881) (lf 15637749897))) (node (node (lf 112710479093899) (lf 12685058197) (lf 53332555816989) (lf 113259898847256)) (node (lf 12416393365) (lf 9298023808194401697964) (lf 1080992019110232232) (lf 117661569302606)) (node (lf 2080579601) (lf 14832738507) (lf 2072817) (lf 2080579601)) (node (lf 12684992683) (lf 5973385299) (lf 3490135) (lf 12684992683))) (node (node (lf 114358941221000) (lf 66524816023605) (lf 139103322218653) (lf 126454307012636)) (node (lf 50031738740763) (lf 1745101) (lf 1666395641519816786) (lf 126458467762266)) (node (lf 1417385) (lf 13893189830) (lf 3326211) (lf 1417385)) (node (lf 11812593830) (lf 1540282755513507910) (lf 3342697) (lf 11812593830)))) (node (node (node (lf 1204363) (lf 8855301943827497320616) (lf 123709622509721) (lf 3383707)) (node (lf 117108525703317) (lf 1414162721943142426) (lf 12986944728738600517712) (lf 105565330604086)) (node (lf 8043618172539944263818) (lf 5973286983) (lf 136905641320629) (lf 136355548954736)) (node (lf 1035927981531652230) (lf 123709085556881) (lf 3277107) (lf 1035927981531652230))) (node (node (lf 1138699) (lf 837769598330101906) (lf 12765570287405265141786) (lf 123154966773776)) (node (lf 14429708423) (lf 95509714816837451367415836) (lf 127558852821158) (lf 133053390143546)) (node (lf 990878240020267148) (lf 120410416455883) (lf 1121530463204868280) (lf 990878240020267148)) (node (lf 102816082665643) (lf 133605092925651) (lf 3227973) (lf 102816082665643))) (node (node (lf 918828892453707914) (lf 1396146674501828646) (lf 68725987057749) (lf 126454038577176)) (node (lf 14564139161) (lf 1581121) (lf 138554573168812) (lf 1687630)) (node (lf 6509813777) (lf 8707854109071898132620) (lf 2040033) (lf 6509813777)) (node (lf 1433647) (lf 14832804051) (lf 3490139) (lf 1433647))) (node (node (lf 936845489248239752) (lf 106115288719541) (lf 8265136760400524181660) (lf 136349911810076)) (node (lf 102815008792731) (lf 56630687899719) (lf 134706483716307) (lf 138553095848026)) (node (lf 1368103) (lf 62127843434569) (lf 3514795) (lf 1368103)) (node (lf 62126769446959) (lf 14430134471) (lf 3482023) (lf 62126769446959)))) (node (node (node (lf 4764852231) (lf 63225878454323) (lf 123709622493337) (lf 3506559)) (node (lf 12282175635) (lf 846779546229620890) (lf 1859683) (lf 126456051843126)) (node (lf 4093878299) (lf 15638012103) (lf 1135043461982617780) (lf 4093878299)) (node (lf 12416524455) (lf 8855446076609906966672) (lf 3522871) (lf 12416524455))) (node (node (lf 11476770955) (lf 7852171315) (lf 120410684874907) (lf 133050571571216)) (node (lf 963857191877623942) (lf 103916399665309) (lf 127008761233574) (lf 117660629778496)) (node (lf 1302559) (lf 119860593524939) (lf 1711436585663037532) (lf 1302559)) (node (lf 102266259734699) (lf 120410953375891) (lf 3162443) (lf 102266259734699))) (node (node (lf 43432789794827) (lf 101717107957927) (lf 123709890978005) (lf 136349643374616)) (node (lf 1269787) (lf 4362543153) (lf 1657386792527921232) (lf 138552290541646)) (node (lf 6509797393) (lf 12322848423588720623630) (lf 1843393) (lf 6509797393)) (node (lf 1360113478899417102) (lf 16443449557) (lf 3375457) (lf 1360113478899417102))) (node (node (lf 10403094675) (lf 136902151184567) (lf 6510338139) (lf 105563719991326)) (node (lf 102814874558603) (lf 118211393167559) (lf 134156727894194) (lf 136354475212896)) (node (lf 100617059377319) (lf 62128917192781) (lf 3490079) (lf 100617059377319)) (node (lf 62126769446929) (lf 66526963769431) (lf 3277173) (lf 62126769446929)))) (node (node (node (lf 1630343) (lf 100617462112403) (lf 9150562459341049888920) (lf 86871082516496)) (node (lf 14429708441) (lf 102816283967642) (lf 1982691) (lf 105565599039546)) (node (lf 103914386186381) (lf 14027399305) (lf 1693419988130267224) (lf 103914386186381)) (node (lf 11879653513) (lf 50033618231379) (lf 3522875) (lf 11879653513))) (node (node (lf 13624500363) (lf 12685058227) (lf 120960977551514) (lf 86871619387416)) (node (lf 963870386419810438) (lf 139100906021021) (lf 66528037642281) (lf 1572928)) (node (lf 2080612377) (lf 7315497035) (lf 16980549821) (lf 2080612377)) (node (lf 7315234859) (lf 1089988771796639890) (lf 3162451) (lf 7315234859))) (node (node (lf 114908697043081) (lf 1515577) (lf 121510733389981) (lf 105563585773596)) (node (lf 32437673615379) (lf 106115490054320) (lf 132506789224625) (lf 1753174)) (node (lf 6510092313) (lf 114363102478534) (lf 3227907) (lf 6510092313)) (node (lf 96768768688294) (lf 1761367) (lf 3539297) (lf 96768768688294))) (node (node (lf 1466515) (lf 106115288604825) (lf 6376087639) (lf 126454441230366)) (node (lf 120407194820755) (lf 127008023109831) (lf 2007157) (lf 133056342933606)) (node (lf 127004935774343) (lf 123709085573325) (lf 3309861) (lf 127004935774343)) (node (lf 106114751783081) (lf 66526963769429) (lf 3449251) (lf 106114751783081))))) (node (node (node (node (lf 141838208024582) (lf 106114751766673) (lf 136903762043093) (lf 3391869)) (node (lf 86321931657363) (lf 1414163272303001642) (lf 6375989279) (lf 105564793733166)) (node (lf 120409073868939) (lf 1035941177416278150) (lf 68727597867061) (lf 2031736)) (node (lf 819750800968704134) (lf 114912858284177) (lf 3457327) (lf 819750800968704134))) (node (node (lf 110512261243017) (lf 133603213631667) (lf 12765570287955625001034) (lf 113259361976336)) (node (lf 14429708435) (lf 68723570860061) (lf 128108608643271) (lf 126456320278586)) (node (lf 121508719730837) (lf 50033081278475) (lf 16712114361) (lf 121508719730837)) (node (lf 8560118009301034123400) (lf 12470512451469814947858) (lf 3547567) (lf 8560118009301034123400))) (node (node (lf 95118293082253) (lf 16443220149) (lf 68725718605909) (lf 117657945423896)) (node (lf 14563877013) (lf 9298023808194401697948) (lf 1117024664621220008) (lf 119860592590926)) (node (lf 4362330137) (lf 13758980237) (lf 2072801) (lf 4362330137)) (node (lf 12685025453) (lf 7852433491) (lf 3539287) (lf 12685025453))) (node (node (lf 936845489248239752) (lf 66524816023593) (lf 139103053717661) (lf 1277980)) (node (lf 85232590957988797898440714) (lf 14228750536) (lf 1666395641519816754) (lf 1785946)) (node (lf 1482921) (lf 1712209) (lf 3350935) (lf 1482921)) (node (lf 11745444006) (lf 1540282755446358086) (lf 3285391) (lf 11745444006)))) (node (node (node (lf 9799024774) (lf 1466419) (lf 136903762043081) (lf 3408255)) (node (lf 954862087250813074) (lf 103916399648939) (lf 15101305049) (lf 113261912113206)) (node (lf 8043618171440365453450) (lf 5973352521) (lf 139104664576181) (lf 138554572243056)) (node (lf 1384489) (lf 123709085524113) (lf 3359031) (lf 1384489))) (node (node (lf 5033287691) (lf 1089971177462849682) (lf 121510733439179) (lf 126453501706256)) (node (lf 14429905055) (lf 106115557187765) (lf 1044962122311188646) (lf 136351925076026)) (node (lf 990895282651873428) (lf 113813212455051) (lf 2072701) (lf 990895282651873428)) (node (lf 96218878664843) (lf 133605361361107) (lf 3293509) (lf 96218878664843))) (node (node (lf 25840603766799) (lf 170428060852274) (lf 68725987057741) (lf 1245208)) (node (lf 101715094446217) (lf 35738222010417) (lf 1974385) (lf 131955220676686)) (node (lf 6510092319) (lf 1695823) (lf 2040001) (lf 6510092319)) (node (lf 26941189316623) (lf 16443416787) (lf 3539291) (lf 26941189316623))) (node (node (lf 1204243) (lf 101717107974297) (lf 9298167940976811344028) (lf 138548935098396)) (node (lf 120407194837147) (lf 56630687948871) (lf 134706483716275) (lf 126458870415456)) (node (lf 30239724216359) (lf 62128917192783) (lf 3547567) (lf 30239724216359)) (node (lf 62125695688721) (lf 118761685926086) (lf 3359091) (lf 62125695688721)))) (node (node (node (lf 1122439) (lf 63225878470707) (lf 136903762026649) (lf 3539327)) (node (lf 14429659283) (lf 103366643826858) (lf 23757373539) (lf 1490998)) (node (lf 6241361947) (lf 13490512009) (lf 2039929) (lf 6241361947)) (node (lf 11342766217) (lf 8855446076609906933904) (lf 3309881) (lf 11342766217))) (node (node (lf 13624254603) (lf 4094107701) (lf 120960977617098) (lf 136349106503696)) (node (lf 963870386419859602) (lf 139100906021045) (lf 1908841) (lf 119859653066816)) (node (lf 2080595983) (lf 113263389532298) (lf 1711436585663037500) (lf 2080595983)) (node (lf 95669055742090) (lf 133605092909203) (lf 3342667) (lf 95669055742090))) (node (node (lf 43432789794823) (lf 12416639143) (lf 123709890977997) (lf 138548666662936)) (node (lf 32437673631771) (lf 1441187618913452080) (lf 1657386792527921200) (lf 119861129461846)) (node (lf 6510092317) (lf 12322848423588720590862) (lf 1135043461647171776) (lf 6510092317)) (node (lf 1360113478899384334) (lf 16443482325) (lf 3440993) (lf 1360113478899384334))) (node (node (lf 12013707411) (lf 101717107875993) (lf 6510338135) (lf 113260301500446)) (node (lf 120407060603019) (lf 127007486189767) (lf 134156727763122) (lf 138553498501216)) (node (lf 96218610196615) (lf 62128917192777) (lf 3522847) (lf 96218610196615)) (node (lf 106114751783085) (lf 53332287348761) (lf 3252619) (lf 106114751783085)))) (node (node (node (lf 13356032135) (lf 133602945179827) (lf 9150593986187708924056) (lf 95667175669776)) (node (lf 12282175623) (lf 1548349) (lf 1892455) (lf 113262180548666)) (node (lf 121506572230797) (lf 15638143177) (lf 1693419988130267192) (lf 121506572230797)) (node (lf 15637815465) (lf 63227757764691) (lf 3277117) (lf 15637815465))) (node (node (lf 909820593553113227) (lf 16443154611) (lf 120410617757850) (lf 100065759117336)) (node (lf 1253401) (lf 106115557138589) (lf 13282160193960348811304) (lf 131954281152576)) (node (lf 2080612369) (lf 6241787981) (lf 139104664395965) (lf 2080612369)) (node (lf 4094042157) (lf 1089990970819895442) (lf 3342675) (lf 4094042157))) (node (node (lf 114910844559501) (lf 35737953558553) (lf 139103053766813) (lf 113260167282716)) (node (lf 50029859659795) (lf 178126521466952) (lf 1990771) (lf 136353804124246)) (node (lf 6510092305) (lf 114363102478534) (lf 3260675) (lf 6510092305)) (node (lf 96768768688294) (lf 48934106587207) (lf 3260771) (lf 96768768688294))) (node (node (lf 1728659) (lf 136902151184537) (lf 6376087631) (lf 1294366)) (node (lf 102815008776331) (lf 118211393151111) (lf 68727597867123) (lf 136354877866086)) (node (lf 100617059360903) (lf 132505178595533) (lf 3326245) (lf 100617059360903)) (node (lf 97318524493969) (lf 66526963769417) (lf 3539321) (lf 97318524493969))))) (node (node (node (node (lf 1138823) (lf 106114751733905) (lf 119311441764505) (lf 3416479)) (node (lf 117108525670547) (lf 1414163272303001626) (lf 1843297) (lf 1425454)) (node (lf 8043492070650799079562) (lf 1035945575462789254) (lf 13724936101522781667380) (lf 2064508)) (node (lf 1035923583082487942) (lf 123709085573265) (lf 3506479) (lf 1035923583082487942))) (node (node (lf 900812294115631238) (lf 133602945163411) (lf 12765570287955625000986) (lf 117657408552976)) (node (lf 14429905043) (lf 68723839311925) (lf 127008828350631) (lf 1523770)) (node (lf 121508719730829) (lf 1486230763086635018) (lf 16712016089) (lf 121508719730829)) (node (lf 1400875) (lf 12470512453668838203410) (lf 3178821) (lf 1400875))) (node (node (lf 112710479126669) (lf 9002857885867424759956) (lf 68725718605901) (lf 119856968712216)) (node (lf 12416393353) (lf 9298023808194401632412) (lf 68727060930637) (lf 123159127523406)) (node (lf 6509813785) (lf 14832771277) (lf 2072769) (lf 6509813785)) (node (lf 11879686285) (lf 6241853525) (lf 3342681) (lf 11879686285))) (node (node (lf 114361021636748) (lf 66524816023577) (lf 139103053652125) (lf 131951865233436)) (node (lf 87421711769747) (lf 1630279) (lf 1666395641519685682) (lf 131956025983066)) (node (lf 1482925) (lf 62127843434573) (lf 3449251) (lf 1482925)) (node (lf 1450033) (lf 14564384979) (lf 3375473) (lf 1450033)))) (node (node (node (lf 1105927) (lf 32439284441139) (lf 119311441666201) (lf 3441023)) (node (lf 954862087519248530) (lf 103916399583387) (lf 15101305041) (lf 117659958689846)) (node (lf 8043618172539877081226) (lf 14027399367) (lf 134706483601589) (lf 136355683172466)) (node (lf 3825606697) (lf 132506252353681) (lf 3408183) (lf 3825606697))) (node (node (lf 5033385995) (lf 1089973376486105234) (lf 121510733439131) (lf 1179664)) (node (lf 14429905031) (lf 106115557187757) (lf 1044962122311188646) (lf 138550948364346)) (node (lf 990895282651873420) (lf 120410282221707) (lf 68727329366109) (lf 990895282651873420)) (node (lf 102815948431499) (lf 120410819158163) (lf 3342661) (lf 102815948431499))) (node (node (lf 43432789811215) (lf 170428060852262) (lf 68725987057693) (lf 131951596797976)) (node (lf 119307280490633) (lf 4362575929) (lf 62129722695761) (lf 133054732320846)) (node (lf 4362313753) (lf 43435743043599) (lf 1974497) (lf 4362313753)) (node (lf 25841409253391) (lf 14295916693) (lf 3244381) (lf 25841409253391))) (node (node (lf 5570453523) (lf 106115288719529) (lf 9298167940976811278492) (lf 100066161770526)) (node (lf 102814874558611) (lf 47834057990151) (lf 133605898215603) (lf 1835104)) (node (lf 56628540203047) (lf 53331750412305) (lf 3383707) (lf 56628540203047)) (node (lf 62126769446957) (lf 1777753) (lf 3391859) (lf 62126769446957)))) (node (node (node (lf 13355786375) (lf 11289920815357093109778) (lf 123709622395033) (lf 83572547584016)) (node (lf 10671562887) (lf 103366643826842) (lf 23757471843) (lf 131953610063926)) (node (lf 103914386186389) (lf 14564335817) (lf 66528306077753) (lf 103914386186389)) (node (lf 15637749927) (lf 8855446076609772716176) (lf 3391803) (lf 15637749927))) (node (node (lf 11476885643) (lf 7852204085) (lf 990912328639266970) (lf 138548129792016)) (node (lf 963870386017157254) (lf 103916399599773) (lf 66528037642343) (lf 123158187999296)) (node (lf 1288081172555055118) (lf 119860459298954) (lf 1711436585662906428) (lf 1288081172555055118)) (node (lf 102266125508746) (lf 133605361344659) (lf 3490127) (lf 102266125508746))) (node (node (lf 43433863667727) (lf 12282388647) (lf 123709890977949) (lf 86871887822876)) (node (lf 50029859676187) (lf 12953559217) (lf 1657386792259289136) (lf 123159664394326)) (node (lf 4362280977) (lf 12322848423038629232654) (lf 3162371) (lf 4362280977)) (node (lf 1360112928808026126) (lf 14832803989) (lf 3490145) (lf 1360112928808026126))) (node (node (lf 14161191059) (lf 106115288703129) (lf 6510338127) (lf 119857371365406)) (node (lf 120409073885339) (lf 113812943986823) (lf 1099011914909499570) (lf 1884262)) (node (lf 127005338443943) (lf 62128917192721) (lf 3178789) (lf 127005338443943)) (node (lf 97318524526737) (lf 66526426882121) (lf 3375481) (lf 97318524526737)))) (node (node (node (lf 84122371432583) (lf 102816485367955) (lf 1794139) (lf 100065222246416)) (node (lf 14429659271) (lf 35738222026781) (lf 1612345848116297798) (lf 117660227125306)) (node (lf 121508719730843) (lf 8560262142083443769480) (lf 1693419988130136120) (lf 121508719730843)) (node (lf 12416524425) (lf 63228026216531) (lf 3350935) (lf 12416524425))) (node (node (lf 86321394720907) (lf 12685090997) (lf 1810525) (lf 102264782405656)) (node (lf 5973155865) (lf 106115557073053) (lf 132506789404841) (lf 136352327729216)) (node (lf 4362330141) (lf 7315628109) (lf 3129438) (lf 4362330141)) (node (lf 7315365933) (lf 1089990970954113170) (lf 3408215) (lf 7315365933))) (node (node (lf 114910844559497) (lf 66524816023607) (lf 123709890928797) (lf 119857237147676)) (node (lf 32437673615371) (lf 1679561) (lf 64329148555315) (lf 138552827412566)) (node (lf 434221) (lf 13960339658) (lf 3285391) (lf 434221)) (node (lf 96768768688294) (lf 12617996333166656897094) (lf 3309923) (lf 96768768688294))) (node (node (lf 12013756563) (lf 136901614182553) (lf 6376087583) (lf 131951999451166)) (node (lf 120407194820747) (lf 127007486173319) (lf 66528306159669) (lf 138553901154406)) (node (lf 127005875364007) (lf 114912858316945) (lf 3162407) (lf 127005875364007)) (node (lf 132503030849705) (lf 66526963769369) (lf 3187075) (lf 132503030849705))))) (node (node (node (node (lf 1204359) (lf 132504104607889) (lf 123709622509769) (lf 3359103)) (node (lf 99516339658901) (lf 1414163272302936090) (lf 6510321753) (lf 131953073193006)) (node (lf 8043618172539944263826) (lf 1646665) (lf 136905641320661) (lf 133057014022256)) (node (lf 1035927981128999046) (lf 132505178595473) (lf 3522863) (lf 1035927981128999046))) (node (node (lf 900812294652502150) (lf 133603213598867) (lf 12765570287955624935450) (lf 119856431841296)) (node (lf 12282224775) (lf 68723839311917) (lf 127558852821190) (lf 131953878499386)) (node (lf 846763051944411276) (lf 1486237360156401674) (lf 16712016057) (lf 846763051944411276)) (node (lf 1342097980676988938) (lf 120410953392339) (lf 3195205) (lf 1342097980676988938))) (node (node (lf 918828891648401546) (lf 1499191) (lf 68725718605853) (lf 123155503644696)) (node (lf 14563877001) (lf 9298010295745849426076) (lf 68727060930605) (lf 126457662455886)) (node (lf 4362330129) (lf 14832738445) (lf 2040049) (lf 4362330129)) (node (lf 12684992653) (lf 14564368595) (lf 3391835) (lf 12684992653))) (node (node (lf 114361021636744) (lf 94298575369917379513745432) (lf 9298167940976811344076) (lf 133051376877596)) (node (lf 87421711769739) (lf 47834058006599) (lf 1666395090623021106) (lf 136354072559706)) (node (lf 12081004712) (lf 53331750412361) (lf 3482023) (lf 12081004712)) (node (lf 35737416622097) (lf 14564384967) (lf 3457393) (lf 35737416622097)))) (node (node (node (lf 2617368583) (lf 63225610018867) (lf 136903762043033) (lf 3473791)) (node (lf 10671562899) (lf 102816351084699) (lf 123709823844560) (lf 123157516910646)) (node (lf 1286173) (lf 14564270279) (lf 1135043461982863572) (lf 138555109113976)) (node (lf 11879653543) (lf 8855378520966094717072) (lf 3424567) (lf 11879653543))) (node (node (lf 10403029131) (lf 1089973376620322962) (lf 121510733373595) (lf 131951059927056)) (node (lf 819742003801768070) (lf 106115557187741) (lf 127558852591782) (lf 113262583201856)) (node (lf 990895282651824268) (lf 120410416439435) (lf 68727329366077) (lf 990895282651824268)) (node (lf 102816082649227) (lf 133605361377491) (lf 3211591) (lf 102816082649227))) (node (node (lf 43433863553039) (lf 170427993702438) (lf 105180088500219139439820828) (lf 133051108442136)) (node (lf 972878684850651272) (lf 4362575921) (lf 62129722695729) (lf 136353267253326)) (node (lf 6509797401) (lf 12322848423588720623686) (lf 1974465) (lf 6509797401)) (node (lf 1360113478899417126) (lf 14832836821) (lf 3318163) (lf 1360113478899417126))) (node (node (lf 1220755) (lf 106115288719513) (lf 9298154428528259072156) (lf 102265185058846)) (node (lf 120407060603027) (lf 12027736546106405347334) (lf 134156727894226) (lf 131956428636256)) (node (lf 10847144907794660253702) (lf 62127843434513) (lf 3244315) (lf 10847144907794660253702)) (node (lf 62126769446953) (lf 66526426882133) (lf 3424627) (lf 62126769446953)))) (node (node (node (lf 1368199) (lf 102816619602099) (lf 136903761928345) (lf 85771570872336)) (node (lf 12282224793) (lf 103366643761306) (lf 1884387) (lf 136351656640566)) (node (lf 121506572230805) (lf 15638077641) (lf 66527500640313) (lf 121506572230805)) (node (lf 12416589993) (lf 1728595) (lf 3506491) (lf 12416589993))) (node (node (lf 13624369291) (lf 12416622771) (lf 120960977617050) (lf 85772107743256)) (node (lf 963870386419859590) (lf 139100906021037) (lf 66528037642313) (lf 126456722931776)) (node (lf 1302682) (lf 6241755211) (lf 1711436585126035516) (lf 1302682)) (node (lf 4094009387) (lf 981902380739747986) (lf 3244369) (lf 4094009387))) (node (node (lf 97316510998665) (lf 101167352135846) (lf 121510733455517) (lf 102265050841116)) (node (lf 50031738724379) (lf 12953526449) (lf 16175145137) (lf 126458199326806)) (node (lf 6509764625) (lf 114912858300615) (lf 3187075) (lf 6509764625)) (node (lf 97318524510375) (lf 9003002018649834406036) (lf 3514795) (lf 97318524510375))) (node (node (lf 1269907) (lf 136901614280857) (lf 6510338079) (lf 123155906297886)) (node (lf 102815008776339) (lf 127008023060679) (lf 133605831098546) (lf 131956831289446)) (node (lf 127005875314855) (lf 101553310987325458780586000) (lf 3260709) (lf 127005875314855)) (node (lf 132503030849709) (lf 66526426882073) (lf 3424633) (lf 132503030849709)))) (node (node (node (lf 92919001391241) (lf 133603213615283) (lf 51133398278219) (lf 102264245534736)) (node (lf 14429905049) (lf 68723839311931) (lf 1612345848116297766) (lf 119859250413626)) (node (lf 103914386137229) (lf 1663051) (lf 1693419987324829752) (lf 103914386137229)) (node (lf 15637881001) (lf 50033618214931) (lf 3375425) (lf 15637881001))) (node (node (lf 95118293049483) (lf 16443187381) (lf 68725987057755) (lf 105563317338136)) (node (lf 10268876937) (lf 139101174472861) (lf 136904835915945) (lf 138551351017536)) (node (lf 6509813789) (lf 14027432139) (lf 2072825) (lf 6509813789)) (node (lf 11879686315) (lf 1744981) (lf 3424599) (lf 11879686315))) (node (node (lf 96766755176584) (lf 66524279136281) (lf 123709890863261) (lf 123155772080156)) (node (lf 50029859659787) (lf 1745097) (lf 64329148424243) (lf 123159932829786)) (node (lf 160532187676712) (lf 13960339654) (lf 3293443) (lf 160532187676712)) (node (lf 11812593834) (lf 1540282755513507922) (lf 3424615) (lf 11812593834))) (node (node (lf 14161240211) (lf 9150449853405299277976) (lf 6376054863) (lf 136350046027806)) (node (lf 120409073901723) (lf 127008023044231) (lf 68727329415253) (lf 1966192)) (node (lf 127005338427527) (lf 123709085573321) (lf 3162411) (lf 127005338427527)) (node (lf 106114751783057) (lf 103971162662587912732344344) (lf 3219847) (lf 106114751783057))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a0e0f581f10d05 0x1a0c30d81e90c41 0x1a0e18a82e28c37 0x1c461b0830d06b9) (w 0x1c4e37584b50de1 0x193238ac3fd0c91 0x1c5e38486ef07fa 0x1baa2d0c56b0b41)) (q (w 0xa5238ac6fb0e2a 0x17e42fb471981a2 0x1c6e20682e28bef 0x1a8a38ec4b50a31) (w 0x14f238fc6e101c2 0x1742390c56d0c0e 0x182430347238c12 0xfa41b047258bea))) (q (q (w 0x1ca618b84c28e4f 0x17d2395c1950985 0x27c349472d8e42 0xd7c19f86828e5f) (w 0x1cce19f835e8e63 0x135430386090bc9 0xb8a39ac4b50a7a 0xb8a1c1c37d0706)) (q (w 0x1dc21b47378656 0x15ce2b585728e73 0xd7a39dc6110a79 0x1dc09b473d85ca) (w 0x1cc639883608e7f 0x95a3a0c32f06c1 0x1d0e0bb84af033e 0x1d160a581470c51)))) (q (q (q (w 0x2a3a3c17f095d 0xe141af4749844e 0x1d3614f82d28e97 0x1c623a7c23f0a21) (w 0x8dc11447198536 0x15742bb815e8ea3 0x16a62f985a88ea7 0x113e22782db0b9a)) (q (w 0x69a2e6c17d0951 0x59a3aac5570afe 0x6bc005475784ea 0x1d6e15c82948eb3) (w 0x17522b6c56d0c01 0x175c2da45d58bae 0x163a2c2c5850b6b 0x3cc00545658aca))) (q (q (w 0x3c4005458f81de 0x165a3afc0ed0ebb 0x18142ca45978ad2 0x165e2cb85c88b2b) (w 0x163e3af858f0d3d 0x3943b0c0e70015 0x57c3aa857481cb 0xb6c2b185ac8eab)) (q (w 0xdfc17147638af6 0x183429e476588a6 0x1d5e13c87568c1b 0xc9238dc4050e35) (w 0xb6c2d285570b62 0x155e1d783ea864b 0x41a2d8c5670b05 0xb8a083c1090012))))) (q (q (q (q (w 0x3f4005410986f2 0x162e304858a8ecf 0x16fa304c20b0509 0x1dc05c45bf8bf2) (w 0x160c2f4860e8ed3 0x17a60e985838a7a 0x77a2c3c56b0b0d 0xfc434b476b8356)) (q (w 0x180a346c68f0d1a 0x15a42b8476d8c0a 0x1ad412e86f08ad3 0x3ec09b45718d1e) (w 0x1dc60f981668edf 0x15dc10a855d0b11 0x57c2b1857a8abb 0x3ec07b800a8ac7))) (q (q (w 0x15ee19784388aef 0x59a3b8c1f90ee1 0xd414947738556 0xd041994775852a) (w 0x1de6197800a8eef 0x171a3bdc2210015 0x16f62de85c78c0a 0x78a3bec32f0865)) (q (w 0xa74335477f82fa 0x12d435d4781853e 0x1e0e2a4854d0d7a 0x232250c4b50941) (w 0x1c603883d5022e 0x23633d84770dd9 0x77a23bc4590251 0x175c3084785835e)))) (q (q (q (w 0xaac10b82928c23 0x159e2b385e68f0f 0x197c37984470dbd 0xb7c17083948bcf) (w 0x1e2e17e835e8f13 0x17ba239c4730dd9 0xcfc19a45ef8bf2 0x1e3e018805e8f1b)) (q (w 0x1dde21b87770875 0x17aa239c4730db1 0x17d428f456d8ada 0x1e46051800a8bd7) (w 0x2a43b347938152 0x8dc11e82948ecf 0x1e5e05485768f2b 0x78c0d4819702cd))) (q (q (w 0x7040d9479983c2 0x15523cdc2950532 0x18142f645558bfa 0x1c0c12e86b88bdb) (w 0x1e7e18683048f3b 0x29c3d0c0a10015 0x1e9600c835e8f47 0xd723d3c4fb09c9)) (q (w 0x6d23cfc3610f3e 0x1ea60f181e1037e 0x96e12d825d0ca1 0x1eae37684710dc5) (w 0x16621c0c38105c5 0x974338456b8ad6 0x7040e181de8b33 0x1ebe0c781de8f5b)))))) (q (q (q (q (q (w 0x1a123d8c2130509 0xf2c1dc47b383be 0x1ede047800a8f6b 0x17f42dc47b9812a) (w 0x13ec36845b98b4a 0x1d9622887648f77 0x79e34381e70c5d 0x79a343c1c903d2)) (q (w 0x97c35e41e78c36 0x1efe1d7843a8f7b 0xd822efc5f90bbd 0xbc417145f985f2) (w 0x1f0e22982e28f83 0x1f160ef8035026d 0xb8a3e3c3cf05c5 0x9fa3e4c401080e))) (q (q (w 0xf24171427f82c2 0x1f0e22887c28f97 0xfaa3e6c3f70a39 0xdc1ae435786ae) (w 0x4223e8c1370f9f 0x11ec371410986fe 0x15542d2447b8d92 0x14422aac2db0006)) (q (w 0x14ee29d85a58486 0x1f4e01f82bd024d 0xa623eac4790dc5 0x11fc36447d78446) (w 0x1f6e15682968fb3 0x1b623b1c76302bd 0xb8423647d98fb2 0xf4c277446b88d6)))) (q (q (q (w 0x15762ae815e88db 0x18e1a2834700c5 0x79e0f281df03cd 0x14723eec22309ed) (w 0x13ec392c53d0e4a 0x1f862e3860a8fbf 0x1f8e19083230aa9 0x1f9618b830d095d)) (q (w 0x10dc21980370665 0x5418980268fcf 0xb6c2d485b68fd3 0xe642aa437786ee) (w 0x104417145a9873e 0x6ac0b34411882a 0x16de0bf81750016 0x13c23d7c7af03c5))) (q (q (w 0x3ac09b47eb8446 0x5dc25e84a881d7 0x14f430885c0897b 0x182c29e461187c2) (w 0x180c302860a8fdb 0xb6a301c5310a7a 0x1c8c24445ad8b5a 0x175c2e046058c0e)) (q (w 0x181e2b586128b83 0x1642144c53d0512 0x92c30985918b46 0x182e12f85a38a7a) (w 0xa12391c01907d5 0x164412747ef8546 0x1c8c18183ea8fe3 0x1fd600b81848fe7))))) (q (q (q (q (w 0x58c3fa47f784ae 0x12d424e47f584ae 0x1fe61368256893b 0x12c23fdc2fd0961) (w 0x109a395c4a70e56 0x16ac16d47fd81c2 0x13dc11d85108b57 0x181429e47ff89de)) (q (w 0x16e62dc82da8c0b 0x10ea2e4c5d70b91 0x181c29e45d78206 0x1f842124607850a) (w 0xabc14a47e18a7a 0x200e17c83ea9003 0x14ea3c1c5510f05 0xb240f3453b87a6))) (q (q (w 0x157e2af800283cf 0xa2b0c5610005 0x156c00145598ab2 0x156e2ba815e8007) (w 0xb6a0afc57902bd 0x184c29e42db8b4e 0x14f6307853c8aeb 0x15fa2bcc5fd0af9)) (q (w 0x17fc16d457d8bfa 0x15662f9855885b7 0xa2bfc5e30bb5 0x173c2af40038bc6) (w 0x169e2e785aa8abf 0x15822c0c59d0b01 0x120430845618b3a 0xfd41f785a68b3b)))) (q (q (q (w 0x173e12281668b57 0x146a2edc0d70fdd 0x17d426985330596 0x1fb439085670eda) (w 0xc2c3b142cb8a7a 0x178e01a81b28617 0x17ce004807f0f35 0xd722fec1ef02bd)) (q (w 0xf2423645ff8652 0x13c41e584f688db 0x183e15385628797 0x155617682e70aa9) (w 0x1fb2308c0e7026d 0xe5c27946138b8e 0x294056800a8fdf 0x201e3008534900b))) (q (q (w 0x14d42ed84df0849 0xb9e17387e28bb7 0x26c005480985da 0x203615d81669017) (w 0x131e26384c50ec5 0x176e22380d70bb5 0x1d8e06a84470849 0x203e068820b0529)) (q (w 0x18121d1c5b90745 0x1ec1dd45b986d6 0x8d4282481187d6 0xd3a11ac5190a3e) (w 0x2a282c33b066e 0xac193481380f6 0xfaa193c353069e 0xc44254481585ee))))))) (q (q (q (q (q (q (w 0x125c3ee43118962 0x14443a787f4902f 0xa5c11c822a8feb 0x3c414b48198532) (w 0x2076049800a9037 0x207e21c807f0771 0x10dc27980d10c11 0x7bc131874c9043)) (q (w 0x20604085f29047 0x7bc16945f38772 0x140c28084c704c6 0x1342412c5370a6a) (w 0x2042413c365098a 0x10e2414c2df05ee 0xccc21c482b863e 0x20be1118256905b))) (q (q (w 0x115e22c845705c5 0xb8a1d0c3a107c5 0xb8a201c40b0806 0x1a0a205c4170826) (w 0x10ca209c3cf068a 0x3bc21b4417903e 0x18342f784e081df 0x1a0e1a282e288b3)) (q (w 0x13ca40fc2230529 0x17a418c509043e 0x88c3fb48338086 0x176e15185da906b) (w 0x105a41bc2f9094d 0xbec1af48398652 0x20ee170883885f7 0x2a41ec0790529)))) (q (q (q (w 0x90c14a483f812a 0x210e27d85349083 0x158a16dc2db0b5d 0x1f1a2b1c1ed03de) (w 0x172421345af8682 0xdec1c047c78e76 0xe0617c835e86f7 0xd84422c037026d)) (q (w 0x212611c8228908f 0x10da425c3410f95 0x6043fd484d875a 0x213e1da80ee8ff7) (w 0x2146253831b0e55 0x59a429c2f506bd 0xe741ef4855857a 0x21663a4829490af))) (q (q (w 0x16f621185bd07c5 0xa1a2cbc597050d 0x1404263485b8ad6 0xd0c02345018a06) (w 0x217e2b8851a90bb 0x125a430c0171025 0x1a5a431c1e102fe 0x12e4263469784ca)) (q (w 0xac40b34865896e 0x37c2af4867856a 0x1174171486981b6 0x8e414c486b88be) (w 0xa5a437c29710db 0xf1c1db487181ea 0x1ebc0c381e290e7 0x21de074813690eb))))) (q (q (q (q (w 0x203243cc07b0eed 0x89c14a487b857a 0x1940cc87e890fb 0x142427847e980c2) (w 0xab43b94509843e 0xa5c03e82928ee7 0x4ac0e3804690ff 0x54432a40478252)) (q (w 0x220e43083ea9103 0x1a0a442c0790015 0x1a0e21d84390792 0x21d40c381610369) (w 0x8ec11441b58f52 0x6d2443c4f709de 0xd7a0dac875006a 0x1ea23c6c3610f1a))) (q (q (w 0x1d9c09b4889806a 0x222e1d784f68ecf 0xebc277823b09ed 0x8ec11484f68477) (w 0xc34341423b875e 0xbe401c8874911b 0x60a447c35f06ba 0x224625384b1032a)) (q (w 0x2a449c2d700bd 0xaac11548958152 0x12ba44bc2970532 0x22341ae431b8636) (w 0x3f409b488d86c2 0x226e17b82e29133 0x1d9a44ec2f91121 0x1eac23987678146)))) (q (q (q (w 0x84c272408d811a 0x1eae1a2839488e7 0x73a272c5ed09c9 0x84c12441cf8b0e) (w 0x227e27d851a8493 0x10e2450c54f0d71 0x175e2eb83b90792 0x228e00280090169)) (q (w 0x229612b80a71109 0x2232453c3c90771 0x1ec27948a9865e 0x22b6179831a9157) (w 0x1ba2457c33506c1 0xd0419a48b189f6 0x22d626d84989167 0x13e02780550c31))) (q (q (w 0x13c339804b0c45 0x22de1758352809f 0x1ad433881490c41 0x22ee1b583509173) (w 0x19c245ec1e90d5d 0x59a45fc6af00aa 0x6a40ef48c18352 0xf2c3a748c382ce)) (q (w 0xc44180474f89e2 0x231611e82928603 0x6460cb819103b5 0xeda444c88903c5) (w 0x1eb414b48c78792 0x126425647ad8352 0x231611b88c4895b 0xdb61b683750d95)))))) (q (q (q (q (q (w 0x232621f84410cd5 0x1a12465c27302cd 0xff431b48cd8352 0x110432b48cf8cd2) (w 0x8ac14a48d18d42 0x113437448d38f2a 0x1b32226c8c90cba 0x13ec38048c98f76)) (q (w 0x13ec31848d58e0a 0x6cc14846318c6a 0x235e0df81668523 0x15dc09b48d9832e) (w 0x1fbe27c87ee91b7 0x11ba46ec00910f1 0x179a237c2dd05be 0x1c8c057444d889a))) (q (q (w 0x237e0bf81e08bcf 0x762470c17303c1 0xb8a0b9c1fb02e6 0x782471c3890716) (w 0x7dc0b348e5802e 0x8cc19d830a91cf 0x14c426881bb031a 0xe4a0c6c4d30a66)) (q (w 0xa520ddc39105ba 0x12d42694233806a 0xe4607a84368617 0xeec40880070605) (w 0xe4e25f84a88607 0xb12298c38506b9 0x16f2161c2c302ca 0x35c3e342c5873a)))) (q (q (q (w 0x1aac1fb863c8b7b 0x23a6053800a8f8f 0x23ae1f883f70c8d 0x23ac32883f30de1) (w 0x1b541fe864291d7 0x192a321c8eb0db6 0x1b6e36c86ed07e6 0x8b612b80790459)) (q (w 0x6560cd819503c1 0x23ae16e83350e21 0xa5414b81af1109 0x18640ad867691db) (w 0x1cb438e415b8e8a 0x1d161a1812c8e5b 0x92477c0330091 0x21c06748f18026))) (q (q (w 0x23d6205827711e7 0x22e242ec03310b9 0x11f43fe415b82b6 0x22e624083de8ffb) (w 0x1d8a42bc47910ad 0x12041d0476388fa 0x223e002888e8743 0x2da46ec0f911b9)) (q (w 0x22ea059c0b3000e 0x11d42dc40b788ea 0xb1623c82c48b73 0x22ee01b842f0669) (w 0x23de379813f0cd5 0x23e61e5851109e1 0x1bf2161c2c30489 0x1ae247dc6d105d6))))) (q (q (q (q (w 0x23ac18248fd8a96 0x53c32c43058f1a 0x240601a81de91ff 0x240e25483110985) (w 0x241637e84b50e1d 0x5ec05087c50015 0xdbc362490783c2 0x86c24c49098c52)) (q (w 0x1be425a870c9217 0x1bd425a87028e1b 0xc0618084b0921b 0x1b5636f88570da9) (w 0x59c487c17103c1 0x244e076800a9223 0xa4600480770521 0x5943c385e30529))) (q (q (w 0x88c3a749158556 0x23e40bb8496922f 0x246e22f87c89233 0x20d641a818f105d) (w 0x166a48ec21702cd 0xdc082459b8ea6 0x146a082c87f052e 0x3d421c4753896a)) (q (w 0x80c102891c90ff 0x24861118292923f 0x12ba491c017105d 0x412492c49705fe) (w 0x5f412b4105885e 0x15b62b68842885f 0x1fbe21287ef0a69 0x1cec39085c90c02)))) (q (q (q (w 0x201e3908806924f 0x131c43283f50a31 0x24a6109824a90cb 0x646462819102cd) (w 0x1faa159c2b30529 0xe43df48419082 0x10ac1ac48c5806a 0x5b4345492b87d6)) (q (w 0x34c32e492d8d8e 0x61c0f0492f81c2 0x1f2e3e58722830f 0x1852498c2130d49) (w 0x5463318151029e 0x24ce06b80e10ca9 0x24d60a081450c51 0x1faa49bc3fd0911))) (q (q (w 0x22aa49cc9170a46 0x2214455493b844a 0x24f604e800a9157 0x11ca49fc0550d89) (w 0xbac37a4473873a 0x186c35d494186a6 0x5b437a461b8d0e 0x1ae2343c1d30d26)) (q (w 0x8224a1c7050e9a 0x251603280610332 0x251e32481430cf1 0x252615681ad1241) (w 0x109a13fc16504fd 0x1ebc34245978b2e 0x112622485a69297 0x59a2d3c2a50c1d)))))))) (q (q (q (q (q (q (q (w 0x1122307c1f503f6 0x5f40f044498896 0x3b410e82948897 0x240c0cd844a929b) (w 0x240a2e6c5cd02fa 0x14ca4a7c4a9032a 0x134a28ac4d30a2a 0x782297c51b0a5e)) (q (w 0x1844005495182f6 0xe4e0ba839292a7 0xeda42dc85b0ae9 0x1fba4aac4f70796) (w 0x17fa3f7c76d0b8e 0x114c41c495786f2 0x5a40ec483985c2 0x256e010886a92b3))) (q (q (w 0x1eae38887ab06b9 0x138a1fdc3fb0911 0x17740af849309fa 0x10fc07087ee82bf) (w 0x1fda27ec0e10c12 0x24400546098436 0x8e411e825692bb 0x25860b8822c92bf)) (q (w 0x1824b1c26b11e5 0x13ec3354965818e 0x23e438046678cce 0x206e0d7881a8cd7) (w 0x38e2ac856f01c5 0x1c022acc7590531 0x784342456f8446 0x7940b481cb11f3)))) (q (q (q (w 0x259e0ed86848397 0xbba154c59b0551 0x1e1434242db85b6 0x166e3ac868485df) (w 0x1b223acc7ad0d09 0xdb4316478580aa 0x25a612e870286db 0x18ea403c43f100d)) (q (w 0x18fa31dc25b0d2e 0x17a212dc25b0f7a 0x97430e45e982da 0x82c303461d8c66) (w 0x182630481668d2f 0x59a116c1770459 0x73a159c91d0566 0x11409441cf83d2))) (q (q (w 0x25ae20580ce8f7b 0x181a4b6c03d00c1 0xd9c1fd496f8426 0xfee0f486fe86cf) (w 0x1b8a4b8c36b0dfd 0x4a24b9c705087e 0x2a0e3c2c1038e 0x4fc32c4975807a)) (q (w 0x1bfc3a9870292ef 0x1d4c35549798dea 0x18b24bdc6a30d4e 0x63c254497d8292) (w 0x52430b497f8336 0x52430f4981827e 0x260444086189307 0x1a6c02a866e9103))))) (q (q (q (q (w 0x261604f86d89303 0x198a09dc13b0cbd 0x56435d4987827e 0x51431f49898c9a) (w 0x56431c498b8296 0x4fc31b498d8296 0x53c32a498f828a 0x1aaa4c7c98f0c72)) (q (w 0x1c3a4c8c6e701c2 0x18e24c9c65307fa 0x18520abc14902ae 0x55e0ab8619028a) (w 0x196e320814f0cb5 0x1992302c3630c09 0x22a4cac64d029e 0x265e093812d07aa))) (q (q (w 0x19ea4ccc20305b1 0x152c381499b828a 0x180c2668518933b 0x1c12266c60d0bee) (w 0xd0401d499f8a8a 0x268e43d82d89343 0x1d3a4d2c2bd1331 0x384374474f892e)) (q (w 0x1ca41af46ad8d5a 0x58c48c87f88e53 0x10d607984348ff3 0x1c1e38587df0e0d) (w 0x2452116c1630459 0x8cc0054919842e 0x8ce10b87870556 0xb62155c7070e11)))) (q (q (q (w 0x1c842f54707855e 0x1a7a3c3c4b50bd7 0x133424448d191a2 0x192a266c73b0baa) (w 0xaec4c749a79336 0x153c37f49a982ce 0x13e421e84cc9357 0x86c0438245025e)) (q (w 0xf44d182d502ce 0x24438189ab0016 0x198c382809b134a 0x152c4d3813f12fa) (w 0x17c01e82c68437 0x18b400f820505b2 0x86c0b181610292 0x269c048809b0016))) (q (q (w 0x574108815e8437 0x12e4224859304ce 0x17d42f68519096e 0x1f7c39087ed099a) (w 0x1934327865109f6 0x2a0aec63d0ca6 0x1b3412287cf0432 0x16e426684f909f6)) (q (w 0x1c842e8848906c6 0x10f44ba812e82bf 0x57c4ba81268433 0x59c04380910432) (w 0x1c0c31689a50e0a 0x21ec0a4822d0dfe 0x152c0ae809b045a 0xb244cd849b0436)))))) (q (q (q (q (q (w 0x5764c3854f048e 0x1c0c0afc3f11309 0x5762a5815d134e 0x12d41ba81eb09a9) (w 0x1c842f2862d0dfe 0x152c2a787030dea 0x86e0e486088433 0x814005803d00bd)) (q (w 0x24410d809b003e 0x269c0ae8219134a 0x235438e4219930e 0x1c0c37a815f0dfe) (w 0x152c39085f50a9e 0x19ec10c89a702ba 0x574137864a82bb 0x59a0aec5451336))) (q (q (w 0x244c14a415f9292 0x24540af800a8433 0x12a20afc2230ff2 0x1f6a10dc1770336) (w 0xb640b381bf0eba 0x86c0e48919055e 0x24415782d90932 0xab416c422d84de)) (q (w 0x1fdc10b8167123e 0xab6156899884cf 0x9bc491809102bd 0x8b604d822c82bf) (w 0x1b6425983f10a31 0x81400f809f0346 0x8cc2fa816702ee 0x244333809b0e42)))) (q (q (q (w 0x144c0af813f045a 0x25f415681c9133a 0x57e0ae89a704de 0x68e0e4826702b9) (w 0x68c10287070cc5 0x9bc09f897d02be 0x19ec2a2815d134e 0x284053895282bb)) (q (w 0x121422685b882bf 0x42c30287ce8347 0x26540d1865b026e 0x42e242844d0c86) (w 0x8b600581811149 0x8b444c80ab0215 0x153c0ae815f0142 0x68c32d422d8a96))) (q (q (w 0x1e7c2428643132a 0x2c44c88450156 0x57c2a7854b045a 0x68e0ae80a70142) (w 0x8b64ca85b90cb5 0x68e0ae80970345 0x8ce05388990f41 0x17c0328319004d)) (q (w 0xab63d1815c84cf 0x9bc15680090215 0x153c0ae815f0466 0x57405581a304e2) (w 0x68e05089528217 0x186a138c3411175 0xac44a642ad8392 0x11260fa876a858f))))) (q (q (q (q (w 0xa4223fc47f116d 0x85c420429180f2 0x12e600388aa8933 0xa5a23cc4791281) (w 0x5840c34105820a 0x133623884fc830f 0x201a1b3c47506cd 0xb84416447188e2)) (q (w 0x11d63bb83b90792 0x13f626a83750c59 0x42c0ae80a711b5 0x192a085c6ed0a8a) (w 0x1f1c34e415d87ee 0x17ac3ef89048a27 0x174615788708b27 0x1b822f6c5510dd9))) (q (q (w 0x18161f0885705d6 0x240a0aec15d0db1 0xfc4350460982fa 0x164c386461b8d3a) (w 0xfdc32445938bd6 0x182434246498dae 0x196e22586848c13 0x2204314813b0ced)) (q (w 0xaae2c982aa8277 0x1b722c9c3f10dd9 0x13f2314c6f307e2 0x4e432f44fd896a) (w 0x1b5e0b189608d3b 0xa120c6c4c70319 0x1a12069c2a301a6 0x2054171410b8216)))) (q (q (q (w 0x1b5e13686d68dbb 0x42a30dc61b0d55 0x9a4461410b8aa2 0xa4a134c26d05ae) (w 0x7e448e825703ae 0x1dca0ebc2d903e6 0x9a40eb82d5121e 0x13f437a41d78216)) (q (w 0x14f42b386ff0e06 0x42c0ff81e50a9e 0xaec488426985b2 0x1544483813b057a) (w 0x9b6085826905aa 0x77c018809f04cd 0x216a133c0a50016 0x268c3418657125e))) (q (q (w 0xe4018802100ca 0x77c0d2878f006a 0xb5414d84491352 0x2444d444fd827e) (w 0x198439686648d07 0x2c34182bd0cce 0x241c33d813f09fa 0x9a416a89510a9e)) (q (w 0x75c36b854504da 0x1c0c36c83f10216 0x13f627e867a8ccf 0x2441218855131d) (w 0x13f400546839276 0x241c0f081710d06 0xb544a881d70cce 0x75e136810b04d2))))))) (q (q (q (q (q (q (w 0x7840b8895104cd 0x9a413681d705aa 0x1dc20ebc5ed0216 0x95c2e6844b1216) (w 0x42c2a781d702fa 0x784128874e83af 0x193c25a889e84a3 0x1c544c987170bea)) (q (w 0x1514155872107fa 0x75c13782590a9e 0x151412842678aa2 0x99c0eb82d70216) (w 0xb5c22542518e06 0x17b40eb810b04a2 0x262c4c686708217 0x6160c9818483af))) (q (q (w 0x94634c81590c79 0x99e14b82b70565 0xaca134c13f0cf5 0xa52133c267035a) (w 0x4dc33d426d8ef6 0x18fa137c6b90296 0x39c32c8097029e 0xace4bb86708557)) (q (w 0xacc0a9814b0ca9 0xade0a586b88567 0x52c33942d58cf6 0x116c21b43fd8d5e) (w 0x1adc0a586788897 0x9b615c826c89fb 0x18da137c10b04dd 0xaac073815302b2)))) (q (q (q (w 0x52c33d40e7812e 0x173601080608557 0xd72327c2eb0d99 0x193c37c46678072) (w 0x76a327c85707c2 0xd620b8c1fd02e2 0x1df43f341fd86f6 0x1a0e01b879e86b3)) (q (w 0x1f603e807f09ed 0x39e08580e70f45 0x9bc073810b05a9 0x19ec24086d881cf) (w 0xb562a8808c84df 0x248a240c85305c5 0x1f2404646d7922e 0x120e24186c88df3))) (q (q (w 0x19ec386c1470c59 0x120e241867a8e2b 0x1b8a38bc7a70e09 0x19ea23ec67b08fa) (w 0xecc27b474f8286 0x40c2eb4225844a 0xd5c21945d78012 0x10ca1abc109074e)) (q (w 0x3e4426475d865a 0x15ee07e857a81f3 0x1dae19787cf0871 0x4223aec75d0fcd) (w 0x15ec0054773874e 0x2c1d887388f43 0x9bc241876b05f6 0xde437c835685f7))))) (q (q (q (q (w 0x9bc046848305f6 0x1f0449542fb88fa 0x23422884530916 0x2321abc2fb0906) (w 0xd5c17d84830eca 0x1044325426f84de 0x9be137847c85f7 0x237444c800b0152)) (q (w 0x1f9a1abc47b04de 0x1f62229c2e10756 0xfdc320435786ae 0x5340aa861688fb) (w 0x4dc138835c8907 0xd5c247827184de 0xf9c39846f9811a 0xd5c37c808d0802))) (q (q (w 0x1ce63c5800a8df3 0xb8c07c87a50015 0x1f0c2bd835d0652 0x1be436c87d5011a) (w 0x1f623b5c26f06ae 0x71402446f98df2 0x9c613886f88f17 0x234247830f0e61)) (q (w 0x9c437c876b05be 0x1be644d855684e3 0x1dae138848d0119 0x11ec1c281550c59) (w 0x1ae43258271011a 0x1b64137809905aa 0x6bc43a447b8faa 0x120e241864a8f83)))) (q (q (q (w 0xe1431681550c95 0x1ae41ab8271011a 0x3e441f42d585aa 0x9bc2bd82710212) (w 0x1dac23d82d5011a 0x53432b408d86ae 0x96c34440f98c7a 0x9c61a0833084df)) (q (w 0xb560a3813d0c2d 0xcc604680e10849 0x1bb435c81590c95 0x191c49a867686af) (w 0x1542f4447b82ae 0x23433d86930dea 0xff61fe86c48af7 0x1aca15bc2b70dd9))) (q (q (w 0xadc33d46178296 0x185e30b86748ed7 0x1f1e325814d0cc5 0x1f56322814d0cb9) (w 0x1f6633a813d0cb9 0x196431f81390ce1 0x196609e86628273 0x4e609c87db8cf6)) (q (w 0x249a31bc1430c6d 0x119a34bc08d0d2e 0x192a3f3c2dd05be 0x1fde0ac8611107e) (w 0x15343fcc09906ad 0x20563088894900f 0x752403c54f100d 0x160e046816d0b06)))))) (q (q (q (q (q (w 0x1daa30bc6170dbd 0x201e2a7854d100e 0x1a5e34b829f0d71 0xa7c43583071049) (w 0x198c35c86ff0e06 0x1a5c2d0876d01ae 0x23421e85750fda 0x209206bc6e3100e)) (q (w 0x1bb437f870306ce 0x175436486b9053e 0x1fb439d85a10eda 0x35c21e808d0aea) (w 0xcc433d40d7900e 0x35e2a880d68d2f 0xdac49b80990c95 0x175437686ff0e06))) (q (q (w 0x69a416c08d0e76 0x1604144813500aa 0xa841d185ad00da 0x13341fc83230642) (w 0xd9c07087fd0662 0x1bfc381867b0b72 0x1754364882d0dda 0x1cec2b9856b0b8e)) (q (w 0x136c1ec85750fda 0x201c21e80d7011a 0xa862a480d78dc6 0x1ae405187f70dd9) (w 0x152c150846b0ed6 0x18da06bc70501ae 0xaac37642a1827a 0x19340a2867c86cf)))) (q (q (q (w 0x51c31143a38b72 0x35a1fcc6af0ce6 0x56432044cd8a86 0x15062a080d68b03) (w 0x1bb231bc4cd0ff1 0x18dc26682b38566 0x221c03c84f68fef 0x20fe1cb809f105b)) (q (w 0x1b741cb86130d2d 0x2342318465087a 0x1a5c41f81d688c7 0xa043f685c70dda) (w 0x10f42318497011a 0x1fdc31b84cd01ae 0x118e26686370c2e 0xb4a266c20103c1))) (q (q (w 0x1d44479461383d2 0x151423142298452 0x1184376446381ae 0x1aba31bc0d70fee) (w 0x26242dc85818b02 0x118c21e83ed0e36 0x35c3fb84650a82 0x35e06b85450c6e)) (q (w 0x118e3f582230fe9 0x28c054876f0015 0x18e40a6865488cb 0x1a9435c82a108ca) (w 0x1f6c35c42a181ae 0xa86150809908cb 0x198a2a0c0d70d49 0x154415046378ec6))))) (q (q (q (q (w 0x87c460446b88d6 0x1d8e03c85e68d2f 0xa523fac81b10b1 0x1e6a34bc2970d2e) (w 0xd448947f78e92 0x185a41fc921103e 0x246c36e48418a9a 0x2092426c45d08be)) (q (w 0x1db42cf84250e32 0x1bfc3f687210b8e 0xc1c38287030d72 0xe5c21e84ed10d6) (w 0x219c40d4719811a 0xbdc188888302ea 0x1b7438c848b10d6 0x1b7622f845d0916))) (q (q (w 0xc4238cc7191099 0x21ac17b8891002e 0x20fa188c7190dba 0xc4405687eb0a76) (w 0x244c3fa43118e32 0xc442a946dd9036 0x35c23588070d4a 0x9f400f80ce8623)) (q (w 0x1c66376815b03ae 0x1b7409182b502ce 0x21dc2a488310e46 0x149c25f85ce8fd7) (w 0xbfc3a381170352 0x13b436e82950526 0x2494005411789d2 0x59c0d785b7097e)))) (q (q (q (w 0x47415882b50532 0x45e1d984ed022e 0x1d1a274c6a50fd6 0x3a401d45b785fe) (w 0xa2c08e803a8b9f 0x89c2db86dd0016 0x1484292834709e6 0x1a9408b84e90806)) (q (w 0xbfc0bf84b0822f 0xad41c9816689d3 0x45c28484e90dba 0xc4413880d70d4a) (w 0x3c43a4411788d6 0x8621c9c293052e 0x265a10cc1ad0e92 0xc4275852904fa))) (q (q (w 0xa440d980f10eea 0xe4c10c883102ce 0x1a941f584a30e46 0xc4406b846b022e) (w 0xa462c086c48433 0xe4e00580f1132d 0xe4e1c980ed10f9 0x128e046897106a5)) (q (w 0x128e251858503a1 0xd1c20788310725 0x1840ad43938806 0xe4c274c0a90026) (w 0x8642018413068e 0x11ac18885490d4a 0x1d7c14a421981ae 0x119c1a2834709d2))))))))) (q (q (q (q (q (q (q (q (w 0x1a9410c83c909da 0x35c23583110a92 0x1d8c004879a8433 0x75c37643938bce) (w 0x13a609b87188807 0x75c275c0a312a5 0x474274840f0dda 0xad415881670246)) (q (w 0x11ac2a486a50432 0x12ba091c31101ae 0x12fc09182ff02f2 0x86415882b502ce) (w 0x11ac18880d70d4a 0x64c031815a8247 0x59c25f84a9031e 0xa5414b8749035a))) (q (q (w 0x21dc28485490ebe 0x220c25840638d4a 0x18e031800505fe 0xad409b894502b5) (w 0xd1c1a28063023a 0x1fda031c5490d4a 0x244cb41798ebe 0x103c28481790ebe)) (q (w 0x19dc0a18646831f 0xa4405483a30d6a 0xd1c2a4843d031e 0x100a0c7c40f07da) (w 0x63c08e840f026e 0x11b423386a500c6 0xc442a481170246 0x1b8c403846b01ae)))) (q (q (q (w 0x12bc0ca84c280c7 0xabc36e82ff02fe 0x13c25141178d4a 0xb9438381e5040a) (w 0x6941c983eb04f2 0x48e34282af052e 0xf3c20d80c3024d 0x13b436486ed0246)) (q (w 0x1c1a091c2af052a 0x21f44cb827912fe 0x87c0bc82970062 0x48c157875f052a) (w 0x1d7c0bc82970062 0x59c157883f10ee 0x87c0bc8297035a 0x1a94157875f052a))) (q (q (w 0x201c2a887e7022e 0x45e235806301ae 0x274009806102ad 0x1bb43f387cb068a) (w 0xf3c04e841a8247 0x1f9c08d812302af 0x55e0ab87228247 0x48c14a84ed0e55)) (q (w 0x55c06b86a5055e 0x1a9443b87e705fe 0x201c031846b0aa2 0x18c2a5811701ae) (w 0xa9c15285fc80c7 0x1094412852f10d2 0x17d425a825d060e 0x171c3b6859f0bca))))) (q (q (q (q (w 0x1bd434986ff10d6 0x1fb439087050e06 0x1b5c43b867b0d72 0x1a9421e86dd001a) (w 0x125c23687ff072e 0x35c235880700c6 0x140437f4117811a 0x62c29b85350e06)) (q (w 0x21ac0b3876d060e 0xac415a87ed0e0a 0x48e046843d0536 0x55e35c83fb0af5) (w 0x45c23186850d92 0x11b4352812310ee 0x35c4038063092e 0x154a08bc55108d6))) (q (q (w 0x1c1a091c117100e 0x87c3b8899704f2 0x109406882950d2e 0x23415787ed0b8e) (w 0x24b4127868a82f3 0x1bd42c18692831f 0x694105818f00aa 0x10940688297052a)) (q (w 0x1fb430685c70aca 0x5e4231867b0d0a 0xd1c09182af10ee 0x10f4352811708ce) (w 0xecc1cb846b01ae 0x18c24b846d0ffe 0x152408bc6e3011a 0x1e440d785ce8247)))) (q (q (q (w 0xd1c138876b0152 0x48c24b846d08ce 0x11ac03180d70d4a 0x1a143fc815682f3) (w 0x18c09186c902f2 0x4742ac4157900e 0x47611180ad107e 0x20d40c2806902b5)) (q (w 0x47449c80ad105e 0x55c0558497044a 0xd1406b846b0d4a 0x11b40918467068e) (w 0x45c2a58063092e 0x18ac0a3867880c7 0xf241e787f281af 0x47602781d0822f))) (q (q (w 0x48e37b816d0d29 0x19fa0abc1530dd9 0xd9a0bcc6f10296 0xa84230854110ee) (w 0x1f820c2c6b900c6 0x15140c2418f811a 0xd4490406380c6 0x45c1814185903e)) (q (w 0x1b3a0ebc0630fe6 0x246c41442199192 0x2341ee422590d6 0x4d604681348523) (w 0x1092150c08d084d 0x23421142a7811a 0xc0e046848885ff 0xf8a188c08d07c1)))))) (q (q (q (q (q (w 0x2341ef4347811a 0xe4e046842886cf 0xd4a1a8c08d06a1 0x2341a74353811a) (w 0xd560468354869f 0x168a1d1c08d0fbd 0x23430543b3811a 0xf7e046872087bb)) (q (w 0xb2a1f0c08d0e49 0x2342ba42cb811a 0xfee046860c87c7 0x1cea207c08d0fd9) (w 0x23429e441b811a 0xc9e04683268847 0x176a144c08d0511 0x2342824425811a))) (q (q (w 0x10a604685bc884f 0x1cb222cc08d08b1 0x2343014461811a 0x119e046860688c7) (w 0x249a235c08d0b2d 0x2343f7446d811a 0x128e04685e88913 0x25ba274c08d10b5)) (q (w 0x2343c344ed811a 0x141604686048a03 0x42a284c08d0bd5 0x234073410b811a) (w 0x1486046864e81cf 0x75a046c08d0e69 0x170418841d78f86 0x14d61cb83468a5f)))) (q (q (q (w 0x1b4a23cc4790db1 0x11e623c86e108fe 0x89223fc03d0251 0x1541a9422588aa) (w 0x1400480b08a6f 0x4a420980ce8163 0x4d42b983e28a7b 0x168430088248a83)) (q (w 0x156614f83e307be 0x11409480cd00d1 0x1aca066c48f0822 0x1dc14c457590ae) (w 0x50431f42218442 0x40443c457b8c42 0x5f443088168b03 0x1ebc0b34583905e))) (q (q (w 0x12c22c2c1af0f5a 0xe740c7459782fa 0x16de1b1834e8b47 0x175a2dec39d0725) (w 0xa1a2e7c1b30072 0x9ba0dcc1bd0372 0x84c12741bd8c76 0xa1e026862c84df)) (q (w 0x1a7a2e7c5cf0361 0xd1a2ebc6a9058a 0x1445745db873a 0x17a6105824a8bcf) (w 0xd1a2b3c5670845 0x139420745eb8b82 0x4d22fec39d09cb 0xd341a3460380aa))))) (q (q (q (q (w 0x1ef21a6c393026a 0x2384342445f88be 0x181e04488e28c0b 0x77a305c2af052d) (w 0x78a0d4c1a903e6 0x16d420d460d82fe 0xa542f182928c77 0x10b403f83b68bc7)) (q (w 0x161c343464f8792 0xda41b285ac8d0f 0x1aa601c83608d17 0xbac297c52f0835) (w 0x160e0d785828da7 0x336066895b00cd 0x694353829f08d5 0x25b40058875058e))) (q (q (w 0xbcc37282f512c6 0x10f443584550042 0x21c22f8411091e 0x3340fd81f502ce) (w 0x150c1af831f0e16 0x193433283850a62 0x51c0a1813d0c5e 0x3843ca86a6819b)) (q (w 0x115401086e511e6 0x117c208848f10d6 0x4f40668665010e 0xe1433e86bb02ce) (w 0x156437340cd826e 0x175c16286b30dd2 0x1e5411f84b90e02 0x23cc4b6800b0db2)))) (q (q (q (w 0xc1c01082f505e2 0x123c21e886b08aa 0x59c043845f0822 0x14c418f85430a92) (w 0xb161c2835f05ca 0x84197804900c1 0xb0a024c34108de 0x223c05c42c38532)) (q (w 0x95600482c304aa 0x1a92161c7d90d65 0xbfc2e585a11286 0x1b6438082c3073a) (w 0x9ac11b888f09e6 0x78c12a82590f2a 0x18400a83350072 0xf4c1ea816711de))) (q (q (w 0x1243e1884b05c6 0xc7c2a1843d0682 0x4dc1c2835f0a62 0x2592024c0cd058a) (w 0x12424784110686 0x198a024c3850a62 0x1ae2066c705088e 0x123a12ac663027a)) (q (w 0x97434c426b8822 0x1a4c3d8824d0d56 0xc442e185910ad6 0x1fc0b484f30e02) (w 0xac400580910f52 0x5414d82390486 0x1b640228061025e 0xfb424584090822))))))) (q (q (q (q (q (q (w 0x1f3c068835f05ca 0x5604383850a92 0x46c03fc5cd10d5 0x11940b38015091e) (w 0xe1402487cf0f72 0x7d40f281ff0402 0x1544104401583f6 0x1c409b40498a9a)) (q (w 0xd0c208848f019e 0x58c0cb819900c2 0x12600a83850092 0x74422873f0015) (w 0xe1402481c500c2 0x19ec1f6859c8093 0xe1436c835f05ca 0x1a1c1f140718812))) (q (q (w 0x1c602480708237 0x195432e87fd0cad 0x1c4459848e838b 0x3541504071870a) (w 0x103c2e381c50586 0x25140e181050cf6 0x123c4358551087a 0x18420880210a9a)) (q (w 0x1c401c80330656 0xc7c00a83850092 0x1f0c3c585cc802b 0xcbc208848f08aa) (w 0x14c41c280150652 0x1af409e8668802b 0x1b9407086a68093 0x4162a5810a80e3)))) (q (q (q (w 0xa22085c7f107c5 0xf041d241c58426 0x1dda104c311068e 0x8e600481010102) (w 0x1a12144c0771079 0x26c4ae42c383c6 0xbd602a8354858b 0xc1e0f281e911f1)) (q (w 0x85c0b888e703b5 0x476156811c82e3 0x176a10bc39d0dc5 0x15d4358432985d6) (w 0xe9645e86ca8687 0xacc0ad80f108fd 0x111e27e86ec8783 0xdb61b689090ddd))) (q (q (w 0xd4a0fac1f50d09 0xfcc188446b86de 0x15d6002868287e7 0x1a0a2e1c1ff0f89) (w 0x1a122e3c0350efe 0x1ccc1b045cb82fa 0xdee1bd835e8baf 0xa622edc54701cd)) (q (w 0x1bb232ac6670f9e 0x130a2edc54d0bb6 0x1d0c25787e50a4e 0x10c429c881e8ccb) (w 0x125c3ee84f11272 0x248c0028223066a 0xd7c2eb83610cca 0x644918223002e))))) (q (q (q (q (w 0x9fc3cc85e28ccb 0x24e4291850b0a72 0x142213fc22309e2 0x12cc29386cf07ee) (w 0x96413f8497095e 0x2b432081050d82 0x12ce49180190136 0x146c0d281cf0bf5)) (q (w 0x14e43678921096a 0x13c449c84f90a46 0x60434286c7092e 0x1abc259816902f6) (w 0x248c12c86650d96 0x6062ed8223020a 0x73e11081c10511 0x2c2259c2890015))) (q (q (w 0x9fc24b85f9026e 0xa340e080391196 0x9fe0c2895f105e 0xb5633d82d50d71) (w 0x3ec159850b870a 0x9fc14c852381e2 0x195213fc2230caa 0x1f72291c2230a46)) (q (w 0xd843cf849707d2 0x129424c81668a4f 0xe41b0852702ee 0x9fc29187d70382) (w 0x160c0d94185830a 0x61400581cf0442 0x94c3cc81b28383 0x8840e782430382)))) (q (q (q (w 0x614259800b0972 0x60608281810d92 0x1a120c2c3f10e39 0x2264005417b82f6) (w 0xb620e0c08f012a 0x1bb20e7c20504f2 0x1df43ae4221827e 0x94e00485808487)) (q (w 0x161208bc2df022d 0x142e3427f81f6 0x12961f8899c8933 0x12ba259c53b09e5) (w 0x66c39444b9833e 0x148e17e874711be 0xd42293c5990cd9 0x21c46b453b9056))) (q (q (w 0x160e18f85b68b03 0x18da2c2c39d0f4d 0x9443504599873a 0x263c34e864684a3) (w 0x41c017812e8b6f 0x71c0954107821a 0x18f413286aa821b 0x171e15c86dc838f)) (q (w 0x19cc36180e10d35 0x1a943c086b88bb7 0x19cc0a486228bc7 0x1bc4389885e8bf7) (w 0x5e435e46238dde 0x191e293867e8c83 0x1a5435d825d0e11 0x19961e885108cab)))))) (q (q (q (q (q (w 0x19c433e81f10c31 0x1a0e49f86768ce7 0x4aa21fc43f0da1 0x10fc3614107820e) (w 0xa461758290887f 0x1a1e21c88a70875 0x113a1bdc2f106f5 0x143c6433d867a)) (q (w 0x35449986568d2b 0x4aa06ac92f0d3e 0x50c35c469d80ee 0x11e631d84788d63) (w 0x1c6635981470c4d 0x1b32390c1950d09 0x17f636086c30bfa 0x5de0bb84b9105d))) (q (q (w 0x139225cc2ed0411 0x13961ce85a3101e 0x1852360c7bf00c5 0x18840ad81430822) (w 0x53432f46cd8c32 0x21d400d86948cbf 0x16d41aa401b83c6 0x18bc0a3867c86ab)) (q (w 0xdfc24746958d76 0x13ec2394415882a 0x129c292885088e7 0xeb422b80ee8a4b) (w 0x22c120812c875b 0x1ae2045c009007a 0x29c2014241820a 0x159c26a4723820a)))) (q (q (q (w 0x90405387148acf 0x1c8e04d87228e4b 0x1c9639287a5070a 0x139c271839d1161) (w 0x18cc2c2863489c7 0x643c644e78c4e 0x19d638c86748b0b 0x19fa38cc8570dcd)) (q (w 0x106a328c6510286 0x5403347298b82 0x1c4a399c3850e5b 0x7a42b3808d09fa) (w 0x52c377456782f2 0x25522b3c5670cfa 0x88e11187dd00f6 0x4e239ac0050f81))) (q (q (w 0x1cb2048c1050122 0xd72396c385003a 0x2c00a80650066 0xacc1c280910e5a) (w 0x24608282d50272 0x1eca39dc8e50d09 0x253a3aec1e503d2 0x67c481476382fe)) (q (w 0x133c299419f8952 0x145c0c644a985a6 0x12ca0c6c26104c6 0x6bc43644b39092) (w 0xd7a13fc8ed04fe 0x133e17c883709b2 0x177427f849308b1 0x1166191855f0fc6))))) (q (q (q (q (w 0x13aa249c4f50e01 0x3d440044d98152 0xd361cf834c89d7 0xe7e1b080390f19) (w 0x82227ac1c30321 0x13d414942098b76 0x76e0be81db085e 0x210a27ac3f70a5d)) (q (w 0xdea088c1130222 0xb4426a411385be 0x1143f4437b8a36 0x1c0227fc37d0bae) (w 0x52437845179116 0x1b9a297c67f0c66 0xd1c1ce864507ee 0x13dc38043f78622))) (q (q (w 0x21f429c85a489ef 0x89c03e84f10796 0x14bc2a886bc8a73 0x14be319867f028e) (w 0xda426a82d10a11 0xda61ef85e5096e 0x98413184c70a29 0x98e2d6856305a6)) (q (w 0x1ada000c0010971 0x19ba25cc62b028e 0x157e33886810e9a 0x58c479831911e1) (w 0x18640a186148633 0x5540a386388b5b 0x243437f45ad8b5a 0x38414f82848c2b)))) (q (q (q (w 0x109c19c84628c33 0x14c2b085b3064e 0x16d41a783530056 0x1314231402b8836) (w 0xc8c1c94327888a 0x36c1a6433981be 0xd3e4048350869b 0x10d619784570869)) (q (w 0x71410981cd0215 0x7161d787008217 0x1c020e6c21f0e01 0x13c4380421f8a1a) (w 0x118e2778700875f 0x143a277c4f30e01 0x1d2438044f189b6 0x8ae26d822a89e7))) (q (q (w 0x1c021ddc4db0775 0xeac38043a98752 0xee626d83b88757 0x1c021dec4db0779) (w 0x136c11743b5876a 0x141e2838700845f 0x1c02113c2270e01 0x136c3da450d8f7e)) (q (w 0x16ce3ff87008a1f 0x1c0231cc4db1021 0x136c41443cb8796 0x155e2ab87008e93) (w 0x105a3bbc8210e01 0x213c380441789b6 0x8ee11d87008efb 0x234a3c0c4db112d)))))))) (q (q (q (q (q (q (q (w 0x136c318478789b6 0x1e2e49187008c63 0x1c023c8c9210e01 0x2314380479f905e) (w 0x11b623687008f5b 0x1c023d7c9550e01 0x136c41c44898912 0x148626d85208f63)) (q (w 0x1c0236bc6d70e01 0x18c380407d80fa 0x1b7636e870080c7 0x1c023d9c82d0e01) (w 0x1a5c380445388a6 0x1be637c87008d2f 0x17ca10cc4db0431 0x136c25645f389b6))) (q (q (w 0x1ed63eb8700895b 0x11d22e7c4db0b9d 0x136c41d447589b6 0x6060c087008f73) (w 0x1a1a3dec4db1031 0x5dc380468789b6 0x171e2e3870082ef 0x17f2360c6c10e01)) (q (w 0x12cc38045fd89b6 0x88e11187008967 0x1c02112c4db0449 0x187431044db8a72) (w 0x1e5c054827e8a73 0xfc4373427f8f26 0x84c349461d8dbe 0x1e5e13486628e03)))) (q (q (q (w 0x105a3dfc0530269 0x14ca20bc433078e 0xcf627d8843067a 0xb02394c72910ad) (w 0x16413541c38386 0x194010886b008a 0x5600a8733070a 0x1a82010c14d0c95)) (q (w 0x16634c865702a6 0x1a12025c04b0945 0xdc418141f783ee 0x1d5c00e80ce84d7) (w 0x1444d889086e3 0xc3e187831a8caf 0x197a18dc10b0a81 0x23fc35a415982b2))) (q (q (w 0x19da0acc64b02b2 0x4fc36f465f931e 0x1e428b465d8cba 0x15b423945178476) (w 0x9be137869288e7 0x15b61f185a105a5 0x72e3a681cb0a81 0x123a1c8c4550721)) (q (w 0x7ac025473386c6 0x44c39b81fc8097 0x7ae1c1835a8227 0x27c08285ad0af5) (w 0xe1420141fd8cf6 0x7f404f810506be 0x1f941d582e283fb 0x12c43d285d7116a))))) (q (q (q (q (w 0x100c3a585ac8963 0x41403d82411016 0xcc01b81288af7 0x11943e0c3610e6f) (w 0x231c1db83cd020a 0x1ec0fe857b0e82 0x15ee2f5841a83fb 0x1192216c42d1151)) (q (w 0x10b421c85eb81e6 0x123a216c32f020a 0x41415b4741870a 0x1f160a586ba8f87) (w 0x231c43987410f85 0x18b40a382408f97 0x1ec33d842d0f96 0x6400581fd07d2))) (q (q (w 0xb520fec07b03fa 0x10c42a883cd008e 0x175c3b283850212 0x6400287a506c2) (w 0x11e0fe807b0172 0x1e9402385470729 0x7f405c80190bae 0x10b603d83b905be)) (q (w 0x1e620cac1950981 0x65429487a904ee 0x5941154195800a 0x5963de879b0366) (w 0x14a413b810d0565 0x9f406741b38a96 0x6540b281b30982 0xf3421683870a7e)))) (q (q (q (w 0x141dc850f05be 0x1e940238013002e 0x102c1b0842b0862 0x2e400c85d70166) (w 0x56a0cac1fd00f6 0x6541d583830a96 0x1ec05c87a5008e 0x18a4387419583fa)) (q (w 0x9de0a486ec8367 0x11c33d840b8c5a 0xdc40d481648857 0x164c3204165800a) (w 0x964494861b02ca 0xd9c34686d9019e 0x106c1f185c10b22 0xe0c1e383cd0756))) (q (q (w 0x1b641cb81950856 0x1e9402380130166 0x2e400c83610862 0x5c25881fd00f6) (w 0x7f403d80b90032 0x2e400c85e6808f 0x11c1db82e103fa 0x2ce393804780f6)) (q (w 0x1bba025c04b0c59 0x1baa0b2c62f0292 0x1a4a0cac62b0292 0x6a60b281950096) (w 0x1ec005809d08f5 0x2ce02380b3065e 0xfa4059838306bd 0x77a059c047074e)))))) (q (q (q (q (q (w 0x22d444e84cf073e 0x6241cf88748857 0x22740c4442b8856 0xacc0ff81de8313) (w 0xe401b847f0312 0xd7c215878906c2 0x22d40fe8883002e 0xfa431c83c9079a)) (q (w 0x5e059804707ca 0x23420c4c39f03c5 0x197409a82a70216 0x172434987c101aa) (w 0x624342841b0ad2 0xf241e6867b072e 0x2cc1f283e90c72 0x5e0fe8047002e))) (q (q (w 0xfa431c82e1115d 0x5c085c04707ca 0x2cc08540178166 0x197431b88f68217) (w 0x17241e085450f82 0xf2400b810b0836 0xf941cb8639079a 0x19ec02380b307d2)) (q (w 0xf42e6884a802f 0x1dc2085c38303d6 0xe7c39b81df010e 0xe0c205418986c2) (w 0x11c00b83a90cf6 0x6540258164854f 0x56c09d81890d0a 0xcc2e682e28097)))) (q (q (q (w 0x12c0b2c1eb0656 0x19ec05982a70702 0xfa400b83a90226 0x1ec00280af008e) (w 0x11a2025c1fd0d26 0x42e0f5810b0656 0x9dc30f83310c4d 0x10f4085841b0b92)) (q (w 0x19ec05983970096 0x11c1f480170752 0x1ec0fe8005015e 0x3c4354860a8097) (w 0x592085c15b0276 0x42c02541138706 0x1ec00280af0226 0x5c1d483e903fa))) (q (q (w 0xfa43c64017808e 0x5e02380170166 0xfa43c6877306bd 0xb52025c017008e) (w 0x42424683cd0f82 0xfa42a8835f070a 0x5e0258017008e 0x22ba023c5850015)) (q (w 0xeac00b8379108e 0xb942bd404b8212 0x1b641cb804b0167 0xef2025c1090752) (w 0x1ec09b80a901fe 0x5c03d876f0016 0x55431e410b8096 0x96c494861f0d32))))) (q (q (q (q (w 0x2643d083bc8227 0xf8c2c88113012a 0x1a4c2a4801700f6 0xf242a8804b0216) (w 0x204a025c3850212 0x5c3d2810b8fa2 0x13d435e404b8096 0x29c08541138c7e)) (q (w 0x44a085c0170096 0x211c30882e50906 0x4142a486d90016 0x29c055810b070a) (w 0x5c03d804b012e 0x12c30881588097 0x12e00b8097020a 0x12e02587a3002d))) (q (q (w 0x4da085c1690585 0xd842eb83350862 0x44e00b88130032 0x12c45183e9108d) (w 0x211a025c0170226 0x1b6408983970166 0x5e00b804b0132 0x19b40b6826f0d49)) (q (w 0x15940d4804b8cf2 0xc64333411387f6 0x1dd414b87870456 0xabc00280f1015e) (w 0x175c47583948277 0x55600580190f4a 0x200c0aa813b0225 0xa0a089c815002e)))) (q (q (q (w 0x4b414d86a50e02 0x69401880390f56 0x1409d8875036a 0x44c3428815008e) (w 0x5c40183e30ad6 0x17c0c989a28227 0x1d5c01881ff03c2 0x44c3d941558356)) (q (w 0x1cd443a849702aa 0x5c00281051006 0x101439841138aa2 0x10d4089415587ce) (w 0x21d401c854f0e22 0x1408281551006 0x3cc21d4113802e 0x5c1f54165865e))) (q (q (w 0x4a425981268313 0x6ae24b87b28353 0x1a820d4c1050351 0x5b412782131306) (w 0xfec2b281950d26 0x12e1fd85650096 0x1b8435180e10635 0x1aaa0cac6790d22)) (q (w 0x84c2a586a70942 0x654349816d049e 0x4141fd85df0aca 0xa5c2c08126836b) (w 0x73c3c382d9007a 0x6d4157813b01e2 0x200c08982e50d0a 0x2e4057801702ca))))))) (q (q (q (q (q (q (w 0x4b2089c105000a 0xc423185b307a6 0xabc0788297092e 0x144411484ee8277) (w 0x49c1ea80bf010e 0x4ec0d54165825a 0x414401854b0a8a 0x6242a78113002e)) (q (w 0x44e08280050172 0x44a09dc4970925 0x1405780b902aa 0x20340834113820a) (w 0x18402f8345040a 0x3c40798041134a 0xafc15e84c882ab 0x1bb20d5c1070692))) (q (q (w 0x17540d5843d0606 0x6ae1b681bb0836 0x13c27685410cdd 0x6ae1f681aa836b) (w 0x3c407980370082 0xde38d840902aa 0x10342d784090355 0x49c15784770252)) (q (w 0x1a20aac71b0082 0xaf40b38155040a 0xdc093853d0576 0x324063871b0082) (w 0x1405780b90186 0xd4a01bc113020a 0x6d420d85db0b6a 0xfac17288f9009e)))) (q (q (q (w 0x6641b6869300d3 0xeec067801f0326 0x18c435875702ce 0xa6c15d82af057a) (w 0x10423b81270252 0x30e08282dd05c2 0x123c018804b12cd 0xfa41e484ad0252)) (q (w 0x17ea025c069020a 0x106c2da86ed06a6 0xb940ee8685009e 0x6a424783eb0062) (w 0x1a4c02580630752 0x2e4061838f05c6 0x2bc01b854b0226 0xd62025c105000a))) (q (q (w 0xdb402583a708ae 0x1c1c16c829b0aa2 0x6840c9819905c6 0xdc0618023003e) (w 0x2bc06280b90226 0x912011c105000a 0x155c117845b09e2 0x1f9a025c1050f02)) (q (w 0x1b0402585450aa2 0xb7c189885d0a96 0xf40958127004a 0x49c01f803102ce) (w 0x2e4062802310f6 0x44c0828005015e 0x1f4c3ab4023806e 0x140578023019e))))) (q (q (q (q (w 0x1a4a011c037020a 0x12e3a481950946 0x1a1445a86570235 0x8ec37c849680d3) (w 0xd04138860b00d2 0x1a14096804f0076 0x7cc01f81bf134a 0xfe16c81e5020a)) (q (w 0x112c019854b02c9 0x71428687ad0c16 0xcb403440c3820a 0x48421c40c7820a) (w 0x3240d8803a8193 0x30c11584eb018e 0x59c0fc81e50112 0x41406082d9010e))) (q (q (w 0x1044d0812c8187 0x31c02582e2818f 0x161c0e881a5052e 0x74a025c10507c6) (w 0x16d42c38353125a 0xb9417b841b07c6 0x6ec1b682e3063a 0x18c09685510082)) (q (w 0x1a1402780c30096 0x59c0e7819b03f2 0x2e416c81e5007e 0x2fc06080370226) (w 0x2bc0118089010e 0x1b1201fc105000a 0x106c2da83510bf6 0x13c0d8803b063e)))) (q (q (q (w 0xaf42a8836d0d0a 0x24c4335403b855e 0x5a4349824f092e 0x5d42a583fb0aca) (w 0x47c01d81f903c2 0x2bc43d8113010e 0x4144248023000a 0xee01f82af057e)) (q (w 0x47c01d820500bd 0x8c05f803f10f6 0x8e0828005015e 0x1a1402785410cf5) (w 0x64c0cc81d90077 0x4543ab80cf003e 0xd406882bd10f6 0xb640fc803a807f))) (q (q (w 0x1060688279039e 0x21c01287e7020d 0x59c2a8854511e6 0x140ef81f30eae) (w 0x9141e984f0804b 0x59c0838063045e 0x18410182d7017e 0xfc020802f00ca)) (q (w 0xdc01180f301e2 0x1405c80af0226 0x12e2a2854b020a 0x269402e88f302cd) (w 0x31444940bf85b2 0x104017804b017e 0x44c01b8023007e 0xbe0828005015e)))))) (q (q (q (q (q (w 0x10401780250075 0x3cc0788035007e 0x2bc01b802301a2 0x153c0898105000a) (w 0x13ec0d94023927a 0x49a012c51b0a3e 0x17a414a402f810e 0x92a01bc29b059a)) (q (w 0xd3c1a9403b8ae2 0x10600b8802807f 0x1442025c5df07f5 0x822057c163097e) (w 0x16b412040bf8ac2 0x9cc0cb819d00be 0xad43af878b02ce 0x3a43c881190562))) (q (q (w 0x30e0a1864a8183 0x115424740c78d72 0x44e2a886be8193 0x18fc31081410ce1) (w 0x22c22f41158b5a 0xbe42ce86d88237 0x44c379412185ca 0x44e34081450286)) (q (w 0x48e09186550499 0x1a120a0c42f0d09 0x12c24f415584fe 0x59617c88508097) (w 0x12ea0c9c63b0a6d 0x16d401f41958bc2 0x1c40e541978836 0x1c61ef859f0d4e)))) (q (q (q (w 0x2400380ed04d9 0x30606087b48337 0x3520cec1310b6d 0x67432f40d58262) (w 0x2460988090833b 0x68619780fd1119 0x4140d085eb1151 0x125c28b85748343)) (q (w 0x6a60d088a90206 0x1ae20d5c1a10d25 0x13b414e80d3133e 0x6ac35286630426) (w 0x3440d483e30ad6 0x19ec454810301e6 0x1da2069c8a901fa 0x1407e81a10bf2))) (q (q (w 0x1606988a9065e 0x92a069c1c5086d 0x3f612e851d09be 0x19f2081c6730abd) (w 0x52c33741a18f8a 0x52c35f41a98d32 0x9f44b541ab8d02 0x6d610584888363)) (q (w 0x4cc42b84870b45 0x23cc20480b88377 0xbac1aa841a837f 0x1acc0708698838b) (w 0x233c226822c8397 0x53c2a784d9090a 0x15144cd87671336 0x77e0b6824c83bb))))) (q (q (q (q (w 0x17e41f186610b22 0x2c2e188450d0a 0x19a4054825f0146 0x53c242819d02a2) (w 0x28e0ee81050d26 0x152c05184d91335 0x8dc27740a38c96 0x148c3424151847e)) (q (w 0x154405186ec833b 0xc6c4c085408147 0x28c049802283bb 0x2c00e88328047) (w 0x7ae2a88220803b 0x7ae0f580230cc5 0x8c0f587970ced 0x1f400540238aa2))) (q (q (w 0x28c04c802280fb 0x28e0d486a08047 0x10240d4c0230ed5 0x8c358867a83d7) (w 0x2a632580a903e7 0x78e0f088d903c5 0x1bca04ec09d0151 0x27400540a98356)) (q (w 0x1a1402780688357 0x27c35c818703ce 0xc340e182c1094e 0x21c1c7812d062e) (w 0xcfc01c803311c6 0x90c21c83a70e6e 0x8c204848f0a86 0x3cc06988b5013a)))) (q (q (q (w 0x6ac00284550a9a 0xf3412140338352 0x45401e81290116 0x11540d580f30066) (w 0x1192019c1a90046 0xce019804f8046 0x1a601180930271 0xec4034845501dd)) (q (w 0x1e4c019c1a90066 0x1ae2019c0331132 0x66401340698046 0x1ae2013c06100ca) (w 0x192c0118663029a 0x22e04c87930c22 0x1b2204cc64b03e6 0x19ba069c67b0326))) (q (q (w 0x34a077c4ed03ba 0x3bc1d483eb05ca 0x17411e81be81a7 0x2422489010582) (w 0x1174044847f0a86 0x34c342405d91c6 0x34404f869300ba 0x224083847f0536)) (q (w 0xcc04e802308ba 0x238c00483630116 0x119404c83890f92 0x13a004c08b0046) (w 0x150c382404f8116 0x192a04cc29f00bb 0x2c33781430126 0x26604c80d3813a)))))))))) (q (q (q (q (q (w 0x7a412489590d09 0x1c0a077c1e505a2 0x3bc169825d0a92 0x15ac04c8283034a) (w 0xf7c1f1859f0b22 0x26604580d30426 0x21403b821f0219 0xea4442800b09de)) (q (w 0x8c03188e30a86 0x240278033013a 0x21414d869c81a7 0x2c471886b09da) (w 0x26433886990396 0x1bfc1c580330046 0xe3404588050d26 0x2402780d3013a))) (q (q (w 0xf8a027c70d0013 0x150c32381030b42 0x153402780858a92 0x91c011808b0012) (w 0x18840268540809f 0xcc02786710396 0x8c045800907f2 0x1a4c38a8240809f)) (q (w 0x1dac0458009009e 0x1bba004c0230116 0x22c0d4404f8342 0xea4283813a8133) (w 0x34c276872e81a7 0x2a414f86190416 0x103c2ca80e10a7e 0x34e01184030082)))) (q (q (q (w 0x5a41ff83090941 0x6942b181d90b8a 0x119c27485090462 0xdec0f282cf05a2) (w 0x159c389868509aa 0x17d42ef80d30c82 0x3841ef83fb0bca 0x1a415586770dde)) (q (w 0x1c6c1df8041088e 0x2ec1be83870706 0x100c0ad80a30c2e 0x22c019802307b2) (w 0x1c3205dc00906c6 0x19ec05d8009070a 0x2601186b90116 0x21ac05dc2f10311))) (q (q (w 0xb5420480d3891e 0x3be011811502b6 0x123c05d886b08c9 0x3ce04580090046) (w 0x1daa081c14b0dd9 0x7ac011808b01e6 0x1f2406940f38116 0x3cc201813909fe)) (q (w 0x24045802301de 0x3be32886bc81a7 0x146413287830d6d 0x25e2079c4fb0746) (w 0xf7c2fa80f3017a 0x9a05ec54d09f6 0x9e20387c9008a 0x27405e8063091e))))) (w 0x150c32581130066 0x100c08a81390012 0x8c04580ef01a6 0x17b)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,103375628089504463476875271),(1,220453289410566),(2,14698537099),(4,14430118074),(10,1013423726149181585),(11,1728719),(13,8486484172436829233322),(14,53199119343642451127705738),(16,10201079837),(17,1761473),(18,7626810007714493832351594782195768),(19,557138609837172004076798484614),(21,309520071990888157644163637266),(23,6936791009569344266380),(25,14698602682),(27,11437823583496998199351),(29,767597786022758013658624090162),(31,826971452515142071626267508750),(32,127008090284239),(35,119860660158602),(36,1116998271174115359),(37,57181517660198),(39,1080987068757426288),(44,1008911882130784314),(46,1843324),(49,995415378846400626),(52,1761344),(56,4868318102953192130084776490360863),(62,1017898737199005810),(63,68010231751038515123724428),(64,116011027513491),(66,594279228018723348743978090526),(69,1761439),(70,544997684231667760),(72,113811735674911),(76,1835223),(78,1761415),(81,1008911882130800698),(84,1135030264285872252),(87,9298262523166928306345),(88,117658348617867),(89,13355376722),(91,12322934001327489499150),(93,118761685901513),(94,1117019165855006872),(95,846785444577864909881895632902),(96,842273747042017394),(97,10201079839),(99,12886147103),(100,1013430327178821789),(102,138548934844507),(105,14430101690),(106,981886983817388059),(107,1035914785378320449),(113,27202970889757340920266758),(114,87421711769734),(115,16644497505),(117,14698143901),(119,1116998271308595320),(124,837755302798958650),(126,931024605758256128664122433591),(129,15032918047),(130,1581239),(132,123709286916303),(133,11408883751),(136,14020088512500851777563),(137,138549069316121),(138,105563720712336),(139,1035949424760234190),(141,4564086918519543724504468423843979),(142,747788326878469900157426458666),(144,1040445326731444255),(145,6288161067935538923982846270300207),(154,157232243359758),(156,105563720745112),(160,1040432681274720302),(168,115461137539186),(170,118210050646062),(171,15032918045),(172,123158188490904),(173,123158188507280),(174,117657945710681),(175,12282224797),(178,74962256293718162717466831),(184,72844680538322124993282214),(185,788223404620783751),(187,8523287577596651708530),(188,1117015863494377537),(189,100616522227758),(192,102816619053134),(194,113643491678320666228826199),(198,517290344743233387603466977292448157933625),(199,50583642456090),(200,842274846889312426),(201,360331405596942367),(202,15053047625036465766440),(203,27506272508047993652527118),(205,1139513522344140947),(206,9150666051477992169518),(207,9150666051479267647654),(208,1080969474289303649),(209,100615985537158),(212,15034146974),(216,9187397375950341701768),(217,9298276029016866521177),(218,1032479775902142136430881038362),(220,1414190210337841178),(221,103367400765086945106976783),(222,1116998272919207993),(224,14698143897),(226,463918595677175822),(227,9150422813657874776121),(230,102816485367922),(231,869298093518168209),(235,69521536658088626178605256),(237,8523238035801391882410),(239,1396172513092231215),(241,101716906598566),(243,1080957378721488945),(245,119311441313945),(250,97318390079534),(251,132503030833198),(267,119854485659731),(268,9298276019114752237646),(269,1040455771018895529),(273,8338910223695779127410),(274,8523409193480435769459),(275,102816350888050),(278,72543149938081230081458264),(281,14698340511),(282,931043344219167655751412547668),(284,986401580642582675),(288,1499200),(296,1008911882130751546),(297,120410349199507),(298,12886179871),(305,4237642536536581450522740695042061408007585844),(307,9334894775043940892811),(308,10603995165),(309,12987016787981905887309),(323,79170139054095),(324,12617998483),(328,12618036865563303231567),(336,1558296054712582170),(340,37478951172067865624117276),(342,1080969473349263407),(345,123158188507292),(347,15033958431),(354,12282175626),(355,102816485187731),(357,37783396497502685851615297),(365,30830707804499984368852998),(371,225331384385924658206408327174),(375,102816149495854),(378,12322780866295170981919),(381,123709622419480),(383,1558296054712647754),(384,8523413693231168536710),(385,1585320401323098192),(386,8486484176286797348998),(387,91267048939569),(389,13577348635934797389872),(391,127008157278374),(392,188022394642502),(402,3099404326940615180298),(403,563013732679770189),(404,12618090917005437362255),(412,12765556771658379026443),(414,63140865400600210088290008187105935388),(417,103371201321342812893675584),(419,188022327492678),(422,856757880895007686586643243027),(424,1504246261309063182),(427,15033958552),(435,188022394642514),(436,4464621020979418177601),(440,65289115477105685801607303),(443,29017319088589939268976656),(445,931042135182645058132087799873),(456,1013430326775996573),(457,1558295504352788506),(464,12618090908207934595091),(466,8855365002462174257199),(469,120410819158130),(470,986405429805555859),(471,134155586650226),(473,3758546994),(474,120410684416114),(476,963886882650996851),(485,124259109585010),(494,66524144877593),(495,413),(496,66528238829624),(497,432),(505,1540284404713701401),(507,103372308143979643743690822),(508,927847086958968910),(509,420),(510,1008919579114848334),(513,123158188507288),(519,416),(520,123709622419609),(521,14832836817),(522,1013430876330598553),(523,8117553800061971415155),(525,428),(529,424),(530,940939013525403965817992208413),(531,1504253408134668358),(532,414381198463688733),(543,9298140911124588765262),(547,1035951072483721318),(549,1139531116342124698),(550,1135030266030686301),(551,29017651170518961222123548),(553,990912328840626290),(556,20771520163811004558456401839370944518),(559,8301958157414907936913),(560,544999334170386520),(562,12886196380),(563,32989308665882),(565,12322933991431280402446),(566,53801811172330366824841242),(567,1135028616763613340),(568,563013731606028348),(569,2535600816705977789725482202652727),(570,66196584758190690435940467),(572,8486484176278274039822),(574,7600743172038122463310),(575,8117274542246028517515),(576,954877484105040007),(588,7896138809287613046923),(590,13208413754460270772294),(592,13208413754460270542886),(594,106109382369367),(596,7708107968795989421022639869624376),(604,1035933477075992607),(606,1085494518957400233),(611,37783101318056363772248104),(614,132502896558225),(621,1117016964952383602),(625,916151799441142539984130727986),(626,56826413126651923451830359),(627,7505115550092362133623752429551632),(628,32989308600346),(630,517946946456313882),(631,134154512908402),(633,842271545871089778),(635,124258908258418),(638,1035933478015516769),(640,544997684231733304),(642,103371644061172647422779471),(644,66527433523256),(645,8301976199303758332060),(649,9150548933144977547322),(650,7708226811039945284971416212938800),(656,103371644007129452095668311),(658,1080990919330308294),(659,7084369466306188484638),(663,136350046224504),(664,123708951314577),(666,188030649032774),(668,9150449851753615007760),(669,100953423491586954449510414),(672,2080587790),(682,26297235985448724523532298),(684,37783396483980339681173563),(685,213308745809960),(686,34456525915544702910005266),(688,224851335921670),(689,1842034374364004401),(690,3449143),(691,5030631862445970881635064566259759),(692,3514655),(693,3547451),(694,35738154893360),(695,102816619585650),(696,9150593972441799458873),(697,3547423),(699,102815008776326),(700,3186983),(701,5839142982),(702,3186987),(703,3285347),(705,1504317188130594886),(706,119860660093063),(707,3547439),(709,3383607),(711,707150362641645626),(712,3547447),(714,3416379),(715,1040455772025577647),(716,104577839343829602439716895),(717,842267148361449518),(718,48384350666783),(720,3547457),(721,517964540790104090),(722,1135043461982617789),(723,1842040971433844776),(724,27506272503542194532073478),(725,1824024375511933004),(728,3481903),(730,3514703),(732,508960090381549647),(734,12765664862997775466522),(735,3449175),(736,3514711),(739,9334894770645156020338),(740,3514715),(741,127005875298350),(743,8080637770274096636019),(744,986394433816969373),(746,3514721),(749,8043708259925788049435),(751,3449191),(753,1135012671697158205),(758,1581152),(759,3449203),(761,7896161342679718150259),(763,3449209),(766,65894353303266140340469810),(767,120410483581133),(769,1288072927291629594),(770,96768365748270),(771,8301976171813350318225),(772,74962256293718160435380270),(773,869297543829495962),(774,127005338452103),(775,98967926202513),(777,11806425149670160793647),(778,136355549855849),(779,1008926176184615002),(780,94905288935630121780789279),(782,9150593986729276547159),(785,7626800101776549316084055187292256),(792,9297807598024261525520),(796,8043753311868605218931),(800,1117015865776390264),(801,1117015867252736089),(803,9150449851754554531870),(804,8486466127797655748697),(807,121510397894811),(810,9150666030035837517881),(812,10469515295),(813,127005875372078),(814,1008926173768138783),(818,1135043461982658740),(826,981890282487414874),(833,8265069173412978876431),(835,8080637785666051260531),(837,1837530776011939919),(842,1080969474289565808),(843,6936818041063652671602),(854,9298140900131283918875),(870,8006805767877649629200),(873,56630755123279),(874,103371422700298190545748056),(875,76171477238698530349047922),(877,123159664853081),(878,6936818041062914310258),(899,869297544769175709),(902,9664208927),(906,10604380225),(907,13651725588179337232434),(908,103372308143962051557654615),(910,13872496542763753201752),(911,8486484160886587252763),(912,15637749806),(913,15033884807),(914,13893034119),(916,63228026224727),(917,9150666051479267770566),(918,1013423725880680583),(920,119311240388806),(921,123709823844433),(922,1035930730847658123),(923,990903528989032587),(924,1040445877024604298),(925,11812266030),(926,13960339527),(927,1302675),(928,1013430876934627473),(929,1040440377856114857),(930,8117490741968861634714),(931,1044962120431952007),(933,123708951281809),(934,11806479192865622130736),(935,10603733017),(936,837771247731761298),(937,13872496542763753201720),(938,1918668573440794230794),(939,106115288629401),(940,102815948292142),(941,1139513522008596634),(942,93466072195121),(943,102814874558598),(944,716158662817759366),(945,9150666051479267565703),(949,15033958558),(950,3416445),(955,777500097263769101223275757627),(956,986402131471908998),(957,842273747645841542),(958,990912325082046578),(959,127005875364010),(962,113252852031503),(967,792727552393306248),(970,102816753819802),(971,10604478561),(973,842270998531358858),(974,136352327213111),(975,842274297670320242),(979,13651153631026661179442),(980,102266326794378),(983,8338910223695174844530),(984,8302021239149329752179),(986,842273747041992818),(987,87421443195014),(988,8117553798412234236019),(989,9298086821201158496334),(990,6899902032168378056819),(991,1288072926217846791),(993,15033884703),(995,10470228033),(996,123709622509772),(998,13872496542762007986201),(999,114363102093451),(1002,981870490875019329),(1005,10604478529),(1012,936858134101762188),(1021,1040455772629557383),(1024,869297544366366874),(1026,14429905034),(1038,118207768772742),(1041,96718677800186443045756969),(1043,13577366650333038239821),(1049,792728652710289544),(1056,1085487369849913434),(1060,851282596369686674),(1067,1540294300586934359),(1073,124806382346375),(1074,62476251402708055010567876863376916520),(1075,103916399558813),(1077,123709890822301),(1079,102816485294234),(1083,12550660253),(1087,990912328102273181),(1092,102266326794395),(1103,13872514559911175979064),(1104,1974336),(1110,1040450824827379878),(1114,1859699),(1116,1540279456911474719),(1119,7600923336362504347663),(1126,102815948431406),(1135,127005405601927),(1137,123709286916241),(1140,100615985447050),(1145,7969822201690302128264),(1146,9187397382547679944840),(1147,1135030261869674527),(1149,9298194954321929101383),(1150,2039872),(1166,842273747646120104),(1172,1396179110363332663),(1185,11807051219837286547504),(1186,72543223887199211166507148),(1187,1035914785915191361),(1189,11409891374),(1191,9150666051479267565734),(1193,87421711696006),(1195,123709756661965),(1199,103916131229862),(1202,977395478617530508),(1203,96768433111086),(1204,136343804387383),(1209,138553095626845),(1210,707145415577936006),(1213,931005871798895159290219675704),(1224,9150566947541339070491),(1234,869295894763380881)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573637,get4 s2573637 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573637 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x18b2079c97500c1 0x1a54042828708d6 0x24c04f80f307f2 0x106c17283130b6a) (w 0x75c08b846f0c72 0x1024247854d0a86 0x22c019809d0046 0x6a405e80d30012)) (q (w 0x102424740858116 0x2f404280630132 0x216004803301a6 0x8c049c5490ed5) (w 0x1192042c08b010a 0x8c2478063044a 0x104004808b0066 0x22c3b58033810a))) (q (q (w 0x80434240638046 0x22c0f58062810b 0x454013803280c7 0x2403184030272) (w 0x2604e80230116 0x1fa2013c09d1039 0x1ec1f5848f024a 0x240768079052a)) (q (w 0x9c09c81150352 0x12a428d40338046 0x167c2fa86b900c7 0x13e420783df0eda) (w 0xcc24688e307ae 0x1bc052807b037a 0x1bfc03c82950536 0x3bc2a6800901da)))) (q (q (q (w 0x4542a181130a92 0x9c32580230272 0x9941f040338352 0x1d427784fb07da) (w 0x117c03982c70cca 0x2407680330f92 0x150c089809d0016 0x4e42a480ef0c96)) (q (w 0x8c01381150352 0x123a013c0230d72 0x1fa019c47f0c0e 0x3c401e8033091a) (w 0x6a420480270012 0x14bc04680d68067 0x224094803103ce 0xe1408481150d2a))) (q (q (w 0x1524435848f06c6 0x8c02080bb08ca 0xc60d48069004e 0x1f2409c811b0229) (w 0xc420484010916 0xc601381a90046 0xc4078850b0f9d 0x9c0d480090046)) (q (w 0x1a12018c1a90a9a 0x1be0d281af023a 0x1ce29c81470c8d 0x161c105806f0531) (w 0x1a4c03983e30766 0x1a40138009013e 0x153401181150a92 0x2407880310352))))) (q (q (q (q (w 0x1d3c3254009804e 0x119403480090066 0x254a004c08b0046 0x198c011c095011e) (w 0x1ae43b5835702a6 0x7c02f4027890a 0xaf415d8167040a 0x25cc2394031804e)) (q (w 0xce21b84ef0dc6 0x19c18a82e3078e 0x1a4c00486d91092 0xabc352829b020a) (w 0x59c10282bf0e0a 0x17e01382bd0576 0x17c03c807b0065 0x33c0d887030cca))) (q (q (w 0x49408f8119008a 0x59c13c801f0062 0xaec15e86a50e0a 0x1b6414d82af057e) (w 0x9c08286930012 0x1bd445686c8803f 0x10f423082e30b72 0x91409584f907a2)) (q (w 0x1c03c80770306 0x81c37f81ff020a 0x1c0c47983ed010e 0x9d416c805711ea) (w 0x7c0e7804302ce 0x1b22018c045004e 0x10f41e785b90e62 0xd7c364403387da)))) (q (q (q (w 0xcc09580d10c06 0xc400580950cf6 0x15a42e0831105ca 0x1bfc479841b07da) (w 0x16c10380570d0a 0x9d404382d903fe 0x1b6401e804302ce 0x9c00f81cf0012)) (q (w 0xdc43b080b88063 0x2592019c9a5020a 0x49c09780330826 0x244d28167010e) (w 0xc4013801f039e 0x1d4449484ee8067 0x96434980f10d4a 0x17dc28e84f9003a))) (q (q (w 0xc0c2ec85d30b22 0x10f4327806506c6 0xc40828127025e 0x9ec38183f104b2) (w 0x59c10180090db2 0x7c0e7803304ea 0x32c419401d804e 0x9d40b38203003a)) (q (w 0x9c00f81cf0066 0x20c03b8126803b 0x7600f8031003a 0x192c0a2873f0cf5) (w 0x4c05a401f803a 0x25cc181836300c2 0x1b6c00f80eb0a8a 0x17540a2867b090a)))))) (q (q (q (q (q (w 0x41400e864b0836 0x1b22009c009004e 0xc0c2dc836306b6 0x15142a789730dfe) (w 0xb942ea84850db6 0x1b6420d85c107e6 0x9c07583350012 0x19ec009803d008a)) (q (w 0x4e00e864b028a 0xdd418180eb12e5 0x106c2ea854f0dfe 0x9c0a4867b0a8a) (w 0x1b6425280130c5a 0xc92009c0270012 0xf0c181826b06e6 0x63c21484710baa))) (q (q (w 0x110437f85b90836 0xa8c01481c10dc6 0x53c32585450e0a 0x4c33180270f2e) (w 0x34407d86a50a9e 0x4c0138797026e 0x53c32580950f6e 0x129400986630f2e)) (q (w 0x4e00486d9004e 0xd9a00ec7630d09 0x17dc2b285bf01fa 0x9e2df8719003f) (w 0x15ea018c5bf0686 0x153415b4033873a 0x11609888408087 0x15e098854d07f9)))) (q (q (q (w 0xb6a02dc5430e15 0x4d4184801107de 0x15cc301857b0e52 0x17241c9833707c6) (w 0x462d1839d0836 0x84c27682cd0765 0x187c00a863c80bf 0x1060b2804080c3)) (q (w 0xa7c27481a50efd 0x1962a180e10e0a 0xf4058895f005d 0x1ea43bf860f006a) (w 0xada017c17d03c2 0x1b2201ac6a500ca 0x15cc01a86850c06 0x1b8c35280e107c6))) (q (q (w 0x934038870a806b 0x164434986550a86 0xc1c4a1406587c6 0x1e74126854302d2) (w 0x1a4c15b86a500ca 0xd41f185910b42 0xfbc1bb40358086 0x54325404387ea)) (q (w 0x119415b870d00cb 0x1ae401a81430262 0xd9c1f78554806b 0x36421b83970af6) (w 0x15a430180d101ba 0x14ea033c41b0b82 0x180c03380d106ca 0x19e20d85b50ad2))))) (q (q (q (q (w 0x1a12034c21110c9 0x184c0b7406f8b2e 0x156c2dd85790002 0x15b40f681ef0ac6) (w 0x106c2e083df0b3e 0x2401787148003 0x19c364402f88ca 0x119422a80090db2)) (q (w 0x1c0c37f87850262 0x153401786850d4a 0x1ae415b80350262 0xbcc1d68418805f) (w 0x149420b84110ef2 0x1043dc87fb091e 0xe14316404188aa 0x2440a3804100cf))) (q (q (w 0xadc35c88b50a9a 0x1ce2020c02f006a 0x1422a877d00ce 0x1040488241028e) (w 0xbe15b8035005e 0x1db42cf85f500c5 0x16342c584fb053e 0x1c0c35289290e0a)) (q (w 0xbc34989690dfe 0x1ae415b85430a9a 0x18d414f80008083 0x2436c83f90d2a) (w 0x13bc05784c28003 0x22e41728397095e 0x3241f6830f0b3a 0x1a94106800111c6)))) (q (q (q (w 0x1594105824d02d2 0x106c1fd83b30b82 0x51c20e849b08a6 0x11542a6854312d2) (w 0x1a4c020813108ca 0xd415b80090db2 0x19c2474001805e 0xadc098846508aa)) (q (w 0xd601a8001028e 0x130c27781630cc9 0x48445c84af072e 0x82c1268169115a) (w 0xfec1d985c10aca 0x401a83ed0836 0x1042a6854312d2 0xbc00486d90d26))) (q (q (w 0x1bfa000c6b9056e 0x1baa017c61509aa 0x150c37540358a9a 0x106c2e083288083) (w 0x1bec19486e680cf 0x1a7c14f833c80e3 0xfd41f7871f0652 0x14142a186ad00e2)) (q (w 0x4f436c81310bb6 0x17041ef86010296 0x1b3a03ac0090836 0x1b6437d86e70652) (w 0x1e6004841b0b82 0x63203fc0010de9 0x2261fa808787de 0x13ec045c4610ea6))))))) (q (q (q (q (q (q (w 0x153437285430dd2 0x179436c807f00ce 0x241ef86010bea 0x236000810300f2) (w 0x12d4165882300d1 0x1eec36887a70886 0x150c1ce85a30d96 0x1a6c36186c700ae)) (q (w 0x1b6403a8079011a 0xf7c2fa859f0206 0x400483fb0bde 0x50c0a3806080d3) (w 0x1314021407581aa 0x13ec299846106f6 0x12d43568043853e 0x3842a686e50a86))) (q (q (w 0x1b6438f899100ea 0x1794081814b028e 0x41ef86010bea 0x1d6034834b0012) (w 0x16f41c2831f06b9 0x1b643738633011b 0x266004841b0b92 0x1b6425c808d0dc1)) (q (w 0x14c430f408d8012 0x18c425a837a813b 0xd741b183850d2a 0x51c09885430a9a) (w 0x2436c85bd063e 0x17241ef85f50bca 0x10c374409f8836 0x15343728543096a)))) (q (q (q (w 0x264046809f0d3e 0x1724034834b00ea 0x106c2f285f50c02 0x400486d907be) (w 0x10e081814b028e 0x16a2034c72d0015 0x14c02886d307ea 0x2436c8393038a)) (q (w 0x14c20f857a80a7 0xbac20d85c9088a 0x8d203ac0090db2 0xa841cc83210b56) (w 0x17241ef85f5031e 0x15fc2f885dd0836 0x16ac20f8290811b 0x1774046842700a6))) (q (q (w 0x106c2e485c10b6a 0x14e00486d905d6 0x4d42d4800f0941 0xc2a007c3f507b6) (w 0x1c74280852d05a2 0x1b641fa8368811b 0x140c03140998012 0x14b4269406384c2)) (q (w 0x12dc284851905a2 0x110c031826307ea 0x1864105846d088a 0x17d4300856b053e) (w 0x1bf437b859f0bca 0x153438f83df07c6 0x1a8c37d86e10082 0x52c00080090db2))))) (q (q (q (q (w 0xd1a04fc1030086 0x2be17581c50842 0x38405780610bb5 0x50c0a386d90266) (w 0x27c081813108ca 0x186004841b0b82 0x2be00486d30db1 0x23ec24e80530929)) (q (w 0x16c25a85430da2 0xfec2ef80090db2 0xa7c0da861880a7 0x1b2c353807500b7) (w 0x14c1f1856b081e 0x27c38180610a9a 0x2c600080430206 0x209c191800f015d))) (q (q (w 0xf7c2f280090db2 0xfec2ef84b50ad2 0x106c2e482a1031e 0x3c02d869a801f) (w 0x14c1f1856b081e 0x27c38180610a9a 0x2c400080430206 0xa7c0318262801f)) (q (w 0x1d4046869b07ea 0x1b6400784450886 0x18042fa85e50b3e 0x1842a6805307be) (w 0x1c0c05880430206 0x3e0008009013e 0x1672021c05d0205 0x2742ac82e907ea)))) (q (q (q (w 0x106c2e482a1063e 0x1344296837a80a7 0x110c04683f506ee 0x51c36c8053088a) (w 0xf7c2fa85e50296 0x1bfc25a834b0012 0x1842a6800f0086 0x3e04f81030e06)) (q (w 0x156422783c50119 0x17d42f28099104e 0x1b0a029c4b507be 0x150c3748053002a) (w 0x153433a86450dca 0x4f4007869f0dce 0x4c4232814b0286 0x2fa007c09f0206))) (q (q (w 0x1efc1a3805100da 0x16e2e08569026a 0x1b640688535086d 0x1a2c015405d8012) (w 0x1442b0839b09be 0x15a409a87bf068e 0x119c20d85c10742 0x1534175870900ba)) (q (w 0x124367829f08aa 0x107436c86fb0d56 0x2420d85c1001e 0xae02181030002) (w 0xbac02e805b08cd 0x1aac367802b053e 0x170420e86d90df6 0x115400080090836)))))) (q (q (q (q (q (w 0x3c081813d0cc6 0x21c230402b8086 0x1794353897b0132 0x1b641ef86010bea) (w 0x14c37f40498012 0x153420e814b0092 0x40078103027a 0x1fc015804309f6)) (q (w 0xfd41f784c68093 0x1d4c23082cb04c2 0x1b2c34d8823096a 0x1b6427d807f0092) (w 0x241ef85f50b3e 0xac02181030a9a 0x238c1f680c88093 0x10dc1cb83ab06ce))) (q (q (w 0x115400486d901a2 0x14540dc875480a7 0x180c028875d0e9a 0x106c2b485e5026a) (w 0x18c41183e30ad6 0xf7c2cf85f50c02 0x14c14f84e9034a 0x1a8c25c86c70dee)) (q (w 0x1534000841b0b82 0xac021813d0cc6 0xae081800f0092 0xe5c06485830865) (w 0x1154188834707da 0x16d400486d905d6 0xac364841b0b82 0x3c081813d0cc6)))) (q (q (q (w 0x1d042ff84108057 0x12e44a38043870a 0x4c409e866308aa 0x18d402186528093) (w 0x10e33184550a86 0x18cc3a087b10821 0x14e22a800901de 0xfb4208871d0c99)) (q (w 0x18b41c280c90bfe 0x17d4021805309f6 0x18ca021c66307be 0x1dda029c0ef00d2) (w 0xd8c1d5837b09f2 0x12d414f80c905c6 0x187c31a86cd082a 0x17d42f281150d2a))) (q (q (w 0x11541f1856b07be 0xe1417d80c880b7 0x1df44ab805300b6 0x1402480430a86) (w 0x198c22a854d0056 0x51c00081310206 0x60078143027a 0x1ae2007c0e70d69)) (q (w 0x4c37640018002 0x1b3a015c5510027 0x7fc342404388fa 0x14e0bf86848093) (w 0x1a1202dc7470d09 0x5d4342405d835e 0x1a60fd868480c3 0x1a12036c1c90101))))) (q (q (q (q (w 0x5cc342407590c6 0x2060e4894480ff 0x1a12043c1910d09 0x1a5c342408d8dba) (w 0x2760e4879a8133 0x17ca04fc8df0d09 0x7242e740af8392 0x2d60e482388163)) (q (w 0x1a1205cc60d0d09 0x5c434240bb8932 0x6e00d8684817b 0x1a1205fc7350d09) (w 0x171c34240cb83b6 0x34e4a78684819f 0x1a1206ac8890d09 0x133434240d783c6))) (q (q (w 0x37600486d881b3 0x2a070c6430459 0xe5c27740e78172 0x1f3410584f906ce) (w 0x17d436c815d07ba 0x192c20d85c107be 0x944011805881d7 0x42c12740238056)) (q (w 0xac01180a280b3 0x28e01586b88047 0xac077c0010cf5 0x3f6015876a81e7) (w 0x17e09b80d100bd 0xac07e80230d72 0x402f867a8047 0x3ba000c0a30056)))) (q (q (q (w 0x202fc02b0a92 0x635280230a92 0x4ac1e680830771 0x4a011c45b0896) (w 0x61431140838a86 0x17e02f801281df 0x69a081c5490025 0x34400584e90052)) (q (w 0x156c09b857d011e 0xa7c41181ed00c6 0x17d42cf87051286 0x17c04a83df0c02) (w 0x1c0c352802b12d2 0x407580830146 0x28c38189690012 0x600985490dfe))) (q (q (w 0x1a9401581e91285 0x404183df0b3e 0x28c4b486ff0146 0x6009854d0206) (w 0x3e2014c5a70329 0xdfc1af405f81ca 0x25c0ac408f8e56 0x1482072c0a70346)) (q (w 0x1412021c6c30086 0x10c17580710c92 0x71c28f404387ee 0x12d404b80ab0a26) (w 0x1c12038c6ab0d46 0x1c433187d5084a 0x16543b685430146 0xfec20785c90bee)))))))) (q (q (q (q (q (q (q (w 0x8cc0af80970836 0x4c07980010d26 0x2ae10587ae80e3 0x16542a185e3050a) (w 0x1c4051840f00be 0x34424b815f0466 0xac09b80970142 0x3cc05380130012)) (q (w 0x250a02fc0010d26 0x1c6381864b04ca 0x28609b85cb01a9 0x4349809701e5) (w 0xf7c2cf8070812f 0x28c0f480f90a86 0x68c00980a1012e 0x17c079802b014e))) (q (q (w 0x17e37f80010d26 0x17c038c54901f9 0x6842a486ee812f 0x1a4c01580e48143) (w 0x17c04b85490002 0x10ec03d86868003 0x25e2a6801280bf 0x28e14080018002)) (q (w 0x1c1430a879d113d 0xf7c2fa86930e06 0x3562e88000814f 0x2072c21d0001) (w 0xac400040eb839a 0x3e6279800081e7 0x207ec1010001 0x3fc00040f581ea)))) (q (q (q (w 0x3ee07d800081ff 0x2080c28f0001 0x3a400040f181e2 0x3de07b800081d3) (w 0x2083c2af0001 0xa4c00040ed81da 0x43614a80008217 0x2089c2b90001)) (q (w 0x28c10a41178532 0x46e2b780008233 0x208ec8cd0001 0x89c000405d80ba) (w 0x4861458000823f 0x2092c1ad0001 0xa340004127856a 0x4ae051858e8253))) (q (q (w 0x2096c5770001 0x1b4000412f85de 0x4c643b800080db 0x209ac7590001) (w 0x247400041398f2a 0x51e3cf80008277 0x2043c0870001 0x28c154414d858e)) (q (w 0x38e05180e2829f 0x20a9c75f0001 0x1c1c000415d90ce 0x58e133800082bf) (w 0x20b2c6d70001 0x264000408d811a 0x27604e80008133 0x2057c0af0001))))) (q (q (q (q (w 0x1ed4000416f90fe 0x5ce129800082e3 0x20bac60b0001 0x2d4000417d9002) (w 0x5fe1448000816b 0x20c0c1810001 0x1ef400040bd817a 0x28e051855c8307)) (q (w 0x20bbc1770001 0x2fc000418789ca 0x6261118000817f 0x20c6c4db0001) (w 0x21bc00040cb8196 0x33e0678000831f 0x20c8c59b0001 0x55400041958722))) (q (q (w 0xde01b800082ab 0x20ccc77b0001 0x66c00040c18182 0x63ad80008337) (w 0x63c09a894b02cd 0x3e41da84f6826b 0x1a430240f98322 0x33c0898099031f)) (q (w 0x2662a282b302b6 0xc12067c1750cc5 0x5d60aa80bf0b0a 0x68607d80f711d1) (w 0x29a0d1c12d026d 0x4c2a8854d0a86 0x4260848480834f 0x6a622883ab086d)))) (q (q (q (w 0x125c07c89570211 0x4c0d48005026a 0x4262d283ae81f3 0x42408541218242) (w 0x3e40c680468213 0x11e0d380bf092e 0x3b43d781010035 0x11c015846501ea)) (q (w 0x6e24b8009034e 0xcca023c0f508c9 0x4d402e81210e8a 0x6a422a816f0a86) (w 0xac23284970026 0x59a00dc1a70036 0x2fe08e8191031e 0x1ebc105879d0495))) (q (q (w 0x6c1f18591031a 0x125c34980090056 0x40402c401b834e 0xf8c2c887af0416) (w 0xac23280f501da 0x1a4c24b81a70036 0xca437a401b8012 0x6a02cc6e30d92)) (q (w 0x4b200dc0130a92 0x48600d80f9812a 0xf8c2c880ab0495 0x4b609b801a8157) (w 0x6f405541218242 0x10c24b80130aa2 0x3dc20d85c10d26 0x48409680ff02ea)))))) (q (q (q (q (q (w 0x40c00d81550db2 0x10e06685a28037 0x19ec04880170329 0xc1200bc01b0026) (w 0x4d4004872500ba 0x64200bc01b002e 0x592048c01702e6 0x20c048800708ea)) (q (w 0x2424b801b00ba 0x6a048c135002e 0x2940c840ab815a 0x372052c01b0156) (w 0x16620d85c100b2 0x2ae00d84970312 0x11e2056c4e70c49 0x2aa026c04d06de))) (q (q (w 0x2ae00b8091014a 0x1a603481f50275 0x4bc4b3817b0331 0x1b2402680ad00d2) (w 0x2433d81170416 0x5c41fd85ef0106 0x1bfc00b80910156 0x153400985490036)) (q (w 0x41402340178026 0xc12026c01b002e 0x16402e801b0e4a 0x1f2026c04d014a) (w 0x6c041804d02ca 0x13600b805d092e 0x2c03f809b0229 0x414079812702ce)))) (q (q (q (w 0x5c07880ed0036 0x19ec09e86630216 0x6c02681050d72 0x66400480ba80b3) (w 0x6c02c80170e4a 0x85c38b807880d3 0x82c03480dd008e 0x4141fd85ef00b2)) (q (w 0x5e04180170036 0x5c08d83cb0211 0x13424b801b0106 0x68409b80178206) (w 0x187200bc01b002e 0x170436c83110066 0x5f4331401b8836 0x34a023c6ed04d2))) (q (q (w 0x534026c16700c2 0x154408e86b90fb6 0x1660098017116a 0x12ac18b87210985) (w 0x64402982fd06be 0x16600b88b500b2 0x11e04c80470aa5 0x1ae40a180650e29)) (q (w 0x11c2a884650cf6 0x740c8404780b2 0x16645a8017003b 0x97412681690601) (w 0x22d400b86b90e06 0x1a4c00483e30b22 0x11c02c80070056 0x1c1403180a2800f))))) (q (q (q (q (w 0x18b405f824b00d6 0x9742b681ed03e2 0x1a4c14d86b90e06 0x17d41f185910b42) (w 0x62c00083df0c02 0x43423280f302ce 0x1c01586ff023a 0xec3474001822e)) (q (w 0xee2a18570800f 0x5c02c80e50099 0x11e00088b5023a 0x1a4c35c80730765) (w 0x11c075811f017e 0x4d4000820b0056 0x17b435c4001812e 0x198c134867b027a))) (q (q (w 0x5c07e801c808f 0x1240af401d916a 0x198c32286270eae 0x9a40a481450376) (w 0x1262f680dd023a 0x974126816901a5 0x1c0c2a080490d72 0x17042c8801d0cf6)) (q (w 0x5c349841b07c6 0x7645a800101a2 0x3b4042809f0321 0x153c2a682b302b6) (w 0x760008017003a 0x11a024c1570d71 0x13600b819d011a 0x46202cc0f5008d)))) (q (q (q (w 0x162412582d3054a 0xc35c879d0e0a 0x4c2a886e3069a 0x1d40f286c900a2) (w 0x3b404687af001a 0x17042b480090252 0x16442d0841b0b92 0x40406e854107c6)) (q (w 0x134041867b01a2 0x402c86930252 0x56a001c01d008e 0xc2a7854d01b2) (w 0x74023808d00a6 0xe00080170252 0x5a006c4d700b5 0x54c023401d8172))) (q (q (w 0x60008003003a 0x22d4304821b0cb5 0x35a001c0170002 0x762e581470272) (w 0x130c16f8059076d 0x35c0bb84af02a2 0x7403b800b0032 0x51c065805d100a)) (q (w 0x42e580030236 0x5fc0054003802e 0x1bc0b3801912be 0x47402e88b5097a) (w 0x5c00080030b96 0x7dc0438140808f 0x172c0238967017a 0x11e00b80010006))))))) (q (q (q (q (q (q (w 0x2c00c800d0e75 0x32c02e801d00ee 0x400180470236 0x4dc000c071002e) (w 0x113404a80e08007 0x5542a285510dda 0x25401086b8801b 0x198c005819d001a)) (q (w 0x3fc07480fb01ee 0x3600080170006 0x152c0c8809502b1 0xc074854901ee) (w 0x3dc073800d0002 0x400b800301f6 0x198c2a68048801b 0x342a7800301d2))) (q (q (w 0xfc401840018002 0xe36c86bd0d12 0x3ba006c02b014d 0x93c02584dd0a86) (w 0x1adc35e816d096a 0xfec2b283df0bea 0xec0ef40178002 0x1a4c000814b0082)) (q (w 0x19fc29381de8033 0x159400b80190cf2 0x1a4c06e800107f6 0x1a4c1fd85650246) (w 0x1c4006802b0002 0x5e0898022801b 0x1e7200cc4fd0069 0x5b4126854f0a8e)))) (q (q (q (w 0x41fd85650d26 0x742a78018803b 0x16c40e8400d801a 0x6cc42b401d8846) (w 0x66404e40218dd2 0x1d2a011c001000a 0x38a01ac39d0166 0xb4176868700d6)) (q (w 0xdac05b8193063e 0x2415986b5021e 0xb6068841d01ba 0x180a00bc0f5002d) (w 0x1abc45f86bb005a 0xb620d85b50ad2 0x1b1401dc1110c05 0x23dc331813f0de2))) (q (q (w 0x2400186b48083 0x3742cc865c8007 0x79412c815e808f 0x694105801d0766) (w 0x180c06880cf02fa 0x43c20d856900aa 0x1b0c21f81868093 0x151406e80490432)) (q (w 0xc9c2aa4049820e 0x441a680df07de 0x1b1436f86d509f6 0x11c02486ef0de2) (w 0x6c00185450042 0x17242e085690d26 0x2406e83fb0836 0x15ec1b285548007))))) (q (q (q (q (w 0xe741a680df032e 0xc4359860307de 0x1abc45f86bd0d76 0x106c2e485c10ad2) (w 0xd940cb401b87f6 0x15ec19c83ef0aaa 0xe74394834d00aa 0x1ba4385870f0da2)) (q (w 0x106c2e485c10ad2 0x1b0c00886ce8043 0xacc00b84028023 0x15b200bc0090a86) (w 0xb242a94031806e 0x740db814e808f 0x7a4309820f02d6 0x1bbc3418007049a))) (q (q (w 0x1a4c29585430ae2 0x168409e814b0592 0x1e02383e30b22 0x1b9c0f4825d0061) (w 0xf8c2c880010dca 0xd4421e87328063 0xc24176845905fe 0xc41ce834d0af6)) (q (w 0x15a402a860301a2 0x106c2e485c10b6a 0xfec01383ed0002 0x494058402781ba) (w 0x2d407a80d508ea 0xc42a880408063 0x2447e86b90a8a 0xf7c300841b0ad2)))) (q (q (q (w 0x126c00140318002 0xc447e801b0aa2 0x406e86930012 0x69405a81828007) (w 0xacc34180f5003a 0xb2405081e90a92 0x6e00080030296 0x5bc23a80390305)) (q (w 0x11c0ca845500da 0x5c00d866301ea 0x4f416480090002 0xb24049401b8006) (w 0x8401386c88063 0x6c01880070a86 0x37434980010006 0x1e45080038936))) (q (q (w 0xfd40b580290679 0x7c012824d07de 0x2a42a381790ae2 0x52c265849b0012) (w 0xb2406e8693027a 0x16442fa86010a9a 0x5c1f183df07f6 0xc00382c9083a)) (q (w 0xcec17f401b8002 0xbb42aa82e7007e 0xfbc2a68178803f 0x37c2bd8547003e) (w 0x1ca42da85c901b6 0x11420d8541073a 0xb2402b80550036 0x3740008003000e)))))) (q (q (q (q (q (w 0xec35e4003801a 0x15a400086630a92 0x1afc1ef86010836 0x572003c105002e) (w 0xbd408682e50e86 0x5bc3d3831f0416 0x65422a86bd072e 0xb4003854901ea)) (q (w 0x106c1fd85b50bde 0x5c00086af0d7e 0x1caa003c003020a 0x8641c584e10922) (w 0x1541a8401b87f2 0xfb406483630036 0xe5c2bd836705ca 0x11540b7831f032a))) (q (q (w 0x17bc20d85c10b6a 0x198c2a480dd07f6 0x5c003813d0f86 0x1e0008003020a) (w 0x24a00bc2410005 0x37200dc003020a 0x124427140218042 0x45c04d820b0602)) (q (w 0x4aa013c0dd0012 0x6940b480270136 0x1b9c0f4801d03a6 0x17bc1f185870dca) (w 0xf1417f402787f6 0xc24176801f08b2 0x17242da87290af6 0xce400fc39d0836)))) (q (q (q (w 0x84013839d069a 0x17042b4849b0186 0x150c06e841b0b92 0x5c3e1801b0cb2) (w 0x5e0018001000e 0x82c248819f04ad 0xe742fe84e102d2 0xe94361821903a6)) (q (w 0xf8c2c38009002e 0x150c06e83fb0bde 0x1c3e181050036 0x4200bc0030002) (w 0x6c00b80550266 0x126c06e8001000e 0x1c2a687c2800f 0x2d434340078006))) (q (q (w 0x3d402a81c5063e 0x2422382b307fa 0x952008c10501ba 0x11d200bc003020a) (w 0x1ec1dc83cd0e6e 0x3d40ca845500be 0xc0048011002e 0x185a008c001000e)) (q (w 0x41422383fd0652 0x5e06e841b0b82 0xce40108067003d 0x1524371839d069a) (w 0x17042b480550a86 0x37400b841b0b92 0x400180070022 0x1b3c04586d08037))))) (q (q (q (q (w 0x1b1c2a485430432 0x5c00d86af0d96 0xf7c2f285f50c02 0xc08280dd0022) (w 0xcc0224017800e 0x6402b82eb0022 0xc0828007002e 0xbf4395400381ba)) (q (w 0x2bc03682df0016 0x9542a48195116a 0xc00280090002 0x1c940114005856e) (w 0x1412a80f5001a 0x2ca002c02b0006 0x1b8c04780dd073a 0x4c2a48005116a))) (q (q (w 0x4600680078006 0xf40b181610101 0x159c005815306c6 0x44391800f0336) (w 0xacc0ad80070002 0x22435a400b8126 0x9427d818508c2 0x190425a800b0152)) (q (w 0x1794223804f0126 0x241ef86010bea 0xca004c0dd000e 0xd406e400b8e7a) (w 0xbc1b1800a801f 0x1524371800f055a 0xf7c2f280030012 0x1406e8001000e)))) (q (q (q (w 0xc082800c8007 0xe33d8097000e 0x10c3ea4005826e 0x3a406886b901ba) (w 0xc002808301fe 0x1544001800501f2 0x31c33d40038026 0x1409887c6800b)) (q (w 0x1600985510d72 0x51c062878f058a 0x75400e816903ca 0x69400280030002) (w 0x184a003c4230b62 0x1ae42cf86ff0f3a 0x24c000854d07be 0x34401b876b0d26))) (q (q (w 0x1a4c1fd85650a82 0x5400087850d72 0x1c543b5800508ca 0x72004c67b0d72) (w 0x40048007055a 0x153423280c1034a 0x60400080550ed6 0x633d80030012)) (q (w 0x400280950345 0x56 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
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
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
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
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h31 h53 h55 h59 h61 h71 h75 h95 h117 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have good : Claims4 f s2573637 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1218,Z2250,Z3873⟩,⟨(R u65 Z452 65),Z1447,(R u63 Z2401 63),Z3980⟩,⟨Z663,(R Z1794 u97 97),Z2977,(R (R Z4159 u53 53) u117 117)⟩,⟨Z963,Z2043,Z3525,Z963⟩⟩,⟨⟨Z185,Z1273,Z2294,Z3903⟩,⟨(R u75 Z550 75),Z1509,(R (R Z2619 u55 55) u59 59),Z4056⟩,⟨Z715,Z1854,(R u128 Z3109 128),Z715⟩,⟨(R u82 Z1012 82),Z2080,Z3619,(R u82 Z1012 82)⟩⟩,⟨⟨Z282,(R u82 Z1331 82),Z2333,Z3928⟩,⟨(R u75 Z594 75),Z1548,(R Z2696 u114 114),Z4103⟩,⟨(R u16 Z782 16),(R u98 Z1936 98),(R u128 (R u127 Z3292 127) 128),(R u16 Z782 16)⟩,⟨(R u82 Z1107 82),(R u34 Z2119 34),Z3722,(R u82 Z1107 82)⟩⟩,⟨⟨(R (R Z401 u71 71) u80 80),Z1407,Z2371,Z3955⟩,⟨Z634,(R u98 Z1739 98),(R (R Z2933 u59 59) u61 61),Z4127⟩,⟨(R u82 Z906 82),(R (R (R Z2010 u71 71) u111 111) u119 119),Z3327,(R u82 Z906 82)⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),(R (R Z2195 u11 11) u59 59),Z3800,(R (R (R Z1180 u71 71) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1230,Z2256,Z3881⟩,⟨Z498,(R (R Z1473 u31 31) u61 61),(R Z2456 u64 64),Z4035⟩,⟨Z668,(R u34 Z1801 34),Z2995,Z4163⟩,⟨(R Z969 u81 81),Z2052,Z3559,(R Z969 u81 81)⟩⟩,⟨⟨Z194,(R Z1282 u81 81),(R Z2302 u61 61),Z3909⟩,⟨(R u75 Z556 75),Z1525,(R (R Z2642 u119 119) u123 123),Z4062⟩,⟨(R Z719 u80 80),Z1880,(R Z3121 u123 123),(R Z719 u80 80)⟩,⟨Z1051,Z2093,Z3635,Z1051⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1363 u31 31) u59 59),Z2341,Z3934⟩,⟨(R u75 Z601 75),Z1606,(R (R Z2801 u114 114) u117 117),(R (R Z4109 u53 53) u117 117)⟩,⟨(R u16 Z786 16),Z1955,(R u128 (R u127 Z3296 127) 128),(R u16 Z786 16)⟩,⟨Z1129,(R u98 Z2148 98),Z3739,Z1129⟩⟩,⟨⟨(R Z405 u80 80),Z1421,Z2377,Z3959⟩,⟨Z647,Z1754,Z2946,Z4132⟩,⟨Z917,Z2017,Z3337,Z917⟩,⟨Z1191,(R u75 Z2211 75),Z3830,Z1191⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1242,Z2262,Z3885⟩,⟨(R u75 Z541 75),(R Z1494 u95 95),Z2488,Z4044⟩,⟨(R u16 Z674 16),(R u98 Z1828 98),(R Z3017 u114 114),(R u16 Z674 16)⟩,⟨(R u82 Z998 82),Z2061,Z3579,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1297 18),Z2320,Z3915⟩,⟨(R u75 Z560 75),Z1532,(R (R Z2646 u119 119) u123 123),Z4068⟩,⟨Z724,(R (R Z1899 u97 97) u117 117),(R (R Z3198 u61 61) u64 64),Z724⟩,⟨(R (R Z1071 u81 81) u117 117),Z2103,Z3661,(R (R Z1071 u81 81) u117 117)⟩⟩,⟨⟨Z315,Z1369,Z2356,Z3938⟩,⟨Z618,(R u16 Z1623 16),(R (R Z2880 u55 55) u64 64),Z4113⟩,⟨(R u16 Z792 16),(R Z1982 u55 55),(R u128 (R u127 Z3300 127) 128),(R u16 Z792 16)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u98 Z2157 98),Z3758,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z437 65),Z1427,(R u63 Z2385 63),Z3966⟩,⟨Z652,Z1777,(R (R Z2960 u123 123) u125 125),Z4139⟩,⟨Z948,Z2025,Z3465,Z948⟩,⟨Z1202,Z2229,Z3847,Z1202⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z1264,Z2273,Z3897⟩,⟨(R u75 Z545 75),(R (R Z1499 u95 95) u125 125),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z4050⟩,⟨Z705,(R u98 Z1838 98),(R (R Z3092 u59 59) u64 64),Z705⟩,⟨(R u82 Z1008 82),Z2065,Z3596,(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1319 82),(R (R Z2326 u111 111) u125 125),Z3919⟩,⟨(R u75 Z564 75),Z1536,Z2665,(R (R Z4074 u53 53) u117 117)⟩,⟨(R u16 Z778 16),(R u34 Z1911 34),(R u128 Z3216 128),(R u16 Z778 16)⟩,⟨(R u18 Z1083 18),(R Z2114 u97 97),Z3697,(R u18 Z1083 18)⟩⟩,⟨⟨Z392,Z1394,Z2364,Z3946⟩,⟨Z630,(R (R Z1653 u80 80) u95 95),Z2904,(R (R Z4119 u53 53) u117 117)⟩,⟨(R u16 Z796 16),(R (R Z2005 u111 111) u119 119),Z3321,(R u16 Z796 16)⟩,⟨(R (R Z1176 u71 71) u95 95),Z2170,Z3764,(R (R Z1176 u71 71) u95 95)⟩⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z1437,(R u63 Z2394 63),Z3975⟩,⟨Z657,Z1789,Z2965,Z4155⟩,⟨Z953,Z2039,Z3495,Z953⟩,⟨Z1213,Z2235,Z3861,Z1213⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1222,Z2252,Z3874⟩,⟨Z486,(R (R Z1469 u31 31) u61 61),(R u63 Z2402 63),Z4019⟩,⟨Z664,(R Z1795 u97 97),Z2978,(R (R Z4160 u53 53) u117 117)⟩,⟨(R Z964 u81 81),Z2044,Z3540,(R Z964 u81 81)⟩⟩,⟨⟨Z187,Z1274,(R Z2297 u61 61),Z3906⟩,⟨(R u75 Z551 75),Z1510,Z2623,Z4059⟩,⟨Z716,Z1867,(R u128 Z3110 128),Z716⟩,⟨Z1021,(R Z2088 u33 33),Z3620,Z1021⟩⟩,⟨⟨Z287,(R u82 Z1332 82),Z2335,Z3929⟩,⟨(R u75 Z595 75),Z1549,(R Z2699 u114 114),Z4104⟩,⟨(R u16 Z783 16),(R u98 Z1938 98),(R u128 (R u127 Z3293 127) 128),(R u16 Z783 16)⟩,⟨(R u82 Z1113 82),(R u34 Z2125 34),Z3724,(R u82 Z1113 82)⟩⟩,⟨⟨(R Z402 u71 71),Z1412,Z2374,(R (R Z3956 u53 53) u117 117)⟩,⟨Z643,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2934 u59 59) u61 61),(R (R Z4128 u53 53) u117 117)⟩,⟨(R u82 Z907 82),Z2011,Z3328,(R u82 Z907 82)⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),(R (R Z2196 u11 11) u59 59),Z3823,(R (R (R Z1181 u71 71) u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1235,Z2257,Z3882⟩,⟨(R Z509 u66 66),Z1478,(R u128 Z2473 128),Z4038⟩,⟨Z669,(R u34 Z1810 34),Z2998,Z4164⟩,⟨Z970,Z2055,Z3572,Z970⟩⟩,⟨⟨(R u1 Z207 1),(R Z1285 u81 81),Z2307,Z3912⟩,⟨(R u75 Z557 75),Z1527,(R Z2643 u119 119),Z4063⟩,⟨(R Z720 u80 80),Z1882,Z3177,(R Z720 u80 80)⟩,⟨Z1052,Z2096,Z3639,Z1052⟩⟩,⟨⟨Z308,(R (R (R Z1364 u11 11) u31 31) u59 59),Z2343,(R (R Z3935 u53 53) u117 117)⟩,⟨Z605,Z1617,Z2859,Z4110⟩,⟨(R u16 Z787 16),Z1958,(R u128 (R u127 Z3297 127) 128),(R u16 Z787 16)⟩,⟨Z1135,(R u98 Z2151 98),Z3741,Z1135⟩⟩,⟨⟨Z406,Z1423,Z2378,Z3960⟩,⟨Z648,Z1763,Z2947,Z4135⟩,⟨Z922,Z2019,Z3339,Z922⟩,⟨Z1192,(R (R Z2217 u111 111) u123 123),Z3833,Z1192⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z1248,Z2265,Z3886⟩,⟨(R u75 Z542 75),(R (R Z1495 u95 95) u125 125),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),(R (R Z4045 u53 53) u117 117)⟩,⟨(R u16 Z675 16),(R u98 Z1829 98),Z3071,(R u16 Z675 16)⟩,⟨(R u82 Z999 82),Z2062,Z3586,(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1299 18),(R (R Z2323 u111 111) u125 125),Z3916⟩,⟨(R u75 Z561 75),Z1533,Z2647,Z4069⟩,⟨(R u16 Z726 16),(R (R Z1901 u97 97) u117 117),(R (R Z3199 u61 61) u64 64),(R u16 Z726 16)⟩,⟨(R (R Z1072 u81 81) u117 117),Z2106,Z3670,(R (R Z1072 u81 81) u117 117)⟩⟩,⟨⟨Z318,(R u75 Z1375 75),Z2357,Z3939⟩,⟨Z621,(R (R Z1628 u31 31) u64 64),(R (R Z2881 u55 55) u64 64),Z4114⟩,⟨(R u16 Z793 16),(R Z1983 u55 55),(R u128 Z3316 128),(R u16 Z793 16)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u98 Z2160 98),Z3760,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z440 65),Z1428,(R u63 Z2388 63),Z3969⟩,⟨Z653,Z1778,(R (R Z2961 u123 123) u125 125),Z4140⟩,⟨Z949,Z2028,Z3467,Z949⟩,⟨Z1210,Z2230,Z3854,Z1210⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1265,Z2275,Z3900⟩,⟨(R u75 Z546 75),Z1500,Z2594,Z4053⟩,⟨Z706,(R u98 Z1839 98),(R (R Z3093 u59 59) u64 64),Z706⟩,⟨(R u82 Z1009 82),Z2067,Z3602,(R u82 Z1009 82)⟩⟩,⟨⟨(R Z244 u71 71),(R u82 Z1323 82),(R (R Z2328 u111 111) u125 125),Z3923⟩,⟨Z565,Z1538,(R Z2670 u50 50),Z4075⟩,⟨(R u16 Z779 16),(R u34 Z1916 34),Z3222,(R u16 Z779 16)⟩,⟨(R u18 Z1087 18),(R Z2115 u97 97),Z3706,(R u18 Z1087 18)⟩⟩,⟨⟨Z395,Z1400,Z2365,Z3949⟩,⟨Z631,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2912,Z4122⟩,⟨(R u16 Z797 16),(R (R Z2006 u71 71) u111 111),Z3323,(R u16 Z797 16)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2172,Z3771,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z1439,(R u63 Z2396 63),(R (R Z3976 u53 53) u117 117)⟩,⟨Z658,Z1790,Z2966,Z4156⟩,⟨Z960,Z2040,Z3496,Z960⟩,⟨Z1214,Z2240,Z3864,Z1214⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1225,Z2253,Z3875⟩,⟨Z492,(R (R Z1470 u31 31) u61 61),Z2435,(R (R Z4029 u53 53) u117 117)⟩,⟨Z666,(R Z1796 u97 97),(R Z2990 u50 50),(R (R Z4161 u53 53) u117 117)⟩,⟨(R Z966 u81 81),Z2046,Z3542,(R Z966 u81 81)⟩⟩,⟨⟨(R Z190 u66 66),Z1277,(R Z2299 u61 61),Z3907⟩,⟨(R u75 Z554 75),Z1513,Z2636,(R (R Z4060 u53 53) u117 117)⟩,⟨Z717,(R (R Z1875 u33 33) u53 53),(R u128 Z3114 128),Z717⟩,⟨Z1023,(R Z2089 u33 33),Z3632,Z1023⟩⟩,⟨⟨Z288,Z1337,Z2337,Z3930⟩,⟨(R u75 Z599 75),Z1550,Z2767,Z4105⟩,⟨(R u16 Z784 16),(R u98 Z1942 98),(R u128 (R u127 Z3294 127) 128),(R u16 Z784 16)⟩,⟨(R u82 Z1114 82),(R u34 Z2128 34),Z3732,(R u82 Z1114 82)⟩⟩,⟨⟨(R (R Z403 u71 71) u80 80),Z1413,Z2375,Z3957⟩,⟨Z645,Z1746,(R (R Z2935 u59 59) u61 61),Z4129⟩,⟨(R u82 Z910 82),Z2014,Z3333,(R u82 Z910 82)⟩,⟨Z1182,(R u75 Z2200 75),Z3826,Z1182⟩⟩⟩,⟨⟨⟨Z88,Z1236,Z2258,Z3883⟩,⟨(R Z510 u66 66),Z1481,(R u128 Z2475 128),Z4039⟩,⟨Z670,(R u98 Z1826 98),Z3001,Z4165⟩,⟨(R u18 Z981 18),Z2057,Z3574,(R u18 Z981 18)⟩⟩,⟨⟨(R u1 Z212 1),(R Z1286 u81 81),Z2309,(R (R Z3913 u53 53) u117 117)⟩,⟨(R u75 Z558 75),Z1528,(R Z2644 u123 123),Z4064⟩,⟨(R Z721 u80 80),Z1887,Z3194,(R Z721 u80 80)⟩,⟨Z1057,Z2097,Z3641,Z1057⟩⟩,⟨⟨Z309,(R (R (R Z1366 u11 11) u31 31) u59 59),Z2345,Z3936⟩,⟨Z606,(R u16 Z1618 16),Z2871,Z4111⟩,⟨(R u16 Z789 16),Z1971,(R u128 (R u127 Z3298 127) 128),(R u16 Z789 16)⟩,⟨Z1141,(R u98 Z2152 98),Z3745,Z1141⟩⟩,⟨⟨(R u1 Z426 1),Z1425,Z2379,Z3964⟩,⟨Z650,Z1764,Z2958,(R (R Z4136 u53 53) u117 117)⟩,⟨Z935,Z2020,Z3341,Z935⟩,⟨Z1197,Z2223,Z3835,Z1197⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z1260 u17 17),Z2267,Z3895⟩,⟨(R u75 Z543 75),(R (R Z1496 u95 95) u125 125),(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z4046⟩,⟨Z703,(R u98 Z1836 98),Z3086,Z703⟩,⟨(R u82 Z1000 82),Z2063,Z3591,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1303 18),(R Z2324 u111 111),Z3917⟩,⟨(R u75 Z562 75),Z1534,Z2652,Z4070⟩,⟨(R (R Z750 u11 11) u31 31),(R (R Z1903 u97 97) u117 117),(R (R Z3200 u61 61) u64 64),(R (R Z750 u11 11) u31 31)⟩,⟨(R (R Z1074 u81 81) u117 117),Z2109,Z3686,(R (R Z1074 u81 81) u117 117)⟩⟩,⟨⟨Z320,(R u75 Z1381 75),Z2359,Z3940⟩,⟨Z622,(R u128 Z1647 128),(R (R Z2884 u55 55) u64 64),Z4115⟩,⟨(R u16 Z794 16),(R Z1984 u55 55),Z3317,(R u16 Z794 16)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u98 Z2161 98),Z3762,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z441 65),Z1432,(R u63 Z2390 63),Z3971⟩,⟨Z654,Z1779,(R Z2962 u123 123),(R (R Z4153 u53 53) u117 117)⟩,⟨Z950,Z2031,Z3488,Z950⟩,⟨Z1211,Z2231,Z3858,Z1211⟩⟩⟩,⟨⟨⟨Z172,Z1267,Z2276,Z3901⟩,⟨(R u75 Z547 75),Z1503,(R (R Z2615 u55 55) u59 59),Z4054⟩,⟨Z707,Z1850,(R (R Z3094 u59 59) u64 64),Z707⟩,⟨(R u82 Z1010 82),Z2076,Z3613,(R u82 Z1010 82)⟩⟩,⟨⟨Z275,(R u82 Z1325 82),Z2329,Z3924⟩,⟨(R u16 Z584 16),Z1540,Z2680,Z4077⟩,⟨(R u16 Z780 16),(R u34 Z1922 34),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),(R u16 Z780 16)⟩,⟨(R u18 Z1094 18),(R Z2116 u97 97),Z3718,(R u18 Z1094 18)⟩⟩,⟨⟨Z398,Z1401,Z2368,Z3951⟩,⟨Z632,(R u98 Z1735 98),Z2921,Z4123⟩,⟨(R u18 Z894 18),(R (R (R Z2008 u71 71) u111 111) u119 119),Z3324,(R u18 Z894 18)⟩,⟨(R (R Z1178 u71 71) u119 119),(R Z2191 u59 59),Z3773,(R (R Z1178 u71 71) u119 119)⟩⟩,⟨⟨(R u65 Z449 65),Z1440,(R u63 Z2398 63),Z3977⟩,⟨Z659,Z1791,Z2969,Z4157⟩,⟨Z961,Z2041,Z3498,Z961⟩,⟨Z1215,Z2242,Z3866,Z1215⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1228,Z2254,Z3880⟩,⟨Z497,(R (R Z1471 u31 31) u61 61),(R u16 Z2448 16),Z4030⟩,⟨Z667,Z1799,Z2994,Z4162⟩,⟨(R Z967 u81 81),Z2047,Z3543,(R Z967 u81 81)⟩⟩,⟨⟨(R Z191 u66 66),Z1280,(R Z2300 u61 61),Z3908⟩,⟨(R u75 Z555 75),Z1515,(R (R Z2641 u119 119) u123 123),Z4061⟩,⟨(R Z718 u80 80),(R (R Z1877 u33 33) u53 53),(R u128 Z3115 128),(R Z718 u80 80)⟩,⟨(R (R Z1046 u17 17) u53 53),Z2091,Z3633,(R (R Z1046 u17 17) u53 53)⟩⟩,⟨⟨(R Z296 u66 66),Z1341,Z2339,Z3931⟩,⟨(R u75 Z600 75),Z1551,Z2768,Z4108⟩,⟨(R u16 Z785 16),(R u98 Z1949 98),(R u128 (R u127 Z3295 127) 128),(R u16 Z785 16)⟩,⟨(R u82 Z1119 82),(R u98 Z2145 98),Z3735,(R u82 Z1119 82)⟩⟩,⟨⟨(R (R Z404 u71 71) u80 80),Z1415,Z2376,Z3958⟩,⟨Z646,Z1751,(R (R Z2938 u59 59) u61 61),Z4131⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2016,Z3335,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1190,(R u75 Z2205 75),Z3829,Z1190⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1239,Z2259,Z3884⟩,⟨(R u75 Z539 75),Z1490,(R (R Z2483 u80 80) u111 111),Z4041⟩,⟨Z671,(R u98 Z1827 98),(R Z3012 u114 114),Z4167⟩,⟨(R u82 Z997 82),Z2060,Z3575,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z225 65),(R Z1287 u81 81),Z2311,Z3914⟩,⟨(R u75 Z559 75),Z1529,(R (R Z2645 u119 119) u123 123),Z4067⟩,⟨(R Z723 u80 80),Z1893,Z3195,(R Z723 u80 80)⟩,⟨Z1063,Z2102,Z3644,Z1063⟩⟩,⟨⟨Z310,(R (R (R Z1367 u11 11) u31 31) u59 59),Z2351,Z3937⟩,⟨(R Z617 u80 80),(R u16 Z1620 16),Z2872,Z4112⟩,⟨(R u16 Z790 16),(R Z1979 u55 55),(R u128 (R u127 Z3299 127) 128),(R u16 Z790 16)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u98 Z2154 98),Z3756,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z1426,Z2380,Z3965⟩,⟨Z651,(R Z1769 u33 33),(R (R Z2959 u123 123) u125 125),Z4137⟩,⟨(R Z940 u17 17),Z2021,Z3445,(R Z940 u17 17)⟩,⟨Z1200,Z2226,Z3837,Z1200⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z1262,Z2269,Z3896⟩,⟨(R u75 Z544 75),(R (R Z1497 u95 95) u125 125),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z4048⟩,⟨Z704,(R u98 Z1837 98),Z3091,Z704⟩,⟨(R u82 Z1007 82),Z2064,Z3595,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1316 82),(R (R Z2325 u111 111) u125 125),Z3918⟩,⟨(R u75 Z563 75),Z1535,Z2664,Z4073⟩,⟨(R (R (R (R Z774 u71 71) u80 80) u95 95) u111 111),(R u34 Z1910 34),(R (R Z3201 u61 61) u64 64),(R (R (R (R Z774 u71 71) u80 80) u95 95) u111 111)⟩,⟨(R u18 Z1081 18),(R Z2112 u97 97),Z3691,(R u18 Z1081 18)⟩⟩,⟨⟨Z391,(R (R Z1389 u95 95) u123 123),Z2362,Z3945⟩,⟨Z628,(R u128 Z1650 128),(R u128 Z2903 128),Z4118⟩,⟨(R u16 Z795 16),Z1985,Z3318,(R u16 Z795 16)⟩,⟨Z1156,Z2166,Z3763,Z1156⟩⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z1436,(R u63 Z2392 63),Z3972⟩,⟨Z656,Z1780,(R (R Z2964 u123 123) u125 125),Z4154⟩,⟨Z952,Z2033,Z3493,Z952⟩,⟨Z1212,Z2233,Z3860,Z1212⟩⟩⟩,⟨⟨⟨Z184,Z1268,Z2281,Z3902⟩,⟨(R u75 Z548 75),Z1504,(R (R Z2616 u55 55) u59 59),Z4055⟩,⟨Z714,Z1852,(R (R Z3096 u59 59) u64 64),Z714⟩,⟨(R u82 Z1011 82),Z2077,Z3614,(R u82 Z1011 82)⟩⟩,⟨⟨Z281,(R u82 Z1329 82),Z2332,Z3925⟩,⟨(R u75 Z593 75),Z1542,Z2682,Z4078⟩,⟨(R u16 Z781 16),(R u98 Z1932 98),(R u128 (R u127 Z3291 127) 128),(R u16 Z781 16)⟩,⟨(R u82 Z1103 82),Z2117,Z3719,(R u82 Z1103 82)⟩⟩,⟨⟨(R (R Z400 u71 71) u80 80),Z1404,Z2370,Z3952⟩,⟨Z633,(R u98 Z1736 98),Z2922,Z4124⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R (R Z2009 u71 71) u111 111) u119 119),Z3325,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),(R (R Z2193 u11 11) u59 59),Z3787,(R (R (R Z1179 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z450 65),Z1446,(R u63 Z2399 63),Z3979⟩,⟨Z660,Z1792,Z2971,(R (R Z4158 u53 53) u117 117)⟩,⟨Z962,Z2042,Z3517,Z962⟩,⟨Z1216,Z2245,Z3868,Z1216⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
