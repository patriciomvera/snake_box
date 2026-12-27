import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2575636 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 15436636262) (lf 155655) (lf 155655)) (lf 1417385) (lf 118211795902611) (lf 141304224719085)) (node (lf 918828892453707914) (lf 16308920467) (lf 136904298930389) (lf 3277117)) (node (lf 30238650343447) (lf 16980091061) (lf 141302345375905) (lf 3473785)) (node (lf 86322065875085) (lf 8560262142083443769480) (lf 139104127393965) (lf 113260301500446))) (node (node (node (lf 2617434119) (lf 136353267253326) (lf 2617434119) (lf 2617434119)) (lf 100617059360903) (lf 14564368533) (lf 2105567)) (node (lf 96217938911367) (lf 16443154581) (lf 6107521051) (lf 3359055)) (node (lf 100615582834823) (lf 1859779) (lf 958565) (lf 13825605710)) (node (lf 1288047087694594062) (lf 14832738507) (lf 1099011914909499570) (lf 13825761358))) (node (node (node (lf 92918464454791) (lf 16241279066) (lf 92918464454791) (lf 92918464454791)) (lf 11611234443) (lf 119311441649815) (lf 3514795)) (node (lf 936836693155233932) (lf 1515577) (lf 139103322218653) (lf 3375457)) (node (lf 1253401) (lf 47834057990151) (lf 127558852821158) (lf 13087473688)) (node (lf 2214846493) (lf 114912858300559) (lf 9298276040562678857908) (lf 14362722390))) (node (node (node (lf 13624254603) (lf 133056342933606) (lf 13624254603) (lf 13624254603)) (lf 96218677297294) (lf 53332287348761) (lf 3227941)) (node (lf 12013756563) (lf 1116994424628641944) (lf 53332555800657) (lf 3309933)) (node (lf 17044376608787) (lf 8486466154191170060422) (lf 7315742819) (lf 10469531676)) (node (lf 123705863938201) (lf 123709085573325) (lf 1153058410180968632) (lf 15369420854)))) (node (node (node (node (lf 1335431) (lf 16241942642) (lf 1335431) (lf 1335431)) (lf 1876141) (lf 1744981) (lf 141304224653501)) (node (lf 87420906365067) (lf 7852171315) (lf 123709622395033) (lf 3473729)) (node (lf 30238650327059) (lf 139100905971869) (lf 9445746397716005126304) (lf 3219847)) (node (lf 121506572181645) (lf 99740291233316286277107722) (lf 860241) (lf 10604027934))) (node (node (node (lf 10134560903) (lf 14362124374) (lf 10134560903) (lf 10134560903)) (lf 6715398561535624495238) (lf 9003002018649834406036) (lf 17249018081)) (node (lf 6420178585566483398790) (lf 1396146674501828630) (lf 53332555817037) (lf 3539279)) (node (lf 118208171532435) (lf 1679555) (lf 2007269) (lf 1876112)) (node (lf 87421577519247) (lf 15906513101) (lf 112434676543674628493180980) (lf 15033720928))) (node (node (node (lf 92919001391241) (lf 126458870415456) (lf 92919001391241) (lf 92919001391241)) (lf 15772016811) (lf 122609976533143) (lf 3375385)) (node (lf 1812111379) (lf 8120639541) (lf 1008927826794610844) (lf 3514795)) (node (lf 84122774184073) (lf 118211393167559) (lf 8121032807) (lf 123155503644696)) (node (lf 6509830175) (lf 999913480378728646) (lf 1693419988130136120) (lf 1876142))) (node (node (node (lf 11476885643) (lf 136355146301546) (lf 11476885643) (lf 11476885643)) (lf 11745411214) (lf 66526963769417) (lf 3162407)) (node (lf 1220629) (lf 12684976283) (lf 1585320401323098144) (lf 3441009)) (node (lf 87421711769747) (lf 5973352521) (lf 130307900137643) (lf 10469720092)) (node (lf 1008894837821505680) (lf 123709085573265) (lf 9445854496202495295672) (lf 136351656640566)))) (node (node (node (node (lf 1597579) (lf 16913031292) (lf 1597579) (lf 1597579)) (lf 1324087979878400006) (lf 7852499029) (lf 139104664395965)) (node (lf 96216999387271) (lf 12685058227) (lf 8265118743802991411352) (lf 3178821)) (node (lf 47832447049751) (lf 1597507) (lf 106994141370980030466244642) (lf 10201727000)) (node (lf 8117288054694580748428) (lf 129206509461643) (lf 7852679219) (lf 133051511095326))) (node (node (node (lf 11208351879) (lf 133055269191766) (lf 11208351879) (lf 11208351879)) (lf 11342766217) (lf 1540279456911474710) (lf 3227907)) (node (lf 7600842271574514024582) (lf 101717107957911) (lf 68725718605853) (lf 3424599)) (node (lf 118209782210711) (lf 1876169) (lf 1612345848116297766) (lf 16644178040)) (node (lf 720663361889681550) (lf 15906480269) (lf 139104664576213) (lf 16241680498))) (node (node (node (lf 900803498022609030) (lf 138553498501216) (lf 900803498022609030) (lf 900803498022609030)) (lf 12684992683) (lf 972895731106496662) (lf 3375389)) (node (lf 5570453523) (lf 101717107875993) (lf 15101321431) (lf 3342691)) (node (lf 119309428007061) (lf 118210990497927) (lf 136904835915945) (lf 128653061865496)) (node (lf 6509830169) (lf 999912930287337614) (lf 141303956283609) (lf 16644423800))) (node (node (node (lf 86321394720907) (lf 138555109113976) (lf 86321394720907) (lf 86321394720907)) (lf 12282405043) (lf 136903762043093) (lf 3277107)) (node (lf 99516339658901) (lf 12617859226) (lf 123710025212113) (lf 3539313)) (node (lf 10537361547) (lf 15638012103) (lf 129758144315562) (lf 133051376877596)) (node (lf 1368227) (lf 941365585509941392) (lf 942187) (lf 14362001475)))) (node (node (node (node (lf 1105927) (lf 15369617486) (lf 1105927) (lf 1105927)) (lf 127005338443943) (lf 16443416787) (lf 1153060609204125884)) (node (lf 113811198713999) (lf 12416622741) (lf 6241869899) (lf 3162439)) (node (lf 118207768879251) (lf 811075) (lf 8929278099347788546210) (lf 1425552)) (node (lf 8117414157133615890572) (lf 6241755211) (lf 133605898215603) (lf 1425571))) (node (node (node (lf 13356032135) (lf 827482) (lf 13356032135) (lf 13356032135)) (lf 15637749897) (lf 119311441748167) (lf 3326211)) (node (lf 114908697043081) (lf 101167352135846) (lf 139103322218709) (lf 3277145)) (node (lf 7896026205551489900690) (lf 1026937276964864194) (lf 128108608643239) (lf 10939990040)) (node (lf 999887088878010510) (lf 1504246261309063238) (lf 139104933028021) (lf 12215238710))) (node (node (node (lf 5033287691) (lf 16242221170) (lf 5033287691) (lf 5033287691)) (lf 15906349229) (lf 53332287348821) (lf 3490079)) (node (lf 14161191059) (lf 136901614182553) (lf 14967038111) (lf 3506535)) (node (lf 7969822186296669536392) (lf 127007486173319) (lf 1117020816129425576) (lf 86871887822876)) (node (lf 88521357598865) (lf 5436465225) (lf 136905641107641) (lf 113261912113206))) (node (node (lf 95118293082253) (lf 133602810945683) (lf 123709622509721) (lf 3424567)) (node (lf 954862087519248530) (lf 4094074909) (lf 123710025113761) (lf 3252619)) (node (lf 1286173) (lf 14027399305) (lf 13429788191944845590604) (lf 11678236702)) (node (lf 160535408967714) (lf 63228026216531) (lf 2072701) (lf 15033172035))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15704342595) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1482921) (lf 133604958691475) (lf 141304224719069)) (node (lf 1171471) (lf 8929043885775664726162) (lf 123709622493337) (lf 3350935)) (node (lf 47830836387863) (lf 12684992669) (lf 9445746397716005191888) (lf 3506553)) (node (lf 121506572230805) (lf 1663051) (lf 1067481769849749676) (lf 117658348077086))) (node (node (node (lf 4764917767) (lf 138552290541646) (lf 4764917767) (lf 4764917767)) (lf 127005875364007) (lf 16443482325) (lf 2097374)) (node (lf 113810124955783) (lf 1499191) (lf 12765561280206010400794) (lf 3440975)) (node (lf 118207768879239) (lf 696397) (lf 1876195) (lf 14362476630)) (node (lf 1288047087694561294) (lf 15906480331) (lf 1099011914909499570) (lf 14362632278))) (node (node (node (lf 110510650499207) (lf 16643981402) (lf 110510650499207) (lf 110510650499207)) (lf 15772000427) (lf 122609976631495) (lf 3547567)) (node (lf 936836693155233928) (lf 3825655833) (lf 139103053717661) (lf 3440993)) (node (lf 31338296188951) (lf 56630687883271) (lf 127558852591782) (lf 113259898847256)) (node (lf 53328528793629) (lf 122609439695047) (lf 2039929) (lf 1425498))) (node (node (node (lf 10403045515) (lf 136354877866086) (lf 10403045515) (lf 10403045515)) (lf 11745444006) (lf 66526426882121) (lf 3260709)) (node (lf 14161240211) (lf 1116994424494424216) (lf 53332555800609) (lf 3342701)) (node (lf 17044376608779) (lf 8486466157489704943750) (lf 7315742795) (lf 13087506460)) (node (lf 123705863938193) (lf 114912858316945) (lf 1153058410180837560) (lf 126456051843126)))) (node (node (node (node (lf 1597575) (lf 16643981379) (lf 1597575) (lf 1597575)) (lf 1876149) (lf 5973385299) (lf 141304224522429)) (node (lf 96216999387275) (lf 7852204085) (lf 136904298930329) (lf 3506497)) (node (lf 47830836371475) (lf 139100905906333) (lf 9445746397715736690848) (lf 3244411)) (node (lf 121508719730837) (lf 129206509478091) (lf 202317388120144) (lf 15369224222))) (node (node (node (lf 11208302727) (lf 15369683030) (lf 11208302727) (lf 11208302727)) (lf 8486285992611741450374) (lf 1761367) (lf 141304157634784)) (node (lf 7600770206283894702214) (lf 1396146674501730326) (lf 68725987057755) (lf 3227987)) (node (lf 118209782145171) (lf 1745091) (lf 1892455) (lf 15436218470)) (node (lf 122606218076311) (lf 14027432077) (lf 139104933028083) (lf 15435874339))) (node (node (node (lf 110511187435657) (lf 128657893703776) (lf 110511187435657) (lf 110511187435657)) (lf 129204361715851) (lf 999917878962176198) (lf 3490073)) (node (lf 3422724115) (lf 8120639513) (lf 1135030266232471708) (lf 3539297)) (node (lf 101715094462613) (lf 127007486189767) (lf 7047274569) (lf 10201374744)) (node (lf 2214830105) (lf 936862535504150670) (lf 1693419987324829752) (lf 15436464230))) (node (node (node (lf 13624369291) (lf 138554169589866) (lf 13624369291) (lf 13624369291)) (lf 96218677297294) (lf 66526963769369) (lf 3211559)) (node (lf 86321931657363) (lf 12013887643) (lf 1585320401323032608) (lf 3457393)) (node (lf 87421711769739) (lf 7047094345) (lf 129207851638955) (lf 123155772080156)) (node (lf 319523) (lf 123709085556881) (lf 1024115) (lf 138550679928886)))) (node (node (node (node (lf 1335443) (lf 117661569302606) (lf 1335443) (lf 1335443)) (lf 1324114368157466630) (lf 7852433429) (lf 139104127525053)) (node (lf 113809185431687) (lf 12148170901) (lf 9150562459341049888920) (lf 3227973)) (node (lf 84022336846697872777953286) (lf 581699) (lf 133606435250403) (lf 10470162460)) (node (lf 8117414157133615939732) (lf 927853687049044106) (lf 134706483716307) (lf 136350046027806))) (node (node (node (lf 13355835527) (lf 136353804124246) (lf 13355835527) (lf 13355835527)) (lf 15637749927) (lf 1540279456911376406) (lf 3260675)) (node (lf 114908697059469) (lf 101717107859607) (lf 53332555767837) (lf 3473751)) (node (lf 118209782145159) (lf 1745101) (lf 1612345848116068390) (lf 16912613500)) (node (lf 8191075032088930599054) (lf 1695823) (lf 139104664576181) (lf 16644333688))) (node (node (node (lf 900812294115631238) (lf 15704342629) (lf 900812294115631238) (lf 900812294115631238)) (lf 11611234445) (lf 999917878962077846) (lf 3359007)) (node (lf 10134659219) (lf 136901614297257) (lf 15101321423) (lf 3359079)) (node (lf 6789122479188201341064) (lf 127007083520135) (lf 128108608430249) (lf 133051108442136)) (node (lf 88521357631641) (lf 1712209) (lf 141303956283577) (lf 16912859260))) (node (node (lf 95117487743115) (lf 133602945179827) (lf 119311441764505) (lf 3309875)) (node (lf 117108525703317) (lf 103366039781530) (lf 123710025212065) (lf 3178869)) (node (lf 10671579283) (lf 13490512009) (lf 1062978719843958954) (lf 136349911810076)) (node (lf 1400995) (lf 1008921229187940496) (lf 942171) (lf 14362894422)))) (node (node (node (node (lf 4764803079) (lf 126457662455886) (lf 4764803079) (lf 4764803079)) (lf 100616656707719) (lf 14295916693) (lf 1153060608667254972)) (node (lf 96217938911371) (lf 16443187381) (lf 6241869851) (lf 3260743)) (node (lf 87421443301511) (lf 1630403) (lf 827491) (lf 12214992950)) (node (lf 1302559) (lf 7315497035) (lf 134156727894226) (lf 12215148598))) (node (node (node (lf 7305658333200028598407) (lf 1876058) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1044936279962468488) (lf 119311441748119) (lf 3350935)) (node (lf 720655664502898824) (lf 101167352135830) (lf 123709890928797) (lf 3359067)) (node (lf 7896026202252887867526) (lf 1630279) (lf 128108608413863) (lf 11678187544)) (node (lf 999886538786652302) (lf 1504246261309063182) (lf 9298276040563618513076) (lf 1425475))) (node (node (node (lf 9597722763) (lf 16644874360) (lf 9597722763) (lf 9597722763)) (lf 15906218125) (lf 66526426882133) (lf 3522847)) (node (lf 10403111059) (lf 833265998702641304) (lf 14966972575) (lf 3539303)) (node (lf 7969822190145161576584) (lf 127008023044231) (lf 1049465172316979368) (lf 10940022812)) (node (lf 123705863954585) (lf 6510223439) (lf 141303956185305) (lf 117659958689846))) (node (node (lf 112710479126669) (lf 12282388627) (lf 136903762043081) (lf 3473719)) (node (lf 1237015) (lf 8389107741) (lf 141302345474257) (lf 3375481)) (node (lf 51131384569883) (lf 15638143177) (lf 139104127639757) (lf 100066161770526)) (node (lf 1384611) (lf 50033618214931) (lf 8389566557) (lf 15033983072))))) (node (node (node (node (node (lf 1138823) (lf 15705071722) (lf 1138823) (lf 1138823)) (lf 1876137) (lf 133605092909203) (lf 141304224719037)) (node (lf 43432789794827) (lf 3825639475) (lf 136903762026649) (lf 3375425)) (node (lf 47830433718279) (lf 16980091053) (lf 8302034753247350751392) (lf 3539321)) (node (lf 121506572230797) (lf 50033081294923) (lf 1135037413527748780) (lf 10603937822))) (node (node (node (lf 4765048839) (lf 14362034262) (lf 4765048839) (lf 4765048839)) (lf 127005338427527) (lf 14832803989) (lf 17249050873)) (node (lf 113811198697607) (lf 31339772698647) (lf 1810525) (lf 3457359)) (node (lf 118209782161559) (lf 11953940565911115726914) (lf 1908965) (lf 1179738)) (node (lf 1288046537603203086) (lf 13758980237) (lf 133605831098546) (lf 737315))) (node (node (node (lf 92919001325703) (lf 16912449626) (lf 92919001325703) (lf 92919001325703)) (lf 129204227498123) (lf 122609976631447) (lf 3383707)) (node (lf 936836693155217544) (lf 8120639543) (lf 139103053652125) (lf 3473761)) (node (lf 84628054252200188107210772) (lf 98530627489893313900199942) (lf 127008761233574) (lf 117657945423896)) (node (lf 2214846489) (lf 113813078204559) (lf 1693419988130267224) (lf 15033811040))) (node (node (node (lf 11476787339) (lf 138553901154406) (lf 11476787339) (lf 11476787339)) (lf 96218677297294) (lf 66526426882073) (lf 3309861)) (node (lf 14161436819) (lf 12685041835) (lf 53332287299617) (lf 3285391)) (node (lf 50029859676187) (lf 1646665) (lf 130307900334283) (lf 113260167282716)) (node (lf 123705863905425) (lf 123709085573321) (lf 1121530463204868280) (lf 128655075131446)))) (node (node (node (node (lf 1204363) (lf 16644595832) (lf 1204363) (lf 1204363)) (lf 1026919682631073954) (lf 7852433491) (lf 139104664527069)) (node (lf 113809185431691) (lf 7852236853) (lf 136903761928345) (lf 3522881)) (node (lf 30238650327047) (lf 1135011022027194524) (lf 9445746396616225063072) (lf 3342715)) (node (lf 121508719730829) (lf 113813212455051) (lf 1990771) (lf 126454441230366))) (node (node (node (lf 13355786375) (lf 126458199326806) (lf 13355786375) (lf 13355786375)) (lf 8486322021408760414342) (lf 1540279456911474758) (lf 3162371)) (node (lf 7600842271574581174410) (lf 1396146124410372118) (lf 53332555816989) (lf 3342675)) (node (lf 100615985488007) (lf 1679561) (lf 57731273252903) (lf 15704653930)) (node (lf 122606218076303) (lf 15906611405) (lf 136905641320661) (lf 15704342563))) (node (node (node (lf 110512261177481) (lf 133055940280416) (lf 110512261177481) (lf 110512261177481)) (lf 15771984011) (lf 8191327264458147414166) (lf 3522841)) (node (lf 5570224147) (lf 101717107974297) (lf 1135030266232406172) (lf 3162467)) (node (lf 101715631349911) (lf 113812943986823) (lf 66527500755017) (lf 15369175064)) (node (lf 53328528777241) (lf 999913480378728590) (lf 13872496542763149099064) (lf 15704899690))) (node (node (node (lf 13624500363) (lf 136355683172466) (lf 13624500363) (lf 13624500363)) (lf 1466419) (lf 103972048137830297449857048) (lf 3326247)) (node (lf 99516071190675) (lf 12617924778) (lf 1585320401054597152) (lf 3482023)) (node (lf 10671595675) (lf 14027399367) (lf 129758144512202) (lf 15369207836)) (node (lf 417827) (lf 123709085524113) (lf 1024107) (lf 13825065027)))) (node (node (node (node (lf 1597587) (lf 13825163342) (lf 1597587) (lf 1597587)) (lf 100617059377319) (lf 14564368595) (lf 1153060609204256988)) (node (lf 96217938927759) (lf 16443154611) (lf 9150593986187708924056) (lf 3293509)) (node (lf 87421443301523) (lf 614467) (lf 8634112179769926238370) (lf 10604380190)) (node (lf 8117414157133615939724) (lf 1053954476615417994) (lf 134706483716275) (lf 138549069316126))) (node (node (node (lf 11208417415) (lf 138552827412566) (lf 11208417415) (lf 11208417415)) (lf 12416524425) (lf 1540278906820018198) (lf 3285391)) (node (lf 88520417992841) (lf 100617327796375) (lf 53332555702301) (lf 3490135)) (node (lf 6715326495144419672198) (lf 1876173) (lf 1612345298024710182) (lf 85772107743256)) (node (lf 999887088878043286) (lf 44535523139655) (lf 134706483601589) (lf 16912449571))) (node (node (node (lf 900812294652502150) (lf 15705350250) (lf 900812294652502150) (lf 900812294652502150)) (lf 15906218155) (lf 999917328870719638) (lf 3440927)) (node (lf 10403094675) (lf 136901614297241) (lf 15101321375) (lf 3424615)) (node (lf 7969714099905612644488) (lf 127008023109831) (lf 136904835670185) (lf 136349643374616)) (node (lf 88521357631633) (lf 5436465229) (lf 136905641238745) (lf 12214362166))) (node (node (lf 95118293049483) (lf 12148170899) (lf 123709622509769) (lf 3326259)) (node (lf 117110136316053) (lf 11946770586) (lf 123710025179345) (lf 3309941)) (node (lf 10671579275) (lf 14564335817) (lf 129207784521898) (lf 138548935098396)) (node (lf 1466531) (lf 1728595) (lf 876635) (lf 737347)))) (node (node (node (node (lf 1543626759) (lf 128656685744206) (lf 1543626759) (lf 1543626759)) (lf 127005875314855) (lf 14832836821) (lf 1139544861982818492)) (node (lf 113810124955787) (lf 12685058197) (lf 6107586635) (lf 3293511)) (node (lf 100615985504407) (lf 1663171) (lf 860261) (lf 1179715)) (node (lf 17044242358287) (lf 7315628109) (lf 134156727894194) (lf 1335363))) (node (node (node (lf 1122313) (lf 15435874394) (lf 1122313) (lf 1122313)) (lf 11745468587) (lf 122610110881991) (lf 3449251)) (node (lf 7674566190327676371080) (lf 101167352037526) (lf 139103322218701) (lf 3539291)) (node (lf 7896026205551489900678) (lf 56630151028807) (lf 127008828350631) (lf 100065759117336)) (node (lf 1318945) (lf 1504246261309030414) (lf 9150688575524852891828) (lf 1597614))) (node (node (node (lf 10403029131) (lf 16913309820) (lf 10403029131) (lf 10403029131)) (lf 1062952877763674252) (lf 53332287348809) (lf 3178789)) (node (lf 12013723795) (lf 1116994424628740264) (lf 1008928926440472734) (lf 3178861)) (node (lf 7969822190145161560200) (lf 7896134315035445444742) (lf 1117020815994978472) (lf 11678220316)) (node (lf 123705863954577) (lf 6510223437) (lf 141303956185273) (lf 12214550582))) (node (node (lf 112711552966797) (lf 16308953267) (lf 119311441666201) (lf 3506487)) (node (lf 17044108140563) (lf 1423205656064065564) (lf 141302345474209) (lf 3424633)) (node (lf 85837127663781805736280084) (lf 14564270217) (lf 139104127639725) (lf 10603749406)) (node (lf 1417379) (lf 102158438020455122562727954) (lf 8389566525) (lf 1876163))))) (node (node (node (node (node (lf 1204359) (lf 16241279043) (lf 1204359) (lf 1204359)) (lf 1482925) (lf 963886882651390098) (lf 141304224653533)) (node (lf 43432789794823) (lf 4094074931) (lf 136904298930377) (lf 3440961)) (node (lf 47832447000599) (lf 16980091037) (lf 9445746397716005191840) (lf 3187075)) (node (lf 121508719730843) (lf 50033081278475) (lf 893009) (lf 123155906297886))) (node (node (node (lf 9597689991) (lf 123159664394326) (lf 9597689991) (lf 9597689991)) (lf 127005875298439) (lf 16443416725) (lf 17249050849)) (node (lf 113811198828687) (lf 1396146674501828646) (lf 53332555817045) (lf 3490127)) (node (lf 100615985488019) (lf 1646787) (lf 1941733) (lf 15033565280)) (node (lf 122606352326811) (lf 14832771277) (lf 2007157) (lf 1335386))) (node (node (node (lf 110511187370119) (lf 15369764960) (lf 110511187370119) (lf 110511187370119)) (lf 11745452171) (lf 118211661586583) (lf 3277079)) (node (lf 1204243) (lf 66524279136281) (lf 1135030266232471756) (lf 3490145)) (node (lf 84628054252200188107210760) (lf 98531217785703672605851654) (lf 1908841) (lf 10201284632)) (node (lf 53328528793625) (lf 122609439694991) (lf 1693419988130267192) (lf 1425509))) (node (node (node (lf 13624270987) (lf 133056611369066) (lf 13624270987) (lf 13624270987)) (lf 11745443982) (lf 66526963769429) (lf 3326245)) (node (lf 7748434236364146507923) (lf 12685041819) (lf 1585320401323098192) (lf 3375473)) (node (lf 10404368996933625331722) (lf 5973286983) (lf 130307900334251) (lf 117658213859356)) (node (lf 1008894837821505688) (lf 114912858284177) (lf 1153058409375531192) (lf 133053121708086)))) (node (node (node (node (lf 1335435) (lf 16912449603) (lf 1335435) (lf 1335435)) (lf 1368103) (lf 7852466261) (lf 139104664527037)) (node (lf 87420906365063) (lf 12416622771) (lf 9150593986187843240136) (lf 3547567)) (node (lf 47830836371463) (lf 175925887434784) (lf 1859683) (lf 3383707)) (node (lf 6936696433977169445004) (lf 129206375243915) (lf 7852679251) (lf 128653464518686))) (node (node (node (lf 10134610055) (lf 128657222615126) (lf 10134610055) (lf 10134610055)) (lf 12416524455) (lf 12617969311018801217558) (lf 3187075)) (node (lf 7600842271574581174406) (lf 101717107957927) (lf 51133398229021) (lf 3359063)) (node (lf 118208171532423) (lf 1745097) (lf 1612345848116297798) (lf 16241524850)) (node (lf 122606218043535) (lf 14832738445) (lf 136905641320629) (lf 15704809578))) (node (node (node (lf 110512261243017) (lf 136354475212896) (lf 110512261243017) (lf 110512261243017)) (lf 8633859947400709554314) (lf 999917878962176150) (lf 3244315)) (node (lf 3422773267) (lf 136901614297269) (lf 1135028616360984732) (lf 3309923)) (node (lf 101715094462601) (lf 127008023060679) (lf 136904835915977) (lf 126454038577176)) (node (lf 6509830173) (lf 999913480378695822) (lf 141303956283625) (lf 16241770610))) (node (node (node (lf 7453250302387237781643) (lf 138554706460786) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11289920812058490978322) (lf 123709622509781) (lf 3162419)) (node (lf 99516339626131) (lf 12617924762) (lf 123710025212121) (lf 3506545)) (node (lf 10537361555) (lf 14564270279) (lf 129758144512170) (lf 128653330300956)) (node (lf 811043) (lf 1008921229322191048) (lf 1024091) (lf 13826023502)))) (node (node (node (node (lf 873787397950750854) (lf 123159127523406) (lf 873787397950750854) (lf 873787397950750854)) (lf 96218610196615) (lf 14832804051) (lf 1153060609204256956)) (node (lf 113810124972175) (lf 12685090997) (lf 6241869907) (lf 3342661)) (node (lf 100615582834835) (lf 680003) (lf 8929260084949279064226) (lf 1335440)) (node (lf 8117414155484147122316) (lf 1679437) (lf 134706483585203) (lf 1425443))) (node (node (node (lf 13355901063) (lf 15033172058) (lf 13355901063) (lf 13355901063)) (lf 15637881001) (lf 122610110882003) (lf 3293443)) (node (lf 114908697059465) (lf 828762948696850582) (lf 68725987057693) (lf 3539287)) (node (lf 7895918115861830975622) (lf 1876181) (lf 128108608643271) (lf 86871619387416)) (node (lf 999887088878043278) (lf 43435743043599) (lf 139104933028053) (lf 16912769148))) (node (node (node (lf 1812062219) (lf 16241279077) (lf 1812062219) (lf 1812062219)) (lf 12684992653) (lf 1777753) (lf 3473695)) (node (lf 12013707411) (lf 136901614280857) (lf 14967038159) (lf 3457383)) (node (lf 7969822190145161576596) (lf 118211393151111) (lf 1117020816129425608) (lf 138548666662936)) (node (lf 123705863954589) (lf 53331750412361) (lf 136905641238713) (lf 13087719478))) (node (node (lf 112710479093899) (lf 16308936883) (lf 136904298930391) (lf 3359031)) (node (lf 954862087250813074) (lf 1548349) (lf 123710025179297) (lf 3342709)) (node (lf 711654513434574986) (lf 15638077641) (lf 1941613) (lf 10940039198)) (node (lf 1859747) (lf 50033618231379) (lf 1702428836518248538) (lf 1597530)))) (node (node (node (node (lf 2617368583) (lf 133054732320846) (lf 2617368583) (lf 2617368583)) (lf 127004935774343) (lf 16443449557) (lf 9445872510601273245884)) (node (lf 113811198697611) (lf 16443220149) (lf 6107586587) (lf 3162443)) (node (lf 118208171548823) (lf 1728707) (lf 893029) (lf 1597584)) (node (lf 1288047087694594070) (lf 14027432139) (lf 134156727763122) (lf 1597603))) (node (node (node (lf 84122371432583) (lf 15704342618) (lf 84122371432583) (lf 84122371432583)) (lf 129204361732267) (lf 122610110881943) (lf 3482023)) (node (lf 936828446616682632) (lf 100617260679318) (lf 123709890863261) (lf 3318163)) (node (lf 7896026205551422750854) (lf 56630687948871) (lf 127558852821190) (lf 10201096216)) (node (lf 18144022470681) (lf 1504245711217672206) (lf 9298262528114529304756) (lf 13825851470))) (node (node (node (lf 11476770955) (lf 128658296356966) (lf 11476770955) (lf 11476770955)) (lf 96218744414351) (lf 66526963769431) (lf 3195173)) (node (lf 14161207443) (lf 1116994424628740248) (lf 1843297) (lf 3244397)) (node (lf 1269787) (lf 8486430125394151096454) (lf 1925227) (lf 100066027552796)) (node (lf 88521223381137) (lf 6510223433) (lf 1153058410180968664) (lf 123157516910646))) (node (node (lf 918828891648401546) (lf 133602945163411) (lf 136903762043033) (lf 3522871)) (node (lf 17044108140551) (lf 12685058205) (lf 141302345441489) (lf 3449251)) (node (lf 121506840682651) (lf 15638012041) (lf 130307900154029) (lf 13087522846)) (node (lf 1482915) (lf 133605092925651) (lf 8389369917) (lf 15435874371))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x162a439c51f0af1 0xf6c1dc48758af2 0x162c28f887490ef 0x21e61ba833890eb) (w 0x18841e883cf0716 0xf441b683cc90f7 0x5a43fc62110fb 0x112c22984050246)) (q (w 0xe441c583390692 0x1c3c36948818c42 0x221638786529107 0x22260cf88878d0a) (w 0x213a445c3e30e31 0xbba446c8490a92 0x224600b888f81b6 0x1c641f183cd00ca))) (q (q (w 0x224e1c585710c42 0x1c0244ac3e30799 0xb1436b85c70c7e 0x212442787df0a5e) (w 0x1a36321868c912f 0x195244cc46b0e21 0x224a44dc6d50dfe 0x164c2ca844f0492)) (q (w 0xce41c585710ada 0x14a4310834906ae 0x115c2d886050c02 0x22760af82ee9127) (w 0x1a1c44fc6ff0df9 0x1cc2451c5c71143 0x1bfc37448999132 0x226439348a58dfa)))) (q (q (q (w 0xce401783cf07ce 0xe441c58881002e 0x114c20285930ada 0x188422b88930896) (w 0x180431386250a52 0xf9c39348938b62 0x2266310802f079e 0xe441c583391122)) (q (w 0x112c1ba84949123 0x18842b683c90b26 0x16c430086270c4a 0x5c06e8890914f) (w 0xe2c19c83911132 0x144c29f48918a52 0xbc20280169133 0xdec1e7844b08a6))) (q (q (w 0x1f12454c62106ee 0x21ec2028017014a 0x1884448845308aa 0x14a42d886270c0a) (w 0x15c2448c8a70722 0xce400b838b00ca 0x11f443d81190246 0x22ae310844b08aa)) (q (w 0x2204456c47d0671 0x22ac2c9856d0716 0x22062d886010a52 0x1c62455c8850df5) (w 0x21ec457c0a50126 0x1bfc36148b18a52 0x13b445ac6fd1167 0x13b245cc5c9116f))))) (q (q (q (q (w 0x1b0c38a88bb8392 0x152416585cc917b 0x17122e6c78d0e6e 0x22740cf48bf8a92) (w 0x22ec36086450ca6 0x18f437e85cd0392 0xf4c1f38731117a 0x3ec014812f0702)) (q (w 0x165c00b88b108a6 0x18942d38621080a 0x14fc44888930c0a 0x16c41c583391152) (w 0x220445383910a52 0x37401780168b9b 0x112c22a85a510f6 0x16c429486210b9a))) (q (q (w 0x173644088a70722 0x1de243dc8850d81 0x1b0c45e88bb0132 0x224645f86fd0c7a) (w 0xbb2454c70f0df5 0x229c2e685950ad6 0x1bea2e6c6051102 0x22fc29788819106)) (q (w 0x18fc36b48a78a92 0x1f2c45387d09163 0xcec31285a70492 0x15b4287857106aa) (w 0x14a41a483390716 0x8bc15d48bd8c02 0x8aa461c2bf1183 0xaec117820d047e)))) (q (q (q (w 0x22f42e648c5857e 0x15ba2e6c5b11126 0x1f02449c1f303ee 0x9fc00b48bd8492) (w 0x8fc0188229118f 0x8cc1bb820d079e 0x18841a585450a7e 0x22a645486769193)) (q (w 0x224c2e688bd0add 0x92417648bd8c02 0x22ac0cf48cb8f82 0x165446548ab8b8e) (w 0x224c30285cd117a 0xc842b645cd8c02 0x1734465c31d117b 0x8cc2ae45cd8c02))) (q (q (w 0x14fc1e48377119b 0x189431083550a8a 0xd5c45783d0919f 0xbb41778069002e) (w 0x181431085a5080a 0x173441788050f5e 0x22461e9889091a3 0x115c1ba8495023e)) (q (w 0x112c22a83d10792 0x4943f248d38c42 0x11ac162844f0ea2 0x188445f85c708ae) (w 0x72427448d58a92 0x25c23384a70f1e 0xf7c1e6872d064a 0x1a4436e887507a6)))))) (q (q (q (q (q (w 0x14bc28886cd0c5e 0x18f436986c30dd2 0x235437d86fd0c8a 0xcec1a48339072e) (w 0x1884468859711a6 0x16c42fc858d0b4e 0x214c40288030f5a 0x21a42a486271096)) (q (w 0x20bc467885f0c4a 0x173441f85cd0a52 0x233e01783ce90eb 0x23460178067002d) (w 0xf3c469c39f10f1 0x115406e88d111ab 0x5a46bc6210896 0xce41c688d98502))) (q (q (w 0x169446b834906ae 0x20143d785b10a52 0x235e43a85cd105e 0x236e19c838d002d) (w 0x1cb246ec34906ae 0xe7c00b83cf0126 0x20143d78621071a 0x238638786e691bf)) (q (w 0xf3c471c3e70e59 0x237c1ca833900ce 0x21d446b840511ba 0x1ebc2d885290c42) (w 0x21d62e6882f100a 0x46424a832d0729 0x234c1e7806711a2 0x234631084550896)))) (q (q (q (w 0x235e19c83e30e59 0x112c46883c906ea 0x21d428a859306aa 0x17343d78805105e) (w 0x189c31285290c42 0xf9c19c45cd8b62 0x1cb4468c3e310eb 0x201429486210792)) (q (w 0x14a41b688d691bb 0x2643e648d7900a 0x9fc15d48df8e5a 0x235c46f83cc91cb) (w 0x235e2d8862111ba 0xe9400b80eb0331 0x1d440ef8339071a 0x1cb43b7834b06b2))) (q (q (w 0x1724256885f0596 0x1b0437d84e9117e 0x20143d785a70a52 0xb1447287e491bb) (w 0x14f415f48e58582 0x13a2473c27f0b4a 0x1bf431e86c3092e 0xe3400b88e50b92)) (q (w 0x217c1a583590672 0x18bc3668511114e 0xf7c1ee83250d22 0x1eb42c685a70a52) (w 0x214c40288030f5e 0xd6446d48e98676 0x172442f88e50696 0x1b0c31e86fd117e))))) (q (q (q (q (w 0xfdc07d88e909da 0x1914357842d0866 0x180c2d3852911ba 0x20143d785b10c0a) (w 0x212c312886908be 0xcec46b85cd0c4e 0xdc035801691b7 0x1dbc0dc81b702d2)) (q (w 0x6f40e481cf0f1e 0x18841e2883f11b6 0x189c42588050f5e 0x238c19c48db91ae) (w 0x1884033838d079e 0xe5246ec8050a52 0xf3a471c805073e 0x236c46e88e311be))) (q (q (w 0x235e2d8862111ae 0x236e1e8887f06c1 0x15c42b680650a26 0x237631080050722) (w 0x237e22f88a70e55 0x1cc244bc88d112d 0xf8c15f889711be 0x15b41e6850f0b2a)) (q (w 0xdc01983390716 0xcec1ac834d0072 0x18942d385290c42 0x237400b85b10c4e) (w 0xf8e30088930856 0x21d2321c6430cb5 0x24c1e883cf0716 0x1be436f48758c42)))) (q (q (q (w 0x19862bc86610dbf 0xc942bc86df0d25 0x1b7e124826a8d27 0xbb244bc27d0575) (w 0x92446fc56f0b2a 0x238e30286010e32 0x238a472c27d05d9 0x237400b83e310ea)) (q (w 0x180444985cd0856 0xf8e29485b111ae 0x684187817b0eb9 0x1a6c31a86470226) (w 0x13a41898023068e 0x1f1422f842d0862 0x194c35786870d86 0x1bec37e86450c7a))) (q (q (w 0x5540de87d10b8e 0xaec16082e30282 0x20c11481970546 0x8341e7823f04a6) (w 0xfd406f80d901c6 0x8cc1bb837f06f6 0x14fc2a285a50a8e 0xce41b2834b1192)) (q (w 0x14ac289856d0716 0xecc2d385290c42 0x181430186270c4a 0x237444985b30b62) (w 0x31c00386010856 0x8c12487ca8047 0x189412487d08227 0xf4444883c882f7))))))) (q (q (q (q (q (q (w 0xcec45346478c42 0x1694287856b0c8e 0xa0417780e302e6 0x10b2323c6050b4e) (w 0x1a6e24b83cf0676 0x18840dc80db036d 0x5ec22f864690eb 0x5cc17741138226)) (q (w 0x191e302817b8502 0x1f7c16281111155 0x36c3b588c50382 0xa04177815f02de) (w 0x213c44686470f0e 0x18942d385290226 0x224c2d986050c4e 0x8e01180070c02))) (q (q (w 0x99a089c2490ef1 0x8c46f4647814e 0x18042e6860507c6 0x180446b88cb11ae) (w 0xf8e09184528047 0xae22e6c8d507a1 0x223610e8543046e 0x150a448c1c90e4d)) (q (w 0x7d446c4893844a 0x23160ee81b89157 0xa9a337c7070cdd 0xa6c2e048c9858a) (w 0x235e015805491ab 0x23662c588e10da5 0x237613380670ae1 0x68a46fc2f71139)))) (q (q (q (w 0x185a471c1c70202 0x167a474c25104aa 0x221c0d148eb8b56 0x23be18382ee91db) (w 0x1de43e0811f0369 0x23ce05381b691e3 0x23d63f987a3002d 0x1a2c47bc6c90d8d)) (q (w 0x1a9637686a491f3 0x19e247dc6c90d4d 0x21ec275463d8c7a 0x5bc0b880168cf3) (w 0x1aee38786ba91fb 0x23fe40885ef0fed 0x5a480c30710a1 0x5c43d3c7f70f4e))) (q (q (w 0x204400b490382de 0x1fec00b49058f6e 0x18ec34b47a98f52 0xce2483c667064a) (w 0x142c25e84b907ca 0xf22484c6270a0e 0xf84284490b86aa 0x12242418339097a)) (q (w 0x242631384d31212 0x243625e84b90671 0x98a456c4731159 0xf8419c490f8446) (w 0x2446387867687c3 0x1722489c11f11e9 0x244434249159142 0x2466320867c922f))))) (q (q (q (q (w 0x185248dc6590556 0x1ac248ec5270a52 0x248632a891f8dfe 0x1c3c35749238866) (w 0x1952493c6fb124b 0x1e6c00b49298c7a 0x247c351479b8fae 0x1f6c16288329257)) (q (w 0x24be11182be925b 0x1962498c9250d81 0x8cc10646418c82 0x1f7c162884e9267) (w 0x9bc31a8670926b 0x1e8c10646358cc6 0x1a4419247a39056 0x149c2948616926f))) (q (q (w 0x21743db820c9273 0x7e431d86668f6f 0x199e31386228c77 0x5c42ec06304d5) (w 0xbc417680e1055e 0x26c0db493b847a 0x5cc08a81b4927b 0x25062d585e2927f)) (q (w 0x179c29485af1265 0x1672499c1f10bc6 0x251629189438a52 0x251e177806905d9) (w 0x25260f881f5057d 0x252e0ba81730f4d 0x6ea4a6c24904c5 0x11524a7c1750136)))) (q (q (q (w 0x15c24a8c31b063e 0x136c0dd49538492 0x19840fc4955814e 0x255e2d5859c8cc3) (w 0x188a4acc5130add 0x1c3c350495b89a6 0xef44afc6c112bb 0x258e28985a492c3)) (q (w 0x195a4b2c5ab0bbd 0x62c07c49678d4a 0xd824b4c29d084a 0x1bfc351496b8636) (w 0x25be111826a92db 0x15124b8c24704d5 0x14ca4b9c31b0642 0x217417849758a92))) (q (q (w 0x1ef400b485d848e 0x252400b49778f32 0x60c07c494992a2 0x5a4bcc0d5084a) (w 0x3e23d0c7ef0f42 0x14a42cd497b8526 0x91c133497d8a46 0x113a4c0c09f12ff)) (q (w 0x8aa200c4730802 0x14a42f0498383e2 0x18fc37549858a4a 0x1ac2b88518930f) (w 0x117c3e845198022 0x12c441b49898f82 0x15c2258c76b10a2 0x16124c5c25104b2)))))) (q (q (q (q (q (w 0x172a4c6c5270752 0xb7a4c7c58b114a 0xbb216fc2e10406 0x8dc1c042e184da) (w 0x264e37d85ca9323 0x4a60978129002d 0x2656147829705dd 0x1f024cbc23d04cd)) (q (w 0x1c1c316499984d2 0x7e4001865d1337 0x267e2a385c6933b 0x14a4d0c8a90b91) (w 0x18b400149a386fa 0xdb44b5462d8c5e 0x191433b82a88c5f 0xaac45485ca8c8b))) (q (q (w 0xf4431783cc9153 0x269617b830e8c5f 0x269e16182c50ea9 0x17224d4c2c50f71) (w 0x148c28b49ab858e 0x28c0dc451783ee 0x18fe31f867a8147 0x26b6034806b0ae9)) (q (w 0x26be03280670ae9 0x1a824d8c5490b95 0xe413448e191c2 0x26d612482669367) (w 0x26de2d382f70c31 0x245e18789170551 0x1b5a4dcc25104cd 0x45400b463f8c7e)))) (q (q (q (w 0x108c30d49bb8236 0x29c04b8718937b 0x1a7e383869e937f 0x1b9a4e0c5470b95) (w 0x11bc19c49c3924a 0x271622a844f0692 0x271e23a834908a5 0xf424e4c6ff0da9)) (q (w 0xe422a49cb86aa 0x107419c49cd806a 0x274620f8338939f 0x274e23784750671) (w 0xce24eac35708a9 0x80417149d7890e 0x179c14d85be93b3 0x11942e449db8bbe))) (q (q (w 0x178c11b855a93bb 0xf941f049df8bbe 0xf9605383d087c3 0xaec4f0c22f1305) (w 0x5a4f2c2bf13c7 0x1a4239cc7410e72 0x266e19280031336 0x279e308829f0b81)) (q (w 0x16720fdc1fb002d 0x9f415f49e98a1e 0x27b613e82f493d7 0x141a483c90703f1) (w 0x18524f7c50906ea 0xb0c39d49f1883e 0x7740db49f38f72 0x148c28a49f58112))))) (q (q (q (q (w 0x81402683388a2b 0x27de1b7835c809b 0x132e26583330999 0x832266c6c90ddd) (w 0xafc14b8243045e 0x9f417782f50576 0x7760ee871893f3 0x166a1f1c8ad07c5)) (q (w 0x76c49f49fb8846 0x118427449fd89aa 0x155423d85de93ff 0x177c11b85e29403) (w 0x281630c87d29407 0x164431ac63503f1 0x248421845918512 0x4cc00b4a07833e))) (q (q (w 0x21ec2744a098256 0x40c0cf4a0b833e 0x283e13e85a4941b 0x28461c283871335) (w 0x68a509c5130b35 0x83250ac2a91252 0x280c30a829704b2 0xbec1874a178bc6)) (q (w 0x245648a830e9433 0x140c28381e307e1 0x171250dc333065e 0x14fc2cd85470b4e) (w 0x10cc49884ec943b 0xfec1fb899a943f 0x122424183389337 0x275e24089d69443)))) (q (q (q (w 0x288e14a829f05d9 0x172a43dc87b09d9 0x22de2a4846b116e 0x152512c1d510e9) (w 0x289e06280c1004e 0x28a626b835508a9 0xc32515c0230b3d 0x18c1e64a2d8c4e)) (q (w 0x9f45154a2f80d6 0xb2c2e54a318bea 0x28d60ec81b89467 0x1b1a51bc621012e) (w 0x1ac46d4a39899a 0x28dc0db811b1376 0x236e310809703b2 0x16724ddc66503f1))) (q (q (w 0xf7c2c54a3b84fa 0x5b40db4a3d8a96 0x6f40e48779012e 0xb240fc4a3f8c42) (w 0x17bc3e142c9861e 0xbc430785849483 0x1702521c2290402 0x8342f38a458afa)) (q (w 0xa54521821d055e 0x101c2a0859b0b4a 0xd744fb832f06e2 0x27de289856f0c42) (w 0x1572521c5ad0ab9 0x167420a82af0bc6 0x188419c8a430b36 0x11144fc4a478466)))))))) (q (q (q (q (q (q (q (w 0x1ef43e48799080e 0xa54522820c93f3 0x153c4fc859b0b4a 0x8cc1148a47065e) (w 0x1f243cc853f0a8a 0x1f4a4fcc5130f7a 0x291e2d88a458bde 0x110c1a7859b0672)) (q (w 0x1ac3e189f913ee 0x15d42b78391071e 0x144c3de87c90f32 0x27e612689f7801a) (w 0x40422884730e75 0x19f41544a4981f6 0x192c2cf86c904da 0xb1c2288147083e))) (q (q (w 0x292439d813508d6 0x167a525c7b90ef2 0x1cc1064a4d84da 0x167c2b385b500de) (w 0x184c21440738b4a 0x1f4c2d8824d05e2 0x11cc22881490bde 0xd7c01e800d1496)) (q (w 0x13740e487bd13f2 0x5263e287c30ef2 0x6f43878649028d 0x22421981b10d5e) (w 0x4ec02882c7020e 0xf43dc800d0e76 0x6c2028c4d90f82 0xee2214c08903b2)))) (q (q (q (w 0x1ad2525c4ed12be 0x246621982a91232 0x1cc07d89a904da 0x1e6404480490852) (w 0x13643e087b90f92 0x262419f80510e32 0x1f140a484d90f82 0x170c3df89f90f96)) (q (w 0x19240e2814680a3 0xb1c21986af0e1e 0x44401e873b08ca 0x2e4122806e807b) (w 0x3d4286820d016e 0x1240f28157084a 0xf438c80738906 0x1de409f87c1067e))) (q (q (w 0x1e6402884d509a2 0x1f2c00686210f92 0xf63dc87bf13f2 0xb7414d828f0b3d) (w 0x170c01e823500a3 0x3d6256875c807b 0x1c64360807109d2 0x19dc041870f00de)) (q (w 0x159c13682a9142a 0x107c0e3859b0b3e 0x134422887c508ae 0x169c52646778202) (w 0x1bec33e85c90552 0x1abc35a870f0d92 0x1f0419f84650866 0x1de409a81010cee))))) (q (q (q (q (w 0xb1c4fc87cb001a 0x5f233bc7b90e76 0x194c17b870f0ca2 0x12b42b3819f05e2) (w 0x109c3ae859b02ca 0x1d72074c0e901e6 0x6f40e1815d01e6 0xbdc13682ee82fb)) (q (w 0x1a1433e830f0552 0x194c32c870f0d92 0x19463ae8165033e 0x3a40ae81df1352) (w 0x2852074c7b902fa 0x108c041859f04da 0x194403881910176 0xb040a5814d0392))) (q (q (w 0x1c643e287b901d2 0x52e0f2871881d3 0x1abc38786fb1361 0xcfc23281070866) (w 0x19dc16384d90f82 0x1ee44fc87cb0e76 0x134426c814882fb 0x1de42288a4901d2)) (q (w 0x1ee426c84d108e6 0x27e41af87c302fa 0x1ca074c7bf0f7a 0x1c64310804900a2) (w 0xaa2028c7c90f32 0x5260cf80739252 0x167c0b281c104da 0xb0407984270eba)))) (q (q (q (w 0x1440a5815b02aa 0x137409f81110906 0x1ee42e1800d0ef2 0x1ef41af87c302fa) (w 0x27e43df80e90f82 0x19462a4852e80a3 0x1b2428786778db2 0x10cc02f86b50aea)) (q (w 0x10a404480fb0176 0x1c643df833f03b2 0x13543e28989007a 0x5f407487c100a2) (w 0xd7c3df87cb0b86 0xf63e187bd13f2 0xaa2028c62113bd 0x14bc2a385e10582))) (q (q (w 0x1ad4364867d0db2 0x1ee431080e98866 0x41c39d417d84da 0x1f0419f817d090a) (w 0x143c028845708e2 0x1f242d6859b0b3e 0x13a20bec7cb0f72 0x1f42214c6b11166)) (q (w 0x27e43df817d007a 0x1b2c3218a0c807b 0xf4c3ae84ed02ca 0x23403783cb00e2) (w 0x71c3e184d70f82 0x136c3bc84d30f8a 0x67c24f84308d63 0x1a3c387865b0d5e)))))) (q (q (q (q (q (w 0x444459c6cb0d82 0x1cec35887189253 0x159c0288457090a 0x1ac63e485ad0b36) (w 0x1b1c2a484cd0b15 0x2341e583d309da 0x1c6426987c50f96 0x1f444c481c90aee)) (q (w 0x136c3bc84d70d62 0x135c1b084d30f8a 0xf64fc87bd007a 0x1cec0e3892909d9) (w 0x16b40288457090a 0x21ec0cf44cd8f92 0x13344c481c90d63 0x44426987c50f86))) (q (q (w 0x135c3e084db0ef2 0x135c1b083cb07a6 0x57c4fc87b90f7a 0x142266c03d00c6) (w 0x162a43dc5ad08e2 0x1b9c2a489b187b6 0x29362bb86530e1e 0x1f4452681c9033d)) (q (w 0x1de43e28a4910f6 0x1f2c3e484d909a2 0x41c0744a498f7e 0x14422b84850e76) (w 0x1f242d6859f04da 0x3a63dc87cb0c42 0x444491c923033d 0x137c0cd84dc949b)))) (q (q (q (w 0x293c0ba8778949f 0x294625c8a44949f 0x28441dc83d30a1a 0x6f422b846307f6) (w 0x67c2198435010e 0x196435386b5034a 0x1de408886770d92 0x293c3e284d50f86)) (q (w 0x1f0419f80e90fa2 0x1f1c3cb87bb1492 0x57c3dc86210812 0xf403485750a1e) (w 0x13343df87bd06be 0x21ea01ec9f90f96 0x1ba074c5ad1426 0x9344f641a580e2))) (q (q (w 0xf5e1eb84ec899b 0x2ea43dc27d0b3d 0x70c3ae49f980e2 0x1b3c288852e9493) (w 0x294e266803c949f 0x16d42d8898b0619 0x23f413e859f05da 0x294c03487bd0f32)) (q (w 0x291c2cd403d807a 0x294e2b287c311fb 0x159c17a403d807a 0x29563de88ab0b4a) (w 0x16c452bca410fa5 0x2954070859f14b3 0x1e643de803d002e 0x2956183875c807b))))) (q (q (q (q (w 0x296e25584ad0fa6 0x13a4502c4ab140a 0x71c13e87b91252 0x188426d87c30ef2) (w 0x1efc43d817c94bb 0x10743e2873b14ba 0x14422b89d7090a 0x16b4074859f0f82)) (q (w 0x14619987bd0f92 0xae40e482c11229 0xbdc4c5820d0436 0x167c17685a70b6a) (w 0x1e64507827d0ace 0x2812074c7790f92 0x24a4274417d894a 0x5f4502c1c91253))) (q (q (w 0x262407487b9148e 0x1f043e187790f8a 0x188426b84db09a6 0x7243bc40e98fa2) (w 0x13443e284d914bb 0x13a451c858a94bf 0x16c40be854907b6 0x18842bb85ef0fa6)) (q (w 0x298e1ed84ea94c3 0x19dc36486c702fa 0xcec523859b0a1e 0x11ac39d812308a2) (w 0x1f1452f8a6108ae 0xf431084d10f86 0x1a5c1924a5f8f7e 0x29860ab873a8d2f)))) (q (q (q (w 0x139a532c143037a 0x19dc36486c707b6 0x291c310817d067e 0x1f0c523859b0a1e) (w 0x13a2533c7bf0f82 0x26245334a499492 0x291c2cf4a678fa2 0x23f2534c7c304fa)) (q (w 0x202535c6770a1e 0x2f4286825b0976 0x20c38c81e5007e 0x28441dc83bf07a6) (w 0x118c23283fb0e76 0x1ad4219843508ae 0x44453586c90d4e 0x1f0c3bc8a690f72))) (q (q (w 0xcfc53387c509aa 0x3a43df8a5f0f82 0x1e5c3dd80510fa2 0x188420483330f8e) (w 0x1f2c01e8019000a 0xe42a0401994a6 0x804521853f00a3 0x144c2cd85b10b0a)) (q (w 0xf400c80e98666 0x8042ad40198f92 0x188c2f286250b0a 0x11c42cf844f0562) (w 0x15d201ec3330b5a 0x165415c42b18a1e 0x91411582e30aea 0x49450485850402))))))) (q (q (q (q (q (q (w 0x16d420f85b1089e 0xccc3de87c90f32 0x91616588b68457 0x21ea2dac1250e75) (w 0x643e4803d0456 0x277c3128a44807b 0x2ea353c7c90457 0x18a41f9814d029e)) (q (w 0x1794517806305b6 0x96412d855b05e2 0x277c31285850402 0x159c06e801704ee) (w 0x11c42cd859f089e 0xac20a6c3330b5a 0x1f242c288a704aa 0x1bec4d485c6829f))) (q (q (w 0x143c29786d30e1e 0x16142a482550aea 0x107c2d8844b0676 0x1f2c19987c90b4e) (w 0x14bc44085ca8563 0xcec2f2c7cb0a92 0xf42504c2c708aa 0x110400b8135013a)) (q (w 0x11cc39d8a0901ba 0x1ee43de879908ae 0xac42cd850f0b3e 0x28264d485e48883) (w 0x68a517c44b0676 0xf4c27283cd0106 0x196438786e70b16 0x19dc29786c90da6)))) (q (q (q (w 0x1de43e585770a92 0x28bc235873b023e 0x112c227833b01f6 0xac42cd850f0882) (w 0x1f243de814d0fa2 0x110600c803d0f32 0x1bb433d89a90551 0x1ee42a4852f0dae)) (q (w 0x14ba272c0fb0f96 0xcec272465991b2 0x1f144e989c50896 0x167c287826d0882) (w 0x5343e882b10b36 0x1ef43e48799007a 0x277a01ec0190666 0x22aa0a6c6290902))) (q (q (w 0x23438c42b18f7a 0xf44523859f0562 0xac600c87bd06c2 0xac2220c3e90e31) (w 0x263a01ec7c3007a 0xb1c158c54907b6 0x9f439d85770f72 0x11c43e2859f0fa2)) (q (w 0x115c4e9841f08e6 0xccc3de87c90896 0x115c11544e58f96 0x41c0e88a1e8cf7) (w 0x1cec24286a691b3 0x1ee41ed833f11b2 0x1f2433d87cb0b5a 0x1f1233dc27d0b5a))))) (q (q (q (q (w 0x16b42cf867b029a 0xf6c32c414d8f92 0x1b2435a467b8a92 0x166c287867a931f) (w 0x27162bb833f148e 0x1f0250fc24d1155 0x2822517c7d1138a 0xcfc523859b0a1e)) (q (w 0x53a504c7cb0f7e 0x21ec19985a70b62 0x5343e8833f1412 0x1ef41af84e50f82) (w 0x1f2c3e1803d0f7e 0x2944282414f8032 0x162c1e9871903ca 0x14bc369870f0dce))) (q (q (w 0x166c28784570a92 0x53c232873b148e 0x1f143e8833f0aee 0x13943e0814d145e) (w 0xf43df87bd06be 0xf600c87cb0f86 0xd7c06e8391002d 0xf20a6c44b089e)) (q (w 0x22942c5403d94a6 0x53e3e58549117e 0x1396365868d1431 0x19fa452c1bd036d) (w 0xdc227467f8d1e 0x18ac3114a098896 0xf3401983c8945f 0xd5c01783d094a3)))) (q (q (q (w 0x4cc22a4a5393aa 0x19ec163833b0f72 0x1f1439d87d10562 0x274c23984710f7e) (w 0x1f245048a5308ae 0x188a158c3330f7a 0xcec32c4a5f8c4a 0xf4c1f9809307a2)) (q (w 0x1efa1f9c54914a2 0x297c3e883f3138a 0xac43e083330f8a 0xf42d8859b0a1e) (w 0x199c2bb80190f96 0x1f0c52087d30032 0xf42b288fc807b 0x1394274403d8f86))) (q (q (w 0x53e1ed814e8563 0xfce2c58a3909cd 0x290c2a082b50451 0x8042c244e58a26) (w 0x64199844f09ca 0x107c3cc87c901d2 0x144c2cd85b10b4a 0xe444634019807a)) (q (w 0x14fc2a0835d0452 0x80412a8a430aea 0x1ef400c85850a26 0x1e643e480e90666) (w 0x144c2cd85b10b4a 0xd7c2254019807a 0x29441b0403d9412 0x25c52e40e98792)))))) (q (q (q (q (q (w 0x15ec52243618e32 0x64272c3390793 0x140a00cc7c90f7a 0x188a2b2c62908ee) (w 0xd44c148c78c52 0x1ee247ec2b90576 0x643e1498384fa 0x105420c822a8033)) (q (w 0x1ef43e483c90672 0x270c216422b8032 0x270e1ed833f0b16 0x13b416080fb14c9) (w 0x1acc36285cb0862 0x162c37586ed0e02 0x1efc07483d30e03 0x10543e089891386))) (q (q (w 0xf2419c83ff0836 0x1f2411587d10a92 0x641fa85770f7a 0x1a9a115c7c50f96) (w 0xf2600c8419082a 0x229c2f2828b0b51 0x1b3c37a833b0a22 0x1a5404986bf079e)) (q (w 0xf7c1ee83250e32 0x1f1c3cb87bb07a6 0x5c2f787010f96 0x15244e187bf0722) (w 0x1e641e487d11312 0xfd42bb855f0b1a 0x105420d84030812 0xe8c19c83ff0f82)))) (q (q (q (w 0x1f2c00c87c90f7a 0x67a115c7c50456 0x8ac3e143c98222 0x1a9e2bd8a568457) (w 0xce44eb841913bd 0x8ac35387018c52 0x27163e487bd0032 0x1a42519c6fb1465)) (q (w 0x1a4619286cd0e0e 0x140c521c6271489 0xce420a84170f86 0x8ac35387c90f7a) (w 0x118c3484a658032 0x196421683850a22 0x11043df833f0772 0x1bb438786b30d42))) (q (q (w 0xf4c2c586eb0dce 0xffc3e187c114ca 0x152435383390812 0x1f243e387970f76) (w 0x15dc2af858d0f7a 0x1f44115801907ea 0xce2115c7cb138a 0x1ef43e483ff0d4e)) (q (w 0x1afc37a44418032 0x271619285a90d2a 0x17142e583dd0516 0x1b9c37d8a3d0b16) (w 0x23041064a3d8a92 0x1ee418089eb04fa 0x1abc21880fb0222 0x15f430c8a3d0e1e))))) (q (q (q (q (w 0x136c3bc85ef0fa6 0x26242a489c30f7e 0x105c3e189df0fa2 0xce420484150832) (w 0x1eec22087c10d4e 0x1ef43e487c70f32 0x641fa85770b1a 0x110611586210f96)) (q (w 0x18841e9814b0a19 0xf541ec86909183 0x1b9c33b858b0a22 0x1abc35a870f0d92) (w 0x157c3e387970f76 0x162a33bc5490aee 0x23041dc46b59182 0x1ad4373870f0d42))) (q (q (w 0x43c085873b1422 0x10b421a846308ca 0x105c3e885490cee 0xce43808409082a) (w 0x1f1c3cb87bb0d4e 0x15dc2c687bd0f92 0x1de43e1801907ea 0x134c3df833f09aa)) (q (w 0x11043e284d10f82 0xaea085c7cb0456 0x8bc2f3410f81be 0x11062a885410457) (w 0x19de2a8821d0a81 0x1a9e2d782730b39 0x105420b8a170c31 0x18942bd85ab0672)))) (q (q (q (w 0x1f243de8019148a 0x28ba380c7c30f32 0x1ef43e483390af6 0xd72460c4df0e02) (w 0x150401c80170722 0x9542ae85750a7e 0xd641144a178402 0x83429f854104e6)) (q (w 0xd6450f4a3d8aba 0x299e289853f14cb 0x14fc2a0803906b9 0x87c1ac854494d3) (w 0x1512535c391002e 0x15d4533823314ca 0x144c51e8a6b0a26 0x1bb4359842c947b))) (q (q (w 0x162c2a286eb0676 0x29a42a3855d0466 0x285c51e87bf07b6 0x10643e089890b3a) (w 0x1e64460840307fe 0xfd42bb87bd0f92 0x1c0408585130032 0x14fc46685448dd7)) (q (w 0x1ef43e484e49183 0xd6450f8574919b 0xf0e28987bd0786 0x29a41ed85470b15) (w 0x10642ce83c30f7e 0x1abc38786e7119a 0x110c3e08989085a 0xfd42bb87bd0dd6))))))))) (q (q (q (q (q (q (q (q (w 0x1c04460833b0032 0x1f0c3e4810b0a26 0x1f241ff84e48787 0xbba272c0190f7a) (w 0x16742e086eb853e 0x101c2bd80e301ca 0x139400c87bd0672 0x1c0408587c90a26)) (q (w 0x285c3338584919b 0x1e6446683330806 0x1f1427280190f7a 0x42c3e485130786) (w 0xb9430c48cd8e02 0xe4c2c2859d0aea 0x101c1998419082e 0x157400280070402))) (q (q (w 0x18842698a6906ba 0x643de84e5119a 0x42c28987011182 0x1f0c1e187c50f92) (w 0x18942d586148033 0xf0e12685708217 0x1f0c2f78a5f0fa5 0x1c060e484ea89cb)) (q (w 0x59439d81010d61 0x1d7422b847f0386 0x16ac08584c513be 0x23363e485ef0fa6) (w 0x17bc3e985ab10f5 0x1f0c1ed88cd0f72 0x135c3e287790f7e 0x139431084d109b2)))) (q (q (q (w 0x1f243de83390032 0xe2c44580e8919b 0xe2c074488b8f7a 0x10b250bc33907c2) (w 0x1a843578877093a 0xf6c27386c10e1e 0x1f0c3e287bf067e 0xe9c25e845701d2)) (q (w 0x42c4ef84a50742 0x29043e986250b56 0x1f043e487bd0672 0x23363e58019119a) (w 0x18dc2a586bf149d 0xfec00e80031336 0xef42168433070e 0x1b6435086af10ee))) (q (q (w 0x1b1c36086c90e1e 0xe1e1ed833f09ce 0x1c622a5c2330ab5 0xfac38c499b83c6) (w 0x167a51ec4570a06 0x1cea527c5af04e6 0x139a532c4330206 0x15c2533c4331262)) (q (w 0x185c2cf83a105ca 0x29043e985ab0216 0xce400c88cd0c42 0x1252466c7c90f7a) (w 0x29ae2258455024a 0x1f0a536c6950649 0x143c2cd4a6f8956 0xa542e04a718b4e))))) (q (q (q (q (w 0x188a539c59b0b4a 0x157c3de8a1f1456 0xe2c5298a758ae2 0x1f243de83390032) (w 0x139c24c887694a7 0x1bfc36086a314ef 0xf6c36986d50e1e 0x53c36e857894f3)) (q (w 0x166c36685a70e0e 0x1e5c3dd850f0a22 0x15e62af858d0f8e 0x1f2c2a48a790a5d) (w 0x22ee36088ba8dbb 0x5c1c7c38f0785 0x11541e1c1230232 0x12542bc86dd0676))) (q (q (w 0x294c3df803d08ae 0xe5c00c87990f8a 0x1f443e487bd0672 0x199c52087d3119a) (w 0x1b72529ca410fa6 0x29ee3df833f0af2 0xe5c3e589891116 0x222e3e087c30fa2)) (q (w 0x143c2d282e50add 0x169c51e8a7d914e 0x1efc30a861b067e 0x1f1450b890d0c4e) (w 0x1f0c52987c11116 0x1f2c00c8a410fa6 0x1f443e487bd0672 0x119c349488b919a)))) (q (q (q (w 0x1b9c45d858b08d2 0x22ee2a487c70f76 0x169c27388b50b89 0x285e30d8617094a) (w 0x1a2c4f589a9061d 0x1b1c0cf86c901f6 0x1d7427381650386 0x285c17b830714b6)) (q (w 0x15242bc8531041e 0x1c3c36986530fa6 0x1f2c2af83db1176 0xcec1e184508af3) (w 0x1afc36785110a5e 0x119c39d83250d2a 0x15e422b846b08d2 0x1f1c3cc87970f76))) (q (q (w 0x1b4c2a4858d0f7a 0xe5c1ed88bb0e1e 0x1f0c2f7855f0f96 0x135c3e287790f7e) (w 0x18843e884d109b2 0x167c17286168787 0x12942628a488af3 0xc1c52d8a488ca7)) (q (w 0x1bfc36186530c36 0x15e42d385c50dfa 0x136c1c587790ae2 0x1f4c53d86210a92) (w 0xe5c3e589890bde 0x15e61e187c10fa2 0xc1c3ae81c10591 0x14bc369870f0d0a)))))) (q (q (q (q (q (w 0x1afc33286cf0a22 0x118c22d83250d2a 0x186c2d382f714fa 0x17bc3e9890d0c2a) (w 0x13543df8779067e 0x1eec2bc87c509a6 0x157c2c687c70f2e 0x1f2c3e88549072e)) (q (w 0x222c1e187c10c42 0x1f243de8339119a 0x1cea164c7c30032 0x115c235844f0232) (w 0x5a40478016864b 0x1c640b581290372 0x73c47887790eba 0x1ef43cc81bd0392))) (q (q (w 0xb5444b41298856 0x15e60b28a548787 0x841fd83f71421 0x14d41dc842d0a9a) (w 0x1b6435086af0a5e 0x1b1c36086c90e1e 0x153619f84e714ce 0x1d72329c96109d9)) (q (w 0xc141064665947e 0x185c20e82911406 0x1e642f787d30216 0x16b42cf80190f92) (w 0x1a5627286210592 0x1f0a357c1110551 0x11bc01e46958d2a 0x1c6451b873a8dfb)))) (q (q (q (w 0x13a4219814301f6 0x1c3c37686c10d66 0x179429786d30dae 0x1b720a1c7cb0a92) (w 0x1ee2369c7cb067e 0x189c3e28a051462 0xb2c0e888b68daf 0xcec1e7873b07a6)) (q (w 0x1de40a1809711b6 0x1f043de87990dae 0x1f2c31387c50e32 0x129452d861c8287) (w 0x262436987bf0286 0x17bc3e986270f8a 0x1f4400c859b0a1e 0x50e3e086230d2a))) (q (q (w 0x15b4369c06d0725 0x291c0a146d78ade 0x19443e541438592 0x26a416585b48ddb) (w 0x28240a68a748b6b 0x643de8799007a 0x1f4c2d8859f0286 0xc3a0a6c2c90bde)) (q (w 0x74437fc5cb1142 0x187439d82f70596 0x53422b841d115a 0x16c431387c50a92) (w 0x1f240a185ef0fa6 0xb2419980190f7a 0x188c3e586950fa2 0x21dc4b686d48287))))) (q (q (q (q (w 0x50c3e1414d8dda 0x1b5625c86148287 0x1b54522488b8b62 0x1f0a36ac6210f86) (w 0xcfc2cd850f0dba 0x1b543e289890f96 0x1b563e087d10f7e 0x1d740e189291305)) (q (w 0x1f4c30a84a50986 0x1de43e289890bde 0x1b5426d84d30f86 0x1a540a186210b3e) (w 0x29643e080190592 0x3ec22846d58592 0x196c376819f0676 0x1b2c364868f0db2))) (q (q (w 0x1d740e184eb0d8e 0x130c2bc84a5083a 0x17bc3e986170c2a 0x291c3bc87d107b6) (w 0x1efc3e186d70a1e 0x134426c84d70f8a 0x1a540a186210daa 0x643de82c90666)) (q (w 0xb2648686148287 0x22aa32dc33f10ed 0x1a5646086d306b2 0x16942cd83330b5a) (w 0x1b1e3de87c900da 0x2914369c6270c35 0x1b1c19c83a10f86 0x15b417287bd0f92)))) (q (q (q (w 0x50c4ac85130b4a 0x151c2e246c78032 0x1f443de8a691312 0x1b7606e80168dab) (w 0x1b43de87c90d29 0x22861aa844a8d2b 0x256419985ad0d29 0x144c2b6859b0b4a)) (q (w 0x3d234ac1430032 0x38406b84e7032e 0x1b541ad8017064a 0x1a8438786c10df6) (w 0x1f44460833b10ee 0xf6c3de87c90f32 0x1b7422740f58f7e 0x173c2a08a69139a))) (q (q (w 0x1ef407a86230ba2 0x1694172859b0b4e 0x186c52240f58f32 0x25642d282e50c42) (w 0x1a5419c87c30742 0x144c2b687c90f7a 0x1f0c07a81430032 0xce41d0838b074a)) (q (w 0x1f2436387c50d2a 0x15b403683830f7a 0x640a189590a26 0x50e107853081eb) (w 0xef22e7c9270859 0xd415c46958676 0x1ac1c946a18576 0xb22363c57105ea))))))) (q (q (q (q (q (q (w 0x1b5652282c98c4e 0x1ef43e483390832 0x1b763e180f50032 0x235a28bc3210a2d) (w 0x35c4bd470f8462 0x14560fb85148f33 0x101a114c1f10451 0x14a42de4407863e)) (q (w 0x16fe29485be8b7b 0xd721b1c31b06c5 0x7d4141435d8636 0x93e0f9824e8507) (w 0x8b21c9c31d0725 0xc6c1af422d83e2 0x16ee29485ba86bf 0x1702466c52911a9))) (q (q (w 0xc741ca45c18a52 0x160e2938582872b 0x1562469c31d11a5 0x14942ab45598a4a) (w 0x156e292855a8aaf 0x16122aec5250ab9 0x135c48545858a4e 0xf9626d83e491ab)) (q (w 0x159246bc42313cd 0x14842d4456589a2 0xe2618a83888b53 0x842137c1ed04dd) (w 0xc5c1fe421183d6 0x84e0f5821287fb 0xd121a3c313068d 0x7bc28843458626)))) (q (q (q (w 0x100608c84008a23 0x271a46dc4d713a9 0x13544fa48f189a2 0x24a625d8a1a9217) (w 0x14622c8c5210b21 0x7f449d451983ee 0x236623088d89277 0xa2a6c45f0a99)) (q (w 0x18e400146378c6e 0x18c631880028c73 0x7e2001c6330005 0x197c0fc46338cba) (w 0x7e633181f88cbb 0x17da32fc70b0bed 0x1b2432545f78e1a 0x1936347864c8c97))) (q (q (w 0x1a62331c7070d99 0x1c1c334468f8e0e 0x1976384865c8cd3 0x18c234cc6f90d55) (w 0x1b9400146318df2 0x7e637281f88007 0x18da34ec6bf0d39 0x1afc53646378d7e)) (q (w 0x19b6341866c8d57 0x18e233ac6830ce9 0x7c400b46398d06 0x7fe0ff801683e3) (w 0x5a0fbc1f7002d 0x7d400b41f383e6 0x7f60fe801683eb 0x5a341c79d002d))))) (q (q (q (q (w 0x1ec400b46bf8eee 0x1b363ad80168d93 0x5a372c7b3002d 0x1c5c00b46f98f5e) (w 0x26004820c802f 0x832007c00f0419 0x1e7c10640138026 0x146c18c8510841b)) (q (w 0x146e19085148a23 0x7da383c52911ad 0xc4434141f78642 0x8363fe820c8d07) (w 0x1b2235fc77f0d7d 0x1d8c36646c99012 0x1b9640686e48d9b 0x5a37cc8050df1))) (q (q (w 0x7b42c840178e3e 0x146603485188b23 0x643e487bd0da9 0x118c22d86aa8dab) (w 0x1f0c521862288b7 0xee42c386b48e13 0x119447d86e90e76 0x1bb445386d91392)) (q (w 0x1f0426987bf067e 0x161e3e5854909a2 0x14422e7c5cf117d 0x115c22d85870d9e) (w 0xcfc3dd87c70b9e 0x13443e084d30f7e 0x1f4c2d587d10f96 0x15b41c183a10bde)))) (q (q (q (w 0x163436a85a70b26 0xe5c1fa80190abe 0x1c2407a86dd0f86 0xd6446388c08b0f) (w 0xce4201839303e6 0xd6c20346b580da 0x7c236ac0e503ea 0xbbc2a080e30072)) (q (w 0x1704101829f0aba 0x18a446086d50b3a 0x1ad419986230c4e 0x1b407a87c90f7a) (w 0x64289856d12b2 0x94400946b58b0e 0x175c466829b0da6 0x151411982290576))) (q (q (w 0x37c072835d0b3a 0xccc1d08407000e 0x13442698a690726 0x25642b6806d0d6a) (w 0x6407a85870a26 0x25da2c3c7c90f7a 0x17d43e146b582d6 0x161e2c386dd8f9a)) (q (w 0x7d2384c03306bd 0x1672385c00f0012 0x1c5e203870d81ca 0x1d6e00380df13c9) (w 0x93a3bbc2510619 0x1e7617a82ef04a2 0x10c231bc6370ce5 0x172a339c5c9124e)))))) (q (q (q (q (q (w 0x5941e4479f913e 0x1ec620b89fa8f5f 0x10662ce84190b49 0x160a3d9c9670341) (w 0x1f323fec61904b2 0x5b417748a78bea 0x249e19d88c091af 0x2586096812703ed)) (q (w 0x93a4b6c0df080d 0x78c284497b928e 0x1ab24e3c4bf07d6 0x244bb49cd8c72) (w 0xb8a4eac00f0026 0x27964f582bb043a 0xaea4f3c26d13d1 0xae24f4c27f024e))) (q (q (w 0xfd421849f58a72 0x28161ad897693f7 0x1152508c103140d 0x1f0a50dc12f06b6) (w 0x28f63e78a318be6 0x41c3394a3f8b0e 0x221e443830e8ce7 0x23862c588e10771)) (q (w 0x1862520c19f0ef1 0x9542c24a43860e 0xb2c5304a458aea 0x1f2a523c2c10b6a) (w 0x5943ae4a499182 0x2956083843094a7 0x19ca52cc03103e1 0x26dc2e44673858e)))) (q (q (q (w 0x1a34530c6fb061e 0x6e2536c6b7124a 0xcfc5244a75811e 0x1852524c7c90676) (w 0x1d6a3fec5b70ffa 0x35407b475b81ca 0x115253dc199032a 0x1f244ea4a7d8066)) (q (w 0x129452d861a93ab 0x1f2c2898a4894ff 0x3d41fa842d067e 0x93450288c09503) (w 0x643e489590a26 0x291a502c0f5080a 0x285c2e5861512d2 0x1f2c45f85490b4e))) (q (q (w 0x2a043e08405140a 0x1b043618925113e 0x643e883db09ce 0x1f3400c8a7f01ea) (w 0x1f4c3e187bf0bea 0x1f0c3e285f30f9e 0x130c262833892d3 0x15e43ae861b142f)) (q (w 0x291e3e487bd02ca 0x47c22987090371 0x1aec2514a8189b2 0x220c0d086ed076e) (w 0x22ec0e48a47110a 0xf6c3e58a810ef2 0x1f4c3df87d1140a 0xce41cb83f50032))))) (q (q (q (q (w 0x1f243e680f507fe 0x1aac36785110f7a 0x3d41ff8339072e 0x1f243de85f50f9a) (w 0x26243e187bb0f8e 0x11ac39d846708d2 0x2a0651887cf0fa2 0x1f3c53f8019114d)) (q (w 0x25a45188a811507 0x25a63e987c30f8a 0xfcc2e5828b0cc1 0x28143e588bf0a92) (w 0x105419c848f072e 0x1f3c2fa87cd01ea 0x139c361889f0be6 0x1e5c3e387c90f7a))) (q (q (w 0x1f141ed84570fa2 0x123c2f98a82891f 0x123e3e987bf0f8a 0x25a2330c41d13e1) (w 0x1cea247c7c3091e 0x744187496983a2 0x744094873a93e3 0x28c61a7853e8253)) (q (w 0x15b2540c51314e5 0x249c43b4a838a26 0x15b436b8383065a 0x4a2542c3b30a26) (w 0xa2c2d44a878c42 0xffc2cd4a898b96 0x2a242e24a8b8b62 0x2a362d9859c9513)))) (q (q (q (w 0x7431c4a8f84e6 0x761de83b900b2 0x10b421980cd07f9 0xff400e86ac9523) (w 0x762168433019a 0xef41dc80590711 0x3ec08f8a4080b3 0xe261ce8692819b)) (q (w 0x13a21cec5490b16 0x112a520c30f11f2 0x3d41a7889906f6 0x2a5616882ba9527) (w 0x226254bc5a70b39 0x10b42c5833b0a8e 0x1b043628925130e 0x15141b885409533))) (q (q (w 0x27064e085429537 0x2a762cf861105dd 0x170254fc3db1495 0x15343e54aa1853e) (w 0x166c30086d68a9b 0xcb43de85130c46 0x22d45444aa381ea 0x17cc24b83f709ce)) (q (w 0x296c2734aa58bde 0x169c2bb86c30c3a 0x10b42e789c3123e 0x144433186f3154a) (w 0xcfc2a48a790a5e 0xecc1ed8aa30f96 0x17bc3e985f30f9e 0x173e3e185f50f9a)))))))) (q (q (q (q (q (q (w 0x247c35286c314ed 0x1c32379c42d0d66 0xcbc36b84070c02 0x144c3118a49065a) (w 0x17cc3e783b30f7a 0x17d43e685ef0fa6 0x173c1fa83db0de6 0x1f044c487c30fa2)) (q (w 0x1c3419f87ca8e1b 0x173c1fa83db0de6 0x1f0c4c487c10fa2 0x143c289854c8b9f) (w 0x1f1c3de86d714fe 0x1f0c1d987970f76 0x287c4fb454d8c42 0xa044ea821f12ee))) (q (q (w 0x144c2d28a9b04ee 0x1962386c0f50f7a 0x53c19f854914e2 0x15dc2be870d0f96) (w 0x3d419683db0a9a 0x3945468012829f 0xcbc36b84070afa 0x22645248553065a)) (q (w 0xcec19f87cb0a26 0x53c1fa83db0de6 0xecc3e487bd0b9e 0x1f3c4c487c10fa2) (w 0x1f342f787d30be6 0x166a0a7c7c30bea 0x15362898a850c1a 0x1f2c1c383850cb5)))) (q (q (q (w 0x139c360895d0a9a 0x1f1c3e487bd07b6 0x26243e087970f76 0x17bc3e985f30f9e) (w 0x12943e185f50f9a 0xe8436b4387829e 0x2a622a6c5131506 0xcfc3e5854d0aee)) (q (w 0xfd41ed84e70de6 0x1f041d987bd070e 0x1f342f987cf1312 0x53c25287c30bea) (w 0xe1e1ad8452829f 0x1bdc43983231511 0x172c145863b0dc6 0xfcc361889f117e))) (q (q (w 0x67a145c54909ce 0x9b415443238cf2 0x1ee416382a88b9f 0x53232cc26d04fa) (w 0xa2c1f985630ac2 0x15241ed87970f8e 0x227c54443f38f96 0xe7435586e90dea)) (q (w 0x152414584a9094e 0x14441c286908ac3 0xf6c2a4867b11c2 0x70c451830e8ac7) (w 0xbdc183875d1352 0x19ee30a861b0b4e 0x15c428783830299 0x9342b185770dae))))) (q (q (q (q (w 0x112c50489770676 0x158422b8467064a 0xcb41b287cb07b6 0x1f1c3de80f51526) (w 0x1f0c1d987970f76 0x292a0a6c7cf0f9a 0x126453f833d150e 0x1eec3e3828b0ac2)) (q (w 0x1f4c2fa85f30f2e 0x25da348c3db0bde 0x158a1c7c123071e 0xe3c229833b10e6) (w 0x11ac355873b0dc2 0x1a4422b846908ce 0x6419c87cb072e 0x1f1c3e487bd140a))) (q (q (w 0x53420283ff0f76 0x17d43e687d1029e 0x1f0c2f987cf0bde 0x16cc13b859c871f) (w 0x154c2be89d50d23 0x144c1a788990dae 0x332371c32d0f7a 0x652271c49b09c6)) (q (w 0x1c640b88071060e 0x13ac0de81cf0eba 0x1bbc32188f709c6 0x1f4c2bb858b0de2) (w 0x166436b44e38bde 0x93427186c78d8e 0x1ef422983e312ee 0x10142fa87cd0f92)))) (q (q (q (w 0x115c3e185f30f9e 0x1b1a374c46b0e76 0x158c4bb8577049a 0x119c374833b06a2) (w 0x1b8c3e585490ac2 0xf6c1c7832d06ca 0x1f1c3de814d080a 0x1f441d987970f76)) (q (w 0x1f4c2f987cf029e 0x1f0c2fa87cd0bde 0x275454a81e6829b 0x16cc18283070cf6) (w 0x185430d85490b2e 0x6424784450f96 0x137c3e880f5140a 0x13643bc86210fa6))) (q (q (w 0x19ec271897683cf 0x1f4c08c81250246 0xe3e235873b0bde 0x20c28881430075) (w 0x126435583bb0d9e 0x25742fa85f30952 0x1f1c02387011106 0xbb20a1c3650f76)) (q (w 0x188452d817d0b2e 0x50c4bb824d0e02 0x162c37386ef11ee 0x1f342f987cf0aee) (w 0x1b5a247c3db0bea 0x101424786150b26 0x1de431087bd08a2 0x1b8c3e5832d09b2)))))) (q (q (q (q (q (w 0x17bc3e985f50f9a 0xecc3e185f30f9e 0xaec11789d4891f 0xc142ca84e393d6) (w 0x186c36b867b0b66 0xcec2b185770c2a 0x11ac39d838f091e 0x15242b0845708ce)) (q (w 0xcb41b286e30f96 0x13643bc83db03ce 0x1f1c3de814d0c42 0x1f441d987970f76) (w 0x17d43e685ef0fa6 0x53c3e185f30f9e 0x79e2c98616829b 0x5940e188850199))) (q (q (w 0x1cec08f87791176 0x115c235875d08a6 0xce41458397098a 0x3d450283ff0f96) (w 0x1e5c3e387c90f7a 0x1f3c3e687d30fa2 0x5c417840cd894a 0x25dc247c24d071f)) (q (w 0x112c39d840507c6 0xc1c145845708d6 0xcbc37184c90f96 0x1f243de80cd065a) (w 0x1f0c3e887970f8e 0x1f3c3e987cd094a 0x1b8443940cd89be 0xe5c34985628ac3)))) (q (q (q (w 0xfcc19c846908ce 0x3d450283ff0f96 0x1eec3e387c90f7a 0x17d43e685ef0fa2) (w 0x123a2b1c5f30f9e 0x1014192467b860e 0x13241f9867b12ee 0xcb419786e306a2)) (q (w 0xf6c066833b0ac6 0x1f4c26f87d10766 0x1f3c2fa87cd0bde 0x12940a787c30be6) (w 0xedc25140cd829a 0x22ec44286bb0342 0xce43e583db072e 0x291c1fa83ff0a9a))) (q (q (w 0x3d400c85630392 0x1f441d987c90f7a 0x17bc3e985f30f9e 0x12943e185f50f9a) (w 0x13643bc8621029a 0x25da192c14f019a 0x39a1dbc1230232 0x25dc455816f01d6)) (q (w 0x1cec1db845106a2 0xf6c145845708d6 0x1f443cb87c70f7a 0x1f3c37187cb094a) (w 0x123c1d9814f0be6 0x13242f787d3060e 0xc9419784df065a 0x1f0c2fa87cd029a))))) (q (q (q (w 0x79e0f386d6876f 0x1bbc39d88f70285 0x162c233846b0dce 0x15dc1ed85490516) (w 0x110c222897703ce 0xc1c24783b7080a 0xcbc37184c90f96 0x13643bc8325065a)) (q (w 0x53425280cd0c42 0x17d43e787d30f9a 0x53c3e185f30bde 0x1e5c3e387bd09be) (w 0x1c62066c7d10766 0x536281814387da 0x53e22b848914c9 0x79e1c9800d080d))) (q (q (w 0x16120a1c1430b0d 0xa2e2ba856d0486 0xae2192c24305e1 0x41410843b784fa) (w 0x10cc299866d020e 0x144449288830da2 0xb2c2e585e50df6 0xcfc082c7cb0a92)) (q (w 0x1f0439d88990f96 0x11d4244836f06f6 0x1f340a1850b08ae 0x1f0c2c687d10bea) (w 0x1f1451e85870c4e 0x108ca57019a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,80274013634694),(12,1094505017351143598),(14,3813882065134267505692918882532686877061300258),(17,9482765999298917818474),(30,569519521424225367597751271618),(38,7822338328240803946633),(40,1044962122311196807),(44,827043686533867342118183862342),(57,1292563883072307222),(81,8191286701821508370567),(102,136351119581263),(116,569519521350406864455985594562),(122,1094503916161794222),(130,4665385048547767888264815855583257),(133,1139547611231781084),(135,950360688727310483),(137,129204093173790),(148,999917326453973025),(161,133605763981486),(164,16926990841650492131721238),(165,123706736386201),(166,77379554490089514531889326),(167,846818996955345678100475723807),(189,133603280543891),(190,9445831939712390766683),(210,61057026490673648194666635),(238,123706736386207),(243,7896161342680993464523),(248,873790146729820294),(249,873792345753075846),(250,873796743799586950),(251,124804368777350),(252,220458792681506),(253,873791246241448070),(254,873793445264703622),(255,873797843311214726),(262,107214464712872),(264,1117014765056819279),(265,161635054706694),(276,819750800968704134),(277,9445854489604351402151),(278,1035927981128999046),(290,4464575989931013570585),(295,1053937981860438154),(311,1378164161628233746),(321,1089971177462849682),(325,1135036313881903306),(344,37782510945687009350647837),(356,76473561164708137047490754),(367,136351858475160),(368,12617859123),(401,29319845686869884500394006),(402,129205234147482),(418,12027664488512367419398),(419,12027736546106405347334),(430,963883583378350214),(431,1035941177416278150),(432,932340789974671393),(433,1035945575865442438),(451,8523395679932774531207),(452,307042076882518961542083969090),(455,103365502804107),(457,113263389532298),(458,128656552321162),(462,500916249595990120877827675837286534676546),(475,133603012305062),(481,1121529910160203926),(484,10551929453568162258970),(491,12986944725439193096224),(496,8412728724089973891266),(497,564567761230140812156959137927),(498,932356186829086879),(510,12470512453668838203410),(512,999917329071677587),(515,117661972979858),(524,133605831123122),(532,1544788004676763680),(544,9445854489055267061929),(557,122408203798455938494070850),(583,129205234016395),(600,1135030261869445213),(613,138553499295900),(614,1094503914349478027),(625,73448995860665501199204502),(626,16711925934),(648,194621209395299),(650,128658297348290),(651,16242229475),(652,8929287106547042967691),(653,15705358563),(677,1049465172316979367),(678,73450951463264434129584322),(683,136355080093896),(684,136355080093864),(685,128108541313192),(686,136355079848104),(688,1819522426494337100),(690,1121520017039089872),(700,9334903777290224918555),(705,130307833036972),(706,138554371571884),(707,133605763907758),(712,7852154898),(724,13724936101522781667380),(730,968369587530702905),(733,1135043461982863540),(734,1117027414004367540),(735,1135041812513849524),(736,1135043461982617780),(742,564567761303963822196887404686),(743,1396214294534086678),(763,1837536825339363418),(790,14351864145614343323654),(791,69521425946094037854437510),(792,14647012050793696149510),(793,213311967100962),(794,4206308037359239970834),(795,11326598117525976858630),(796,15089733908562725388294),(797,224856839192610),(798,3449143),(799,2941239),(800,3514655),(801,3547423),(802,1860017436120989718),(803,113811198918815),(805,3514649),(806,3547417),(808,1612355193965133894),(809,29319698112943135964528654),(812,93700716943993582813126678),(813,12322888965331752706122),(814,216060746170402),(815,1783493629810917466),(816,1153060608667230421),(817,3187043),(818,77681121645992496494551068),(819,16980386014),(820,3186983),(823,3186995),(825,36574286084332234618626073),(826,3350835),(827,1121523315976364201),(828,1292586425543950368),(831,3547447),(833,80273610948675),(838,3547457),(839,3187015),(840,139104530219189),(842,1504311682318065678),(843,15052993570294320398402),(844,3252563),(845,6937133792698094205401528474992727),(846,3318087),(847,3187019),(848,101167352135815),(850,3481935),(851,1121529913046130869),(853,14942313105852063088706),(855,11437373169657520209951),(856,29319698112917294823981078),(858,6420183096313741721734),(863,711649014735487006),(868,1089951383434608754),(870,702641815480746012),(873,1139540463198109884),(874,69823288452601023491891338),(878,1917102),(879,129204361674894),(881,626471110792954172190058160302),(882,1116972981198831736),(885,134702322565274),(886,13208904680355966763078),(889,240187873930778821369963077702),(892,1053922586415644778),(894,4665511348960878666577369881968834),(895,4464580488581496635424),(899,136355885326525),(900,1035941177416278159),(901,68915929865480813025755282),(903,109962371203209),(907,9003105606938889191635),(924,684627416971264024),(941,1035943925054292115),(955,1135011022027186332),(972,116560246309013),(973,819735405792378934),(974,1053940181017772170),(975,1896081970556502072),(976,927821796849270862),(977,963869287847886934),(979,80273610948698),(980,1008886590141939808),(983,86441553801710807428620317),(984,133605831188693),(985,1508723469435748366),(987,1135006073687965820),(1022,77380587629362529055711436),(1070,103365838422155),(1082,1157513075835953294),(1083,1504255607157899334),(1084,8412692695292954902722),(1085,134156727763127),(1086,999912930287362190),(1087,1157538917245329550),(1088,3088743),(1089,3383655),(1090,3383583),(1091,157783945576480),(1092,1445673074652561430),(1093,9445872510051517472981),(1094,1040440377856114857),(1095,103366039625875),(1096,123154966257695),(1097,1044962120431952007),(1098,8191286726563405635726),(1099,133603012305046),(1100,1094503917638443206),(1101,2941215),(1102,12617924635),(1103,3449209),(1104,8523395679932775022799),(1106,999886538786586657),(1107,15704899675),(1108,36573843362457421347078166),(1109,1094481374092542086),(1110,8412692696941886718105),(1111,13892706439),(1112,3481959),(1113,106691061284777037918363670),(1114,3088737),(1115,36573806509514864780902425),(1116,36574286124865180886564896),(1118,129758144315587),(1119,1693419988130259032),(1120,9150625517433353994438),(1121,100617260703894),(1122,8302034719707816403086),(1123,16711950558),(1124,1396182408629731366),(1125,15839617219),(1126,1135043461982617785),(1127,8191291231262276247687),(1128,8412670175645416308881),(1129,1026940026280878283),(1130,1040449725382910154),(1131,103366039691421),(1132,3579060207452397428761),(1133,968389382498336903),(1134,1062978716421144715),(1135,11945877531),(1137,10551974489564368805902),(1138,133603280740522),(1139,73450766883216111613165715),(1140,1153060609203740843),(1141,1139547611231568050),(1142,1445673074652528654),(1143,139100167577754),(1144,1013428127551529110),(1145,8191286710067912761498),(1146,963850593868234838),(1147,3514721),(1148,2892097),(1149,3514703),(1150,8486331036855090659496),(1151,2064579),(1152,1008910230916923488),(1153,86322065752154),(1154,1134987379708313724),(1155,30226244885683271100694562),(1156,76472970819346635487969433),(1157,1013397337668722827),(1158,9335079445721964413122),(1159,127005875364010),(1160,3383607),(1161,48060446713491882161258582),(1162,4464634531777025081376),(1163,2213861520664204410902),(1164,26599578080273431238426646),(1165,1292563883072208918),(1166,140754468774108),(1167,3449175),(1168,2810143),(1169,26599578080260235488083990),(1170,3383639),(1171,9150625517433353994311),(1172,77379554490087315307348125),(1173,2810191),(1174,1117010367546572857),(1175,1040432131183337622),(1176,2892119),(1177,77380440028378443594170535),(1178,1117015865104793657),(1179,14315123807345938333762),(1180,140754468774076),(1181,58639839060347777887608966),(1182,8191142586633432547467),(1183,999887088878035091),(1184,9445872513350522044600),(1185,133606032556210),(1186,16309330098),(1187,12617924747),(1188,67103315912804819283296390),(1189,87421577379930),(1190,15772016806),(1191,999895335215218827),(1192,122060220686486),(1193,129758144315567),(1194,932341340804694166),(1195,1139547611231699122),(1196,1094504467595583658),(1197,17181712591),(1198,3383631),(1199,2892111),(1200,1022417731398590602),(1201,1094503917571162290),(1202,9445872513350522175704),(1203,2744607),(1204,95667712958497),(1205,1035945575462789254),(1206,117661972979863),(1207,1040432130981970062),(1208,96218408665227),(1209,15503745190),(1210,1612355193964904486),(1211,95667310641286),(1212,121508115734677),(1213,8633923001094229033131),(1214,16309330130),(1215,11745214603),(1216,13892968587),(1217,133602676686902),(1218,140754200338616),(1219,3481969),(1220,1117010367009792089),(1221,129206173802669),(1222,138554371612844),(1223,3514711),(1224,65289669010057027776749704),(1225,1855549573910167608),(1226,12416622746),(1227,11745468558),(1228,117658885406806),(1229,123706736386205),(1230,30225580694789332557447174),(1231,1693481561117065272),(1232,1400686012351053880),(1233,977373487780929670),(1234,175934544478240),(1235,136349642858551),(1236,100067236061241),(1237,13872496542762075086873),(1238,129207784136843),(1239,129207784038539),(1240,1657384043480358991),(1241,109413152178311),(1242,15772016782),(1243,1153060607592669245),(1244,103915594293390),(1245,222108060123170),(1246,9445872511151029002428),(1247,13892837519),(1248,113647550331341190040584248),(1250,2515308503280075497729613917339700),(1251,9445746397714998075537),(1252,3449191),(1253,8523395679382482272398),(1254,12507189738243388162054),(1255,8412710712439907877058),(1256,9039931536143424225474),(1257,8412728726839155589314),(1258,98967724851368),(1259,9187505493132019597506),(1260,1116994424494465176),(1261,633901471628318969762189869268),(1262,13872496542762007986201),(1263,77380440032889742756085960),(1264,1035929630799093894),(1265,69519986937908557633470598),(1266,614091710252310224825943785622),(1267,134156726853683),(1268,1094475876803010707),(1269,133602945056918),(1270,133602945089690),(1271,9445746397716005068960),(1272,1441205211099496473),(1273,100067236315193),(1274,8597223194669492920498),(1276,5903665248452677296264),(1277,1540347076943732758),(1278,123705729687699),(1279,12986944727638752886809),(1280,9445854496201354322089),(1281,1153058410180837545),(1283,26599578134303431016529942),(1284,999917878962176135),(1285,29319845722898681519357974),(1286,10551929440923711389721),(1287,133605831098551),(1288,26599578134303431016529945),(1289,1099011915513651410),(1290,16926990841650492131688462),(1291,9335079443521531822237),(1292,1441220603993653277),(1293,8523395679382683246727),(1294,931004360309561246478112858200),(1295,8966176072399915933830),(1296,8412728726838417309849),(1297,16443154602),(1298,9482342612548990410894),(1299,62871522074282909435568268),(1300,1040449725517127830),(1301,77682819057231393572929642),(1302,9482639867718797721756),(1303,138555109933278),(1304,1044962122311327945),(1305,1855549573910167577),(1306,8191070525190499868814),(1307,9482558786431018516625),(1308,3023201),(1309,134156727894199),(1310,1982638),(1311,15101132974),(1312,3579082729847909711904),(1313,1153060609204125853),(1314,9298226495469085360330),(1317,29319698112943136233275424),(1318,26599578080272879938953242),(1319,1121529911972389045),(1320,999913480378728583),(1321,783712103176593435),(1322,12617969311018801094681),(1323,2064558),(1324,873790146729861258),(1326,95668115611681),(1327,16980582622),(1328,8357145115710218356738211564683296),(1329,1585320401323024416),(1331,29319845722928921377816598),(1332,70126220951341723301773506),(1333,5030592245946530158944270576828599),(1334,849304247537269564589394559008),(1335,95665901019229),(1337,76171477315282266889027794),(1338,8191075032088662122631),(1341,544757697290793403921059741836),(1342,8191322758105713991815),(1344,623996742166823858302160109778),(1345,1094504467595583690),(1348,931043344219167655751412547668),(1349,1139544311555875029),(1350,1139544311555596466),(1351,1139544311555612853),(1352,846853145309220565352855535686),(1353,73450914551756939996053678),(1355,133605830836341),(1357,127008761258150),(1358,9335146997516613337242),(1359,3579064710502537543712),(1360,1135043461982617789)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2575636,get4 s2575636 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2575636 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a5a1f9c2c1112d 0x196429788bf0a1e 0x249433f88b10df6 0xcfc0a786b70d66) (w 0x226408187cb0a92 0x12241b7837b0e76 0x14322b1c58708ae 0x166a2f2c6270286)) (q (w 0x19b630686598e2e 0x3e233dc54d0a26 0x1a4e0ad815d01a6 0x41639d84650209) (w 0xdfc10182370d26 0x156619787d10ab2 0x101c0aa87991539 0x14003803702ee))) (q (q (w 0xcbc025838106c6 0x15642788719020a 0xcbc33d87cb067e 0x179426087bd0766) (w 0x13543bc87cd0ac6 0x1f043e185f50fa2 0x16342c3821109a2 0x3343e28a57147a)) (q (w 0x84618289d4820b 0x28f21b1c9b7061d 0x50e06687c50286 0x5363e084d10299) (w 0x414066814b0f89 0x144c44f8a1c8ab3 0xcfc50687cb0caa 0x10cc1fa849f0676)))) (q (q (q (w 0x4140de8a3d0862 0x1f4423285f50f9a 0x294c0cf45638206 0x158c35b86431336) (w 0x1de42ac873b0206 0x1f0c0a1850309aa 0x3343e28a570c4e 0x189c0a68105037a)) (q (w 0x28f406687c50b0e 0x2494519414394ae 0x1de42a4833f029e 0x1f44082845703ba) (w 0x122439d84750f82 0x1f1451e85870286 0x226436e414d819a 0xdbc1bd814d0f96))) (q (q (w 0x1f1451e85870286 0x7740824143819a 0x1f2a0a6c0cd0f8a 0x247c219833f0cf6) (w 0x11940818a0d0caa 0x1ef421585590e76 0x161c19787d10766 0x1f3408281bd147a)) (q (w 0x5343bc81650bea 0x50c3e184c10eba 0x53e52b80cd0f8a 0x7762d4863b0ded) (w 0xc3c1438559881e 0x1a1415485c70b96 0x1954442863d113e 0x158e1658101033e))))) (q (q (q (q (w 0x3f407f80851339 0xc3c0cf81a105f2 0x162a07fc68d0c86 0xe141da86ab0ac2) (w 0xfd428784a30dda 0x169c207859f0b3a 0x1bc438285c70b96 0x9f407f86bd0db6)) (q (w 0x1f1c16585630f72 0x16342fc87970f76 0x1cec25281bd06ca 0x13043ae81650296) (w 0x4142a4814d0ef2 0x53c3e086e30f96 0x1f0c2c385f50f9a 0x28f406687c50286))) (q (q (w 0x3363e883b314ae 0x24da07fc12f070d 0x114a02cc0590d3e 0xe4114410586a2) (w 0x1a520a1c5410a7e 0x52e0dd84530106 0xce20a6c41511a5 0x28c20a7c47b08e2)) (q (w 0xdbc53443658a9e 0x121419c43b58a7e 0xe9c43c4561891a 0xa5c4ea43a7883a) (w 0x17962bd83388ac7 0x19ee2be83050c35 0x16e434ac3010c31 0x19ac109469f8c4a)))) (q (q (q (w 0xbc407082828d77 0x23b4187428385da 0xcbc1bb89da8d8f 0x1b4613d82be8d9f) (w 0xbba36bc2cf0bc5 0x186a370c2ff04e2 0x28fa371c57d0616 0x80c2df46e9865e)) (q (w 0x41c3dc46ed8ab6 0x28fc2aa89d48ddf 0xc2c4ea46f18afa 0x1d7430c87018612) (w 0x1d72386c4a5095a 0x1b8e25284ad0dc6 0x3d238bc43d0a7d 0x144c1b783b50872))) (q (q (w 0x1b5a1dac7bd1132 0x90c17646d78b5e 0x42a439c27d0f2f 0x1ef42a780190a9a) (w 0x228e12c861890f3 0xbba45dca3909d5 0x9dc2cf48bf84fa 0x225c4f948e18b5e)) (q (w 0x1b2c346830f0582 0xbdc3ae81cd09d2 0x185c21d84a5098a 0x15ec07a873b0216) (w 0x1ef40a7847b08fe 0x189422b87c50f92 0x28f452b80cd0b56 0x143c458852e88f7)))))) (q (q (q (q (q (w 0x394216859d0d66 0xfd420a8407067e 0xdec43c80f50f96 0x16ac22b83b30a8e) (w 0x9f437748ed8f82 0x3d42cf848d0e76 0x1bcc24b8a6707ea 0xf6c3e5833f08ae)) (q (w 0x1f141d988ed076a 0x28f452b80cd0b56 0x229c3e1847b0f82 0xb5c4b443b58f86) (w 0x1e405d447b93aa 0x185c18384c88ddf 0x1bce2d586250216 0x15f42c5847b1175))) (q (q (w 0xcb419786f30aee 0x17d43e6887913be 0x280c3e287c90f86 0x16ac2ef85470bc6) (w 0x1f141d983db0c4a 0x33452b8a3d076a 0x84614b821088f7 0x42c30c82590ac5)) (q (w 0x280c2f1847b094a 0xed452b86250b56 0x23f21dac0cd147a 0x144c1b2447b84fa) (w 0xed446380cc8ac7 0x159c14782ec90f3 0x145410886170de2 0x1ba43de84d10cb2)))) (q (q (q (w 0x177c2a78a030bc6 0x18a42438a570b56 0x33451e83b50b0e 0x7540db40cd90f2) (w 0x233c22941d5812e 0x16dc4ef43b586ae 0x2344bb46e9865e 0xd841e740938126)) (q (w 0x21e62308a548de3 0xbba3fec7fd0671 0xa5437548bb81ba 0x15d403283cc919f) (w 0xed44bb48ed8722 0xdec46048fd91da 0x22d645a84e892d3 0x6824cdc32f0991))) (q (q (w 0x270e3bc89b782be 0x172a4f9c1110345 0xd2407a49f78b12 0x3d42018338940b) (w 0x1ef41ac834b12ee 0xcec2974a1d8f92 0xce41c58a829463 0x1ef42b18a8b0032)) (q (w 0x1f422b1c5130f92 0xe844e744e589ca 0xddc1bd88fc9467 0x2a4c44c88c1080a) (w 0x23f61aa87c90a26 0x28f427285c30dba 0x10b251fc0cd0f7e 0x19641fa832f124e))))) (q (q (q (q (w 0x8c31149278b36 0x1f243608925124e 0x170c3e080cd0f7e 0x2302493c5130abe) (w 0x1f241978333143a 0xe2c2b64a478a26 0x1bc41a58a1d0032 0x13a427383d311da)) (q (w 0x3343df8513124e 0x1f1451f87c3114e 0x139e51e8a5709ca 0xb044d485b5112d) (w 0x16d6361889f0b96 0x15242da812909d1 0x3ec4fd41298f96 0x26a413e82bb1456))) (q (q (w 0x17d431185cb0582 0x1b043618925113e 0x1992378c0cd0f7e 0x13a438c8623039e) (w 0x152406687bf0de2 0x1f0c09487c10f96 0x1f142728a5709ce 0xe441e64129947a)) (q (w 0x113a273c09312ee 0x166a332c4050256 0x281422548978b5a 0xf3c1a684e691db) (w 0x22521a6c09307ce 0xd3404983390716 0x101438c87c90f7a 0x3343df88ed07fe)))) (q (q (q (w 0x14c40128344869b 0x26241a686dc804b 0x4a422b84e50b86 0xbd2094ca3d0f8a) (w 0x9e42cf43458502 0x1ee41e1873a869b 0xf9e35586f48787 0x127c2cf83c91305)) (q (w 0x40c1e144e587ea 0x139421880fb0222 0x249436586430b56 0x17221e1c4e90d82) (w 0x169c3dc80fb07e6 0x127c27283c9033e 0x136c3bc84d70f82 0xfce06687bf0f86))) (q (q (w 0x844166879713a9 0x9f44f582bb045e 0x44408187b90e76 0x1f441f9843101f6) (w 0x190c492889f0786 0x13a436586c10d86 0x1f0c26d87790f82 0x3343df84d7147a)) (q (w 0xe2c37484c88423 0x42c2b889590e02 0x27542be88e90c2e 0x1cec2f18a0305ae) (w 0x115c4c484610b56 0x1f0431087c90422 0x28f406687bf09ae 0x229c3e2812914ae))))))) (q (q (q (q (q (q (w 0x15e417742118f86 0x72410843c382be 0x1efc09484db0ef2 0x13b2094c7c5019a) (w 0x1f4a108c58b1472 0xfce09487c514de 0x238c3dc827b0785 0x37c45043c38342)) (q (w 0x13961aa84d708a6 0x15e407581df0325 0x1de41e181a10e76 0xe721e1c083012e) (w 0x14fa270c4e108d2 0x270c1e144e792d2 0x25e0418093012e 0xf0e2a882d90bcd))) (q (q (w 0x14ba2bcc3a90671 0x158c47e4025804a 0x16cc13e84e28ac7 0x3ec088817d0f72) (w 0x1de424b849b140e 0x188c26b84db0f82 0xfcc51e87c30dc6 0x3343df87c50252)) (q (w 0x1c320bec7c3114e 0x188a271c5ab1406 0x138c4c486dd89ae 0xfcc51e87c308ae) (w 0x1efc3e2817d0252 0x220c012417d819a 0x117c27085110dce 0x229a270c54908d2)))) (q (q (q (w 0x28f406687bf0ac6 0xfcc0be86210f86 0x641c88a8289c7 0x8c32c832f148e) (w 0x229c312855f0a26 0x28f406687bf09c6 0x138e1f9817d0f86 0x17d41e785111461)) (q (w 0x1bec3218883012e 0x198c37a8a890e0a 0xf7c38c89370d56 0x1f1c2da84ed07a6) (w 0x129406687bf0f76 0x12a451e858d0bf2 0x1f0c256875d094e 0x152431087c50252))) (q (q (w 0x18943e884e30f96 0x171a2b1c3f302fa 0x17d427045b5851a 0x11a449b86630d1e) (w 0x1a6a270c4a70952 0x1bec3218925012e 0x1aac37a8a890e0a 0x13b41e983df0e32)) (q (w 0x13842b187c10de2 0x1f4427187cb0a92 0x1d740be86210c4a 0x1f0c25484a7095a) (w 0x3343df87bb0f8e 0x17e409484a50f8a 0x25e1f98a3d0b1a 0x29720bec3f90861))))) (q (q (q (q (w 0x25c31183df89b6 0xfce06687bf0f8a 0x28940ea811b0d69 0x72439d8779146e) (w 0xf7c1f981d106c2 0x25c09484ad0eba 0x1c6406687bf0f8a 0x22ac17740978f86)) (q (w 0x3344ad87be8253 0x25e04b8a570c4e 0x2302066c57b0c29 0x81c2c241d58a26) (w 0x7c21b0c6010b82 0x14521efc03501be 0xfce1248269044a 0x1ee2270c35708a5))) (q (q (w 0x17d43f244e3812a 0x158e1ed87d88a2b 0x1f72300c1690f35 0x11e4229469b8bde) (w 0x12dc15846ab8c42 0x1f9c12483448563 0xb2c3f446b58fca 0x1ba612482f48dc7)) (q (w 0x1faa378c5130ae9 0x10542e6469b8d36 0x1bd646d835708a6 0x1802380c9b50f71) (w 0x93417a460182d6 0x11ac1658a408e1b 0x12fc25d83388e33 0xbc414882f48ebb)))) (q (q (q (w 0x4c007879a8f2f 0xbfc17847bd8fc2 0x1ef600487bc8f8b 0x1f1e20f84150b35) (w 0x150a3e4c09104d1 0x92417847cb8432 0x1f9628987c68fa3 0x101a44ac1e902a5)) (q (w 0xa4430c48a7882a 0x238e10c854091b7 0x13540b681d7036d 0x23b620a896c83af) (w 0xe5247ec9251325 0xd41344927873e 0x15bc1d1839292b7 0x257c1dd49698aea))) (q (q (w 0xf9e1f38a8892bf 0xbba3dec7e10f79 0x5bc0c9496d8502 0x260e04c826892ef) (w 0x14ca077c0ef12ed 0x662299c5cb1102 0x8b2440c19501aa 0x144c52249778466)) (q (w 0x86413149899506 0xbc407082ec9327 0x64c12b807e9353 0x5940d049c38322) (w 0xee41cd858a93ab 0x1b9c36c88fb07aa 0x1bb44ef439b9106 0xf7c22946e793b6)))))) (q (q (q (q (q (w 0x83c45446ed8896 0x22a629f85450a8e 0x276e06e802f03e9 0x9a24fdc2910619) (w 0x28761558a05841e 0xf3a512c0dd03e9 0x28c61f28927924e 0x5361e7814d08a5)) (q (w 0x113c51bc36f06bd 0x227c2e34a3988aa 0x28fe1108260947b 0xaf2520c24b04cd) (w 0x7c41354a458446 0xc741f24a4783e6 0x17442e04a498636 0x8cc11445d1883e))) (q (q (w 0x1d1a114c53f0a8a 0xd3c1144a5383a2 0x295e1bd854294ab 0x132252dc3550a89) (w 0x297630c8617075a 0x28a2532c98510b5 0x5361aa89cb029a 0x11542278033146d)) (q (w 0x28de12c85849453 0x29be01880330a89 0x1e9a538c0df0b3d 0x1b4a53bc1150236) (w 0x16ac51d4a798b02 0xe84172857294ff 0x15ce2bd86150c2e 0x15cc18f814f0cb1)))) (q (q (q (w 0x18942d5859d0b36 0x11e416d4a858f8e 0x149c53286590de6 0x1f1c542820b040a) (w 0x16ac2ce85730b86 0xc1430b45738c4a 0x14943858a658afa 0x178c50185df051e)) (q (w 0xc7c07285730c4a 0x15ce2d5859d0b36 0x2a162b783a30ae9 0x25a543c3db0e41) (w 0xf6c1084a898492 0xf6c4af84ec8423 0x2a4e21b862292bf 0x2a563e3859b0cb2))) (q (q (w 0x29bc54bc22504d1 0x29bc13380189533 0x15d4178806b03ea 0x90c4ef856f04b2) (w 0x178c501828f0e16 0x149418f859d01ca 0x662cd8a950bbe 0xe4a54ec1111429)) (q (w 0x188c17884d700d6 0x96400c832f0cb2 0x90c54285750ade 0x280c2f1828f0e16) (w 0x39454a85df0a4a 0x662ce859b063e 0xbc254ac3db0775 0x28de542856f146e))))) (q (q (q (q (w 0x216400780090d91 0x2a9605081b89547 0x7c41314aa78236 0x834007800903e6) (w 0x98c0318a589553 0x136c0514a5984ce 0x2aae4d48a588147 0xbc2554c0131551)) (q (w 0x2ab611e8aab9556 0x2abe3bf878b1552 0x1e2c004800f0d7d 0xafa558c78b0026) (w 0x28f2559c2210242 0x10644664a3d8a92 0x22d42e44ab58b3a 0xbd412882ee916b))) (q (q (w 0xa3c15782dc956f 0x2a6c1ae4ab9845e 0x2af628985449577 0xbb255fc5130a81) (w 0x8bc1314ac1852e 0x29d60ec8a749587 0x101a562c3050505 0x26f42de4ac7882e)) (q (w 0x26f602381548b7b 0x186430b83ad0b05 0x160a565c8e91593 0x228c30a4acd84aa) (w 0x2b3e2be856e9147 0x2b4611e89b905e1 0x28404d8095002d 0x2b061478ac095a7)))) (q (q (q (w 0x16ea56ac22f04c1 0x12b43ba45bb8b7a 0x5cc3d445bd8956 0x76c0dc4ad782ea) (w 0x11ac3a34ad989aa 0x101451c4adb9086 0x2b7605081ba9473 0x88415f4adf825e)) (q (w 0x1da425b884495c3 0x19417844b78b7a 0xbba2dec175036e 0x185a4edc1b713b6) (w 0x10a40be4ae38b56 0x30c1d580808853 0x16f44ed4ae58176 0x276e18082ec8b7b))) (q (q (w 0x25a2573c0d502a5 0x9242ba4ae98492 0xcb419784ce95d7 0x12c625b84b095db) (w 0x167a25bc2491585 0x101a577c96d01c6 0x282409a4af189a2 0x85c3e44af3889e)) (q (w 0x91c0f98ab115eb 0x7c257bc77f047a 0x99c13180910116 0x98257bc77f15ee) (w 0xce257cc2170122 0x256a57dc3eb07da 0x2bfe5128afd805e 0x2aba580c2bd0572)))))))) (q (q (q (q (q (q (q (w 0x2abe12c8201040e 0x17842f1837b0a95 0x15bc036856c8a97 0x288c03482ee9607) (w 0x98a582c295053e 0x17bc3c24b0784aa 0x1dfc4868b098f2a 0x165428b4b0b8f16)) (q (w 0x2c3e0258154961b 0x24ae216892b0771 0x2c463c885f30f09 0x2262589c2d30bcd) (w 0x1de258ac37b06de 0x150258bcab10432 0x15ec5844b198aa2 0x1de258dc38b1506))) (q (q (w 0xe4458ec5750496 0x2c7e28984030d7e 0x50a590c5ef0f29 0x16c45844b238aba) (w 0x2c6c19c8b1f0b36 0x1e2c3bf83590696 0x1c2034b1b8a26 0x101435f4b1f86ba)) (q (w 0x15f458b4b2586b6 0x166c2d28a73052a 0xcbc1a78a9b03ce 0x2a142b78b1b0f16) (w 0x2c820f3c5130226 0xe4c002835d1516 0x2a140f383390f0a 0x144c3c5877f0226)))) (q (q (q (w 0x2a2c4c441e79636 0x2c7258bc5130666 0x29ca58ec51303ce 0x1dfc5928b170bca) (w 0x79c54185130f16 0x2c7c2bd8a72962f 0x2622592c5130672 0xf541f34b278666)) (q (w 0x261c37d858b07b2 0x119421686b3124a 0xfd420d81590e6e 0x16c42ae859b046e) (w 0x10243f28b270bf2 0x151c0168037164a 0x2c5c3c18a6906ba 0x1df43c5877f163a))) (q (q (w 0xcec289858d0f12 0x15dc3c98b1b0f02 0x1c521eac1e71506 0x119433940bf817e) (w 0xf7c06c81590e6e 0x1dec14085a507ea 0x16cc558822f043a 0x15d454182550efe)) (q (w 0x19644c485a70a26 0x2a6c3c18b1d0d7e 0xdbc1a7835306e6 0x79c1ea832d065e) (w 0x25620f3c5130f26 0x19dc558857d11d2 0x15cc312859d04e6 0x2c241a9c5130b56))))) (q (q (q (q (w 0x1ac51b41e783ce 0x18405f43d58aea 0x1de411286bf135e 0xd4c2ae837706fe) (w 0x79c44c85450466 0x2fe28981130aea 0x2a142c28aaf0ef1 0x144c089856f017e)) (q (w 0xcbc2d681d4817f 0x29cc2a7833886a7 0x166c558857d06a6 0x1e2c3bf80e504f2) (w 0x79c44c85450466 0x144c0898a850ade 0x15f42e040bf817e 0x16cc2c242799562))) (q (q (w 0xce42a78279040e 0x2a1405f859d0832 0x151411981130ade 0x1dfc28981e71132) (w 0x2641e640bf8f16 0x15720f3c4d307d2 0x11943a4427986ee 0x1184427435388be)) (q (w 0x1d121a9c3530eaa 0xfc21ecc82708d6 0x20ca1f3c32f0666 0x23d21ecc35307b2) (w 0x38c22746739292 0x1de603282628cef 0xccc25c85830c3d 0x25261bc80528c3f)))) (q (q (q (w 0x9a246ec24b11b9 0x2fc3c847798ef2 0x2c5e1198268955f 0x2c6e196839510f9) (w 0xbba58ec09b12fd 0x91c5124b2584ea 0x244a593c2ef05e2 0x6dc0da802f0112)) (q (w 0xdcc0294913927e 0x22464488714927f 0x142a594c2491445 0xa40294b2b93a6) (w 0x2cbe078815c965b 0x2cc608a811b0f35 0x2cce19683330921 0x23b21efc31f07bd))) (q (q (w 0x264049443b8876 0x23b626b89ca8127 0x2b8a4e5c31d1465 0x4745984a338c4a) (w 0x228626b88a095c7 0x1c2a077c2ff01dd 0x46c53a470b8026 0x2b860998ae094eb)) (q (w 0x1b5228cc5230a31 0x135c1da46d5863e 0xf8e00583e2876b 0x532539c97d14e5) (w 0x26142a5414d89ae 0x187e313861e8a97 0x1bd24c2c4db1461 0x18943fe46f58016)))))) (q (q (q (q (q (w 0x52e26c814a8ffb 0x2b60568005015d 0x2be09c80070279 0x15b42b7806d0725) (w 0x4f6313888a8273 0x2bba385c20d0e15 0x74438c488b8502 0xfce00583f28e33)) (q (w 0x1bd24c2c0a71309 0x17042ce46f589ae 0xbc53e4a318832 0x144c028835c94fb) (w 0x14ec4bb40519132 0xe7c1c949778072 0x2cc6293813895df 0x2cde2918b35866a))) (q (q (w 0x2ce6411833f10c9 0x2cee093827f057d 0x157259ec06914b1 0x196259fc5411536) (w 0x2544624b418f62 0x15bc5428584918b 0x21842a4886c9687 0x2d1e0098a46968b)) (q (w 0x2400780130dc9 0x2aec2a2485b90b6 0x2d2606d81769577 0xaea5a5c3b10101) (w 0x9f455a4b4d824a 0x28c410e851a956b 0xbb25a7c27d076e 0x12fc4e94b5184aa)))) (q (q (q (w 0x3c00981f696a7 0x1c2a5aac5230012 0x4c0f84b5784e2 0x2d6e106800f16b3) (w 0x5da340c1f90d01 0x2d764d482f100d6 0x2aaa5afc5490b8d 0xca41454b618492)) (q (w 0x18e2145c321063a 0xaea5b1c16302c2 0x2d9613e83b7006a 0x1afa0a0c14105c5) (w 0x16ec30b4b6780c6 0x2da653187868b77 0x2dae28d835b0a85 0x2db61bb83750bcd))) (q (q (w 0xbb417a80631371 0x2dc606d82f496df 0x2d9a5b9c0db0575 0x26bc36f4b67805e) (w 0x2dde09582ba96eb 0x725bcc33f0f01 0x2b0c5aa401d867e 0xb4c5aa4b7b9582)) (q (w 0xc041774b7d859e 0x1bae3758a3a96ff 0x1ce25c0c2db0bc5 0x243a6800f0026) (w 0x2437c474d8e9a 0x2e0e42a8013001e 0x2e1616882150579 0x7ca5c3c23d1351))))) (q (q (q (q (w 0x20525c4c0130012 0x243d04b8b89ae 0x2e3640c8013001e 0x1d125c7c5ab0bc1) (w 0x1ea25c8c1110202 0x2e4e00780130012 0x3c0098009002d 0x2e5e0e68710972b)) (q (w 0x6640c9805d00fd 0x1cf408187da9733 0x211c5c94b919722 0x2a8e0098aa2908f) (w 0x25a5c9c1110555 0x169c4f34b9b84d6 0x27242e388c90a62 0x20da4f3c89f0c7a))) (q (q (w 0x2b3a5cec84b0bea 0x174c51d4acf8486 0x18fc2984b9f956a 0x21442f788368c7f) (w 0xb0c0e2830e9743 0x9fc53882ba9747 0x29c65128a70974b 0x2e9e08c812303e5)) (q (w 0xa7c582888f03e1 0xa6c15c82bb006a 0x19d437b488f852a 0xde405b80528ceb) (w 0x14a429285de816f 0x12fc3f98a209753 0x2eae23c882b0ece 0xc8418f832b14e5)))) (q (q (q (w 0x37606e844e975b 0x124a5d7c62101ca 0xcfc1de4493883e 0x276610389d89763) (w 0x9a2324c8850c91 0x46c0d84bb3842e 0x17bc4124bb58142 0x27c25dcc835176f)) (q (w 0x5ac47a4bbb8596 0x2a9c04a8875036e 0x73c3c187230ece 0x1d1431081bd0392) (w 0x16f40da416b83a2 0x21d62f988248b7b 0x9242b786091555 0x2efe4ae8a94977b))) (q (q (w 0x15bc5a182591555 0x2ef43e04bc18492 0x9a404888aa977b 0x17d44124bc38ef2) (w 0x1d9c0b68912978b 0x6f40e481cf0f06 0x18845dd830f0e8a 0x1d6e3ad84069227)) (q (w 0x2f063e087f31781 0xaf21ebc46907ad 0x2f025e3c2270242 0x17b441785f90a1e) (w 0x2f2604a81d69783 0x20ba592c16f1649 0x20d428787f3177a 0x2cfa5decbc51782))))))) (q (q (q (q (q (q (w 0x2dba5e0c541162e 0x5bc47a4b6f848e 0x2f363128bb89797 0x204a5e7c095036d) (w 0x14c419e820f1306 0xcf62a48bbd0ca2 0x19a631986690425 0xe224c1c9af1481)) (q (w 0x172c2c584eb08ce 0x227c4c388f7067a 0x1a1c344868b1106 0x152441487f10d0a) (w 0xf6c416892d1226 0x1e8c4098219042a 0xbdc18283010132 0x924555826304ce))) (q (q (w 0x17e4313882702d6 0x1fcc5e688331772 0x2f1441787230f82 0xcf6045897e82d7) (w 0x9a21c4ca6f1575 0x122c2f1458b814a 0x144c10c8b189053 0x134c1f4850a9227)) (q (w 0x141c25d8afa9633 0x271c5108bbd8a16 0x209c3918767179b 0x20ac0de81c90382) (w 0x7143a2816b0fe6 0x4540b481b097a3 0x169420c840697a7 0x2f5e041826897ab)))) (q (q (q (w 0x2f6644286c114c5 0x9825edc20f04c5 0x4343164bdd841e 0x267e2d3899e8c5b) (w 0x56c0ae80eb027d 0x54c01589a297bf 0x268e14b829d02ae 0x9925f0c08304cd)) (q (w 0x2bec2864265844a 0x6625f1c48b0b6e 0x120c57d44218842 0x1a1a241c5070a12) (w 0x186251ec30f147a 0xf6c45b4be58b56 0x18b6084862c97cf 0x142428584bf13ad))) (q (q (w 0x2fae289857297d3 0x9a25f6cb910f05 0x144c55d4bef812a 0xb3c16987a297e3) (w 0xae43bc8afe97e7 0x185a522c223148a 0x2c0257fc29b052e 0xdec50b4b018ef2)) (q (w 0x2fd64a08b8f17ca 0x171c2e5840f0b51 0xa4414b82b8881f 0x24a64948afa97ef) (w 0x120a5fcc9d70a0d 0xb34597448383ca 0x21a42f68870965f 0x2ff6162830e97f7))))) (q (q (q (q (w 0x2ffe2f685ef107d 0x9ba2f5c5eb1081 0x91c1c746378c6e 0x3c0f882be871f) (w 0x2d5c10680130012 0xbbc3bb82f49803 0x195444f89f68eef 0x59a4fbc19f0d62)) (q (w 0xbc20b3c6310c9e 0x193e12c863184aa 0xbb2601c23d012d 0xc5c21a4c059316) (w 0x9a404b4c078626 0x302e041820f1813 0x33e0f680cf0c6d 0x20c0f6c267012d))) (q (q (w 0x30360528a968c6f 0xf22607c5ef0e49 0x1912039c11100e6 0xbf2608c6850222) (w 0x125c50342fd8d02 0x304e14382fc8d03 0x17aa2bfc57f0ae1 0x296404b45eb8bde)) (q (w 0x305e57e8096982b 0x21ba42ec85d012d 0x17bc3b4486f8be6 0x306e54482f09833) (w 0x92417889fb05e9 0x165c2cc8018983b 0x308654482f4983f 0x1c4a611c0a504d5)))) (q (q (q (w 0x21bc4224c2582ca 0x59450545eb8bd6 0x282e2f6884a90df 0x3022613c5510a85) (w 0x41c48b4c298106 0xdec2484c2b8586 0x178c2f0841d185b 0x269c371873c985f)) (q (w 0x2e4408387368dc7 0x8541344c318856 0x8340078b889867 0x16e416b85e29713) (w 0x18845d44c358c42 0x30e62d58658986f 0x16ac4ab8a0316a9 0x3c0bb4c3b8c42))) (q (q (w 0x17d44334c3d8026 0x2d742b84c3f8be6 0x310626d82430afa 0x310e4a38305001d) (w 0x3002622c3910ae1 0x2d42600c2d1059a 0x9346224b51860a 0x31061828c40988b)) (q (w 0x1884180888f0c2d 0x300660082ba911f 0x212a437c4ad10dd 0x25ec1764c478bea) (w 0x2a8e42c8aa292f7 0x18c2192c3050649 0x17d440e4631860a 0xb1438d481d902a)))))) (q (q (q (q (q (w 0x7c415c4c498e62 0x9f431885ba9897 0x188449c82ef0e16 0xcdc264891c8b77) (w 0x16ea318c621066a 0x1e622ddc201060a 0x18c0bb4c4d884e 0x1c2c5c482f4989f)) (q (w 0x2e2461e82f498a3 0x12d4259869698a7 0x1fd42fa88028967 0x18e631c84b2896b) (w 0x17122c8c0d10b21 0x1f722e2c5210a3a 0x2e2234bc8250222 0x14fa62ac2ed16a2))) (q (q (w 0x1a0262bc3210636 0x17ec48a46818936 0x1a0427445fb8bfe 0x16d417e45ff9166) (w 0x2d940fb8bd485fb 0x17c442045b584fa 0xbc22f8cc3f107e 0x5c45e546818482)) (q (w 0x22ce03c8194907f 0x2f2e002800702ed 0x193e32782430add 0x31660078b5716fd) (w 0x63a629c70b18a5 0x316e18182f104a6 0x3142340c3030d01 0x1c2a628c301060a)))) (q (q (q (w 0x17bc3f54c5d852a 0x318603d819098bf 0x572459c30b1165 0x12c0624c6380a6) (w 0x319e079819098cb 0x64a634c0f102a5 0x312a184c0f10612 0x8c415e4c4b83ea)) (q (w 0x300613e8c00857b 0x31ae16682731699 0xbb44a386a103e5 0x5c40b787a898db) (w 0x31c626d878498df 0x73c3894c73902a 0x18642b38b4098eb 0x14d263bc6210c2e))) (q (q (w 0x89c0fb4c798a1e 0x300263ec51b18f7 0x16bc2f14c0190e6 0x17d44354c7f85ae) (w 0x172a435cbff108a 0x1f725ffc2c508be 0xcfc29a45158a2a 0x320e4d789689903)) (q (w 0x20e43d287f5120d 0xbb42ca8616920f 0xaf615e815a8c2f 0x752642ca1f1509) (w 0x4c5ea4c87865a 0x19e44ea4c898e16 0x17d44214679895a 0x552646c8691917))))) (q (q (q (q (w 0x17d441e4c8f806a 0x1c2c5ea4c9190be 0x325626c8c889927 0x325e148829f0b39) (w 0x3266222843702ad 0x1e5264acb551929 0x2e2a64dc78f0bda 0x314a5c5c8230bde)) (q (w 0x2e2264ecb55166a 0x2cd65aa8969166a 0x1cca64fc5ef1079 0x165417a4ca1981e) (w 0x45c0f84ca39686 0x329615d82b90d42 0x188410385b31591 0xbbc4a38176994f))) (q (q (w 0x32ae61786189953 0x32b60e481d10e6d 0x1d4e3a385f30ea5 0x1c5e31087170881) (w 0x17fe08184610bfd 0x324e0098b551925 0x4c00780090f4d 0x71c0e18734995f)) (q (w 0x1cdc0e687589963 0x20ec65741cd9962 0x2e563948b94995f 0x3da5cbcb970e25) (w 0x11ac4384cb181ae 0x118441a4cb38eae 0x5b43704cb58eae 0x65421280f68dc3)))) (q (q (q (w 0x1c2c4ab4cb7831e 0x1f1c2aa84909973 0x27aa65dcb8f1282 0xe840374cbd805e) (w 0x4ac09981f680df 0x3306292853e997f 0x15d2661c98d0ae1 0x245ac4cc5849a)) (q (w 0x152a5acc00f041a 0xc742e6454b8b56 0x3ac0a945cd87a2 0x56c15e8052998f) (w 0x3041bc8054857b 0x96c5a540558176 0x2de01380b69697 0x2d9a5c7c625171d))) (q (q (w 0xbfc59241a98352 0x2d9e3128be4964b 0x30c24a0c6251281 0x5c43404be58546) (w 0x2e2e26b8b8a8d03 0x2f4a414c6291051 0x154438b4bd383a6 0x9c613886ea8e2f)) (q (w 0x268a375c00714e1 0x81c2dd49a38406 0x1b3e19886ce8b77 0x2fa2538c62517e9) (w 0x77c5e64be98c52 0x2fd62938c54979b 0x6a25a7c203169d 0x135446241a981b6))))))))) (q (q (q (q (q (q (q (q (w 0x1bae00a86ea918b 0x152a367c3750d9d 0x70c437454b8c4a 0xac60e782b090df) (w 0x7ca0e1c1c30cf1 0x1c4a33cc12d024e 0x2e22618c725095a 0x2de43c64c5584aa)) (q (w 0x332618f859a96f3 0x108625d84210a0d 0x2d0a603cc070fe1 0x7c455d4ccb84b2) (w 0x834004800f0026 0x1d42667cb55199b 0x1962668c82f08ca 0x2532669c529066e))) (q (q (w 0x9ec0fa4cd5842a 0x33661118b3e99af 0xa2e124828b1555 0x29ae18d832b14d5) (w 0x29aa66dc23f04cd 0xf3a535c327063e 0x9fc5bb40938126 0x33760458a4096ef)) (q (w 0x15266fc1f31685 0x27aa670c26704a6 0x28ba671c27d13c6 0x4943394a2f89be) (w 0x7dc55a8c4a99cb 0x25451a4ce7975a 0x278e4f186d0946b 0x33a6178830518b1)))) (q (q (q (w 0xeda524ca49148d 0x18c61e821515aa 0x239417a8301060a 0x316261ec27d048e) (w 0x16f262ccce90482 0x33a618385bd82da 0xbc4177827b03e5 0x33b613e8bd499d7)) (q (w 0x33be0b9816d0d99 0x33c607581df02a5 0x15bc10a852718b1 0x145c2f8824716ea) (w 0x28bc12382f504fa 0xffc2cf4c59812e 0x17c428b857499e7 0x1ac0ba8171187a))) (q (q (w 0x28ec61f4cf580d2 0x148c294883b0aea 0x3164034806b19ea 0x1ce261fca2f012e) (w 0x9ec17a4c5999ca 0x33b43644ce58492 0x1b260fb87a70be6 0x312c0fd81ff0281)) (q (w 0x1b242158a6b18b2 0x1b4410a8b888283 0x283c51d80df0a52 0x2dfc28d83050be2) (w 0x9ec6728ceb05ea 0x28bc26f8141002a 0x502364cc3f012e 0x2b0c15b414189be))))) (q (q (q (q (w 0xc142938013042a 0x9244d4856f0602 0x26a2009c5170be2 0x146c31182490c0a) (w 0x3840098a0f10f6 0x1b240a080e301b6 0x4e04b8a2f187e 0x5060e781c90eb1)) (q (w 0x1e3215bc1c90f01 0x72435f46c98392 0x28be0a0816f0da3 0x1b92535c04b0179) (w 0x5525bfc17302ea 0x9ec4f14c3f83d2 0x43e072810e93c7 0x56246dc29511b5))) (q (q (w 0x169262cc36f06e6 0xe4a672c0e101c6 0x74438843c18782 0x5d40e78cee99db) (w 0x5040b88a2e99df 0x33d63d884c6945f 0x161a67bc2210b15 0x15ec1644cf9865a)) (q (w 0x29c52442c9865a 0x33ce2d88cf29493 0x9fc67dc4050b49 0x290604d8a4099fb) (w 0xf861f4872907c1 0x5a394c41b02a9 0x112a67fc011002a 0xb8a680c31f0636)))) (q (q (q (w 0x7d462582bf023a 0x312e0ff81fb03e2 0x2302273ccc109cd 0x296a660c3270636) (w 0xd5427286ed03ee 0x296e5f28bec89cb 0xed446a839109c9 0x11de23b8d0089cb)) (q (w 0x337a5f2c11f1469 0x7ec59f4bed83fa 0xd442264cdf83e2 0x2fb60fb8bec889b) (w 0x168620b84230b41 0x112a681c39507a1 0x2c67f4d0586da 0x242e0ba890a99ff))) (q (q (w 0x5540ad829901f1 0xcc01784529a0f 0x1c4e0e087129a13 0x1e14685c5f50f1d) (w 0xade15b88169a1b 0x1d22687c1c91095 0x7243c24d11838a 0x343e687878e9a27)) (q (w 0x34563c281c10ed1 0x133a68bc1c50e69 0x153428983ad0f62 0x2e8c08088889a33) (w 0x2cc62918b309747 0x346e196832f098d 0x7ca676cced0e4d 0x20da68ec09104fe)))))) (q (q (q (q (q (w 0xeb467a4d1f9a26 0x2d3267ac54d0a26 0x2ea44ef4b4d85aa 0x3fe26c80fe93bf) (w 0x27c268bc1c11a2d 0xf6c40a49f18582 0xfb40f2850a9a43 0xf8e1a883e29a47)) (q (w 0x34963b481cf106d 0x5043b581c10f0d 0x165447482628283 0x88c66c8b55057e) (w 0x25c6358125170a 0x246c0cf4c6b8c42 0x25f4221853e9237 0x5524bec5230a4a))) (q (q (w 0x132266cc0eb0232 0x153428983ad1516 0x34a626886229a4f 0xcb44cd4d2b8c4e) (w 0x41609981049337 0xea696c1cf0ed1 0x25a697c091041e 0x19443c64d3184c6)) (q (w 0x34d62fa88549a67 0x2eb426384d108ed 0x1d62195c3290656 0x11de68b87370396) (w 0x1bf626884170df9 0xeb41d089530b0d 0x21ac68c86fd099e 0x1dd2265caed0996)))) (q (q (q (w 0x27543c044cf8382 0x8f438546fd8eca 0x3745794aed84ee 0x2bce57e838681bb) (w 0x9a2094c38f0251 0x2bb41774027804e 0x8943e44aed85e2 0x5bc0f98a588f93)) (q (w 0x22ac3ce4d1782e2 0x89c09989ea9a33 0x1a40b781f29a6f 0x7da69cc8e5117e) (w 0x11144f54d3b82de 0x224a69ec87b043a 0xc0c5aa4d3f86b6 0x309e10c8c269a83))) (q (q (w 0x350e1ad82250a89 0x22ac0b781f305d9 0x34ea094c38f0252 0x87415c4d3b82e2) (w 0x3a6a2c27d16fa 0x5b456f4d478d02 0x352645582f495bf 0xbd46a5c24703e5)) (q (w 0x9f45708d39030e 0x2b7c49e8d489a9b 0xbdc5554adf82da 0x16645744d49861e) (w 0x4a41c782ed1412 0x13c0ae4d4f8492 0x2dec6a6859901ba 0x28dc1a282f516aa))))) (q (q (q (q (w 0x61c17f818b0606 0xce427e8adf1a9e 0x12fc3118b3113a6 0x92426584d10976) (w 0xe844a940dd90d6 0x1a346a44187875a 0xb140e48a630d96 0x21443f588710f2a)) (q (w 0xf426c8b8b0bde 0x105c211841d10f6 0x346c67a8187098e 0x21ac252824901ba) (w 0x13f616289e68317 0xf20c5c18b012d 0x131a4f3c417083a 0x21ea19ac335066e))) (q (q (w 0x25a19bc4170846 0x61c04b40dd81ba 0x33d44f384c7146f 0x37456fcd1b10d6) (w 0x23845018b809717 0x277a5c0c4170846 0x346c263814f0846 0x62c51b814f866a)) (q (w 0x188406e886b19ea 0x61c3e1418b9716 0x2f6a211c4c7066b 0x1b0c3e184fd0492) (w 0x1364689854914c6 0x33d441b883d15be 0x205443584a501ba 0x2b7e0c588430fba)))) (q (q (q (w 0x131c4f38621029d 0x37468d8cf5066a 0x37656f818b10d6 0x41448184cd0f4d) (w 0x13445a9875d0cca 0x37419b84231076 0x376265886b0316 0x34d441d41059a56)) (q (w 0x1cb42fa8724829f 0xcd63bc88aa8317 0x2c7439687c90df1 0x188c305817b0bea) (w 0x212a211c4d9012e 0x131e2fa876f039e 0x1c9456987c9148d 0x188c305817b163a))) (q (q (w 0x136406e84230f86 0xc3c17c86328847 0x1b2c042868d0c5a 0xf6c53183230386) (w 0x214c3b7878f02ca 0xb1462385f50f5a 0x132e25a8141191a 0x57c4648c0b0341)) (q (w 0x7cc063896d04de 0x18cc3e482470cde 0xbdc17c87251556 0x1a34321867f061e) (w 0xb1453187c30d96 0x1da44218785106e 0x5042c688390f4a 0x1294211881d0996))))))) (q (q (q (q (q (q (w 0x1dba063c515020a 0x2f943964423839e 0xf6c04b88b70ea2 0x17d4434885f058a) (w 0x132e26584d9188e 0xbe42348467120d 0x1a3444f830f0b96 0xb1453186cb0d86)) (q (w 0x210c41e88370a92 0x3492265c4cb0ed2 0x13241cb84cb098e 0x207406e851b1516) (w 0x14542528105018e 0x3746958d26818f 0x1a1c2a484fc872f 0x83c31f88c8898f))) (q (q (w 0x143c1368549129a 0x61c26487b119e6 0x20843ec881b012e 0x1b7c38484508997) (w 0x2324154820f01f6 0xb146a486851222 0x2f840e1462d8492 0x1dcc3c9884f07b6)) (q (w 0x1074136862d1086 0x61c264841719e6 0x13644cd80dd0492 0x20c380462d812e) (w 0x1f7c3bd83db0386 0x132c31687dd0ebe 0xe5c06e862309b2 0x188a265c105018e)))) (q (q (q (w 0x132c0a0862d89b2 0x28dc26444cb820a 0x132c31089e70ccb 0x4144cd80c7072e) (w 0x217c45b8750818f 0x20f445b8746820b 0x2e741ed81050bea 0x25a265c9a7191a)) (q (w 0x132c1f187018252 0x7243c944cb903a 0x7243bd4709909e 0x342c68947b18fbe) (w 0x2bca425cb9d0392 0x25c0948d3f06f6 0x1534183814f142e 0x188c06380dd0c0e))) (q (q (w 0x53c2658a16916f 0x13142608307116e 0x132e28a80c701ba 0xe4c45bc953012d) (w 0x13142658907891e 0x188c30380c7060e 0x241c42544cb81ba 0x181c26581bd0b7a)) (q (w 0x130418384c50c46 0x254a265c0dd018e 0x188c1c786070726 0x185a303c307098a) (w 0x329c004823d160e 0x8946a18b6b0aa6 0xc1c31089390252 0x41230bc0970aa7))))) (q (q (q (q (w 0x1cb2082c5f507b6 0x152436184fd1a5e 0x11c2fa885f14c6 0xd4416281050246) (w 0x227c17e830e820b 0x298c36586c30d1a 0x20e43d2883d0a92 0x2e7464682c5020a)) (q (w 0x207409481790bf2 0x188449c8a170c2e 0x37426083070996 0x25c28a84a5018e) (w 0xbf65d98008820b 0x24428d89970d22 0x188449c81290aa6 0x34443c34553860e))) (q (q (w 0x154c04b4617995a 0x136426081051122 0x132c3108939142e 0x41606e80c7060e) (w 0x41404b830716c1 0x1d1a063c0dd018e 0x15b2082c7510bea 0x2a2c26483a1075a)) (q (w 0x1a442b38afe8997 0x37452f80c68aa7 0x241e20e8b809097 0x25a4d3cb551971) (w 0x166c28d89e7984e 0x314c5018437087a 0x241c52e8301060a 0x18c426c85ab0c4a)))) (q (q (q (w 0xc14556490789a2 0x25c5018c53146f 0x18c4483847f186a 0x189442584d109b2) (w 0x241e06e80c70b56 0xb94501843711d5 0xc141d0857118a6 0x297426486130602)) (q (w 0x136426885ab0c4a 0x297420e89de94bb 0x148c42584d11336 0x189448383970ae6) (w 0xe5e06e80c70b56 0x2b34425caab012d 0x2dec04b4907860e 0x241c2b9857d0ace))) (q (q (w 0xc1c49c84c514e2 0x130c26086f30c4a 0x3740638397098a 0x22fc03488e4818f) (w 0x112465f88c080d3 0x13641118c3d13d6 0x310c3088d3c872f 0x2792224c27d128e)) (q (w 0x4ac0bb44c384fa 0x223c2248d190986 0x136469b8c6b072e 0x13241d6899b0c62) (w 0x5da1cbc33709a2 0x28ec38388bf00d2 0x13641cb851b19fa 0xe5e06380dd0c46)))))) (q (q (q (q (q (w 0x32fc2028d370ce5 0x251c51d887b0a36 0x10ac310860b0c06 0x2b8404b444984fa) (w 0x11241cb83071a72 0xe5e06380dd04fa 0x372224c5470421 0xc1443944c38cce)) (q (w 0xcdc26186648c07 0x25a261c0c7072e 0x3741cb84c30c0e 0x27ac10d8ce28987) (w 0x223c1268c53197e 0xeb41d081870ae2 0x18c42658d270992 0x3740638603066e))) (q (q (w 0xb8a19bc4d909a2 0x27ac600821b0aa6 0x34e4472813316ca 0xcdc26283071662) (w 0x3741cb84c30c42 0x12542284337818e 0xc146a28b54872f 0x34dc0fb80690602)) (q (w 0x16ac43d840514fe 0x250421d82ba8987 0x130c28d860316fa 0x16ac53f827d10f6) (w 0x31e06e80c7066e 0xc742fa88bd1009 0xcac2cd860d01bb 0x31c190831f0fee)))) (q (q (q (w 0xcae3898714818f 0xafc570812b03e5 0x10ee0178a3e866f 0x1dea261c3211991) (w 0x3222262cb9114b6 0x280a264c6590b5e 0x248421a44cb8b5a 0x8b6018822c8aa7)) (q (w 0x15d2301cc250e49 0x642303c24916ba 0xa6c16d460b80e2 0x199604389cc8c63) (w 0x25a379c8f909d9 0x1c4e18782c1148a 0x223e26b813309c1 0x1cba45ec9671529))) (q (q (w 0x3409b4907812a 0x3240cf4967800a 0x312064c0fd028a 0x61405e40fd831a) (w 0x2de05b8154939b 0x2cf2386c1750e19 0xf6c37949e5801a 0x296e3428a60948b)) (q (w 0x194a52ec6270a05 0x19d4137465387b6 0x288428646758b52 0xe7c1e04a6183ca) (w 0x117c27288308783 0x13a2272c80908ae 0xf6c2764a7188ae 0x2a8c5ab89da94ff))))) (q (q (q (q (w 0x14641c949db90b2 0x2b3c1928953030e 0x61e310857d0cf6 0x14661248cd513b5) (w 0x254c28b83c712dd 0x9242be8acf030e 0x1f3c2f585f10a32 0x14664928430830f)) (q (w 0x21ea4b7c08b132d 0x27c0fa49db87ea 0x9ec5b84a959846 0x4de21d813695bf) (w 0x276a21dc92707a1 0x276e21889278b4e 0x181a579c2d30575 0x134c26a8ae9071e))) (q (q (w 0x246619d89188c0f 0x178c57fc2970c31 0x95c06245b98b72 0xe861d0839284af) (w 0x2c1e0078009168d 0x2cc616c82d71711 0x2cf626081e30a0d 0x1fca5a3c6df012d)) (q (w 0x1ecc1dd4b539a02 0x1ece62b8a688777 0x2d762b6839f0271 0x2dc640f85f31029) (w 0x2f8a5c0c1c51745 0x327c4324b8b8c4e 0xb4c10a8b009723 0x2e8e2f788229603)))) (q (q (q (w 0x86404b4be1902a 0x29a41b6853e97c7 0x2f962f9881e94d3 0x70436d86430df9) (w 0xc1c28787650a62 0x2aac4b4820f0106 0x92466e826304ce 0x20742f788230f7e)) (q (w 0x1e0440a87ef0a92 0x1bf6269882109aa 0x32243df82491325 0x207c2898691159e) (w 0x20742f785f31046 0x134c40a881909a2 0x1bf626986fd1036 0x134c2a684b90cd9))) (q (q (w 0x1a4a336c51309a2 0x10c23dfc90d0096 0x1c8240dc4650206 0x3a37ec4d30dfa) (w 0x2dd44dc8c970432 0x1bc44b4860700ce 0x181e12484d30a26 0x1502390c30705d9)) (q (w 0xe2659f8389162e 0x28325bacc0b1725 0xb244eb4c01838a 0x208c2d589650593) (w 0x1fbc310881d0bde 0x1bf426988151032 0x2f96269881517ca 0x190c18788df1801)))))))) (q (q (q (q (q (q (q (w 0x250246fc1c50d1a 0x17bc41185ab0592 0x205440c87ef103a 0x134c5b886fd09a6) (w 0x13bc06689d68593 0x2992066c6210bc6 0x2a245604a658c42 0x20545d18a65171a)) (q (w 0xb242eb823709a6 0x134c40e8be50dfa 0x1bf634687128593 0x1c4e13e8b730b69) (w 0xc14532cb87012d 0x2dce2fa880496e3 0xa4614f82910b3d 0x2e8e12487f31555))) (q (q (w 0x2ba468b83450a2d 0x98c66e8af903e2 0xbfc18187a31326 0x2e8e3f982491746) (w 0x2f96048803f0185 0x27f453a890b11e9 0x242e413878309aa 0x12403287c50f45)) (q (w 0x30603880c50182 0x73c0e0890b0e89 0x2f243e047c58396 0x2882485c7c50ece) (w 0x20ba4fec4ef18c2 0x20940588ba30bea 0x31825d1c7c50ece 0x13c46324bc9897e)))) (q (q (q (w 0x20ac3f981910eba 0x12c59381549803 0x572593c75d031a 0x1e8c05c8269045e) (w 0x300459380ef14c2 0x27f45d18c5b02d6 0x2f4426987f31056 0x1d1447a80eb1792)) (q (w 0x1d9c4858783038a 0x2c9e3e081bd0f8a 0x6f40c884f10181 0x1a0403881c50e8a) (w 0x1e0c5e887c50ece 0x2bec0604ba39216 0x2c9c3408ba301e6 0x1d9c0de882b0fe6))) (q (q (w 0x1e0c0e287450f8a 0x6f406240c19216 0x2bec0608b27807e 0x1e0c0e2874501e6) (w 0x1fcc3e287671216 0x6245304ba39056 0x3cc57d8ba300f6 0x1d9c41587f302d6)) (q (w 0x1e0c0e287450f8a 0xbc4cc4ba39216 0x2e8c4fe8155006a 0x7143a280c1007e) (w 0x1fcc485878317a2 0x1f143b381bd1056 0x13d460b81548183 0x1d1401f8bd1037a))))) (q (q (q (q (w 0x20fc0b68783038a 0x242e3e287670182 0x29844ccc07b0189 0x20ac3f9816b1216) (w 0x7143a2803f037a 0x30441f816d0f06 0x2f2485c7c50ece 0x13c40c28155005e)) (q (w 0x2f440de890b1756 0x1e0c0e28745007e 0x1d9c060883f02da 0x2bec06241858f8a) (w 0xfc0c280f30302 0x5b43c181c50e8a 0x20ac3f980c1107e 0x3063e28767037a))) (q (q (w 0x2f4c08d897f11e9 0x25c0b680950362 0x7440e487450f06 0x1f143b380c1104e) (w 0x13a2060c723037a 0xbc0aa41858956 0xfc06280c30302 0x1c8e04c84dc8957)) (q (w 0x1f162e5858909d9 0x1954442889f0d82 0x64607581909057 0x179a212c42501f1) (w 0x20ba318c5df0c62 0x38c20348f5978a 0xbbc2d284191217 0xa2a4bfc277192e)))) (q (q (q (w 0x1e8a4fec259159e 0x9244ac89fd1326 0x23d4289897f0f82 0x1a1c5ed84fc9747) (w 0x20cc49685491a92 0x1fcc1248b430ae6 0x2e8c41687db0182 0x98a2b9c20111ea)) (q (w 0x8f4116c267045a 0x25fc2b987a311eb 0x131c6a445739746 0x20d42a5892d1066) (w 0x1f6c06087f3176e 0x98c117820f105a 0x15cc28d8249045a 0x15844a044c79746))) (q (q (w 0x12262448d228ac3 0x35222b9c483121a 0x131c41847db8492 0x2e2a263c8750f82) (w 0x30d42f185b70f7e 0x308a2dbc1e50ae6 0x92411647bf844a 0x9dc563859e8f83)) (q (w 0x4345b1482d9116 0x101a43ac1a10346 0x24b617785a519ca 0x146a20bc4171215) (w 0x2aa2485c2ed0492 0x16a25a1c30305fe 0x10342c78a910bde 0x103637b86ad085a)))))) (q (q (q (q (q (w 0x163e2fa85f30d69 0x2b2a356c51312d1 0x18c17a46b58c42 0xc3a548c24715aa) (w 0x146c50748899112 0x9241db822307be 0x7043b94acb848e 0x21845a280248ee7)) (q (w 0x135c433851109ca 0x1a3c331845f1062 0x215c4038467126e 0xf6c40f83dd06d2) (w 0xff2012c3d310da 0xf7621984350816 0x13b41de83670965 0x22ea1b3c3db09d6))) (q (q (w 0x77c58743fd81b6 0x12ce57c80968817 0x32ba272c62713dd 0x17aa288caa30be6) (w 0x78428446638cce 0x21b2347c6270982 0x352416082c50b6e 0x13bc31382490e5e)) (q (w 0x1a142f888591012 0x61c3f387af110a 0x17ac26087710382 0x20c442084d51622) (w 0x1d4a2dbc66309a2 0x9246a485b70586 0x1ebc44286850f9e 0x21040c381c10fce)))) (q (q (q (w 0x134441884d51622 0x17c440484c10ee2 0xa0a2dbc5eb0cc6 0x320a141c6191446) (w 0x32744da89930a2e 0x92414183070602 0x16dc33d81870f9e 0x189c33184d309aa)) (q (w 0x920c3c5f10bd6 0x29c430786090bd2 0x2724360856f09d2 0x8cc32a88850a2e) (w 0x70c4ea8ac31326 0xc143b88c53095a 0x17ac5b08263060e 0x210440488590abe))) (q (q (w 0x17c41248187109a 0x61c42681c90336 0x941808b60804b 0x962f888090bd6) (w 0x940c3c0831369 0x241c4da40258be2 0x9601287910be2 0x70e183816d05e1)) (q (w 0x15ca012c025012d 0x1fdc5b042838c4e 0x16de2f880250be6 0x22c4c9851715d1) (w 0x1c944da82490132 0x16dc18083050a22 0x17ac2f880250be6 0x3860708c4e804b))))) (q (q (q (q (w 0x54c0ab837d139d 0x56405a815686fb 0xf0603383c0816b 0x25a288c30711ad) (w 0xb346574025804a 0x249443c45b785a2 0x5fe0bf89cc8bd3 0x27ca2f5c0391811)) (q (w 0x1e1a2a9c1110aa6 0xccc2c242118422 0x1cbe13e80248cc7 0x2fe23a9c98d16b9) (w 0x18a43ae89c703c6 0x12f41828a788ee3 0x1f3e54387268f23 0x15ba1eac24d07a9))) (q (q (w 0x1b7406347e78492 0x2dbc5a448078c42 0x88c04b4809925e 0x8bc4ca8b88903f) (w 0x210656580969063 0x179a426c92f012d 0x215e16a86290916 0x1184430c1070865)) (q (w 0x23cc06d81b890cf 0xf3a436c0a709b6 0xe521cfc3d1073e 0x20c415f48bb865a) (w 0x94413e86eb174a 0x21ec07188bf13da 0xe401b89ea91af 0x241e002839491e7)))) (q (q (q (w 0xc1c1818b7d0c55 0x15ac47282f51692 0xe7c1e8890717aa 0x9f4099812d005e) (w 0x23cc5b28007000a 0x27361108096926f 0x24de49b827d057e 0x28c10d8d411795)) (q (w 0x25a051c27d057e 0x28c090812d026e 0x15ac47282f51582 0x241c5b2800704fa) (w 0xf4428084ff111e 0x2e7c47983cf073e 0x28e5b289370c4e 0x25ea09bc0311979))) (q (q (w 0x174c30289d904d2 0xe7e13e859d173e 0x21ec0af83f5140d 0xb8c232829b132a) (w 0x22342a185dd1042 0x3ec13e839f0a36 0x1d0c0e2881313d6 0x4cc0968781168e)) (q (w 0x2d9447989eb0242 0x4dc05189cd026e 0x205c3138be08147 0x7f227fc0a30026) (w 0x174c5ad8b6f11ae 0x9f44f084ff059e 0x8bc40c87ef0146 0x13fe13e82b3109a))))))) (q (q (q (q (q (q (w 0x140656f825107f9 0x9f456f8c1505e9 0xaec42085dd8fde 0x1e8227fc27d09fe) (w 0x2452426c94707fa 0x204c0e2888d88ca 0x235c09587810b4e 0x20643f787a10cf2)) (q (w 0x208413e884d05ee 0x1fbe54880968f43 0xb4416987430f42 0xa5c2ee8251171a) (w 0x27ac1db82c1109a 0x13fe051827d09fe 0xfd421786fd0d6d 0xd4c315860510f6))) (q (q (w 0x2df451d435385ee 0x75c516442f8ba6 0x23b40b5896706a6 0x3ec008839f0a36) (w 0xedc217806917ee 0x15742a0896a86a7 0x1776168812516aa 0x23b41a988a512cd)) (q (w 0x10bc2ee839f0a36 0x1b41e8887f0676 0xba4128824d00ca 0xd4e0348bf7076e) (w 0xd4c17a80631735 0x279404b435384fa 0x111c507439f8022 0x10be1e8862f0a36)))) (q (q (q (w 0x1674138852916b5 0xf44217821d0a7a 0x1334128806500da 0x9f41a9839f13da) (w 0x2d544a1427180d2 0x27b4128883106a7 0x10be14b822f04fa 0x9f42ce8605173d)) (q (w 0x2d545b789e08bbb 0x18c1e885dd0a7a 0x8bc14b842f00d6 0x1a413882bf0576) (w 0x14f4681427184fa 0x164c4dc8ce312c6 0xafc117829b16aa 0x174c30288cd0666))) (q (q (w 0xaec29181f711ae 0x68458446fd84fa 0x1e861878685110a 0x1e840de80b70a09) (w 0x233420f86fd0106 0x57c0b980d50c56 0xbdc21786050e0e 0xa6c2e982e30582)) (q (w 0x148c13881f711ae 0x9f415f82bb045e 0x235c14d8b5514ca 0x8bc138852303ee) (w 0x2de13e82bf0576 0xc7c45f8ce503e1 0xaec05b8a0f0bba 0x2de138827d057e))))) (q (q (q (q (w 0x7cc0fb831f141d 0x1c1e47283fd0dfb 0x283c2ee83df076d 0x7dc4208ade8bbb) (w 0x9c405b87070bba 0x3a41f480a89027 0x93c289856b0c5e 0x92443540a98642)) (q (w 0x1704315832f0152 0xa7c30288130ba6 0x235c56f81270a02 0x17742918cbf03ee) (w 0x13fc13880b70e0e 0x10bc45f40a38146 0x2a613e82bb057e 0x25a051c0a30c45))) (q (q (w 0x30f404b40b7848e 0x9c61038ac481d3 0x52a217ccf7012d 0x117c274414b82ea) (w 0x174e22f84ec89ff 0x1cb22eec72f0571 0xb4c2ee48138122 0x2ab404b421b8436)) (q (w 0x21ac41686189033 0x222c28d81f71a6e 0x17c4034829b1476 0x210656582ba905b) (w 0x4b43c781c51421 0x34dc497816b19a2 0x235c28d81f707ea 0x21a43a88a3b10f6)))) (q (q (q (w 0xb3c166829b105a 0x23944bd815f1082 0x21542f888bf00d2 0x207c28d482d840e) (w 0x20b414f8bf71476 0x3344218482d8be2 0xc14435482f905e 0x17c41db82151706)) (q (w 0x21aa420c097105a 0x17c40ba8171187a 0x146c4048b7a909b 0x17c4672816f02e6) (w 0x1be409b8a3e9013 0xba4420884d1012 0x202604b88550be2 0x249443d83f5105d))) (q (q (w 0xc3c48a86850b4e 0x21a43a881c519a2 0xb4c168878f066e 0x2e0c33c82c11062) (w 0x3ec11e82471596 0x25c40480a913da 0x201442a85f105ee 0x4dc1344809905a)) (q (w 0x2e0c10a89eb0e0e 0x2394034882d047a 0x202604b85f11012 0x93a383c0690e0d) (w 0x7dc1118adf0a02 0x17c41ef8a0f0a36 0xedc15d80b70a03 0x3a2416c5f116ca)))))) (q (q (q (q (w 0x252c481886b1076 0xaec280882d13da 0x17d42f88b65076e 0x345444440e99012) (w 0x240c17b85018f0a 0x2222416c15f1296 0x276c2e4482f8582 0x1a1c2328925113e)) (q (w 0xb4c18787930d0a 0x20bc39b8ab10f06 0xbdc160830508ee 0x6fc4438a0c905f) (w 0x326c3ba88350eae 0x20242f685f1105e 0x6fe17b80e90582 0x4b40df830710d5))) (q (q (w 0x57c41681330242 0x17c447289ed1582 0x3a416088090bea 0x2ecc3db41bf81f6) (w 0x300c09b8005049e 0x9a4127482f8be2 0x20242f6882f040e 0x140df80e90566)) (q (w 0x93a417c5f1026e 0x141038a8d07e6 0x2f52420c5f1026e 0x14127884d87e6) (w 0x4cc2f88137000e 0x48407489d9037e 0x221e2938c5490ff 0x210443f821b1466)))) (q (q (q (w 0x6fc2f882e9105e 0x20bc426879c905f 0x1400381370266 0x1b1a3cec1bf0be2) (w 0x17d423b87851852 0xacc07d82c11012 0x1c1c18380e905ee 0x2e22363c5f10f3a)) (q (w 0x1464342435386a6 0x49c3f786fc8a33 0x9441a982d10d8e 0x6fc3ce8707052e) (w 0x49e43580e90be2 0x32ba0dfc9cd03e1 0x1b1e4728ac1060a 0x88c1a9851b1519))) (q (w 0x49c4f5822f047a 0x25c43580e90be2 0x8bc40485f50d8e 0x17c409380e913d6) (w 0xe990d6 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,9150621010532305518689),(11,80274013634694),(12,9445854496203233648866),(14,3813882065134531181969828853543102339344777250),(17,9482765999298917818474),(18,242),(19,96218408624263),(30,569519521424225367597751271618),(38,7822338328240803946633),(40,73450914556265487358607560),(42,50780788066544879878111366),(44,454634856505781752285016908601761049657410),(52,133603280740491),(55,66800715464475091397607563),(57,26296202859679909463449626),(73,8191291231262276206737),(75,174),(81,133605562441806),(84,133602944958614),(86,927837191354318991),(87,963870386419859607),(90,65288783350142316842197135),(91,1400971),(95,1094503917570736158),(96,14362001441),(99,133605495595214),(100,708186330525489717430808944659),(102,5132066197616582729787002551025848),(103,34456821063449881121734662),(110,15839289435),(112,806231205188165775),(116,15704973490),(119,990891434562527379),(122,1094503916161794222),(126,66800826230511226116513928),(127,1040450275608092807),(130,15704719384),(133,1139547611231781084),(135,116010826260627),(137,129204093173790),(148,8965991421516390310022),(155,133602944868487),(156,1062978719843991756),(158,1139544312227045589),(160,123155906789409),(161,8560329705972183711912),(164,16926990841650492131721238),(165,827009236169709320116609089615),(166,8523422700980246069390),(167,1917157),(179,222849155601896803509655912454),(181,17248731222),(189,133603280543891),(190,12618090910408166268950),(191,66800826086393288456257672),(194,12987070831177367224352),(195,15772016655),(197,1917072),(200,66496823744058005826723980),(210,61057026490673648194666635),(212,85222285762590),(223,873798944232194186),(225,139099630723229),(230,711654513232846881),(234,74962366992199753001402566),(235,123705729720462),(238,37481017459632091190165538),(243,1013423729169260689),(246,1392782),(248,873790146729820294),(249,873792345753075846),(250,873796743799586950),(251,124804368777350),(252,220458792681506),(253,873791246241448070),(254,873793445264703622),(255,873797843311214726),(262,107214464712872),(264,554644894154690283673531711518),(265,161635054706694),(269,136901479964807),(276,8523413684433464967302),(277,9445854489604351402151),(278,1035927981598785704),(290,4464575989931013570585),(295,1053937981860438154),(299,7674696810111240904840),(306,1040427732599685255),(311,1378164161628233746),(312,1139543758846927018),(316,136355079921832),(321,76472970819354881825120401),(325,138554237223087),(328,133604757184693),(344,563003285641297949),(347,1008919576832491553),(350,4381495706021814894946548746158214),(356,15101321294),(367,136351858475160),(368,12617859123),(382,8412526041763293544583),(388,76472675473257231524511897),(401,29319845686869884500394006),(402,139103992914074),(405,86871888756769),(410,8965991416568588058758),(411,532372856547274895651708911754),(414,11745239179),(418,133602072543379),(419,12027736546106405347334),(422,1099011913835520147),(430,963883583378350214),(431,1035941177416278150),(432,9482743481300378353868),(433,96723511441667733122908192),(434,1121523315976626377),(435,67797768020185367873231949824979607566),(446,4624936620792319960538468557439124),(451,8523395679932774531207),(452,74961924229800240000393382),(455,103365838348427),(457,113263389532298),(458,128656552321162),(459,5030592243830799285141530316308630),(461,1616849446132883526),(462,500916249595990120877827675837286534676546),(463,1269899),(464,121509860958346),(467,1026942225639678146),(474,972895730972352647),(475,133603012305062),(477,24181431311140196295327758),(480,14027415695),(481,9445854489054595588249),(484,10551929453568162258970),(490,138554237534347),(491,12987052816778052313120),(492,1117015867252736089),(494,846853145309220564801958363154),(495,116009685147786),(496,1013426478418354370),(497,68916963040788673559994503),(498,932356186829086879),(499,117112015798416),(505,1022413334157312135),(510,12617703571),(512,999917329071677587),(515,117661972979858),(517,65289410557456870878118033),(518,123323051700608133906350132),(519,931043344219167655751412285492),(523,121510397894811),(524,133605831123122),(528,633893310382781762451931373708),(529,1053928081825996833),(530,995394484165582994),(532,284755528881373903497283764246),(535,13893034119),(541,8634076139426088599690),(544,9445854489055267061929),(548,8596669180440627240992),(550,67103352950441143818174599),(557,122408203798455938494070850),(571,86871888822305),(573,8966153548904489402536),(577,633894217187867487857183760529),(580,9445746397714729607313),(583,129205234016395),(585,9150688561780017922200),(597,534852967017569493424480067719),(600,138553498763357),(601,93469830946951),(602,1916995),(603,129205032837289),(609,16376553667),(610,963870386419859479),(611,14362787926),(612,616567590220394194411441193128),(613,9445854495651665715369),(614,1094503914349478027),(615,1134992876326101023),(624,8191327264457945694343),(625,819742553087795254),(626,9335065933273747759264),(627,1117019716349272262),(638,127248408177052279909048358),(639,12987052816778924843040),(640,47758325664285805351485462),(648,139100167594141),(650,15704965174),(651,16242229475),(652,1445703864736694294),(653,15705358563),(665,36573843430029008950460454),(677,9335174031210347692199),(678,73450951463264434129584322),(681,26297162157928485549760526),(683,136355080093896),(684,37481017459632091525709858),(685,128108541313192),(686,136355079848104),(688,626472924476817982466171535513),(689,927841585306673206),(690,1121520017039089872),(697,633901773084934055630176723089),(700,8744783628215627874498),(703,1058458625931321514),(705,130307833036972),(706,138554371571884),(707,133605763907758),(709,113811198886023),(711,6715403057437327712310),(712,7852417075),(720,1094498969097773234),(724,13724936101522781667380),(730,8966081491310451245194),(731,833266547921461338),(732,9445872513348978540725),(733,9335169516612449837210),(734,8191228170419582525597),(735,1135041812513849524),(736,1135043461982617780),(738,206716307021912),(742,68916963049800271264268430),(743,1396214294534086678),(744,1157563659142766772),(745,12987052816778589241376),(750,12349530278),(754,76473302905787504613982402),(756,15237447501882203758617),(757,13355827335),(760,1982698),(763,1837536825339363418),(765,4612231005115496464416),(767,3579078225696647274521),(768,6715331001493094449206),(769,85771570896923),(771,73450914551760239202132143),(773,66496823744058005491163275),(779,123155906756641),(783,76473561155699287719903404),(790,17181630623),(791,69521425946094037854437510),(792,77380439978838847558844568),(793,213311967100962),(794,4206308037359239970834),(795,1392655),(796,16617317571321613030285861654378921990),(797,224856839192610),(798,3449143),(799,1400676665629884454),(800,3514655),(801,3547423),(802,1860017436120989718),(803,113811198918815),(804,2351385),(805,3514649),(806,3547417),(807,129207784284314),(808,1612355193965133894),(809,3579064710502268796942),(812,1099011914909532372),(813,12322888965331752706122),(814,216060746170402),(815,1783493629810917466),(816,1153060608667230421),(817,138554371645612),(818,839347225355548572468436393994),(819,16980386014),(820,3763586179589405425670),(822,626471110792954177688757313730),(823,3186995),(825,67102135172563114608607318),(826,37481017459623292949651474),(827,8191327264454456033427),(828,7158160953350030549130),(829,1153060608600146093),(831,3547447),(832,11611119755),(833,80273610948675),(838,3547457),(839,9335065933272942092441),(840,139104530219189),(841,534854176828936409132123234440),(842,1153060609204125877),(843,963870381855465495),(844,3252563),(845,16912924726),(846,3318087),(847,139104932823221),(848,101167352135815),(850,3481935),(851,1121529913046130869),(853,9482639882013656686742),(854,8966176092742692978826),(855,11437373169657520209951),(856,29319698112917294823981078),(858,9335151508263938785451),(861,215511124467718),(863,711649014735487006),(868,1035914782559707169),(870,702641815480746012),(871,9445868009750827507913),(872,5829828728713110102049),(873,1139540463198109884),(874,8523350641186648252554),(875,9445854495651665469621),(878,17181630671),(879,129204361674894),(880,100617461948573),(881,136351656902713),(882,1116972981198831736),(883,5192920855579188991284660154302664),(884,129204563075226),(885,1099011909875818634),(886,67103352950434546278785162),(887,6383294111765278867592),(888,1094503917571096746),(889,1445708812606111776),(890,8412683685340961161351),(892,1053922586415644778),(894,8965941872572694085766),(895,4464580488581496635424),(896,1094481374696677510),(899,1094478075826200710),(900,1117015863494377505),(901,1026919683100868776),(902,129204562944139),(903,109962371203209),(905,8966081491310451318922),(907,9187519004481060266153),(908,544988887400284185),(912,139100167684253),(913,67708074110142646372671631),(916,65289853522512868277403784),(919,1499315),(924,684627416971264024),(934,810742502202212376),(937,9298217483320887460012),(941,8486466160789045043374),(942,8412728729037172129949),(952,616563056637872153013479776401),(953,1116978477548183583),(955,1135006074090520730),(956,11745411211),(968,139103322087597),(971,12148097178),(972,116560246309013),(973,819735405792378934),(975,1896081970556502072),(976,76168156077095696340303886),(977,963869287847886934),(979,80273610948698),(980,1008886590141939808),(983,86441553801710807428620317),(984,1008906382692761633),(985,8560329705974331457736),(987,1135006073687965820),(990,819754099772031030),(991,1040445325121503367),(992,1058472368484507816),(994,113652014096591921078534176),(995,133605831155925),(996,127005338247303),(997,1044962120431952041),(999,123159127916625),(1000,129205234163866),(1005,11806974659750917505056),(1010,1094503917571219669),(1011,129758144512175),(1022,626472924144776597936163848386),(1027,133605629862103),(1033,1053938529669800042),(1036,13020659885),(1037,12618117929806504124441),(1038,15705161806),(1039,15503646887),(1044,1121530462734844057),(1045,10588976087196414443552),(1046,6973567391477772255254),(1048,8412548558112096051354),(1055,963856642323038294),(1059,1008905284121591904),(1061,13020659882),(1062,601703543191873310455254597767),(1067,1121523865665069209),(1069,1116991675178483832),(1070,12617826443),(1072,12617969311017995788313),(1075,12618009843414642122777),(1077,2064618),(1078,932341340871843987),(1079,3579078226246335963158),(1081,1094503914685259949),(1082,8296213649545309759541139105619982),(1083,1504255607157899334),(1084,12618009843415447429145),(1085,134156727763127),(1086,999912930287362190),(1088,8117414157133615882380),(1089,3383655),(1090,3383583),(1091,130304208887976),(1092,2213861508018545573910),(1093,134156727582867),(1094,36574286079813789839261721),(1096,123155906691105),(1097,1044962120431952007),(1098,4543715360910757142967413239840904),(1099,1121529913046376658),(1100,1094503917638443206),(1101,2941215),(1102,12617924635),(1103,3449209),(1104,1040450275608510671),(1105,1153060609204125869),(1107,119311374639250),(1108,571996609764109550677930729494),(1109,1094481374092542086),(1110,8412692696941886718105),(1111,13892706439),(1112,3481959),(1113,76472675437228434505547921),(1114,36574286124867380446691360),(1115,15839617226),(1116,36574286124865180886564896),(1117,128656485195914),(1118,1292586424671485966),(1119,133603280740506),(1120,9150625517433353994438),(1121,100617260703894),(1122,1013406134097330321),(1123,16711950558),(1124,1396182408629731366),(1125,15839617219),(1127,16443154586),(1128,8412670175645416308881),(1129,1026940026280878283),(1130,1040449725382910154),(1132,3579060207452397428761),(1133,1153060607593193651),(1134,129758144094347),(1135,15975682056398657806361),(1136,136905506832565),(1137,1044962122311000233),(1138,133603280740522),(1139,73450766883216111613165715),(1140,1153060609203740843),(1141,1139547611231568050),(1143,139100167577754),(1144,1013428127551529110),(1145,133604018937991),(1146,1035927981598810280),(1147,3514721),(1148,2892097),(1149,3514703),(1150,1544801199621603384),(1151,2064579),(1152,1008910230916923488),(1153,86322065752154),(1154,1134987379708313724),(1156,76472970819346635487969433),(1157,1035952721482891439),(1158,9335079445721964413122),(1159,127005875364010),(1160,3383607),(1161,9187573052624927580329),(1162,4464634531777025081376),(1163,2213861520664204410902),(1164,60147306544628731920924694),(1165,16926990787607296603275286),(1166,140754468774108),(1167,3449175),(1168,2810143),(1169,26599578080260235488083990),(1170,3383639),(1171,133602944655443),(1172,42539920811647061545123026953431130257),(1173,26599578134329822517215302),(1174,8966135551000600608946),(1175,1040432131183337622),(1176,2892119),(1177,77380440028378443594170535),(1178,1117015865104793657),(1180,140754468774076),(1181,58639839060347777887608966),(1182,8191142586633432547467),(1183,896308694488260742),(1184,1139547611231617208),(1186,16309330098),(1187,12617924747),(1188,941344690761965702),(1189,87421577379930),(1190,15772016806),(1191,999895335215218827),(1192,122060220686486),(1193,129758144315567),(1194,932341340804694166),(1195,1139547611231699122),(1196,1094504467595583658),(1197,96217402032263),(1198,3383631),(1199,3579064710502537232398),(1200,1022417731398590602),(1201,1094503917571162290),(1202,9445872513350522175704),(1203,963857191877664907),(1204,1058470171071824010),(1205,1035945575462789254),(1206,133603280502931),(1207,96218878451851),(1208,96218408665227),(1209,15503745190),(1210,1612355193964904486),(1211,128106460790951),(1212,121508115734677),(1213,1053945678844510380),(1214,1094501718413795543),(1215,133605831131317),(1216,13892968587),(1217,129207784300683),(1218,8634008580482332352650),(1219,3481969),(1220,9298253517067185127626),(1221,129206173802669),(1222,138554371612844),(1223,3514711),(1224,65289669010057027776749704),(1225,127005338452137),(1226,12416622746),(1227,11745468558),(1228,7674768860558251925640),(1229,123160135016604),(1230,30225580694789332557447174),(1231,1693488165703065656),(1232,1400686012351053880),(1233,57128423450335020332531856),(1234,175934544478240),(1235,76473745663674068514472104),(1236,12617859219),(1237,13872496542762075086873),(1238,129207784136843),(1239,129207784038539),(1240,1657384043480358991),(1241,109413152178311),(1242,15772016782),(1243,1288114707726852110),(1244,103915594293390),(1245,222108060123170),(1246,65289410570967669760229511),(1247,13892837519),(1248,113647550331341190040584248),(1249,544755278406032920444406988938),(1250,2515308503280075497729613917339700),(1251,9445746397714998075537),(1252,3449191),(1253,1026942225639629000),(1254,12282290311),(1256,9039931536143424225474),(1257,8412728726839155589314),(1258,10551947455322220896270),(1259,9187505493132019597506),(1262,13872496542762007986201),(1263,9445854496202361077960),(1265,8486326528305781694598),(1267,136904701427881),(1268,1094475876803010707),(1269,133602945056918),(1270,133602945089690),(1272,1441253592094179353),(1273,10551929453568162258958),(1274,8597223194669492920498),(1275,299610809205066857429355151382),(1276,5903665248452677296264),(1277,1135011021960085660),(1278,1067482319471108269),(1279,12986944727638752886809),(1280,9445854496201354322089),(1281,1153058410180837545),(1282,11745214503),(1284,999917878962176135),(1285,128657893859424),(1287,133605831098551),(1288,26599578134303431016529945),(1289,1099011915513651410),(1290,16926990841650492131688462),(1291,9335079443521531822237),(1292,1441220603993653277),(1293,8523395679382683246727),(1294,11437769533703795957782),(1295,8966176072399915933830),(1296,8412728726838417309849),(1297,16443154602),(1298,873796744135131270),(1299,62871522074282909435568268),(1300,69521425950599287017750671),(1301,77682819057231393572929642),(1303,711653962269073441),(1304,9298276039463032750258),(1305,1139547611231781052),(1306,8191142586083274047633),(1307,139101241467053),(1308,601708380518645410685210747014),(1309,134156727894199),(1310,4464634540023362289696),(1312,129204361617547),(1313,1153060609204125853),(1314,1445708812606103584),(1315,7158124910807975280774),(1316,7637740263871517638790),(1317,29319698112943136233275424),(1318,26599578080272879938953242),(1319,1121529911972389045),(1320,999913480378728583),(1321,83569394008097),(1322,69823804979450584575099014),(1323,1040450824424702118),(1324,873794546387083410),(1325,1020139972958652042525473701920),(1326,9335065933273747882192),(1327,16980582622),(1328,5192861427202936619512059309269137),(1329,1585320401323024416),(1331,29319845722928921377816598),(1332,70126220951341723503149250),(1333,62871558931738411075223692),(1334,849304247537269564589394559008),(1335,127008760782983),(1337,9298276039463033012434),(1338,999886538719502471),(1339,716156463526002778),(1341,544757697290793403921059741836),(1342,999917328870269063),(1343,1585320401054588960),(1344,623996742166823858302160109778),(1345,1094504467595583690),(1346,129207784546474),(1347,113259362132049),(1348,1925291),(1349,1139544311555875029),(1350,1139544311555596466),(1351,1139544311555612853),(1353,140752052740307),(1354,512565815771121345115649622159),(1355,127005338222727),(1356,127008761045127),(1357,127008761258150),(1358,26296202859679909463449614),(1359,3579064710502537543712),(1360,1135043461982617789),(1361,1089970077414260850),(1362,8191142586633432514695),(1363,8191142586633432539271),(1364,1026919682832433320),(1365,106665245794474),(1366,106665245794477),(1367,1058472916629209118),(1368,810742502202261534),(1369,824256600088977543),(1370,9298276039463032791223),(1371,11946795162),(1372,136351858450599),(1373,8523413693231168536710),(1374,1094503917571063974),(1375,1094503917638443174),(1377,101716571013289),(1379,121510397894802),(1380,9445872510601138765996),(1381,8965946382771337650327),(1382,130307833036971),(1383,139103993348269),(1384,96218878525582),(1385,96217938935951),(1387,1008893738108371040),(1388,1013397337601654926),(1389,1116976276981891161),(1390,8191142586083341156487),(1391,100616723685523),(1392,968374537145409671),(1393,716156463526002742),(1394,51989713904173907562283144),(1395,55616491358518594042486920),(1396,1058470171071864970),(1397,129207784521903),(1398,8966144543903720997018),(1399,114912791191690),(1400,1013432525933666450),(1401,1121496924475957398),(1402,96218610016391),(1403,6641616083341446094878),(1404,788223404620783751),(1405,8412728724089973784721),(1406,11745288327),(1407,9445872510600199217333),(1408,1121502972125503657),(1409,129758144512139),(1410,16443154571),(1411,68915929865478614002499726),(1412,16912728094),(1413,1013431425616298014),(1414,134705611301043),(1417,9445854489604351516841),(1418,1094503917571219657),(1419,128104850071694),(1420,9445746394416597434513),(1421,8634076139426289926282),(1422,11745353867),(1423,7896161342680993431751),(1424,138549069045790),(1425,74961924229792541808378024),(1426,12147990675),(1427,7674534665130150518817),(1428,134705946468527),(1429,5192861427203010438015751233749152),(1430,900812294585450633),(1431,65288746582760457151651976),(1432,9187505471138766872729),(1433,1008925627905581208),(1434,8670897555134318182538),(1435,15772459214),(1436,9298194954321929101383),(1437,1094475325906346131),(1438,77380587521269540660158609),(1439,1117019716348870822),(1440,1099011914909589718),(1441,1026924630634725533),(1443,15771943054),(1444,711654513434615946),(1445,130302598029450),(1446,1121514516997619865),(1447,76171477315285562605101225),(1448,139104127172781),(1449,122060287795286),(1450,124806650757288),(1451,1026921332368310440),(1452,1026919682631073959),(1454,1062978719844016334),(1455,1693419988130259000),(1456,129205636923567),(1457,123615100178952994481725446),(1458,133603012305031),(1459,1139547611231649980),(1460,106393736979051713214545950),(1461,8634121186418619629703),(1462,1153058407831904440),(1463,97868280340619),(1464,16979959955),(1465,15705071707),(1466,11437373169657520054287),(1467,1094492919300546707),(1468,8486430102296889712670),(1469,1022418831984132266),(1470,1121521114201645228),(1471,1116980129165262968),(1472,270246216292581401),(1473,1053941280395296874),(1474,824254950418882710),(1475,103365838479507),(1476,1026919682631098536),(1479,1139547611231748280),(1480,16913317990),(1481,11437373169657520111647),(1482,98967590600848),(1483,702645114417979425),(1484,544755279439118145865691332752),(1485,11409866894),(1486,15705309280),(1488,16913268832),(1491,7932973744041330139274),(1492,140754200338648),(1494,138555110088899),(1495,1157543865919889555),(1496,12322888959833724805134),(1497,96218609991815),(1498,6457081089160232771719),(1500,16913186902),(1501,1441218407722090521),(1502,5192861427203010442511651326632081),(1503,1860039977720168462),(1504,9150625516330419536014),(1505,8965991416568588058769),(1507,1040432681274515591),(1508,68009641239055374371422353),(1509,86871888846983),(1510,633894217187867473561049571473),(1511,8191142586633432547473),(1513,716158662683549838),(1514,1094498968627724434),(1515,11745411087),(1516,1292586425543942176),(1518,96218677100583),(1519,35893496777464856511355680779783962758),(1521,15503532199),(1522,7674633752569162375303),(1523,36573806509514315025088537),(1524,616563056637872157411526312093),(1525,9335174031210683621558),(1526,9298217465724473000070),(1527,96218408804497),(1528,73450914551752541345202310),(1529,9187442420744721891414),(1530,9335119957774893990056),(1533,138555110015096),(1534,1441218405239021600),(1535,13872496536165609562167),(1537,1417387),(1538,1058456975053267114),(1539,188030850195478),(1540,1360014),(1541,319503),(1542,127007485976711),(1543,1179773),(1544,11843201539279130345503),(1545,4575242923781233328156),(1546,106664037671058),(1547,1237127),(1548,10470006812),(1549,15772123290),(1550,9298217455280857514138),(1551,9445854495652940767411),(1552,15772041370),(1555,1121523314097250473),(1556,1359887),(1557,3210003715043029680153),(1558,8597191663976556691608),(1559,633900564749405747211666915480),(1560,85771571437661),(1561,100617059377294),(1563,136904567415000),(1564,9335174031210079502548),(1565,626472924476795471064164876460),(1566,626471110534483560382556504203),(1567,4543794589073271407305006783791240),(1568,9335110969818904633500),(1570,129758144356491),(1572,136351656837177),(1573,74960558977053760920043654),(1574,134702188167317),(1576,1139536062735253658),(1577,8412526040113757798556),(1579,15571148995),(1580,7416487435122425118868),(1582,1103507265045233832),(1583,138550679658550),(1585,4381495706021261492624337325392006),(1587,66498779112442267255906444),(1588,55617266144289887205113992),(1590,7158183478496603816082),(1591,1008892638596743264),(1592,122609438769182),(1593,122601586933790),(1594,85771571437601),(1595,626471413319574999823797420203),(1596,1612413468081176614),(1597,8523418179785748267146),(1598,8634098644228005576842),(1599,9445854495651665453209),(1600,13208332681419566997542),(1602,73450914529229594600824966),(1603,74962366992199753001443526),(1605,16643981419),(1606,16644915320),(1607,65288156192370657376403591),(1608,15705358438),(1609,8966144558197707735208),(1610,73450656261288018413158559),(1612,67405547493827958780666004),(1616,2064528),(1617,76171366634821669298192538),(1618,7158165463548002771082),(1619,9335147004664311414965),(1620,846774597085003922),(1621,5192923331459341321992208565862552),(1622,86871619936289),(1624,954862089062776981),(1625,9298275989428407902297),(1626,9298122867041077305433),(1627,465519862336850895076083253388),(1629,42540427931314621952137295499015561368),(1631,1022435325195247754),(1632,1117019716483563715),(1633,9298217473974568583338),(1634,129207784521867),(1635,55616491367525793297227912),(1637,9298226495469085237418),(1638,571997215260455925765106925736),(1639,69823878761926028430770344),(1641,133606032556246),(1642,129204898619561),(1643,873798945037435014),(1644,65289927079803932852248712),(1645,129204361732238),(1646,129204361502859),(1647,74961924229789240857280646),(1648,433331305990408097205903802502),(1651,76171477315257522508087430),(1652,9335052407077675983005),(1653,7158183477944901517446),(1654,123155504037921),(1655,716157561896443937),(1656,55616380669045303061651592),(1657,1139544310817661106),(1660,133605763948718),(1661,1094498968694833299),(1663,1597584),(1664,122060287959235),(1666,8191327264458147504329),(1667,534854175943384603354314457224),(1668,999917878961627271),(1670,15704768542),(1671,1053965468711075873),(1673,86867928891425),(1674,86871888314401),(1678,4929105909737559610537468450955402),(1679,123155906248737),(1680,113256207958097),(1684,17181712599),(1685,16980386007),(1686,85768417263649),(1688,1392806),(1689,108207347069418485685207070),(1691,1094501717473943687),(1692,8965991421516927180934),(1693,124805107114118),(1695,1044962121572802695),(1697,1040455773166362759),(1699,1026919682362548363),(1700,11806790001720499306528),(1701,873794546454118534)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2575636 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x514146841303b9 0x17d42114127861e 0x17d468741dd9a5a 0xd4e0ee85111a26) (w 0xd4a211c627173a 0x2bd437c435389be 0x251c5fa897b1102 0x2bec530879100f6)) (q (w 0x16cc2d887510e5a 0x1b4c3c78619038a 0x17c418385110982 0x201442a8423037a) (w 0x1cb426a85728d8f 0x7040e5878f0ea2 0x215440286c70ede 0x1b1e1a98b9d0846))) (q (q (w 0x72c08285730e49 0x1fdc68a876909aa 0x2f944bd45739076 0x954082872515f6) (w 0xbb40e285b11206 0x1b4c3c2861905de 0x15cc18385110982 0x1b1c2fa87f71076)) (q (w 0x6f42f88353173a 0x21421a9c86b0846 0x3437544238392 0x16c62d5859a8ae7) (w 0x2d02363c62512c9 0x189c59e46d3900e 0x16e631285b88dd7 0x1bb23c7c1e31791)))) (q (q (q (w 0x148c66946ed9a02 0x1e7600389e28f23 0x1f9a1f1c32d07c5 0x340401e47ef93fa) (w 0x202662b8a68807b 0x2caa106c20d160d 0x77c255482f89a2 0x71e0e385fe8957)) (q (w 0x1b9a2d0c5a11259 0x80467045ff9752 0x170e2e180128dcf 0x32ea1f1c33107c5) (w 0x16442e448418c4a 0x15c4f945918862 0x2945d9416782ce 0x146628c830e90ab))) (q (q (w 0x214243fc11b15b9 0x256c09d48819416 0x223e0dd80e90856 0x169c082888d1919) (w 0x6ec44780df0b3e 0x297c37182f706a6 0x21ac17780e90be2 0x41c2c787dc911b)) (q (w 0x17c42cf83f50862 0x163e646846501d2 0x7cc0fb831f0b45 0x1a142d389250b1e) (w 0x3234232830f122a 0xbdc1a985f1020a 0x3a437182f5048e 0x297c44680a105de))))) (q (q (q (q (w 0x2914187458f90d6 0x41423082c30b47 0x136c28a8b9d103a 0xbbc17b858f09aa) (w 0x7da2c7c35301d2 0x6b45ea851b152e 0x10ac2c7817302ea 0x32c33a488d8be2)) (q (w 0x51415482890826 0x119408382c71356 0x1bec35b867f0c9a 0x28454b40cb924a) (w 0xfca0a2c6f910be 0x252c11285450142 0xcfc0a285f5107a 0x10cc19d8985103a))) (q (q (w 0x297c64684650196 0x21ac2fc83530b1a 0x41c2f8817302ea 0x1be20a2c0e90a2a) (w 0x28441684138bea 0x2444155820f04d6 0xbdc161830f0d0a 0x1454083814505da)) (q (w 0x5d40b98105111a 0x25c1a980e90b1e 0x163e209894a828b 0x28d40c5464d82e6) (w 0x46c2094675828a 0x91c33a811514ee 0x2841334675828a 0x20b617a81750c9a)))) (q (q (q (w 0x17c400380a11099 0x168a426c42b105a 0x146a2d1c2c508be 0x2cc45c7885f8aa2) (w 0xbdc2d18c8d12ae 0x213432682ef18a2 0x136c4a28b9d103a 0x8f4123867509aa)) (q (w 0x21ac1a985f1105a 0x25c0748515028a 0x168e3238096828b 0x22d2323ca6d0861) (w 0x2dcc3fb467588be 0xc141808b54905b 0xeb456682f2909b 0xbce30c8a33082e))) (q (q (w 0x16ac3128a03109a 0x10ac43585f112ae 0x223e22b8c8d111b 0xce430c83ad1465) (w 0x16ac2a8854f109a 0x10ac17948a58c4a 0x17c443586250b56 0xb64262851885e7)) (q (w 0xb0417982f7109a 0x146c20a88a5171e 0x32344ab888d128a 0x17c418f83f5111e) (w 0x10ac435835301d2 0x22f40d142f3828a 0x223660680968a33 0x17c417988eb1919)))))) (q (q (q (q (q (w 0x24d45af42f390d6 0xb143bd488f9092 0x22f647c84fe916b 0xd8a466c33f0425) (w 0xf6c36588b90d1a 0x213430c436394fe 0xd1e296834691af 0xd1e1a380d10869)) (q (w 0xbe402b801f019d 0x27cc1e48b930d5e 0x1a34321867f061e 0x9bc0008346803f) (w 0x1a7437b866f081e 0xa1c4dd863b0c66 0x1a145c986af061e 0x44432a88850c7a))) (q (q (w 0x118c2c84287858a 0x1adc3828287850e 0x5943d7801f00e6 0xc3a1a3c111058a) (w 0xf2444286851826 0x103e183889d00e6 0x16341a386338ede 0x21ac2fc83530be2)) (q (w 0xbcc0748515058a 0x214c3d681451a1a 0x18ca1a3c5f51006 0xb1443585f906a6) (w 0x14540a28d0d05e6 0x17d442987ad01d2 0xe141fd84a28c67 0x19c422d826f095e)))) (q (q (q (w 0xbe40fc89bb0b22 0x1af43828685061e 0x7c03988850d6e 0xd1c31981650f5e) (w 0x17d43d688531006 0xb141a985f10b1a 0x514686811105e6 0x10d21a3c0e90a2a)) (q (w 0x9bc00080d1119a 0x7e432e86710cd6 0x1404039891b05f2 0x5e441c87a50222) (w 0xb143fa801f0d6e 0x24445ba89f281a3 0xbe41878685110a 0xb1441c87a50c6a))) (q (q (w 0x26720fcc5f10b1a 0x285448b808705f2 0x1e9408882c503f2 0x5840b188390fea) (w 0xd4c2f8858d01a2 0x343417980e90a2a 0x1da20fcc347028a 0xd4c0fc826f881e)) (q (w 0xbcc162886b0bf2 0x3a428a81451a1a 0x7e61a388390f4a 0x21ac2fc835304dd) (w 0x51468682f3058a 0x20e43d280e90a2a 0x28145c9426f868e 0xbdc18786851222))))) (q (q (q (q (w 0xb14041809705de 0x3434074851505e6 0xe160af8353028a 0xe144f982871539) (w 0x1e94088886b0bf2 0x1c1435b81f91072 0xd1c3fa826f003e 0x3a428a82f3058a)) (q (w 0x16341a981451a1a 0xa1c1e443858be2 0x1adc382838500e6 0x20e40fc826f003e) (w 0x4441a387a50fea 0xbcc28a82c51a1a 0x17c42c680e9028a 0x51643585f906a6))) (q (q (w 0x10442748d2b1739 0x172431d86f70b52 0x17e42c686c10df6 0x3a40a284c710d6) (w 0x32a20fcc3530be2 0x14ac28d85a5080a 0x18d433582a70426 0x514263858d0cba)) (q (w 0x42408685f101d2 0x7e44428911033e 0xd4c18782f705f2 0x18e20fcc19b02f2) (w 0x13a41eb84ad0fea 0x20740428d2b173a 0x169c2ce851b029a 0x3ec084810d0106)))) (q (q (q (w 0x23dc0cf81a10b92 0x1a1c3458885113e 0x21ac1a981f90d0a 0x3a40a284c7128a) (w 0x17d441c41f98be2 0x3a428a81f910a6 0x19ac000821283f3 0x147417c865d0c6a)) (q (w 0x1a142e382a9061e 0x1954442889f0c7a 0xef2000c19f1236 0xf6c32b86a517ae) (w 0x84c5eb81a08427 0x25c19d853d173a 0x3ec227845109a2 0x14ac450881d0002))) (q (q (w 0x167c2d285a70a36 0x51426383530b1a 0x115c07485150be2 0x2c5c3e5421383f2) (w 0x18842218619109a 0x291c29e897084df 0x164c137838708a6 0x238a137c405063e)) (q (w 0x291c5b78c53162e 0x25c1378d43151a 0x3ec041814d018e 0x21ac1a9819f0342) (w 0x101418f819b128a 0x3a40a284c70be2 0x197435d82a6829b 0x424086851d0c6a))))))) (q (q (q (q (q (q (w 0xc3c17c80010b8e 0x429085588003 0x18f4342830f05f2 0x53432a8885113e) (w 0xd4c2f8858d0a56 0x14540bc886b0bf2 0x84c0fc845701d2 0x5e417b8ca88003)) (q (w 0x32441a98a3d0336 0x17c428d859d0b4e 0x131c0008213080a 0x62f880e9028a) (w 0x43d685f50f49 0x3a416285148003 0x167c30286228213 0x5ec50d81f6821b))) (q (q (w 0x13642cf8605128e 0x20742248d3e829b 0x16041d48a5112f6 0xd4c2bb8acd0746) (w 0x2e740748145098e 0x5ee176886b0c4e 0x266c4e583a711a9 0x115c0bd861d018e)) (q (w 0x25144a381f701fe 0x101431384d90642 0x131c28d814d0b26 0x17c443580e9028a) (w 0x87c22b89c083f3 0x2c7404b40ff81fe 0x101407f81f70427 0x146c084862d029a)))) (q (q (q (w 0x21ac0748145098e 0xf6c0a540ff8be2 0xd6c21c881d03ee 0x227c07f844706aa) (w 0xc3c342868712ba 0x10140fc82f7109a 0x18b43138b9d029a 0x17c443583530a36)) (q (w 0x3a40a284c70212 0x8f405082fc81ff 0xbb44a381f3012e 0x21ac54689450c0a) (w 0x1694202831f0b3a 0x3a40a284c70be2 0x343426c80ff0c46 0x51426381790002))) (q (q (w 0x1da2000c10901d2 0x144407fc76f0bea 0x1c042f8414b90d6 0x536402886b060e) (w 0x85c0bccd0904d1 0x22e4004845703f3 0x18842f885a70b66 0x41210fc627173a)) (q (w 0x115c2358453174e 0x187428d817b06b6 0x3a40a284c70b3a 0x2e7431080050be2) (w 0x20720bdc86b0c4e 0x5ec011821f07b6 0x25141a98627173a 0x17c40748145098e))))) (q (q (q (q (w 0x21ac183823d100a 0x5ee2fa88128047 0xce439683a90955 0x1140bd803b06a2) (w 0x115c23581050246 0x17d440283db1172 0x5ee36e881d042e 0x134456689c70e59)) (q (w 0x16cc004817b173a 0x8c30d86190b4e 0xd4c04b823d05de 0x514263894519e6) (w 0xc1c08485f101d2 0x3fc2fa814d10d6 0x21ac18382ed0002 0x27da011c00101fe))) (q (q (w 0x2e74082810108d6 0x285c260880707c6 0x17d4402814d0046 0x131c4a2886b06a6) (w 0x145408485f1028a 0x3fc0a58d0d01d2 0x304c15440238002 0x2e040cf86550c7a)) (q (w 0x77c05d414d8202 0x1ec456815482f7 0xfc177817b0302 0x684041872503be) (w 0x32420bdc1230fee 0x16746a185a716be 0x3a40a284c707e6 0x24439241818be2)))) (q (q (q (w 0x195444f82ed0302 0x20e40a6810502f6 0x8c2fc85150f4a 0x343407f886b060e) (w 0x17c44a280010296 0xd4c0748145098e 0x1fdc38080970212 0x407f83070046)) (q (w 0x1b1a000c5f110d6 0xc8428d88a51526 0x32344ab862511d6 0x25144358cf30002) (w 0x17c40748145098e 0x21f42bc83cc8003 0x52e44e80008047 0x23dc342895d06cd))) (q (q (w 0x14541a988750d16 0x135c40e84d1173a 0x59441c87f50f4a 0x51426384d91a1a) (w 0x52c18380ff01d2 0x1a14442800110d6 0x20c0ce8a1c829b 0x343404b8515029a)) (q (w 0x3a40a284c709b2 0x53634289110002 0x3234082847f1875 0x131c2f882c50586) (w 0xc140748515028a 0x5ee435814b0602 0xd4c0bd814d061d 0x7da0a6c14b05ee)))))) (q (q (q (q (q (w 0x101421c851b1126 0x169c2a3859f0b3a 0x131c22b89150b96 0x1a1c44f80e9028a) (w 0x297c6468109061e 0x57c17a8247029a 0xbdc2f880970002 0x5ee1a9886b0296)) (q (w 0x1a1c44f8d090301 0x297c6468109061e 0x25c000815f05ea 0xd4c435814b05ee) (w 0x3a40a284c702f6 0x10140864109829a 0x5ec680810903e6 0x25c17a8247029a))) (q (q (w 0x514263886b0296 0x40af85f101d2 0x20c66d80968003 0x216406386148213) (w 0x3a2086c5290a4e 0x2de44ba40e984fa 0x5163c187930f1a 0x52e59a8b37001d)) (q (w 0x2e3a0a6c4611495 0xbdc4d8854713e2 0x1a340858b670aee 0x5ee36289870d96) (w 0x15243c680bf1a19 0x2fe3c987810422 0x60630d82f71775 0x11ac0c08577017d)))) (q (q (q (w 0x1b2c346817b0f26 0x1d64256878116d2 0x201c59087850f0e 0x1e1c26b81cd0c42) (w 0x136439b878509a2 0x5ee46d870a817f 0x7d20c0c9af04cd 0x10142ce8d431306)) (q (w 0x6762618a130a26 0x52a0e6c98315d1 0x2ba2108c5130fde 0x161409c421f87aa) (w 0x25a44d781ec84df 0x4e4545858504aa 0xbc2143c33309ae 0x26ca153c969135a))) (q (q (w 0x48c22882f38066 0xd1e1238aaa85fb 0xa1e545828710d5 0x21aa1b3c77903e9) (w 0x17042218229033a 0xe1613e828714e6 0xcd610c89730669 0x1454163846b06c5)) (q (w 0xe8e0828c8d103a 0x321419c81cd14a9 0x9f44be828709ae 0xf361838128877b) (w 0x201c26b86210745 0x136465683bd04fa 0xc6c1cb4385870a 0x13441c28327063e))))) (q (q (q (q (w 0xa0413e8135050e 0x1754228438589b2 0xc6c62b84c3072f 0xe5c2cd43a3863e) (w 0x10dc2cb85e2872f 0x188429f82db072e 0xa0413e81350e2e 0x1de404b439789b2)) (q (w 0x10f4318853b077b 0x1c5c1d188ab072e 0x13643108135070a 0x30fa1c2c28104fa) (w 0x16c4435439780a6 0x25f438b870b0fde 0x1e641cb43a3812e 0x11144558d4712de))) (q (q (w 0x11fc38583a3063e 0xa1c26c871706ca 0x13441c2809712fa 0x326451b8a7286cb) (w 0x25bc3cc81e91572 0x13640088d470ef2 0x1c2c2688097050e 0xe5c66088aa872f)) (q (w 0xcd41b2838512fa 0x25bc3934335812e 0x25c12389930e16 0x134419a87a912fa) (w 0x350c04b43358502 0x2d4430d4335866a 0x1ab21b2c621060a 0xd9443589ad0486)))) (q (q (q (w 0x15141198b59156e 0xcd42d284430a7e 0xcd64be880709ae 0x25a1c2c81f0a89) (w 0x264c04b4397921e 0xf5611f86ac8747 0x52c1ebc23f0459 0x313467d80f8881f)) (q (w 0x25c26b821e8823 0x6060c08968843f 0x110e20282810b49 0x2aa10fc21f10d5) (w 0x25a224c007001a 0xa14067445b845a 0x25c0928b84819f 0x42c12c870a824b))) (q (q (w 0x213a142c95716ce 0x22d43c9446b911e 0xa1421b8a028947 0x43440385ab0b62) (w 0x188426b858d043e 0x12ae0e68096850b 0x40448b44af89ae 0x1b8c05f81050a2a)) (q (w 0x134426c80bf8282 0x55c02481e88a77 0x14ec04b8ac302b2 0xc1c17280f9095e) (w 0x28ec30c826d05ee 0x134426c86210b3a 0x110c10f8287100e 0xbd207cc445050a)))))))) (q (q (q (q (q (q (q (w 0x73400044af94b2 0x3e42cb84d7012e 0xb94561809681f3 0xa9a29ec6210c36) (w 0xd7c1968583049a 0xcc6044559800a 0xc6c2ac88ab0aef 0x183c2d284d7066a)) (q (w 0xb7a2bcc59b043e 0x11441428a0f0246 0x1b4450a42df8af2 0x1ea435f879b1852) (w 0x110c26884d905be 0xb0450785a504da 0x21742bc845101f6 0x201c117853d0c1e))) (q (q (w 0x166c2d28201043e 0x104c3d342df81f2 0x22c0f444138886 0x8c418382670d26) (w 0x4412383bd068e 0x25c09181cd0826 0xa1c26884d909ae 0x4d22bcc2df043e)) (q (w 0x3e45078579182e 0x2eca2bcc4d90886 0x8042ac88ab0066 0x1606310861b0636) (w 0x160417b8307017d 0x201c26884d9039a 0x169413684d7043e 0x114419a8285141e)))) (q (q (q (w 0x2fe04b80f90af2 0x186c2ac82f31155 0x25c19a8201100e 0x16942bc84510636) (w 0x188426b821f01f2 0x316417e835e85e7 0x25c17983070822 0xb7c2bc8451017e)) (q (w 0xcd414380f90b36 0x225205fc4d7043e 0x98c13382310116 0x3e410b841281f3) (w 0x104421f84d904c6 0xb942b78287060e 0x16942cd860f0a7a 0x201c10f80bf086e))) (q (q (w 0x15bc29d809709a2 0xbdc18382e50c1e 0x283c2cd8285043e 0x2fc21b85a504da) (w 0x5dc008834681f3 0x2e7454388b885bf 0x7a40a982c1191a 0x11410b803b0122)) (q (w 0x115c26881410826 0xa142d3843d087e 0x166c20884d7039a 0xb7c1788247050e) (w 0x136422180bf086e 0x5440cb42df81f2 0x155c555823b05d6 0x11410b88ad0762))))) (q (q (q (q (w 0xb7c1c784130016 0x1634086833508fa 0x2fc21b85a5050a 0x87c31080f90c36) (w 0x11626b81cd100e 0x11424a832d0b05 0xa1c26884d7039a 0x186c05f8201050a)) (q (w 0x201c10f862101f2 0x1c846294045812e 0x8b205fc70b1712 0x2fc1b2823d04fa) (w 0x87c0868045012e 0x135c310858d066a 0xe4a022c80709b2 0x96c02e8571074a))) (q (q (w 0x165446b886a80bb 0x2fe0228621100e 0x144c07cc40f012d 0x11426b827d017e) (w 0x176415d80f8817f 0x167c1af85c108a2 0x2d24202832d0666 0x2f2c03581f70726)) (q (w 0x144c17683031316 0xd9426c84d70486 0x2d5405f8ab7100e 0x201c1b2886b008a) (w 0x2fe0228b55017e 0x42a07cc41f0b81 0x98a086cb6704b2 0x30cc65f82bf1a3a)))) (q (q (q (w 0x2fc0228321042a 0x87e08c8cf0832f 0x8ee3c0895f0f0d 0x348425683db0ec9) (w 0x1b0423584ed09d2 0x68432a8885113e 0xd7c22884570476 0x254c1c18393065a)) (q (w 0x57c5a485a70c1e 0xc1c1a2859f0282 0x2d8412488ab0106 0x8bc1198b8f136a) (w 0x136426884d7129a 0x7ec20281970a26 0x3374022832115ea 0xc341454197817e))) (q (q (w 0x92469d83448477 0x2bd40fd82010476 0x2fc66e80450642 0x22b466c4197832e) (w 0xa1623884ca8477 0x42c1428a010bc9 0xc8440386210b56 0xa1605f80450a46)) (q (w 0x152418784fd0d0d 0x1cc43958c49041e 0x159c17b82630e36 0xa1e28986150c32) (w 0x16542b3860f05d9 0x1cac6248a3c85bf 0xb7c30d82f70e62 0x188414282870b4e)))))) (q (q (q (q (q (w 0x22440228513100e 0xa160cb84d109b2 0x1c940cb85ef0e65 0x2c02142c197050a) (w 0x91438842878642 0x11428987310e56 0x1f3c26884d91122 0x1c9c14384d709a2)) (q (w 0x11405f8285024a 0x49604b84d1032e 0x49428d821d13d5 0x32fa0cbc0bf008a) (w 0x2fc10e8197077a 0x65e02281250a36 0x1de44c9821f03e5 0x50430b87c90092))) (q (q (w 0x86426884d91122 0xc845e18000843f 0x49428d80bf0432 0xb141b14245808a) (w 0x21ac5ce8c8d0a2a 0x16640004285903a 0x2ac1ad8afd08a2 0x136426b877904d2)) (q (w 0x2fc092851b0432 0x115c1424287808a 0x188410f8245050e 0xc8440384d109ae) (w 0x49428d80bf032e 0x22ac0004197808a 0x65c11b877916d6 0x146c05f82190642)))) (q (q (q (w 0x21aa0cbc045024a 0x1544613843d0d8e 0x49428d80bf032e 0x2b6a022c097008a) (w 0x25a05fccb30bde 0x65e0d18125830e 0x167210fc4d11741 0x87c2d988db11ae)) (q (w 0x11410188070c42 0x9162f78850843f 0x32a2142cb2910d5 0xa7464c42879116) (w 0x236c30c859f052e 0xb7e02288070c42 0x56621b844502b1 0xbce0a9843f02b9))) (q (q (w 0x167c21b844502b5 0x11417982a10526 0x326414e8ca88527 0x11f402942f3880a) (w 0x32a45d3800702ae 0x80c26c8b051446 0xa7e14f82a1052a 0x9dc14d8297050d)) (q (w 0xa1c13b82f2850f 0xa7a179c4d9008a 0xbcc470859f175a 0x136413b82870526) (w 0x4640734287808a 0x13440f482868527 0xac013428789b2 0xa1c2d982de804f))))) (q (q (q (q (w 0x11426884d903d2 0x7fc12580008057 0x56405a803f04ce 0xa7421b8445080a) (w 0x236c30c859f052e 0x25c02288070c42 0x1f02015c4c30056 0x25c0228203033a)) (q (w 0x114202834c816b 0xac05a886a82b3 0xac2d982848057 0x25a015c045012e) (w 0x67634680b58fb6 0x87c05f84e90d96 0xac37184d90282 0x21ac5d684d10962))) (q (q (w 0xac2d986948057 0xae02288070c42 0x32a421b82970bc5 0x16bc0ac827711c2) (w 0x136402286210056 0xbfc54482ec8057 0x9dc000802b008a 0x273469c402b808a)) (q (w 0xaec14b82bf063e 0x1140158273088a 0x101415d82971952 0xac0228273088a) (w 0x2ddc63640bf89b2 0x293c14d85b3175a 0x9cc05f82910b3e 0x10b2015c0450056)))) (q (q (q (w 0x34ac43540bf867e 0x7a607d891682b3 0x188a10fc2c5122d 0x940008277008a) (w 0x7242de8d0c8497 0xc1c41681bd03ba 0x9aa0eec86b03ba 0xd5c21d4285952a)) (q (w 0x91c45580a5050f 0x114140882d050a 0xa7e012800104ee 0xd9c13b804502f1) (w 0x4140882d041e 0x22aa0bcc097004a 0x91c11e8b8903f2 0x232448886851a92))) (q (q (w 0xb140ee809702f2 0x20b41258625191a 0x9dc435804504da 0x94000827d0a2a) (w 0x5e60ac8b9d029e 0x7e6107829f012d 0xa3401085490cd1 0x148418782a90b96)) (q (w 0x22e4346867f113e 0x29fc16286cb0d86 0x188c3128c8d07b6 0x9b40ee81f9103a) (w 0x145413b886b008a 0x2e74012800104fa 0x7ac0bc845702b2 0x23dc37d87c48043))))))) (q (q (q (q (q (q (w 0x2324162867d1222 0x7741258625191a 0x2e740bc84570042 0x9f4022851502b2) (w 0x21ac012826d04ee 0x188428640218002 0x15b44438574808b 0x2c0c1d0856c82f3)) (q (w 0x14320fcc50503bb 0x7760fc862103ba 0x1c9a0fcc3db11b1 0x18a42f3424b98ea) (w 0x11040bc428d93ae 0x16bc00c429f8a26 0xe6418a805885bf 0xb7c0bc42f38772))) (q (q (w 0x29fc49880be85fb 0x1a412788e4817f 0xcd61838476849f 0xcd41a3cb611a19) (w 0x2b9a19acb090efe 0x2bdc01283450352 0x6f44da81131586 0x44e19a8d0d0092)) (q (w 0x64c17784271961 0xba45a5861a8353 0x13bc27a8ac3018a 0x36c06a815502a6) (w 0x34313804902de 0x44e101811281ab 0xcd65f483ed0ee1 0xd3655883051611)))) (q (q (q (w 0x2c6424184891395 0x2c220f3c4d303ce 0xd1a1a6c34d0602 0x44e089834d0efe) (w 0x130437584e513a1 0x274c1f48928868f 0x25a1a6c9c7105e 0xb5441443638226)) (q (w 0xd9e3f3809686cb 0xe0e3c581c10ed9 0x9dc6538c7705d9 0x3b465443998602) (w 0xec6349815d0f32 0x2040fe8257170d 0x3143e1805b17ca 0x13cc27884bd0186))) (q (q (w 0x2434392804b0982 0x552208c7f71076 0x4e2209c15b0532 0x130407f441f8c1a) (w 0x10b61fe8ca8884f 0x15c42fa8aad0f99 0x2045a5825704a6 0x1304269805b0742)) (q (w 0x20627984f1097a 0x38617880e105d9 0x37212bc0670741 0x31402d80811696) (w 0x104427984f10982 0x16e27984f10186 0x574349829d0761 0x1e644bc82ee8103))))) (q (q (q (q (w 0x1c5206ec1550826 0x921d0c4d500b6 0x3b420383b18b3e 0x57434982a10f32) (w 0x130427784f30972 0x104c5ca443789a2 0x109c0b2819f01f6 0x8bc4da832b110a)) (q (w 0x25c133823d04d2 0x12e427984ef0102 0x16c1d084d50982 0x2d2441843a18822) (w 0x2694040893901ba 0x8f412383a10d0a 0xb0404b826904ce 0x13cc25c86270102))) (q (q (w 0x135402d832b09de 0xacc13140818982 0x4fc0558065086e 0x2b42248d07005e) (w 0x1344269805b0102 0x13bc27984b90982 0x17cc551405b89aa 0x134410582090f22)) (q (w 0x17d460d88048103 0x4400a817718a2 0x13040248081121a 0x2b626a841100b6) (w 0x33fc48682050101 0x314a040c411015a 0x314a056c1ff03fa 0x13c02380ad16e2)))) (q (q (q (w 0x16c04083270662 0xec206ec4d50982 0x55c177829b082e 0xc04076827507fa) (w 0x130426880ad01ba 0xc9c26a84ef09e6 0x204023804f0662 0x4fc1be40ad80b6)) (q (w 0x32a43cc8b57051e 0x9206ec2070602 0xdf409f820591ca 0x314c1208305084a) (w 0xc9c023800d01ba 0x134425c84bd09e6 0x20419884c1009e 0x25a103c4d500b6))) (q (q (w 0xc1402383271276 0xcc4260804f18a6 0x82602d84d50102 0x82413886c705b9) (w 0x3746298241040e 0x130426880ad001a 0x13bc27984bd0972 0x13c198832709aa)) (q (w 0x16c040804706fe 0xc1411e80e0808f 0x25a027c15f15a2 0x1354686805b99aa) (w 0x119406584328103 0x1dec26287370f06 0x3762aa86c6815b 0x34343368b790159)))))) (q (q (q (q (q (w 0x17e406e87930102 0x1304023847709de 0x13443c1877f0b1a 0x20626a8b0b09a6) (w 0xc94121805d04b9 0x17618284d30afa 0x20464984d51a1a 0x20626880250f22)) (q (w 0x7c38289dd0209 0x12d407f8515191a 0x30e42d3827d08ee 0x163426086590b42) (w 0x94040830500ba 0x134425c804709aa 0x1cc0278096815b 0x13e000851504da))) (q (q (w 0x3762dd80690e25 0xc1423b82e3009e 0x13c2a786c6809f 0x13bc26080ad0a36) (w 0x324c02e882d121a 0x1e4402384d50102 0x1b8a027c4d1004a 0xc14160894101ba)) (q (w 0x13c07484c6815b 0x11c277805d015a 0x9426887911926 0x17646e8096809f) (w 0x27aa056c5ab1405 0x21ec10e840701be 0x1cc136800081bb 0x9b461542078a2a)))) (q (q (q (w 0xbdc0008515020a 0x80426084771592 0x37402384d5098e 0x134425c86590a36) (w 0x8263138025009e 0x91c0fd8af50c05 0x57c4b682f1012e 0x131c371882d040e)) (q (w 0x85415f420788ee 0x81c13e824f085a 0x134426a82090c22 0x80404080470982) (w 0x13bc012804f015a 0x144c3ce42078c4e 0x18440ee842d1952 0x130426984d50c1a))) (q (q (w 0x335427784f309e2 0x776103804f004a 0x77443d80dd0eb5 0x9425c84d119aa) (w 0x9413e8207009e 0xcfc3d5812681bb 0x11942e289dd1246 0x2d2093c7030d16)) (q (w 0x1a2c2638127101a 0x2d63a080b4824f 0x1e4433685131981 0x13bc01280ad09a2) (w 0x77602782070c4e 0x49e0cf8649024d 0x92430982570ae1 0x57c04b87d1136a))))) (q (q (q (q (w 0x1a2c05a81270413 0x67a05ac6e30bf2 0x77405a86410412 0x81c16480dd098a) (w 0x1634040804f015a 0x13442698627004a 0x11c26a847709de 0x16cc1cc40478982)) (q (w 0x1344023804f804a 0x2062c68024808f 0x20f4421833f0ca1 0x37657d8a60816b) (w 0x374093c1c10ec5 0x275c05641dd8656 0x15ec3138047123a 0x1d1a085c0470216))) (q (q (w 0x305c09f42078586 0x82e05689a68413 0x314c0bd8b890e41 0x82c012417b923a) (w 0x189c023869f123a 0x150c2bb835c8417 0x30e4261810b0a36 0x176411b822f004a)) (q (w 0x121c24084d109a6 0x334452851a8217 0x16ac61c84c3171e 0x189c023891d09a2) (w 0x82c240810b004a 0x1354313869f02f6 0x44410f40cd808e 0x145464684c704da)))) (q (q (q (w 0x42e68680e90002 0x150a105c8f306b9 0x87e10e83b7046e 0x27b407482490b0d) (w 0x8de16889671692 0x8dc15c82150b0d 0x134426a827d1186 0x35417a4237865a)) (q (w 0x2b940f888ab04be 0x25c0f2833d15ea 0x33418786e31892 0x8c418382f7004a) (w 0x1354023830102f6 0x26dc17a40d58c4e 0x26d412488ab0106 0x42c2c3821711ba))) (q (q (w 0x1a144428883028a 0x8dc196820f01aa 0x11c180817b0652 0xbdc183862709aa) (w 0x134c26880cd004a 0x25c4a6810a828b 0x9417b84d5028a 0x42a0a2c4d1019a)) (q (w 0x161c26884d50c0e 0x11c196891d028a 0x33401282f70c4e 0x34340e080fe828b) (w 0xe944a9835283cb 0xcf457a80c51156 0xcac0248afb19f2 0x24740a281bd08ee))))))))) (q (q (q (q (q (q (q (q (w 0xc040bd8307004a 0x189c194833309aa 0x12742a94145808e 0x7940854237877e) (w 0x13440a2857b0217 0xc1c17b8025019a 0xd041ee414589aa 0x7c0b08b630d6e)) (q (w 0x1f7434b82c501a2 0x1fd43d288250f0a 0x17dc32f869900b6 0x16344218d150ed2) (w 0x2de469940d18abe 0x27544f9875e83cb 0x9040f287928483 0x98a0f2c8851106))) (q (q (w 0x20c0f2868501aa 0x9240e689b50a1e 0x130c48e80970c0e 0x17e416484d301a2) (w 0x5142c1805b098e 0x11c180817b0c1e 0x94183862709aa 0x167a06ac4d1019a)) (q (w 0x98c455815b07be 0x92419e8af51586 0x288404b80490986 0x3540de84770656) (w 0x247430785830986 0xc040bd8307004a 0x51426a8627008e 0x7743bf80dc81ab)))) (q (q (q (w 0x20b20eec4770656 0xc1c08542419196 0x1344066802505ee 0x20c0f2410b89aa) (w 0xc3c04b8685136a 0x135402d84c70dc6 0x12ba0f2c4d309a2 0x25c12489b50892)) (q (w 0x165406881e501ba 0x42c09c850f0a26 0x185409e81dd0482 0x134426985f901aa) (w 0xbdc01280cd123a 0x11c180817b060e 0x51416484d50c4e 0xbb42ca82a6819b))) (q (q (w 0x18642698a8901a3 0x943138047019a 0x334416884a81ab 0xbac00040dd81aa) (w 0x4f606e80d50217 0x25c1238af503e9 0x18642d9817b105a 0x135406a8627008e)) (q (w 0xbbc012896d01ba 0x3540c580cd027a 0x19ec4168aac819b 0x3343138047060a) (w 0x3363338047812e 0x356310829b15fd 0x376003802b1471 0x924190831d0ae9))))) (q (q (q (q (w 0x20a2c7db027b 0x269a0bdc5f104ee 0x25040568ba9052e 0x24ba0c5c62516ce) (w 0x1d220eec27f01b6 0x1daa0f2c735039e 0x794120c1d10396 0x91e45586e883cb)) (q (w 0x920c5c10d0315 0x275c617424f8056 0x16ac31285611282 0x14fc2ed84e684af) (w 0x1f9458a833884bb 0xa9e01f8c8e84e3 0x5ec5ac8af51155 0x265c13480010be2))) (q (q (w 0x6ca159c33d136a 0x920d9c08f0236 0x162c04b40e981d2 0x38c06f80a885bb) (w 0x9f45078bd50603 0xa444dc820c8683 0x23943ce88c301c6 0x7dc2b58adf05ea)) (q (w 0x25142178391078e 0x28c01583410a26 0x83613e80010766 0x230c62982491809) (w 0x36c0b7829b0f3a 0x144c13e89450e26 0xd4e006802b0682 0x1d1c1bec5ef0ead)))) (q (q (q (w 0x21ec1a98c2086ff 0x83413e800109b6 0x83618083b30146 0x2d541488663080d) (w 0x5c404b8cd5187a 0x251c62284cd04b2 0x41a0820d03ee 0x9f426d802b128a)) (q (w 0x9421783b30146 0xa4604c8096841b 0xa0a180c1c10d99 0x17bc2674283808e) (w 0xe0c0a087630506 0x34543ac832b08ee 0xe66045809686a7 0x25a1d0c095012d))) (q (q (w 0x28240b543a59302 0x29bc1128bc087bf 0x1014473845487fb 0x117c1ef44118c42) (w 0x55a1efc62108ae 0x38c06c8777132a 0x39c0768776884b 0xbac13540e7884a)) (q (w 0x28411081bb057e 0x332c2b740ed8c42 0xf6682803c884f 0x10b60fb80a104d1) (w 0xd3221bc30711c9 0x244398434d83c6 0x108403c861e887b 0x14244e38afb068e)))))) (q (q (q (q (q (w 0xd1e2608627008e 0xa2e12484270515 0x108619f845f0865 0xbe01a802f0dbd) (w 0xaea213c46510c1 0x190c0cb443f85aa 0x99c1e38574888b 0x18bc0368b1a88a3)) (q (w 0x59c0cf446b92d6 0x34a4313837e82cf 0x120e2fa875088e3 0x25a244c4c10a0d) (w 0x88c2ee4495805e 0x12be55e8024895b 0x294c13382490905 0x1d246568ced012a))) (q (q (w 0xac31144838e76 0x12f661884e88973 0x16c2265c52918b9 0x92266cb8f10be) (w 0x11c46344d98b4a 0x13f662b880089e7 0x92294c5130ab5 0x264398453b8a9a)) (q (w 0x258c000453d84ce 0xcf4398453f804a 0x98621e8260867b 0x216c4da830517f5) (w 0x1e5c13082170062 0xbd419e88ab05e2 0x210a130c025101a 0x2d84434433d8bde)))) (q (q (q (w 0x21c221ec80d1916 0xcfc11b433d867a 0x37432b88330d4a 0x145c42187e90342) (w 0x335404180db10c6 0x2be44da86e51326 0x208421e833d109a 0x1dcc0af82490a7a)) (q (w 0x924130443d8f26 0x15360508b7e8a2f 0x1b940b7843d15d1 0x14f403187310122) (w 0x10f628b854d0492 0x1c00088ab0be1 0x10f4406854d801a 0x24404586e4887b))) (q (q (w 0x9221ec43d0e62 0x3740124345868a 0x155e3028aa081bb 0x2c220e0c1c106a5) (w 0x11dc1c1877f0506 0x7060e081410656 0x2c221a9c04710d5 0x226c29a4383808e)) (q (w 0xedc07d820f033e 0x1d1a1dbc27d0576 0x140408481030b6e 0x143c1db82c10f42) (w 0xd4c02381c10682 0xac412833f0706 0x1402084c4d3102a 0x4243ee8697058a))))) (q (q (q (q (w 0x11ea2acc3830056 0x9243bb8203132a 0x68a23dc9ed04fa 0x1adc44283dd0cca) (w 0xb1450c801f0d0a 0x58423d87dd0d2e 0xcfc2ac815f02c6 0x209440a883d1086)) (q (w 0xbec2f787f50f4a 0x134c01581c10b1a 0x3064023838306a6 0x17bc084883c803f) (w 0x732084cc1905f6 0x151c29780970a1e 0x115c16089c90bce 0xf2452685010caa))) (q (q (w 0xd4c26986210382 0xcfc1c186970fba 0x58601584c7107a 0x2c343278c1d012d) (w 0x122c4148c7f0eee 0x11c31082c1040e 0x245c1368c2082c7 0x1a5c0b0815f02c6)) (q (w 0x70417d85ef0fba 0xac00f838306a6 0xb0c236401f9832 0xda43ed86b9058a) (w 0x21c1dc80970006 0x12741fd83f7010a 0x1a943428435046e 0x195432b8885123e)))) (q (q (q (w 0x59408887af149a 0x1dd442287eb1672 0x7c3da8811101e 0x11c26984df0382) (w 0xac263838306a6 0x57c23d40038592 0x7e0018353008e 0x2164dc80830f41)) (q (w 0x9244728b7b05ee 0x7c1a980470382 0xb0401580030682 0xd0428783b7012e) (w 0x2ce443283830382 0x7c084883509a6 0xe01580470006 0xd4c00185130681))) (q (q (w 0x144c54c401f8056 0x196419788c0810f 0x144c59b8211052a 0xac5f889770432) (w 0x58611f81808213 0x188408480190996 0xac5f882190a26 0xa5444381808213)) (q (w 0xcb419781390cb2 0x864289810900a2 0x9ba084c02b17e2 0x11c0158051065a) (w 0x9ba0b1c51309a6 0x25dc2898b37190e 0x341ea84c902c6 0x864084841917aa))))))) (q (q (q (q (q (q (w 0xac04b808717e2 0x144c2698b37008e 0xe1a98003003e 0x30e436987c70315) (w 0x7e015886b0b56 0xc845aa884d1031 0x150c0838918810f 0x115c160822f020a)) (q (w 0x2b4266855105b2 0x166428a886b010e 0x9b40bd8621003e 0xac000827d098e) (w 0xac28d801e8057 0xae0898890803f 0x1d4a084c723012d 0x2bec19082fd0402))) (q (q (w 0x188414f89df0b5a 0xfb461b804709a6 0x2bec0358c668227 0xfac18e839300c2) (w 0x59626983e682c7 0x15120c0c59513e9 0x2bc40c085a5056a 0x2f1c1ae82bd022e)) (q (w 0x13e427a84d109a6 0x2c0404b418186ee 0x16fc0c0855b0423 0xb541b28165008e) (w 0x215c1bb83f10652 0x1a84631418189a6 0x60410182950542 0x215c1b282d506ee)))) (q (q (q (w 0x8220c0c4f509f2 0x8e40ae815b01d6 0x11c2ff855b0006 0x179c5b684f909aa) (w 0x13440c0862109ea 0x9c04b420982ca 0x13d427c8c1702b6 0x8dc0298bde846f)) (q (w 0x60427c84d50006 0x8241e18b6d09a2 0x572029c62109ea 0x16fc1508157165a) (w 0x2db410483c300a6 0x13d402386211052 0xd4a029c16509f2 0x13442eb86590a26))) (q (q (w 0x2024289886a8413 0x8de02384d109a6 0x8da137c225012d 0x14c0b280250412) (w 0x324c47a80968413 0x8de26884f5186e 0x82411b86cf0bfd 0x60402982d705b2)) (q (w 0x13d4023862102ca 0x6062f7881080a7 0xc0b1811306a5 0x1884029802518fe) (w 0x13e427884d309aa 0xb6c029c4f5186e 0x58e27a86211406 0xc0c43d841b0331))))) (q (q (q (q (w 0x324c0b1800300f2 0x135431085ad1406 0x30dc27c84f109a2 0x20b457d416389ea) (w 0x58e27a8c3702c6 0x142d68a0300a9 0x2bbc1e080610672 0xfac0b18113063a)) (q (w 0x13e4269862107da 0x15602984f5186e 0x14a432c411382ca 0x177c50183770226) (w 0x44e27a84d10c42 0x6520b1c4d50005 0x1ae577806b00ea 0x29ec129825b0ae1))) (q (q (w 0x13c4269816300d6 0x174577406b89f2 0x134c035898b04b2 0x1354181800280d7) (w 0x134c12180d100eb 0x16b4029806a81a3 0x1fc00680f680d7 0x1fe53d83ab1732)) (q (w 0x13542698449168d 0xba46614163845e 0x11c2698aef1386 0x328a0b2c4f909e2) (w 0x826023824d02e2 0x8240b180f702c9 0xc278805300fe 0x134464984d509f2)))) (q (q (q (w 0x44c2d6805500d6 0x22da02ac4f5186e 0x82457780550752 0x134c089806b0006) (w 0x156023886b09aa 0x1ae26884d3199d 0x9203fc30314f5 0xec0fb405580aa)) (q (w 0x1c405980b901c6 0x6640c985390a6e 0x1354001859d0b3e 0x277c01284f909e2) (w 0x2bc14b8299051e 0x135402984d1059e 0x15414d85df06ee 0x9201dc4f50c42))) (q (q (w 0xeac0cc80af8006 0x13e427884d307e2 0xddc26a82970532 0x188402a829b0bbe) (w 0xfc201dc03b09ea 0x324c03f807d00f2 0x13e427884d109a6 0x16bc5b68053186e)) (q (w 0x13d401d85e30b5a 0x135401280030c42 0x1560238ca080a7 0x204446585ed0df1) (w 0x2bec0058011002a 0x178c01285ad186e 0x263431084f50076 0x15402380530402)))))) (q (q (q (q (q (w 0x1c540e287108077 0x206c49389dc80a7 0x9f446f86b70e0a 0x1a044b4407f804a) (w 0x2d743a982550006 0x21ac02384d309aa 0xd042634003808e 0xe001802481ef)) (q (w 0x44e02384d11771 0x194205ac0b51049 0x17bc41a88711672 0x25a05acb91016a) (w 0x20d45d880830566 0xe6c231805882c7 0x1e9419f801d0a92 0x209442188390fea))) (q (q (w 0x23ec4c781630bde 0x144c5c880b50db2 0x94435858d0abe 0x76291850f0642) (w 0x7202cc2ff16a9 0x148c1908afb0812 0xec02a82c90006 0x134c02384d107a6)) (q (w 0x7604581a48007 0xb7a01dc9590049 0x9cc01241638a26 0x64e13b802482cb) (w 0x920d2c5af0049 0x167401242098b66 0x94e2cd8024846f 0x9212cc5130049)))) (q (q (q (w 0x1654012425b9156 0x9de2cc802484e7 0x9213ec5930049 0xffc012428f8b56) (w 0xa662018024852b 0x9214dc4050049 0xa04012429f8b5a 0x9fe13f80248503)) (q (w 0x92150c9330049 0x287c01242b3941e 0xb5e4f58024857b 0x92174ca4f0049) (w 0x2a0401242fb9456 0xc7644c802485fb 0x92194c9e90049 0x106401240f581ea))) (q (q (w 0xd96541802486bb 0x921b4c6590049 0x75401243778dae 0xe6e3e3802483ab) (w 0x9200cc0190049 0x25b401243b79312 0xf0e4ab80248783 0x921eacab50049)) (q (w 0x14401243dd9462 0xf9e5b2802480a3 0x921f5cb4f0049 0x2e3c01243ed975a) (w 0xfee470802487ef 0x921ffc8730049 0x15cc01244038d22 0x10264a08024880b))))) (q (q (q (q (w 0x9220cca8f0049 0x2f54012441b8d4e 0x118e5f580248893 0x92236c6f10049) (w 0x16d4012447b9226 0x137e63b8024899b 0x92278cc950049 0x152c01244f59082)) (q (w 0x1406673802489f3 0x92289cc3d0049 0x34dc01240c7818e 0x4a609480248a53) (w 0x92034c0690049 0x2bb4012452f9a72 0x14e660f80248a6f 0x922a2c9ed0049))) (q (q (w 0x30e401245479926 0x132626480248a97 0x922acc5b10049 0x25fc01244c38986) (w 0x158630380248ab7 0x922b5cacb0049 0x22fc0124571957e 0x28e05180248ae7)) (q (w 0x922bac6d30049 0x2a401245778dfa 0x15e638380248153 0x9209bc1370049) (w 0x434012457b912e 0x87e10f8024821b 0x921e6c3cd0049 0x2b401242df85be)))) (q (q (q (w 0x110e2218024815b 0x92105c20b0049 0x95c0124437886e 0x1046208802484af) (w 0x92138c2710049 0x91c012418b8316 0x7760ee8024848f 0x921a0c3410049)) (q (w 0x12e401245819676 0x160e63f80248973 0x9200fc01f0049 0x344012407580ea) (w 0x3de07b802481a3 0x1412012c1630049 0x1ba42a64045808a 0x58e00a827b02e6))) (q (q (w 0x9ee05089b50041 0x14161e08d4b05e1 0x7dc5248ae90c99 0x161e0b9817504f6) (w 0x9ec010813d048d 0x120a13dcb1d0b0e 0x162e423858783a2 0x2fba2c6c2830e35)) (q (w 0x72c3af45918432 0x7443ef84c10b27 0x16343ef45958e7a 0x16363eb87e1039e) (w 0x2f3c3dc45978b2a 0x60c20545998c02 0x285c2cc81b30236 0x5fa2cdc7e10fae)))))))) (q (q (q (q (q (q (w 0x2b8a0d9c1b3011e 0x6cc2cc459d80e2 0x285c025859b074e 0x6c20d9c7e10fae) (w 0x5fe0bf80bd0b3a 0x2540d889f915c5 0x60c0d5840a8363 0x2540bf83a70362)) (q (w 0x285c02581b3012e 0x1c6c3d887e10fae 0x16542cb875f0982 0xa0c3d8417f837a) (w 0x1e6a0d9c7d70fc2 0x22404786010322 0x23e05d80898166 0x23c0388ae30371))) (q (q (w 0x22627180c30112 0x180445983090f79 0x1ef2047c03f0092 0x35463440b38dde) (w 0x18040d58af50166 0x22404b80950362 0x5fc0de81b3011e 0x2242c6875e8113)) (q (w 0x2242c9873c8113 0x1f7c0238ce8811f 0x1cf40de87d703a2 0x1dea047c08f0112) (w 0x22439e808f038a 0x112044c69b0e36 0x1d7403d80b91442 0x11c34d408f8096)))) (q (q (q (w 0x2e60f18bbc8167 0x124c1d38a430d35 0x78c19a8bcd06ea 0x1f5c05980b9069a) (w 0x130434d417f8fc2 0x78c059817f0a12 0xea430d417f8e36 0x64602383070d1e)) (q (w 0xa2a0d8c28b0285 0x189c34d41b384b2 0x72c082417f82fe 0x131c16286748613) (w 0xdd61518021173a 0x2c00886d10ff5 0x8ee00a823a8927 0x30a271c36f14ad))) (q (q (w 0x14943d9458d812a 0x157427e43318662 0x148c1984327864e 0x99605082648663) (w 0xb4c1678b7d1999 0x4f45b043318662 0x14962f68b8289fb 0xd9a2c9c27b012d)) (q (w 0x53e0a785270a46 0x23121b3c8bd17f9 0x1b443d4452381f6 0x1656448808d0a4f) (w 0xf2a2cbc3b30145 0x16660a7808d11a2 0xb720efc1df0c15 0x37c09f8035806a))))) (q (q (q (q (w 0x2344049413f841a 0x111c26b80df063e 0x24e0a7813f052a 0x25c06f809f002d) (w 0x166e09f81230126 0x166c1e88391002d 0x111c26b80df0246 0x4d2049c093027e)) (q (w 0x37c1068093006a 0x24c010813e8127 0x18453583388127 0x23440468599071a) (w 0x189c5f64061829e 0x4fe5248096811b 0x136c2cb438d81be 0xb0415c43d18126))) (q (q (w 0x165e03685a28573 0xe36049812f0719 0x24c1c6809d03d9 0x4ea04ec38d00da) (w 0xf4404e80df006a 0x2761998406806b 0x46c06f8391027d 0xe5208dc093006a)) (q (w 0xd408f809d0b2e 0xd608d80df0126 0xcec2238435098d 0x25a04ec3f501f6) (w 0xb14646411b87ca 0x21ac13687fd0552 0xc7c07d80010a2a 0x101c1978333158e)))) (q (q (q (w 0x1adc33f844701be 0x2760a783d1013a 0x11b412c8cc503e5 0x101c197896b013a) (w 0x37c18f8447006e 0x24c01a811b006a 0x1dc0378194806b 0x1de0a7833880df)) (q (w 0x2422049c14f11a5 0x53c456409d829e 0x47e0a789d28237 0x275a09dc14f0b99) (w 0x53c17e4339829e 0x3e0a7800e85fb 0x1ff2004c14f0011 0x53c1d3438d829e))) (q (q (w 0x7560a781d4872b 0x1c2a1d3c14f0de9 0x53c57d43d1829e 0x111e0a789ca87cb) (w 0x314a2cbc14f1551 0x53c5c44599829e 0x13c60a784f08b37 0x1d7229bc14f0a6d)) (q (w 0x53c2a3459d829e 0x13260a784c88a8f 0x15822cfc14f1685 0x53c1414561829e) (w 0x16860a788d08507 0x8a2d1c14f16b1 0x53c1464023829e 0xcd60a78334851b)))))) (q (q (q (q (w 0xd320f3c14f03cd 0x53c12b434d829e 0x9c60a7827084af 0x1aa1a3c14f068d) (w 0x53c289406b829e 0x23e0a7808e8a27 0x8ea05cc14f0171 0x444603414f829e)) (q (w 0x167c27e423b8fe2 0x154c04186de8b3f 0xc8a2a9c3170626 0xcd43fc432381f6) (w 0x1df40e081c90e3a 0x13822d2c1bd0622 0x19da270c4d7005e 0x1384123868301b6))) (q (q (w 0x135c3dd83111302 0x1a0c684828681b7 0x135c3dd89810886 0x4ea06dc0db0a36) (w 0xe6c34180a506ae 0x1eec28d89810886 0xe9a09dc0db09ae 0x1742143c02f014a)) (q (w 0x38c17d83b11446 0xa1c123868304b6 0xc444c086dd0492 0x36c09d855f0f76) (w 0x17d44da880281b7 0x29e3dd80a70fea 0x203c2a985ed1005 0x1eec31186250b4a)))) (q (q (q (w 0x26438e413b8efa 0x83c09d801f0dbe 0x22c432885351016 0x29c3be823b0d66) (w 0xc6418980db0fe2 0x1df2053c7ff0f76 0x1eec11d8c070a46 0x4ee2f787f481b7)) (q (w 0xd5e6958287901e 0x169428c82a50fb5 0x1eec18886df0106 0x21dc354868d0efa) (w 0x841078313062a 0x272432885351016 0x93c3fc88770d46 0xc54189827b06ae))) (q (q (w 0x1fb43ff87bb0632 0x36c38e427b814e 0x23ec4c788770ff2 0x29c3f683150626) (w 0x5cc12340db84f6 0x1df452080a10d06 0xefc351891f0476 0xc4418a86df0106)) (w 0x9ec05387ed0f76 0x36c36c8535041e 0x12d43ff83130632 0x14f)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1917106),(1,15101321425),(4,98967590600839),(7,98967590600843),(9,9150621010532305518689),(11,80274013634694),(12,1153058410180993250),(14,61057211016662830317445259),(15,16712024287),(16,1917143),(17,71637046121412439655858318),(18,1153058409576980661),(19,11745173639),(21,1008902534401892382),(23,129204361552007),(26,14161666199),(29,129758144553130),(30,69521425955105635693109454),(34,1013430876934635680),(35,16980386015),(38,7822338328240803946633),(39,139103187943605),(40,8671014676764995207368),(41,86871620321313),(42,15101321360),(44,1022421030806028445),(45,15772082345),(46,15839617163),(48,524949145873950733104911097995),(52,12617965707),(53,8523409194577598709928),(55,507612241893141447603477659787),(57,26296202859679909463449626),(58,123710024949933),(59,116561924391106),(63,6752053314365121880089),(64,115),(66,5111635214351958713769879323017242),(67,139103456100520),(68,12214255649),(70,77682154893371146549411974),(71,557131656484337686070504300681),(73,119311240405195),(75,174),(78,9335065925025665384601),(81,14899667022),(83,15435587639),(84,12282183830),(86,1153060609539637417),(87,123710024695964),(89,123710024892470),(90,886441239605589004601581649999),(91,1400971),(92,77379554490087314031878289),(95,31133418919791602369683488),(96,14362001441),(99,14832820430),(100,708186330525489717430808944659),(101,849264348114804446112893894681),(102,2072801),(103,34456821085967879258587142),(104,1103511116423356589),(106,1139533316036698293),(110,1035946125620854931),(112,846770199038492815),(115,5111702064020294864714263610704019),(116,1917111),(118,9482450708836457300103),(119,990891434562527379),(122,129206710763694),(123,15168356438),(124,1135043461982658740),(126,66800826230511226116513928),(127,15704752156),(130,15704719384),(132,8265145765397131305103),(133,15704875163),(134,139104932823213),(135,116010826260627),(137,15101321302),(141,977399330331181209),(143,1013429227600052418),(146,1925135),(147,107212852961311),(148,873801693548224646),(155,12282093703),(156,1062978719843991756),(157,1024067),(158,15772180655),(159,932332543839125638),(160,123155906789409),(161,8560329705972183711912),(162,1441281085119332384),(164,16926990841650492131721238),(165,1058459174210732200),(166,240186664709775268365698596889),(167,64987289796530653948436616),(172,15705317591),(176,1058470171071865005),(177,100617059295379),(178,12282405043),(179,3189129079498663876464937027514075718432735238),(181,17248731222),(188,1058470170803470504),(189,1917109),(190,12618090910408166268950),(191,123707273224246),(192,16913031259),(194,12987070831177367224352),(195,15772016655),(197,139104932823256),(200,77380587521268440410333337),(201,1482931),(203,1288158688191963158),(206,1950187844287266848),(210,16712114357),(212,606657117106701646924365381784),(216,76170997650398403806806184),(217,138554237575343),(223,873798944232194186),(224,10604478497),(225,139099630723229),(227,436899197472727065),(230,129207784554671),(234,1117021915707932870),(235,123705729720462),(238,1040432130981847187),(239,66496713050082214595928203),(242,123155772538913),(243,633893309829293864700899172497),(244,5571186957027943792672),(246,1392782),(248,873790146729820294),(249,873792345753075846),(250,873796743799586950),(251,124804368777350),(252,3579060206902641614873),(253,873791246241448070),(254,873793445264703622),(255,873797843311214726),(258,12617965738),(259,83568923975735),(260,16980549813),(261,963883583378350263),(262,1695927),(264,136902218277033),(265,1302667),(269,136901479964807),(271,127006882062505),(276,8523413684433464967302),(277,9445854489604351402151),(278,1035927981598785704),(283,16376414386),(288,123155771564057),(290,138553498271835),(291,8670843509188802461830),(293,123155772473377),(295,1827031),(297,16376414418),(299,76473745564587181741719736),(300,15772475619),(301,106664641511558),(302,1157552112995606726),(304,1116988926265081976),(306,1040427732599824519),(311,15503515783),(312,1058472920589369538),(313,16443531443),(315,15235440819),(316,136355079921832),(318,16443531475),(319,12282388627),(320,1466515),(321,1139534413803233425),(322,62569069307998211073687698),(323,2064451),(325,138554237534383),(326,9187523507529656582328),(327,16980582645),(328,13892722831),(329,64987511238522682488291475),(330,14430150867),(332,14295916691),(333,14430134419),(335,16712114389),(336,9445854480806110920871),(339,65288156192370657376477319),(344,563003285641297949),(345,15168323767),(347,1008919576832491553),(348,100617260679225),(350,1058452577073848454),(356,15101321294),(363,12282282134),(366,13892894855),(367,1153058409576939701),(368,12617859123),(372,136903292018869),(377,55497419007054343473973257905663180870),(381,9482765980055048175722),(382,9298276035065322045650),(384,5756041752418271371295),(388,128653061267485),(398,129208187412678),(401,45640528773177699329105946),(402,139103992914074),(403,136352529449062),(404,101167351980179),(405,86871888756769),(408,75264155630656302309892268),(410,75263934305749616066535569),(411,532372856547274895651708911754),(412,1121520016837673154),(414,16913465464),(416,15168356535),(418,11409768595),(419,626468390340758509767516987537),(422,77379554490086764276064401),(425,15705317599),(430,15168348338),(431,1035941177416278150),(432,9482743481300378353868),(433,86871149649950),(434,129758144553162),(435,36573585126071830688751648),(436,134155586945236),(442,70730425133800161360142368),(443,1153058408301519029),(446,138548666392600),(447,16912678936),(449,123710024695838),(450,127008761233591),(451,8523395679932774531207),(452,74961924229800240000393382),(454,76473745623137275432468674),(455,103365838348427),(457,113263389532298),(458,121510599205058),(459,15503646890),(460,9731956875),(461,15168381141),(462,500916249595990120877827675837286534676546),(463,1269899),(464,10671497359),(465,15503540393),(466,1695883),(472,16376283314),(474,972895730972352647),(475,1135036314217447626),(477,24181431311140196295327758),(478,1360011),(480,12617728147),(481,139104932872370),(484,10551929453568162258970),(486,1139517370097967238),(488,98968060395688),(490,1135043460707328183),(491,8671005642625088069800),(492,1117015867252736089),(494,1135043460707287218),(495,9482572284033613176921),(496,1013426478418354370),(497,999917328266371207),(498,1013426478418247825),(499,12349530247),(501,9298276034512411877545),(502,16913465539),(505,1022413334157312135),(507,139104932921528),(509,16711827637),(510,1117019716348928135),(511,129205234229421),(512,999917329071677587),(513,16980394165),(514,16375799955),(515,117661972979858),(516,139104932790456),(517,65289410557456870878118033),(518,123323051700608133906350132),(519,71032878332474961285210280),(520,9482666903610414252179),(521,7969808679346279465096),(523,121510397894811),(524,139103389016245),(525,136904365760693),(527,76473598053691585059209420),(528,103367622153040725921095702),(529,1135030259721445407),(530,5111702073994596977337105866997907),(531,12618117929805699014681),(532,284755528881373903497283764246),(534,8375610030669062881418),(535,13893034119),(539,139100503228573),(541,8634076139426088599690),(542,136351187067000),(543,1121496924475826326),(544,9445854489055267061929),(545,15168364691),(546,1950187833415426070),(547,121510599155912),(548,124259176693906),(550,67103352950441143818174599),(552,8670987650768714457258),(557,126456052400296),(561,1139547610694869174),(565,4746653366775841281560113031790726),(566,129208120066218),(568,123709487775768),(571,86871888822305),(573,1121525515335098537),(577,123155503128600),(580,77380587521269540660183197),(583,129205234016395),(585,1008913529519095841),(586,15771820167),(593,1116992773749678110),(597,15772434638),(598,127005942538415),(599,129208120033446),(600,138553498763357),(601,93469830946951),(602,1916995),(603,129205032837289),(604,2097367),(606,12987210468604741615648),(609,1999043),(610,963870386419859479),(611,14362787926),(612,9187496479885115097256),(613,134702188298408),(614,963871487609159818),(615,1134992876326101023),(620,15168323762),(623,76473561160201787902754987),(625,127008157278374),(626,9335065933273747759264),(627,1117019716349272262),(632,1004401684494221471),(633,16980582625),(634,626472923849610675058424225944),(636,1139547610358939815),(638,15772123311),(639,12987052816778924843040),(640,9298276006472314863750),(642,873801693548200070),(648,139100167594141),(649,9334876756246713827467),(650,15704965174),(651,1117021911949459576),(653,15705358563),(658,1053941280395296893),(659,8264852994036614610977),(660,127008022913159),(663,873801694085095558),(665,36573843430029008950460454),(667,103365838438554),(668,1153058409576816819),(669,8707921675711766184130),(670,1117006518786801784),(671,15503868082),(674,12282314906),(675,117659825176744),(677,1139547610090750164),(678,15705063571),(683,1157561460119470269),(684,139104932872402),(685,15168356533),(686,136355079848104),(688,1058472921126396079),(689,927841585306673206),(690,1121520017039089872),(693,828762948495564951),(696,129208187412646),(697,12617965722),(698,134155587018973),(699,824252749852000390),(700,103366375170182),(701,136904366006482),(703,1058458625931321514),(704,100616455315603),(705,1153058408301502617),(706,138554371571884),(707,123155503652897),(709,8264952087524081336353),(710,7674633752569565028488),(711,8633792384058772242566),(712,1040427732532715665),(713,1761439),(714,67707483562114764608946209),(715,98967791960232),(716,810742502202261660),(717,98967590625448),(718,1013431425616593053),(719,129204361691293),(720,954878033860771985),(721,98967590600871),(732,1139547609688113333),(736,1135043461982617780),(737,8486502173637977514081),(743,1396214294534086678),(745,12987052816778589241376),(750,12349530278),(756,15237447501882203758617),(757,13355827335),(765,4612231005115496464416),(779,123155906756641),(795,1392655),(797,224856839192610),(798,3449143),(799,1400676665629884454),(800,3514655),(801,3547423),(802,1860017436120989718),(803,42540427859477222344168563295893323798),(805,3514649),(806,1053929734382108806),(808,1612355193965133894),(809,3579064710502268796942),(813,12322888965331752706122),(816,1153060608667230421),(825,67102135172563114608607318),(826,36574286124867380379582496),(828,7158160953350030549130),(831,3547447),(833,80273610948675),(838,3547457),(841,534854176828936409132123234440),(843,963870381855465495),(845,16912924726),(847,139104932823221),(850,3481935),(853,9482639882013656686742),(855,11437373169657520209951),(856,29319698112917294823981078),(858,9335151508263938785451),(863,711649014735487006),(868,1035914782559707169),(874,8523350641186648252554),(879,129204361674894),(880,100617461948573),(881,136351656902713),(882,1116972981198831736),(883,52896887902249042893193350),(884,129204563075226),(886,8191327264457341853834),(889,1445708812606111776),(895,4464580488581496635424),(900,1117015863494377505),(902,129204562944139),(903,109962371203209),(908,544988887400284185),(916,65289853522512868277403784),(919,1499315),(924,684627416971264024),(934,810742502202212376),(955,1135006074090520730),(956,11745411211),(967,8301958157414907936913),(971,12148097178),(975,1896081970556502072),(977,963869287847886934),(980,1008886590141939808),(983,86441553801710807428620317),(987,1135006073687965820),(991,1040445325121503367),(992,1058472368484507816),(999,123159127916625),(1038,15705161806),(1039,15503646887),(1045,10588976087196414443552),(1046,1917123),(1055,963856642323038294),(1059,1008905284121591904),(1062,139103456174248),(1066,113811198910599),(1071,1121524965713928361),(1075,12618009843414642122777),(1077,2064618),(1078,932341340871843987),(1079,3579078226246335963158),(1083,1504255607157899334),(1084,12618009843415447429145),(1087,8191142586083341181063),(1088,138554170409056),(1089,3383655),(1090,3383583),(1092,2213861508018545573910),(1094,15503843463),(1096,123155906691105),(1103,3449209),(1105,1153060609204125869),(1107,119311374639250),(1108,571996609764109550677930729494),(1111,13892706439),(1112,3481959),(1115,15839617226),(1117,128656485195914),(1121,100617260703894),(1123,16711950558),(1127,16443154586),(1132,3579060207452397428761),(1140,1153060609203740843),(1143,139100167577754),(1144,1013428127551529110),(1147,3514721),(1149,3514703),(1150,1544801199621603384),(1151,2064579),(1152,1008910230916923488),(1153,86322065752154),(1154,1134987379708313724),(1157,1035952721482891439),(1159,127005875364010),(1160,3383607),(1165,16926990787607296603275286),(1167,3449175),(1168,2810143),(1170,3383639),(1173,26599578134329822517215302),(1178,1117015865104793657),(1181,58639839060347777887608966),(1182,8191142586633432547467),(1183,896308694488260742),(1188,941344690761965702),(1190,15772016806),(1191,999895335215218827),(1192,122060220686486),(1193,129758144315567),(1194,932341340804694166),(1200,1022417731398590602),(1209,15503745190),(1216,13892968587),(1217,129207784300683),(1218,8634008580482332352650),(1219,3481969),(1221,129206173802669),(1223,3514711),(1224,65289669010057027776749704),(1225,127005338452137),(1226,12416622746),(1228,7674768860558251925640),(1231,1693488165703065656),(1232,1400686012351053880),(1233,57128423450335020332531856),(1236,12617859219),(1238,129207784136843),(1239,129207784038539),(1240,1657384043480358991),(1242,15772016782),(1244,103915594293390),(1246,65289410570967669760229511),(1247,13892837519),(1250,2515308503280075497729613917339700),(1252,3449191),(1254,12282290311),(1267,136904701427881),(1273,10551929453568162258958),(1277,1135011021960085660),(1279,12986944727638752886809),(1281,1153058410180837545),(1284,999917878962176135),(1288,26599578134303431016529945),(1298,873796744135131270),(1299,62871522074282909435568268),(1300,69521425950599287017750671),(1303,711653962269073441),(1312,129204361617547),(1316,7637740263871517638790),(1318,26599578080272879938953242),(1321,83569394008097),(1325,1020139972958652042525473701920),(1326,9335065933273747882192),(1327,16980582622),(1329,1585320401323024416),(1331,29319845722928921377816598),(1338,999886538719502471),(1341,544757697290793403921059741836),(1342,999917328870269063),(1343,1585320401054588960),(1346,129207784546474),(1348,1925291),(1357,127008761258150),(1359,3579064710502537543712),(1362,8191142586633432514695),(1363,8191142586633432539271),(1367,1058472916629209118),(1369,824256600088977543),(1371,11946795162),(1373,8523413693231168536710),(1377,101716571013289),(1379,121510397894802),(1380,9445872510601138765996),(1383,139103993348269),(1385,96217938935951),(1387,1008893738108371040),(1388,1013397337601654926),(1391,100616723685523),(1392,968374537145409671),(1394,51989713904173907562283144),(1396,1058470171071864970),(1397,129207784521903),(1401,1121496924475957398),(1402,96218610016391),(1406,11745288327),(1412,16912728094),(1414,134705611301043),(1417,9445854489604351516841),(1419,128104850071694),(1422,11745353867),(1423,7896161342680993431751),(1425,74961924229792541808378024),(1426,12147990675),(1427,7674534665130150518817),(1428,134705946468527),(1431,65288746582760457151651976),(1433,1008925627905581208),(1436,9298194954321929101383),(1439,1117019716348870822),(1443,15771943054),(1444,711654513434615946),(1446,1121514516997619865),(1449,122060287795286),(1454,1062978719844016334),(1455,1693419988130259000),(1456,129205636923567),(1462,1153058407831904440),(1469,1022418831984132266),(1480,16913317990),(1481,11437373169657520111647),(1483,702645114417979425),(1485,11409866894),(1486,15705309280),(1488,16913268832),(1495,1157543865919889555),(1497,96218609991815),(1498,6457081089160232771719),(1503,1860039977720168462),(1511,8191142586633432547473),(1513,716158662683549838),(1515,11745411087),(1516,1292586425543942176),(1518,96218677100583),(1521,15503532199),(1523,36573806509514315025088537),(1526,9298217465724473000070),(1529,9187442420744721891414),(1534,1441218405239021600),(1535,13872496536165609562167),(1537,1417387),(1539,188030850195478),(1540,1360014),(1541,319503),(1543,1179773),(1544,11843201539279130345503),(1546,106664037671058),(1547,1237127),(1552,15772041370),(1558,8597191663976556691608),(1559,633900564749405747211666915480),(1560,85771571437661),(1568,9335110969818904633500),(1572,136351656837177),(1573,74960558977053760920043654),(1583,138550679658550),(1591,1008892638596743264),(1592,122609438769182),(1593,122601586933790),(1596,1612413468081176614),(1597,8523418179785748267146),(1598,8634098644228005576842),(1600,13208332681419566997542),(1606,16644915320),(1608,15705358438),(1616,2064528),(1618,7158165463548002771082),(1621,5192923331459341321992208565862552),(1626,9298122867041077305433),(1627,465519862336850895076083253388),(1635,55616491367525793297227912),(1643,873798945037435014),(1644,65289927079803932852248712),(1646,129204361502859),(1647,74961924229789240857280646),(1652,9335052407077675983005),(1653,7158183477944901517446),(1654,123155504037921),(1655,716157561896443937),(1664,122060287959235),(1667,534854175943384603354314457224),(1668,999917878961627271),(1670,15704768542),(1673,86867928891425),(1679,123155906248737),(1680,113256207958097),(1688,1392806),(1693,124805107114118),(1700,11806790001720499306528),(1701,873794546454118534)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2575636 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b3c4c985a3167d 0x6cc12484630806 0x1eec15180db84b2 0x10fa053c0a7096a) (w 0x301c39f880b01f6 0x24ac48f846108be 0xc4c43b83db0d46 0x29c3ea8317062a)) (q (w 0x8343f6423b8fe2 0xa965bd83d484f7 0x532188c39b06d1 0xc4c3fc83db0b0e) (w 0xc320a6c73f062a 0x17bc40743179a76 0x93c1abc6230c4a 0xd5c3fa43a78fea))) (q (q (w 0x137408e843e86af 0x4ec40784f3029a 0xe9c3f8872f0766 0x9ec1ab80a70faa) (w 0x28a09dc0a70faa 0x144c3dd414d8592 0x4c42bc8683060e 0x29c3ea81330256)) (q (w 0x3343fc412b850e 0x1cbc09581318476 0x4ae14380a70faa 0x15e443783070ec1) (w 0x1df43f8842f08be 0x53426d84d70ff2 0x29c3ea87ed0146 0xa1c09d880b0fea)))) (q (q (q (w 0x31f2095c12b01f6 0x213403484b90822 0x1cbc15d822f04b2 0xc14034413385ae) (w 0x110c20c86830b46 0x8bc14382270266 0x4ac16b872f0576 0x2972099c0a70faa)) (q (w 0x21dc1dc87f907a6 0x1b6429988fb08ae 0x4cc3ff86510a92 0xc54189824f018e) (w 0xa1c09d880b0632 0xaec16082d7041e 0x29c3ea872f0256 0x1cbc14381310766))) (q (q (w 0x1f5413d80a70faa 0x123c67540a7814e 0x190c5eb81a28257 0x6441f885088263) (w 0x11c2728283013a 0x8a204ec6270982 0xc6c416813d0566 0x4ce190800b063e)) (q (w 0x1bb209dc26f095d 0x93c25c825d1306 0x4ec12c8229095e 0x15bc12f83ce829b) (w 0xedc1b4839306c2 0x157413c832d065e 0x188431486271306 0x8a4257831d0466))))) (q (q (q (q (w 0x188c0a6813b04b2 0x4ec12c82290ac2 0x96412783408277 0xcbc17e414d8276) (w 0x132c2be88c703aa 0x8cc12c825309b2 0x64601d84af063a 0x53419788c703a9)) (q (w 0xad41b082368347 0x1dc229854f0c46 0x9c40c881a3080e 0x12bc12c803b150a) (w 0x440a6813b063a 0xcb41db4191801a 0x106c20c855d0347 0x9640c8806d02f2))) (q (q (w 0x4ec257831d0466 0x139c376834082f3 0x534257813b04b2 0x4ee0a688c702f2) (w 0x132c146857d05f9 0x2a6c01d821d055e 0x53612c8a8500ee 0x189c023860d0a05)) (q (w 0x18a422081b082f3 0x101c0a6817905fa 0xe4c1b4800d0892 0xd2c1b68371069e) (w 0x9c4236803b00ee 0x4ec18d8259150a 0x18a429c857a829b 0x5e612c814d06ba)))) (q (q (q (w 0xe40f8839100a1 0x16141008b3f0aba 0xa540c8c31b04b2 0x2a14236803b0532) (w 0x9640a6832f0276 0xad40d841d582f2 0x93c2278b3f0aba 0xec2c281910402)) (q (w 0xc6c542827108da 0x5341ae832f0276 0x6460ea817904b2 0x161413382011645) (w 0x3413f8393078a 0x2a14236803b0322 0x5341ae832f0276 0x36066817904b2))) (q (q (w 0x2c7a01dc3e116b9 0xe2c03b414d8872 0x1420bcc31b0696 0x94c17e85650baa) (w 0x33409d8259029a 0x151c068836880a3 0xb7c22085650a06 0x14602882590c52)) (q (w 0xf741ad829b03fd 0x14417e86d5163e 0x5e409c853b065a 0x4ec18d82590076) (w 0x341b2806d019a 0x4e41ac82bc8077 0x96401d833306ba 0xee006813b0636)))))) (q (q (q (q (q (w 0x15a40668333076d 0x7ca036c00d0076 0x2c7c1ad829b049a 0xeb41d4805105fa) (w 0x33409d831b00ee 0x146036800d0076 0xec2b480cd0345 0x97c04b40d1801a)) (q (w 0x14426980230273 0x15a409d831b01a2 0x8e036800d0076 0x53610185510b81) (w 0x15040a684c9167d 0x1441aa802306d2 0xec12a806d01a2 0x96409d800d019a))) (q (q (w 0x8e26a80ae801b 0x14da01dc00d10d5 0x86c004405180b2 0x240c2f7890480b3) (w 0x1372036c17102de 0x26d404b40d1849e 0x25a0a6c1370277 0x1661f38059054a)) (q (w 0x71415c80fb1111 0x93c39c81f10ce6 0x11245a6831f0856 0x34ec35f850109b2) (w 0x5b40b8816f02be 0xbfc18180590e5e 0x166102843705ee 0x14a0bcc28b012d)))) (q (q (q (w 0x64630b8477069a 0x94228823f0b2d 0xf5a0d1c47b04b2 0x16c00f41b18402) (w 0x220c63c84d883ab 0x29fc05f86c107ea 0x31cc26a833f106e 0x86e12788250f0a)) (q (w 0xcfc21984450d6d 0x308210ec457104a 0x33a113ca4d02be 0x27cc1568b9300ae) (w 0x29c321867f0792 0x143c2c4853080af 0x10c427683f509b2 0x15c35b86cb0db6))) (q (q (w 0xb2441b82270686 0x209410d8697043a 0x115c107801f049e 0x1f7431082330bce) (w 0x5e202bc22f03aa 0x7c41e8057161a 0x188411985e107ee 0x6cc04b4057845e)) (q (w 0x8cc11783f700ae 0x253404b4057803e 0xfba02bc01f00ae 0x124067c0bb0756) (w 0x344c39284db012a 0x6f431082d916da 0x1e120d9c003106e 0x294c0e2883709aa))))) (q (q (q (q (w 0x15542ce41d58e8e 0x2bc24585e70a1a 0x87616c862109aa 0x344c39280490b19) (w 0x7540d9821d106e 0x25c02b81bd0fee 0xcc03880b080af 0x15541c080c3018a)) (q (w 0xa7c25f859d009a 0x13543108a030a1a 0x1242019c4d30006 0x30c2f08b6d053e) (w 0x2c5c1348231045e 0x188430b8ced012a 0x1d02058c1bd049e 0x7a0d9c77f038a))) (q (q (w 0x3143878227929a 0x14c0d9833900f6 0x135400180af090e 0x2c604b81bd0162) (w 0x134062818d0251 0x14c0d984bf15ea 0x135400180af0a1a 0x1884501829f037a)) (q (w 0x2c5c1158268809b 0x13430b8ced012a 0x13631080970162 0x2b4c08485950155) (w 0x25c3bc826915fa 0x4406280168157 0x143410e81890016 0x56c06980ab0006)))) (q (q (q (w 0xa7c11c815d0d26 0x188450182a10bce 0x6f41008203049e 0x124a055c04d05b2) (w 0x30c2d080b1802a 0x34444880490132 0x30a062c097037a 0x12340248095019e)) (q (w 0x6f404b80c509b6 0x13405584850916 0x2b4c0d78cc6819f 0x352a069c097037a) (w 0x9a41338bd3042e 0x34c118822682bb 0x33c125871f02ba 0x122c04b80c505b2))) (q (q (w 0x13602680ab090a 0x2840d6834503e1 0x26d4055c94d0492 0x2b92067c13d018b) (w 0x12404a81d902ba 0x290406740958402 0x1772067c01f012e 0x26d400f40d3842a)) (q (w 0xc5c123415d812e 0x80c09e8aeb09fa 0x27c052801f0402 0x33c068815d078e) (w 0x13e44a640cf812e 0x7c23d82d9019e 0x60410e40cf812e 0x11c00180af03c2))))))) (q (q (q (q (q (q (w 0x33e02b80cf09aa 0xefc0f181870065 0x10d422b849d1942 0x195c48f86a50866) (w 0x2ce408181970caa 0x2c2440888351046 0x13402b85ef06fe 0x93c2698047019e)) (q (w 0x1354057801f001a 0xdfc0e388508067 0x217c1fb404d8bde 0x10741c640af89ea) (w 0x2b459984e30922 0x8bc14784c30c42 0x93c0678033015e 0x93c1cd854a815f))) (q (q (w 0x40c057851a8207 0x3d2057c621015a 0x19842b3832f1586 0x2b420a8103015e) (w 0x98c07a415d8c42 0x19842b3815d09f2 0x9c4081832f082a 0x33c0198b33015e)) (q (w 0x2b414784c3049e 0x12dc04b40f58c42 0x12441bd83f702bb 0x188405680af01ea) (w 0x2b601980cf049e 0x7a057c24f0621 0xdbc4f340f582ba 0x15442f0829f0922)))) (q (q (q (w 0x6362f7805682bb 0x3d4127862102b9 0x7e207ac0cf0066 0x1e5426d88231672) (w 0x21443ab80f5038e 0x93c2638c5f031a 0x2b401980cf00ae 0x2fc24e8a9e81eb)) (q (w 0x1334386851a817f 0xca412783410e5e 0xb4c069809682bb 0x84207ac0f501a7) (w 0x60605680570302 0x236459c82590881 0x2c2426d882307b6 0x1d5c3f5801f009a))) (q (q (w 0x93c263862110a2 0xcc05680f50302 0x15c2f78057019e 0xcec58b854280af) (w 0x24944f984330106 0x86436586c10c86 0x117c26340ad8222 0x12a425389c4819f)) (q (w 0x2a1403b40f5814e 0x52c14f854f0486 0x188402b80190286 0x2ac36f401984b2) (w 0x1acc4588535041e 0x136c5208b3910ce 0x20440e38795012e 0x21944358845106a))))) (q (q (q (q (w 0x83c0e281308157 0x1adc35988b10a6a 0xfec02b840e8287 0x10d421383f510e2) (w 0xa8c43580810286 0x1f4c59c8865020e 0x214426a84d30f2a 0x21ac28782590156)) (q (w 0x732055c24f106a 0x50e57589b5078e 0x2ae43580ab0fa6 0x21420a5c1c50f29) (w 0x267c11b418d83a2 0x83c00082590ae2 0x227c15482ab04da 0x9dc22a41cd8c7a))) (q (q (w 0x93c1c3835b04ba 0xb5c0b78c7a83b3 0x48403485730682 0xdec223857e80d3) (w 0x102447482570a36 0xa3c086857507ee 0x105c06a41218c4a 0x8240b282bb0762)) (q (w 0x940b084f081ab 0x15c26d862104b2 0x59631081a282c3 0x7ac0f78c810f55) (w 0xbfc18185468347 0x17720f5c24f0a5e 0x7be1698b130466 0x55a0c3c18713e5)))) (q (q (q (w 0x11e40f08cd9046a 0x88c2c0415781d6 0x3f627d80fc83e3 0x3d20fcc425089d) (w 0x13a40c2828906d6 0x227c36085c90b96 0x1ac40a48655110a 0xa6c14940f5833e)) (q (w 0x616053839c8293 0x1512053c0a702cd 0x5cc1e0405980b2 0x826127855a82cf) (w 0x3b2108c4d10699 0x33bc51740ed825a 0x8760638ac6842b 0x137a0b0c08102c1))) (q (q (w 0xecc05a4227849e 0x8a63128caa816b 0x50419581e708ed 0x312418741e7837a) (w 0x21440e487948457 0x1141f28732845f 0x1d5c23c84cf0b3a 0x1e540de88110296)) (q (w 0x1e542118333065a 0x1dc1a889048463 0x8ce40880f301b2 0x1dc01684011209) (w 0x113c119840b02aa 0x8be268822e8467 0x214405c82330d55 0x1e540de84cf0392)))))) (q (q (q (q (q (w 0x8bc0a587570236 0x8be39988110462 0xb3c087c10f114d 0x25a118c37705d2) (w 0x16439782bb0ad6 0x14bc29480688467 0x1edc12182510a36 0xb5416682d107ba)) (q (w 0x7043ab80590466 0x1cbc0cd8811038a 0x8ce09281a080d3 0x8de0b989cd1209) (w 0xa9417b815f0109 0x25c12482ed0dd2 0x3a4160872f0336 0xb5c11b80a8810b))) (q (q (w 0x2143ca870d12c2 0x21639783d501d2 0x1c340b9814d1209 0x1e5211bc5450e5e) (w 0x1a1444282370466 0x151417b815f061e 0x211bc24307fe 0x2b7c4828063136a)) (q (w 0xf9c15d856b0a8a 0x211cc0970e5e 0xb3c16987b7046e 0x1cbc11c82c1010a) (w 0x1d5c0eb818c846f 0x19e4032811d0eee 0x204417a80a9132a 0x8dc03487950e5e)))) (q (q (q (w 0x2b6442840658472 0x73c09b812d0eae 0x5cc3ba89050396 0x1e54032816d02ea) (w 0x1b7a032c23700d2 0x25c1108353026e 0x10cc00d80a680d3 0x19044c781470192)) (q (w 0x404357867d0c96 0x1e418581988037 0x7cc18d8384814f 0x11e409a40c983ee) (w 0x20b208ec9511a02 0x93c08e4135827a 0x4f609a8096823b 0x2b8400a814783e6))) (q (q (w 0xbdc5fe418d866e 0x147428f89b08397 0x48c01f8412839f 0x341c394844e83af) (w 0x48c4de41f3849e 0xeac05d422188fa 0x93c0dc40c38186 0x28404b4237837a)) (q (w 0x4be09782370473 0x14c0058999023d 0x1060208a26846f 0x1dc00483511321) (w 0x8ee005807b00f2 0x224402283e30b39 0x2c0de824f164e 0x342405e423f825e))))) (q (q (q (q (w 0x14c022859d0086 0x6f4127823f0c2e 0x31a021c12f0016 0x6f430b8045076a) (w 0x62411040bd825e 0x62600580450b3a 0x56c0aa80f30475 0x624448803f03ae)) (q (w 0x6f402180bd0246 0xfc0f94043825e 0x10c23b832b0246 0x10e0978007037a) (w 0x266205ec6c91091 0x46c0a08891007e 0x4bc00581bd08f2 0x8dc021415b8086))) (q (q (w 0x56c23b81bd0c2e 0x47c03d8041025e 0x185c23b805308ea 0x2c0de804302b6) (w 0x16742834041825e 0x224419584790d56 0x2c0de824f00a6 0xde4014802d025e)) (q (w 0x11bc22940438082 0x10c01f861707ca 0x2c127802d0052 0x2822014c041025e) (w 0x14c1f2846f052a 0x104097800b049e 0x1aac68485ea805b 0x93c01684790246)))) (q (q (q (w 0x167410e844c807f 0x3cc1f0803f0a0e 0x1040058007049e 0xb423c812302aa) (w 0x11e40f98029037a 0x1c0de802d0246 0x2bd404b402d8052 0xf8c0618076807f)) (q (w 0x48c0aa80f31a12 0x2c0a086170052 0xb40de8891049e 0xfc0044043825e) (w 0x5440538199052e 0xeac1ca8141037a 0x2c448862b0236 0x185c021847f0082))) (q (q (w 0x2242053c02d025e 0x18ac1858009007e 0x5040de815301e2 0x15b401040098c2e) (w 0x29c004861d04fa 0x24c1ca81230052 0x11cc315811b0752 0x10c23f80410016)) (q (w 0x26016812f0c2e 0x93c0048a7d0185 0x46c4488029037a 0x4bc01686170086) (w 0x17bc68f40098016 0x141838029845e 0xb430b81230282 0x186c0144093825e)))))))) (q (q (q (q (q (q (q (w 0x241d48123000a 0x2c08d83950126 0xb430b80430082 0x2b4c04b4005825e) (w 0x2e26787948013 0x46466c81571291 0xa623c8005037a 0x23c41a480350895)) (q (w 0x189c244402d849e 0x5bc0758148806b 0x185c002852704b6 0x25a020c0b10282) (w 0x22440208171003a 0xbfc0c7401d8282 0x2dc020404381e2 0x12602480ba8127))) (q (q (w 0x3cc030834900ed 0x6540c7806f018e 0x19c024800f0606 0x1c40218093003a) (w 0x185c0de804102e2 0x3e05888910282 0x11e41278d01011d 0x2cbc08e81fe803b)) (q (w 0x6f403d801d029e 0x760078479000a 0xd400e806d0085 0x11e400281bd049e) (w 0x49c3bf401d801e 0x46413a81f8806b 0x7401a828303fe 0x11e400281bd049e)))) (q (q (q (w 0x12c2ce401d801e 0x364022815501ce 0x113c1f280e301ca 0xa0c0de81190802) (w 0x11e4127842b16a6 0x2e40468524806b 0x7f435f89050602 0x10ac5a98283006a)) (q (w 0x3c23c8005049e 0xd40fd401d803a 0x93c215801d16a6 0x760078479000a) (w 0x55c285893f0d55 0x5c08c802919b2 0x93c23c801d0656 0x760078005037a))) (q (q (w 0xa6127829b089d 0x1142ce837301f9 0xbbc01480df0896 0x8440de816f175e) (w 0x11dc029800f0366 0xf201ac24f003a 0x37c01a83e90a7e 0x6cc1088baf0052)) (q (w 0x74127847700a6 0x71435f4029801e 0x3e406c83b0806b 0x47c3c780d7164a) (w 0x1401a816f0052 0xcd423882110c4e 0x3c0de84770366 0x1600e8053049e))))) (q (q (q (q (w 0x77c02280f307c9 0xb4063401d8022 0x6f40b8801d0b3a 0x3c23c80050022) (w 0x52c2388733003b 0xcaa005c00f0016 0x189c0c8809d0506 0x4400781bd049e)) (q (w 0x303c0054005800a 0x7141b14005800a 0x3c002801d08e2 0x298a002c5930382) (w 0x173c1d8400b830a 0x19d436585a70cfe 0xa3c1ec400f89d2 0x93c3a48cb5049e))) (q (q (w 0x16e4451874c8023 0xfea00ec6211406 0x93c0438995082e 0x280c00e80298aea) (w 0x32d400886210bc6 0x115c12783d90e92 0x442fc837e8023 0x7629b80968023)) (q (w 0x1fcc263893b0959 0x20fc620402d849e 0x25a01ac24f064a 0xa3c014402d805a) (w 0x1e8c086803d8812 0x188426381ef06ee 0x17bc65a4041849e 0x209422b83d90082)))) (q (q (q (w 0x460088461049e 0x91401ec03d0315 0xf6422b883700ae 0x4612780110102) (w 0x2b4c37380270175 0x178a013c09702c6 0x1063108995119e 0xcf2021c1130021)) (q (w 0x44023804308ca 0x1a40f580228087 0x12612784c70fe6 0x8c2a38d3b156d) (w 0x1a41bb872f0682 0x12e019824f0c42 0x17bc030c0ab0fd5 0x25a038c04700df))) (q (q (w 0x11c00f803b0f82 0x10c019c04b0066 0xdfc040801108ae 0x752008c011008e) (w 0x145c04b40438be6 0x1ee0a280968097 0xfe421484a50c8d 0xc1c297408d8c42)) (q (w 0x24e06a82e2811f 0x24a053c20d01a1 0x25840ae80a91186 0x3a4049c70d04b2) (w 0x1cbc42185ef00ca 0x24a058c24f0682 0x24e12783410e5e 0x205cc72f0002)))))) (q (q (q (q (q (w 0x5b40548679049a 0x17bc158876900b2 0x2c416580b900ca 0x29c39783410642) (w 0x1fa058c011049e 0xff404b407f8596 0x1c642fe86748173 0x212061c2cb0bf6)) (q (w 0x1e1c0ae80930bde 0x209c1a0807f04b2 0x2c441b884f049e 0x2ea042c0b1173a) (w 0x93402f83eb046a 0x2adc0d786790b16 0x5b428886e10152 0x7443fd872f00b2))) (q (q (w 0x6f430b8ced03ca 0x734361405f810a 0x2a612c88a8810b 0x3c36083f50bd1) (w 0x71c3c9400f89d2 0x71c3bd40b19086 0x2644da40bb8fba 0x25a04cc715012e)) (q (w 0x26441580c7830e 0x4406880b10176 0x17c371824f098e 0x2c60a180968133) (w 0x218c05dc33f017d 0x210c41080b104b2 0x1f8a06ac24f098e 0x1f64058825917ce)))) (q (q (q (w 0x89c6a480968163 0xbdc2d3868d0986 0x27fc38c86750d96 0x32c0558879092e) (w 0x93c26380c30162 0x2a441e40ab8022 0x32c43384210676 0x2ac40a87dd020e)) (q (w 0x26426d80d50186 0x93c26380810022 0x296a04cc05f0dc6 0x3c252826d0c8a) (w 0x21ac28a8001020e 0x131c0088621191a 0x26402f86e3049e 0x1954296879e801f))) (q (q (w 0x136c3c383c91236 0x2a4424833f102e 0x109c218833b093e 0x20dc5ce85ef0196) (w 0x213c3ef8107058e 0x131c0408011001e 0x14da007c24f00be 0x146028805f8606)) (q (w 0x107a04cc1d1001d 0x32dc13981a9075e 0x70c0b38193044e 0x2404288816d09b6) (w 0x17bc42882410c2e 0x3c04c8837037a 0x1f72007c099173a 0x1fc584409980e2))))) (q (q (q (q (w 0xcf404c804709aa 0x1fe0078113008e 0xcfc0638921084d 0x1c45848b91102a) (w 0xa8c26984d5008e 0x44c03f833d001a 0x52a03fc00f008e 0x1fc0ea80998bde)) (q (w 0xd4c007804709aa 0x10bc095400f801e 0x190c0cf815f060e 0x2340be86e30d6e) (w 0x93c3a287550e82 0x3c008886f0e6a 0x236217808e80ff 0x89c15485a71341))) (q (q (w 0x57c47782f104da 0x23439e86e301ea 0x1d043a5807f060e 0x1d1c43787350eaa) (w 0x3c1bf800f0022 0x1fc10684c480ff 0x93c3a4848309ba 0xdfa03fc00f0e6e)) (q (w 0x3c03f808d808e 0x1d1c1be809300ff 0x36c04b408f801e 0x1d3a047c08f0127) (w 0x1d14008808f0176 0x13542418749049e 0x1fc3a384db0e86 0x3e0078105001e)))) (q (q (q (w 0x66c26e842f0059 0x93c1828047098e 0xb041588766805b 0x1cbc55b82bb107e) (w 0x44269842f104e 0x1fe1278835098e 0x21bc21781eb0ecd 0x604024882709ba)) (q (w 0x66c0078011104a 0x23e12787f3098e 0x1fc01a802d0a35 0x66c1a084dd085e) (w 0xaec5f98af30092 0x3c397808f01f6 0xb6040824f098e 0xcc41bb810f05d1))) (q (q (w 0x604127862100d6 0x66c053403589a6 0x93c31082308093 0xd0419081ea80d7) (w 0x604024802300d2 0x126040800f049e 0x265420a8c2d0bc1 0xfd4508815f0082)) (q (w 0x44127862107f6 0x229a020c00f034a 0xfec27784f701de 0x93c02080230066) (w 0x1060168081001e 0x93c14783050451 0xc0c170407f801e 0x81c15887690036))))))) (q (q (q (q (q (q (w 0x1e9441b87dd108a 0x1fc00f804d0486 0x93c2a3802d0022 0x15c024804105b6) (w 0xce200dc00f0102 0x120453d807d11fe 0xcc03a84ef09ee 0x151c00d80470046)) (q (w 0x3c12780570082 0x6c404b401b8102 0x6c5578d0c805b 0x58404b40338102) (w 0x3c019801f001e 0x6c1c184dc8067 0xa46174041849e 0x1884147810d0093))) (q (q (w 0x1d6007804d849e 0x2ce443280bf1045 0x4412785ef106a 0x86c605865280fb) (w 0x31cc41e833f0e5e 0x44127807d104a 0x151c019801b00ea 0x3c02b824f00d6)) (q (w 0x4602084d50102 0xa3c08680290241 0x93c3fd800f00ae 0x44014c837048a) (w 0x1ac2a3804109aa 0x204007824f00ae 0x1c426e40118066 0x1a7a020c24f0f0a)))) (q (q (q (w 0x69412786210092 0x3c02b8049801e 0x1adc0ce801e80e3 0x1f7419f82c310ce) (w 0x1842f78c73107a 0x135412784c700e2 0x6c01980110082 0x20400781a50986)) (q (w 0x17bc024885080e3 0x20402b8071106e 0x4402084d5001e 0x348446c40718036) (w 0x31cc41e87dd067e 0x131c03a80610bde 0xcc008804109aa 0x93c03885470036))) (q (q (w 0xa4040800f00ae 0x10426a80710a8e 0x20400d800f00ae 0x4612780110066) (w 0x1e5403a80490a8d 0x15c2698c710bde 0x136c127800f0102 0xea008c01b0022)) (q (w 0xc2c114401b808e 0xa6007824f051e 0x9a019c0430021 0x6f4035858b00f2) (w 0x15c30b81e519da 0x9e00780110066 0x15c0ea804900dd 0x44013800f0066))))) (q (q (q (q (w 0xb6c014806e8083 0x15c01380410b16 0x75400781e50066 0x135404c40278022) (w 0x440ea8027008e 0x940b080188023 0x136c310801f0266 0x13c3ab40198102)) (q (w 0x443a3824f0bde 0x20402b804c804b 0x443a3837d001e 0x20402b80250e9a) (w 0x440468011001e 0x262c1e389b8801f 0x9616a84ac8023 0x15da013c095001d))) (q (q (w 0x9a44878117013e 0x3c111842f05ae 0xa406d817a8053 0x99a019c09701a2) (w 0x166411e830501c2 0x4241344041812e 0x12f2021c097049e 0x1454646845f015a)) (q (w 0x131c10c80431a1a 0x34401480db049e 0x21aa024c1c1012e 0x36c01980490082) (w 0xce04b80d10052 0x9e42ae88bb0795 0xd6405282250a86 0xbfc193838f0252)))) (q (q (q (w 0xa406d852b0406 0xc0c3df81288083 0x93c1938547047a 0x21aa020c0410a56) (w 0x25cc42a8049879a 0xcc06d80410432 0xce04b80d10052 0x8240c982590001)) (q (w 0x7f40b98344809b 0xc9c2a3823d04ca 0x13e58e852b049e 0x9cc13282e50d69) (w 0x964435800104b6 0x13c10c89730712 0x25c127804d163a 0x40a019c03309b6))) (q (q (w 0x20402b803d010e 0x2c944538582807b 0x3c127862107f6 0x9406d801e80c3) (w 0xce019800f012e 0xec4071898102ed 0x64c28d8b290dd2 0x4428d406b8412)) (q (w 0x8f41278341040a 0x93c2a3823d045a 0xec2037c06b0023 0x254c18680e30c1e) (w 0x3840fd824704b6 0x9244da80a5078e 0x80403583210a36 0x7ea035c06f1302)))))) (q (q (q (q (q (w 0x21540fd4071905a 0x20b42a6809701a2 0x1bc4c0806b0286 0x1be019809701a2) (w 0x268c14e88a7054d 0x9ac17683b103ee 0x5cc0d681ab034e 0x1c3437482491652)) (q (w 0x93c10481930a36 0x5cc0fb4075801e 0xd043978ab30a8a 0x8f4116800f049e) (w 0x1d458e824f0a8e 0xc84062851a80eb 0x2c7409a81fa80f3 0x1bc04b803300ea))) (q (q (w 0x50c00a854c80fb 0xcc0378b1d00f2 0x2845d9407f812e 0x1bc03a807f00fa) (w 0x242a037c033012e 0x1f6104819305fe 0x25c019806f0022 0x34ec123401181a2)) (q (w 0x146c4da80a500ff 0x215403840878642 0x444c080870286 0x25c019806f01a2) (w 0xa041e683dc80e3 0x1c40038015802a 0x4402b8981010e 0x1bc03e808101a2)))) (q (q (q (w 0x151a003c0970066 0x3a008c24f00be 0x70c1f6405f976a 0x17c00a81fb028e) (w 0x2c74008805700f2 0x1f400381d302da 0x25c040803300de 0x5944404007801e)) (q (w 0x8f46a48935007a 0x1c04b80290ff6 0x8640218726802b 0x1a1402680150b32) (w 0x1dac0f387af110a 0x1fec12788270c42 0xa43ef8787106e 0x56003809701a2))) (q (q (w 0x25c06880610081 0x8f43df4033802a 0xcc008884718de 0x540688007012e) (w 0x215406d80488067 0x25c01480150066 0x5606880070ff6 0x1ac014c1431739)) (q (w 0x1c00a80d1012e 0x260404380288067 0x25c06880150066 0x1340274015800e) (w 0x62014c015012e 0x3c04b8029004a 0x16443934019802a 0x1c00a80970032))))) (q (q (q (q (w 0x6600a809700ea 0x1c3fd80270e4d 0x6400a8097163a 0xfaa00ac01b000f) (w 0x2adc0f5803505a2 0xd0439783211a76 0x11c007824f00d2 0x360408007001a)) (q (w 0x9340f582d11949 0x1cbc02c83210a36 0x3c12780690682 0x2d41644019800e) (w 0x61c28786551392 0x131c023886b0286 0x8c00c80b3049e 0x26f200dc015000e))) (q (q (w 0x1b40c18077005e 0x12ec25f801f11fe 0x122c02b80450022 0x11c001807d0036) (w 0x1c011800f03c2 0x3e04b80150102 0xe0a006c00d0031 0x3e00384d5001e)) (q (w 0x11c25d85c10ae9 0x3e40574011800e 0x1a008c011008a 0x22c03f401980aa) (w 0x6c42a389b515ea 0x3412781430032 0x8c03e804707da 0x42006c015000e)))) (q (q (q (w 0xc03e800d0a36 0x8c00781bd008e 0xe04b8015000e 0x8c02b859f012d) (w 0x7c00380030102 0x1e31180038006 0xd1a006cbdd012d 0x1a9432d400f83c6)) (q (w 0x261c47b800a8023 0x1a24345846708d2 0xf6c2a48bfd0dfe 0x5604880968017) (w 0x292200cc00314bd 0xbca00dc86d1482 0xf6c531833f039e 0x114a00fc45d08b2))) (q (q (w 0xc22a40238006 0x9e00181b8804b 0x6d2014c0030375 0xc0db402f8006) (w 0xd60018a288067 0x29d201ec003154d 0xc53e40418006 0x11600185c28087)) (q (w 0x24f2009c0030025 0xc4a740478006 0x1360018d088093 0x10ea027c003179d) (w 0xc05140558006 0x17e001887e80af 0x11aa030c003118d 0xc67440698006))))))))) (q (q (q (q (q (q (q (w 0xe0018aa480d7 0x9a036c1f719bd 0x85c04b406f806e 0x1d604d809680e3) (w 0x25a03bc3f3012d 0xf404b4079930a 0x1f65748096807b 0x25a03fcab3012d)) (q (w 0x11c04b408792aa 0x22e66e8096808f 0x25a024c049012d 0x13c04b408d831a) (w 0x23e5b08096809f 0x25a02fc05f012d 0x10b404b4091850a 0x2661238096812b))) (q (q (w 0x25a04dc1dd012d 0x98404b409f81da 0x28e21e80968143 0x25a052c53d012d) (w 0x352c04b40a7879a 0x2ae28280968153 0x25a056ca41012d 0xac04b40af84ca)) (q (w 0x2c609880968057 0x25a028c051012d 0xc04b40b383e2 0x6e00d80968007) (w 0x5a04bc0050181 0x5e0de8b97007a 0x2d60b48115005d 0x92a012c0fb0049)))) (q (q (q (w 0x119447e40b5816a 0xf205dc33f084e 0x45400440bf83b6 0x13c017803319da) (w 0x306608830e809f 0x9bc061c2391811 0xa440f640c580da 0x2405a8cec81a3)) (q (w 0x152004c3a1037a 0x62a034c1ed00d2 0x30a05ac8a7158e 0xef404a40c3939a) (w 0x1143d440959576 0x2d605a8558808b 0x7b206ac0d10e29 0x20c00640d7915e))) (q (q (w 0x190c08889f3055a 0x114372400d8cfe 0x15601c8054808b 0x34c206cc8af05ba) (w 0x2c438240db841e 0x1524038811117fe 0x3244054859b01ee 0x5ec28a8d0d0042)) (q (w 0x2a2428d8c030a9a 0x72058ca89191a 0x22440538307007e 0x2c45ce401d8282) (w 0x168a00ec01d1512 0x7d4048830500e2 0xd143cb82f105ea 0x8aa038c3a5003a))))) (q (q (q (q (w 0x541ef87cf0de6 0x182445b806703ea 0x4ec2558277000e 0x30407b406785ee) (w 0x14546868021058a 0x1c403380a78a36 0x9b417b83450142 0xbc4183814105ea)) (q (w 0x22c04c4067803a 0x19c39384b3173a 0xbc418383050b32 0x7d200ec01d0f2e) (w 0x19e1a282f501ae 0x74038c62b000d 0x74544810a803b 0x24445780548117))) (q (q (w 0x15617689a904b6 0x33a048c15f0465 0xa4417d84bd0972 0xc1c0bb81ed01c6) (w 0xa0460a40b185da 0xe9444286c10162 0x24406a40a5814a 0x22c038855f014a)) (q (w 0xb9c0004091803a 0xe9400e809100aa 0x34444840558116 0x1f202ac08b00aa) (w 0x28c09d408b935a 0x1a140e5808e8123 0x28e0af8233110a 0xeec0d0849917b1)))) (q (q (q (w 0x158c3ee87d9024a 0x23a051c15f0146 0x1e34251800b05ee 0x28c3bd87890f02) (w 0x1c404885f90abe 0x131a005c055003a 0x8413682c500e6 0x323400085151a1a)) (q (w 0x740af800b00e3 0x1acc24c80108017 0xd8c088842114ce 0x224422f83db067e) (w 0x1c2405e8d1f056e 0x1540058089012e 0x4606c80688017 0x24d4442868500f5))) (q (q (w 0x1565ce815f0466 0x31bc00a813b1739 0x1e1c02a81411122 0x2d2005c01d0016) (w 0x2a00ac0210a9a 0x125469d401d8032 0xe45a340219692 0x7b41488ca08073)) (q (w 0x74435801d1512 0x20c5df86c080ab 0x128424d813b09d6 0x1264191407387b6) (w 0x20c13b83bb006a 0x8a01ac13b1842 0xdfa011c04d0072 0x115c23f86b10202)))))) (q (q (q (q (q (w 0x3740118bec8073 0x4ea011c1790042 0x8e01c802300c6 0x208c1ed8073006a) (w 0x2fb201ac179108a 0x9dc0218ca10732 0x2a2409d8c21068a 0x57c011403982f2)) (q (w 0xd42f78d210072 0x2c00e80550d36 0x205400f8a7e8047 0x298c24c865a803f) (w 0x2e4400f85ef1046 0x22144c386a50d82 0x8c26380c70cae 0x157c02a801d0d36))) (q (q (w 0x7600e8b0910d6 0x7600e81c90055 0x20dc00580190489 0x2134315400b803a) (w 0x16c10283b30116 0x2a2402b8545000e 0x7600580e90016 0x4e42cd82cf0bb9)) (q (w 0x68200fc0d31806 0x17bc3c280238c6e 0x12c453186cb0c86 0x308402c806502be) (w 0x1cbc02b8a890032 0x146c1e1886a8057 0x2c00e872f0056 0x642f780648057)))) (q (q (q (w 0x2c00e802b106e 0x1fc69d80508057 0x1430b81410682 0x74069872f0056) (w 0xe9400840058016 0x1bc034400b937e 0x164c4df83a500f2 0x26411c813a8023)) (q (w 0x5cc60a401d815a 0x14015ca89003a 0x142c9800a806b 0x32c213400b806a) (w 0xbdc0f480488073 0x9b402f80ab04b6 0x10340d1863a8087 0xbe429089251106))) (q (q (w 0x13fc1b383750d82 0x30c422f8c91067e 0x5d432680ff0082 0xe4082804302da) (w 0x324464682c5067e 0x131c0008515103a 0xd400580810b26 0xd45ce80050bf2)) (q (w 0x2b5a005c03510d6 0x794019803d042a 0x260de806b0012 0x1400581bd009d) (w 0x4424a801a806b 0xe8409d886a8023 0x5b40ba8173002e 0x140058009006a))))) (q (q (q (q (w 0x26fc0088026802f 0x2400b8ba08023 0xa2004c0050016 0x2e009812d0472) (w 0x5d40b980c30089 0x1d466b400b8016 0x4e09d8c210472 0x4c003809f15ad)) (q (w 0x24002800b01d2 0x1e401b80688013 0x26fc1d280870276 0x54435400b8b26) (w 0x2400e80158a36 0x26fc09d4017800a 0x6e0b9813f01b2 0x644358a891829))) (q (q (w 0x14004801702e6 0x2600980e8800b 0x2d7a009c2e50001 0x2b2448885a70df6) (w 0x9b417282c50d5e 0x46488515098e 0x189c0ac8d0d191a 0x21ac6018a89000a)) (q (w 0x9426340179512 0x1b6c321800d032e 0x83c5c885490a62 0xcb41af8b091a62) (w 0x2641d2805d0b0a 0x34c44fd803102fe 0xbc413680a1005a 0x5e413b850f0276)))) (q (q (q (w 0x1400b82f5019a 0x761d28066801b 0x9b4050800d014d 0x5c17882f705ea) (w 0x5e0668004801b 0xe7c60a802101b9 0xc32010c08b1512 0x305422d816f0406)) (q (w 0x5c544802d011e 0x340af8071001a 0x5e4d7807c801b 0x152406d863f0559) (w 0x9b454480891722 0x4441b18714804b 0x7400b850f004a 0x12c09d8c21019a))) (q (q (w 0x340448097000a 0x5bc60a40179512 0x2a2400b801d8382 0x3c0294017801a) (w 0x3e0de809d060e 0x300c054803f0b35 0x704007886a804b 0x18400b800d000a)) (q (w 0x6c005400d800a 0x32005c00d074a 0x2ec082400f8056 0x145416285490086) (w 0x32340008c91103a 0x3c0068593098e 0xf42c740178016 0x5cc0ba800503b6))))))) (q (q (q (q (q (w 0x2fc082401b801a 0x145416285490176 0x3234648881d0c9a 0x2c2c984c7000a) (w 0x3400b8175001e 0x661080008017 0xbc0198239144a 0x2c0de800d008e)) (q (w 0x7dc24a8002802f 0x5cc00d800380fa 0x6f400b801102ea 0x3fa00dc00d0016) (w 0x44001801b0612 0x5c0b6817502e6 0xe006800b037a 0xe001800f0029))) (q (q (w 0x1514001400b841a 0x190c011400d9512 0xcfc42186510db6 0x5ac5848b910bde) (w 0x334010806500ae 0x34ec03081c1000e 0x140a6808b0a1e 0x57c0058a890006)) (q (w 0x3a4001400b801a 0x24001400b8016 0x4b415f40098016 0x5cc0df872f1896) (w 0x2c001800902ea 0x762001c00500c2 0x212002c007182e 0x145408885d3058a)))) (q (q (q (w 0x1f3c5ce8d0d191a 0x33401d4009898e 0x2600180090017 0x14004800b1121) (w 0x64c140888d004a 0xc54480b704b6 0x24c43540058002 0x141788003060a)) (q (w 0x241d183d08013 0xc00280010326 0x16544810b0003 0x57c001809300e1) (w 0x14000801d0002 0xcbc2ab84048003 0x87c09b820b0192 0x15cc4ca859b1812))) (q (q (w 0xecc2ee82d7000e 0x1cbc0468c0300ae 0x3022002c0b7103e 0x1404d80c9026e) (w 0x440f8397016e 0x153405440018006 0x400c886a800b 0x2e6a004c0030126)) (q (w 0x96c1e8806317c6 0x2e001830d05da 0x207c604801f1a61 0x600180010012) (w 0x1411c80770171 0x1600080031512 0x2bc1a2821300d9 0x160008003000a))))) (q (q (q (w 0xc60180af03f9 0x26000817302ea 0x140ba81730189 0xa2002c0010006) (w 0x2aa006c239006e 0x166c4f3800d0026 0x40018093000a 0xc049817b1806)) (q (w 0xbd410981f4801b 0xc00680af068a 0x8e403b400d8002 0x164c17580a90892) (w 0x3e000800d02e6 0x3c05781ff0015 0x5b40ba81730012 0xc0028019001a))) (q (w 0x27c04a40058002 0x15c00380b30766 0x42c98005103e 0x13d0006) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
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
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h24 h32 h56 h59 h61 h93 h95 h109 h119 h123 h125
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u32 (R u24 Z1191 24) 32) 56)
  have u22 := (R u56 (R u32 (R u24 Z1197 24) 32) 56)
  have u20 := (R u56 (R u32 (R u24 Z1200 24) 32) 56)
  have u8 := (R u56 (R u32 (R u24 Z1202 24) 32) 56)
  have u29 := (R u93 Z1447 93)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2575636 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4092,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z906 82),Z2094,Z3214⟩,⟨(R Z298 u66 66),(R u93 Z1280 93),Z2261,Z3602⟩,⟨Z518,(R u93 Z1533 93),Z2481,Z3862⟩,⟨Z702,Z1850,Z2799,Z3969⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4112,(R u1 Z102 1),(R u1 Z102 1)⟩,Z960,(R u98 Z2158 98),(R u127 Z3251 127)⟩,⟨Z343,(R u82 Z1334 82),(R u61 Z2296 61),Z3680⟩,⟨Z546,(R u98 (R u65 Z1695 65) 98),(R u34 (R u18 Z2561 18) 34),(R Z3906 u8 8)⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1936 98),(R Z2962 u123 123),Z3994⟩⟩,⟨⟨⟨Z173,(R Z4130 u109 109),Z173,Z173⟩,(R u93 Z1057 93),Z2205,Z3337⟩,⟨(R Z403 u88 88),Z1394,Z2371,Z3758⟩,⟨Z565,Z1764,(R (R Z2642 u119 119) u123 123),Z3927⟩,⟨(R u32 Z780 32),Z1988,Z3017,(R Z4023 u23 23)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4155,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1176 u88 88) u95 95),Z2230,Z3491⟩,⟨(R u65 Z449 65),(R Z1445 u96 96),Z2446,Z3816⟩,⟨Z619,Z1796,(R u61 Z2705 61),Z3947⟩,⟨Z816,Z2039,(R Z3119 u123 123),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4098,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z912 82),Z2117,Z3218⟩,⟨Z328,(R u18 Z1297 18),Z2267,Z3617⟩,⟨Z524,Z1545,Z2485,Z3868⟩,⟨Z715,Z1877,(R u56 (R u24 Z2878 24) 56),Z3973⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4116,(R u65 Z116 65),(R u65 Z116 65)⟩,Z964,Z2166,(R u127 Z3296 127)⟩,⟨Z347,(R (R Z1364 u31 31) u59 59),Z2331,Z3688⟩,⟨Z551,(R u98 Z1731 98),(R u98 (R u82 Z2587 82) 98),(R Z3911 u8 8)⟩,⟨Z761,(R u98 Z1943 98),Z2990,Z4000⟩⟩,⟨⟨⟨Z184,Z4135,Z184,Z184⟩,(R u93 Z1064 93),Z2214,Z3432⟩,⟨(R u1 Z411 1),(R u32 Z1407 32),(R Z2377 u109 109),Z3763⟩,⟨Z593,Z1777,(R u56 Z2652 56),Z3931⟩,⟨(R u32 Z787 32),(R Z2005 u119 119),(R (R Z3094 u59 59) u64 64),(R Z4027 u23 23)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4160,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R (R Z1180 u88 88) u95 95) u119 119),Z2240,Z3498⟩,⟨Z459,(R u93 Z1481 93),(R (R Z2458 u47 47) u64 64),Z3828⟩,⟨Z645,(R u34 Z1810 34),Z2736,(R Z3951 u109 109)⟩,⟨(R Z827 u96 96),Z2046,Z3123,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4102,(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R Z938 u20 20) u23 23),(R u34 Z2134 34),Z3222⟩,⟨Z332,(R u82 Z1319 82),Z2271,Z3632⟩,⟨Z531,Z1659,Z2513,(R Z3895 u8 8)⟩,⟨Z719,Z1894,(R u61 Z2919 61),Z3978⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4121,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z999 82),(R (R Z2193 u47 47) u59 59),Z3321⟩,⟨Z352,Z1370,Z2339,Z3719⟩,⟨Z557,(R u98 Z1737 98),(R (R Z2616 u55 55) u59 59),(R Z3916 u8 8)⟩,⟨(R Z771 u95 95),(R u98 Z1950 98),Z2997,Z4012⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4140,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u82 Z1107 82),(R Z2220 u123 123),Z3451⟩,⟨(R u1 Z426 1),Z1428,(R u127 Z2414 127),Z3774⟩,⟨Z607,Z1781,Z2682,Z3935⟩,⟨(R u32 Z796 32),(R Z2010 u119 119),Z3109,(R Z4032 u23 23)⟩⟩,⟨⟨⟨Z275,Z4167,Z275,Z275⟩,(R u93 Z1262 93),Z2252,Z3559⟩,⟨Z497,(R (R (R u93 Z1497 93) u95 95) u125 125),Z2463,Z3832⟩,⟨(R u93 Z652 93),(R u98 Z1828 98),(R (R Z2750 u119 119) u125 125),Z3958⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z2060 u120 120),(R u63 (R u61 Z3135 61) 63),Z4081⟩⟩⟩,⟨⟨⟨⟨Z88,Z4107,Z88,Z88⟩,Z950,(R u98 Z2151 98),(R Z3226 u125 125)⟩,⟨Z336,(R u82 Z1328 82),(R u61 Z2284 61),Z3642⟩,⟨Z542,(R u34 (R u1 Z1669 1) 34),Z2539,(R (R Z3900 u8 8) u23 23)⟩,⟨Z723,(R u34 Z1910 34),Z2958,(R Z3982 u23 23)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4125 u109 109),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1012 82),Z2198,Z3327⟩,⟨Z392,(R (R Z1389 u95 95) u123 123),Z2367,Z3729⟩,⟨Z561,(R u98 (R Z1745 u66 66) 98),Z2624,Z3921⟩,⟨(R Z775 u95 95),(R (R Z1979 u47 47) u55 55),Z3004,(R Z4017 u23 23)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4148,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1120 82),Z2224,Z3465⟩,⟨(R u65 Z441 65),Z1440,(R u127 Z2427 127),Z3791⟩,⟨Z615,Z1791,(R Z2695 u120 120),Z3940⟩,⟨Z808,(R u56 Z2017 56),Z3113,Z4038⟩⟩,⟨⟨Z287,Z1271,Z2256,Z3575⟩,⟨(R Z510 u66 66),(R u32 Z1512 32),Z2470,Z3854⟩,⟨Z671,(R u98 Z1838 98),(R Z2778 u22 22),(R Z3963 u23 23)⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22),Z2076,Z3177,Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4093,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z907 82),Z2100,Z3215⟩,⟨Z300,Z1285,Z2262,Z3613⟩,⟨Z519,(R u93 Z1534 93),Z2482,Z3863⟩,⟨Z704,Z1852,(R Z2802 u120 120),Z3970⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4113,(R u1 Z103 1),(R u1 Z103 1)⟩,Z961,(R u98 Z2160 98),(R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127)⟩,⟨Z344,Z1341,(R Z2298 u47 47),Z3683⟩,⟨Z547,(R u34 Z1723 34),(R u98 (R u82 Z2577 82) 98),(R Z3907 u8 8)⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1937 98),(R Z2963 u125 125),Z3996⟩⟩,⟨⟨⟨Z174,(R Z4131 u109 109),Z174,Z174⟩,(R u93 Z1058 93),Z2207,Z3339⟩,⟨(R Z404 u88 88),(R u32 Z1400 32),Z2374,Z3760⟩,⟨Z571,Z1766,(R (R Z2645 u119 119) u123 123),Z3928⟩,⟨Z781,Z1995,Z3071,(R (R Z4024 u23 23) u109 109)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4156,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R (R Z1177 u88 88) u95 95) u119 119),Z2231,Z3493⟩,⟨(R u65 Z450 65),(R Z1446 u96 96),Z2448,Z3817⟩,⟨Z620,Z1798,(R u61 Z2708 61),Z3948⟩,⟨Z818,Z2041,(R Z3120 u123 123),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4099,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z914 82),(R u34 Z2119 34),Z3219⟩,⟨Z329,(R u18 Z1303 18),Z2268,Z3618⟩,⟨Z525,Z1546,Z2486,Z3869⟩,⟨Z716,Z1881,(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3974⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4117,(R u65 Z117 65),(R u65 Z117 65)⟩,Z966,Z2170,(R (R Z3316 u96 96) u120 120)⟩,⟨Z348,(R (R Z1366 u31 31) u59 59),Z2332,Z3701⟩,⟨Z554,(R u98 Z1732 98),Z2594,(R Z3912 u8 8)⟩,⟨Z763,(R u98 Z1944 98),Z2992,Z4005⟩⟩,⟨⟨⟨Z185,Z4136,Z185,Z185⟩,Z1065,(R Z2217 u123 123),Z3437⟩,⟨(R u1 Z414 1),(R u32 Z1413 32),(R Z2378 u109 109),Z3764⟩,⟨Z594,Z1778,(R u56 Z2653 56),Z3932⟩,⟨(R u32 Z789 32),(R Z2007 u119 119),(R (R Z3096 u59 59) u64 64),(R Z4028 u23 23)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4161,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1181 u95 95) u119 119),Z2242,Z3500⟩,⟨Z486,(R u93 Z1490 93),(R (R Z2459 u47 47) u64 64),Z3829⟩,⟨Z646,(R u34 Z1811 34),Z2745,Z3952⟩,⟨(R u18 (R u1 Z833 1) 18),Z2052,(R u63 (R u61 Z3125 61) 63),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4103,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z940 u20 20) u23 23),(R u34 Z2137 34),Z3223⟩,⟨Z333,(R u82 Z1322 82),Z2273,Z3635⟩,⟨Z533,(R u34 (R u1 Z1663 1) 34),Z2525,(R Z3896 u8 8)⟩,⟨Z720,(R Z1900 u109 109),Z2946,Z3979⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4122,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1000 82),(R (R Z2195 u47 47) u59 59),Z3323⟩,⟨Z383,Z1375,Z2342,Z3721⟩,⟨Z558,(R u98 Z1739 98),(R (R Z2619 u55 55) u59 59),(R Z3917 u8 8)⟩,⟨Z772,Z1958,Z2998,Z4014⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4143,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1108 82),(R Z2221 u123 123),Z3460⟩,⟨(R u65 Z434 65),Z1429,(R u127 Z2416 127),Z3784⟩,⟨Z612,Z1782,Z2683,Z3937⟩,⟨Z804,Z2011,Z3110,(R Z4033 u23 23)⟩⟩,⟨⟨Z276,Z1265,Z2253,Z3560⟩,⟨Z498,(R (R u93 Z1498 93) u125 125),Z2465,Z3842⟩,⟨(R u93 Z656 93),(R u98 Z1829 98),(R Z2751 u125 125),Z3959⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z2063 u120 120),(R u63 (R u61 Z3136 61) 63),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4108,(R u1 Z92 1),(R u1 Z92 1)⟩,Z951,(R u98 Z2152 98),(R Z3227 u125 125)⟩,⟨Z340,(R u82 Z1329 82),(R u61 Z2286 61),Z3647⟩,⟨Z543,(R u98 (R u65 Z1689 65) 98),(R u34 (R u18 Z2551 18) 34),(R Z3901 u8 8)⟩,⟨Z724,(R u34 Z1911 34),(R (R Z2959 u123 123) u125 125),Z3984⟩⟩,⟨⟨⟨Z139,(R Z4126 u109 109),Z139,Z139⟩,(R Z1021 u88 88),Z2200,Z3328⟩,⟨(R Z400 u88 88),(R (R Z1390 u95 95) u123 123),Z2368,Z3733⟩,⟨Z562,Z1746,Z2630,(R Z3922 u23 23)⟩,⟨(R Z776 u95 95),(R (R Z1982 u47 47) u55 55),Z3013,(R Z4020 u23 23)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4150,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1121 82),Z2226,Z3467⟩,⟨(R u65 Z443 65),(R Z1441 u96 96),(R u127 Z2428 127),Z3792⟩,⟨Z616,Z1792,(R Z2696 u120 120),Z3942⟩,⟨Z810,(R u56 Z2019 56),Z3114,Z4039⟩⟩,⟨⟨Z288,(R u93 Z1273 93),Z2257,Z3577⟩,⟨Z512,(R u32 Z1516 32),Z2475,Z3858⟩,⟨Z681,(R u98 Z1839 98),Z2787,Z3964⟩,⟨(R u82 Z901 82),Z2077,(R u61 Z3183 61),Z4086⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4094,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z909 82),Z2106,Z3216⟩,⟨Z315,(R u18 Z1290 18),Z2265,Z3614⟩,⟨Z521,(R u93 Z1535 93),Z2483,Z3864⟩,⟨Z706,Z1854,(R Z2805 u120 120),(R Z3971 u109 109)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4114 u109 109),(R u1 Z104 1),(R u1 Z104 1)⟩,Z962,(R u98 Z2161 98),(R u127 Z3291 127)⟩,⟨Z345,Z1349,Z2329,Z3684⟩,⟨Z548,(R u34 (R Z1729 u2 2) 34),(R u98 (R u82 Z2583 82) 98),(R (R Z3908 u8 8) u109 109)⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1938 98),(R (R Z2964 u123 123) u125 125),(R Z3997 u109 109)⟩⟩,⟨⟨⟨Z175,(R Z4132 u109 109),Z175,Z175⟩,Z1059,Z2209,Z3341⟩,⟨(R Z405 u88 88),(R u32 Z1401 32),Z2375,Z3761⟩,⟨Z588,Z1768,(R (R Z2646 u119 119) u123 123),Z3929⟩,⟨(R u32 Z783 32),Z1997,(R (R Z3092 u59 59) u64 64),(R Z4025 u23 23)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4157,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1178 u88 88) u119 119),Z2233,Z3495⟩,⟨(R u65 Z452 65),(R u93 Z1478 93),Z2453,Z3823⟩,⟨Z622,Z1799,Z2732,Z3949⟩,⟨Z821,Z2042,(R Z3121 u123 123),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4100,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 (R Z916 u66 66) 82),(R u34 Z2125 34),Z3220⟩,⟨Z330,(R u18 Z1306 18),Z2269,Z3619⟩,⟨Z529,(R Z1552 u96 96),Z2487,Z3872⟩,⟨Z717,Z1882,Z2912,Z3975⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4118,(R u65 Z118 65),(R u65 Z118 65)⟩,Z967,(R (R Z2191 u47 47) u59 59),Z3317⟩,⟨Z350,(R (R Z1367 u31 31) u59 59),Z2333,Z3706⟩,⟨Z555,(R u98 Z1735 98),Z2604,(R Z3913 u8 8)⟩,⟨Z765,(R u98 Z1948 98),Z2994,Z4007⟩⟩,⟨⟨⟨Z186,Z4138,Z186,Z186⟩,(R u93 Z1069 93),Z2218,Z3439⟩,⟨(R u1 Z421 1),Z1423,(R Z2379 u109 109),Z3765⟩,⟨Z597,Z1779,Z2655,Z3933⟩,⟨Z790,(R Z2008 u119 119),(R Z3097 u64 64),(R Z4029 u23 23)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4165,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1235,Z2249,Z3506⟩,⟨Z488,(R (R (R u93 Z1495 93) u95 95) u125 125),(R (R Z2460 u47 47) u64 64),Z3830⟩,⟨(R u93 Z647 93),(R u98 Z1826 98),(R (R Z2747 u119 119) u125 125),Z3954⟩,⟨(R u18 (R u1 Z838 1) 18),Z2055,(R u63 (R u61 Z3126 61) 63),Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4104 u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,Z948,(R u98 Z2145 98),(R Z3224 u125 125)⟩,⟨Z334,(R u82 Z1323 82),Z2275,Z3639⟩,⟨Z539,(R u34 (R u1 Z1666 1) 34),Z2537,(R Z3897 u8 8)⟩,⟨Z721,(R Z1903 u109 109),Z2947,Z3980⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4123,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1010 82),(R (R Z2196 u47 47) u59 59),Z3324⟩,⟨Z384,Z1381,Z2344,Z3722⟩,⟨Z559,(R u98 Z1740 98),(R (R Z2620 u55 55) u59 59),Z3918⟩,⟨(R Z773 u95 95),Z1959,Z3001,Z4015⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4144,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1109 82),(R Z2222 u123 123),Z3463⟩,⟨(R u65 Z437 65),Z1430,(R u127 Z2418 127),Z3787⟩,⟨Z613,Z1789,Z2693,Z3938⟩,⟨Z805,(R u56 Z2014 56),Z3111,Z4036⟩⟩,⟨⟨Z281,(R u93 Z1267 93),Z2254,Z3561⟩,⟨Z501,(R (R (R u93 Z1499 93) u95 95) u125 125),Z2466,Z3848⟩,⟨(R u93 Z658 93),(R u98 Z1836 98),(R (R Z2752 u119 119) u125 125),Z3960⟩,⟨(R u82 (R u65 Z864 65) 82),Z2064,(R u63 (R u61 Z3138 61) 63),(R Z4083 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4109,(R u1 Z99 1),(R u1 Z99 1)⟩,Z952,(R u98 Z2154 98),(R Z3228 u125 125)⟩,⟨Z341,(R u82 Z1331 82),(R u61 Z2293 61),Z3649⟩,⟨Z544,(R u98 (R u65 Z1692 65) 98),(R u34 (R u18 Z2557 18) 34),(R Z3904 u8 8)⟩,⟨Z735,(R u34 Z1922 34),(R (R Z2960 u123 123) u125 125),Z3991⟩⟩,⟨⟨⟨Z141,(R Z4127 u109 109),Z141,Z141⟩,(R u93 Z1051 93),Z2201,Z3333⟩,⟨Z401,(R (R Z1392 u95 95) u123 123),Z2369,Z3741⟩,⟨Z563,Z1752,Z2636,Z3923⟩,⟨Z777,(R (R Z1983 u47 47) u55 55),Z3015,(R Z4021 u23 23)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4152,(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1126 u88 88),Z2228,Z3488⟩,⟨(R u65 Z446 65),(R Z1442 u96 96),(R Z2430 u109 109),Z3810⟩,⟨Z617,Z1794,(R Z2699 u120 120),(R Z3943 u23 23)⟩,⟨Z812,(R u56 Z2025 56),Z3115,(R Z4040 u109 109)⟩⟩,⟨⟨Z293,(R u93 Z1274 93),Z2258,Z3578⟩,⟨Z513,(R (R Z1525 u22 22) u29 29),Z2477,Z3860⟩,⟨Z694,(R u98 Z1840 98),Z2788,Z3967⟩,⟨(R u82 Z902 82),Z2089,(R u61 Z3184 61),Z4090⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4097,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z910 82),(R Z2112 u109 109),Z3217⟩,⟨Z318,(R u18 Z1293 18),Z2266,Z3616⟩,⟨Z522,(R u93 Z1536 93),Z2484,Z3866⟩,⟨Z707,Z1867,(R u56 (R u24 Z2875 24) 56),Z3972⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4115,(R u65 Z115 65),(R u65 Z115 65)⟩,Z963,(R u98 Z2163 98),(R u127 Z3293 127)⟩,⟨Z346,(R (R Z1363 u31 31) u59 59),Z2330,Z3686⟩,⟨Z550,(R u98 Z1730 98),(R u98 (R u82 Z2586 82) 98),(R Z3909 u8 8)⟩,⟨Z754,(R u98 Z1942 98),Z2965,(R Z3998 u109 109)⟩⟩,⟨⟨⟨Z176,Z4134,Z176,Z176⟩,(R u93 Z1063 93),Z2211,Z3427⟩,⟨Z406,Z1404,(R Z2376 u109 109),Z3762⟩,⟨Z590,Z1769,Z2647,(R Z3930 u109 109)⟩,⟨Z784,Z1999,(R (R Z3093 u59 59) u64 64),(R Z4026 u23 23)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4159,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R (R Z1179 u88 88) u95 95) u119 119),Z2235,Z3496⟩,⟨Z455,(R u93 Z1479 93),(R (R Z2456 u47 47) u64 64),Z3826⟩,⟨(R Z643 u29 29),(R u34 Z1801 34),Z2733,Z3950⟩,⟨(R Z826 u96 96),Z2044,(R Z3122 u123 123),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4101,(R u65 Z29 65),(R u65 Z29 65)⟩,Z917,(R u34 Z2131 34),Z3221⟩,⟨Z331,(R u82 Z1316 82),Z2270,Z3620⟩,⟨Z530,(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2488,Z3881⟩,⟨Z718,Z1888,(R u61 Z2918 61),Z3976⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4119,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z998 82),(R Z2192 u47 47),Z3318⟩,⟨Z351,Z1369,Z2338,Z3716⟩,⟨Z556,(R u98 Z1736 98),(R (R Z2615 u55 55) u59 59),(R Z3915 u8 8)⟩,⟨Z768,(R u98 Z1949 98),Z2995,Z4008⟩⟩,⟨⟨⟨Z187,Z4139,Z187,Z187⟩,Z1072,(R Z2219 u123 123),Z3445⟩,⟨(R u1 Z423 1),Z1424,(R Z2380 u109 109),Z3773⟩,⟨Z599,Z1780,Z2681,Z3934⟩,⟨(R u32 Z793 32),(R Z2009 u119 119),Z3108,(R Z4031 u23 23)⟩⟩,⟨⟨⟨Z244,Z4166,Z244,Z244⟩,(R Z1260 u29 29),Z2250,Z3553⟩,⟨Z491,(R (R (R u93 Z1496 93) u95 95) u125 125),Z2462,Z3831⟩,⟨(R u93 Z650 93),(R u98 Z1827 98),(R (R Z2748 u119 119) u125 125),Z3956⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z2058 u120 120),(R u63 (R u61 Z3127 61) 63),Z4080⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4105,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z949,(R u98 Z2148 98),(R Z3225 u125 125)⟩,⟨Z335,(R u82 Z1325 82),(R u61 Z2282 61),Z3641⟩,⟨Z541,(R u34 (R u1 Z1668 1) 34),Z2538,(R Z3899 u8 8)⟩,⟨Z722,Z1905,Z2948,(R Z3981 u23 23)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4124 u109 109),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1011 82),Z2197,Z3325⟩,⟨Z386,(R Z1388 u95 95),Z2345,Z3724⟩,⟨Z560,(R u98 Z1742 98),Z2623,Z3919⟩,⟨(R Z774 u95 95),Z1971,Z3003,Z4016⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4147,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1119 82),Z2223,Z3464⟩,⟨(R u65 Z440 65),Z1436,(R u127 Z2425 127),Z3789⟩,⟨Z614,Z1790,(R Z2694 u120 120),Z3939⟩,⟨Z807,Z2016,Z3112,Z4037⟩⟩,⟨⟨Z282,(R u93 Z1268 93),Z2255,Z3572⟩,⟨(R Z509 u66 66),Z1500,Z2468,Z3849⟩,⟨(R Z666 u109 109),(R u98 Z1837 98),Z2753,Z3962⟩,⟨(R u82 (R u65 Z866 65) 82),Z2065,(R u61 (R Z3149 u29 29) 61),(R Z4084 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4111,(R u1 Z100 1),(R u1 Z100 1)⟩,Z953,(R u98 Z2157 98),Z3229⟩,⟨Z342,(R u82 Z1332 82),(R u61 Z2295 61),Z3661⟩,⟨Z545,(R u98 (R u65 Z1694 65) 98),(R u34 (R u18 Z2560 18) 34),(R Z3905 u8 8)⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1932 98),(R (R Z2961 u123 123) u125 125),Z3992⟩⟩,⟨⟨⟨Z172,(R Z4128 u109 109),Z172,Z172⟩,Z1053,Z2203,Z3335⟩,⟨(R Z402 u88 88),(R (R Z1393 u95 95) u123 123),Z2370,Z3756⟩,⟨Z564,Z1763,(R (R Z2641 u119 119) u123 123),Z3926⟩,⟨Z778,(R (R Z1984 u47 47) u55 55),Z3016,(R Z4022 u23 23)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4153,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1167,Z2229,Z3489⟩,⟨(R u65 Z447 65),(R Z1443 u96 96),Z2435,Z3813⟩,⟨Z618,Z1795,Z2700,Z3944⟩,⟨Z814,(R u56 Z2028 56),(R Z3118 u123 123),Z4041⟩⟩,⟨⟨(R Z296 u66 66),Z1277,Z2259,Z3579⟩,⟨Z517,(R u93 Z1532 93),Z2478,Z3861⟩,⟨Z701,(R u98 Z1841 98),Z2789,Z3968⟩,⟨(R u82 Z903 82),Z2093,(R u61 Z3187 61),Z4091⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
