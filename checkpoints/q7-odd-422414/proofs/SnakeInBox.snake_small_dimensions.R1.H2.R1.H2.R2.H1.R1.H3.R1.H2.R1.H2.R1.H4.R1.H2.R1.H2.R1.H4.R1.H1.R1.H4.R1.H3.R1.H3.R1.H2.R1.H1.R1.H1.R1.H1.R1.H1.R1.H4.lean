import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 126453501706256) (lf 90119) (lf 90119)) (lf 8486322021408760414342) (lf 15638077641) (lf 1990771)) (node (node (lf 96216999387271) (lf 13825064995) (lf 96216999387271) (lf 96216999387271)) (lf 32439150206995) (lf 6510223437) (lf 16980476092)) (node (node (lf 1253401) (lf 15704342595) (lf 1253401) (lf 1253401)) (lf 66524816023593) (lf 12765570287955625000986) (lf 3424567)) (node (lf 720663361889681550) (lf 7084401006900703232156) (lf 128108608643239) (lf 3309923))) (node (node (node (lf 4764917767) (lf 123155503644696) (lf 4764917767) (lf 4764917767)) (lf 15637881001) (lf 113813212455051) (lf 133605831098546)) (node (node (lf 7674566190327676371080) (lf 12215238710) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8929061900174174208146) (lf 12470404363979179180050) (lf 3187075)) (node (node (lf 50031738724379) (lf 133055537627226) (lf 50031738724379) (lf 50031738724379)) (lf 7084382990303170461848) (lf 68725987057749) (lf 3408193)) (node (lf 53330676293661) (lf 35738221944865) (lf 136904835915977) (lf 3408241))) (node (node (node (lf 1812062219) (lf 119857237147676) (lf 1812062219) (lf 1812062219)) (lf 4094009387) (lf 7315529805) (lf 139104664576213)) (node (node (lf 10403111059) (lf 113261912113206) (lf 10403111059) (lf 10403111059)) (lf 16443187381) (lf 7852433491) (lf 3211543)) (node (node (lf 120407194820747) (lf 136354877866086) (lf 120407194820747) (lf 120407194820747)) (lf 12685107355) (lf 53332555735073) (lf 3162443)) (node (lf 123708011454609) (lf 696393) (lf 130307900137643) (lf 3375481))) (node (node (node (lf 86321394720907) (lf 119857371365406) (lf 86321394720907) (lf 86321394720907)) (lf 792729753094504590) (lf 12322848423038629232654) (lf 13872528070709319761976)) (node (node (lf 30238650327059) (lf 128655343566906) (lf 30238650327059) (lf 30238650327059)) (lf 101717107859607) (lf 14094483606) (lf 3162407)) (node (lf 846764701413228684) (lf 35738221977629) (lf 133606435250403) (lf 3359067)) (node (lf 1417385) (lf 13490512007) (lf 139104127639757) (lf 3506559)))) (node (node (node (node (lf 1138823) (lf 138548129792016) (lf 1138823) (lf 1138823)) (lf 3825541159) (lf 1663051) (lf 63228563054643)) (node (node (lf 113810124955787) (lf 15033172003) (lf 113810124955787) (lf 113810124955787)) (lf 63225610002451) (lf 114912858316945) (lf 25636634718)) (node (node (lf 101715631349911) (lf 119860592590926) (lf 101715631349911) (lf 101715631349911)) (lf 94300641405253634983526424) (lf 14698561738) (lf 3211577)) (node (lf 35736342749213) (lf 1581231) (lf 1044962122311188646) (lf 3457383))) (node (node (node (lf 13355835527) (lf 133051108442136) (lf 13355835527) (lf 13355835527)) (lf 58827831861259) (lf 129207314800843) (lf 66528306159669)) (node (node (lf 7674638256168252833928) (lf 13825851470) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7852171315) (lf 14295916691) (lf 3285391)) (node (node (lf 50029859659787) (lf 126458870415456) (lf 50029859659787) (lf 50029859659787)) (lf 1531963) (lf 68725987057693) (lf 3522881)) (node (lf 53330676293649) (lf 11806492703664571285536) (lf 128108541313192) (lf 3506545))) (node (node (node (lf 5033385995) (lf 128653330300956) (lf 5033385995) (lf 5033385995)) (lf 7315267629) (lf 15906480331) (lf 139104933028021)) (node (node (lf 14161240211) (lf 126456051843126) (lf 14161240211) (lf 14161240211)) (lf 31339772796967) (lf 7852499029) (lf 3359007)) (node (node (lf 6862900449933387776138) (lf 138554169589866) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 12550758555) (lf 106390194929471084095471648) (lf 3359055)) (node (lf 352291) (lf 1745101) (lf 129758144315562) (lf 3539321))) (node (node (node (lf 918828891648401546) (lf 128653464518686) (lf 918828891648401546) (lf 918828891648401546)) (lf 3288702993) (lf 114363102478534) (lf 16712106168)) (node (node (lf 87421443301523) (lf 12885450816) (lf 87421443301523) (lf 87421443301523)) (lf 828762948696850582) (lf 66526963769417) (lf 3162411)) (node (lf 18144022454295) (lf 95507501207548606221221916) (lf 827491) (lf 3178845)) (node (lf 1368103) (lf 15503777927) (lf 138554371817676) (lf 86871082516496)))) (node (node (node (node (lf 1335435) (lf 10939990040) (lf 1335435) (lf 1335435)) (lf 7046897705) (lf 50033081278475) (lf 1666395090623021106)) (node (node (lf 113811198828687) (lf 15704342563) (lf 113811198828687) (lf 113811198828687)) (lf 92487031319405306755432466) (lf 123709085556881) (lf 8658067521)) (node (node (lf 828746454143238280) (lf 128656685744206) (lf 828746454143238280) (lf 828746454143238280)) (lf 101717107875993) (lf 120410617757850) (lf 3506491)) (node (lf 53328528793625) (lf 1532063) (lf 8121032807) (lf 3359083))) (node (node (node (lf 84122371432583) (lf 10469269532) (lf 84122371432583) (lf 84122371432583)) (lf 129205167038635) (lf 981897982156300426) (lf 68727597867061)) (node (node (lf 3422740499) (lf 15436464230) (lf 3422740499) (lf 3422740499)) (lf 7852236853) (lf 16309248211) (lf 3449251)) (node (node (lf 87421711769747) (lf 138553498501216) (lf 87421711769747) (lf 87421711769747)) (lf 32439015923739) (lf 6510338127) (lf 3227973)) (node (lf 123708011454623) (lf 12953526433) (lf 59930565173291) (lf 3424627))) (node (node (node (lf 13624254603) (lf 10603487262) (lf 13624254603) (lf 13624254603)) (lf 15906218155) (lf 15906480269) (lf 1135043461982617780)) (node (node (lf 117108525670547) (lf 138550679928886) (lf 117108525670547) (lf 117108525670547)) (lf 1396146674501828646) (lf 16443416725) (lf 3490079)) (node (lf 1286173) (lf 35738222026805) (lf 1843360) (lf 3539279)) (node (lf 1400995) (lf 56629748359175) (lf 8389501035) (lf 3391869))) (node (node (node (lf 17043571204103) (lf 1425443) (lf 17043571204103) (lf 17043571204103)) (lf 11215908654132547092496) (lf 113813011087502) (lf 68727329366109)) (node (node (lf 10268893319) (lf 12885729344) (lf 10268893319) (lf 10268893319)) (lf 35737953558569) (lf 12691792317210304249880) (lf 3326251)) (node (lf 10551960966121102983182) (lf 139101174472891) (lf 1892455) (lf 3375457)) (node (lf 10847144904496058220550) (lf 5973286983) (lf 7315726417) (lf 100065222246416)))) (node (node (node (node (lf 1543626759) (lf 105563317338136) (lf 1543626759) (lf 1543626759)) (lf 12416589993) (lf 99740291179273090748661770) (lf 134156727894226)) (node (node (lf 97316510998665) (lf 16643981347) (lf 97316510998665) (lf 97316510998665)) (lf 133603213631667) (lf 1008921229187940496) (lf 1056865)) (node (node (lf 17044376608787) (lf 123159932829786) (lf 17044376608787) (lf 17044376608787)) (lf 136901614280857) (lf 68725987057755) (lf 3277117)) (node (lf 35736342732825) (lf 864793395251757214) (lf 66527500754985) (lf 3244397))) (node (node (node (lf 110511187435657) (lf 102265050841116) (lf 110511187435657) (lf 110511187435657)) (lf 129205167022219) (lf 5436448843) (lf 112434676557187076642734132)) (node (node (lf 5570453523) (lf 16912859260) (lf 5570453523) (lf 5570453523)) (lf 12148170901) (lf 1089990970819895442) (lf 3383707)) (node (node (lf 102814874558603) (lf 16643981413) (lf 102814874558603) (lf 102814874558603)) (lf 1414163272302936090) (lf 6375989279) (lf 3162439)) (node (lf 123705863938193) (lf 614467) (lf 1630362445917470762) (lf 3277173))) (node (node (node (lf 11476885643) (lf 102265185058846) (lf 11476885643) (lf 11476885643)) (lf 15906218125) (lf 43435743043599) (lf 66527500640313)) (node (node (lf 1237015) (lf 119859250413626) (lf 1237015) (lf 1237015)) (lf 12416639155) (lf 14094483606) (lf 3227941)) (node (lf 103914386186389) (lf 68723570860085) (lf 63229100089443) (lf 3342675)) (node (lf 10773348927599370633250) (lf 13893181639) (lf 59930564993069) (lf 3383707))) (node (node (node (lf 9961593089371192508422) (lf 12482723875) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 864788446778294416) (lf 53331750412361) (lf 14020102025498287898684)) (node (node (lf 10671546503) (lf 136352327729216) (lf 10671546503) (lf 10671546503)) (lf 66524279136281) (lf 51133398278171) (lf 3309875)) (node (lf 10805829787) (lf 139101174472877) (lf 1612345848116297766) (lf 3490145)) (node (lf 127005875364007) (lf 7047159881) (lf 1657395038865129552) (lf 113259361976336))))) (node (node (node (node (node (lf 155655) (lf 128652524994576) (lf 155655) (lf 155655)) (lf 8486322024707295297670) (lf 14027399305) (lf 64329148555347)) (node (node (lf 113809185431687) (lf 13825761358) (lf 113809185431687) (lf 113809185431687)) (lf 63225878454323) (lf 6510223433) (lf 139104597409980)) (node (node (lf 48932092846103) (lf 16241279043) (lf 48932092846103) (lf 48932092846103)) (lf 66524816023577) (lf 12765570287955624935450) (lf 3473719)) (node (lf 1318945) (lf 9298023808194401697964) (lf 128108608413863) (lf 3342691))) (node (node (node (lf 4765048839) (lf 10201374744) (lf 4765048839) (lf 4765048839)) (lf 8560118009301034123400) (lf 129207314784459) (lf 2007157)) (node (node (lf 7674638247921714299016) (lf 12483674170) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1482805) (lf 12470512450370236071954) (lf 3195139)) (node (node (lf 32437673615379) (lf 136354072559706) (lf 32437673615379) (lf 32437673615379)) (lf 9150449853405433594024) (lf 53332555767837) (lf 3440961)) (node (lf 35736342700049) (lf 35737953509409) (lf 136904835915945) (lf 3441009))) (node (node (node (lf 2885804043) (lf 123155772080156) (lf 2885804043) (lf 2885804043)) (lf 7315234859) (lf 5436448781) (lf 139104664576181)) (node (node (lf 12013723795) (lf 119858981978166) (lf 12013723795) (lf 12013723795)) (lf 16443220149) (lf 6241853525) (lf 3277079)) (node (node (lf 120409073901723) (lf 138553901154406) (lf 120409073901723) (lf 120409073901723)) (lf 103916399648939) (lf 53332287299617) (lf 3195211)) (node (lf 7084274890716363292816) (lf 11953940565911115726914) (lf 129207851638955) (lf 3424633))) (node (node (node (lf 112709673787531) (lf 123155906297886) (lf 112709673787531) (lf 112709673787531)) (lf 1450033) (lf 114912858300615) (lf 136905641238713)) (node (node (lf 30238650327047) (lf 133053390143546) (lf 30238650327047) (lf 30238650327047)) (lf 12282388631) (lf 66526963769429) (lf 3211559)) (node (lf 846763051944411276) (lf 68723839311925) (lf 128658297348258) (lf 3391835)) (node (lf 1482921) (lf 15503843527) (lf 139104127639725) (lf 3539327)))) (node (node (node (node (lf 1204359) (lf 85772107743256) (lf 1204359) (lf 1204359)) (lf 7046766631) (lf 50033081294923) (lf 1666395641519816786)) (node (node (lf 113811198697611) (lf 15033720928) (lf 113811198697611) (lf 113811198697611)) (lf 63225878437907) (lf 123709085573321) (lf 8658067577)) (node (node (lf 101715094462601) (lf 123159127523406) (lf 101715094462601) (lf 101715094462601)) (lf 94300641436780481642561560) (lf 120410617757850) (lf 3359035)) (node (lf 53328528793629) (lf 1581215) (lf 127558852591782) (lf 3211625))) (node (node (node (lf 11208417415) (lf 136349643374616) (lf 11208417415) (lf 11208417415)) (lf 10994520700901422022666) (lf 120410416439435) (lf 68727329415253)) (node (node (lf 1204243) (lf 14631157850) (lf 1204243) (lf 1204243)) (lf 4094107701) (lf 133605361361107) (lf 3293443)) (node (node (lf 50031738740763) (lf 128657893703776) (lf 50031738740763) (lf 50031738740763)) (lf 33539064487979) (lf 105180088500219139439820828) (lf 3547567)) (node (lf 123705863954589) (lf 11806492703664302850080) (lf 136355079848104) (lf 3539313))) (node (node (node (lf 5033517067) (lf 133051376877596) (lf 5033517067) (lf 5033517067)) (lf 7315365933) (lf 13758980237) (lf 136905641074869)) (node (node (lf 14161436819) (lf 128655075131446) (lf 14161436819) (lf 14161436819)) (lf 31339772796951) (lf 7852433429) (lf 3408159)) (node (node (lf 8043618172539944263826) (lf 136355683172466) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 102816351084699) (lf 106390194929471083827036192) (lf 3408207)) (node (lf 417827) (lf 14228750536) (lf 1062978719843958954) (lf 3187075))) (node (node (node (lf 918828892453707914) (lf 133051511095326) (lf 918828892453707914) (lf 918828892453707914)) (lf 35737416572945) (lf 936862535504150670) (lf 136905574121656)) (node (node (lf 10268893331) (lf 113262583201856) (lf 10268893331) (lf 10268893331)) (lf 1515577) (lf 53332287234073) (lf 3195179)) (node (lf 18144022454287) (lf 95509714816837451367415836) (lf 860261) (lf 3244381)) (node (lf 56628540153895) (lf 1035941177416278150) (lf 138554371817644) (lf 9663963152)))) (node (node (node (node (lf 1335443) (lf 11678187544) (lf 1335443) (lf 1335443)) (lf 11879653543) (lf 58829174300683) (lf 134706483716307)) (node (node (lf 6420178585566483398790) (lf 15704809578) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 133602945179827) (lf 123709085524113) (lf 1056889)) (node (node (lf 828750302635278472) (lf 133054732320846) (lf 828750302635278472) (lf 828750302635278472)) (lf 136901614297257) (lf 120410617757850) (lf 3522875)) (node (lf 35736342749201) (lf 1499311) (lf 7047274569) (lf 3391851))) (node (node (node (lf 92918464454791) (lf 10940022812) (lf 92918464454791) (lf 92918464454791)) (lf 129204227498123) (lf 1053955576194228362) (lf 66528305913909)) (node (node (lf 5570224147) (lf 15704899690) (lf 5570224147) (lf 5570224147)) (lf 93091568025198314593337364) (lf 14698569875) (lf 3482023)) (node (node (lf 120407194837147) (lf 15435874405) (lf 120407194837147) (lf 120407194837147)) (lf 11584825526706189451290) (lf 6510338079) (lf 3260741)) (node (lf 88521223381137) (lf 106115557171361) (lf 59930564976683) (lf 3506547))) (node (node (node (lf 10403045515) (lf 10940039198) (lf 10403045515) (lf 10403045515)) (lf 12685025453) (lf 1062963875027697804) (lf 2039929)) (node (node (lf 99516339658901) (lf 105565599039546) (lf 99516339658901) (lf 99516339658901)) (lf 1396146674501828630) (lf 134154714497172) (lf 3522847)) (node (lf 85837127663781805736280084) (lf 35738222026797) (lf 15101198496) (lf 3162451)) (node (lf 1466531) (lf 56630151012359) (lf 7315742797) (lf 3416479))) (node (node (node (lf 43432789811215) (lf 1425571) (lf 43432789811215) (lf 43432789811215)) (lf 106114751783085) (lf 1712209) (lf 14020102025498824900700)) (node (node (lf 12282175639) (lf 126456722931776) (lf 12282175639) (lf 12282175639)) (lf 35737953558553) (lf 12691900403601361141784) (lf 3244337)) (node (lf 10551960966121102950414) (lf 139100906021045) (lf 57731273482311) (lf 3408225)) (node (lf 127005338443943) (lf 7047028807) (lf 7315726385) (lf 102264245534736)))) (node (node (node (node (lf 2617368583) (lf 10201096216) (lf 2617368583) (lf 2617368583)) (lf 11879653513) (lf 99740291233316286277107722) (lf 134156727894194)) (node (node (lf 114908697043081) (lf 16644333688) (lf 114908697043081) (lf 114908697043081)) (lf 133602945163411) (lf 1728595) (lf 1056833)) (node (node (lf 17044376608779) (lf 14630559834) (lf 17044376608779) (lf 17044376608779)) (lf 136902151184553) (lf 53332555816989) (lf 3326269)) (node (lf 53328528777241) (lf 1581121) (lf 8121032777) (lf 3309933))) (node (node (node (lf 900812294115631238) (lf 105563585773596) (lf 900812294115631238) (lf 900812294115631238)) (lf 6862972516324592599178) (lf 6241755211) (lf 139104933028083)) (node (node (lf 10134659219) (lf 102266795671606) (lf 10134659219) (lf 10134659219)) (lf 16443154611) (lf 1744981) (lf 3211535)) (node (node (lf 120407060603019) (lf 16912449637) (lf 120407060603019) (lf 120407060603019)) (lf 1414162721943142426) (lf 1843297) (lf 3211591)) (node (lf 123708011454621) (lf 680003) (lf 1630362445917274154) (lf 3309941))) (node (node (node (lf 13624369291) (lf 105563719991326) (lf 13624369291) (lf 13624369291)) (lf 11879702699) (lf 12322848423588720623686) (lf 13872528070710125199448)) (node (node (lf 17044108140563) (lf 123157785346106) (lf 17044108140563) (lf 17044108140563)) (lf 101717107957911) (lf 1720470) (lf 3260709)) (node (lf 103914386186381) (lf 33539064438813) (lf 106993846205060452603936802) (lf 3178841)) (node (lf 1384611) (lf 127007486189767) (lf 8389501005) (lf 3408255))) (node (node (node (lf 96216999387275) (lf 12483584058) (lf 96216999387275) (lf 96216999387275)) (lf 1466419) (lf 5436465225) (lf 16980541676)) (node (node (lf 12282224791) (lf 138551351017536) (lf 12282224791) (lf 12282224791)) (lf 35737953542169) (lf 51133398212635) (lf 3391797)) (node (lf 10805829783) (lf 139101174472861) (lf 1612345848116068390) (lf 3514795)) (node (lf 127005338427527) (lf 14027399367) (lf 1657395038865129520) (lf 119856431841296))))) (node (node (node (node (node (lf 286739) (lf 133050571571216) (lf 286739) (lf 286739)) (lf 1384489) (lf 15638012041) (lf 64329148555315)) (node (node (lf 113810124972175) (lf 14630469667) (lf 113810124972175) (lf 113810124972175)) (lf 32439284424723) (lf 6510223377) (lf 139104597409980)) (node (node (lf 88520954929301) (lf 16643981379) (lf 88520954929301) (lf 88520954929301)) (lf 66524279021593) (lf 12765570287405265141786) (lf 3506487)) (node (lf 18144022470681) (lf 1581243) (lf 127558852821190) (lf 3359079))) (node (node (node (lf 10134560903) (lf 126454038577176) (lf 10134560903) (lf 10134560903)) (lf 1400875) (lf 120410282221707) (lf 68727597867123)) (node (node (lf 7674638256168252850316) (lf 12886327360) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3825639475) (lf 14698586323) (lf 3227907)) (node (node (lf 50029859659795) (lf 138553095848026) (lf 50029859659795) (lf 50029859659795)) (lf 9150449853405433594008) (lf 68725987057741) (lf 3473729)) (node (lf 53328528744465) (lf 11806492703664571351088) (lf 136904835670185) (lf 3457393))) (node (node (node (lf 5033287691) (lf 10469810204) (lf 5033287691) (lf 5033287691)) (lf 4094042157) (lf 7315628109) (lf 134706483601589)) (node (node (lf 14161207443) (lf 123157516910646) (lf 14161207443) (lf 14161207443)) (lf 16443154581) (lf 7852466261) (lf 3244315)) (node (node (lf 120409073868947) (lf 133056611369066) (lf 120409073868947) (lf 120409073868947)) (lf 103916399648923) (lf 106390194929471084095537232) (lf 3244363)) (node (lf 1335331) (lf 1679561) (lf 129758144512202) (lf 3449251))) (node (node (node (lf 95118293082253) (lf 10604027934) (lf 95118293082253) (lf 95118293082253)) (lf 35737416605713) (lf 114912858300559) (lf 16712106216)) (node (node (lf 10256524826167014998022) (lf 136351925076026) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 100617327796375) (lf 53332287332377) (lf 3309863)) (node (lf 846764701413179532) (lf 68723839311917) (lf 133056343859362) (lf 3490139)) (node (lf 1482925) (lf 13893165191) (lf 130307900154029) (lf 83572547584016)))) (node (node (node (node (lf 1335431) (lf 86871619387416) (lf 1335431) (lf 1335431)) (lf 3825606697) (lf 58829174317131) (lf 1666395641519816754)) (node (node (lf 113810124955783) (lf 15435874339) (lf 113810124955783) (lf 113810124955783)) (lf 92484965266054652776169490) (lf 114912858284177) (lf 1056893)) (node (node (lf 720660063086346376) (lf 13825253454) (lf 720660063086346376) (lf 720660063086346376)) (lf 136901614297269) (lf 14698561690) (lf 3391803)) (node (lf 18144022437905) (lf 1532087) (lf 127008761233574) (lf 3309929))) (node (node (node (lf 13355901063) (lf 138548666662936) (lf 13355901063) (lf 13355901063)) (lf 10994736873683535806474) (lf 129206509461643) (lf 68727329415221)) (node (node (lf 1543675923) (lf 15033811040) (lf 1543675923) (lf 1543675923)) (lf 3825639445) (lf 120410819158163) (lf 3326211)) (node (node (lf 50031738707987) (lf 133055940280416) (lf 50031738707987) (lf 50031738707987)) (lf 33539064487963) (lf 105181121517887267174711324) (lf 3178821)) (node (lf 123705863954585) (lf 12953559217) (lf 1925227) (lf 3359091))) (node (node (node (lf 9597722763) (lf 136349911810076) (lf 9597722763) (lf 9597722763)) (lf 12684992683) (lf 15906513101) (lf 1117027414004367540)) (node (node (lf 46732801122323) (lf 133053121708086) (lf 46732801122323) (lf 46732801122323)) (lf 31339772698647) (lf 16443416787) (lf 3440927)) (node (node (lf 8043618172539944263818) (lf 138554706460786) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 846779546229620890) (lf 1843408) (lf 3457359)) (node (lf 811043) (lf 1630279) (lf 129207784521898) (lf 3219847))) (node (node (node (lf 1171471) (lf 136350046027806) (lf 1171471) (lf 1171471)) (lf 4362477609) (lf 114363102478478) (lf 16712007864)) (node (node (lf 87421443301511) (lf 119859653066816) (lf 87421443301511) (lf 87421443301511)) (lf 35737953558581) (lf 66526963769369) (lf 3244331)) (node (lf 17044242358287) (lf 95509714830349899516968988) (lf 893029) (lf 3342685)) (node (lf 56628540137479) (lf 1646665) (lf 130307833036972) (lf 10939924496)))) (node (node (node (node (lf 89070240874630) (lf 100065759117336) (lf 89070240874630) (lf 89070240874630)) (lf 12416524455) (lf 58829979607051) (lf 134706483716275)) (node (node (lf 44533509398543) (lf 16241279011) (lf 44533509398543) (lf 44533509398543)) (lf 133603213615283) (lf 1008921229322191048) (lf 8658034785)) (node (node (lf 828750302635262088) (lf 136353267253326) (lf 828750302635262088) (lf 828750302635262088)) (lf 136901614297241) (lf 53332555817045) (lf 3178813)) (node (lf 53328528793617) (lf 1499295) (lf 7047274537) (lf 3457387))) (node (node (node (lf 92919001325703) (lf 11678220316) (lf 92919001325703) (lf 92919001325703)) (lf 129205167055019) (lf 1053962173263995018) (lf 112434528969722038816768052)) (node (node (lf 3422773267) (lf 16241770610) (lf 3422773267) (lf 3422773267)) (lf 12416622771) (lf 16309182611) (lf 3514795)) (node (node (lf 102814874558611) (lf 15704342629) (lf 102814874558611) (lf 102814874558611)) (lf 1414163272303001642) (lf 6376087631) (lf 3293509)) (node (lf 106113677893785) (lf 869298094524989600) (lf 58830516477995) (lf 3539315))) (node (node (node (lf 11476787339) (lf 11678236702) (lf 11476787339) (lf 11476787339)) (lf 15906250925) (lf 1695823) (lf 66528306077785)) (node (node (lf 117108525703317) (lf 12482797626) (lf 117108525703317) (lf 117108525703317)) (lf 1396146674501730326) (lf 14161600663) (lf 3178789)) (node (lf 85837127663781805736280076) (lf 35738222026781) (lf 15101198496) (lf 3277139)) (node (lf 1859747) (lf 12027628456416746422278) (lf 7315742765) (lf 3473789))) (node (node (node (lf 43432789794827) (lf 12214255651) (lf 43432789794827) (lf 43432789794827)) (lf 97318524526737) (lf 53331750412365) (lf 14020102025498824900668)) (node (node (lf 10671546515) (lf 128655746220096) (lf 10671546515) (lf 10671546515)) (lf 66524816023607) (lf 1794139) (lf 3162419)) (node (lf 10551960965571011592206) (lf 139100906021037) (lf 57731273482279) (lf 3440993)) (node (lf 127005875314855) (lf 5973352521) (lf 7315529777) (lf 105562780467216)))) (node (node (node (node (lf 4764852231) (lf 113259898847256) (lf 4764852231) (lf 4764852231)) (lf 15637815465) (lf 120410416455883) (lf 134156727763122)) (node (node (lf 114910844559497) (lf 16912449571) (lf 114910844559497) (lf 114910844559497)) (lf 133603213598867) (lf 63228026200147) (lf 8657838145)) (node (node (lf 32437673631771) (lf 126458467762266) (lf 32437673631771) (lf 32437673631771)) (lf 136902151184537) (lf 68725718605909) (lf 3350935)) (node (lf 35736342732817) (lf 35738222010417) (lf 8121032745) (lf 3285391))) (node (node (node (lf 1138699) (lf 10469531676) (lf 1138699) (lf 1138699)) (lf 8633913990596238000266) (lf 7315497035) (lf 136905641320661)) (node (node (lf 10403094675) (lf 105565330604086) (lf 10403094675) (lf 10403094675)) (lf 12685090997) (lf 5973385299) (lf 3244303)) (node (node (lf 120409073885339) (lf 128658296356966) (lf 120409073885339) (lf 120409073885339)) (lf 12685107379) (lf 53332555800657) (lf 3293511)) (node (lf 123705863905425) (lf 811075) (lf 1630361895557480490) (lf 3342709))) (node (node (node (lf 13624500363) (lf 10603749406) (lf 13624500363) (lf 13624500363)) (lf 11745452199) (lf 12322848423588720623630) (lf 13872528070710125199416)) (node (node (lf 17044108140551) (lf 12483076154) (lf 17044108140551) (lf 17044108140551)) (lf 12416639143) (lf 14094483606) (lf 3309861)) (node (lf 720662262378037388) (lf 68723570860077) (lf 106994141352965631956762658) (lf 3211609)) (node (lf 1417379) (lf 113812943986823) (lf 8389500973) (lf 3441023))) (node (node (node (lf 113809185431691) (lf 12885426211) (lf 113809185431691) (lf 113809185431691)) (lf 32439284441139) (lf 6510223439) (lf 139104597409980)) (node (node (lf 12282159239) (lf 14630469699) (lf 12282159239) (lf 12282159239)) (lf 66524816023605) (lf 50033349713947) (lf 3359031)) (node (lf 10671579287) (lf 139100905971869) (lf 1612345298024710182) (lf 3539297)) (node (lf 127005875298439) (lf 15638012103) (lf 1657395038864932912) (lf 123154966773776))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 136349106503696) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3288670247) (lf 1044949476249747592) (lf 64329148424243)) (node (node (lf 113811198713999) (lf 14631067738) (lf 113811198713999) (lf 113811198713999)) (lf 63225878470707) (lf 123709085573325) (lf 1056863)) (node (node (lf 84122774184073) (lf 16912449603) (lf 84122774184073) (lf 84122774184073)) (lf 94298575369917379513745432) (lf 120410684874907) (lf 3522871)) (node (lf 18144022470673) (lf 1581239) (lf 127558852821158) (lf 3424615))) (node (node (node (lf 10134610055) (lf 128653061865496) (lf 10134610055) (lf 10134610055)) (lf 58827831877675) (lf 129206375243915) (lf 66528306159701)) (node (node (lf 7674638256168252850312) (lf 1425475) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4094074931) (lf 16309199059) (lf 3260675)) (node (node (lf 32437673615371) (lf 15033213024) (lf 32437673615371) (lf 32437673615371)) (lf 9150449853405433495704) (lf 53332555702301) (lf 3506497)) (node (lf 53330676293657) (lf 11806492703664571351072) (lf 136355080093896) (lf 3482023))) (node (node (node (lf 2885902347) (lf 126454307012636) (lf 2885902347) (lf 2885902347)) (lf 3288702989) (lf 14027432139) (lf 139104933028053)) (node (node (lf 12013756563) (lf 12214640694) (lf 12013756563) (lf 12013756563)) (lf 1499191) (lf 5973385237) (lf 3490077)) (node (node (lf 120409073868939) (lf 136355146301546) (lf 120409073868939) (lf 120409073868939)) (lf 12550824107) (lf 106390194929471084095537184) (lf 3342667)) (node (lf 319523) (lf 1745097) (lf 129758144512170) (lf 3473785))) (node (node (node (lf 112710479126669) (lf 126454441230366) (lf 112710479126669) (lf 112710479126669)) (lf 4362477613) (lf 113813078204559) (lf 136905574121656)) (node (node (lf 10256632912558071889926) (lf 138550948364346) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 12282290327) (lf 66526426865689) (lf 3326247)) (node (lf 1302559) (lf 68723839311901) (lf 133056612294818) (lf 3539291)) (node (lf 98967590600866) (lf 127007486173319) (lf 139104127393965) (lf 85771570872336)))) (node (node (node (node (lf 1204363) (lf 10200834072) (lf 1204363) (lf 1204363)) (lf 7046832169) (lf 58829979639883) (lf 1666395641519685682)) (node (node (lf 113811198697607) (lf 15436374118) (lf 113811198697607) (lf 113811198697607)) (lf 92487031301390908245950482) (lf 123709085573265) (lf 8658067553)) (node (node (lf 828750302635278484) (lf 126457662455886) (lf 828750302635278484) (lf 828750302635278484)) (lf 136902151184567) (lf 14698496154) (lf 3440955)) (node (lf 35736342749209) (lf 1532079) (lf 1908841) (lf 3342697))) (node (node (node (lf 13356032135) (lf 86871887822876) (lf 13356032135) (lf 13356032135)) (lf 129204361732267) (lf 129207314768011) (lf 68727597867093)) (node (node (lf 1812127763) (lf 1425509) (lf 1812127763) (lf 1812127763)) (lf 7852204085) (lf 133604958691475) (lf 3350935)) (node (node (lf 85232590957988797898440714) (lf 136354475212896) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 33539064422427) (lf 6510338139) (lf 3195205)) (node (lf 123705863954577) (lf 12953559201) (lf 59930565173323) (lf 3391859))) (node (node (node (lf 10403029131) (lf 138548935098396) (lf 10403029131) (lf 10403029131)) (lf 11611234445) (lf 14027432077) (lf 1135041812513849524)) (node (node (lf 86321931657363) (lf 136351656640566) (lf 86321931657363) (lf 86321931657363)) (lf 30239992635415) (lf 14295916693) (lf 3473695)) (node (node (lf 8043618172539877081226) (lf 138555109113976) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 1548349) (lf 15101198496) (lf 3490127)) (node (lf 1368227) (lf 56630151028807) (lf 1941613) (lf 3375485))) (node (node (node (lf 17043571204107) (lf 138549069316126) (lf 17043571204107) (lf 17043571204107)) (lf 4362477585) (lf 114363102445710) (lf 2072701)) (node (node (lf 10671562903) (lf 123158187999296) (lf 10671562903) (lf 10671562903)) (lf 66524279136309) (lf 66526426767385) (lf 3309867)) (node (lf 10551960966121102983190) (lf 106115557187741) (lf 958565) (lf 3318163)) (node (lf 10846928731713944436742) (lf 5436416071) (lf 138554371571884) (lf 11678122000)))) (node (node (node (node (lf 1105927) (lf 102264782405656) (lf 1105927) (lf 1105927)) (lf 15637749927) (lf 99739700883462732043010058) (lf 134706483585203)) (node (node (lf 79724190736521) (lf 16241680498) (lf 79724190736521) (lf 79724190736521)) (lf 133602810945683) (lf 941365585509941392) (lf 8658034753)) (node (node (lf 1269787) (lf 138552290541646) (lf 1269787) (lf 1269787)) (lf 136902151184565) (lf 53332555817037) (lf 3244349)) (node (lf 53330676293663) (lf 1433759) (lf 66527500755017) (lf 3178861))) (node (node (node (lf 92919001391241) (lf 100066027552796) (lf 92919001391241) (lf 92919001391241)) (lf 129204361715851) (lf 1679437) (lf 112434676543674628493180980)) (node (node (lf 5570256915) (lf 16644423800) (lf 5570256915) (lf 5570256915)) (lf 12685058227) (lf 133605361344659) (lf 3547567)) (node (node (lf 120407060603027) (lf 16241279077) (lf 120407060603027) (lf 120407060603027)) (lf 1414163272303001626) (lf 6376087583) (lf 3342661)) (node (lf 123705863938201) (lf 581699) (lf 1630362445917470794) (lf 3178869))) (node (node (node (lf 13624270987) (lf 100066161770526) (lf 13624270987) (lf 13624270987)) (lf 15906349229) (lf 44535523139599) (lf 66528305946681)) (node (node (lf 954862087519248530) (lf 113262180548666) (lf 954862087519248530) (lf 954862087519248530)) (lf 1396146124410372118) (lf 1720518) (lf 3195173)) (node (lf 103914654638235) (lf 68723839311931) (lf 1859683) (lf 3293523)) (node (lf 368681) (lf 12027736542807803314182) (lf 68726792478765) (lf 3359103))) (node (node (node (lf 43432789794823) (lf 12215148598) (lf 43432789794823) (lf 43432789794823)) (lf 97318524493969) (lf 5436465229) (lf 14020102025498824769596)) (node (node (lf 12282159251) (lf 133053792796736) (lf 12282159251) (lf 12282159251)) (lf 66524279136297) (lf 51133398278219) (lf 3277107)) (node (lf 88521357615255) (lf 139100906021021) (lf 1612345848116297798) (lf 3473761)) (node (lf 127004935774343) (lf 7047094345) (lf 7047094321) (lf 9664225296)))) (node (node (node (node (lf 2617434119) (lf 119856968712216) (lf 2617434119) (lf 2617434119)) (lf 12416524425) (lf 129206509478091) (lf 1099011914909499570)) (node (node (lf 6493974569610265067656) (lf 16912769148) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 6863008549520194945170) (lf 63228026183699) (lf 3162371)) (node (node (lf 50029859676187) (lf 128657491050586) (lf 50029859676187) (lf 50029859676187)) (lf 136901614182553) (lf 68725718605853) (lf 3375425)) (node (lf 53328528777233) (lf 35738222010401) (lf 108807751456828358694338600) (lf 3375473))) (node (node (node (lf 1006739467) (lf 113260167282716) (lf 1006739467) (lf 1006739467)) (lf 3288703019) (lf 6241787981) (lf 136905641320629)) (node (node (lf 12013707411) (lf 12214362166) (lf 12013707411) (lf 12013707411)) (lf 12416622741) (lf 6241820755) (lf 3326223)) (node (node (lf 120407194820755) (lf 133056342933606) (lf 120407194820755) (lf 120407194820755)) (lf 12685107371) (lf 53332555800609) (lf 3342663)) (node (lf 123708011454617) (lf 630857) (lf 130307900334283) (lf 3252619))) (node (node (node (lf 7453250302387237781643) (lf 113260301500446) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11745452175) (lf 12322848423588720590862) (lf 13872528070710125068344)) (node (node (lf 30238650343447) (lf 126456320278586) (lf 30238650343447) (lf 30238650343447)) (lf 12416639127) (lf 1622166) (lf 3326245)) (node (lf 846764701413228692) (lf 68723570860061) (lf 106994141370980030466244642) (lf 3342681)) (node (lf 1482915) (lf 15503794375) (lf 110016824868412175078228012) (lf 3473791))) (node (node (node (lf 87420906365063) (lf 12886237248) (lf 87420906365063) (lf 87420906365063)) (lf 63225610018867) (lf 5436465169) (lf 16980541628)) (node (node (lf 6715326495144419672198) (lf 15033172035) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 66524279119897) (lf 12765570287955625001034) (lf 3408183)) (node (lf 10671546511) (lf 139100905906333) (lf 128108608643271) (lf 3162467)) (node (lf 6715398561535624495238) (lf 13490512009) (lf 1657395038596497456) (lf 9664503824))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x177a4a8c4b109ad 0x9bc45249538ada 0x116a4abc7ef12ab 0x15e24acc47d0a62) (w 0x11b24adc1c7039a 0x135a4aec47107f6 0x255c2ff495f879a 0x258e3ec878492c3)) (q (w 0x1c7c364c7d90d91 0x24a42c8892e92cb 0x25a63ec871e92cf 0x5ba4b5c9650751) (w 0x14bc0cb896d8256 0x25be491886d11ca 0x21c4b8c48908d9 0x1ca635b872892e7))) (q (q (w 0x1b441d586b50e4d 0x25de3e287c292eb 0x9bc1d547238e46 0x25ee09588da92f3) (w 0x1dd24bec5610b09 0x152c3bac7c30f8a 0x65c299854a8f87 0x26062c8865a92ff)) (q (w 0x260e48e812b11bd 0x5cc4c2c6c90ee1 0x1ae43eb8688930f 0x262e3ec87d69313) (w 0x263e344898d8ee2 0x1f6438549918a96 0x265635987889327 0x262c3e049978afa)))) (q (q (q (w 0x14224ccc6891317 0x85c2d5499b8852 0x267e013846e933b 0xf941e584210029) (w 0x1f643cf49a187b2 0x122424683ca9347 0x269e35b86d2934b 0x1b644d4c7bf0f31)) (q (w 0x26a439849ab8bbe 0x1a222efc3c30bbe 0x1adc3f147e18fc2 0x2102369c6d30d12) (w 0x152a4d4c3a706aa 0x137a4d6c485034a 0x4ac0b849af81e2 0x25824d9c1971363))) (q (q (w 0x14cc43049618b22 0x14dc43149b58a5e 0x1ff24dac9b51232 0x17fa4dbc1970326) (w 0xeac2a589b98cb2 0x26ee38f87710f3e 0x26f60e9829d0029 0xb4237ac7cb0de9)) (q (w 0xd5c1d249bf85ea 0x270e16086509383 0x1a2c31883590ce9 0x271e1fd84de938b) (w 0x268e2fc89a30f09 0x27260c880df02e5 0x19f24e5c2b5053d 0x1c7a4e6c24d04a2))))) (q (q (q (q (w 0x6dc47749cf9326 0xdbc47349d1836a 0xddc469436f91f6 0x1dca1b7c36f06f6) (w 0x21524e9c7d10fa6 0x1de24eac38b0712 0x1c9e39389d78ef6 0x1f7c4ecc7a70e99)) (q (w 0x1d3e3bd874e93b7 0x1522358c6b10e01 0x1f4c3904701930a 0x277e1d489dd8fa2) (w 0x278609b813b0029 0x1dc44f1c7d90ec1 0x279e35a871093cb 0x1b2c386c7d30e19))) (q (q (w 0x279e4f3876493d3 0x278643d89e111b1 0x4e4443c8870029 0x4e64f0813d026a) (w 0x524f0c9e30f9d 0x21fc00a489f913e 0x27b6445801493d7 0x1cda43dc87b0029)) (q (w 0x27be36f83c30d5e 0x1a224f8c3e308d1 0x10ac47549f38fba 0x27de20e850e93eb) (w 0x52e0a6800f0295 0x23ac0a6c4870795 0x4fc0a0801493f3 0x1bf63ec86fc93f7)))) (q (q (q (w 0x9ec19b49fd8e3e 0xb5435a870493ff 0x1ac436647058da2 0x21de43b80148d9b) (w 0x1b42500c7d30fa1 0xbd449746b58d6a 0x1b5a368c8c511de 0x280e0ec87090f9a)) (q (w 0x1b6c14886a90ded 0x281639683c28d53 0x1abe0ec86af0dbd 0xab61e182ad0e6e) (w 0x143236fc42b0a1d 0x18ec3344a07818a 0x282e26a84709413 0x762506c4b309b5))) (q (q (w 0x1c3437f49ab9356 0x284631d861a941f 0x1d22509c5610b8d 0x28563b887498fb2) (w 0x11ba50bc7d30ec5 0x18ec3324a1987b2 0x1a4c34d88f89437 0x287e4ec86ce943b)) (q (w 0x1a644974a2188be 0xbac3344a238d26 0x11a402b8092944b 0x14e442a4a2788de) (w 0x10ac2844a299152 0xd5c1aa884e9457 0xea44b487d6945b 0x28be1b389698d12)))))) (q (q (q (q (q (w 0x28c646f8355108d 0x28ce425835511c5 0x28d641a83671171 0x28de43685371245) (w 0x245251cc5910af5 0x5ca51dc86d0a72 0x21cc00a497592ea 0x220e4418014947b)) (q (w 0x28fe494853310cd 0x21ac520c55910d1 0x29162ac892a9487 0x291e5218533125a) (w 0x222e445853310a5 0x211a524c4a909b5 0x292e46f8867023a 0x1e92526c6d302e5))) (q (q (w 0x17242b34a4f8d66 0x95c2e44a5180b6 0x11342f74a53849a 0xf1c1e4849894ab) (w 0x1e463ec879094af 0xc9619381e30649 0x1c3c193c7c50f61 0x1eb63ec87ac8e1f)) (q (w 0xe9a3d8c3e508dd 0x1eb43cf49dd93ba 0x296e25283ca94b3 0x29763d787d30dfd) (w 0x297e07c80f50029 0xcda530c47308dd 0x1a7a531c3a7139e 0x1c36a8a658f96)))) (q (q (q (w 0x189c32f4a6783b2 0x29ae312886c94d3 0xb4a3d7c7d30f5d 0x21ba536c60d14ba) (w 0x1a7c0034a6b94d6 0x28043d0469f8d42 0x29be016846e8d43 0x20aa538c6250c1d)) (q (w 0x2292539c2f305ea 0x1c4a53ac8a105ea 0x7542b246b78d6e 0x16402d85cc8acb) (w 0x29de2ba82d08e27 0x183a53cc42908e1 0x15c2e64a7b94ba 0xbd41d54a7d80aa))) (q (q (w 0x2a062c8866094ff 0x217a359c6b30e49 0x218a541c5310a66 0x2a0e541890b0a72) (w 0x19ea542c9b50852 0xd545314a878c46 0x1acc3d24a638d0e 0x19fa544c3ab0d67)) (q (w 0x2a363118a8b869e 0x2082531c28714c5 0x216a547c80d0a66 0x14cc42b4a9185ea) (w 0xa1c3084a93918a 0x222e4458014952b 0x2a5e30585cf150d 0x2a66456853310a9))))) (q (q (q (q (w 0x143254dc6230cfd 0x14cc4344a9d828a 0x1e9c3ca4a9f9256 0x1a04161867a8f2b) (w 0x2a8e14383369543 0xcd23c9c7d30f25 0x1f2c3a94aa58d6e 0x1d02553c72d0ea7)) (q (w 0x105c39687418f96 0x24451e44178786 0x10a4289408d811a 0x25e634389789553) (w 0x19e2555c6470cfd 0xbe447c4aad8ba2 0x2ac61cb88a4955f 0x137a559c3d909bd))) (q (q (w 0x144a55ac54d08c6 0x17442fe4ab78962 0x2aee3e287869573 0x27e255ec3e308e1) (w 0x11b24fcc8eb0916 0xf641e54abf80a6 0x2b0e1af883a9583 0x14e4562cab110b5)) (q (w 0x2b2606084da958f 0x11ba565c4b309ad 0x1532566c8eb13f2 0x27d44764acf8802) (w 0x9e24fac52f0a62 0xf942704ad183ca 0x111c1fd83ca95a7 0x137a56ac54d09be)))) (q (q (q (w 0x21fc25284b31342 0x268656388eb09b6 0x2b1e47685371589 0xb0432749a19342) (w 0x136a160c6650cda 0x129426d4ad78192 0x14dc29c88ed13f2 0x2b662a68ab110b6)) (q (w 0x216c1f289fb0a1d 0x23b44d0887f0a66 0x23bc29888eb0a5e 0x282a4d0cad909be) (w 0x21fc52f89f50112 0x14c4475853310b6 0x50428989a111de 0x14cc42d8a5f13ea))) (q (q (w 0x27d64d0887f11de 0x27ee479855911e9 0x3044f5802d09ad 0x2b6e23184d695b3) (w 0x2b764d08ad90a19 0x2b74286805b0a11 0x23ac4fc846a95bb 0x504029885b0a72)) (q (w 0x2a5c2db49f980b6 0x2b7e0bd8550952f 0x10ac475853910b6 0x13544fa89f90a1e) (w 0x27e656e84a51342 0x216c01385391599 0x12944fc8a5f13d6 0x27d456e84d5018a))))))) (q (q (q (q (q (q (w 0x199243fc9a110fe 0x27d62c789a18c46 0xbac4fcc58f0cd9 0x19a411085a8959b) (w 0x21fc5634add8cca 0x2b1e0ff858690ff 0x29520a6c48b0299 0x2b862e285cd04a2)) (q (w 0x19e2408c8110029 0x17f2571c6b90f9e 0x1cb235cc6b90f3e 0x1cb61e1800714ca) (w 0x299613e828514cd 0x7620edc1db0029 0xd3c34049ef93de 0x2b9e35b833695cb))) (q (q (w 0x2ba645082f31025 0x1a1c2e8851f0cf1 0x22a429888ac95d7 0x2bbe242854a95db) (w 0x136a3d4c77b0f51 0x108c2874af18962 0x2bd6255850c95e7 0x19a257bc42908d1)) (q (w 0xeaa57cc6650442 0x22e257dc2d313fa 0x1aa40ec4afd8cfe 0x2bfe19f867c8d53) (w 0x112412b85bf0bd9 0x2c0633f867b0c32 0x197a581c7d30d95 0x18944c5c6891316)))) (q (q (q (w 0x2c1e4c78546960b 0x13fc584ca170fb5 0x1a3c28c8b0b8d12 0x10443964b0d8a5e) (w 0xfec2c54b0f8816 0x158430c4b118802 0x2c564f483389627 0x10ca58bc2570cf5)) (q (w 0x2c66286850900b6 0x19ec15e825703cd 0xe9a58dc66915f2 0x125a58ec69106ce) (w 0xf1c2a685510372 0xcc43084b1f8792 0x2b8c3b04b218b7a 0x134a591c4ff0ec3))) (q (q (w 0x28542a24b2589aa 0x16da50ac47d08ba 0x2c0c3b14b278ba2 0x2c0e3ef86888ec7) (w 0x2cae3c48b298f4e 0x2cb6207811f0a05 0x5ba597c9850a95 0x1f0c3304b31823a)) (q (w 0x10c23e1c59109da 0x1382599c3cb094a 0x14642814b3587c6 0x2afe02d8abe966f) (w 0x1d94305877b0f65 0x2ce64ab83aa8f67 0x107c59dc5e10b89 0x1de63d48778967b))))) (q (q (q (q (w 0x7642ca826d0bf5 0xf0c39a876f0dba 0x19e426282b106ca 0x1ea63cf87cf0ce6) (w 0x2cfe2c984830bf1 0x16aa5a0c4b11155 0x1b341694b438c7a 0x2cbc0b74b4582de)) (q (w 0x2d1e23e85f8965f 0x204a5a4c4790a95 0x1b4c4b64b4b8322 0x2d3e3ed8688969b) (w 0x22e45a8c3771069 0x2bf45a9c5190a36 0x14645834afd8a32 0x1f443e987da96ab))) (q (q (w 0x19cc5abc6890fb7 0x190445c851916b3 0x1cdc1e14b5b8c46 0x2d7608788128e6f) (w 0x161a5afc7cf0ce9 0x7845a18585005e 0x158430c86410bde 0x1b4c0b74b618792)) (q (w 0x1644595857696c7 0x2d9607988129657 0x2d6a5b3c63d15b9 0x15325adc5cf0a5e) (w 0x1e7c2fc8b6988e6 0x155c2bb87850fb2 0x17bc2c882510b9a 0x135c1e68b5b115a)))) (q (q (q (w 0x22c41e485cf0c82 0x2d6e4ea88a48f0b 0x2dae14f82b909a5 0x15425b6c4730a91) (w 0x2cac4584b6f837e 0x2dce42a853716e3 0x16444d1c9a30aed 0x2dcc044846d08e6)) (q (w 0x135c06183cd002a 0x186430e855709b6 0x21cc5b388b70f0a 0x1e1645588b10b9e) (w 0x22945b9c3571145 0x2dd642a89d50722 0x1e925bbc3851145 0x2ca62fc87a59652))) (q (q (w 0x2de62bb858f0cc9 0x2dee2c8847d1345 0x228c3eb835715c5 0x27541c88689114a) (w 0x1f6c33c4ae390aa 0x8e44de47db8d12 0x2dfe28f883496fb 0x1e145c0c3eb09ad)) (q (w 0xa7c007823a8f0b 0x2e1635b87e29707 0x15da5c3c6890676 0x1f3c3c386730caa) (w 0x1f5c3ee87d90f8a 0x1e1628487849713 0xfac061842d0029 0x26025c5c4d709b6)))))) (q (q (q (q (q (w 0x2e3e4588b8d9332 0x18825c8c39110a9 0x1e142df88731716 0x1c1e39587068f0b) (w 0x1cae34482d30fc6 0x2e4e26b802d09b5 0x2e56236802908d1 0x1f5a5cbc98f0a89)) (q (w 0x1ae634489570d72 0x2b7445b4b99870a 0x2e265c486889737 0x11c23c2cb930f09) (w 0x2b4c1f28b9d804e 0x1f8c0958ae6973f 0xa7c1ca868910aa 0xd3c19e82b71146))) (q (q (w 0x2b9e13d88730cfe 0x15125d0c35f066d 0x8ea3bcc5f90ef2 0x9442f7434b8696) (w 0x161c17281fe9747 0x17ba5a1c5611686 0x136c5a18ba583c2 0x18844398b610792)) (q (w 0x1e142b086190c82 0x18642b08adc8f0b 0x1e1434988b70c7a 0x2d0e5c98b808f0b) (w 0x18645b0c62316b1 0x21525c0c8b90d1a 0x22da5d3c7ef010a 0x11a41e68add1656)))) (q (q (q (w 0x2dea595c8b10d1a 0x22a456e88b712be 0x2cae458868d1656 0x6542a4898502e1) (w 0x21543f7812b090a 0x1b400a808900fa 0x14bc439846d172a 0x185459549859146)) (q (w 0x2292595c5570a5e 0x18725bdc197070e 0x173c5c08b2b16c2 0x14bc346844d0892) (w 0xf2c2f088b90a32 0x15344564b2b8f0a 0x1e141e5844d1656 0x2e06226854c9657))) (q (q (w 0x1641a54ba98796 0x2eae28488aa8697 0x1e141e584491656 0x7d45be8b829657) (w 0x168c2c28587005e 0x173415d81e70ca2 0x2cac2b086190c42 0xf2c22485e10bca)) (q (w 0x2d823c2c8730f0a 0x2cae2e78add0d32 0x65c28089e50a91 0x228c42a88a50256) (w 0x14bc1c68395070e 0x2e0e0cb885496c3 0x178445c85191655 0x133456e4b2b8a5e))))) (q (q (q (q (w 0x1e145958bad8796 0x12145c487789657 0x1f42e687ef0aae 0x12d44c280150472) (w 0x11a42368b95079a 0x1a6429785cf10e6 0x178445c8519089a 0x1de63c288b10b22)) (q (w 0x1de4454847d1651 0x164434c852f0b9e 0x22b459588b1116e 0x2cae25383ca8ef3) (w 0x2caa3bcc7850ef2 0x2d043bc87850892 0x129c5d447798f0a 0x2ebe0de88129713))) (q (q (w 0x1e145958b810ef1 0x2ec62c885768ef3 0x19b25d9c2d90cd1 0x2ed62d18587042a) (w 0x186c33483471395 0x2d845da81e70c7e 0x27c4454847d10e6 0x112422685e50b9a)) (q (w 0xf2c2f281e6976f 0x186a5dcc4cd0c7e 0x7d42c342d985b2 0x2c6c33f4bbb8b46) (w 0xd2c2874b1b8c76 0xf2c22485e50b9a 0x22b21a5c5610956 0x1cc41e14bbd9712)))) (q (q (q (w 0x15845da8bb88e63 0x2efe43987850ef2 0x158424d8bb70795 0x2c6c45c85190ef2) (w 0x129c3c280cb10e6 0x1de42b08bbf0c36 0x2ede3c28bbd0f0a 0x1642c381f70029)) (q (w 0x2ee42e6850f0b46 0xd2c1e5861b0892 0x2edc45584ab096e 0x1de42b0878510e6) (w 0x2ede23e8b968697 0x146429789f11152 0x60c0874bb99172 0x16143b984d50a92))) (q (q (w 0x78c3e885ab0fa6 0x270c32882c50ce6 0x1a8433947d18c46 0xfa40ff46a18bf2) (w 0x79c2c285870526 0xd1c14f49c38b56 0x270c0f1887316c2 0x22a423e87d10c36)) (q (w 0x13b425a89f11026 0x173445c85191772 0x11242f0844d0bca 0x126c2e788730796) (w 0x22dc3bc85610f0a 0x1e14253852f0696 0x16144ce858c8697 0x1f462c785f88ef3)))))))) (q (q (q (q (q (q (q (w 0xd2e3c2834b1681 0xd2c4568b890f09 0x1e1634688b88697 0xd2c34988b71636) (w 0x6fc409434b90e6 0x26764508a7505f2 0xcec4e1c12b16e9 0x107c5a14b1b866a)) (q (w 0x19ea5b0c34b0b8a 0x14645cb4b898c76 0x11b42398b891172 0x107c2e4852f00aa) (w 0x17c44d086729773 0x11a41e685770b1e 0x1f3c3c3854508e6 0x1f743ec87c50ee2))) (q (q (w 0x22c428c86890fae 0x273411d4bbd8a5e 0x2ef445c863b15fe 0x107c2e488731772) (w 0x2ee6526885495ff 0x11b43f7806d010a 0x2ef623984850a86 0x3ac5a5cb4b10a9)) (q (w 0x2efe439801514be 0x2f060ca81a916b5 0x26142448bc38fde 0x15245df800f0472) (w 0x1f5c3ec8771177a 0x107c29785190d12 0x18ec56e47d781b2 0x2bfc26d87d71172)))) (q (q (q (w 0xd2c20f85c9173e 0xf2c5a18b610aae 0x261621185088faf 0x1f5e1e587d71156) (w 0x2d0c57fc14d0a99 0x13723ebc7d7115a 0x2e2445c4b61879a 0x28d44524bbd8d1a)) (q (w 0x2f162a881ab0362 0x1f5a5e3c62315b9 0x140a3ebc34b177a 0x257c2bb4bc98256) (w 0x1a243ee87c50f0e 0xf2c20f85c50aae 0x1a4c3c3c52f0696 0x1f1645688b70b22))) (q (q (w 0x8ec30e81e50ca1 0x16400a8145018e 0x17243e288ab0a1a 0xd2c439841f173e) (w 0xf0a0a2c66f0796 0x5145a147358e6a 0x136a0a2c7d71162 0x1f16439885514be)) (q (w 0x2eac3eec5370d11 0x1e243d387df0f8a 0x155c1e680550aee 0x17142e4846908da) (w 0x1644349841f090e 0x155c30c47899162 0x194252fc6230f8b 0x2f2e30c86210576))))) (q (q (q (q (w 0x2d0a4ccc9990cc1 0xf2c1a581450f12 0x15420a2c7d7116e 0x1e1c45647898362) (w 0x22dc2c886931686 0x8ea3c3c8b10fae 0x114c236833f009a 0x107c24385c914a6)) (q (w 0xc0c0cc83a6867f 0x1a0419f8b428faf 0xf2c1a588730f0e 0xea20a2c1451172) (w 0x514455433f8d66 0x177a0a2c3cb130a 0x1dd432d47878492 0x2f3653a83a68eeb))) (q (q (w 0x2f3e0c881a716b5 0x2e9e0cb81a9174d 0x13b426d80eb1025 0x47c5a888a297a3) (w 0x2a9c1e14b518256 0x228c1c688a0954f 0x2f561d488a497a7 0x8941a38b1b1145)) (q (w 0x28941d34b1b84f6 0x2f5e4ea8b75114a 0x5125ecc77b0ec9 0x2e444514bdb96ce) (w 0x2e165c2868897bb 0x2f7e5c98b8b0b89 0x2f864588b8d116d 0xd2c439861517bd)))) (q (q (q (w 0x135c1e68b708c2b 0x18842ab8bdb116e 0x5f428646158c2a 0x14ec2978a991156) (w 0x142429b88aa82fb 0x153456f846310aa 0x135c5a1817d115a 0x2f720bec61509b6)) (q (w 0x134a30ac11f0242 0x2e1419b4bdd81aa 0x2f7e33d88b8970b 0x542e4823916d5) (w 0x2e4c06182e31716 0x5141a5887309b6 0x10c20bec17d0c3a 0x2dae2e385c500ba))) (q (q (w 0x229453a830316c9 0x2e2e320867a96cb 0x2f7a5f1c68b1172 0x10242e24be58a32) (w 0x26342a44be78aae 0x5f23eec5190fba 0x5145ed88b717c6 0x2c2428041458696)) (q (w 0x2e4c00a417d8d12 0x10c4286898d818e 0x16ac5634b0980ba 0x5411d829b03c2) (w 0x1de458483e7137a 0x188430c83c90c7a 0x93411d4ac780ba 0x21cc56343438686)))))) (q (q (q (q (q (w 0x2c26223854c958f 0x15842e28ac70796 0x2b1e1a581451426 0x1884439898d15e9) (w 0x26361e4805d0862 0x1d9433b89c3166d 0x1c443ec877b0f9e 0xd1c58d88a30e16)) (q (w 0x135a385c5190a5e 0x1c2c455476587c6 0x190445c898d0852 0x186431086231426) (w 0xd2c2b085c50812 0x1f6656388ad028a 0x22ac340870b1171 0x22b43ec83cb0846))) (q (q (w 0x102430c8623158e 0x18842e2805d0686 0xd2c0a28a130ac2 0x1a043c2470b90e6) (w 0x21cc310805d0686 0x158450985c50e16 0x1a220a2c34b028a 0x1cc0b8434393b6)) (q (w 0x1d341e6845e8e17 0x1f7c06c87a709be 0x1d360398689149a 0x1e9e0398a2102e1) (w 0x2ef43ecc693116d 0x60c5e688b68fbf 0x15443328b75072a 0x21ce4ea88a510aa)))) (q (q (q (w 0x2636239848f12c1 0xa822b1c1d50ac5 0x73c0ff42a183a6 0x80e0e7820283ff) (w 0x8ea2b3c1d50acd 0x74411e423b83a2 0x8060e78200847b 0x272a14fc1d3053d)) (q (w 0xe6c4ab49c383a6 0x226044808c9397 0x2602046c1c90459 0x15bc31b422d8d26) (w 0x25fe34e897e8c6f 0x106a1ebc3b707ad 0xee420c441b8772 0x167e2b5859e8833))) (q (q (w 0x18d231cc56f0c71 0x72c14846358ade 0xa3e0e5828e8523 0x7ba146c1cb0519) (w 0xeec25041ef838e 0x128e1dd84a28943 0x7c2115c1c90455 0xedc1ea41f1838e)) (q (w 0x15760e6855c87ab 0x157a2adc1cd0ab5 0x14cc4e4455f839a 0x27260758a489303) (w 0x2cda4b6c53712d9 0x1a644d649db8a5e 0x288634c8aee935b 0x28524d9c5331365))))) (q (q (q (q (w 0x7545284a158d32 0x29461dc8b0e9493 0x2cba563c52f16a9 0x14e43d34aef8a66) (w 0x28be3488a2e8f4f 0x1f0a3eec5330fb9 0x1a5c4dd47c38d2a 0x1ea634887a89377)) (q (w 0x1a355c6ab000d 0x1a8c00346ad8d5a 0x1a9635280068d47 0x762003c6a7000d) (w 0x1b5c0ec46a78daa 0x1b5e36c81d88dab 0x76236cc6db03b1 0x1bec15941d98dba))) (q (q (w 0x1b6e39783c28567 0x1a221e1c7330785 0x1f4c15946898fc6 0x1b1e3bd86c68567) (w 0x1ce236ec7cb0efd 0x1f2c37046fb8f96 0x1ba63e586e88dc3 0x1d0a375c7cd0dd5)) (q (w 0x1f34351472f8f9a 0x1b563e686d48d47 0x1a9236dc7cd0db5 0x1efc36b46a58f7e) (w 0x1cc63df87308daf 0x1b62003c79d000d 0x1e741e146d98f3a 0x1cce3b7873c8787)))) (q (q (q (w 0x1aaa39cc76f0ead 0x1dbc39a46ab8ede 0x1afe38e86be8e6b 0x1bc2373c71d0dcd) (w 0x1c7438d46f18e3a 0x1ab638e86ac8e37 0x520e7c1cf0029 0x75400a41df83be)) (q (w 0x7160e2801483ab 0x520e8c1d10029 0x77400a41d383a6 0x1c76429801483bb) (w 0x5239ec88f0029 0x20cc00a4743912e 0x1dbe44d80148eaf 0x523bdc8930029))) (q (q (w 0x340f340158fda 0x4600881e6801b 0x1572009c01303cd 0xef42ad41e7877a) (w 0x15761de855e8ab7 0x156a0f3c56903cd 0x15a42ae455b8ad2 0x157e34889c08abb)) (q (w 0x25823bfc5311429 0x164524479d8d26 0x1f2e3478ac68f7f 0x5123e6c68f0fb9) (w 0x2c242e247d39656 0x1ca443947dd8c26 0x2b742d3874d0d12 0x11cc24881830fde))))))) (q (q (q (q (q (q (w 0x22a22d3c54d0aa2 0x169c3f1c54d090e 0x1f4c1a5867b1172 0x1f4c1a587dc8b4f) (w 0x11b22d3c5a7028a 0x2154243841f0112 0x169c29a85371152 0x1f7c3e98145096a)) (q (w 0x51425888ab0696 0x7f41a389c28b4f 0xf9c3bc858d0cd2 0x133421881d10c36) (w 0x1741e584ab095e 0x17140a28a131612 0x7f62d3834b0ac2 0x17e42e785d117bd))) (q (q (w 0x169e0fe88b30b22 0x270a3e9c1211741 0x158c30c47dd85b6 0x3ec4ce47ed83fa) (w 0x25dc29b865d10aa 0x17e43cf87a31312 0x11cc26d85910ba2 0x22dc2a685510d16)) (q (w 0x188c320863d1172 0x22ac1e588b10fda 0x19723f6c1fd1166 0x17ec33a8833873a) (w 0x26245278a010f82 0x20d2429cb03169e 0x1fb2439c51f0376 0x74a3f6c3cb094e)))) (q (q (q (w 0x142458c842b1726 0x12ac57a8621018e 0x7f42b183cb0fda 0x4400681d28fdb) (w 0x153423985a6911f 0x1f8a2d3cb03149e 0xe9a2d3c5a70a6a 0x169c3f6489386aa)) (q (w 0x20d22d3c8b11156 0x169c45b48978242 0x1a4c5cd45a795ba 0xfd44f745a78b4e) (w 0x258618183aa9137 0x27062cb859913dd 0x2d0a50acb771149 0x29263f6854d090e))) (q (q (w 0x2752563c9890e3d 0x26243cf879d0e9a 0x121c3f788a90a6a 0x22dc2a684730922) (w 0x15440c188ab1162 0x1e942fe479d8fda 0x141419785ba8f4b 0x1f3c50b87930cea)) (q (w 0x2e644518989169e 0x22a42e88535081e 0x15342398491090e 0x1fb43ce863b1172) (w 0x188c0fe88b31156 0x1e762d38a490936 0x29263ec863b0f09 0x1e7237cc6ab0df1))))) (q (q (q (q (w 0x28f22d3c5a71492 0xd5c19b479d8842 0x2bd658485089493 0xcda587c4250a1d) (w 0x2cae1aa8b1b823a 0x169c57ac4b115e9 0x11343ef45a78fda 0x1c1c16947ed8a9a)) (q (w 0x186c2668620965f 0x22e434588b6966f 0x5c25aac6410c7a 0x5c442a4b77943e) (w 0x2e6e02b84349733 0x3fa5d0c46f08d2 0x2e4c08282e315be 0x134c05f855109b6))) (q (q (w 0x1e4c59341058c3a 0x135c1e6845b0e96 0x19042a688b908e6 0x2c64455840f020a) (w 0x7f41e588b308aa 0xe1414f41058aae 0x17442fe8955070e 0x2624573879f1172)) (q (w 0x123c15c80bf0fde 0x18742a684d308e6 0x22a41e581fd1166 0x1e5458142b9820a) (w 0x22e2573c8b3164e 0x14242048ae71602 0x155c0fe82b91156 0x19cc43989548573)))) (q (q (q (w 0x2eac3cf87cf0bfa 0x2b9c4c4840910e7 0x11cc24787ef0ba2 0x19042a685511172) (w 0x41445482b90c46 0x7f41e588b30aae 0xf341a1845a820b 0x2c64455840f09ae)) (q (w 0x22cc2a684731152 0x262443942b983fa 0x1de43f785d108c6 0x22e423982b9091e) (w 0x190431e854d0aa2 0x22cc08286190c46 0x4160fe85a70796 0x19fc15cc2570bd9))) (q (q (w 0x412439c67b0687 0x22aa082c3cb094e 0x22a429a84a71632 0x2ef625387649757) (w 0x169c0fe81051756 0x255c2fe41058796 0x2f361b286ae9757 0x2f6e4ab8a350751)) (q (w 0x48433c89e10a05 0x1de24f0c35f0a3e 0xd5c19f4be3879a 0x2fa61f38a3c867f) (w 0x1f125f5c51f1659 0x293c2fe47c58936 0x1fbc4ab87d508fe 0x1e245e281af0cf2)))))) (q (q (q (q (q (w 0x6ac5bf85510cde 0x6ec4aa47d58aa2 0x1e7c5f585fd106a 0x11743a58749142e) (w 0x17443ea885500e6 0x153423984910fde 0x2cb23eac40f0aa2 0x20d451a851f0ec2)) (q (w 0x1f5408247618cde 0x2cd23eac1fd1166 0x2b1c1d54b358936 0x4143ea87e296ff) (w 0x1f8e0dc85528fab 0x1d8642a87611149 0x22a25b9c38d16e5 0x2f16204840f13e2))) (q (q (w 0x28f25f5c6ad0eb1 0x2fb60088013001a 0x11725f7c49b0c39 0x2d440398b7796ee) (w 0x22944ab896897e3 0x60c5f888550f12 0x103c1a787ef0aa2 0x113424386811152)) (q (w 0x7f445984730922 0x1f5608287d51172 0x2dde039847f16ed 0x15325f8c3af0d01) (w 0x89c4f747d58faa 0x22cc2e887da97e7 0x2fd61b886808fb7 0x14223d2c5d10f49)))) (q (q (q (w 0x22ac2238bf78962 0x1a023eac1050faa 0xfa451e4bf98892 0x1f563ea854c97f7) (w 0x45c5fec49b0a19 0x3006223850897ff 0x22407a84b509c1 0x215424383e308de)) (q (w 0x22ac29a85371152 0x3e41f484e09807 0x1074514813f147a 0x12c42868509084a) (w 0x169c08287d51806 0x21cc2f487de820b 0x4141e58b5503fa 0x1e9a082c1050fda))) (q (q (w 0xf3422d41fd830e 0x1f565ab86768b4f 0x1f7e26d80d916c5 0x2fb23f6c729074d) (w 0xe9a18bc3170636 0xbe432e4ac7958e 0x1f4c303850096ab 0x1c3450b8c038cee)) (q (w 0xd7c4c48b4f0f9e 0x7043b04c058242 0x181c33b4761835e 0x30262e786a0980f) (w 0x19fa605c5cf0b89 0x136c1a78a35099a 0x2d8c38f80d9074e 0x204c08f89890606))))) (q (q (q (q (w 0x7040de8855114a 0x2c7c24b8835035e 0x15440c1854d0796 0x37c1438b44981b) (w 0x204c450899d1146 0x6fc4ea8387070a 0x277c33b499d8306 0x2d16312851f06ce)) (q (w 0x136c3ef8adf10a9 0x303e0b788548fbf 0x133433f834f12d1 0x255c5a288b90fbe) (w 0x60c30a899d114a 0x18562a6848f0aa2 0x255c409830316fd 0x20d40dd81b7114a))) (q (q (w 0x60c606848f0c2a 0x22dc1e5854d0aa2 0x173230ac105116a 0x26762e287df9746) (w 0x135c3b284630aca 0x2d941818b5c968b 0x1de25aec8a505d6 0x36426f4ba387c6)) (q (w 0x167412289ee981b 0x17f433a89c50b36 0x30463cf87cf0bf2 0x1e32609c6230c15) (w 0x1cd43cd4c158e6a 0xe3406f88a08f37 0x306602b8a3c982f 0x136c5c980c11479)))) (q (q (q (w 0x1424286805b1837 0xf2c60fc4a5183b 0x2afc5ca8a3c9843 0x30844554c238a0e) (w 0x1b4c38546158c2a 0x255c1818a88984b 0x6bc40988a5131a 0x15340c181ad0362)) (q (w 0x22a429b88550aa2 0x2b7c26f498d8a6a 0x22a44c688b107c6 0x22ac29b88550a6a) (w 0x22dc1e58615183e 0x26361bd815e8c2b 0x176c4f74a89906a 0x4fc51e4adf8bba))) (q (q (w 0x17442fc4c278282 0x2d8c60b88a29853 0x301608f851f180a 0x204a60bc6b70fa5) (w 0x6f441a8855180a 0x60c24b8b1f035e 0x153408288b50aa2 0x1f4a615c8ab0796)) (q (w 0xe9c143871f1326 0x229445188a115d2 0xe441ca8b75106a 0x59c0d581ad0362) (w 0xaf45f647d38306 0x19ec33f85e3185b 0x30be3238af90cd2 0x18546178c2b1171))))))))) (q (q (q (q (q (q (q (q (w 0x17443b04c2b8796 0x15344548497163e 0x21ca3b0c5510796 0x30ce45c8c318c8e) (w 0x22cc1e586150ec2 0x20d23b0c8ab1856 0x6fc0dd8813180a 0x30163e988550306)) (q (w 0x255c1d58acd0bfd 0x1c7c3cf8c05114a 0x11cc602c1831312 0x30bc45a848f1172) (w 0x301445a4c2b8a9a 0x22ac2a6848f08e6 0x18543b081050aa2 0x15440828c2b1866))) (q (q (w 0xf2c30a87611156 0x301608b850e8ec3 0x307c3b04c2b8812 0x191c33d47618796) (w 0x30de2048508986b 0x136a4cec4291339 0x188c3344c398936 0x4846014c3b85d6)) (q (w 0x1acc2ff4c038a3e 0x307c4554c3d8756 0x30fe1e588a90a6a 0x1f4e61787d31171) (w 0x30cc1b389df15d5 0x20d40c187d31166 0x6c44ab88a50356 0x1544455853710aa)))) (q (q (q (w 0x30fc610854d091e 0x22d41e586150ec2 0x18945ef4615820a 0x258440947618c46) (w 0x6ec0db88a512ae 0xb0c32647d38306 0x1f4e0dc87d292c3 0x1a023d9c7b309fd)) (q (w 0xae24b0c67b12c2 0x19045f2867f0696 0x22d45cb82b98796 0x1cec1eb49df88fa) (w 0x11742cd801d0db6 0x25dc3a7865b12b2 0x145423e89f30fc2 0x15c421b88a7115e))) (q (q (w 0x22ac20788b7171e 0xf5c1e084a295d7 0x2dc356873f0eb2 0x13fc281801d0082) (w 0x1dc43a489e312b2 0x103c57585450efe 0x277c23e8871114e 0x22dc5c785711156)) (q (w 0x1de42138bfa8783 0x5142b084b50b8a 0x2e3c1e088b30696 0x22ac4ef88b5116e) (w 0x1b422e43c19152 0x98c4e5840f014a 0xdec2fe88b3114a 0x173c22885e1089a))))) (q (q (q (q (w 0x146c5f2867f106a 0x1d3c4eb879f0a8a 0x114623e87e11312 0xf343bfc49b09ad) (w 0x1142575c95909fe 0x22a44ef83c10c46 0x8ec2e343c19156 0x20d43098b5306fe)) (q (w 0x114628d8be50d02 0x17124efcaa70945 0x2f942288613084e 0xf061e088b888a3) (w 0x2c2a553cb530d01 0x741eb4b0b881e 0x11f422e895916a7 0xd3c11f8338972f))) (q (q (w 0x2bf433f81d91146 0x21c445786230c52 0x2bf427b860a95fb 0x2e5c20784fb0ab6) (w 0x1b6c39a873b0f02 0x17f42c8859d0b36 0x145c45388af0bf2 0x1a2435b847d0a2a)) (q (w 0x1f843a789f3064e 0x2d7257ec9890f3e 0x1a04268898b06f6 0x173c5f289610ec2) (w 0x20d445b860115fa 0x2f7e45488ad0a36 0xe5445182871141 0x22b45ef8bb697f7)))) (q (q (q (w 0x22b41e088b91152 0xe9c45243c19156 0xd3c1bd8b5d17bf 0x2f944b0868109a2) (w 0x2d7628d8835116e 0x2d7457ec5cf15f9 0x22dc30086890e52 0x1ab439f4b5d8a7e)) (q (w 0x127c0238c33803a 0x140c4ac845d172e 0x285c2078b0b0b76 0x1f843a78b4f0f26) (w 0x1046194c3f88fa 0x256422e8b97093e 0x30ce23e84ff0a06 0x5d2620c0ef09b5))) (q (q (w 0x215403b845f0042 0x127c27e8a511882 0x1e042ad860b0936 0x30fc619840b0e6a) (w 0x22bc2fc86550b22 0x138c2748871114e 0x1a244d384ed1026 0x2d3c50b89f3064e)) (q (w 0x26243cf87e10e9e 0xdec3404c3f88fa 0x62c0cb8835114a 0x45c03681809887) (w 0x126c1e6850108be 0x21540778c4109be 0x30fc2e78c459886 0x13b4409847d0a92)))))) (q (q (q (q (q (w 0x275c3a78b4f142e 0x150c6224c478fc2 0x311e62388a8988b 0x1842624cb510d01) (w 0x2d746234c4b8aae 0x2d7645b88ab1152 0x1524620816b10a9 0x275c24d850308ba)) (q (w 0x1f845858a170e9e 0x22cc0b5c40f169e 0x11f427688130696 0x275c6228548988f) (w 0x2d3c3f08a170e9e 0x171420484fe988b 0x5142b0849b189b 0x11f46238c44989f))) (q (q (w 0x22a427688131156 0x22e45ae88b5116e 0x25642b985f898a3 0x1d3c3cf85b7172e) (w 0x2d3c3f089890f26 0xd2c459840f172f 0x512629c4e90b9e 0xae645a82b908a2)) (q (w 0x17541d382fd03b1 0x103c3448b970e52 0x229410282b91166 0xd3c1bd837f17da) (w 0x314c5f286810c86 0x14f429f88b510e2 0x1b6c39d851b106a 0x229c45785170e6a)))) (q (q (q (w 0x2f7215cc4e909c6 0x3142228c641094e 0x22b41e08b5d0572 0x22e445588a9116e) (w 0xf0624d84e08573 0x2d4a5aecb210a09 0x1b6c22e845b0e76 0x204a5cbc4e90a7a)) (q (w 0x69c1d34be5834e 0x22d43128b5898a3 0x197262ac5cf0696 0x315e2ce85ff041a) (w 0x183432e85910ab5 0x315c0ec82a70556 0x17742ed87350f02 0x13a427186730cee))) (q (q (w 0xc9c4bb8a01149e 0x27cc5a78b03176e 0xb4a62cc47d0c4a 0x76405780b505de) (w 0xf4c10381ef14a2 0x17fc5b885790bba 0x1e042c8855d0bf2 0x1b6c39a88b10dc6)) (q (w 0x138c2058c4f0a02 0x2aec50b8a4f09d2 0x2c0c5db8b0d0e0e 0x11f434489f3169e) (w 0x22d40a2849b18aa 0x229c438851918b2 0x2be45b88b3115e 0x3164627c5d10ce5))))) (q (q (q (q (w 0x2d3c50085190c4a 0x14ec22a82b898b7 0x21c445b8c5b09ea 0x26ea62ec8af114e) (w 0x6d40d988a512ae 0x146c27688351026 0x317e0c185490a96 0x156c1ef877f0c15)) (q (w 0x17fc2c886551162 0x1e643c089530492 0x229c45787310e6a 0x102c575479987da) (w 0x22dc271847d0f32 0xc9c5ec874f02d6 0x229c4388c5b13e6 0x262462f8c5d115e))) (q (q (w 0x204c23e87e113ae 0x293c5db8c3f09da 0x2582205c8b71606 0x31741e3860115fa) (w 0x26243f089d718be 0x316c45c840b08fa 0x22bc4538871116e 0x1e6610381d88817)) (q (w 0x137c26b80c50971 0x30fe1e383df15fb 0x316e01580f303fd 0x158462ec3df0b09) (w 0x163c2c888b118c3 0x5ac52788b30bf2 0x137a631c47d1606 0x318c6234c6581e6)))) (q (q (q (w 0x311e27688130b9e 0x140433e8b5110a9 0x137c24d861301de 0x15845b883cd09ae) (w 0x2d3c50b88b90aae 0x2dac23e816b1166 0x317c45982b9078a 0x1f844c4816b13ae)) (q (w 0x204c27a853b08aa 0x22d4623847d09da 0x137a623c8b70816 0xbbc32e4c6787be) (w 0x81c0f781d90c62 0x16441e985790bfe 0x21c445788b116e2 0x293c4f989771576))) (q (q (w 0x15845b54c699606 0x1b8c3c0855d18d2 0x17742ed86db0e6a 0x2bc1e28c630b9e) (w 0x229c457816b1166 0x138c27484f508aa 0x13b4409840b116a 0x2be623847d116e)) (q (w 0x22ca0b5c3c516d5 0x3bc26f4c47881e 0x11745a9845a98c7 0x31a61f489ae96a7) (w 0xeaa057c0af176d 0x25f44594b6596ca 0x22c45cb83df081e 0x293c2fc858f0b22))))))) (q (q (q (q (q (q (w 0x314c3f08b030e9e 0x13a436d873b0a7a 0x145428b88a7115e 0x15842e24c538b9e) (w 0xcd4096828e98d7 0xbd40ec823f0672 0x1adc1d383a905fa 0x2fb410286890e52)) (q (w 0xdec1be88a3114a 0x1a04553834f06fe 0x146c41a887118a6 0x22d429f85191172) (w 0xf0c37b87350816 0x229c45788b709d2 0xa3e05785150a2e 0x103c4598c610695))) (q (q (w 0x166c36d873b16a6 0x22bc2e785f90b1e 0x2562629c8b1114e 0x2dac20483c517c6) (w 0x311c22a85610b8a 0x22dc4588c5316a6 0x1b6c39d847d09ea 0x18da5f1c8a7115e)) (q (w 0x8b4623c661055e 0xf0c3dc8be30b22 0x293c62f82b907da 0x26244bb874f13ae) (w 0x11f44f987e11606 0x22dc22a88a7115e 0x145428b84f50a76 0x102c45a80af0a32)))) (q (q (q (w 0x129c30c40af851e 0x311c32d428f8c82 0xf0e1bd83b48573 0x186a205c3df0b15) (w 0x10ec22d4be38c86 0x643564c47887e 0x314e22f845b008a 0x317e0c581a116b5)) (q (w 0x143a630c1330a1d 0x512636c13b085e 0x2dd2637c3cb0956 0x31451e4c71832e) (w 0x17f4122867498e7 0x183415281d90bba 0x166c39a87810ab6 0x18945828c570cb6))) (q (q (w 0x28044f98977064e 0x31d65818a4f169e 0xe8c155824506d1 0x189458286751822) (w 0xe8c1e188a49823 0x11141e1c5fd04c6 0x31e61be8bec98ef 0x1dae398876b0a59)) (q (w 0x128263dc49b0c31 0x31f6306860b0172 0x1424286842f1835 0x12cc09d8a3c98ff) (w 0x306a640c5090a1e 0x320e284850d084a 0x117c22d80450835 0x321e22580a0990b))))) (q (q (q (q (w 0x17f260ec4b11839 0x1cc42e887171822 0x152c116859b18ea 0x22d4312865b08fa) (w 0x14a42928521183a 0x22dc43888a7115e 0x25dc4c480af1156 0x275c5a78a0113e6)) (q (w 0x8b65818a4f0fc2 0x317c41a8c770ed5 0x262c32d82eb0b36 0x27cc4bb88a7115e) (w 0x60c45c8b03149e 0x1c5e3f089d70a96 0x7642c8873316a5 0xdec21d88a504ce))) (q (q (w 0x166c62f88350ed6 0x173c2fc85fd0b3a 0x188c31487610cfe 0x21c445388af0e2e) (w 0x22e45818a4f0e9e 0x1f844eb847d0a96 0xbac2e783c28e2f 0x148c5348961106a)) (q (w 0x152c0c187170976 0x25dc45b860108fa 0x293c3f089d713e6 0x2bc11688b91606) (w 0x22ac60e88b4845b 0x3e40788b4a8787 0x8b41e14717977e 0xf7c4d7422d815e)))) (q (q (q (w 0x108c21783cb147a 0x10246348c808787 0x229c45788b1172e 0x262e276881309c6) (w 0x26bc534c4b31479 0x32025a5c42f18fe 0xf3426f8b4b01e2 0x262c2ac88b3190a)) (q (w 0x22bc39887450a7a 0x204c27484e3114e 0x20d429288ab09da 0xc9c3a78c7d0a52) (w 0x28143a989f30fc2 0x229c45785250c4a 0xf5a4c5c4e309d2 0x1d1420d8c850002))) (q (q (w 0x1b6c3988b970e76 0x629e84e309d2 0x20d41e689af1901 0xf0c0008527188e) (w 0x22bc2d68c7f0966 0x307c2768813114e 0x303a000c8ab1162 0x2e1a5dfc0d901de)) (q (w 0x314c14586110b6a 0x51c42a88a316c6 0xf341f48a3d184e 0x12cc08b8bbf09be) (w 0x1024284850f0936 0x229c4578737172e 0x14fc27184e910e2 0x269c27688130a7a)))))) (q (q (q (q (q (w 0x1d3c4f983270d12 0x8aa5cbc8b10fc2 0x183c37581d90506 0x1cec3998043047e) (w 0x16ec24d86550b3a 0x17e42fe845d16a6 0x10dc222843b1632 0x22bc00088b3172e)) (q (w 0x14f4274845510e2 0x2d3c3c989f3064e 0x2c0c52787e10e9e 0x2bc45588b7045a) (w 0x17fc22287868003 0x1bae2c885bb8bf2 0x22dc45388af0b5a 0x1e1e1e684de8e67))) (q (q (w 0x2e5e222843b0b6d 0x17e42ff85d50f31 0x31f431486550af2 0x2e5c39a8a050ea6) (w 0x439988b30ab2 0x2aec1938793149e 0x262c4f98b4f1606 0x2bc43888a7115e)) (q (w 0x8b429e84e309d2 0x22ac60e88b5116e 0x8b65db8001815e 0x1e3a399cc5f1069) (w 0x15fc26b478f8d5e 0x262e1ef84d68f33 0x2e45f54bbf828a 0x7b4305860d18fa)))) (q (q (q (w 0x15dc2be803d0caa 0x3cc1e68a3d1142 0x2f4426d84d71726 0x204c2718871114e) (w 0x17642db4beb89da 0x1a7c39b86a7081a 0xa240f5803d0d5a 0x3cc07888a1147a)) (q (w 0x15e41e683d309be 0x184432a86290aee 0x2fac24d84b30c16 0x13a443888a7115e) (w 0x13b440988ab09c6 0x31722ecc8b10ab2 0x17842fc83cb0b1e 0x2582608c5c50b9e))) (q (q (w 0x182c32a85f90b9e 0x12941e18c110aae 0x204c63f849b0966 0xf0e45a88b709da) (w 0x10bc4ac87170f0d 0x17e42e785c50812 0xf0c45885650b22 0x22bc2d68c591172)) (q (w 0x2bc4558871114e 0x27cc19388b7045a 0x15245818a4f0e9e 0x11f400087e113ae) (w 0x189462743c3916a 0xf3461b895898a7 0x1840b04c3789ae 0x20d43f7814706e2))))) (q (q (q (q (w 0x62c0ca88a3114a 0x228442a8287032e 0x60c07980ef0e2e 0x1024640873298b3) (w 0x1cce1e683e912b2 0x228439586570c1d 0x137c06c80f318b2 0x22ac61b849b0e66)) (q (w 0x8b42768813015e 0x15243a789f3064e 0x22e423e87e113ae 0x22d41e188b318a6) (w 0x22dc0008b4f1402 0x22d41e188b30bb2 0x2aec45b822d015e 0x2d3c3c989f3064e))) (q (q (w 0x20d409d8ab68787 0x21544ac818b0812 0x135c6208717079a 0x15241e184b109b6) (w 0x11f43f0874f13ae 0x204c05788ab0002 0x645b822d09da 0x3b4099807f0301)) (q (w 0x6a440988350fde 0x21540c18bcf0342 0x173203fc9d5114a 0x2292057c50f00b2) (w 0x25fc0c1818b1512 0xff42c3422d8a96 0xd0434043c38b1a 0x17661f484de8683)))) (q (q (q (w 0x2292380c70102dd 0x184c5b54733870a 0x2a2638f83aa92ff 0x314e07880eb1479) (w 0x154263ac3fb0a99 0x45c4ff4c778376 0x157a4ffc50d0c3a 0xcd2644c26d0602)) (q (w 0xd5c4b44c8b8b62 0x323e32b8676991b 0x1f5a5edcbdb1149 0x2f6a3ebc835146a) (w 0x1fbc41a88a5033a 0x28d43eb8bae946b 0x9b41d247d7914a 0x18c43178adf0602))) (q (q (w 0x1f5a51ac6790cee 0x176c2fc47d38fa6 0x15425d7c4770faf 0x22b434487290fa6) (w 0x2bf23e9c8b70002 0x30e25edc3c707f6 0x126c3074c9181b2 0x1c2c615845c9927)) (q (w 0x60c0d8885500e6 0x1f4c00088ad0aa2 0x11fc3f0874f0d6a 0x30ac08f88aa9857) (w 0x20d442a87ef0e16 0x60c0dd81b10382 0x445687d30aa2 0x22b23e9c7e10d6a)))))))) (q (q (q (q (q (q (q (w 0x2582615c0010aa2 0x445687d31702 0x445686150792 0x325e3a68854992b) (w 0x25842e786b90362 0x11cc1e38c2b0306 0x1f4c2a684930fde 0x1ae600088ad192a)) (q (w 0x6c4452895716c9 0x271c3f7874d10aa 0x1ca42a684730926 0x1ae408288b70d12) (w 0x30ac0c18001115a 0x1ae664885008003 0x1b40c080ed18e5 0x143c204842f08ba))) (q (q (w 0x20d440981330a1a 0x2d6c0c181a1034e 0x3b623e8b0313b2 0xa1c2e382250669) (w 0x2b8c45188a10b9e 0x21545ba8391072a 0x199a3e9cb4f0e1a 0x2d6e1758ae38c46)) (q (w 0x1b5e36b86ed0119 0x11c10682ed047e 0xcd419b83a70752 0x2d3c344870d0e52) (w 0xe5445188a1050e 0x27544528b750722 0x215445a8871115e 0x17625b2c8b90b5a)))) (q (q (q (w 0x3e426f4c2b81f2 0x10bc5998a3d07c2 0x2ccc1fe82c098e7 0x307c26f8423085e) (w 0x309c0778c7f0a1e 0x21545e7807f1026 0x2d96000845516ca 0x22b263fc98f0a91)) (q (w 0x16844d04b6596ca 0x2bcc24d83cb0c1e 0xd5441a49a18a1a 0x268408b8133066e) (w 0x2d3c193870d185e 0x228c450828713e6 0x27544528391072a 0x31ca4d0c00110aa))) (q (q (w 0x14342878af30966 0xa1c1aa833698e7 0xe5445288a31142 0x183a64ac38b0722) (w 0x188c3528c998516 0x321456e80450e8a 0xf341f0895908be 0x149c45184df0936)) (q (w 0x20d40a180f91726 0x31cc6138133002e 0x27644eb847d0a92 0x27cc58187e1064e) (w 0x115443888a71342 0x16b44558855116a 0x22ac42a80ed0002 0x3b645588ad16ca))))) (q (q (q (q (w 0x14943a2cc150b3d 0x152c10783f90a42 0x275c2fc85fd0a92 0x268658187e1149e) (w 0x22bc2b8847d0ba2 0x22cc0008653114e 0x2ffc3084b659172 0x228c4508287066e)) (q (w 0x21545ba8391072a 0x2d3c193870d182b 0x326e458855913e6 0x22e445988ab16ca) (w 0x15244e9867896cb 0x22d24e9c52906be 0x2d9607688ad16ca 0x18140f483a305a1))) (q (q (w 0x161c33a88a51142 0x2dd41c58395182a 0x17e42fe858f10aa 0xc9c3868a01149e) (w 0x27cc5a78b030d62 0x11f445c88b30ba2 0x2d9445c88b31936 0x159c45688ab116a)) (q (w 0xbc0ff4b6581da 0x2fee1c88bfa982b 0x143c24d8409152d 0x30542c24a978a1a) (w 0x322c3064c158b0e 0x19ec3408623069e 0x30542c785f90b9e 0xe545fd8bb51146)))) (q (q (q (w 0xfe44f74c9b8722 0x1c345278c9a993b 0x27cc5a78b03064e 0x20d264dc001116a) (w 0x2a5c08b8133192a 0x2d3c193870d0f26 0x326c458855913e6 0x22cc2b388b508fa)) (q (w 0x21544568b651156 0x1ca45eb40ed81da 0x2dd433b86230d12 0x30525b2cb4f1402) (w 0xc744094bd7976a 0x66c3368c95914a 0x1f844eb85490342 0x305264dc47d0002))) (q (q (w 0x161c5da866d05ba 0x17142118c2085bb 0x163c2d085f90b9e 0x325264fc47d05ba) (w 0x19a42a48191032e 0x126c30586230ce2 0x163c2bf85f909ae 0x293c4f983270002)) (q (w 0x11f43f089d71606 0x307c1604c958aae 0x22d40008c9f192a 0x22b45818a4f1172) (w 0x183c144869e992b 0x139433888a1140a 0x28f42a5854901fa 0x204c24d84b30e2e)))))) (q (q (q (q (q (w 0x1d45a584d709be 0x11741e683d3079e 0x1714204842f12b2 0x163c2fc8baf0b9e) (w 0x229c4578c1f0582 0x11f445c88b510e2 0x275c64a88b10aca 0x1f8419389d9149e)) (q (w 0x22b400089f31606 0x8ea64ac8ab01da 0x17342f28c9f80b2 0x168462e45e58b8a) (w 0x28f41ef8aca98bb 0x2b2e211842f0796 0xce264fc349193d 0xac2c54ca1823a))) (q (q (w 0xf2c2ec83e90b42 0x30b2565c4231596 0x19fc3348af914a6 0x30442ab860b0c46) (w 0x22d461b849b1596 0x1a02565c47d185e 0x2b2a608c5e314a6 0x2c0c19389d9149e)) (q (w 0xf2a565c00113e6 0x304c3324ca38bc2 0x13942dd858f0ae6 0x126c38b854b0a92) (w 0x2d2c26b84df1026 0x10bc22d83cd079e 0x16b445388af0812 0x327c2e64b4b88fa)))) (q (q (q (w 0x2d2c64fc50f1822 0x27644f983270cde 0x1f844eb8b03149e 0x19b25a5c0011156) (w 0x15945a54ca5863a 0x22b445a8acb1162 0x3292565cc951156 0x17e440988a50b1e)) (q (w 0x26843cf8191032e 0x194c45388af1312 0x29a426b49a18ae2 0x2d2e1ab83a694d3) (w 0x26823a2c20f0e89 0x325600088b908fa 0x12cc653c1370a19 0x32042128a3d1953))) (q (q (w 0x22e42e88c949957 0x32b61ab83a8992b 0x2c6264acc951165 0xa0c3064caf899a) (w 0x1bc4357822b0c5a 0x19ca316c871115e 0x18b439b85210c56 0x17e42fe823f0b2a)) (q (w 0x104c2068b3f0b72 0x22bc573847d0ba2 0x1f3c3cf8559114e 0x1e4c4f983271312) (w 0x325445888b3169e 0x3b445688b51172 0x27d42bb462d9596 0x137c24d83cd0c16))))) (q (q (q (q (w 0x45c5b180d909b6 0xc9c55d8001152e 0x15645a7879313e6 0x27d657283a68de3) (w 0xdd441a8ca11145 0x182c5f685b106fe 0x1a043118649069e 0x168c2fc85cf0cf6)) (q (w 0xb840ff45b18b1e 0x137c2c4802b042a 0x126c2d882dc992b 0x1d3c4c4879f186e) (w 0x1c344f983270fc2 0x159c316847d169e 0x22ac0768acb1166 0xb7600088ad116a))) (q (q (w 0x1a0433685cf0fa1 0x204c452837b063a 0x62c0c88197106a 0x11f416e88b10de2) (w 0x22b445a89890f3e 0x456588b301da 0xba2076c8ab0c5a 0xc3433342dd84f6)) (q (w 0x108c59d45b18c92 0x19241b9867e8c5b 0x255c51788a486e7 0x6ac0d781b1106a) (w 0x100416046678306 0x1d343f746f1878e 0x60c37886150922 0x199c42a854d08e6)))) (q (q (q (w 0x407688b90aa2 0x1a9c374822a8ccf 0x9342b285ca945f 0x309c0bb83810bb2) (w 0x55c21187890286 0x1a043f78649192e 0x17842488af30cf6 0x153423985510306)) (q (w 0x3b445586670002 0x325c0bb8c728287 0x185424987ef138e 0x15440c184550286) (w 0x3b4455854d08e6 0x143c0bc8c968287 0x60c24884470fde 0x22ac2a684730aa2))) (q (q (w 0xc9c30545cb81da 0x22c42ac866793e6 0x19943368623192a 0x2c6420083fb0936) (w 0x22cc2b385cb0c2a 0x22d422a854d0286 0x3b645580ed0002 0x16120a1c07312e9)) (q (w 0x126c62045cb8b1e 0x155c5e786111026 0x21543e98bfb16ca 0x146445a89f3064e) (w 0x22e4456800101da 0x276c5f3860c92eb 0x19a409582870c46 0x22841c2831d1146))))))) (q (q (q (q (q (w 0x2dec2e78813114a 0x15244d08191032e 0x26243b8897508fa 0x27cc19387e117b2) (w 0x22d445688b90a32 0x302a4d0c00101da 0x163c4ed85f90812 0xc74451866d0256)) (q (w 0x65c40988a5070a 0x159423e85490322 0x1dc43cf8bd91342 0x14644ba89890fc2) (w 0x407688ad1172 0x1ae635c816e863b 0x25d62f1837f0d01 0x268633f8af918f1))) (q (q (w 0xf2c38f85e113e9 0x162c0d383df1312 0xc7c10a88a51026 0x168c33682eb062e) (w 0x25d44d0864917da 0x27d628d8c2f106a 0xf2c2c786470cc9 0x31142e785e10bf2)) (q (w 0x13d461f8bcf1026 0x15240c1879f176e 0x3b44fa89890ee2 0x22b418e847d0002) (w 0x16c41898bec93eb 0x178c2fc858f0cda 0x29dc30643138b9e 0x99c1d381d9054e)))) (q (q (q (w 0xc6c40988a5034e 0x163c33682eb063e 0x17f42fc88a10e6a 0x22bc2e78313167e) (w 0xc4e1028871114e 0x13ec374808d0671 0x254c4ac87970822 0x163c2dd85f9079e)) (q (w 0xea417582670cda 0x145c45388af074e 0x44a18dc47d0a2a 0x3bc18f8411806e) (w 0x6a442a88130fde 0xc6c0c18197034e 0x228c1a7837b114a 0x11f41898aa70d02))) (q (q (w 0x2684311864917da 0x145428d883512ea 0x19bc45685ad0a2e 0x1e7c38f831d0002) (w 0x1ac43f0874f1312 0x2d3c38689f3064e 0x27d445888b501da 0x229418f8be48627)) (q (w 0x16c618b8bed0637 0x163c332866d0c92 0x16ee2e785e30bf2 0x254c27284eb0f35) (w 0xf2c1248813086e 0x16942ff85f9188a 0x19bc45388af0b1e 0x60c5db80010f3e))))) (w 0x26243b8847d0a92 0x6e981da 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1116988373690204239),(3,14794586003383372562438),(6,98967590600839),(8,98967590600843),(9,98967590600851),(10,657604719695413264),(63,8080457604843490779166),(68,113810124980367),(70,1342130966025822218),(87,1058470171944501387),(118,8929007828385638596687),(130,133605763907758),(156,707150362641645626),(161,21269554674675570541391111796107165713),(162,1094503916161794222),(165,981886983952629915),(166,123709286916303),(181,8707921672962785788105),(190,4722789871818260496410),(226,80273610948643),(231,91819019944070),(232,94018043199622),(233,98416089710726),(234,124804368777350),(236,14905419600110310195234),(237,92918531571846),(238,95117554827398),(239,99515601338502),(243,194621209362531),(247,1324087979945549830),(248,1324114368224616454),(254,24181431293125247895814161),(255,819750800968704134),(256,1035927981128999046),(257,1035927981531652230),(277,1342104577746755594),(278,479159612989568655823380710178697578676255),(285,837765199746654346),(286,1053944578930204810),(326,11289668611578937106450),(327,139104530219221),(328,11289920815357093109778),(335,837769598330101906),(336,1089973376486105234),(342,16617053857906804222971012032785301525),(345,126034796609696959604080660),(348,7627107077052457967525339046019156),(352,1135044011537268948),(364,1099011914909294775),(366,828762947891413043),(393,599234011670951454247284875343),(395,1121502422503899308),(397,75262716653996570510630945),(398,623994928482896960240350904399),(402,1116998273120780440),(403,3449203),(415,111528129788918102520889376),(416,139104060137627),(417,1139544862050042060),(421,1094505017351143598),(439,851266649557827642),(441,139104932552885),(480,13288783955),(481,127008761258150),(490,1468216364308684806),(491,1468229558448218118),(517,127558852616358),(520,6789163015433339715729),(523,2028463814962558657141726528421898),(524,12175328513094859710474),(525,12175328519691929477130),(552,1139544310682984601),(592,1522266157712302098),(593,1522279351851835410),(685,194620672491619),(686,194621209395299),(687,11806479192865622130736),(689,15705358563),(690,16242229475),(691,16242262243),(719,13282196222757367775272),(723,12323321309246243070026),(728,75262458377061540641382433),(733,61149619872301631115877338459742535713),(741,127008761233513),(748,15503376519),(751,2515288693821595292415957181939756),(754,71032730754029767500349595),(778,1013422079767593088),(790,1139539913509396685),(794,13724918087124272185396),(795,13724936101522781667380),(796,13724936103172250435636),(819,4722888963654916227154),(836,28992077918),(847,14351864145614343323654),(848,38690238436163498361454672),(849,14499438098204019736582),(850,14647012050793696149510),(851,14315123789751604543522),(852,2312442300355490579888528234397714),(853,14942159955973048975366),(854,15089733908562725388294),(855,15089887040847405711394),(856,3449143),(857,3023169),(858,3514655),(859,3547451),(860,856740948849987863269226045466),(863,3350799),(867,3514653),(868,3383583),(870,2547999),(872,9150593972441799458873),(873,19261292638),(874,14499591230488700059682),(875,262473513392650549699564290058),(876,14794739135668052885538),(877,14499591248083033849922),(878,3187043),(879,120410416038027),(880,3186983),(883,3350823),(884,23112693351729197038540727613125333344599082238031),(885,4103511361706986547238525150220001306152075330),(888,1135044011537080521),(890,3186995),(892,11326598117525976858630),(893,3187015),(894,3383607),(896,2596388618048186500197491214073878),(898,1292563883072208918),(899,3547447),(901,86441664446133808216096785),(902,3416379),(903,3039547),(905,129207784136843),(907,783709357552181281),(909,3350845),(910,711649014735487006),(913,3088705),(915,2892097),(916,3547457),(917,4722789852024635015190),(918,2028448957264014187361744988487686),(919,3219787),(920,14647165200672710262850),(921,12550783040),(922,14942313105852063088706),(923,15052993570294320398402),(924,3318099),(926,1035908187906162790),(928,3187019),(929,1089951383434608754),(930,2434149150677748508063339809095729),(932,3383631),(934,38689094575885394032975889),(935,3514703),(937,3187027),(939,702641815480746012),(944,1062945177692184691),(945,2842911),(946,15503868111),(949,2515266406971510306941989988876316),(951,1116972981198831736),(954,13023977843319485825112),(956,1117019716349132998),(957,1053922586415644778),(959,1622099),(962,16912859265),(963,1228871),(964,15101075615),(967,13318999609771288756258),(968,3383659),(969,3416427),(970,3481963),(972,128108608643282),(974,7637875396051473678470),(978,4722929491653247500336),(979,24181431293125797785845777),(980,4594123670027436115289446492514289964676554786),(982,3383667),(983,3416435),(984,114363101986951),(985,287236849347507371761057022026),(991,1090000867430719627),(993,299612622926008835875686055961),(994,134156726853715),(997,563003285842886688),(998,4612122917624390877215),(1000,1657452764567797840),(1001,4766925858348895624244278850191390),(1002,4722929496601049923644),(1003,13577380167728990126157),(1004,16644423809),(1005,70728580490922935733420092),(1006,837771247530205330),(1007,9298226495469085360330),(1008,28723642462),(1009,123709018054801),(1014,15975456864322930016288),(1032,684627416971264024),(1049,930969599633468175431185702961),(1065,316950433453554850310979829825),(1081,139104597393612),(1083,819735405792378934),(1085,837749804301860922),(1087,12885680192),(1089,927821796849270862),(1091,981864992377716826),(1093,8264852994036614611039),(1095,810746350761476242),(1097,96718788228419618752167965),(1099,783712103176822811),(1101,16617155289764583561958767352223170594),(1103,1134987379708313724),(1192,16309248198),(1194,105564793610257),(1195,105564794388529),(1196,1504255607157899334),(1197,196819561537571),(1198,113813011112078),(1199,1720391),(1200,1139547061408858324),(1201,3383655),(1202,2629919),(1203,1117019166458323040),(1204,4722789856972772868128),(1205,10589007594799740878880),(1206,10551947470165694996502),(1207,5801383230797183359292692140400662),(1208,932357836364718222),(1209,932357836364963985),(1210,139103992914077),(1211,3449209),(1212,11806344084876599492625),(1213,8264979067335235330075),(1214,1094503917638443206),(1215,606664070201299591987203784908),(1216,10551974489564368805902),(1217,8486484160886587252763),(1218,129207314825421),(1219,13023824671998182866958),(1220,27717009502),(1221,15503868105),(1222,9334921783996583198868),(1223,23690477662),(1224,4722803383716452892704),(1225,3383611),(1226,3481959),(1227,1914086473058533414),(1228,4722911475605470642232),(1229,129207314825423),(1230,9298217483321558556876),(1231,936862535235330183),(1233,38689611192819047526432838),(1234,116562259992721),(1235,3547423),(1236,6490910862178492698276088439570464),(1237,2515288693821595256373964144181282),(1238,12986944728738331566097),(1239,13288808583),(1240,86441664500191847218667534),(1241,86441775180659589822799886),(1242,123159933337695),(1243,1008885485730537503),(1244,111225898316013242266624048),(1245,1020099165956288421698866642976),(1246,1094477525801844870),(1247,11437526296992653131814),(1248,20106703344301110340738612848971055138),(1249,837771247731761298),(1250,14020088512500382261301),(1251,14027399318),(1252,14295441555),(1253,95667175825457),(1254,139104596893867),(1255,2629947),(1256,725165861937872960),(1257,2596457946921811380661609713369117),(1258,1581086),(1259,3514721),(1260,3481935),(1261,12765709902292852490266),(1262,14056995480657136648224),(1263,282280555201983913344918634514),(1264,316950432973840415854866948125),(1265,3383643),(1266,2892123),(1267,2842939),(1268,2580767),(1269,864771402066083904),(1270,1008886590141939808),(1271,2028448957264014187371642338213922),(1272,127007553347786),(1273,28186771550),(1274,599234011929431076551636271183),(1275,120410416455834),(1276,16711614569),(1277,8634112159971199967296),(1278,2629943),(1279,94909679945351480543248443),(1280,3416445),(1281,11548112178695171801122),(1282,14315123807345938333762),(1283,120406859243667),(1284,139104933011640),(1285,950373334385877134),(1286,14698070163),(1287,2580791),(1288,1139547611231699122),(1289,1094504467595583658),(1290,11677466682),(1291,3416411),(1292,114363102470286),(1293,139104933011688),(1294,16644571265),(1295,2744607),(1296,12986944728738331623441),(1297,16644833409),(1298,16712106041),(1299,62871780463815627174445190),(1300,113261375897695),(1301,120410617798795),(1302,1134992872366907451),(1303,247605539200120032794440384522),(1304,8486340029205837258813),(1305,8929061886975671803965),(1306,4237577170420660731495846063642204999273381922),(1307,1117012564959494239),(1308,1612355193964904486),(1309,1117005967889727583),(1310,95667310641286),(1311,1035951070201561183),(1312,8633787858466026315806),(1313,8929278060856559296542),(1314,8634085096041432768608),(1315,73148646171804746002489439),(1316,11585118263981107462170),(1317,8486340030308973068315),(1318,4722789838828884639758),(1319,3481969),(1320,2028466290842674116885172300431366),(1321,129206173802669),(1322,138554371612844),(1323,123159598211216),(1324,3039601),(1325,120410684883144),(1326,3039543),(1327,133604756594787),(1328,113812742193233),(1329,2332712332674627857776404397793306),(1330,16616688732438838669006218255830958086),(1331,2028404384168011861222355525255174),(1332,986397181723361414),(1333,9298275992726473170974),(1334,35063091961344752762634262),(1335,936862532081139847),(1336,13651153631026661179442),(1337,1116976274834137143),(1338,864791195691196473),(1340,1058466322848465038),(1341,1400683263504826418),(1342,129207784038539),(1343,96718788480624496352821280),(1344,13872528070709252653112),(1345,123159128031327),(1346,1058469071358771295),(1347,16980476021),(1348,15200693613226860347424),(1349,16980541501),(1350,16979501117),(1351,1008893188150911000),(1352,7084261359569871495198),(1353,1008906382693097526),(1354,13651108582383788974135),(1355,916185046192895401651203825762),(1356,123156980547679),(1357,16980082805),(1358,120410617634963),(1359,1053965468711075935),(1360,16980476085),(1361,11585073225236054728730),(1362,1950091627960090666),(1363,76473265796096880548749403),(1364,1058466323049865370),(1365,139104932765884),(1366,14020102025498220789820),(1367,9150449786876590481433),(1368,12886204480),(1369,13893181590),(1370,123708951322774),(1371,133605361270938),(1372,13577380167729191452720),(1373,3449191),(1374,127007486197902),(1375,114363102093451),(1376,116562125750471),(1377,7084252354570109820987),(1378,12885426206),(1379,4722789856972772933664),(1380,14094131347),(1382,16710967353),(1383,15638208713),(1384,864790646137094288),(1385,115462613680263),(1386,123709286867094),(1387,10403102867),(1388,7748497287308752535616),(1389,115462748365003),(1390,136905574105288),(1391,2535571101611267883558907536539682),(1392,1135036313881944266),(1393,136904768422005),(1394,16980475965),(1395,70728580490922936001871946),(1396,819750799894126649),(1397,856755456070512711014550200394),(1398,123159128162399),(1399,316941969755170267668999782422),(1400,16309248150),(1401,129207314784410),(1402,133605764063437),(1403,1058466322915647686),(1404,16712106153),(1405,316932297167909149824252117014),(1406,133055538430150),(1407,15101231311),(1408,1139544862452498635),(1409,28455207006),(1410,38690238458685344117882936),(1411,4722803383716721393696),(1412,15101173963),(1413,38689574254288856049926223),(1414,563003285842837578),(1415,120410281820299),(1416,127007620407462),(1417,1099011915513651410),(1418,1292566082363932698),(1419,139104597024941),(1420,1053962723422486732),(1421,11584825526706189361181),(1422,11806479192865420607517),(1423,123709354000541),(1424,7505387856700126030729720984199195),(1425,2596457946921700691196017059119164),(1426,1098995420422660244),(1427,1630371791766306890),(1428,576520132911415376),(1429,11584848044704326213661),(1430,856686849419560108616812060701),(1431,1950089428668399638),(1432,86441664356061815668711446),(1433,7785453852792479875210),(1434,127007485771859),(1435,133605831123122),(1436,792339660002100404506197426208),(1437,1139539913509281994),(1438,1139539913509298381),(1439,13577380158383074320457),(1440,133604824170586),(1441,126457931743432),(1442,76171255918314688609902796),(1443,13577380158383141429327),(1444,871548476862227118711013711904),(1445,96718788498638895130804256),(1446,38689094625413994817773590),(1447,27918336094),(1448,9334903777290224918555),(1449,827042477460491789297842208840),(1450,113643749955257345633607705),(1451,25569525854),(1452,4722929496601989464156),(1453,136904767873081),(1454,503678057627796674783938580335646133010491),(1455,15200693646216236204092),(1456,14094090311),(1457,4722789838828884672534),(1458,616546732560202097775150891038),(1459,1121529913314812104),(1460,1843281),(1461,8707921672962785788108),(1462,106393183441624262893076512),(1463,15101075609),(1464,69519654671306107803910214),(1465,824254397709557821),(1466,95665900724254),(1467,28412671679791398406799377),(1468,13208990287230585815110),(1470,8966176068551625236614),(1471,4722789856972504432672),(1472,15906644173),(1473,783713203091152929),(1474,4722789854223926706202),(1475,4722789853673566847002),(1476,139104933011692),(1477,139104530301141),(1478,4722911482203144437848),(1479,69519654671306109011869784),(1480,12550783006),(1481,1720455),(1482,114363102478471),(1483,1630361895557636173),(1484,86444616281004057234194446),(1485,1053962173263995023),(1486,932356186828890247),(1487,115462614106247),(1488,8634058125577939419334),(1489,1117019716349190344),(1490,138554371571881),(1491,7637735751472508313633),(1492,130307229122760),(1493,111228259737975697131274320),(1494,1121522765214089416),(1495,13577380167728990117965),(1496,1612355193965133894),(1497,136905573720243),(1498,136904701657257),(1499,4722803383716721393743),(1500,52594102900876092815622158),(1501,1121523315976364201),(1502,133606166667471),(1503,1094503917571162286),(1504,95664021446673),(1505,95667176087585),(1506,8523332606440998920267),(1507,136904634335349),(1508,104575551798932479471476767),(1509,9298276039463033012434),(1510,1012672734756945604285477224482),(1511,95664021446681),(1512,7748416218115399753817),(1513,11677417526),(1514,96721149902591346377883680),(1515,9187523510829667762350),(1516,3514715),(1517,133055538405577),(1518,1098995421160906905),(1519,96721149902591346377949216),(1520,74961887102077626917568600),(1521,1139544311555596466),(1522,783709904556269601),(1524,8523328116589763641482),(1525,503677390255537157385878224133682094620761),(1526,98967724851368),(1527,134156727500883),(1528,139104060186785),(1529,145657470096019569166547312004427082432546),(1530,139104060186811),(1531,16309248202),(1532,139101979893948),(1533,95668182868019),(1534,14698102867),(1535,14697521179),(1536,120410617815245),(1537,517286693199637728055689100903967571271709),(1538,14698496027),(1539,940873120095320660024565923891),(1540,71633577741663380322353232),(1542,1622039),(1543,86444616281004057234194454),(1544,139103993151661),(1545,1666466560019808338),(1546,8560329705972183711912),(1547,15975443367817631907869),(1548,914326391666892934),(1549,115460399128714),(1550,16309248174),(1551,14698586286),(1552,120410215088302),(1553,66196474086762586370695314),(1554,38689094571355955815202833),(1556,13577380167729191649360),(1557,15503450247),(1558,851282046076944552),(1559,1139547610694721710),(1560,1139547610627612876),(1561,31608697288275768628423763933222192532570883244066),(1562,139104932954325),(1564,1228883),(1565,16711065657),(1566,38689463510759173253365792),(1567,133056410894537),(1568,14094164121),(1569,9335115446473114001439),(1571,12322848430735546228806),(1572,9335115446472711331867),(1573,1666456664415027250),(1574,856725842479827993193997885522),(1575,14020102025498824892508),(1576,96718788372538105631539225),(1577,95667780509834),(1578,4807512968336621043403290703544412),(1579,113652604423940673194557481),(1580,5131991900054998150848756775804961),(1581,783718705347633303),(1582,136904701657289),(1583,95664021446685),(1584,120410080534685),(1585,13288857753),(1586,13289054361),(1587,15503794326),(1588,15503401095),(1589,1094504467595583690),(1590,129207314391179),(1591,8966176086145489240238),(1592,6420029940935021797409),(1594,15101141191),(1595,15101075613),(1597,134156727894099),(1598,111838108835827811588194388),(1599,4722803383716721328160),(1600,986399380746772614),(1601,120410617782446),(1602,6775141880085588885621298107613254),(1603,62871706699349633019265160),(1604,11806479223652350386217),(1605,94904698711896048877920306),(1606,38690238337060664039047200),(1607,940873120095347681622732800057),(1608,679959),(1609,1666447868389384242),(1612,13651113095329265180691),(1613,574456771224373067639014678557),(1614,17448145906016103238116823905534804002),(1615,9335110971468977619118),(1617,1139541013624946888),(1618,136904768495769),(1619,120410617389203),(1620,14698127507),(1621,986401030014214278),(1622,96718788498638895130738720),(1623,9039958558841304105164)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc6a3cbcbe51149 0x2fb4374866d062e 0x26243b8847d0a92 0xc6e00086490c8e) (w 0x5ae2b2816b0b51 0x5ac64d89751069 0x16ec2d6831b03c2 0x13d423e87710a92)) (q (w 0x26243cf831308aa 0x22b418e89f501da 0x2be40b5431b8002 0x15242dd831b0cca) (w 0x1dc43cf831308fa 0x22b418e89f51312 0x3b427a800108aa 0xf1c1e4861482d7))) (q (q (w 0xc6e19f85fe8627 0x2e04584857f0b89 0x13d457e83fd0c2a 0x418982c101da) (w 0x78c327431d82d6 0xc7419fcadd0b52 0x13d41608afd07fa 0x5ac189800101da)) (q (w 0x17fc3c48954863b 0x26243a6879f10aa 0x12443f785510306 0xff430a854d08e6) (w 0x3b427a8afd0b1e 0x2f7a2ddc16b0626 0x1a040c183b3069e 0xbac30a85e10aa2)))) (q (q (q (w 0x193e59c88a48767 0x1c7c1d98bdb0a99 0x19b407684f51312 0x5ac18e85bb0002) (w 0x174430186a082d7 0x2c2c2078ae708fa 0x22cc45a80ed0a32 0x188c627431d8b1e)) (q (w 0x26243e783b38cca 0x3b428c88b30002 0x5ac45688b9063a 0xdf41bf8bec863b) (w 0x146c41a86810b77 0x2edc1f88c328c07 0x25642fc85cf0c06 0x229c2b885a308fa))) (q (q (w 0x22b4207800110e2 0x26243cf858f063a 0x22cc3f08bd90e9e 0x1a8645a80ed02d6) (w 0x2d74114849f0d59 0x145455387371146 0x21c445388af0a2e 0x1ba62db85cf0b7a)) (q (w 0xf3c374877f1615 0x15642bb83cd07a6 0xc9c3c986a11162 0x27cc5a78bd91576) (w 0x22cc20788b50fc2 0xc7445680ed02d6 0x310c42a46a18b1e 0x17e41f987448e9b))))) (q (q (q (q (w 0x173c23e89590bfa 0x15c432988a7115e 0x169e23985a68e8b 0xf3430182150b11) (w 0x145c336874512b2 0x314445245898a2a 0x228418a830f1026 0xbac306832b050e)) (q (w 0x228c332866d0c46 0x16dc2de85cf154e 0x1e4c2c488b10ab2 0x1c7c3cf874f064e) (w 0x26243f089f3169e 0x22cc2078567116a 0xc7445680ed02d6 0x2baa18ec6a10002))) (q (q (w 0x103c3f0874f17b2 0x22b4076816b1166 0x169c57e431d863a 0x13d43f0874f0a9a) (w 0x3b40b588b3081e 0x303a076c31d0626 0x19fa07dc0d901f6 0x5ae28d88350b76)) (q (w 0xc760a283fd09b9 0x69c5b989dd0ced 0xc3c18a88a51026 0x173c33e430f85d6) (w 0xde40d088a489bb 0xaf42dd8bed106a 0x169e06f816e8b13 0x30a2301c4490a11)))) (q (q (q (w 0x1cac45046a188fa 0xc7413d80d905b6 0xb6e07682eb0c3a 0x2fb418b83190f2d) (w 0x228c0b08896862f 0x17245298231049e 0x102418b824f822e 0xb6c24d850109fe)) (q (w 0x152445985cf0306 0x146423e86a10fa2 0x26243cf8771115a 0x163c45c87e117b2) (w 0xb6e0008af90cd2 0xe840c183b51149 0x11f42ff854904c6 0x184c626431d869e))) (q (q (w 0xc7433b47458936 0x416d86230cc6 0x1e7c3b888ad0a32 0x22e42c789890f9e) (w 0x1f845ec874485b7 0x19cc2e888b30b9e 0x14644c487cf0c46 0x1caa18ec0ed115a)) (q (w 0x12f44ef80b90166 0x102412785b08173 0xfb405c850109fe 0xc3c450831d028a) (w 0x176c2a488b30306 0x22bc23e8bb70ba2 0x1f845ec8601114e 0x173c33682eb0c7e)))))) (q (q (q (q (q (w 0xb6c33286230ce6 0x1464000877101da 0x22e44c487cf115a 0x93e60e88aa8173) (w 0x2e4205cc0ed0172 0xbac33642db832e 0x17e42c484dc861f 0xc763b8879f0a92)) (q (w 0x2e2433f82571859 0x2e431d8af90cd2 0x41205cc00101da 0x137607680b9159e) (w 0xf1422a897f09ad 0x198e2b08c5c8b63 0x19cc2e785b10209 0x3b431189890f9e))) (q (q (w 0x17444598c750172 0x188c4c487cf0ce6 0x3b408284dd0cca 0x307445c80010172) (w 0x6ec32745b181da 0x15342a884930306 0x19b417589890e3e 0x22ac28f883509ba)) (q (w 0x2e408285b11172 0x3b460e800101da 0x18ec567866489bb 0x3b405c810509ba) (w 0xd7c60140018002 0x27544d888a28173 0xf8c2c240ed870a 0x105e0258416820b)))) (q (q (q (w 0x2e6226ec40908d1 0x8ea2d8c06d0112 0xe1402a864f84a2 0x159445285cd0b8a) (w 0x1d1623689f1174e 0x10b458687171871 0x15da3c4c7450812 0x1e5e1e688b10ab2)) (q (w 0x135a3cdc46913e2 0x1e5e24d87650f2e 0x1f463cd8409161a 0x27cc55d87891166) (w 0x22d400088a90f96 0x8e44e48a3c912f 0xf2c4c085cd1026 0x27c41ec806d0aca))) (q (q (w 0x8e6234846d172a 0x1ea244bc58f112d 0x159421b85c50b9e 0x22bc4f882391162) (w 0x1caa11cc871114e 0x314c2bb8ae90c12 0x136c45883cd01b2 0x2c3424d876509ae)) (q (w 0x229411c8409085a 0x228c1c683851142 0x152435c83f50256 0x1f44459878916ca) (w 0x225c2c780011152 0x2f6435a89890ee2 0x22d44f98abb0fc2 0xf944cf84de8473))))) (q (q (q (q (w 0x8e611c88b88d73 0x2c3439586090aed 0x1f3420488a10be2 0x1f4c2e2878905be) (w 0x19b417585d11166 0x22a43b285651162 0x36426b83cd0002 0x2aec16084cd09b6)) (q (w 0x1f3c33985cf13e6 0x199431188b51312 0x2b7211cc8b90472 0x1ea61e587898c8e) (w 0xf642b285c50bc2 0xf2a3e8c46913e2 0x126c26b83d9185e 0x1f44204841f09fe))) (q (q (w 0x10243cb84fe912f 0x91464e47978f36 0x65c1d383ab160e 0x9fc4518385114a) (w 0xb7c42a88a1050e 0x127421b84db17f6 0x18341e5820b0936 0xf341ec857d0c16)) (q (w 0xbac4588afd0ab2 0x19b408286230c8e 0x159c3cb858f0cca 0x229c45788971166) (w 0x13d400088a910e2 0x2f644c4871f0472 0x27cc1938abb0fc2 0xf1c3c44239916a)))) (q (q (q (w 0x1e260f688a085bf 0x102444bc07d08e1 0x137c52b8b0d18a6 0x1d941f1849b15fa) (w 0x2d124a9c4f5115a 0x6543f78489175a 0x445485650fa6 0x26243b88549116a)) (q (w 0x2f6c4a988b908e6 0x1dc42a48bcf1026 0x13d411c84731312 0x22e400088a9115a) (w 0x1bec3ad84f28fa7 0xfc457e83d50976 0x15e42bb8023079a 0x254c45885590eb7))) (q (q (w 0x194c45a88a90b1e 0x19da4a9c81309ea 0x329431188a518e2 0x254c45949558cca) (w 0x15144f98abb0fa6 0x2f3c40988b912aa 0x8e423987710a92 0x22b400089890f9e)) (q (w 0xf8c6178afc8fa7 0xf2c2318b3a92a7 0xb7c4bfcbdb15fa 0x16324cfc9530aca) (w 0x4142d184df18b6 0x2fec42a49a187c6 0x188c452860d032e 0x1d6c2c78665194a))))))) (q (q (q (q (q (q (w 0x159c4d088b10ab2 0x194c45a899f1166 0x1f4c4548bcf1026 0x2aec19385450a92) (w 0x11cc4c489f30ee2 0x22b400084f50472 0x20c03e8a3c8473 0x28143a084188eb7)) (q (w 0x184415486388e83 0x178c33e47d38c16 0x277618b8589133f 0x21540ca89870a91) (w 0x1b43ad817f0fde 0x10a4234847108e6 0x261e06c80011152 0x2f3c20e8b6d0f35))) (q (q (w 0xf2c2c787711576 0x4144c489f31026 0x22cc2b389a118ba 0x12cc25284df130e) (w 0x22a445a876507c6 0x13344cd49a18002 0x294e61883ca93eb 0x8e445589a11159)) (q (w 0x12cc1a485129343 0x11b402a8a3d0476 0x1bc46104a778d72 0x94453b8c9f089a) (w 0x29de21485c50b9a 0xece45c83b31165 0x15dc21583cd14d1 0x1e6e35c85590f36)))) (q (q (q (w 0x135c1ec8c830795 0x188c323860b0936 0x1e6c2c786650766 0xece45a88b30ab2) (w 0x228401e82890d59 0x3cc38b873f0c22 0x135c26f83d50936 0x15e41e683f10046)) (q (w 0x29a643888a70aee 0x182c3068c591871 0x19944aa86231172 0x2f3c4098a690b1e) (w 0x2c1a4aac5490a8a 0x11cc1d94aa78e2e 0x1f3c55d832712aa 0x15644c489f30ee2))) (q (q (w 0x44548a771166 0xf2a1d9c8b51156 0x15941d94955986a 0x22b411c89a11162) (w 0x1ae460c846e8473 0x1d021d9c3e313e2 0xbac33549a18092 0x1d9425983b28cd7)) (q (w 0x2b2e0b9885494ef 0xf8c1d980c509bd 0x445483b38eca 0x3640bf8aca95d3) (w 0x17844b04acb80da 0x1d843d94aeb8796 0x1d6c23884090b7e 0x1de452b84a90aae))))) (q (q (q (q (w 0xf8c61f849b15fa 0x22ac45a88b70eca 0x8e400088a915d2 0x22e42548ca28ec3) (w 0x2b2c62a8a3d09b6 0x17343a283d900aa 0x1ae4234846d0b8a 0x2a9a3a2c0011152)) (q (w 0x28f424d84db17a2 0x1d14204842d09fe 0x1ad400088a90d72 0x137a3a2c7e117b2) (w 0x118c21687b38e2e 0x15242fc85cf0b8a 0x4454874508e6 0x2c0c52787e113ae))) (q (q (w 0x1d8445885650b22 0x22ac11c88b7115a 0xf1c1ec8afc8e8b 0x2a9e02a846c8ec3) (w 0x1712585c42d0b9a 0x11a42b283d918aa 0x4454842914ee 0x137c259898694ef)) (q (w 0x445483e30eca 0x164460485c4930f 0x11cc4c388b10aca 0x22dc45a862514ee) (w 0x29de00088a90852 0x22e44c38565193d 0x4454842914ee 0x1d163a28239115a)))) (q (q (q (w 0x2bf4254875b14ad 0x204a4c3c3e30eca 0x29de27684df18a6 0x2ce658586b91479) (w 0x143c59dc0c91845 0x2e8a5a2c4291336 0x41457484010472 0x445487450ace)) (q (w 0x2d96312867696bb 0x1b6c011873b07a9 0x120c24086270af2 0x22bc5b88b8f0b22) (w 0x2aec4588001114e 0x1c5c1e04b6d93e6 0x11bc204805709fe 0x2db42a2471788d2))) (q (q (w 0x22c44c487710ab2 0x16443cb4b73916e 0x1f845ec80011152 0x22d445889f31576) (w 0x1eca3cbc8b71156 0x1e6a3d9c4690856 0x2fac24d860b0caa 0x22a43cb84f516e6)) (q (w 0xc9c55d85590002 0x22d445b88b113e6 0x204c2c88a688f2f 0x11cc2a2854909da) (w 0x1dc42ac80010f2e 0x27cc1938abb1312 0x1e5e45a88b71162 0x17542fd823f0b71)))))) (q (q (q (q (q (w 0x15e439a820903b2 0x120431386290cc2 0x22bc5c785910906 0x1e7c2ac8871114e) (w 0x27cc55d89890f82 0x1e6e4588b4f0f26 0x1cea3cbc7971165 0x2d743cb4a698db6)) (q (w 0x8e611c88ad0e8a 0x1d16133826d0d5d 0x16662cc81eb0af1 0x5c23cbc2c90cb9) (w 0x19fa5aec855022e 0x2dee41a8b7386f6 0x11b216dc2db0e65 0x2e463ad87338812))) (q (q (w 0x51424d84b5161a 0x512586c71707b2 0x1ecc258814587b2 0x1f845ec8b0d1156) (w 0x445488b90472 0x12143f784730a8e 0x1ece456898f0a8a 0xe1c1ca8b831149)) (q (w 0x2e661ee8a3c9707 0x1f1659387c509fd 0x2e8e39a87bb0c69 0x22ac3ad87330f89) (w 0x188c30c84b1096a 0x1f3c5ec87930ce6 0x158c4c487e1169e 0x174400088a90766)))) (q (q (q (w 0x11cc24287ef1166 0x22e43d9898f0a8a 0x31aa399c239115a 0xa3c1a583cb083e) (w 0x2772331c5610cc6 0x151c3d9c66915f2 0x13fa3e2c63b131e 0x11bc5e28acb166a)) (q (w 0x1dc44f1877d134e 0x113462449dd87c6 0x2244e3849910aa 0x10242388acb0eb6) (w 0x269c4ee84ff0a02 0xf8c3b889e30efa 0x1d9424d84b51682 0x12345de83ca8933))) (q (q (w 0x2f041d987ef0912 0x1266456849913bb 0x19f43ad82590141 0xc5c2c48405096a) (w 0x199457c8add0c32 0xecc3f785630cd2 0x15140c18473090a 0x4454898f0a8e)) (q (w 0x22dc39987c50c76 0x199218bc8ad0472 0x2dec1cc45898afe 0x2e22399c1670316) (w 0xd0e31d841d0686 0x15143e2c4730765 0x22b400088a9131e 0x2cd6258899a9597))))) (q (q (q (q (w 0x1de425a84011671 0xf8c2b08bbf12fa 0x62c65388349673 0x1d6c04284b710aa) (w 0x155c63d85009683 0xf344ea8b710256 0x2f64330871714ea 0x26243f086230f82)) (q (w 0x2e0c16d88a3171e 0x263c2a3854508e6 0x22c42c880011152 0x297c5b8424f849e) (w 0x2b2c1274717971e 0x93e11c88ad062e 0xecc23989dd0a91 0x4454898f062f))) (q (q (w 0xac42628ba293bb 0x2b2e216846c94bf 0x1fbc5bdc75b147a 0x11cc5d6c4850d72) (w 0x19e452f8672976f 0x5160a284d694bf 0x15245e189a51619 0x51425a84a7176e)) (q (w 0x2cd445587e117b2 0x8e445680011152 0xf745bd4b0d9172 0xf763ad848d08de) (w 0xf74236848918dd 0x2c321eec4290eb6 0x91436c498f931e 0x17e42fe87b90b2a)))) (q (q (q (w 0x131415884810c6a 0x1f3c59f867314be 0x17444c487db0f3e 0x2774458898f1166) (w 0x21c445388af1172 0x93c11c8601115a 0x16841a58b888f73 0x26f414d839893bb)) (q (w 0x1d6c04180850c3a 0x3b427f87ef0936 0xc7435a8bd9090a 0x445489890fc2) (w 0x10a421688ab00da 0x1004234846f0812 0x1ecc4ee8add07fa 0x19a445680011152))) (q (q (w 0x18ec332858f15f2 0x3b645b82390f72 0x44548499062d 0x22cc11c87b9115a) (w 0x13fc455431781da 0x1d6c23584090686 0xc745ec84850fde 0x445489890fc2)) (q (w 0x186c065849b0c76 0x158c1fe84010c32 0x163c076831715ba 0x18ec334866515f2) (w 0x8e445688b70f72 0x65c0958a1481db 0x1dc45ec85490a02 0x3bc42a89890fc2)))))))) (q (q (q (q (q (q (q (w 0x137c24d84731156 0xf8c3b283b312a2 0x445484ed1026 0x740b98b7481df) (w 0x81c2bd83d50042 0x1cd436d81d90e76 0x150c24082450c62 0x2aec2fc85fb0ce6)) (q (w 0x1f6c3cf87cf0d6a 0x17444c487e113e6 0x22bc45c898f1166 0x138c2748871114e) (w 0x3bc45885910002 0x3b44568239049e 0x13fc21e89a08043 0x1e7c5ec85f90a02))) (q (q (w 0x25c218bc9890fc2 0x2edc18b431d883e 0x126c25884b51156 0x229c45785ad028a) (w 0xc5e2c880011152 0xf521a1cc410e99 0x2dc421ec5790046 0xd0c24d84ff0b5e)) (q (w 0x173c2e986db0e76 0x229c45785490bf2 0x1e7c3b888b10b22 0x2aec3f08bd91312) (w 0x1e21a1c00113e6 0xf42bd817303da 0x314c1e688551142 0x135c62080d901e6)))) (q (q (q (w 0x2e4427f449989b6 0x1afc24c849b096a 0x121424087ef0e6e 0x22bc1a184730a86) (w 0xc5c4598591114e 0x1ad427484e31162 0x27cc55d87e117b2 0x445484ed1026)) (q (w 0x8460e88ab01de 0x8e4456824f01da 0x3b625a84da8043 0xf8c4f88b9b08dd) (w 0x8e61ec8ba081df 0xa32127c2b7053d 0x1cd43dd428d8dee 0x16e459f8416862f))) (q (q (w 0x2c0c5738793149e 0x229c4578559169e 0xd0e45985d10002 0x267220bc3f70aed) (w 0x9c2ec85650bca 0x320409e83e508e2 0xf2a24cc4290a1e 0x1634200802b1956)) (q (w 0x41460f83b309be 0x159c1a188b107c6 0x20d429285210932 0x22e428c88ab0a52) (w 0x445488ad0042 0xf9c2384343916a 0x150e11485bc8933 0x14644558c1d0685))))) (q (q (q (q (w 0xd0e45680211172 0x11c22f2c4b7194d 0xecc1f1842d130e 0x5bc5a886828c63) (w 0x1de406c84cd0b7e 0x1d8426f8b9315fa 0x1df44d3895308e2 0x22a41a188ab07c6)) (q (w 0x12e45cf46bf8002 0x1afc3ad846514ae 0x22a41d98631147a 0x30ac51e46318002) (w 0x21540448471085a 0x445483e30c62 0x26c44c08bd28c63 0x137c06287648d7f))) (q (q (w 0x22a431886f787c6 0x1f142a546318002 0x22b400088a90c62 0x27c45fc80ee8c63) (w 0x1dc42dd854b08e6 0x16342c28989042e 0x146c41a86310ace 0x841a188ad1156)) (q (w 0x3be00088a907c6 0x1d92109c2130b15 0x1d6c3d846318936 0x6cc0af474d96f6) (w 0x5c44098b51019e 0x1b404288550d7e 0x2e3c31184d28d7f 0x12a40688c2f116e)))) (q (q (q (w 0x11bc20f83d90796 0xd0c3a686bf08da 0x22a4010851b106a 0x11cc3f086b50002) (w 0x1dc451087ef0a96 0x15da068c8ad1312 0x1ba42f885790046 0x1e6c3e984f70b6e)) (q (w 0x2f64458866f0ab2 0x2d3c3d787930fc2 0x1cd43dd89f31576 0x145445388af0906) (w 0x12a601088ad0a2e 0x30bc3048b6d116d 0x10c28283cb0676 0x1ab4204841f07b2))) (q (q (w 0x1b400c846d08de 0x228c42a817112da 0x2ac09a8131022e 0x12a4459874d01a2) (w 0x11cc24187ef0e6e 0x2f64386854b1442 0x1f845a787710d6a 0x21c445388af1312)) (q (w 0x20d428a85170686 0x22a445680210a36 0x22ac45a80ef0002 0x22dc2168a7681a3) (w 0x2bf44c38c2f08e2 0x3be45683e30766 0x4c629e84e90dd5 0xf2c4bf841f0fa1)))))) (q (q (q (q (q (w 0x4c445b8c2f0ec2 0x22c42b289890f3e 0x229c45785ad01de 0x22b445585150cde) (w 0x3be00088a90042 0xac0ff82e10cd1 0x137c2668779042e 0x30fc2c6858515fa)) (q (w 0x1e2209ac3e30eca 0x13e426d86e901f6 0x188c305849b09ee 0x22dc2c783f90cca) (w 0x22b45b885770afa 0x1ad42ac83430042 0x1ebc3c987e117b2 0x22c44f98abb169e))) (q (q (w 0x16443bf87d281f7 0x1eec1ea80230af2 0xfc450287350df6 0x229c45780fb079a) (w 0x145428b83430cde 0x156400088ad0042 0x27cc55d8b4f0f5e 0x22cc2b381351162)) (q (w 0x445480d101de 0x34645588b50686 0x152a077c7c10cb5 0x2d7435f40fb8eea) (w 0x4d6036875b010a 0xb861a7837b17a9 0x19b2254c6230c1d 0x176227cc5a3063e)))) (q (q (q (w 0x11c40298a3d004e 0x266c21484b30a1e 0x1afe00088a907c6 0x27dc51e805308e1) (w 0x137c1e5802b083a 0xecc2008c1f0dee 0x1afc2b381050b1a 0x445480d107c6)) (q (w 0x5c409f88548d7f 0x16c603681170b62 0x44548429193d 0x1afc2b2834301a2) (w 0x2cec55f8c1a8dd3 0x1dd65158c1a8e9b 0x19ec3bfc44d0795 0x182c238862307f6))) (q (q (w 0x307c3ba849b0a0e 0x1e4c54b85b10e9a 0x2d3c3d783430ab2 0x1ba445987e10d6a) (w 0x34445a86bf1162 0x2ce2068c0011152 0x12d45d645b18cc6 0x22da0a2c473028a)) (q (w 0x2c041e6863b0e2e 0x1fbc09a846d08de 0x34400088a91442 0x8428d88350686) (w 0x198e456854b08e6 0x26243b881450a95 0x34445680011152 0x17d41708680828b))))) (q (q (q (q (w 0x79c20485b70b9e 0x281409a86dd08da 0x288423984830fde 0x275c38f87930a96) (w 0x1f844c48b4f0d6a 0x445488a7115e 0x145c1a180d10c02 0x8428d88350a2a)) (q (w 0x22ac2b888b3115a 0x1e741e542e1828a 0xa3c25a83d907ca 0x1fbc09a846f08da) (w 0x146c41a86631442 0x22a4010834301a2 0x22b42a584730002 0x158c3f086b513ae))) (q (q (w 0x4d6455814505c2 0x516311863b17c1 0x7fc33d81e10bd9 0x2c4408282e70c26) (w 0x10d41e580090802 0x2ee2170c4a7088e 0xb84238806d02fe 0xecc3b284df01b2)) (q (w 0xd0c06885b107c6 0x5aa170c0011152 0x15da0b5c63b15f2 0x15743cf8963087a) (w 0x4c62c884e90262 0x229432e82fd0d5d 0x16ec1bd8623040a 0x173c2ea86810cf6)))) (q (q (q (w 0x26244bb879f0bf2 0x21c42c8813113e6 0x344300866f0002 0x14f428d88350686) (w 0x1bec36e88b10e6e 0x22bc45384e9140a 0x8445685170a2a 0xd0c0b588b705c2)) (q (w 0x22b401088ab01a2 0x17dc1d54131826a 0x25dc38f854b0cc2 0x1f844f9898913ae) (w 0x4c460e80d0826b 0x27dc59d850881a3 0x2e144514131883a 0x17b44fb8117068a))) (q (q (w 0x186c1a7825704f6 0x4454867b0cfe 0xf2c2568ca682d7 0x11bc2158be885c3) (w 0x25c08642e788da 0x53a04bc1650182 0xdec0af816500c2 0x65c40988a501aa)) (q (w 0xd160c181670322 0xd1442a83e318c5 0xf2c5e782db1026 0x20d45748489091a) (w 0xd0c01088ab0a36 0x445488ad01a2 0x2f3c4e488128767 0x122424683cb0766))))))) (q (q (q (q (q (q (w 0x22a445680d115d2 0x22b40688bc30002 0x28410d85ba8767 0x1840b0821b814a) (w 0x86c340443d957e 0x27241e584490896 0x10f41ec83e5147a 0x8b210dc46d08de)) (q (w 0x33c42a837b012e 0x2e9c3ad8085114a 0x60c5e788130436 0x146c41a85410a7e) (w 0x22b406883430042 0x1f844eb80011152 0x22dc53a8a80812f 0x27241a282df13aa))) (q (q (w 0x2f3c4098b831162 0x25dc068853f05b6 0x122424683cb13e6 0x146c41a83b3012e) (w 0x22ac0108343115a 0x3445e180011152 0xdfc2f64097915a 0x190433d867f0696)) (q (w 0x86e244848d0796 0x11bc1ed82e105cd 0x294c09b8b98845b 0xc9c3c988b7152e) (w 0x15644f98b4f16e2 0x22cc1e6822d1162 0x2d14098846f087a 0x445480d10306)))) (q (q (q (w 0x17b2098c343012e 0x1ccc0b289f504b2 0x60c4ea837b1886 0x204c1e580d51706) (w 0x10ac51e422d979e 0x1fc28780e905c3 0xe640cb81330302 0x1224246822d114a)) (q (w 0xb6c5c181830262 0x44548bcf1026 0x22b40688343012e 0x4dc067898c80ff) (w 0x1fc5d3875b114a 0x2f3c40983430306 0x22a4456809701a2 0x5140b5407f8002))) (q (q (w 0x86c17383dd0ac6 0x1fc45a85e51682 0x20d400088a90a7e 0x3441a1809718be) (w 0x22b45e188ad0042 0xc4c57f402181a2 0x601080011152 0x19a2010c6f50521)) (q (w 0x1a64456407f8c92 0x4068c54d012f 0x4c63c2800081d3 0x2fc20a2c3b10cd9) (w 0x15440e084971702 0x5ae000869b114a 0x5ac20081450aa1 0x1a6c45b88a501d2))))) (q (q (q (q (w 0x4c400080970d26 0x3a6321867c812f 0x294a098c6b70671 0x122c34688b9185e) (w 0x22b40688487029a 0x404b87d90d32 0x25e09085008003 0x1972068c5610ef1)) (q (w 0x3140e741458da2 0x14a4468416b8056 0x131c156421b906e 0x54c10682470886) (w 0x119c289422d82aa 0x233a123c4b309c2 0x15842e642ad8606 0xf94283847085b7))) (q (q (w 0xf9426f42e795a6 0x166c2ce8ade8687 0xe663598ab8868b 0xece09181270d59) (w 0xf7617e8363074d 0xd8c1d382af0ced 0x49409486aa887b 0x12b620f897288cf)) (q (w 0x34009801110ed 0x13861cb88a0898f 0x17222a0c08b08e1 0x138442b45b1889a) (w 0x143c06485088b77 0x1ace1be867e8cc7 0x1afe45e838b10ad 0xae2374c4470869)))) (q (q (q (w 0x123c2a942b9862e 0x154e34e87e0862f 0x1c5e0b080bd02c9 0x1cce63585610fbd) (w 0x1d3614a863f0c35 0x2b223bac3db0795 0xe3c54c47858966 0x1e6e06c8b2e8f13)) (q (w 0x1dfa3cec08f1531 0x1ec657b85c5138e 0x11c20cfc19f105d 0x1e7654183e50f3a) (w 0x14223d9c26304c1 0x2b6c4da83cb094a 0x26d41e584a51506 0x12265418489091a))) (q (q (w 0x2a0c23680871531 0x20c23747b98912 0x1e1444547bb87ca 0x1ee421584890f76) (w 0x12cc2868a83136a 0x10ac24487bb1116 0x12264da8a830f72 0x1ee607b80fd1115)) (q (w 0x1f163c987af152d 0x2a62203c58f080d 0x14323e8ca930726 0x1f4e25987858f0a) (w 0x222c26d80c10a25 0x2a0c26b83e5136a 0x1f664da8a831456 0x1f6421587851115)))))) (q (q (q (q (q (w 0x2a0c26b83e5136a 0xcfe19f82c08f0b 0x16443058a590bf1 0x1f66343886d14d6) (w 0xf2a3edc08b1531 0xf1419f47df8de2 0x26d425884a50fbe 0x2a0c20e84688fbf)) (q (w 0x137459347ef936a 0x1a1c2fc879f0f22 0x12243f484851506 0x222a26ec5d110c6) (w 0x101c01284690856 0x1fbc1e584df09ba 0x12cc2b88a830fbe 0x1fa424287d9094a))) (q (q (w 0x21bc2e888630912 0x12c44358a47153e 0x101e3c2849b136a 0x1f6420383d9067d) (w 0x21ac52384850ba2 0x1e1424d84b1094a 0x218c4da8a83153e 0x21bc2b884890fd2)) (q (w 0xf2c2268b0a880f 0x17141f283d91116 0x2bda26eca851506 0x173412884dd14aa) (w 0x12c425285650b8a 0x2a144da8a830966 0x26d44cd8a828fb3 0x101e2b884070fb2)))) (q (q (q (w 0x11c401380551115 0x15942e684dd0f62 0x142425984b1094a 0x1ec64da8a83150a) (w 0x11c43ce87db1115 0x26d42598a830f3b 0x182c52e82d48fb3 0x1994336862305d6)) (q (w 0x94c10082608fb7 0x19243efc38103c2 0x258434083930712 0x2a6455f844d0cf6) (w 0x16402981470276 0xf6444583cb0a1e 0x15c454187d907ca 0x129425884b3080e))) (q (q (w 0xbcc4bc47d9936a 0x1f141c4872110fe 0x11bc4e387b91526 0x291c4358a9f011e) (w 0x15c420387b10962 0x26bc54781a50a0e 0xf64259842b1116 0x1f6420e84a50796)) (q (w 0x12243f489b51506 0x101e3c28a9910c6 0x2a0c203876510cd 0x219c1f1879c8913) (w 0x12242598a83080e 0x5ac1e14721936a 0x107421585670796 0x129426f8721150a))))) (q (q (q (q (w 0xf8c4da84890962 0x101e541840710ce 0x122626b816b09bd 0x143a390c41d0a11) (w 0x9c3cec88b00a6 0x12cc3d8c4df08e2 0x1f1654189b50f0a 0x268c2c782c112cd)) (q (w 0x1294343866f0ba2 0x14cc4da87850962 0x1f423ecca3f080e 0x1ed435b8337050e) (w 0x1a04311834f0c16 0x12c4496849b0cf6 0x101c29989b50f0a 0x51c46d87d91262))) (q (q (w 0x2a7c523850f022e 0x28fc2b2888b09ba 0x1f141e683e307ca 0x12cc5418473089a) (w 0x1e1425283cb0962 0x13762038533136a 0x137435c879d08d9 0x26d43c284b31506)) (q (w 0x13741ec87b089bb 0x26d43c284b31506 0xbe4336892e89bb 0x1ed438382d305d6) (w 0x1e2446d82870c22 0x26bc547892d0936 0x2a4c06c84b31116 0x291c20084df0f72)))) (q (q (q (w 0xf642448b11147e 0x10ac252841d0796 0x12c420385331506 0x137454289b50f0a) (w 0x1e265938930880f 0x10ac44584070d71 0x1e142598a8309ba 0xbcc57d4407936a)) (q (w 0x1e1606181d289bb 0x18643cec2bb053d 0x1ba423747b18c42 0x175e2eb86748dd3) (w 0x18823dcc4b10c41 0x1f1625886190576 0x12c43e2829f0c41 0x137634384dc8f8b))) (q (q (w 0xe6613783991959 0x101a3e8c4330a15 0x85c0ff47d9872e 0x207a3f7c5850b1a) (w 0x1f644554871834e 0x228e067810e9117 0x1f64445852f1159 0x22be3ec88ac9117)) (q (w 0x193e2e6864f0b89 0x22bc29887d91151 0x22ce143887a9163 0x101a45bc3e30b19) (w 0x5fc20340898112 0x22604488b082ff 0x222c044813f048d 0x2260bf84071162))))))))) (q (q (q (q (q (q (q (q (w 0x310408784a501ad 0x5fe17582f31022 0x1d0c0bf81a114c5 0x1d5c0ea81df0f8a) (w 0x22a20bfc87710f6 0x14c43ec817f05ce 0x45c1c88395115e 0x222c0c081410266)) (q (w 0x101c044838b10fe 0x91e1e6857c82ff 0x10ac0a08a0b0a25 0xf2a173c0f9147a) (w 0xb9c454439187be 0x222c3ec840702fe 0x5fe04488af0a62 0x5fc09f80f50301))) (q (q (w 0x22644584070112 0x182a09fc3e30fdd 0x1c3c307417f8ab2 0x2240bc84068303) (w 0xedc53483d485cf 0x144e3d7860e876f 0x226203817b0111 0xb82203c28705a1)) (q (w 0x22ac26d850f0966 0x224456852f0686 0x2502044c2e70fb2 0xb8617582f90cda) (w 0x162a173c3e309bd 0xff426f457d87c6 0x1f640448aec9023 0x1f661d3887e8113)))) (q (q (q (w 0x8e61e289c70471 0xd6613e83590669 0x1832445c5510111 0xdd433e48ad8ab2) (w 0x270c15a888f0bc6 0x1864065866915f2 0x173233ec63b0c36 0x17fa457c5c70892)) (q (w 0x6543fa48b188fe 0xd2a4a9c8ef10b6 0x270c11885c7071e 0x2be433482b5111e) (w 0xd2e30d86190196 0x4242aa80890001 0xe3c1c288110642 0xad44e1834b0802))) (q (q (w 0x32c3328af90cd2 0x17e215ac61b0c32 0x11f422e434b8d1a 0x25ce34c8b4692e3) (w 0x25fe1ab8aa50d11 0x260611586ab0ddd 0x4c008800d10f5 0x34008871c930f)) (q (w 0x4c4f5498d8026 0x16324c7c00d0022 0x15842c349a18ac2 0x8bc2f185c6936b) (w 0x146428d884e937b 0x248c276881e9387 0x236c28d883893bb 0x282e207845a93eb))))) (q (q (q (q (w 0x1aa50ac5591191 0x1ae04f80a7089e 0x21a2510c62317dd 0x124c1e54a3d8ba2) (w 0x10fc44d44918922 0x17e4122820d0556 0x1a342fd86750ce6 0x19ce09d850e8927)) (q (w 0x20e03e80830e39 0x17ea44dc47d0a91 0xe40864a3f8b22 0x296637d86a6948f) (w 0x1424286805b0291 0x29a6193861094c7 0x19fa53ac64715f1 0x19243348649057a))) (q (q (w 0x2a06207886094ef 0xfaa541c40f0a05 0x2a1625c8afd0016 0x2a3e34685d11651) (w 0x16fc15a8bb30c35 0x158416c82b49527 0x2a5e1c9885485b3 0x193a54cc51910c1)) (q (w 0x7d40f9829f001e 0x188431f8b7d131a 0x161a0fac5610c32 0x8dc42a4a9f8b46) (w 0x20ba55cc5cd154b 0x278412c825702c6 0x278643785cf0bde 0x32c569c0c309b5)))) (q (q (q (w 0x2ba61f4871c95cf 0x2152573c05d15ce 0x1c72576c98d045e 0x2c061f48afb896a) (w 0x158402e8ae70c42 0x12dc217871c95cf 0x12ac5698ae8896f 0xf7c1e58b37085e)) (q (w 0x2b4e2b08ae7115e 0x21641c782991829 0x2cdc2e385ab13c2 0x1a2c2b088af0796) (w 0x13445d2886d10de 0x16c253828f0c32 0x2b4c43084310a6a 0x171c45783df0796))) (q (q (w 0x217c2b0840915ce 0xa3c39949e187c6 0x2ae2569c5610792 0x2f2a55cc56113c2) (w 0x15845808ad31946 0xf7c55c89e118d6 0x161c01781f493c3 0x31ac128898d0b46)) (q (w 0x8ea0fac9e10ac2 0x161c01781f316fa 0x27842b0898d0b46 0x20bc60b8750805f) (w 0x2fc431816312b2 0xf3438e854d018e 0xa7a05fc27b10be 0x216405f800b152e)))))) (q (q (q (q (q (w 0x2184017824d0462 0x102421184470896 0xf8c1e588af03ea 0x18844f0863f0c7a) (w 0x21bc58083df0ac2 0x186c14982b48017 0x2ecc14f402f8ac2 0x158430c861b0196)) (q (w 0x2fc14c82b4817f 0x1584005861b005e 0x2734509400b93c2 0xa4c5dd898d0bc6) (w 0x158431d867d0c36 0x171c54985cc805f 0x2784017800b0466 0x7e442a40bf8ac2))) (q (q (w 0x2fc31e83cb0786 0x2eec4c68233115e 0x2784017800b0526 0xe3c5eb40bf8ac2) (w 0x2df445783cb0b42 0x158431e863f053e 0xbc005800f0012 0x2fc15a80bf13c2)) (q (w 0xe4205fc9e10ac2 0x158405f8b37115e 0x2784017800b154a 0x16ac1e287328017) (w 0xa4c30d863f0c86 0x8dc11987ef131a 0x163410b800900ba 0x2fe005897d0ac2)))) (q (q (q (w 0x8ec06581fb0e39 0x18fc3a686190c36 0x1c740fd823a83eb 0x186430d80cb052a) (w 0x21540fd8afa8463 0x8c432286431796 0x15842c681e503ea 0x85c57680bf0016)) (q (w 0x2c4be85610b1a 0x7d63de8636817f 0x98c23f80a30fd1 0x26243cf85fb0bf2) (w 0x144430885f0a6a 0x1c7425b8a7d085a 0x190c30c885503f6 0x26343498401080a))) (q (q (w 0xbc2f1886d0b56 0x25f42c682170b1e 0x171c2e785cd0016 0xa7a017c561017e) (w 0x21540f281f9071e 0xf1c328861b0147 0x25f42c682170b56 0x22bc2f781e50016)) (q (w 0x158405f85c7005e 0xf2c0518b3683f3 0x25f42f781f90b42 0x22bc2e3800b0b1a) (w 0xbe0178561017e 0x28e1e3863d01a1 0x2f2c068c5a10795 0x18644c685e30146))))) (q (q (q (q (w 0x163410b80cb052e 0x22bc2e3800b12fa 0xbe0178561017e 0x28e4c685e30ca1) (w 0x28c0f286430bdd 0x186c59b83cb0b42 0x2fc2e388af005e 0x2c4be858d042e)) (q (w 0x16c0a7400b8ac2 0x28e214846c805f 0x123c05fc08708d9 0x8c6336886c83f3) (w 0x8ce2ac89971605 0x2032126c4010b55 0x32c150429389da 0x125a065c2bb0c2e))) (q (q (w 0x2d0a14ac3c70792 0x11b214cc4d707fa 0xb8c3ce42a1829a 0x129c26d86190186) (w 0x2c43542b5966e 0xff60c285a685c7 0x26dc3f481a910c5 0x12de2f08680880b)) (q (w 0x20da2d3c47d1181 0x111c2d84617823a 0x45606981148b63 0xe1c321c3891141) (w 0x1946043875a8c8b 0x20a202c40512a5 0x1a446564083810a 0x1d3629b8bc8810b)))) (q (q (q (w 0x2d923adc013111d 0x1a34556479d8d16 0x228629a8b2c911f 0x26c2385c5390e15) (w 0x1a2c1ee49538a6e 0x154e299855287bb 0x277a44dc6991135 0x15bc5d149978776)) (q (w 0x1a8634c86a09363 0xe623a0c3b90e81 0x7244c043998d36 0x26de3498b8c9303) (w 0x2dda4e6c68b1609 0x1a4c62b49df8a72 0xc6e346831a93c3 0xd1253ec56d15bd))) (q (q (w 0x1a4421e43458ad6 0x27062b589c0887b 0x214a07dc69501f5 0x1a6459f48538d16) (w 0x2a5e3468bae9527 0x226a4b8c53112e1 0x1a3c4e9489b8a62 0x2a963488c8c93a7)) (q (w 0x1baa4bfc69112fd 0xd544b446eb8d26 0x1a9435e8078955b 0x2ae6248854e8d7b) (w 0x143a569c5590af1 0x94411e4adf8852 0x137a11ec5c100ba 0xf0c2d54ae787d6))))))) (q (q (q (q (q (q (w 0x1c2418345878b0e 0x16444a743078daa 0x1b8c0f74ae99286 0x1e3e3c7859e95db) (w 0x2bee3fe847f1215 0x2c06047808b0e39 0x2c162e388af0bdd 0x2c2e49f85911295)) (q (w 0x3400880130edd 0x2ca62078504961b 0x27ba596c40f0b79 0x4c0ea4305860a) (w 0x73a4f7c00d0022 0x11fc48941cf8026 0x9045174b2f900a 0x1b6636c8718966b))) (q (q (w 0x197238cc4010b51 0x23c24c4b398b22 0x2cee2588b928933 0x46608d81190d59) (w 0x143a06ec0dd0d59 0x1d1439b411b827a 0x2cfe3238668827b 0x171a5a0c4010cd9)) (q (w 0x2bb25a2cb0504aa 0x2d5c3ce4b478daa 0x288433b479d8d16 0x26245ec87cf0a02) (w 0x2c4344a218fc2 0xa1c169400b90d6 0x2d5e1cb881296a3 0xcea58bcb170cfd)))) (q (q (q (w 0x142408b849b0302 0x1b4c4a941818a1e 0x340e846d380e6 0x344414b5d8026) (w 0x21025b2c0130022 0x5c44a98b6d823a 0x242c207891896e3 0x2db60958b6c96eb)) (q (w 0x27b25bbc69518fd 0x2dee0088013001a 0x20ba5bec6951321 0x217a5c1c1210256) (w 0x20e25c6c5350a6e 0x6443fe4b8f823e 0x3439e4b91831a 0x14325ccc0110026))) (q (q (w 0x1a345814b9b8962 0x2e8e08e83fc973f 0x2e96179818f074d 0x2e9e07580f103a1) (w 0x2418c830d01fd 0x3c14f430d801e 0x2dfe17a8b7e975b 0x96612c82550149)) (q (w 0x2f325d7c5210e69 0x12043eb4bb386c6 0x2ede3a287bc8faf 0x2ee629285210e6d) (w 0x2ede1578bb70c69 0x2d225ddc42f0b99 0x14945d74b4989d2 0x2ef600f81f0975f))))) (q (q (q (q (w 0xbbe17b82ef0d5d 0x11ba5dfc0870145 0x1b840f84bc180da 0x11142ef4bc38d4e) (w 0x2f163ca85b88bbf 0x198a5e4c5190a91 0x13a453e4bcb8852 0x13a41db4bcd89c6)) (q (w 0x10ac0b54bcf89c6 0x2f4e2148b9497a3 0x2a7a5eac1270d3d 0xc643344a9f83e6) (w 0x17445e28b9e97af 0x4c6098868897bf 0x2f862998197158d 0x17225f2c1830aa1))) (q (q (w 0x60c2aa4be7883e 0x22c613788b097d3 0x2fae33c85b30a05 0x2f2634684851791) (w 0x1a7a554c1371551 0x8941304bed81c6 0x1cb25f8c1e917df 0x132c056801907ea)) (q (w 0x152433b8443007e 0x54c0b8816f0a8e 0x1ad44eb87cf02aa 0xcdc38889930d8e) (w 0x14cc1af811d0a52 0x1464380403f8d1e 0x2b634785330256 0x2fba0a9c4810279)))) (q (q (q (w 0x6dc2a8415580da 0x132e31d8af88887 0x2e9204bc51b012d 0x130431c47118d36) (w 0x2e9637086a68e5b 0xaee15b82bb0cfd 0x19fa5fcc6231925 0x1a4c59c4bfb8c76)) (q (w 0x302628d8c7e9807 0x1a9c5eac12317a9 0x2fb60708bec9817 0x156a607c55d0af1) (w 0x128260bc6a70dba 0x1cb43084c198e72 0x1ef42ad872d8c1a 0x306e35386af0dba))) (q (q (w 0x183233ec5610cf9 0x1e040ec855b0c52 0x17ec1fb859e983b 0x307e122824b0bfa) (w 0x7d635784c503e9 0x308636d875d09e5 0x106c1e7847908b5 0x18da611c7470e6e)) (q (w 0x18de32e8661098a 0x1a5c2c88833147d 0x20ce0de85508cc3 0x23b2613c1ab0aa1) (w 0x20da614c8fb0f96 0x1be41484c2d85ea 0x253c28c89228df3 0x1a94362812e985f)))))) (q (q (q (q (q (w 0x72c05a86f8825f 0x1b1613583aa8d4b 0x1b641b546f985e2 0x19da36cc2a706d7) (w 0xbb435346778a32 0x1d403b812e9867 0xf2c2d2866c986b 0x121423e87f88b4b)) (q (w 0x1f5628c87d4986f 0xab653982ad1029 0x29ce5398aaf1031 0x2f5a557c01116b9) (w 0x17845f34b5d8c92 0x201c17a87f097af 0x30e621785c897cf 0x2f605e84d101ad))) (q (q (w 0x1fea06bc40f13b5 0x21ba268c8090a32 0x246c3b54a999532 0x149c29187369883) (w 0x149e38483088a47 0x2b1a621c27b1709 0x2b1e436885705ea 0x31fc50b84390a05)) (q (w 0x582622c517169e 0x2ecc5dc406580ca 0x313609588ba9893 0x192627c06702b9) (w 0x1c5c017406586fe 0x4dc441471788a6 0xc442084c518276 0x39e36080e68623)))) (q (q (q (w 0x282208c3f71361 0x1c5c0b046c180c2 0x314e1438b848e2f 0xc6618c863f0cd1) (w 0x213231fc5d11221 0xbd448a4c2d985a 0xbd45864c559182 0xdf44c34b0d898e)) (q (w 0x6845564c5786fe 0x146448f4c598d3a 0x172c4b94c5b9292 0xdbc41d45cb879a) (w 0x169616f85a486df 0x1442185ca030615 0x62c41d4a038936 0x228628d88a098bf))) (q (q (w 0x105609484150a09 0x228647088a11071 0x318e46f8b3911c9 0x31be0c581950fcd) (w 0x26604e809908a5 0x31c6473895310dd 0x67e637819f0fd1 0x210a637c18b1661)) (q (w 0x64440c4c73830e 0x69c4064c79832e 0x62c4054c7b832e 0x66c4174c818322) (w 0x23920cdcc81101a 0x2032640c81709da 0x1f920d2c195034a 0x6960d287e90322))))) (q (q (q (q (w 0x2842327c4290c9d 0x132415c475b8eb6 0x320e23e89908573 0x2492638cc711249) (w 0x225a646c8e70256 0x2f444f84897885a 0x1de41268765187e 0x2f462c383e3020a)) (q (w 0xf8c3b284cd15f9 0x4400681ce9927 0xde61bc899e839f 0x32ba4cfc5911331) (w 0x19fc340864d0bce 0x120424182b88c9b 0x2df458389b70f82 0x236215cc5911312))) (q (q (w 0x325e41c8c95823e 0x326e598896d1081 0x173264ec5d116b1 0x113412c4c9f83a2) (w 0x2f212cc5eb0bd2 0x24458040bd858a 0xb161bb8c568123 0x22c22f4c5351415)) (q (w 0x14bc04b45eb8d36 0x22c62998c6e812f 0x1f5a20ac5370829 0x14c45a447d78d1a) (w 0x28fe3498a3e9417 0x1e3a580c52f1791 0x724517478f8ad6 0x2cd60e48b34945f)))) (q (q (q (w 0x15422efc56d0bbd 0x23f46204b498366 0x14ce29987009793 0xfa380c69d17c1) (w 0x75c60f403f8316 0x29960e58a6483af 0x30923eac68f0fa9 0x1a6c51a4be18a72)) (q (w 0x1a5634a8a0a946b 0x2a0a33bc68f0ced 0x19044394a0b8a6a 0x2dfe34b8b7e9507) (w 0x1f523d2c68d0f49 0x14d4369452f8a5e 0x14c62988c228da7 0x24aa128c251155d))) (q (q (w 0x273457447d58ba2 0x1c1464c1f9332 0x266460f8b0a851b 0x1ff463988629617) (w 0x18bc39b419f833e 0x15e401183b68c5f 0x308e0c28842983f 0x124a606c3cd1819)) (q (w 0x85c5e8449394fa 0x85e08288b705ce 0xf2a58dc35f1635 0x262c1e54bd198ce) (w 0x2e0c5b688609317 0x31060e88b04984b 0x216a07bc0f71419 0x2506cc7918f6)))))))) (q (q (q (q (q (q (w 0xf743a24c578726 0x22444808a7c98df 0x2b2e03e8aca98e7 0x1940af837d0025) (w 0x216a009c0cf006e 0x8dc5dd4c5f98be 0x6840cb882e9777 0x65c42f4c5f98be)) (q (w 0x65c4334c7b91d6 0x2ca44754ca191e6 0x1c72594c8f511da 0x282651c9eb032e) (w 0x1143a04ca58072 0x12f4152813c994f 0x2c1c6228b850906 0x4846048097074e))) (q (q (w 0x1c7c1aa851b18b2 0x4f63f08bd91312 0x2b9a604c0b3132d 0x1842573c4b9078e) (w 0x2a9a62cc1cb039a 0x2b9c26d4aa780ba 0x1b1618086c495cf 0xe02655c3970001)) (q (w 0x3243104cad857a 0x65c4c740c7818e 0x2c5c1c0867e995f 0xcfc5c086809963) (w 0x2422659c0890796 0x2e365c688610a72 0x28a25cac41d1729 0x1a1c30a4cb58726)))) (q (q (q (w 0x121c5ca4cb78112 0x3f40448ab3196e 0x14e44874ab38726 0x2acc65a4b9590ce) (w 0x14e440e4ab3872a 0x14dc4334cb7901a 0x14dc4374cb9923a 0xd0c5c64cbb924a)) (q (w 0x2ace1ca80fd1566 0x220e38e85391105 0x32f64378539122d 0x221a65fc42f0a11) (w 0x2152660c71d0a6e 0x203242ac8ab0a6e 0x2152661c81f0a6e 0x15340444cc58726))) (q (q (w 0x332625384da998f 0x12d43104ccb829a 0x51c287429b8536 0x333616f8afe828f) (w 0x129456dcadb0a11 0x220c044854d029a 0x21a207bc0f71566 0x3312559c91f0a6e)) (q (w 0x14c15040f781ee 0x10ac515850f094a 0x95c32642a18112 0x12944b085ed03ca) (w 0xa8465a41e59632 0x109428440f781ee 0x17b629c89128543 0x1e445938a430ab2))))) (q (q (q (q (w 0x1a1c2e885f90f3e 0x21a429c89108c9b 0x17b62f6886a8f23 0x14243d6849b02fd) (w 0x19342fc84090f3e 0x174434385910c4a 0x2d0a326c5ed0f22 0x1bc419f8a43894a)) (q (w 0x1534239864d1476 0x193665e8b950112 0x21aa07bc0f71989 0x331a65ac9210a6e) (w 0x331604482df029a 0x3da667c6f1092d 0x10940a340f7872a 0x12240ea88b6828f))) (q (q (w 0x15c1cac3e30dee 0x12cc54e4cd188de 0x216254ec1471106 0x2c62669c8d70a72) (w 0x14d445542a18542 0x14e43f445359152 0x32fc58c48a98ff2 0x32fe252814c9157)) (q (w 0x3dc42b85391181 0x3c06087d08a73 0x21fc1c48a288fa3 0x334c1c78a2899ab) (w 0x2a741f487789453 0x300458c4779878a 0x11cc1cc8cd49803 0x129424888a90f22)))) (q (q (q (w 0x33560c180891802 0x2244b08b8103c9 0x183c3878aa283cb 0x1a0408b8623069e) (w 0x111c5c0850f0cf6 0xa1c0448c5d0796 0xd3c08b8aa28e1f 0xf142238cb30a1e)) (q (w 0x3641758b5099af 0x335c1e589c71682 0x18443da87070d6e 0x7943878b950ab2) (w 0xa1c2a88cd5197a 0x159c3c885390bda 0x22460084a50936 0x10042c2470f998e))) (q (q (w 0x1de63bc83cb07be 0x17641f4802b0b19 0x1de46678a9d19ab 0x12442b3866f0c9a) (w 0x2246638c01094a 0x143a326c70f19a6 0xf2c2238b810682 0x4421a0c08918ba)) (q (w 0x34078831f006a 0xddc1ba80bd0386 0x32cc56e850f17ea 0xf142238b81153a) (w 0x22466385510922 0xe1443f403586e6 0x5fc3da872912f2 0x2d0433282eb0c46)))))) (q (q (q (q (q (w 0x2e5401a83cb0802 0x15440f281830682 0x1c3c669864d197a 0x126c2b387910bda) (w 0x300425284911152 0x220a01ac089198e 0x261428688ab0182 0x172205ecb9309b6)) (q (w 0x111c5c08181044a 0x6fc43f41118112 0xbe417a8cb702ff 0x271a0c0c5390112) (w 0x29c41e587b50f36 0x28a431282870222 0x14e42f68a3b0302 0x2f4252849b0aa2))) (q (q (w 0x7960448cc7006a 0x21fc65b826f09b9 0x6ec0db80d9050e 0xd240a485d919a6) (w 0xcfc2e4805903a2 0x1bc42238b8115e6 0x124445481e5199e 0x60c05e84b3094a)) (q (w 0x14e42f680890aa2 0x7963378035198e 0x164431481cd182d 0x184410782690ad6) (w 0x1ebc2fe85f90c1e 0x2d4438186ff149e 0x6042e789c701b2 0x1a1c51d896115d6)))) (q (q (q (w 0x22a42a885ad08e6 0x14e414380890922 0x2a1c08841818bda 0x29ea088c0891702) (w 0x19941758b510c46 0x271c2008b4101b2 0xa1c0c081110796 0x129424d85390bda)) (q (w 0x331c0f28cbd017a 0x1f6201aca29006a 0x188c33f834f06e2 0x1e8c39489770cba) (w 0x331a088c6870f56 0x331c65f803515b6 0x30f201ac0350112 0x230a0c0c87f04de))) (q (q (w 0x79607b88570a6e 0x25dc2bc87971159 0x1e7c3d189630f5a 0x32e42c885590bf2) (w 0x331c23982170ba2 0x2e343438ab30ace 0x32d451b862503ca 0x25e43f94269806a)) (q (w 0x236429b88588683 0x255c53f887e8693 0xe5407f808b037e 0x3dc0448687004e) (w 0xf8c26f86f703ca 0x2d521b8c183171a 0x26bc2c58cc30b1e 0x7943438cc10912))))) (q (q (q (q (w 0xdce5c686f707c6 0xdcc216854110a9 0x126c30587ad0f82 0x85c1f187650aae) (w 0xd45c68a37196a 0xbd40bf8cc286e7 0x5fe0f2808905f2 0xe245a8834110fd)) (q (w 0x8d40448ab501b2 0x173c42a85c50b8e 0x1ca43838a4f0bf2 0x5fc32e87c90f8e) (w 0x79434385510306 0xdcc65c85910aca 0x18941348473091e 0x331c51b8cb51976))) (q (q (w 0x9a601a8b8d0112 0xd063fd85370fd1 0x19a4015810901fd 0x324c37b88b709be) (w 0xdce5c680f707c6 0xa1c42a838f0691 0x163c33682eb14da 0x135c06c83cd1346)) (q (w 0x156431184cd09b6 0x17441b98cb915ba 0x32d43438ab30ace 0x11cc3788cbb03ca) (w 0xdd65c68089029a 0x21fc61e87b31395 0x9c55e85c30762 0x4242c7858101fe)))) (q (q (w 0x137c334866505d6 0xf8c64986f706e6 0x2e340c180f70d0e 0x135c2318ae081ef) (w 0x3dc2b28add099a 0x11cc247814d06ea 0x9a42a686f10aa2 0x9a601a8b8d0112)) (q (w 0x1f044b1895f1761 0x21cc31184cd0cba 0x15440bf814d0d0e 0x2acc2ac8269090e) (w 0x85c65c8591196a 0x2246638a370ace 0x1bac035171a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1425502),(3,14794586003383372562438),(5,1040418382992457758),(6,98967590600839),(8,98967590600843),(9,626446022704158281875865084041),(10,657604719695413264),(16,14352080331592878678034),(23,8043694749126906568850),(26,133055605096543),(31,2535548817783202240660741470543901),(50,9334831712004035788945),(53,435806883542358030672054009992),(63,139104932528309),(65,932325396946477086),(66,11806479192865622065184),(68,1835103),(70,1342130966025822218),(72,932341339932188702),(75,12765583798204147130397),(76,8707786551777073176713),(81,1058466322915647630),(86,309514329630138465305336471574),(87,1058470171944501387),(92,63145348290971402350547985950191345693),(94,8670956118424430035039),(95,936862535503962257),(99,133605830647955),(101,134704335896755),(104,1121524415823773900),(107,104576695564622343550132250),(110,1012654900665982928595003260938),(115,14462490561363849658374),(116,1139544312226742453),(118,16308682899),(119,15200693644017212915800),(123,41377130293831232222090646571918811216),(125,299616552193190518950048956448),(130,127558852821199),(136,913676220450328544474118422560),(138,6789217058629136621704),(140,123615100178952994481725446),(141,120410080764061),(151,1825580289944514897476308764278790),(152,4722789854223926640666),(154,316949223642192429954210660384),(156,707150362641645626),(158,174241189181094296528754438424840278114333),(159,8523413689381267292294),(161,21269554674675570541391111796107165713),(162,62478746394127924395127306217507848288),(163,120410282090635),(165,981886983952629915),(166,123709286916303),(169,16617317549041412627748213487919570978),(170,792729752825061391),(181,116009685147786),(190,4722789871818260496410),(191,8043505582546910699577),(192,475407664549164346975264702481),(205,711654513232846881),(207,1008893188419747873),(210,711652313672720417),(226,80273610948643),(231,98967590600871),(232,94018043199622),(233,98416089710726),(234,124804368777350),(235,111234457636805684796825645),(236,14905419600110310195234),(237,92918531571846),(238,95117554827398),(239,99515601338502),(242,119857371406390),(243,194621209362531),(247,1324087979945549830),(248,1324114368224616454),(250,2515308503280075520234416035397666),(252,1013423729169260689),(254,24181431293125247895814161),(255,819750800968704134),(256,1035927981128999046),(257,1035927981531652230),(265,1044962120431968425),(267,1117025763998843087),(269,9297978754050212732982),(277,1342104577746755594),(278,212523165492200682788326650029407069528578917757329434),(280,1044936279223894046),(281,38689869460746878073749542),(284,1053962173465305238),(285,837765199746654346),(286,130305752514731),(291,1612398074918617126),(294,136355079921832),(295,851282596369686674),(296,130304208887976),(300,9298226494914899878030),(308,138554706739295),(326,1338782651207984607975840436797446),(327,139104530219221),(328,11289920815357093109778),(329,5829855740962542395422),(330,117112015798416),(332,128108541395150),(333,133605830877331),(335,837769598330101906),(336,1053962723422486667),(342,1116992773347090489),(345,126034796609696959604080660),(346,133605831123130),(348,174245177351909002993616636807084042108960),(349,16980025523),(352,1135044011537268948),(354,1139514620849135674),(364,9187577560622870356153),(365,1094503917571096746),(366,828762947891413043),(367,139104932905173),(368,8560325134194445836313),(369,1058472916629209118),(371,15503843478),(375,123617129618052973334986786),(386,164713282643592123120496281013406914592793),(387,2028399433919380983149711151349784),(389,2434136759790973803798492227059736),(390,9187311814154826997899),(391,16712007737),(392,6752269527285920612497),(393,123709353738368),(395,123708950970513),(396,136905506594969),(397,37782769146048201573662752),(398,1058459725644046478),(402,1116998273120780440),(403,3449203),(415,9298280542513173004488),(416,981871589849817104),(417,13892763783),(418,309521583849251543470790049826),(420,981886983952130106),(421,1657393389597687888),(428,11585118260682304167978),(437,2515266397298923014271456770277404),(439,7084400972808057208860),(440,6490943067359082113587063863320671),(441,616567288099619757392005415007),(442,1117025764199612511),(444,1139544861915488429),(456,127007821758663),(458,127007485673606),(460,37782879826512643830841361),(473,123615100291544634567647238),(475,30226244894692669781499910),(480,13288783955),(481,127008761258150),(490,1468216364308684806),(491,1468229558448218118),(494,11806479223652350337056),(510,86441664338046867269173273),(514,1008911880251637793),(515,11437499272096421175334),(517,127558852616358),(520,2434178864865653283477311055216692),(522,12765628834200420605963),(523,13208332681419164295238),(524,12175328513094859710474),(525,12175328519691929477130),(542,114859759342597481028821024),(545,15100780697),(552,1139544310682984601),(563,122407096840658888262115334),(580,13288923274),(584,123709286916241),(585,284383374490713565741235274140450503101979439223078946),(588,1040445326933483655),(592,1522266157712302098),(593,1522279351851835410),(596,1666466560019677234),(598,1058459725644292241),(603,139103993176252),(611,819754099772031030),(613,139104933011625),(616,9298140877039728304144),(624,12215115830),(636,136904701190297),(649,1878064824006098994),(657,123314123386407213708361757),(659,118479157797546218477649944),(663,563013731606028348),(664,4549806655356813774617112663118893514687528970),(665,316941969902744220258676195350),(666,119860593279071),(672,932356186829086859),(673,13355924648406880313355),(681,235301998436383),(685,194620672491619),(686,194621209395299),(687,11806479192865622130736),(689,15705358563),(690,16242229475),(691,16242262243),(702,127558852665510),(707,1117019716348870822),(708,1121530463137849543),(716,13208413748962376736809),(719,13282196222757367775272),(722,9335174024061777281193),(723,927841585306673206),(728,129206643695786),(733,12214255646),(741,111229698818180833809653831),(747,114852675792886373519163437),(748,15503376519),(751,307042076882487431396084695084),(754,133605360902291),(756,12322906976431257542726),(757,1657381842779119633),(769,130306826453197),(778,1013422079767593088),(779,6715317436811363737627),(790,1139539913509396685),(791,1010196855453372303454191026242),(792,15503843411),(794,13724918087124272185396),(795,7627107077052457967525339045756980),(796,13724936103172250435636),(799,1053955570891857998),(801,12953501750),(802,1581110),(807,71032730817082911062605962),(808,113809252556943),(816,931042135182645055383241498685),(817,14698496147),(819,4722888963654916227154),(821,136905574121529),(825,120410080518283),(827,14020088509750865256508),(830,9335174031210683621558),(836,28992077918),(842,12987052816778052313120),(847,14351864145614343323654),(848,13577366647034503503951),(849,14499438098204019736582),(850,282270278373146871828672757766),(851,14315123789751604543522),(852,2312442300355490579888528234397714),(853,14942159955973048975366),(854,15089733908562725388294),(855,15089887040847405711394),(856,3449143),(857,139104596959389),(858,3514655),(859,3547451),(860,13960339591),(862,193138594659002634868287946758),(863,100059853537310),(864,62870046285209169762017416),(866,96718788480624495413166097),(867,3514653),(868,3383583),(870,2547999),(872,9150593972441799458873),(873,38688983890906357032017937),(874,14499591230488700059682),(875,262473513392650549699564290058),(876,2515266397298923009767857142906908),(877,14499591248083033849922),(878,3187043),(879,120410416038027),(880,3186983),(883,3350823),(884,70730204160228680669446282),(885,500916249595990120877827675837286534676546),(890,3186995),(892,96718788228417418722279441),(893,3187015),(894,3383607),(896,436884902009831455),(898,1292563883072208918),(899,3547447),(901,10551893412126692425745),(902,3416379),(904,11806208974138932191257),(905,129207784136843),(907,39216647955993635042601702099306913932),(908,128108541386920),(909,3350845),(910,711649014735487006),(912,120410617798861),(913,3088705),(915,2892097),(916,3547457),(917,4722789852024635015190),(918,921139219441970303187357696050),(919,3219787),(920,14647165200672710262850),(921,9298253517067185127626),(922,14942313105852063088706),(923,15052993570294320398402),(924,3318099),(926,1035908187906162790),(928,262473514573395310948597170186),(929,1089951383434608754),(930,15089887047994768236578),(932,3383631),(934,12765561280205473407007),(935,3514703),(937,3187027),(939,702641815480746012),(941,76473745663672969002844328),(944,133055538389193),(945,2842911),(946,15503868111),(949,2515266406971510306941989988876316),(951,1116972981198831736),(954,1040448076048335047),(957,1053922586415644778),(959,130306356682952),(962,98416425255046),(963,1228871),(964,109417084843002236905455690),(967,297137347494716228791800496162),(969,3416427),(970,3481963),(972,128108608643282),(974,4612231017210527318076),(978,563008783602286640),(979,24181431293125797785845777),(980,1139547610359103688),(983,3416435),(984,8966135548799832473746),(988,133605831172274),(989,114363102011527),(991,1090000867430719627),(993,299612622926008835875686055961),(994,8966135553747634798738),(997,563003285842886688),(998,4612122917624390877215),(1000,70730241067229276640829587),(1001,1794195),(1002,1053965466496508000),(1003,1657393389329195085),(1005,616564261504849560192244039702),(1006,837771247530205330),(1007,313091682872998208164800610350533086134406),(1008,28723642462),(1009,123709018054801),(1014,15975456864322930016288),(1015,8523413684433464967302),(1032,15638012054),(1049,15100747921),(1065,37783396497499936804028481),(1066,119858445664351),(1080,8043465016613079097377),(1081,139104597393612),(1083,819735405792378934),(1085,837749804301860922),(1087,12885680192),(1091,981864992377716826),(1093,1310815),(1095,1711436585058926652),(1097,96718788228419618752167965),(1099,1058459725174284427),(1101,1585320401323024416),(1103,1134987379708313724),(1104,7018293135022669957784852675117087),(1105,6789122481387425939603),(1109,986403780941152395),(1110,13651113095330943262770),(1111,129207784546474),(1112,10551974491763392094230),(1113,56220437682920203387068467),(1115,127008761307302),(1192,16309248198),(1193,10551947470165694996494),(1194,1139547610761756872),(1196,1504255607157899334),(1197,196819561537571),(1198,113813011112078),(1200,1139547061408858324),(1202,2629919),(1203,1117019166458323040),(1204,4722789856972772868128),(1205,10589007594799740878880),(1206,10551947470165694996502),(1207,5801383230797183359292692140400662),(1208,1504255607157899278),(1209,1657384043480358991),(1210,139103992914077),(1211,3449209),(1213,8264979067335235330075),(1214,1094503917638443206),(1215,4612109392530448465962),(1216,19949416044135956002979846),(1217,8486484160886587252763),(1218,129207314825421),(1219,837768498281513018),(1220,27717009502),(1221,127007821807820),(1222,810742502202261534),(1223,864790096045736000),(1224,4722803383716452892704),(1225,3383611),(1226,3481959),(1227,34458075586179676921987090),(1228,4722911475605470642232),(1229,129207314825423),(1230,9298217483321558556876),(1231,4722911475055714828344),(1232,1094503917571063974),(1234,116562259992721),(1235,3547423),(1236,6490910862178492698276088439570464),(1237,2515288693821595256373964144181282),(1238,12986944728738331566097),(1239,13288808583),(1240,297140974714950986839901093940),(1241,86441775180659589822799886),(1242,1094503917638443174),(1243,544999333499224152),(1244,111225898316013242266624048),(1245,1020099165956288421698866642976),(1246,1139539913509036205),(1247,11437526296992653131814),(1248,2454431560583041301546289728946210),(1249,1134992874514653275),(1250,14020088512500382261301),(1252,14295441555),(1253,95667175825457),(1254,4612231017210527285304),(1255,2629947),(1256,725165861937872960),(1257,309517654397566396361548759069),(1258,1581086),(1259,3514721),(1260,3481935),(1261,12765709902292852490266),(1262,9150566928848098377817),(1263,2914918847612801204241),(1264,13873608934620693921833),(1265,3383643),(1266,2892123),(1267,2842939),(1268,2580767),(1269,864771402066083904),(1270,1008886590141939808),(1271,124806650757288),(1272,127007553347786),(1273,28186771550),(1274,8264979100320718872634),(1275,120410416455834),(1276,16711614569),(1277,8634112159971199967296),(1278,2629943),(1279,94909679945351480543248443),(1280,3416445),(1281,120410080493651),(1282,14315123807345938333762),(1283,120406859243667),(1284,139104933011640),(1285,12765628834750780792858),(1286,864778000075071521),(1287,2580791),(1288,1139547611231699122),(1289,1094504467595583658),(1290,8486321992267675230262),(1291,3416411),(1292,114363102470286),(1293,139104933011688),(1294,16644571265),(1295,2744607),(1296,4929066279031579845472555744329754),(1297,16644833409),(1298,16712106041),(1299,62871780463815627174445190),(1301,120410617798795),(1302,1134992872366907451),(1303,30225285546889652440727562),(1304,8486340029205837258813),(1305,8929061886975671803965),(1306,517282369375258673271751436169384236122146),(1307,1117012564959494239),(1308,1612355193964904486),(1310,1053929182612791326),(1311,1657391190574424112),(1312,8633787858466026315806),(1313,1035948325114331336),(1314,8634085096041432768608),(1315,7416311777694326096017),(1316,11585118263981107462170),(1317,8486340030308973068315),(1318,4722789838828884639758),(1319,3481969),(1320,2028466290842674116885172300431366),(1321,1139547610627539144),(1322,138554371612844),(1323,123159598211216),(1324,12064621012759039246370),(1325,120410684883144),(1326,3039543),(1327,4237315833064303522959802078134545244209348674),(1328,113812742193233),(1329,8080619762471717273746),(1330,2028404386284037923462673126735878),(1331,2028404384168011861222355525255174),(1332,1896078671618916402),(1333,9298275992726473170974),(1335,936862532081139847),(1336,13651153631026661179442),(1337,1116998270905163831),(1338,139104932765865),(1339,16980582581),(1340,1058466322848465038),(1342,309517956149306867213540851746),(1343,96718788480624496352821280),(1344,8043492043707663343646),(1345,1139544312092729548),(1346,73148498570860252624437448),(1348,15200693613226860347424),(1349,16980541501),(1350,16979501117),(1351,563008784273490000),(1352,7084261359569871495198),(1353,1657384043413250121),(1354,13651108582383788974135),(1355,1657393389329047629),(1356,9298140884736309698590),(1357,16980082805),(1359,1121523315976298665),(1360,16980476085),(1361,11585073225236054728730),(1362,4612109392530448449568),(1363,114363102224523),(1364,8670956118424497135763),(1365,139104932765884),(1366,38689094508320405579890717),(1367,98967590625448),(1368,12886204480),(1370,123708951322774),(1371,133605361270938),(1372,123709286514833),(1373,3449191),(1374,127007486197902),(1375,114363102093451),(1376,116562125750471),(1377,7084252354570109820987),(1378,12885426206),(1379,5030488239637206808193806773780510),(1380,14094131347),(1381,1058460275534078091),(1382,16710967353),(1383,15638208713),(1384,864790646137094288),(1385,13208386729564038815782),(1386,123709286867094),(1387,10403102867),(1388,7748497287308752535616),(1389,120410617815247),(1390,136905574105288),(1391,129207314800794),(1393,136904768422005),(1394,16980475965),(1395,73148498570856949995421830),(1396,1135043460975263849),(1397,9335169527061300281544),(1398,1765440743427858438),(1399,316941969755170267668999782422),(1400,16309248150),(1401,129207314784410),(1402,133605764063437),(1403,1058466322915647686),(1404,16712106153),(1405,1008919575893114961),(1406,133055538430150),(1407,15101231311),(1408,12987070831177366765585),(1409,28455207006),(1410,1135036313881641130),(1411,4722803383716721393696),(1412,15101173963),(1413,5111781311528204660937307819016248),(1414,74960116241692341310070841),(1415,120410281820299),(1416,127007620407462),(1417,1099011915513651410),(1418,1292566082363932698),(1419,16980541613),(1420,1053962723422486732),(1421,11585118260681968443421),(1422,11806479192865420607517),(1423,123709354000541),(1424,7505387856700126030729720984199195),(1425,2596457946921700691196017059119164),(1426,1098995420422660244),(1427,1630371791766306890),(1428,7018293144695921616952871096942618),(1429,11584848044704326213661),(1430,13355924648408021327914),(1431,1089984369185931345),(1432,86441664356061815668711446),(1433,7785453852792479875210),(1434,30225396254380090508771338),(1435,133605831123122),(1436,13872528070710125191224),(1437,16309248135),(1438,1139539913509298381),(1439,139104932765880),(1440,136903225057464),(1441,126457931743432),(1442,1135036313881682090),(1443,247604330274300416515931127814),(1444,123705595469969),(1445,96718788498638895130804256),(1446,38689094625413994817773590),(1447,27918336094),(1448,11437499272096421175318),(1449,827042477460491789297842208840),(1451,10671554584),(1452,4722929496601989464156),(1453,136904767873081),(1454,139104932503705),(1455,15200693646216236204092),(1456,14094090311),(1457,4722789838828884672534),(1458,927840490828922958),(1459,1121529913314812104),(1460,1843281),(1461,8707921672962785788108),(1462,981870484633411611),(1463,15101075609),(1464,708167594684214036332414230542),(1465,139104597057693),(1466,8265123242997524987979),(1467,4464548966684787605536),(1468,13208990287230585815110),(1469,1008905284121591904),(1470,4464548966684519170080),(1471,4464535439940503601184),(1472,15906644173),(1473,711654509138894875),(1474,4722789854223926706202),(1475,4722789853673566847002),(1476,139104933011692),(1477,139104530301141),(1478,119860593147999),(1479,6862891406993494630427),(1480,1008885483583037465),(1481,1720455),(1483,1630361895557636173),(1484,1035926881885814886),(1485,16309248154),(1486,932356186828890247),(1487,28455182430),(1488,8634058125577939419334),(1489,86441664356074460052430873),(1490,10884029392041627942946),(1491,94018513068170),(1492,130307229122760),(1493,111228259737975697131274320),(1494,837769598330101899),(1495,122408351372412926619615298),(1496,1612355193965133894),(1497,123617277192009961460531234),(1498,136904701657257),(1499,2434178864865468816027776591470626),(1500,123315045737123898500644930),(1501,1058470171944280203),(1502,1324114368224616471),(1503,8670956117324985655441),(1504,114363102445583),(1505,252569993078367505851036745734),(1506,1914089222441812010),(1507,136904634335349),(1508,539779337260333621221463228444),(1509,129207314800787),(1510,2535600814892773518725530872250402),(1511,299611716231621605807499042822),(1512,127007821758614),(1513,1058466322915647623),(1514,117570471193471488694116358),(1515,1139539912234213546),(1516,3514715),(1517,133055538405577),(1518,1098995421160906905),(1519,563008783870836778),(1520,4722722284834474115089),(1521,1139544311555596466),(1522,1843233),(1523,9150404794861318774800),(1524,15101198369),(1525,517286689427102108695301729244003095109658),(1526,117570471175457090184601610),(1527,792729752825872427),(1528,792729751214448679),(1529,145657470096019569166547312004427082432546),(1531,16309248202),(1532,1666466566462398514),(1533,139104933011644),(1534,14698102867),(1535,14697521179),(1536,1053962723422511310),(1537,1693419988130259000),(1538,14698496027),(1539,940873120095320660024565923891),(1540,34458075586179676921987095),(1541,16616688732437931716369072554770653190),(1542,581655),(1543,108211921663782136115421222),(1544,139103993151661),(1545,1666466560019808338),(1546,8560329705972183711912),(1548,1824007332746125330),(1549,4125806661722910743014263376384913609589063714),(1550,549957784193497929607120731413282958934050),(1551,59485062437019639940388342522091995207),(1552,297135835857880420980431011864),(1553,8264843959342521901081),(1554,981871590654828571),(1555,15100797085),(1556,76170370280882236046180384),(1557,15503450247),(1558,9150404801458388541468),(1559,9298276025712023183453),(1560,1139547610627612876),(1561,960671696029278924051612762146),(1562,14955417426364607916704153666395979791),(1563,113259362132049),(1564,1062978719373934731),(1565,16711065657),(1566,38689463510759173253365792),(1567,133056410894537),(1568,76170997623344365080494214),(1569,6604510890821396422682),(1570,38689205319406831163146266),(1571,12322848430735546228806),(1572,20771215915288153484462613428554760226),(1573,1666456664415027250),(1574,6863008500583537827867),(1575,7563885732483294199953),(1576,8080601732130087682126),(1577,38689869402176441069002778),(1578,9150512902143969075257),(1579,1499230),(1580,203417369329699),(1581,9298212975316300472413),(1582,136904701657289),(1583,864778000343506977),(1584,120410080534685),(1585,931005871429762087546587136056),(1586,13289054361),(1587,15503794326),(1588,15503401095),(1589,1094504467595583690),(1590,129207314391179),(1591,8296297847302072272189060790108192),(1592,708177872841491411418101317646),(1593,579393721339288561628003860520),(1594,15101141191),(1595,15101075613),(1596,864774697848676383),(1597,7600923336364719194145),(1598,111838108835827811588194388),(1599,4722803383716721328160),(1600,9150422813660022513722),(1601,4722803383716452884512),(1602,6775141880085588885621298107613254),(1603,62871706699349633019265160),(1604,11806479223652350386217),(1605,94904698711896048877920306),(1606,9298140900131283918875),(1607,940873120095347681622732800057),(1608,679959),(1609,1103514965116666063),(1610,8043618117555973234715),(1611,8043618171433854951451),(1612,13651113095329265180691),(1613,708167594684214036332414230550),(1614,4722929496601922355292),(1615,8670987639219748421766),(1616,8486367051903113371681),(1617,58034269170230913495998497),(1618,62871558931738411075223692),(1619,262473514573395310948597170191),(1620,14698127507),(1621,1302622),(1622,7084401006901038776476),(1623,58035080944080237218766879),(1624,9335151485171711508636),(1626,1089990967195222111),(1628,1035947771666677855),(1631,1013430326843285711),(1634,1139547610359128159),(1635,1704031),(1636,16309198998),(1637,1094498418536603798),(1638,1139547610359275727),(1640,8523332624589384106118),(1642,15503999111)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15441ba83731989 0x2241348b8d0ace 0x15045d54373806a 0x9c3928395149e) (w 0x16fc1d78abd06e2 0x137c33d867f0b9e 0x1a1c10b83e31926 0x331c2a8848f08e6)) (q (w 0x2e34044826906e6 0xcd21b8c035146e 0x197414386231516 0x44435b89770692) (w 0x8942fc87ab0f46 0x1a1c2e285cd0b9e 0x60c23981e5196a 0x16442b2855102fe))) (q (q (w 0x331c51b83711972 0xd4044826906e6 0x21fc3f687aa8223 0x173c1a783af0bf2) (w 0x135c266867b0cfe 0x44423181830d0e 0x5fc1b88cb90b22 0x15440a68473146e)) (q (w 0x2e340448269198e 0x3dc6624111806a 0x11cc24785510222 0x2e341348373198e) (w 0x300201ac089006a 0xd42588cc715b6 0x121c541814c81ef 0x12c44cd80bc8223)))) (q (q (q (w 0x154205ec0f7006a 0x1d945b38a3702fe 0x331c245814d094e 0x2f40448035171a) (w 0x331c247834081ef 0x5fe05e8b8d0112 0x15441c481830301 0x21540bf80890d0e)) (q (w 0x2d9c51b859101ee 0x53425387651972 0x2e3466384730916 0xd60448035017a) (w 0x31ca05ec3970a69 0x5dc28640f78ba2 0x31020bbc03509b6 0x2f401a417f83ba))) (q (q (w 0x5fe0ea817e817b 0x1fc20c0c39112a1 0x18520f2c8c10bd6 0x2ff45384269872e) (w 0xd26255899a8683 0xdc6468831b1175 0x2b521b9c44d0b89 0x5ec0bb850f094a)) (q (w 0x22401a888b02f2 0x1a1c13440bd817a 0x2f42458487006a 0x22f201accc70112) (w 0xd4563408994e6 0xa401384de817b 0x64c0c487e68053 0xd4095850082ef))))) (q (q (q (q (w 0x37c179814282f3 0x234c40b87f304de 0x60c0dd81b70372 0x1d8c0bc4143806a) (w 0x2e44431417b92da 0x242a0d2c1a51042 0x65c47a41bb98f6 0x65c47642699256)) (q (w 0x9a4434437590c2 0x21840c4884084d3 0x20640c2885a86ef 0x63c40543919076) (w 0x137643888ec8763 0x288229ac035160d 0x32aa29bc0351886 0xd45524539806a))) (q (q (w 0x17b601a8c568bd7 0x2c1c3808a01191d 0x2462305c035169e 0xe24000437586ea) (w 0x48429b4615806a 0x7ac16a453786be 0x30c3ee464d85ee 0x19942bf86188d0f)) (q (w 0xec60c483b08de3 0x2c9a37bc47d1211 0xd40004703881e 0xf861f089ae8003) (w 0xd4044872b1179 0x210c0c488628e1f 0x1882392cc5f11de 0x1de626d87b10186)))) (q (q (q (w 0x1c1601a870502dd 0x1e4606780eb0219 0x1a9a3cbc47d10bd 0x18ec16c479b85fa) (w 0x1eb65c183368f47 0x20ba3d9c2ad0755 0xe441d8880d0332 0x239c1c788b88723)) (q (w 0x1ed624d8b608763 0x16323e3c38f0001 0x24c23e4c3e903f6 0x1a6c47d47d58faa) (w 0x6743f447d98d1a 0x65c436419d905e 0x65c42b47dd925e 0xd40be47ed918a))) (q (q (w 0x2156540886882fb 0x6723adc9ef0eb5 0x7a4130417782ee 0x5cc16a826300da) (w 0x1ca44d387070756 0xd40b7419d806a 0x5ce01a817282df 0x151a2a5c0350a95)) (q (w 0xd40b84547806a 0x5d601a817482e3 0x140a438c0351359 0xd42804503806a) (w 0x13fe01a84fe8a03 0x15122a4c0350a91 0xd42824545806a 0x21fe01a89ba8a0b)))))) (q (q (q (q (q (w 0x117a22ec03508b9 0xd422d445f806a 0x118601a846088b7 0x2c8a441c0351499) (w 0xd44e6488b806a 0x22e601a8b309153 0x1caa3e1c0350f85 0xd44c4472b806a)) (q (w 0x214e01a885292a3 0x27ca344c0350d11 0xd45a74957806a 0x1f8601a87e092bf) (w 0x32124b1c0351605 0xd45a94977806a 0x262601a8b8692f3 0x2e24cdc03516c5))) (q (q (w 0xd462340b9806a 0x26b601a89d29347 0x25fa4c8c0351321 0xd4547497f806a) (w 0x8ce01a8232935f 0x3ea333c0350ccd 0xd455640fb806a 0x271e01a8c7e9377)) (q (w 0xff24dbc035136d 0xd45ac43fd806a 0x274e01a8b70939b 0x2e123cec0350f39) (w 0xd45d149f3806a 0x28a601a8b7e9443 0x2dda51bc03516f9 0xd45cf4a3b806a)))) (q (q (q (w 0x29b601a8bde949b 0x1e92539c03517d5 0xd44b447a5806a 0x29ee01a8c4492d3) (w 0x314a098c0350261 0xd415c4a81806a 0x2a1e01a8b0a8573 0x32724cfc035133d)) (q (w 0xd464d4a8f806a 0x266601a8998953b 0x320a552c0351651 0xd409a4aad806a) (w 0x2ace01a8b4c826b 0x1f8201ac0350279 0xe2445a413d97b2 0x1402570c8f7158f))) (q (q (w 0x2e3a581c6cb142e 0x5ca583c16f12da 0x10744f84b0b80e6 0x159c24488b69647) (w 0x2594c3e30852 0x21aa598c26304c2 0x10ac5944b4d872e 0x2d3e01483949653)) (q (w 0x5725a9cc0d08bd 0x32442824b5580c2 0x21ac1cb88b496b3 0x1394275873696c3) (w 0x13ae1e6845e89cb 0x2d8e4a989651695 0x23325b8c5ed1199 0xe340654b778726))))) (q (q (q (q (w 0x1522065c66905d2 0x16a2174c4750a2e 0x4740b845a99022 0x2dfe06d86ac96fb) (w 0x2d825c2c2110f1d 0x1a225c3cae1032e 0x5d60ba8b8d934e 0x28d25c7c12b1241)) (q (w 0x1a244a887290f9e 0x1b0251ac69106ae 0x6245b046c180fa 0x2e1c4968b491096) (w 0x257a5c3cac711ee 0x64c5b04b919402 0x2b1c47b8b87100a 0x20a40c78b4c970f))) (q (q (w 0x22d456388f7170e 0x2d363b6852a958f 0x1fd25c3c2450d5d 0x1ba42384b9588fe) (w 0x4ac08f836e8dd3 0x7f623f81fc86df 0x5c23b1c7630a09 0x23ba3a8c751134e)) (q (w 0x2bfc5cfc6990d36 0x2eae34d88f69747 0x2f7e15e869b131d 0x2fae3ec8c110cfe) (w 0x2be43348b1717bd 0x2e8c3ec86470cfe 0x1a6c4694ba3943a 0x2fd634d883a97bf)))) (q (q (q (w 0x216a5fec69b11d9 0x1a6c40c4c018d36 0x92c1218338982f 0x22615680889883) (w 0x23aa600c3971801 0x1542621cba30d36 0x20cc3fa4c458372 0x19a457c8bea988f)) (q (w 0x314e47a840917d7 0xff462bc5ed1179 0x314a62fc767134e 0x12442f4845b0c8e) (w 0x7f436787f513b2 0x135c06c83cd02de 0x11cc50e87d909b6 0x2e7c2a881830a9a))) (q (q (w 0x2fac50e46cf823e 0x124427c81c293b3 0x27643248647131e 0x153450e87d91822) (w 0x28224eccb9f0aa2 0xf3457e84df0212 0x12443fa81c303fa 0x287427a81670fb2)) (q (w 0x5445cf85510a9a 0x10244ec41fd823e 0x13d45d18aa50a0a 0xb7c0de8c1718be) (w 0x1b3c24d81fd052a 0x2e8c3ec8151023e 0x15442a68a1d02ce 0x88438c41fd973e))))))) (q (q (q (q (q (q (w 0x2bf45048a1b0f46 0x1e9c20783cd11ea 0x287427a87d913be 0x2c7c0c1854d08e6) (w 0x2fd40dc87f51746 0x8865cf855103fa 0x2fec5ed8ba90d01 0x2fd458f822106de)) (q (w 0x19bc27a854d03fa 0x2e7c50e8ba30fb2 0x2c2c50f845c83fb 0x2b543fa80d900e6) (w 0x153423984a50922 0x102428685510306 0x7f45fe8b9f0a1e 0x70c09d89ea8443))) (q (q (w 0x12a207ec0f301fa 0x55c5ef867f050e 0x126c5cf85510236 0x2f7a08dc7d90a12) (w 0xf2c0a3860f050e 0x19a45a089eb0c46 0x46c0e1810901e2 0x1ebc26f80fd117a)) (q (w 0x1c2c3d386cb079a 0x12945d584910fea 0x14243318bf70936 0x11cc5fe8167143a) (w 0x7f42a881830a9a 0x3f61108117173e 0x16c2838ad909b5 0x7f45fe822101fa)))) (q (q (q (w 0x3f634d80011802 0x1c2a08dc2990cc9 0x11720a3c45d143e 0x102408b81fd8ea2) (w 0x183a110c5090a1a 0x1d8c4a942959922 0x3f4621436f8256 0x12a64a88a8881fb)) (q (w 0x1b3e1d389510e3d 0x23bc46d88931085 0x2c1c46c471981fa 0x111c5b54751953a) (w 0xc9c4ab47a38b8a 0x293c4b147a78c1a 0x276662a88ea8fb3 0x26e24efc26f0bf9))) (q (q (w 0x26e64b184a9149e 0x257a29bc51f0a6d 0x7342de45138a26 0x61c5f04a1d8392) (w 0x2a26067815c943f 0x2d7a54ec79512c5 0x2b662e8868d12a2 0x11b4237841d0ee9)) (q (w 0x12142a44775934a 0xa9c05886a89683 0x1c1c1d382d105aa 0x1a2413682670e52) (w 0xa9c3544b5f8952 0x2e7e23e854a8d53 0x19fa5d1c6090a09 0x173c3304bab8c92))))) (q (q (q (q (w 0x1d3c3f046618c46 0x7960f288bc97b7 0x19e25efc40f0a09 0x26a44764b919722) (w 0x2ec447949a981fa 0x641138a6697d7 0x266c0b883390086 0x257c38687e10d6a)) (q (w 0x10400e86aa94cf 0x51a5fac95912e2 0x11dc39b414780e6 0x14a44e34bfd88f6) (w 0xd5c5c8468f8d1e 0x273631289cc9723 0xe9c132826b0f35 0x303423042658752))) (q (q (w 0x118636487491616 0x257a0c4c1891125 0xddc476479b81fa 0x2a7654e85bc86ef) (w 0x300647282f511a5 0x305e07e84a910b5 0xdde46c83771351 0x2b624d4cc7911dd)) (q (w 0xa1c4c44c4386ae 0x315634687e098a7 0x27f65a889fd1695 0xee41de85b71201) (w 0x24fc0f68b7098bf 0x31ce1a8874496e3 0x238c17a8a290e02 0x21ac1c4838f11ee)))) (q (q (q (w 0x240c2408737072e 0x23345638895126e 0x31e64a584e309d2 0x25144b089af1299) (w 0x27241e5831d0892 0x11bc55383d90e86 0x2e3c4c44c7b88da 0x17402c8a650a1e)) (q (w 0x26944e48743007a 0x20a4130822518f6 0x30f43e1826304ce 0x21c56389371206) (w 0xe5c435838f11c6 0x252c2c888f705ea 0x3f42b88b7103d2 0xe4c46681eb0712))) (q (q (w 0x2b1c63c813496e3 0x2dc4466894b05ea 0xe2447b80fd0726 0x3c43e1882896e3) (w 0x2b1c3dd834308e6 0x248408b86de971f 0x1c0236fcab30e0a 0x1b7c5f686a706a2)) (q (w 0x26944e48743007a 0x2b1c44a89371206 0x23341c488f701fa 0x21ac1c788e30726) (w 0x26544b146df872e 0x1c1623783cd1472 0x2dc43e188290dbe 0x30f41368267010e)))))) (q (q (q (q (q (w 0x2b1c1c988cd05ea 0x23dc4a5859101fa 0x123c2a646df8712 0x1b7c23987048e87) (w 0xe2407e808716e2 0x2e3c4a58743125a 0x252c17a8743125a 0xe2447b8393119a)) (q (w 0x4ac31885048dbf 0x10a40ce89210ece 0x159c20485c301b2 0x24fc10b8abd05ce) (w 0x2b1c4a582f50dbe 0xe2447b80fd010e 0xe3c4718393119a 0x1412318c39710d6))) (q (q (w 0x1b2c3b28a170936 0x364490896d0256 0x2af417384091652 0xe3c4718087158e) (w 0x2482365c39710d6 0x253426687cd15b6 0x269449682df15ba 0x2b1c239848d091e)) (q (w 0x25b40958b588dbf 0xb7c621894c8e0b 0x28c20e89450796 0x2b7431187051242) (w 0xf642368409158e 0x285c4d3870588de 0x1b2c36f895f0d12 0x23dc07e80870c62)))) (q (q (q (w 0x21ac1c788e30712 0x1b2e0008631872e 0x185447b870516c1 0x257c3448a17134e) (w 0x238c2a6892d0d32 0x2dda36fc46f07c6 0x23dc13788b51452 0x201436f894b0c2a)) (q (w 0x18d2365cac70d96 0xd5c5c886750992 0x24b236fc9510f9e 0x11cc23e8b2f0fc6) (w 0x28cc34085cf0bfa 0x25a44a6879f069e 0x2b1c48985eb12a2 0x1c161cd80fd11c6))) (q (q (w 0x49c1c98bed1199 0x1b44418171116a 0x11cc10886cb0d4e 0x1a042e785fd0bf6) (w 0x269c1a7835306a2 0x12a44b4894d0f3e 0x240c2f589510d12 0x21ac5638895126e)) (q (w 0xe6c07e88e30a72 0x2fd449646cb8e0a 0xbb441481d91692 0x225449b890305e6) (w 0x1a9c5f6872a8e0b 0x1c141d38351065a 0x48c287884b0812 0x240c08b811d024e))))) (q (q (q (q (w 0x21ac5638895126e 0x1d3c4a8871f0a72 0x1c161cd80fd0fc2 0xcdc3a1c35103b1) (w 0x38c03a8a650d56 0x269c4cd817101c2 0xe6c07e86890d6e 0x4ac38289208ecf)) (q (w 0x240c31889130ece 0x21ac5638895126e 0x20141c988cd0a72 0x9b41378267116a) (w 0x5c2318c8e30d96 0xbb417883531816 0x12a44b489a701c6 0xe6c07e86891106))) (q (q (w 0xcdc1a886a68d97 0x30ca382c16d17da 0x1c144cd872b17aa 0x3f434486b714ca) (w 0x12945e847058736 0x129458c476789b6 0x1d403b87048f87 0xeac365835305e2)) (q (w 0x3f44a8871f0752 0xcac1d346cb8736 0x3f4103820d05a2 0x18c457047cd8736) (w 0x2be21480ae8c63 0x321a046c6ef0119 0x30450346ef888e 0x13ae27584de900b)))) (q (q (q (w 0x291a414c0df1565 0x2c7c24a484b8366 0x22566408b9e90d7 0x2336137896b0e15) (w 0x26a23d3c5590f4d 0x208443188e3831e 0x29144944903941a 0x217c350886e9227)) (q (w 0x22b448f492190d2 0x24b626684b8915b 0x2a6443149378cd2 0x251661b8afa927f) (w 0x252e0c1809f0809 0x22dc55e842d0acd 0x8d611a85c692d7 0x233a4d4cb8d12a5))) (q (q (w 0x10245934a078bda 0x28ce0dc8316941b 0xfbe1f783f30bf1 0x2916238844708dd) (w 0x11ba523c11702b9 0x1e9c47b4ac7810e 0x1e9e07e88f511e6 0x1f0a47bc4a50a19)) (q (w 0x1fd23e1c491091e 0x5dc41d885b030e 0x186631d861882ef 0x238a56dc61501f9) (w 0xf2454148e38202 0x2b863488b4a9507 0x2e7a57dc6991681 0x28ac1504b198d32)))))))) (q (q (q (q (q (q (q (w 0x22ae51588aa8543 0x2d9a34bc6970d89 0x3143e846c5878e 0x28ae3488b628fa3) (w 0x27f236bc1c90dad 0x1a3454749fd8d22 0x1a6e34d8c3c951f 0x4d2435c3c710d5)) (q (w 0x3f438741358d3a 0x182e34e860a8e1f 0x1182543c693150d 0x68401a446180e6) (w 0xe6c07e83a8806b 0x267e349899e8343 0x2e42345c68b1399 0x1a6455649cd8d22))) (q (q (w 0x21ae1e4886a8d33 0xd2543c653150d 0x2a4442b40358d3a 0x446088854c8d3b) (w 0x11b2548c9a50f75 0x175a3bfc95d0efe 0x2db464a45d786ba 0x26b62e889ac92bb)) (q (w 0x24645ba812b028d 0x4e441c414788aa 0x2ab627a85290a1e 0x1bc20a3c1470ff9) (w 0x308c41046f18c7a 0x126c2804b298336 0x207c06f88c28a03 0x52c0278164965f)))) (q (q (q (w 0xc0c472404f829e 0x4ac46b414b902e 0x2f7a5a0c85f1212 0x20a446d4b4b8256) (w 0x218c48c88c51042 0x8ee5d6823a96b3 0x274e4e98c9702e1 0xa7625a829d0c41)) (q (w 0x236a5b0c053029d 0x218c485892b028e 0x2d8e49f89c6828f 0x216c469896d11d9) (w 0x2d9e3f089690d6a 0x2dc60c181610e49 0x5125bbc26f1371 0x516511892f12ce))) (q (q (w 0x21b23eec7dd11f1 0x300445d4a238d3a 0x219c59c886c971b 0x2fec12b8b88971f) (w 0x2e7e17a8ae09723 0x20a440e4bad9246 0x217c48488c111ae 0x300613787e897eb)) (q (w 0x2d8c4314c0b90b6 0x1fd436988d296c7 0x1b4e07e88ed11d6 0x216a611c26f12d1) (w 0x146448b46d38da6 0x20e41b388e69867 0x13c0af4367945a 0x57e6198908809f))))) (q (q (q (q (w 0x9462e282510b99 0x139c27782ff0609 0xd5c143894c85ff 0x2182c3390676) (w 0x11f4475433b937a 0x3040ea8620929b 0x10bc26d850d0f0a 0x28b65fb84b11726)) (q (w 0x151c2a584791771 0x10f412486a69867 0xea41d3820d0cf2 0x30f611f86d6986f) (w 0x31e619b8335008e 0x1eb641783550f59 0x2632116c3f50459 0x263dc27504ee))) (q (q (w 0x160c0654c7f8122 0x3cc18a84df09b6 0x320e3e388588197 0x23d44658a7f128d) (w 0x23cc59c88f894ff 0x3f44a887c10952 0x4f609e8a0a990b 0x4321a5c5d10695)) (q (w 0x20e215fc113057e 0x2db446c811f1706 0x2c0e581816e823f 0x2e0e41f835511d5) (w 0x321e40f82f311d9 0x2332647c05708a5 0x64c3f848cd8326 0x31344614c93917a)))) (q (q (q (w 0x21344db8846989b 0x258c3ca85b6992b 0x3f447688f5081e 0x277e23f89de992f) (w 0x27c635c8cd113e1 0x20ea60fcc1f0aed 0xbe41818837070e 0x245434c892e9937)) (q (w 0x326e64d880a993b 0x32ae21c84410b6d 0x32ce10882090af1 0x282426582bd0eb5) (w 0x156446f475b97f6 0x28544654cb591c2 0x32de1c788d2942b 0x3f434489a712da))) (q (q (w 0x22f406f853b11c6 0x2d4465b4cb99032 0x194265bc0df0e0e 0x10a405187f50cc6) (w 0x152c239894d10e2 0x32e44768cb70efa 0x22f447c84ed01fa 0x206429d88e30112)) (q (w 0x3c44f548718002 0x1ec00048e381d6 0x32e60458000996f 0x32ee0c185510e49) (w 0x1d6a65ec0870001 0x324c42b475b9722 0x324e21685409723 0x1e22660c12b0a09)))))) (q (q (q (q (q (w 0x29ba3c4c92b1226 0x15040004a6f804e 0x331625f84a29987 0x10840318aa700bd) (w 0x273202fc07d157e 0x18e2f589c70bea 0x2b42507ca0f0669 0x195c2974abf83c6)) (q (w 0x1a6a568c6cf0a6a 0xd9c3674cc784de 0xc0432c8492999f 0x17c4345449385fa) (w 0x33464a887710a8a 0x1abc1c2835d1071 0x19d45d982ab1076 0x84441888450be2))) (q (q (w 0x17f41558b868be3 0xa9460e4b878cea 0x2e1c2e885dd068a 0x166c5dc8baf0be2) (w 0x21144db865b0422 0x1484312883d1062 0x25443e787c10f3e 0x17c63498957064e)) (q (w 0x334e1c382ef106d 0x27845c3883b0bba 0x13a429e8bb90926 0x1e7c3e087cf0be2) (w 0x20f4418884512a2 0x17c629086250d26 0xd9c1ae8cd31075 0x19bc41888451072)))) (q (q (q (w 0x334e454884c970f 0x29c416980b30941 0x1abc1c382a7106e 0x1e945d982451076) (w 0xc9c63e855b15b2 0x167434489570e0e 0x25443e0865d1672 0x2ebc50287810ea6)) (q (w 0x334c274853d1772 0x270c29085250be2 0x1a4c41e8831108a 0x210c42686250cde) (w 0xd141538c1c8be3 0x1a4c32e8b390b3a 0xda22cec5dd0c4a 0x124c1558b870652))) (q (q (w 0x1cdc39a871b0b3a 0x1f3c19385dd0bb6 0x255c3ce868b0f3e 0x20f4418884512a2) (w 0xda63128a8f0d26 0x138c27489510f82 0x17c4421884d0d26 0x254466880ee8b3b)) (q (w 0x1a4c42185f10b3a 0x262a077c84d0c4a 0x126c24e8841130a 0x12ec3c1855b0cce) (w 0xaac2ee83450d5e 0x20c4422879d0d16 0x2a3c4248693107a 0x197c32d82110c4a))))) (q (q (q (q (w 0x84631289b70d26 0x325410889510f81 0x84642686250d26 0xe7441d81bf0769) (w 0x19742ff82eb04c6 0x13bc2cd83f51016 0x20d21a2c34f0d26 0x6fc41d8367046a)) (q (w 0x202c33385570aa2 0xd141b484e7097a 0x1a2c3cf87c10b9e 0x212410889510f3a) (w 0x18943378693151e 0x20da108c0ef109a 0x17ac5148839071a 0x6fc3f3883b04de))) (q (q (w 0x3bc2a88183037a 0x15f441f41bf909a 0x37c16a8b0b03d2 0x6c40e0882f0fce) (w 0x25e441f41b18306 0x1cfc39b848f0876 0x2ddc1ee87450fce 0xb1c0d8883b0f66)) (q (w 0x1c7c41e8831108a 0x1c1c3f0874f0d6a 0x211c27784e70d12 0x1f0432e858f1672) (w 0x60c312869312a2 0x202c2a684730aa2 0x6fc64d88a90422 0x333a0d8c0ef109a)))) (q (q (q (w 0x20dc1c3883b071a 0x326c2a881830362 0x21343378693037e 0xc5c39240ef81de) (w 0x21ba0d8c18302ee 0x22fc53341bf935e 0x72405882cb118e 0x27cc4cd826b054a)) (q (w 0xd5c2f586cf0262 0x14e443642118d22 0x200c13788f4846b 0xc5e52283ca84d7) (w 0x136c33486870c3d 0x93a1a2c4a70c7a 0x18ec30c861b096a 0xda606f896c849f))) (q (q (w 0x3e407a814103a9 0x3e62588af10a1a 0x2fea1c6c3990fc9 0xf8c18b424f849e) (w 0xe664f284fe862f 0xed63b284a7062d 0xd121f1c58909ad 0x298a1a2c4a70f32)) (q (w 0x3e625887c501f2 0xfd61e586f109ad 0x139e26b857f0ef1 0x135c273857f0539) (w 0x734596889089cf 0x4f448544ef8392 0x1ef436f413d9256 0x25fc3a286050afb))))))) (q (q (q (q (q (q (w 0x1e542e883590b72 0x2b6434486b7149a 0x1d142be458986ae 0x27cc0b482d28afb) (w 0x1ca4176827d15c2 0x5a61ab86890e0e 0x120c58d812b0a55 0x1db439b82871546)) (q (w 0x1a2435b87450afa 0x5a44e6843f06ae 0x181420885fa84fb 0xd642dc897f0b12) (w 0x1adc5268795149e 0xd5c56c84c90d12 0xd662e889cd087e 0x10fc1ac83f717e5))) (q (q (w 0x157c3d285fb05e2 0x1a243948a4d149e 0x27341ab8ad90992 0x85c48a43598ba2) (w 0x18043a785b508b6 0x13dc05b84a087ef 0x25041fb8611164e 0x241439b83f30b26)) (q (w 0x29343ca87e11272 0x1324346895f0f5e 0x17444e6835715b2 0x1e3a05bc75911ca) (w 0x2dc1df8b970ab2 0x273452687950bee 0x1a342e8857d0e8a 0x9b444c826711ca)))) (q (q (q (w 0xe5c43640b79272 0x159c05b89af04fa 0x430082871546 0x22641ac85890afa) (w 0x1a2435b8939120a 0xd5c56c84c90d1a 0x23944a385d1139a 0x2dc0b48234816f)) (q (w 0x2f5205bc8e50d1a 0x1c60b9816f00e2 0x17cc2fa8bcd01f5 0x5a61c7863081f7) (w 0x141211ac0af0c9d 0x2f64092899b0166 0x11044d5427d8fc2 0x266c19682d286b3))) (q (q (w 0xfce344870701be 0x1a3a0b4c1691169 0x17437443f788fa 0x2dfc272441188e2) (w 0x2b6415786ce8883 0x11c227bc7451766 0x23e21483e5011e 0x84a295c0731455)) (q (w 0xcb43954213843a 0xe6c07e899b0d9e 0xe1c1c988a4843b 0xe6e2048b20870f) (w 0x157e286849b0a1e 0x27fa2c4c5ed0111 0x1f922cdc1690962 0x189456c459d988a))))) (q (q (q (q (w 0x17c65ed85e88b6b 0x3f43678a8d1671 0x47440546059032 0x2da42ff4619988a) (w 0x1624302461f873a 0x3f430f46059056 0x1864540461f9032 0x17b413788150fca)) (q (w 0x19b42c7861f0752 0x2d5c406881905d6 0x3f44a8879f0e3e 0x202c137859c8753) (w 0x206407e81890952 0x162230ccb57101a 0x254438f86190752 0xea60b48be501fa))) (q (q (w 0x162613781930bd5 0x186632e83a30bfd 0x16721d4c3a9102d 0x203440c83910326) (w 0x2adc40f459d96ae 0x23342958409022e 0x20743f2871f08c2 0xbac57f8491074e)) (q (w 0x3f4332866d0c7a 0xea42ce8b57101a 0x153440c881706ae 0x124413787e488c3) (w 0x11842c783450636 0x1d6c416854d08e6 0xea42ce88171032 0x3f404486ce8637)))) (q (q (q (w 0xd5c2f683459032 0x2a0c2b0828e88c3 0x1f941378a288a57 0xe4c40a852b0922) (w 0xea42ce88190a9a 0x20b2295c31b1056 0x205c40c852b08c2 0xc6e409831b0b3a)) (q (w 0x20943e0859d0c09 0xe4c1a244618636 0x2064230882d06ae 0xd16000859d102e) (w 0xea41a286c515fd 0x12441c643458636 0x25421c6c82d08e6 0xe342a6452b81fa))) (q (q (w 0x205c40c86c50eb6 0xe3618d859d0752 0x11ec56c87450c5d 0xd2c54b835707ba) (w 0x11842c8882d0bd6 0x206c407838d1056 0x167440b88191046 0x1e7c38f831b104a)) (q (w 0xe362958345103a 0x99c03a86d70671 0xd5c1ee8c890e1a 0x20b43cd85eb1352) (w 0x3f4411882b08c2 0x207438f859d1032 0x207c095852b068a 0xea41c68827145a)))))) (q (q (q (q (q (w 0x118640b8b57101a 0x12441ab88cd0fc9 0x1b143ad854d105a 0x28b440f812b08c2) (w 0x206407e838d104e 0xea440b8b57101a 0x14ac1a2881d0636 0x156438140fd8f8e)) (q (w 0x1cc5a98b0a8637 0xe3630a80fc868b 0x28121d4c9a102d1 0x5a2230c5150a2e) (w 0x2ffc289452b8f72 0x23022cec28718a6 0x2452302c7f100e6 0xe32039c80700e6))) (q (q (w 0x18840b4461f81be 0x18be53283348c43 0xf4c39884170be1 0x2a7411589810dda) (w 0x2b6c4ab8abb081e 0x105e221861e8457 0x305a076c0ed02d1 0x288c318c85b1802)) (q (w 0x5f43e78c068c9f 0x197e56d895113e6 0x1a1e2a7847313c1 0x9d413b8caf18f5) (w 0x2b6c3ec85fe8d1b 0x1fa40c787e48d1f 0x68c0c9880c8d23 0x4ac52441a38d22)))) (q (q (q (w 0x1a4e5d888de8d23 0x83414382ed18f1 0x1b7e0c589ac8d8b 0x21b2376ca1302d1) (w 0x12c40b442938526 0xa5e14b81688963 0x5a230dc61b02d1 0x15840b4461d8c3a)) (q (w 0x159e30085668ac3 0xeaa309c61302d1 0x2b6c1d243ab95b6 0x12e630084b8874b) (w 0x151a2a5cadb0a95 0x18ec0b4454795b6 0x190632081688c77 0x197232dcadb0cb5))) (q (q (w 0x129c0b4465d95b6 0x12ae2558168894f 0x5a2257c4af02d1 0x2b6c2fe44b5896a) (w 0x17e656d85f88bfb 0x17ea33ccadb0cf1 0x2b6c33a45fb95b6 0x152656d85488ceb)) (q (w 0x5a22a2cadb0a89 0x2b6c1d3463d8c7a 0x17fe56d85fe874f 0x1efa378cadb1105) (w 0x2adc0b447038c02 0x159630085648e37 0x222a160c6010581 0x2b6c29a473f95b6))))) (q (q (q (q (w 0x1cae56d872a8a6b 0x2bba3c7cb8902d1 0x2e2c0b4479995b6 0x1ece54181688f4b) (w 0x25823dccaf502d1 0x180457e47bf8c02 0xa3e14781688fb3 0x25423f4c97d02d1)) (q (w 0x11440b4480b95b6 0x1a2656d868888a3 0x257a409cadb12ad 0x2b6c3f0483595b6) (w 0x20f656d89628fc3 0x5a2441cadb1311 0x2b6c4cd488b966e 0x2e656d80b8914b))) (q (q (w 0x5a2189cadb0625 0x180461f48a998d6 0x254656d8a5e916b 0x2baa3b0c6010ec1) (w 0x17940b449578c02 0x1f163e281688bcb 0x5a24afcadb1321 0x180419f47338e66)) (q (w 0x8ce56d8232867f 0x199a16cc2d902d1 0x28440b4466795b6 0x258e56d89ba92c3) (w 0x271a4becb3b02d1 0x2b6c299497f95b6 0xad615a81688a67 0x5a24c4cbe302d1)))) (q (q (q (w 0x2b6c4f947b18f62 0x26465cd81689317 0x29ca4cdcaf102d1 0x2b6c4b449a195b6) (w 0x26ae5fd816892d3 0x5a24d6ca0902d1 0x2b6c31b467d8cfa 0x75e56d81d68c6f)) (q (w 0x2f8216dc2db02d1 0x2b6c05e49bb95b6 0x270e56d8a7a817b 0x1be2098cadb0261) (w 0x2b6c63146f995b6 0x278656d8a80938f 0x2a1a15ccadb0571 0x180410b49e58c02))) (q (q (w 0x27ce5898168842f 0x5a24cccadb1331 0x2b6c559429b8536 0x2826665816893ff) (w 0x5a2508c60115cd 0x1de40b440c7818e 0x284e5fb81688ef3 0x5a20cecadb0339)) (q (w 0x2b6c0be41818302 0x5a456d853682fb 0x50e56d81428a6f 0x12a2174cadb05d1) (w 0x180454244a995b6 0x286e50d81689457 0x314a0c4cadb0311 0x2b6c5334a4995b6))))))))) (q (q (q (q (q (q (q (q (w 0x287e56d8a1e94bf 0x20a2532cadb16bd 0x2b6c449482995b6 0x26d64da81689127) (w 0x26e244acadb1129 0x2b6c13249b995b6 0x299e56d8a9c84cb 0x5a20bacadb02e9)) (q (w 0x180449b41118222 0x1e9e30087a6926f 0x144a1f7cadb07dd 0x18044b5451395b6) (w 0x233656d88cc92d7 0x175a496c6011259 0x28b40b445d795b6 0x29ce56d8c22945b))) (q (q (w 0x277a367cadb0d9d 0x2b6c5c749df95b6 0xc16300830494f7 0x2d9a300cadb1351) (w 0x132c0b449a995b6 0x2a0656d8c328997 0x2d8a541cadb17e9 0x2b6c5ac4a8595b6)) (q (w 0xa7614e8168950f 0x29fa546cadb186d 0x93c0b44a7f95b6 0x3e607c8168849f) (w 0x18a09ecadb0279 0xfd40b4406395b6 0x2a5e56d8ad087eb 0x5a21dac3b502d1)))) (q (q (q (w 0x33240b4475b8eb6 0x15f656d857c953b 0x5a21a4c34902d1 0x2b6c1f944e789ce) (w 0x9f656d827c87e7 0x17c227bcadb09ed 0x2b6c30c45f195b6 0x167656d859c8c33)) (q (w 0x5a2074c0e902d1 0x2f9c3fa41698632 0xccc11f81a08633 0xbb416586a706a6) (w 0xcce35b872905e2 0x2cb2065c0cb0cd9 0xbcc3674ab38ab2 0xd7c4d08338956f))) (q (q (w 0x42090c1210a3e 0x12a213bc27704ea 0x15645e24339855a 0x126c5a5451f907a) (w 0x238411988de9343 0x2b4e2c88ad295a3 0x1e9a0a9c48302a5 0x235a3d3c8bd050e)) (q (w 0x1caa56dc8db0d32 0x7dc2c54ae7850e 0x190c45e41f787d2 0x2bae1a789688c87) (w 0x190a019c033013d 0x61435f46438fda 0x190a0c2c8370332 0x2052321c4e11066))))) (q (q (q (q (w 0x23120c2c643030a 0xe2c45e81a7188a 0x6160c28643102a 0x215c0c885511189) (w 0x60c3218815030a 0x6143228b90830b 0x94c1c1418589c2 0xc8e15e8322834f)) (q (w 0x1b3a1c1c1171149 0x614468838b86ae 0x9bc25444e19176 0x31143f881850c87) (w 0x191663b88bd0112 0x1e7c17589f90bfd 0x9bc40583390952 0x1fc445e81b708e6))) (q (q (w 0x311463b85510a9a 0x1d241a24339830a 0x163c0f246bf8d92 0x1916221864483cb) (w 0x25fa364c38f1829 0x19c44bf47498a32 0x1fb608b8a028ce3 0x1c6240ac6cf11a5)) (q (w 0x1c8c1d347198da2 0x26b2391c2f50cba 0x2ef416849f985d6 0x180442b4aef85a6) (w 0x1d5a578c8bb1186 0x520c5c9ed0316 0x266a0cac9ed032a 0x30e3e2852b0186)))) (q (q (q (w 0x25f443b80c11335 0x12c4509850d00b6 0x4dc09d88768f8b 0x230434c88c495eb) (w 0xc9c4094afd830a 0x2c4e50b88349617 0x137464389fd1249 0x30bc49744dd91da)) (q (w 0x2cb617a83a693fb 0xe9634487290749 0x2b0e1b38ac311f5 0x2cde4478a011069) (w 0x17e259cc5d10a3d 0x1c9c1d54b3b88e6 0x2d4e0a9897e8e4f 0x2d5e242826f0bf9))) (q (q (w 0x1f45accca313d9 0xe642a44b5f880a 0x1f44d2846a8733 0x60c0ae817688d7) (w 0x1d8e095876296c7 0xed64b58b110769 0x2d8a3b1c76312d9 0x5724b5c053009a)) (q (w 0x236a5b1c05100b6 0x2d8a5b3c9190ec6 0x6cc5aa4b77836e 0x2b0c1b388d296ab) (w 0x2b0e4b788f886cf 0x11c423984090731 0xb6013802d14de 0xe664d2865108dd)))))) (q (q (q (q (q (w 0x194625384d5018a 0x6541c789ff10f5 0x364048808b110e 0x3c43288001018a) (w 0x27fc3e3887a94df 0x10b438e8887032a 0x3640788a6f08e2 0x29be32884d5018a)) (q (w 0x19ea5bfc5190059 0x184e30985bf8b7e 0xa7c30d86231909 0x2241308263157e) (w 0x262415b80e8970f 0x8f412d8223155e 0xc9430989bd170e 0x2812074ca1b0712))) (q (q (w 0x221448d88d900e2 0x323428c852511fa 0x257c26184d10d6a 0x1c64bf87e1114a) (w 0x36454380e9150a 0xea40128651034a 0xfb423984710056 0x9c52283cb0802)) (q (w 0xe3c35c84a709aa 0x17b453780ff0002 0x2a6401640e9818a 0x1ae2016c86310c2) (w 0x3142f680ff14ae 0x88e26a80e90fb2 0x20dac1b502b9 0x1340da423d9926)))) (q (q (q (w 0x136216847100a6 0x67c02681950e39 0x1bc4048404d880a 0x295c2378a2700da) (w 0x36411180f1009a 0x3a43ec84cf018a 0x29842fc404d89aa 0x173c2c8879f00da)) (q (w 0x171c3b7880b0de2 0x1cfa029c1d505be 0xd342e78409069e 0x45c43d85c70b9a) (w 0x227c28c8b0302f6 0x27b44438b9900a6 0x1e140ee81df072a 0x2e9c38e81db03aa))) (q (q (w 0x31424d80d901e2 0x14e26a80e90fb2 0x3643b18b7f0761 0x67e3e38b6682f7) (w 0x23620bdc0d902f6 0x41c7838909ba 0xb40bd88c31232 0x1024074849b01b2)) (q (w 0x14c07f802708e2 0xb626a80c50bda 0x5ee16f85bf116d 0x6d648c89dd12bd) (w 0x2b0c09a887110b5 0x41c783890112 0x152c3be89a701b2 0x27fc5a888568447))))) (q (q (q (q (w 0xe3c1c48c810112 0x1a24383800101b2 0x218a0dac1b50446 0xb40bd81b5033e) (w 0x9c23984710812 0x36402980ff0f76 0x31449685ed0936 0x13426a80e90fb2)) (q (w 0xdec035402d82d6 0x9c1bc867f075a 0x60c07f8903004a 0x62c5b98ca2804b) (w 0x94078871d13da 0x94078817e804b 0x3a4496804d005a 0x205a012c0c50bda))) (q (q (w 0x2782029c8590322 0x1ae48189d50256 0x5ee4308191103d 0xca4035834f009d) (w 0x1ae0bd819b0306 0x133c035838500a5 0x61406280251206 0x13543ec802d0bda)) (q (w 0x279c282405381d2 0x236c1a7812b1546 0x246459487c7009e 0x11c4204805310c6) (w 0x61401280ff004e 0x31424d802d0306 0x3a43ec84cf0bda 0x1354026889709aa)))) (q (q (q (w 0x7440ea85cc804b 0x29e42148027047a 0x9626a80c5004a 0x328c30883851165) (w 0x27b439e81730ab2 0x9c3bd871d10ee 0x31424d80d900da 0x1ad41938471005b)) (q (w 0x5ac45b87e11026 0x9425885670bda 0x13626a8cc309aa 0x10415480b50519) (w 0x229433386111642 0x232c50a80170de2 0x21d445f8877030a 0x20d43c98813064e))) (q (q (w 0x26041c788d480a7 0x1ae2de85b70486 0x4bc356852315f5 0x1ac48088031256) (w 0x15bc0e58289050e 0x202c3b886670c22 0x20d43c98813064e 0x2384175821c80d7)) (q (w 0xe241c7866d11ea 0x3a641384ed128e 0xe3c65a82e116a1 0x152c0748559104a) (w 0x2294020806b1226 0x5c07881a50de2 0x1c1c405877101b2 0x5e2b388b70d12))))))) (q (q (q (q (q (q (w 0x7741c4827904c1 0x14c00b81d103b6 0x423784730802 0x204c35a8327005a) (w 0x31424d80d90fc2 0xfb420484f509aa 0x22dc252841d0796 0x159c026842b02d6)) (q (w 0xe6425885ed004a 0x5e25284d5018a 0x188c51e887310dd 0x29043c986670b6e) (w 0x5c4348867106a 0x1074215816b116e 0x12c42b3804d0812 0x21ba00bc0250936))) (q (q (w 0x1ba2016ca99151e 0x1354062871d004e 0x1a72026c025002e 0x25844368a7b13aa) (w 0xb440587c10ac6 0xe24511405390d2 0xb4c1758001135a 0xb4029806b84f6)) (q (w 0x1c1c431886901b2 0x9400b88570d12 0x1ac30d402d8bda 0x11c2029c85701b2) (w 0x14c54c84ff0812 0x135424d802d0c46 0x2f642b1886110c6 0x17b434487070fc2)))) (q (q (q (w 0x320a016c025002e 0xb45208611050e 0xc9c24d804d1972 0x17b442b88671026) (w 0x2c4418b402d804a 0x13544f8816b169e 0xa941988020809b 0xb5416b80b508c2)) (q (w 0x2f64383850509fe 0x155c3f0868914ce 0x10241f68401020a 0xed455e831703d2) (w 0x218c42e88650936 0x13463f84a710c2 0x5c06280d9094e 0x9443485ed10ae))) (q (q (w 0x8601684d513e2 0x21a410b8a53037d 0xf242b3876108e6 0x1f642b385850b1e) (w 0x135401689f10042 0x22ea010c017004a 0x872016c8c30ec6 0x1d8c49188ed05ea)) (q (w 0x234c0ce8688809b 0xb6016804d171a 0x80a026c11f1149 0xac1c78053827e) (w 0x1341c4872480d7 0x16c5aa805300d6 0x2e8452b807d08e2 0x364244802b01fe))))) (q (q (q (q (w 0x159c06280210bda 0x1f6426783c9004a 0x1c92015c01709aa 0xb2026c18316c6) (w 0xe24204804d15ba 0x404585410822 0x1d84010849b01b2 0x1f6426780c5125a)) (q (w 0xac45b801709aa 0x14e2f680250ace 0x1564409828714d1 0x16e3bd873d10f6) (w 0x14c21a8b9d10ee 0x1f641e480c50936 0xac45b801709aa 0x1f1c2f680250ace))) (q (q (w 0x3645e086f08057 0xfb43ad807080a7 0xe241e58b67005a 0x15042088a450812) (w 0x126c378806d0002 0x14c2538473134a 0x9400b80d90f8e 0x17b426a802b0042)) (q (w 0x1ae30a840480a7 0x14c01584a7134a 0x14465283ca80e3 0x1ac03e846b0842) (w 0x135401584a700e2 0x60c062800901fe 0x692015c5ed00a6 0x1ba2028c19501e2)))) (q (q (q (w 0x36402886f100da 0x9400b84d5018a 0x1ba2010c02b0042 0xac0108001010e) (w 0x5e26a8025002e 0x61c4f58c770ead 0x24400a86f10326 0x3640368027010e)) (q (w 0x11ba00ac017018a 0x543748021997e 0x56000801709aa 0xdbc049838f10f5) (w 0x10242aa8183037a 0x126c57b8469110e 0x17b407f806d09aa 0x5c00a80270e3a))) (q (q (w 0x11942e64025818a 0x9c0e881d5004a 0x672012c015018a 0x44f58b0d0306) (w 0x2dbc56e85510d12 0x7740ef839510ee 0x3fc38e81d103b6 0x122c2f680c501b2)) (q (w 0x5c237814d099a 0x26a2013c4d5004a 0x2d145f2867f069e 0xe3c1c4826104c6) (w 0x283c5a8402b8aca 0x58c1a78815050e 0x60c0e180890c8a 0x8bc03485510712)))))) (q (q (q (q (q (w 0x123c56e802b044a 0x129c26684cf0916 0x932015c38f029a 0x2afc10983210cd2) (w 0x22dc2e1838904c2 0xe3c0a7802b0b16 0x123c522847114f2 0x4237814d099a)) (q (w 0x54012802701e2 0x17b406280d902d6 0x11c200ac01709aa 0x964b5817716ee) (w 0x19a4327838f0059 0x2dbc01285510212 0x123c0a684cf099a 0x84237840900ba))) (q (q (w 0x3fc000808b0a82 0x135400b80150012 0x31424d80d90bda 0x32dc04f40158a72) (w 0x25a42648bb6802f 0x8656c8b370d9e 0x9642d8c0b0341 0x9e3b2801505cd)) (q (w 0x212015c39710b9 0xb61ab8ae10d8a 0x1461dd83bd1529 0x14e1dd83b91981) (w 0x2c2c028405d8056 0xe3c453405191aa 0x23fc419881a80d3 0x64c0cb818f0fee)))) (q (q (q (w 0x23f4589805280d7 0xe3c46a8a2d00a7 0x30c0294071914e 0x1c42b1806911aa) (w 0xae453802b058e 0xac028c06900a1 0x1ac5728b2c8057 0xe24474839710ba)) (q (w 0x1e3c4824053914e 0x1e5462f85cf00a6 0x14e344883d0e52 0x2f6402e80c311f9) (w 0xe3c46a85610fc2 0xb1c453802b00a2 0x2c9c02989068057 0xac480883d0f2a))) (q (q (w 0xae1de83b900a2 0x1462b0838f0185 0x229c0158393117d 0x108c599850c8057) (w 0xea40fd800080a7 0x22bc56783ca80bb 0xea41c7825d056a 0x1742b087ef0fd2)) (q (w 0x31d41e5405d8bda 0x1742b088af00d3 0x18f416c866880d7 0x129c035407180d6) (w 0xb9436487b080fb 0x78426d85870b56 0xf1c45786ed0bde 0x1c42b0806b1116))))) (q (q (q (q (w 0x118c2a6407180fa 0x3c042c43100fb 0x17445782db00e2 0x2c7c1c040718ac2) (w 0x15441d7833d08c6 0x190433f82bb0a9a 0x1ac44580710bc6 0x1742b086ed05b6)) (q (w 0x7043208cb080d7 0xfec24b83cb188a 0x1c62a685510576 0x12bc0e882370625) (w 0xf6c1e5864113e6 0x1ac1a3807107ce 0x1a2038c05d0bc2 0x15842f080711116))) (q (q (w 0x5343d1406980ba 0x1a43d280718a9a 0x158403840698ac2 0xf2403e8b6a80e3) (w 0x1742b088a900e2 0x1a41e4873280bb 0x1c6035805d0b82 0x1c60388ba900b9)) (q (w 0x170403483c50e65 0x176038806b00ba 0x1a603a812902e1 0x1ae01580db01b9) (w 0x1c60b78965074d 0x1f613781930951 0x2462bb87b50c21 0x24e0b889650755)))) (q (q (q (w 0x2674214837317a5 0x37623a854881b7 0x3a628786630291 0x1532082c4a50921) (w 0x41453141098922 0xf2a007c00f0a9a 0x10a438d4105851e 0x4fe58a816e825f)) (q (w 0x20643fa818d10b5 0x1c9c57d414d8346 0xe845a9414f8352 0xdac28d81638056) (w 0x20220bdc26704da 0x6644494187988a 0x6362b08cd48317 0x20c7ca9d17a1))) (q (q (w 0x15840c788af046e 0x7fc0f0823a8323 0x18844da829704ba 0x12d414e829b09ce) (w 0x22bc0c6819103a2 0x196a0c6c561031e 0x63e2cb857707e2 0x11e40348bed08c1)) (q (w 0x1f844af85350d6a 0xfc42f841918056 0x64e015853d08c2 0x65616986cd02dd) (w 0x13fa0ccc8110815 0x87c087419b897a 0x67606781b70f22 0x136a0cfc5a303ed)))))))) (q (q (q (q (q (q (q (w 0x27a459541a381d6 0xbcc0c541a59162 0x6a607580ec8317 0x67401d84030aa9) (w 0x20cc30f403b8f22 0x1e0158006833b 0x1ab20dac02b0d55 0xac37541bf8056)) (q (w 0x70e015876a8383 0x1cd20edc02b0e61 0xac50241df8056 0x7de015873683c3) (w 0x1a7a0fdc02b0db5 0xac35141ff8056 0x84e01589508407 0x29f210fc02b1361))) (q (q (w 0xac23342238056 0x8f601583b28477 0x462121c02b1381 0xac5d741198056) (w 0x9e60158bb8849b 0x14c201fc02b007d 0xac5f6428d8056 0xa6e0158bd4852f)) (q (w 0x148a14ec02b0bbd 0xac35242b78056 0xb660158c348577 0xd215cc02b0571) (w 0xac27240358056 0xb960158a3485c3 0x1c12173c02b14bd 0xac36543138056)))) (q (q (q (w 0xc860158c20862f 0x1af2192c02b17f9 0xac17f43298056 0x54e015815285ff) (w 0x2a02116c02b0459 0xac249433d8056 0x3ee01580fa868f 0x3122115c02b0455)) (q (w 0xac317434d8056 0xdce015846086df 0x2572015c02b0881 0x59c08f437982a2) (w 0xdee08e8130823f 0x1dfc55087df0d01 0x4ec1c78509094a 0x2af42f680590712))) (q (q (w 0xe1604580090856 0x232c0c288c705cd 0x72c141828b10ae 0x2b44102898b13c2) (w 0xf3400481e90402 0x234c4f088bc8013 0x98c1cac969040b 0x1594057800904c2)) (q (w 0xe141b381170a82 0x1641c481b1071e 0x22c2158abd0bda 0x10ac509813b0282) (w 0xe9c1378be68013 0x22e344872912d2 0x2621580090a1d 0x20dc46886df1189))))) (q (q (q (q (w 0x251a057c8cb1176 0x232c47a88e1173e 0x2400041419292 0x245e58c9e8013) (w 0x6c6331800903aa 0x23421c2c1ff03c1 0x104c2a143898bda 0x33414082b2871f)) (q (w 0x1b541a882fd0c66 0x7bc371820303f6 0xcd40238336819b 0x262c16588a483df) (w 0xace02186d68503 0x262c524860106a6 0xcd617682f1050e 0xe5e1ae8c410cf1))) (q (q (w 0xe6650d84cb0b51 0x6c21d4c1ff0d4d 0x1ec21d6cbd30852 0x65c42c43af8ac2) (w 0x65c47d43b191a6 0xc5408743b390de 0xee62f68184876b 0x8821ddc1370a21)) (q (w 0x8dc61c422188fa 0xbac2c78230877b 0x202c254868f10fe 0xaac1fc8b848463) (w 0x1dc40d083ab1632 0x37c0ca43db8e3e 0x10c19442f985f2 0xbe614382f887cf)))) (q (q (q (w 0x100655189cf1659 0x1a54201c29706e5 0x24ec35a89d700d2 0xe12205c519113a) (w 0x10e4022849d09d2 0x1d3404b85470a92 0x1ad45ec89d702e2 0x1b1c11640978a36)) (q (w 0x14d44bf870112d2 0x1d140fb422d8aa6 0x117421d897e870b 0x10463f0874f08ea) (w 0x17fc2fe824b07b5 0xbec15883a68827 0x4ac46944218c72 0x7fc1b9442b91da))) (q (q (w 0x116c22e801d07e2 0x10b6034812509f6 0x1dc073c20301cd 0x10c6034895312da) (w 0x78221ac5190d15 0x1a414b819109c6 0x101221cc7e10d6a 0xafa139c27504e6)) (q (w 0x2aa213ac0f10062 0x188c33a443b8966 0x3be077884e8883 0x12c44cd80eb14c5) (w 0x9ce139800088c3 0x39600386c301c9 0x118e053844f013d 0x24a2232c5550809)))))) (q (q (q (q (q (w 0xec446d44679942 0xe44622814c8763 0x154420244699206 0x11ae29c86150306) (w 0xe464818c450721 0x14e430a846b0062 0x864139800c8063 0xf2c23182750226)) (q (w 0x43406a802907c2 0x1c94481803101e2 0x2f940c18615080a 0x12cc1dd400d8a72) (w 0xa43398b588053 0xc630a8725001a 0x3c630a8ca90e49 0x2139c3b31261))) (q (q (w 0xe404f827584ee 0x109406980d50796 0x2d64030804d00ae 0x240c006818301e2) (w 0xc430a84050e4a 0x58406981a68063 0xc202bc06116aa 0x11b2018c53917ca)) (q (w 0xdc19140f1934a 0x2782086c10f021a 0x2dc4a74323984a 0x27841cf8ae6816f) (w 0x2d2c49f84fe873f 0x17a4207874b142e 0x113c54484b88767 0x324009444f8792)))) (q (q (q (w 0xdf400844638f22 0x113424a437d86fe 0x122606a8b5488d7 0x15c02a81071295) (w 0x1c0c24a85b116aa 0x18448181830f46 0x2d641d784050e4a 0x17b423580eb09aa)) (q (w 0xfec00683eb0062 0x14e45f286151206 0x113c06484b880ab 0x136c0c684950792) (w 0x1c94481818300aa 0xc41fd800d07d6 0x15629c8be50c2a 0x1541d7c5f104d1))) (q (q (w 0x6ec018837508e6 0xf3429c861517ca 0x13e44f787a280ab 0x113e5ae846b12ea) (w 0x1e8c2b0886b0f7d 0xf342f88269089e 0xfac1ba81bb08e6 0x240c39283fb001a)) (q (w 0xc429c8be50c2a 0x2f941fd805508d6 0x113e25384d680ab 0x137c06c8a47073d) (w 0x11ae06a844f0306 0x2d8402c8b310749 0xe96027815d069e 0x34c0838275002d))))) (q (q (q (q (w 0x1844818183074a 0xb540f484050e4a 0x61406c87dd05ea 0x45200bc6890e0e) (w 0x27613b809d061a 0x103c10086ed04d1 0x45c02c850504c2 0x41c24a815d089a)) (q (w 0x27404f80370072 0x6ec481818300f6 0x1ee202872500c2 0x1f845ec80170002) (w 0x2d644818c6506ea 0x1f6424d84df001a 0x185429c8be509ae 0x1a9a00bc03100aa))) (q (q (w 0x11ac00b409d84da 0x1c940068b5900c2 0x31940c283b1080a 0x14e45f2890300aa) (w 0x3ac26f40178c2a 0x2f944818055002e 0x57200bc6150a72 0x60c3c8809b15ae)) (q (w 0x81202ac0cf01d6 0x154481409f870e 0x18545f284050e4a 0x22a41d740558a72) (w 0x1b5c10482d6822b 0x1a242f882ab0e0e 0xa1c5248ae70482 0x3640798185040a)))) (q (q (q (w 0x10ac47884b909b6 0x185429c885b0062 0xf2c223844d022a 0x11cc1e683fb07d6) (w 0x6ec1ba83b11206 0x2d6401e80170062 0x3429c8be500aa 0x10242e641158c2a)) (q (w 0x14140008561046e 0xdd43f08bd9154a 0x5c42d80310856 0x2f94006805516b2) (w 0x135c24d86150a72 0x155c5f54201822a 0x116403d85cd0fba 0x141400082370812))) (q (q (w 0x5d45ec8abb154a 0x126c10087e11026 0xdd426f84d701b2 0x5c42d80310856) (w 0x3402a8b590376 0x2f94481811518ca 0x4543ec86150a72 0xf2424a40178062)) (q (w 0x5e5f28017078e 0x13a44d787d70e81 0x82418540558b22 0xa7c39582d70546) (w 0x1f7431e861d04f6 0x276c2a2839700aa 0x1c34500879f0e0e 0x202c3448bd913ae))))))) (q (q (q (q (q (w 0xf40c287e10f36 0x36447180f30a32 0x129c54e89c904e6 0x1c9422a847308a2) (w 0x12ec08083750762 0x21f44778467134a 0x216c018842b11e2 0x14e42028903004e)) (q (w 0x1e4202ac615002e 0xd3c02781650136 0x10ac02a85ed040a 0x354018818310b6) (w 0x240c2028725134a 0x15630a8539002e 0x1a145ee80150219 0xb942e7862304e6))) (q (q (w 0x14fc27485f91806 0x202c4cc879f0f82 0x1f742f68a230b22 0x240c06a84050306) (w 0x65c42888650e4a 0x2f1c297407b88ce 0x1ec16f827306ae 0x1ee30a802706ea)) (q (w 0x26e253863d0c39 0x27840c280f30769 0xd5c348827b0136 0x3540c182df04e6) (w 0x1e6c386812b0e4a 0x26e30a8903004e 0x7a427883f11471 0x8943a282610ebe)))) (q (q (q (w 0x262c09889990552 0x21c13183a10746 0x259c00085ff0c32 0x1f0455d809b0fba) (w 0x4ac40588130f3e 0x1ec444892710c6 0x12ec013846700aa 0xdd4080848d134a)) (q (w 0x185448184050762 0x5c23985390062 0x534221817680ab 0x185400b8055091e) (w 0x5426b40178a72 0x18540c18464802b 0x1ee00b8be880ab 0x2944e480670795))) (q (q (w 0x60c553825b16b2 0x21c30a8725001a 0x17c5ac409b80aa 0xad43bc83cb096a) (w 0x173c2e382690ab2 0x26c13082630bf6 0x2ec40f485570726 0x11bc1e685911472)) (q (w 0x202c3cf800d010e 0x5c02a88131576 0x14e403d84670fba 0x2d6204dc0010c2a) (w 0x26c01c86c10f22 0x18540c1807b0e4a 0x14e400b8055001a 0x14e430a80550722))))) (q (q (q (q (w 0x18542344055802e 0x214c477409b8a72 0x228a086c625086a 0x171c2138b59174e) (w 0x4342e785c516d6 0x60c2c88c0305d6 0x1c942b2809b001a 0xc440587c106ea)) (q (w 0x1f74312805508ce 0x9cc29c861500f6 0x43630a807b0a72 0x156430682870771) (w 0x18943cd87af04d2 0x9cc08686150fba 0x1ec30a83b108ce 0x1abc0fb410d8a72))) (q (q (w 0x18343148627022b 0x31940c282870b32 0x17545d883cd079e 0x16444ad85590ba6) (w 0x5362b688131576 0x2e9c1f5846309b1 0x171c21383c516b2 0x340c185c516d6)) (q (w 0x5de30a84050e4a 0x1564207814d0b6d 0x13c40fd875c829b 0x11ec4cf865d098a) (w 0x249c47783a308ee 0x173c4b98a3f0bf2 0x16440a6826902ee 0x1f741ba85650202)))) (q (q (w 0x1e4c40587c10f3e 0x6ec233879b0f5e 0x1ec30a83b1021a 0xc429c80550136) (w 0x440328056821b 0x28415f821916c2 0xfac1ff81130152 0xc400b818309be)) (w 0x26c0d48b5900c2 0x43465d800d00aa 0x19630a8539080a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,174),(3,1805962143481282566),(4,14698537099),(5,1040418382992457758),(6,1105953),(7,68010157864983578440507531),(8,98967590600843),(9,626446022704158281875865084041),(10,13893157015),(11,14027276321),(16,2535598340524221206903788415500320),(18,96721149830542548432846878),(19,1892559),(20,120410080518291),(21,16617317561419300461217300369379508230),(22,53175488817531951890484530488921219104),(23,8043694749126906568850),(24,1794081),(25,53198971783196262018416775),(26,30226724568579333198987293),(29,557121380504172481232619307142),(31,309515236545769524621889232925),(38,67707336141291159668482081),(39,539798683504857145659517730962),(40,8671010166566150332530),(41,71032472504116885889171594),(42,1117019165318135841),(43,41874576550435946602535983275750596747),(45,4746653355892999837050313785360439),(46,1058472921126355058),(47,936862535705043083),(49,4612122918173140279328),(50,9150621011632018604065),(52,10551947481160811274251),(53,15089589791725851959306),(56,19647258430245742634549270),(57,9150512881256066441231),(61,15101018145),(62,35737886253073),(63,139104932528309),(65,932325396946477086),(66,8302016730051875758218),(68,1116998272919207993),(69,9150404794861318799392),(70,1819512526527094794),(71,1058466322848276615),(72,916183833466578105988018880562),(73,19647110820264355939172366),(75,321026965525019457111936381779941646952060755439140870),(76,8707786551777073176713),(77,1245217),(78,117269494144196338226921506),(79,7084387457061372788762),(81,1058466322915647630),(86,309514329630138465305336471574),(87,5111746643765315411758913308508191),(91,76171477274726773383766071),(92,940939013525403965817992208413),(94,74960116142554318387806238),(95,936862535503962257),(97,1017933924792713330),(99,124255217016946),(101,1121523313157791897),(102,312047499297970129331924029042210458677167662586478598),(104,1121524415823773900),(107,104576695564622343550132250),(109,9298217483321558556807),(110,12986944727638216384544),(114,10276976379467807206752262),(115,16321753051493542756696070),(116,8080583733674698309770),(118,10067533938),(119,1135043456009134108),(120,954876934013198478),(123,70726772624412777812230184),(124,8080511673881502826610),(125,20771641892936388287938569776889348128),(126,123707944271896),(130,1139534964230520946),(132,15101231249),(134,1117019163908268065),(136,1139539363686375538),(138,247613398103517349159771635746),(140,15089589791726120427526),(141,1121530463070601422),(143,981886983817388059),(144,940939013525403961419945697309),(151,1058466322848104562),(152,32989308600346),(154,4464548963384440586272),(156,707150362641645626),(158,70730425516595134570651674),(159,18136064199188913963876374),(160,6490995069910369124448569723273248),(161,557129238669591904271804588063),(162,931005871429933259521228963936),(163,38884462676264130927647717288361721888),(165,9150422813657874776121),(167,3579082717203257491473),(169,247617327407619541427951116322),(170,792729752825061391),(175,9298140911124588765262),(177,2028481148541181603076424155406370),(180,136901345615986),(181,116009685147786),(183,1288047087694594070),(184,1288047087694594062),(185,1288047087694561294),(186,17044175241230),(188,12765561280206010277919),(189,168796671310351851357447636595587059949602),(190,50583642456090),(191,1135036308512653446),(192,1040451924674576498),(194,12214255649),(195,1135030811692597264),(196,11806208973589243486237),(197,11806208973589176360985),(198,129208119640178),(199,113652235457531251960594505),(200,16617317566374689056132723329823137815),(201,960673812940915499691307376719),(202,16926990841650492131721238),(204,127007083249814),(205,12765561280206480253002),(206,1013389634442616855),(207,136904701190279),(208,1441187618913386528),(209,14094114963),(210,29318849468124207614500886),(211,9298023808194401697969),(212,10268860530),(216,1058466322848497798),(218,1823976541990764550),(221,8265069192108837552161),(223,1841990940500246534),(224,61147003124510512802469198710606266440),(225,307039356319764441765379637276),(226,80273610948643),(231,98967590600871),(232,94018043199622),(233,98416089710726),(234,124804368777350),(235,13578425000093626638381),(236,14905419600110310195234),(237,1787984033285242952),(238,95117554827398),(239,1824012830304206920),(240,1747451636638908488),(242,111229772515131321293602870),(243,194621209362531),(247,1414163272303001611),(248,1324114368224616454),(250,2515308503280075520234416035397666),(251,1837523629186318408),(252,1013423729169260689),(253,1769969634775760968),(254,24181431311140196295327758),(255,1751918947952836614),(257,1769933346462318598),(258,58035302350015978734583834),(264,3691708065215589379378009461702673),(265,63140865398124028221031242144504447048),(267,1117019716349190259),(269,9297978754050212732982),(270,19647221536770239666315286),(271,36272091640008665385730100),(272,66196436693304502038814734),(273,37782953631507184999530530),(277,1193230081073897613502191620003070664092303370),(278,16617317568843617110169848269150330906),(280,47756148903451859592937502),(281,517972787932479526),(282,8670987648569691291822),(284,1053962173465305238),(285,14942272545964605792262),(286,15089702383366206349318),(289,299613227610234533879222730786),(291,1612398074918617126),(294,14942425704640249831496),(295,9335174021861546049650),(296,1058470170803470504),(300,9298226494914899878030),(306,7870367244415686452791706793541649),(308,8634085138376321482785),(309,1053947875585507377),(313,9298167925029865488417),(314,98967925956747),(316,15053106169082507141192),(318,409868250168680467),(320,18136064266755552825303066),(326,555396320233986056471815510634630555992074),(327,139103389261938),(328,11289920815357093109778),(329,9150296712870456139806),(330,1666395641519423511),(331,14351814606019314769930),(332,128108541395150),(333,14351832620417824284678),(334,37480722275694266527842348),(336,128657559011467),(342,1116992773347090489),(345,32040223802813787805122575),(347,15052993577442286829597),(348,307045703955139225257006268448),(349,34456525915544701768908806),(352,1135044010866016371),(354,1139514620849135674),(364,1825612476385536330874805383479311),(365,1058472919582457970),(366,828762947891413043),(367,139104932905173),(368,15052993577442018426905),(369,1058472916629209118),(371,145657469609199642671983077534381105168402),(372,12986944727088460570656),(375,123617129618052973334986786),(380,299616248301339463385859964953),(383,299611715936415142285970522137),(386,777502511240898437642916806682),(387,2028399433919380983149711151349784),(391,16712007737),(392,6752269527285920612497),(393,1115125743146102711470055765401584230054576134),(395,2028436574538595664740951072702495),(396,9150449851753615007760),(397,109412398879115155631464527),(398,1058459725644046478),(400,36271464338120168576712728),(401,65892287042749350055206967),(402,1837523629186359375),(403,3449203),(404,23575307942155871548686342),(409,589433529093262897542433812401564720250903),(410,156547503083042128428006817740758154731546),(412,123707273224246),(413,139103993348269),(414,1010265462141132823407404638240),(415,9298280535914895179891),(416,111833718681880553656836146),(417,13892763783),(418,100955857835763100998164497),(419,4237642504136567911243672469065987764974460962),(420,1058466323251191922),(421,1657393389530579024),(422,2535548817784198423395765091368994),(428,2515288693821595278891962281033762),(435,1135012671697158205),(436,86441553675610017862246425),(437,2515266397298923014271456770277404),(439,52174227224088951577941800193437548550),(440,5111627788824797183853636775968800),(441,14315123814493904920648),(442,8265123235304366096417),(443,792347518684199853932508037176),(444,981886975428763675),(445,270248416054075421),(446,1139514620849135755),(449,85214298890262),(450,247613398103517356307134160930),(451,1499200),(452,16912449590),(453,562985691509096480),(454,15100739608),(455,13355924648407215857675),(458,475425196851330895593882255386),(460,1139547610358661234),(461,7505387883296789250697935456788507),(463,34759015656392787813941270),(467,1441187618913452064),(468,247603725516224686323537100806),(469,1441187618644951072),(470,129207314809039),(472,8265006138415519318049),(473,343041848662144463806124594928179883851835),(475,30226244894692669781499910),(476,442401),(477,986403780672331923),(478,1062978719373975691),(480,13288783955),(481,127008761258150),(490,1468216364308684806),(491,1468229558448218118),(493,560805281235548938996540526222769631019040),(494,11806479223652350337056),(496,13490135175),(497,1121530463137849554),(499,23575640055607891937320966),(503,202317387866183),(505,18438295717155610491609113),(506,9187518995683692052594),(507,563003285037121565),(510,10551785325185745502233),(512,299616248522722925113529073690),(513,16617317571327355649384538369299767306),(514,1008911880251637793),(515,11437499272096421175334),(517,583966414772609378673503750622413647503383),(520,436892599731879950),(521,4594454426481904971312435668162447631014182944),(522,12765628834200420605963),(523,1013396231512383511),(524,12175328513094859710474),(525,12175328519691929477130),(528,7545848691664692194682847879233561),(533,8043645209524696244251),(534,30512035821975053840924863109280808301809214152731),(536,47521746744197034613650580761506676754),(540,1349331213576606419231832020547063060069867543),(541,1058466322848129171),(542,114859759342597481028821024),(544,1711502556964683836),(545,15100780697),(551,14295810162),(552,1139527814250438770),(557,1504246261309063238),(558,1504246261309063182),(559,1504246261309030414),(560,8080511660687363350642),(563,8486511185786645037089),(564,105563720712225),(580,7859020125214430339211),(584,123709286916241),(588,1040445326933483655),(592,1522266157712302098),(593,1522279351851835410),(595,14295916658),(596,35737886392352),(597,120410819158130),(598,1058459725644292241),(600,14698569842),(602,14161174642),(603,139103993176252),(604,981901281160478835),(611,819754099772031030),(616,9298140877039728304144),(624,9297996782740225589302),(629,1504284744283185166),(631,1630431714076123171),(635,8295815045245809864730139389345824),(636,136904701190297),(640,1558361475721682970),(641,1558296054712582170),(642,1558295504352788506),(649,63779392602162),(655,517973337956999210),(659,118479157797546218477649944),(661,124259512238194),(665,29319845686869884500394006),(666,53332488683552),(667,563012631691485213),(668,159),(676,1585320401323032608),(685,194620672491619),(686,194621209395299),(687,7505387888133931411227947395670043),(688,129208120270962),(689,15705358563),(690,15436898419),(691,15705333875),(702,20771621605574722358410737808524582946),(708,562985691508891665),(716,13208413748962376736809),(717,11585654277002850959419),(718,8080196385067437056042),(719,13282196222757367775272),(722,9335174024061777281193),(723,927841585306673206),(730,563016481593188412),(733,12214255646),(741,111229698818180833809653831),(747,14020088509751536082989),(748,15503376519),(754,120407060537458),(756,12322906976431257542726),(757,562985691509030944),(758,183),(760,481935193277063238),(764,202317388120144),(766,202317387923504),(767,202317119488048),(768,409860003831472142),(769,130306826453197),(770,7600878292668978028559),(773,309521583406471128460841713695),(778,193),(779,6715317436811363737627),(783,1013393482733314071),(790,1139539913509396685),(792,7084261372214187917342),(794,13724918087124272185396),(795,931043344219167655751412285492),(797,139104933027954),(798,136905641074802),(799,1053955570891857998),(801,35737886261265),(806,11437526317883373985814),(807,74960485185573316563566622),(813,1693419988130267224),(814,1693419988130267192),(815,37783175028475312430604314),(816,931042139757982528364947710013),(817,14698496147),(819,63779392733266),(821,136905574121529),(824,4612212999513684181024),(826,1711436585663037500),(827,14020088509750865256508),(830,9335174026812368273522),(835,113652604860811277862076457),(836,432),(837,563016481593196636),(838,475423383278404302773246763041),(839,6979977264),(840,94905288935630121780789279),(841,108207347195519275251580986),(842,12987052816778052313120),(843,11806461178465904492561),(844,53332220174368),(845,3837283091039662768160),(846,7084369466306188484638),(848,13577366647034503503951),(851,14315123789751604543522),(852,2312442301262406305528384630046738),(855,15089887040847405711394),(856,3449143),(857,139104596959389),(858,3514655),(859,3547451),(863,15237370936287136309265),(864,62871780292669494613074056),(866,52174531574135881825911143057186021425),(871,35738154893344),(872,9150593972441799458873),(873,539804123892523433964757057568),(874,14499591230488700059682),(875,32040223802813787805122570),(876,2515266397298923009767857142906908),(878,3187043),(880,3186983),(883,3350823),(884,8634058125027579117706),(887,7564079388915934544008),(888,17594266599438),(890,3186995),(891,981897974974726225),(892,11806208971389213605905),(893,3187015),(894,3383607),(896,436884902009831455),(899,3547447),(901,10551893412126692425745),(902,3416379),(903,74960485185570012660121622),(904,11806208974138932191257),(905,129207784136843),(907,39216647955993635042601702099306913932),(908,6490985159134950370192605347315744),(910,711649014735487006),(912,120410617798861),(913,36574286156377732552253472),(914,1008911880251736097),(916,3547457),(917,30790016974870),(918,921139219441970303187357696050),(919,3219787),(924,3318099),(926,1035908187906162790),(929,1000285777286429109445917474850),(930,15089887047994768236578),(932,563003285842821152),(934,12765561280205473407007),(935,3514703),(936,86446239720617418101612566),(937,3187027),(941,16980582514),(944,119860660609139),(947,127008291520662),(951,1116972981198831736),(954,8523382166934332252302),(956,1017928976990388338),(957,1053922586415644778),(963,1228871),(964,896344759403363218228358414410),(969,3416427),(970,3481963),(971,927828391167139870),(972,29319698112917294823981078),(973,3408064),(974,563016481593065532),(979,579425458704555253046377447483),(980,1139547610359103688),(982,777474102996887604790609461278),(983,3416435),(984,8338874179505261527154),(985,139103926132850),(988,123709756645490),(991,1139547061006008435),(993,8634089656822779183249),(994,120408737988662),(995,187),(996,127008761045127),(997,563003285842886688),(998,6491138615640113003696900110884896),(1000,8634062628077853401235),(1001,1794195),(1002,1135035763991093344),(1003,1657393389329195085),(1004,119860996128883),(1005,616564261504849560192244039702),(1006,9150593972440189042721),(1008,428),(1009,123709018054801),(1014,120410079911963),(1026,14698078355),(1029,413),(1032,15638012054),(1033,420),(1034,7084387426824400338976),(1044,3357573164031870754841),(1049,15100747921),(1050,416),(1061,7416298266895443984529),(1066,8634058098081557733406),(1081,139104597393612),(1083,819735405792378934),(1085,837749804301860922),(1087,124523823969265791388745760),(1089,32438948806682),(1091,981864992377716826),(1095,1711436585058926652),(1097,11806208973589243494429),(1098,871584747920597216432744775712),(1101,1585320401323024416),(1103,1134987379708313724),(1104,7018293135022669957784852675117087),(1106,17594266632214),(1109,120410617774219),(1110,916146359274931756155043266610),(1111,129207784546474),(1112,10551974491763392094230),(1114,127008224387187),(1116,10551803340134145040406),(1126,2914878330609317658641),(1137,864775251229229120),(1147,14698586266),(1153,1008911880251703329),(1161,8634112177563386011744),(1168,911200039874679658851469107230),(1174,1103501769634365555),(1179,9187460449436949430387),(1183,9298167939323516395550),(1186,123159127916625),(1190,927847082864812096),(1194,1139547610761756872),(1195,9335169523211465982067),(1196,1504255607157899334),(1197,196819561537571),(1199,53332220182560),(1201,292766414593589277),(1203,1117019166458323040),(1204,35738154827808),(1206,10551947470165694996502),(1207,5801383230797183359292692140400662),(1208,1504255607157899278),(1209,1657384043480358991),(1210,139103992914077),(1211,827043686533867342118183862342),(1212,100957333674368742474727496),(1213,8264979067335235330075),(1214,14697947250),(1215,53332488618016),(1217,8486484160886587252763),(1218,129207314825421),(1219,837768498281513018),(1221,32989308665882),(1222,810742502202261534),(1223,864790096045736000),(1224,14698102898),(1225,3383611),(1226,3481959),(1227,34458075586179676921987090),(1229,14698070130),(1230,9298217483321558556876),(1231,66527366414392),(1232,104579868404599722252656671),(1233,1504253408134668358),(1234,116562259992721),(1235,3547423),(1237,139104932561010),(1238,139104932528242),(1239,68726658236496),(1241,86441775180659589822799886),(1243,66528238952536),(1244,4464512930189375045664),(1245,355801964828901393),(1246,1139539913509036205),(1247,11437526296992653131814),(1249,436899196801646618),(1250,14020088512500382261301),(1251,113648177664765879021682744),(1252,14295441555),(1253,95667175825457),(1254,563009333223759931),(1256,725165861937872960),(1257,86446239720617418101612558),(1259,3514721),(1260,9150512907648506642489),(1261,12765709902292852490266),(1262,9150566928848098377817),(1263,1657384041802375185),(1264,517946946456313882),(1265,3383643),(1266,9298194907592080949304),(1269,864771402066083904),(1270,1008886590141939808),(1271,124806650757288),(1274,8264979100320718872634),(1275,120410416455834),(1276,139104931954745),(1277,8634112159971199967296),(1278,9298276029017134923869),(1279,409860003831472150),(1280,3416445),(1281,120410080493651),(1283,16643981366),(1284,1013424829016227954),(1285,12765628834750780792858),(1286,1630414673927823458),(1288,69521278336081311319507059),(1289,14698496114),(1290,8634112154473641828406),(1292,114363102470286),(1294,199018785882147),(1295,355801414938869777),(1296,10551803352778528759833),(1297,9150449851754554531870),(1298,16712106041),(1300,544971292731113504),(1301,69521278363136448215449715),(1302,15772377202),(1303,30225285546889652440727562),(1304,8486340029205837258813),(1305,123708950945937),(1307,544988887132012576),(1308,1612355193964904486),(1309,544988887400448032),(1311,1657391190574424112),(1312,8633787858466026315806),(1313,1035948325114331336),(1316,517946396431958042),(1317,8486340030308973068315),(1318,3473533),(1319,3481969),(1320,2028466290842674116885172300431366),(1321,1139547610627539144),(1322,138554371612844),(1324,12064621012759039246370),(1325,120410684883144),(1326,3039543),(1330,2312442302471332147667059121340448),(1331,58830449360938),(1333,9298275992726473170974),(1334,68726658187306),(1336,13651153631026661179442),(1337,35738154696721),(1338,139104932765865),(1339,16980582581),(1340,1058466322848465038),(1343,792356587177400500631468638240),(1345,539804123671144490682269941792),(1349,16980541501),(1350,64475265903537215234865257122017591328),(1351,68727262240860),(1352,116562125267079),(1353,1657384043413250121),(1355,309521583406471142754828648480),(1357,16980082805),(1358,14295416946),(1359,1121523315976298665),(1360,16980476085),(1361,11585073225236054728730),(1362,856725237389638869256136818714),(1365,139104932765884),(1366,542278794823679445675146977338),(1367,98967590625448),(1368,12886204480),(1369,109412029908202684592807978),(1370,123708951322774),(1371,292766964819165209),(1372,123709286514833),(1373,3449191),(1376,116562125750471),(1378,12885426206),(1379,936862535235526801),(1380,14094131347),(1381,1058460275534078091),(1382,16710967353),(1384,70730646787462470421659686),(1385,13208413755560050876454),(1386,123709286867094),(1388,68727262240828),(1389,8265069188805604884512),(1390,136905574105288),(1391,129207314800794),(1392,11806479192865622130720),(1393,136904768422005),(1395,517946396499173398),(1396,1135043460975263849),(1397,103908211294240),(1398,1765440743427858438),(1399,93702598165047054264844328),(1400,65893320177534707198853134),(1401,129207314784410),(1402,8080493645739030790198),(1403,1058466322915647686),(1404,16712106153),(1406,1008919578443186230),(1407,15101231311),(1408,12987070831177366765585),(1410,1135036313881641130),(1411,86445058993852977741291542),(1412,15101173963),(1413,371),(1415,120410281820299),(1416,127007620407462),(1419,16980541613),(1420,1585320401054588960),(1421,11585118260681968443421),(1422,11806479192865420607517),(1424,7505387856700126030729720984199195),(1425,1040451924406165709),(1426,1098995420422660244),(1427,1630371791766306890),(1429,11584848044704326213661),(1430,11806461178467179749408),(1431,8043600154838469697559),(1434,30225396254380090508771338),(1435,68726658138172),(1436,563013182521401386),(1437,202324166148200),(1438,1139539913509298381),(1439,139104932765880),(1440,8043708259925788049435),(1441,126457931743432),(1443,247604330274300416515931127814),(1444,123705595469969),(1445,104576031409769848825667615),(1446,123313975794438577060413468),(1448,11437499272096421175318),(1450,5792971277609987088523),(1451,1657384043010334737),(1452,67706930159792552986853409),(1453,136904767873081),(1454,139104932503705),(1455,554659706595276793534137548833),(1456,8043618172539877081231),(1457,914318695823736971),(1458,927840490828922958),(1460,1843281),(1462,981870484633411611),(1464,67706930294907139951525921),(1466,8265123242997524987979),(1468,13208990287230585815110),(1469,1008905284121591904),(1470,10551803340134145040398),(1472,15906644173),(1473,7600923335263932358715),(1478,9150449853955188408377),(1481,1720455),(1482,864770298728800320),(1483,1630361895557636173),(1487,96718677800160054364004384),(1489,104576326593708772664172570),(1490,10884029392041627942946),(1493,139104932561077),(1494,6490985157319089344654892337651744),(1496,1612355193965133894),(1497,123617277192009961460531234),(1498,136904701657257),(1501,1058470171944280203),(1503,8670956117324985655441),(1505,252569993078367505851036745734),(1507,136904634335349),(1508,539779337260333621221463228444),(1509,129207314800787),(1511,299611716231621605807499042822),(1515,1139539912234213546),(1516,3514715),(1518,1098995421160906905),(1519,12765628834200420999194),(1522,1843233),(1525,108207347222540873015803968),(1527,792729752825872427),(1528,792729751214448679),(1532,1666466566462398514),(1537,1693419988130259000),(1538,14698496027),(1540,34458075586179676921987095),(1542,581655),(1543,108211921663782136115421222),(1544,139103993151661),(1545,1666466560019808338),(1548,1824007332746125330),(1549,4125806661722910743014263376384913609589063714),(1550,549957784193497929607120731413282958934050),(1551,7261360160768999016160686343028808),(1555,15100797085),(1556,76170370280882236046180384),(1557,15503450247),(1558,9150404801458388541468),(1560,1139547610627612876),(1565,16711065657),(1566,32040223802816536584192010),(1569,563013732276903995),(1570,15100780689),(1571,1013415479542808592),(1573,1666456664415027250),(1574,8043618185727237677083),(1575,7563885732483294199953),(1576,8080601732130087682126),(1578,3506301),(1579,12885426230),(1580,203417369329699),(1581,9298212975316300472413),(1582,136904701657289),(1584,120410080534685),(1586,13289054361),(1587,15503794326),(1588,15503401095),(1590,129207314391179),(1591,8296297847302072272189060790108192),(1592,708177872841491411418101317646),(1593,123616354697178089867583522),(1596,6368939089060312379133258705018920),(1598,111838108835827811588194388),(1600,9150422813660022513722),(1605,94904698711896048877920306),(1606,9298140900131283918875),(1607,8707800064222940987531),(1608,679959),(1611,70730204092622452745166912),(1612,13651113095329265180691),(1613,702645112874147868),(1614,9150593980134220038176),(1619,262473514573395310948597170191),(1621,1630361895557537869),(1622,7084401006901038776476),(1625,1612345298024603689),(1626,8634112156672665083962),(1629,105563720744993),(1630,13892722831),(1634,1522279352455815186),(1635,3837283091039662637073),(1638,1139547610359275727),(1642,15503999111)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x53608382750151 0x17e20bbc06101a6 0x5d42e7896708ae 0xf2c49f84530a32) (w 0x126c253850502fa 0x1e7c3f08bd906ea 0x2d0c30a82731016 0x28401b803906fa)) (q (w 0x5945b1811716c2 0x19406c817702ba 0x10140dd8b5900c2 0x32ec00b800d0306) (w 0x6a401885390c2a 0x153c02a809b021a 0x19b202ac0170306 0x2b9c17589370532))) (q (q (w 0x284406c80f3030a 0x212c5154065801a 0x3ac06789c909b6 0x240c202872500ca) (w 0x32462740658c2a 0x33c4e484db0796 0xf345bc409b81d6 0x32626d84df125a)) (q (w 0x13c161837d034d 0x32408581070cd2 0xdc2ac88131576 0x2b2c36080a504d2) (w 0x26c5ac8b5f00c2 0x1c9400680650ec2 0xec44818467080a 0x15430a81830aaa)))) (q (q (q (w 0x1960188539002e 0x95406a80990795 0x15c0088165005e 0x29401b8039034e) (w 0x2d645af80610d82 0x101439289030306 0x69c5b080a4805f 0x266030804f16aa)) (q (w 0x15a064c18302ed 0x15e05480a116c2 0x32426f83eb07fe 0x2d6401780610132) (w 0x1943ad81690352 0x10143928031001a 0x60c00b85551206 0xbe02a86150a72))) (q (q (w 0x26a02ac06100ad 0x33c07581831096 0x15c01d840480af 0x14e400686150306) (w 0x14e430a8cbb01d6 0x15e18a80ca8077 0x34c052868d0001 0xd3c5b8816516c2)) (q (w 0x216c477842b040a 0x18401880170306 0x1c94006803b16b2 0x14e430a807b080a) (w 0x136c06a84b880cb 0xe7c1a780d902ca 0x136a064c18313c2 0xdf425c8055020e))))) (q (q (q (q (w 0x45c5aa816101aa 0x15c0c280650192 0x5c018818309f2 0xec5ac80610762) (w 0x1ec2028725001a 0x15629c802f0c2a 0x4b40e3801f01c9 0x3244df8b510256)) (q (w 0x614032828705ea 0x18401e83b10202 0x1c94006803b16b2 0xdd43448707080a) (w 0x14e430a807b0062 0xaf41be809880af 0x12e406a810f009e 0x60c079831109b6))) (q (q (w 0x101439280170062 0x14e401d807b16b2 0x1f72032c615001a 0x14e430a805500ae) (w 0x113a02ac06500f6 0x9642294057964a 0xaf408780570796 0x94c1be80110586)) (q (w 0x29416d80370072 0x13c5b080590142 0x5c0c1815d009a 0x2d64030802f0062) (w 0x1014392800d0076 0x15430a853900f6 0x5c0c1814c809b 0x3401d8b5900c2)))) (q (q (q (w 0x1c9402680d3080a 0x15629c861500f6 0xdc05482190225 0x95c64780a480af) (w 0x15c1be8011034e 0x15426f83df0796 0x18401780170306 0x1014006803b16b2)) (q (w 0x1c9402680d501a6 0xbe29c861500f6 0x441e582550e2d 0x28405280370072) (w 0x3540178b7116c2 0x2d64030804d01a6 0x60c03d8725080a 0x14e4018800d0c2a))) (q (q (w 0x14e4234803b002e 0x5e3e3800d8c2a 0x10f423c84c5043d 0x1f2c33b865f152e) (w 0x270c1ab85190e92 0x202c38f88351402 0x2294648817c805f 0xde0da808c8063)) (q (w 0x29244f0804306b6 0x2df408e80e301c2 0xba421c403b9162 0x136405877113fe) (w 0x145c21684391149 0x13a451d86b50e9e 0x244434c847d0fc2 0x15600b89351122)))))) (q (q (q (q (q (w 0x15e25980f509b5 0x266a032c0770479 0xf1c0c0407b81b2 0x19fc4a4408d87ea) (w 0x156a04cc6230c4a 0xdac63e84070aea 0x77c3c182b70a2e 0x2860ec86af0e72)) (q (w 0x28413f829505a5 0x26432e820f069a 0x202c3e089351122 0x1a2438388350f5e) (w 0x185447a84e309d2 0x1972054c245069e 0x2a44bf80990bee 0x23d453f86cf069e))) (q (q (w 0x1f0438f82c70c2a 0x8ca04cc6531016 0x299a054c01b003a 0x2ada023c0470092) (w 0xd4c0d040c986ae 0x33e1a68ab68197 0x1b92069c75303c1 0x3960f880d5836a)) (q (w 0x1b12075c97b1231 0x41e5a880f5873a 0x80c03a812702e9 0xb5c17b81f10dc6) (w 0x1a24383828716a2 0x21b451181348217 0x188c333410d90b6 0x44e241895e821f)))) (q (q (q (w 0x1c34405871f0059 0xd5c010402d906a 0x24c40a6c92b025b 0x20ba0aec889124e) (w 0x24fc0314035806a 0x232a0b4c86f02cb 0x231c43a88bb025a 0x9bc18c4175917a)) (q (w 0x2bba0bbc1a1074e 0x115c2814181974a 0x1a5421c418592fe 0xba446e88e51176) (w 0x64a0cbc7e113ae 0x233c4a38191052e 0x1f8435a80691272 0x232c4d084da8343))) (q (q (w 0x146420588d0834f 0x5c4452818513fa 0x23820d4c7e10d6a 0x236a06bc8db01ae) (w 0x9f40ff4197832e 0x231c46581e1081e 0x6ee3f086b500d2 0x1ca100c8330fe5)) (q (w 0x2a8a039c8cf033a 0x23e4467894f06ae 0x83e4638c3c840b 0x20dc41982ad0311) (w 0x110c40f42198c0a 0x8de06c818c843f 0xd4c10382290625 0x28a4524840701c6))))) (q (q (q (q (w 0x27644ff86010802 0x2d0448a89111182 0x23ac486888111ae 0x94e344870702ce) (w 0x24544608b9f122d 0x1d0a12ac8eb11ae 0x6d4132869706a6 0x102405f425783fe)) (q (w 0x1d2413f817a817f 0x28a40cb86cf0e56 0x2e3446d84e308fa 0x2b6c46b88e51176) (w 0x1a9a12cc8dd10f2 0x10c136825b852e 0x18044ff835306a2 0xa1c4c58883062e))) (q (q (w 0x4ac49c8899119e 0x134274819084cb 0x12e4267804e809b 0x6cc26d88b50136) (w 0x195464c8a50809f 0x316414e89730ad6 0xf3424d85f112b2 0x36413384df09b6)) (q (w 0x1d3c3cf87af00ee 0x25fc27484e31372 0x202c3cd860113fe 0x19bc23e86990fc2) (w 0x2f640d4419184ca 0x64609581910fc2 0x24c0a7806f0805 0x36402787f904de)))) (q (q (q (w 0x20741a78b8309d2 0xbe42008135032a 0x245446089d9050e 0x59c0c8890d1102) (w 0x24e2f682590256 0x1d40a7c26d0625 0xd4c07186011452 0x24bc1438401032a)) (q (w 0x23143688889124e 0x96409580931216 0xd3c02740938bda 0xddc3fd80d90323) (w 0x9bc4ee872b0d9e 0x1a6414382f50e52 0x246446186891452 0x24c48488d91246))) (q (q (w 0x2c1a049c1670bda 0x1fcc419861f188a 0x2e343f0807d0d6a 0xd4c0a741a99176) (w 0x22c3f587ff1452 0xce410c414f8c0a 0x53c419861f04b3 0x27fc394807500ee)) (q (w 0x9944dd86890c02 0x24c2f681a90256 0x2e0c221881c84d3 0x2454460840105f2) (w 0x17b40d4812b04d2 0x20cc3fd41a98126 0xbd45a8807d165e 0x1a2438385ed1186))))))) (q (q (q (q (q (q (w 0x24c0d488d91246 0x9bc242887e8127 0x2e3409a88da8353 0x9c049426991ca) (w 0x20cc4774093802e 0x22f41b4804d1032 0x27fc2f686d3134e 0x21f40b388eb0d12)) (q (w 0x9c46988ed11e2 0x24e04988f9002e 0x17fa026c04d13fd 0x7da139c47d07b6) (w 0xa9c0bd427598e6 0x28a4367872b09c6 0x21e446e8699032e 0x11f43a488bb11ca))) (q (q (w 0x68213bcb8d11b6 0x1520d0c899046e 0x13bc24d81bb1696 0x68434a818d09b6) (w 0x1a644e1889b0986 0x36430080770256 0x2f64405877113fe 0xd4404e40558fc2)) (q (w 0x1b3c254829706a6 0x222449386d1118a 0x1e6c03a879300aa 0x17b413b860113fe) (w 0x105419440558126 0x3844cb8bd91222 0x1f8403e8019046e 0x243430089ff1386)))) (q (q (q (w 0x13a427188d71102 0x242c46089d9026a 0x59c02a8b41122a 0x268a02ac0930bda) (w 0xd5426f8bc9079a 0x13a427180d906ae 0x25fc10e86cf0e9e 0xbd446c87e10d32)) (q (w 0x246446186f7013b 0x17b402a89091246 0x63662287fa80ab 0x1cac57780e301a9) (w 0x99c136827d0d52 0x23845148b2d081e 0x237447288bb171a 0x269c03487070e52))) (q (q (w 0x1e6c3c984ef0d12 0x6860ce88ca81ab 0x6ee0df87590945 0x282c13e8277897e) (w 0x53c0d0840f1696 0x27fc4dd807700e6 0x13bc06a812b0c02 0x2f6434489a700d2)) (q (w 0x1ce3cd87930fc2 0xbd403e818d06ed 0x1ca40b389231186 0x35602a85ed0d12) (w 0x2a0c03e88330ff1 0x17b406a807313b2 0x15c40b3805500ba 0x331202ac0270126))))) (q (q (q (q (w 0x6fc5528a0b0eb2 0x1d411b80e10342 0x27fc4778bd900ee 0x13436987e10c02) (w 0x59c4758387117a 0x23b4478887d0126 0x15447c88d30856 0x2ae202ac017004e)) (q (w 0x14942a440738f66 0xb8419e409388ea 0x35604982fb0d5e 0x20e41b385290f39) (w 0x28a4468414f91ce 0x1d3c1a2418d8bd6 0x68634487e1134e 0x1b9460e8a5d15dd))) (q (q (w 0x12cc636887684f7 0x245a14ac5d909b6 0xa7e48688c1005a 0x14e63680530a1d) (w 0xb4c13d80b31831 0x195405082a70c1e 0x99c136829d12e6 0x138c3cf87070f5e)) (q (w 0x28ec51486cf09d2 0x9a440586890f36 0x11f4472887911ba 0x17b45c688bb11b6) (w 0x15427a85710cde 0x9e2050c8d70b5a 0x13a44dc871f18de 0x239c34c880b1476)))) (q (q (q (w 0x239446d847d0142 0x28646e887911ae 0x1b3a139c79f04e5 0x1ebc07a8c1b06a2) (w 0x1e6c133826d0d6e 0x233c14383170d12 0x1b5213dc9391132 0x1b5c39d859d10ea)) (q (w 0x268c03a807707ae 0x6241a881c30822 0x15ac32c86550d9e 0x99c136829d12e6) (w 0x26e438f879f0e9e 0x202c3f084e909c6 0x9ec23e869912fe 0x16b427a85710bda))) (q (q (w 0xa9e33780a100aa 0x17640cc8c5100a5 0x2cac0f480d9107e 0x1bf44c9840716a2) (w 0x2a6c63e4199850e 0x156c57786ff0f5e 0x1a9c36e86e10ea6 0x99c136834f06a2)) (q (w 0x66438f83ab165a 0x2764143813509c6 0x245400083931182 0x15c4153890d1102) (w 0x28402a85ad09ea 0x233c016894e8333 0xd1c46842a79272 0xbd432b88c710ea)))))) (q (q (q (q (q (w 0x24ec1a881808553 0x2b843678287113a 0x99c13682a909c2 0x1c7c3cf87cf0e0e) (w 0x1a240c684e909c6 0x17b415386991016 0x66405085ad0ae2 0xe4c01688c08557)) (q (w 0xaac48689170002 0x66605085ad0332 0xd4c1a8826d0301 0xa1c59683170557) (w 0x1c1c2f688c50da2 0x242c40586890e3e 0x6644448927125e 0x142050c5710142))) (q (q (w 0x28402a80010726 0x1d403b83128143 0xc5c378826704da 0x1c7c06582728333) (w 0x9ce2f680c28197 0x12640d842b58ac2 0xafe21482bd8002 0x282161c4990001)) (q (w 0x27aa050c055057e 0x238c26d85d90966 0x22f401d883b18da 0x13b435a8819070e) (w 0x16b402a86990fc2 0x23bc47c88d310fa 0xe1a01dc0a111d6 0xec2b080c30142)))) (q (q (q (w 0x1b3a01dc02700aa 0x19bc15340a186ce 0x9ee48a88e504f6 0x255c217816b1621) (w 0x23dc287850d15aa 0x26ec3f9416b8a9a 0x3e08b8167001e 0x3a40a485071591)) (q (w 0x15440a1816b001e 0x12ec248400f82ce 0x1d642a7855b18fa 0x1d143f981430f06) (w 0x1894193836306ce 0x204c36784a900fa 0x22ec5c6800f11ce 0x13d446e887911ae))) (q (q (w 0x17b413d80550076 0xab2007c5710b5a 0xd5404586cf1066 0x20cc3f342a7906e) (w 0xd541c689bb05ab 0xb6e153840105f2 0xce40db82f901f9 0x23045c1840085cb)) (q (w 0x154408b82e505b6 0x1d45be42db82d6 0x9b417e86b50dae 0x13843f0813104ce) (w 0x47420088c7031a 0x5fa172c0ef06ce 0x137c1f484db0966 0x31b417a8ae701b2))))) (q (q (q (q (w 0xec2d682e50672 0x3c16d829f00aa 0x17b413d80550076 0xb62007c5710b5a) (w 0x3c15a427b8512 0x3e02a82bf00aa 0x26ec144cc471031 0x23e40b5811705f2)) (q (w 0x4dc3e489ea82d7 0x155c4c2850d1156 0x2c6c306849b1076 0x5ac47d862514e2) (w 0x204c34483270d6e 0xa1c47c80550076 0xee00788d3117a 0x42e09180770215))) (q (q (w 0x23ac00083870075 0x3c1c3403b801e 0x15401d85610186 0x198c16189ea8077) (w 0x3c01d84290012 0x28ea007c01700aa 0x235c47288db08fa 0x8143ce88d08077)) (q (w 0x1adc616811d1546 0x20da09bc6890d9e 0x3164426883f0216 0x126c45888a50de2) (w 0x1ad426f84d701b2 0x42e40983270fc2 0x4ec2868b0f14b5 0x21341438b2a8277)))) (q (q (q (w 0x86a0b5c8e5119e 0xd9c0a78137165a 0x1adc0b5880b0e3e 0x4ec3b741378d12) (w 0x136c26f84b307be 0x5ac0cc80d90f92 0x245447288cf0002 0x1adc2b389391132)) (q (w 0xd843a2414f8d12 0x1842194205856e 0x4e421b81610a1e 0x81441c81c30366) (w 0x9b41a7834d0f92 0x2cb426180010fe6 0x1a5444a81a91452 0x236c45d8adb0076))) (q (q (w 0x13d446e887911ae 0x202c3b8871f0ace 0xa8c2b5838480c3 0x173c2f3801112e6) (w 0x31641e587bf03e6 0x16424d84a504c2 0x1b4074850f0a12 0x256422f89a30812)) (q (w 0x59c08583cd07be 0x1f843a7879f0ae2 0x130c23e8813064e 0x98c40587711136) (w 0x172c4d140598d32 0x15b44b9410b888a 0x5440e141618ad6 0x130c27a866f00b2)))))))) (q (q (q (q (q (q (q (w 0x58434c87711136 0x70a02cc80b0f3e 0x4dc154815115c2 0x4085816100b2) (w 0x1a6423e84c310fe 0x15427a86951136 0x1e7c3b8871f0ace 0x1f843a7880b0f9e)) (q (w 0xa1c1554059801e 0x276446087010756 0x1c7c02c890d1102 0x15c440986b11016) (w 0x4de1558b2c80b3 0x23143688a29050e 0x18402c8889124e 0x204c38f86b1029e))) (q (q (w 0x1542b885ed1016 0xcf202cc017001e 0x24c34a81f709c6 0x101c1058aee80c3) (w 0x18437382ef0cba 0x53e14386250bae 0x2df445c8075052d 0x42c0f9c1c303c2)) (q (w 0x53c34c889b09c6 0x15c434a8387117a 0x21f42b3805509ea 0x23d447c88d311e2) (w 0x1e7c3b888eb11de 0x1ad440587cf0f82 0x204c35887e10e9e 0x16600b800f00b2)))) (q (q (q (w 0x1640078567042d 0xd54140818880b3 0x53e405871f023a 0x15448a807b0331) (w 0x1f7444c893900b2 0x17b446788e502ce 0x7542954189804e 0x12c42f282a103a6)) (q (w 0x82e03d821c83a7 0x86e3e2821785ea 0x11820b9c0e302e5 0x25f464081d383a6) (w 0x3c02a816704d2 0x15410d85ed00b2 0x6262f6818900b2 0x30c0da8557071d))) (q (q (w 0x3843c9835103b2 0x1b3c133826d01c6 0x1b4418b81990f36 0x2224493890b118a) (w 0x1540c4892b11b6 0x5c2f68059001e 0x86e1c38189804e 0x19637880651149)) (q (w 0x19407180e1037d 0x138c5cb81f2837f 0x6fc03086991136 0x13d40618557071e) (w 0x23d446988f110fa 0x1e4c3f086b5117a 0x1dc447586950f36 0x15402c80171016))))) (q (q (q (q (w 0x86c477800f11f2 0x181202cc0270312 0x30b45be8833029e 0x1b3c35a8b8d055a) (w 0x1862f680590fc2 0x229443c827b11ad 0x544573872b0de2 0x7ce044861f0313)) (q (w 0x1fcc2a68b810f85 0x202c3cf88d713be 0x1841a786810b9e 0x86e02a8059001e) (w 0x6640cec19d0fcd 0xa9c4ef8831108a 0x173c10d8b8306aa 0x1e7c030834f0d02))) (q (q (w 0x18602c85ed1016 0x18419c81b703e5 0x16402a84f50aa2 0x16d446840618bda) (w 0x7ce1b3816b165a 0x2dc17a84170311 0x1840a081f30672 0x202c344871f0d6e)) (q (w 0x164007805509ea 0x8645be40618bda 0x4243f94189906e 0x17b45c6807d0213) (w 0x67410e41f380b2 0x6240a78c2d00fa 0x1f8435a880b0e3e 0x22c1ce83168313)))) (q (q (q (w 0xbd441989391132 0xce410589d9055a 0x1643d981f30312 0x3c02a80610bda) (w 0x7c400182908117 0x1a9c37086f515de 0x29941ee836504da 0x2e344738a29165a)) (q (w 0x237443c88e51176 0x204c35880610ae2 0x22c2f6880b0e3e 0xa9405882e68007) (w 0x22e446388750313 0x83408e814f1656 0xd9c3678969185a 0x1a2435b87e10d6a))) (q (q (w 0xce410b80b6833b 0x1c7c0a08003033a 0x154030808b1016 0xe2f68059001e) (w 0x1fd2030c61f0e1d 0x28843858819037a 0x18445e408b823a 0x22c0db883a80c3)) (q (w 0xa1c0308551033b 0x22f447588d300b2 0xc2f687e10d6a 0x288450f828880c3) (w 0x6e403941f1823a 0x26ec08b899080e7 0x7c441d80730fea 0x166a039c8bd11a6)))))) (q (q (q (q (q (w 0x234c1b38ad90c46 0x79c50641f191f6 0x19408b87830a1e 0x23ec03d81e7914a) (w 0x1ad43c9806100e6 0x23d447587e10f36 0x15c4001887d11a6 0x17b402c800f00aa)) (q (w 0x15604387748007 0xa030c2f5016d 0xe02c8be5004e 0x236446b88a111b5) (w 0x1ce09e891880b3 0x132043c35506f5 0x2e0c0e48841108a 0x5ac5518a49029e))) (q (q (w 0xb1c08f80590e32 0x1f845ec880b0e3e 0x1b6202cc6890d6e 0x2acc2cc872b047e) (w 0x32d40cb8a29165a 0x23944708b8d11be 0x236446e887911ae 0x2aec405871f058e)) (q (w 0xc3cd87931026 0x242202cc05902a2 0xadc06e40b784a6 0xd840ec86af03be) (w 0x4f65f7800081bb 0xe6a0a8ca4900da 0x45c2af416b8936 0x138c314817a83e7)))) (q (q (q (w 0x9a45148b2d138e 0x17b4105c8bb171a 0x2364405871f0f82 0x237443c88e511b6) (w 0x70210bc66f0006 0x226c34a84e308fa 0x232446088c715fa 0x1dc43378a070bda)) (q (w 0x866001880b0f3e 0x86e49182651229 0x2d0414d81610d4d 0x554524425382ce) (w 0x7c103825302e2 0xd441a981e9038e 0x2cb44df8263043a 0x410d8a2905ea))) (q (q (w 0x1c7c10c82c7050e 0x1f8435a880b0f3e 0x1b5a0aac8130d62 0x28a4314823f0f9a) (w 0xe4c46281451492 0x24bc48580690002 0x55448c80eb124e 0x1ad440587c10e3e)) (q (w 0xc40986b10fc2 0x10c1a9803682ab 0x233c52489e101c2 0x4ac30080190bda) (w 0x59c44c892312de 0x307a10cc7e10d6a 0x14543048607031e 0x10c3a685051106))))) (q (q (q (q (w 0x2f6440587c1008a 0x94e4098abb0fc2 0x9f435d872f0831 0x94c132c32900f2) (w 0x27fc4e181a90032 0x230c62685910c02 0x202c46488c710ea 0x246c35342538006)) (q (w 0x5c213dc12b0536 0x7c103827b02a2 0xd441a981e9038e 0x2cb44df8263043a) (w 0x94c1438a2905ea 0x202c38f82190bda 0x204c35887e10d6a 0x9b4159401f88aa))) (q (q (w 0x28a4524862904ce 0x18042f688c5028a 0x24640758927125e 0x202c3e08155003e) (w 0x7e10b85ad0006 0xa5c14d807502e1 0x38c36783510d4e 0x66407a826704da)) (q (w 0x24542f688cf062e 0x1ad447288991272 0x54634486b70fc2 0x30141128a49140d) (w 0x23940a884290b9a 0x7020a8c5ad0aca 0x85e3cf84e309d2 0x2374405803b0d32)))) (q (q (q (w 0x16b433788d708fa 0xc46f801f02a2 0x1fcc2398bbe8433 0x202c3cf81a90bf2) (w 0x8d421485c50b9e 0x159446f85910432 0x866001801f02a2 0x9b407183511785)) (q (w 0x66459689bf04ce 0x223446482871452 0x202c38f890f1266 0x702129c8130d62) (w 0x1a6444d869509c6 0x702144c16108fa 0x138c274816302a6 0x28a4596813506a2))) (q (q (w 0xa2448688c113b2 0x17b4129859112b6 0x7c0a885ad0cde 0x202c3cf87710e3e) (w 0xc10c88131576 0xa7e08b8ade8523 0xeb2150c8c91492 0x1644151c5f908e6)) (q (w 0x173c11285ed0542 0xa4421485c50b9a 0x159410c880b0f3e 0x866001801f02a2) (w 0x1d142e783250bf1 0x18a4313834f0d06 0x5145148b2d0c46 0x242c0008393118a))))))) (q (q (q (q (q (q (w 0x24a42c889271112 0x1e7c38f801f02a2 0xc10c880b0f82 0x17142e782a2828b) (w 0x16443cf81450852 0x54410c89291016 0x7e00f80030aca 0x22ea0a2c21b11c9)) (q (w 0x16600f866f00b2 0x7dc066829700c9 0x15dc5cb83d303c2 0x71c133826d071e) (w 0x26e427185910ab2 0x1a6444d825315a6 0x1640aa816108fa 0x17b405b81450d2a))) (q (q (w 0x2aec405879f0ee2 0x7c3cd87931026 0x82c46c40598006 0x1c7c46e887911ca) (w 0xc4a05bc80b0f82 0x89c11483290df2 0x180407180e11492 0x251c4b788cf0256)) (q (w 0x59c49c88991246 0x1f8435a880b0e3e 0x102413e8328828b 0x11543748471007a) (w 0x2a41e6815180da 0x230c50a8af11762 0x59c46588c910ea 0x5140d488131576)))) (q (q (q (w 0x11542f6866f016e 0xc00f880b00b2 0x5c411483288153 0x38404c827b1492) (w 0x4d41a881c701c6 0x26fc169826704da 0xa1c51482f5165a 0x2dc0a281a90152)) (q (w 0x19bc02c84550bda 0x1f8435a880b0e3e 0xc00f88130d62 0x7fc24e81e080b3) (w 0x2d2c1e78b9704fa 0x242c0398b75071e 0x24ac48c87e117b2 0x1f2039c9271112))) (q (q (w 0x40a883930da2 0x2b4c1e6802300e6 0x24bc4948bb10c02 0x3ac49588db1112) (w 0x2aec02c89131232 0x7c3cd87931026 0x3740e140598006 0x2cb42cc84e304ce)) (q (w 0x2b6c34a8b971452 0x32d446b803b1176 0x21e447288e111be 0x202c3b8871f11ba) (w 0x1db201dc8131576 0xe3c5cb852d037e 0x156444d84c3029e 0x251c48a8c9d119e))))) (q (q (q (q (w 0x202c3b888991282 0x9b401180cc80e7 0x2ec41c78b9704ce 0x1a5423e889b0d1e) (w 0x23044638a1515a6 0x1e4c40587711196 0x204c55d859112b6 0x2642ac80908153)) (q (w 0xb4c04cc13501b2 0x1644054828705ea 0x17b401d807304a6 0xc9c55d86b10cde) (w 0x7c3cd87931026 0xee02c84f50006 0x99c1588a5907a9 0x2cb44e384e90046))) (q (q (w 0x1a4c56985991452 0x32d445d8b8d04d2 0x21e447288e111be 0x202c3e0871f11ba) (w 0x21ca039c8131576 0x188c24d8509083a 0x1564143860d0c22 0xc9c4a08947119e)) (q (w 0xbd409b40a99026 0x223446482871452 0x1ac4405871f1266 0x2e5c1db40b79026) (w 0x257c51d84bb09d2 0x33622a8473134a 0x8c0668ac70001 0x28545698bb1079a)))) (q (q (q (w 0x1e4c46588c70fe2 0x2dc40581a90f36 0x33600188131576 0xa1c17a80990439) (w 0x2a405b8591019a 0xec22a85ed00e6 0x7c40983271576 0x229201dc0590006)) (q (w 0x24a40f98bb1181a 0x244c49588db125e 0xc9c3c980590076 0x7c409879b1576) (w 0xe4c467401f8006 0x1f3412d403b805a 0xc141a883530086 0x17b40c688d1165a))) (q (q (w 0x24ec44e8c7113fe 0x1c7c0b38925191a 0x1ac43f086b51016 0x16634486b71026) (w 0x2421d808f10f5 0x2661c988c480e7 0x138c27483470cb9 0x26dc3cf87c10f9e)) (q (w 0x237c2c886251016 0x237443c88e511ce 0x24047817e8153 0x245c02c8bcb046a) (w 0x202c3b8879f0512 0x16b42b28943129e 0xb450340598152 0xb446140cd9272)))))) (q (q (q (q (q (w 0x13a41a340dd9236 0xbd44db88c710ea 0x2dc3cf87cf0a42 0xd5c405860b0d9e) (w 0x16406685ed0c4a 0x16b400f80030152 0x4391809880b3 0x24c4312859106ae)) (q (w 0x16446d892f1252 0xf0202cc01f0006 0xbd4395861101b2 0xf342f688d1050e) (w 0x253c4a485591762 0x204c1938abb1286 0x33654982788133 0x223c09ac4f70ba2))) (q (q (w 0x24e444c8941128e 0x4de40587cf0f3e 0x19d42da889101f5 0x83409b862507ba) (w 0x2641ab85eb15c2 0x2a4405871f0f9e 0x26602c801f0006 0x8345cb84bf0229)) (q (w 0x1e741ee818f0bae 0x1f3c55d87930d9e 0x17ac333871f0f82 0x202c409879b06ae) (w 0x24bc49489310c4a 0x24ac46d8889124e 0x7c02c80991226 0x1434491401f8006)))) (q (q (q (w 0xa0c17381170256 0x199c306849b0516 0x204c19388991272 0x89c12485b880b3) (w 0x173c5b485fc8133 0x2a61a7839d0d02 0x2a44b480f5140d 0x202c3cf88e51272)) (q (w 0x2a62d686890d6e 0x224c4038c451099 0x1c7c47280a900fa 0x1140da40a99016) (w 0x22940b88a670032 0x1cb4145832d0656 0xd4c35781d90f7a 0xc9c3f086b506a2))) (q (q (w 0x301449140459026 0xb9c59081790812 0x108414586070992 0x20cc3de882b0e5a) (w 0x9bc15788070e8a 0x32cc022896900b2 0x202c38f88991272 0xc9c55d87e117b2)) (q (w 0x11202cc5591026 0x16436784a904da 0x1e4c05489470ab2 0x2504472894f0f36) (w 0x7c00189391132 0x211c221882480b3 0x3ee30f8b508153 0x28fc2ff824b06b1))))) (q (q (q (q (w 0x164417e8301073a 0x51654d89c6826f 0x1f043cf834f026e 0x16443c88dd1016) (w 0x5462d6800311be 0x25a40a5826f0401 0x17545a341558d9e 0xbf4180839d147e)) (q (w 0x2374405879f05ea 0x8c0a2815510f2 0x238465a8ad30d26 0x237c0aa834f02a2) (w 0x202c3e08059003e 0x51600188131576 0x208c40781371049 0x110c42341518606))) (q (q (w 0x20c4422813682f3 0x16b40a881790886 0x5e6622880082a3 0x300a0c7c84700fa) (w 0x1f040c7867f0c46 0x63e1aa834f1016 0x6d6221807d05a9 0x1e7c1aa8151031d)) (q (w 0xacc5be41519016 0x63e3f086b5010e 0x326a0f9c5cf1675 0x99c3f2818f188a) (w 0xc0c17e882304de 0x9bc16a42018602 0x6414580368417 0x2cac0e4823f0086)))) (q (q (q (w 0x1ad404388b916fa 0x86634486b70fc2 0x80410c84430415 0x16b40a886cf12d2) (w 0x51400f800300b2 0x8060118aec82a3 0x2b4c10dc6d51762 0x212441888450ab2)) (q (w 0xbd44098abb1462 0xc0c07e84430602 0x89e1a9835106aa 0x156436a82010aed) (w 0x21142c8826d15a6 0x80651888491062 0x188c2a681f30d09 0x1f40bc85911806))) (q (q (w 0x1f043cf80fb0402 0x204c55d86b11016 0xd4c1a88355069e 0x89c0da82270952) (w 0x26410d40fb86aa 0x203c412855915a6 0x24ca04cc8271046 0x98417381e915a6)) (q (w 0x894036828b0002 0x2df459582190392 0x1ad4105811d010e 0x1adc4098abb0fc2) (w 0x1b3c18082fd0d12 0xce20bcc96904c6 0x2640bc81b58bda 0x2cb417e83030602))))))))) (q (q (q (q (q (q (q (w 0x54407d86cf12d2 0x1c7c02c801f028a 0x1e4c4098abb1016 0x61a04cc0030f36) (w 0x1e7c1b3813700fa 0x227449d89431016 0x2cb41c440fb8b5a 0x1c7c02c801f01f6)) (q (w 0x3ee04c80031016 0x24ec17a8301168d 0xd4c1a88023113a 0x174c2fc413791ce) (w 0xfc40fb41459956 0x27946018745098a 0x1f041a881370952 0x227449d88e71016))) (q (q (w 0x25242ac8bb115a6 0x4de4098abb1286 0xbf41808267168d 0x4dc3678969165a) (w 0x2b4c5d88023028a 0x2ba407d89490ab2 0x2644a1893b113a 0x1c7c3cf8abb0f26)) (q (w 0xc40588130f36 0x16b401d405980b2 0xee47280011272 0x7dc2c983ef0aed) (w 0x2b6427b8b970c56 0x251c2e88559166e 0x26543ca820d0076 0x29342f586cf149e)))) (q (q (q (w 0x22644a088e506ae 0x7a416e403b9272 0xf3424d8a3914e2 0x52c0798c6509b6) (w 0xc9c32e82eb171a 0x204c2c887c11576 0x26631288df1016 0x19bc10c81b501dd)) (q (w 0xec1ab86cf05ea 0x1f3c33a85d10bd6 0x2641ab86251016 0x164001801f0076) (w 0xee2f687a6803f 0x16608b850f0855 0x262c058828305cd 0x5ac2864099914a))) (q (q (w 0x3be08b842b00b2 0x173c079c68111f5 0xc9c07788d281f7 0x3be3cd87931026) (w 0x2bdc036860111d9 0x11145e7413788de 0x11cc51d8a370bf2 0x15e41e68023026e)) (q (w 0x23e42c888f117d6 0x2aec405879f11e6 0x8e47588ef1026 0x51608b8adf0855) (w 0x1bcc3a6851503b5 0x28c138840911da 0x5140b8806d08da 0x4dc1e68a39040e))))) (q (q (q (q (w 0x9142398481090a 0x23c45498a3f0bf2 0x220a09bc59111a6 0x894476842b1746) (w 0x17142e384090852 0x52e3f08bd911a6 0x173c09b8145013d 0xa2447580230296)) (q (w 0x23e4469856511de 0x202c3cf877111e6 0x2aec3f08bd90d6a 0x7c2d680031026) (w 0xe4c30f88bc813f 0x25400087f51066 0x1f8435a88a502e2 0x1f8c5ca88ea826f))) (q (q (w 0x47402c883b0852 0x17e423981370856 0x23e42c888d3147e 0xc405879f11e6) (w 0x1efa02cc01f013e 0x10ac286867b099a 0x8942e3409f822e 0x27c07d834f0262)) (q (w 0x234c2b280590b9e 0x166001801f11f6 0x28fc28f82630279 0x264659865c813f) (w 0x3cc33d834f0c46 0x5c4036809f0b9e 0x23d42bc81e901de 0x1ad455d805913f6)))) (q (q (q (w 0x204c2c8879f0f82 0x21f447d880b0fc2 0x23cc47c88d311e2 0xd0202cc003003e) (w 0x45c3128675065a 0x15ec1e68c64813f 0x7641778209117a 0x13b412682791032)) (q (w 0x90c32e865b09d2 0x2714292852106ba 0x23c443e868b0cea 0x1f3c3e0862511a6) (w 0x3ce4098abb1016 0x17740fb82ef18ad 0x3cc3eb84e309d2 0x16443cf88f110fa))) (q (q (w 0x26dc40587c11806 0x164312800311e6 0xc1a079c01f11f2 0xa1c14189d10d0e) (w 0x126c17f8a711032 0x27c28685db0bba 0x45c215811d1076 0x189446988f110fa)) (q (w 0x202c3e787c10f3e 0x27e4778813064e 0x20ec07dc9d10aa1 0x234c47680b9026f) (w 0x1adc5ec880b0f9e 0x2e63f088ef0d12 0x4f6475870b188d 0x4f44ce84870145)))))) (q (q (q (q (q (w 0x40c03688190172 0x23bc04f88a502e2 0x15944db8c0301e6 0x164312866f11e6) (w 0x1ad440587c111f2 0xec001801f0fc2 0x234c47c80590c4a 0x226a00fc003003e)) (q (w 0x5ea01dc47d085a 0x28a459689c70562 0x138c2f688bb171a 0x239443c88dd0572) (w 0x1f0438f88d911be 0x166001801f1016 0xd3c34086610cfd 0x16446d8155013f))) (q (q (w 0x237c405879f0f82 0x166646800311ca 0x26fa05cc5ed1899 0x38c13d80f383d6) (w 0x8741228351065a 0x221451482f5165a 0x1ac4405871f0256 0x248c48e80b91026)) (q (w 0x6e455c40b98256 0xc05c80588207 0x45c00f899080b3 0xac40fa405980b2) (w 0x267c4e3826d04ce 0x22ec5c68a29102a 0x7c40587c10bda 0x237c472887911ba)))) (q (q (q (w 0x2b0426f40b98006 0x5162428cc6827b 0x52e4d28a190795 0x54635787bd0c6d) (w 0x1d413682670625 0xb2c03e4155862e 0xc7411288071106 0x137c1ec83cb17ae)) (q (w 0xa5c199416b81b2 0x2294344807d00de 0x1dbc063801282f3 0x52c078803d0dde) (w 0x1b444c83430652 0x201c0d9891508a2 0x24540b5856302f2 0x2134415845102aa))) (q (q (w 0x36407080e300da 0x2294300814f1052 0x253c49185ed119e 0x7c00189391132) (w 0x2002009c0b900b2 0x31e49488251066 0x230c4658bdf1181 0xf6454e83ca82d7)) (q (w 0x1be0378256836b 0x2234464804d1239 0x1e7c3b8828902c2 0x13a413a41b99016) (w 0x270c36784a909c6 0x276448688810572 0x6e60dc890f1212 0x31a0edc2591189))))) (q (q (q (q (w 0x1f043cf870b013e 0x229406f87e10d6a 0x7ae405871f165a 0x2cb40f5809f121d) (w 0x1f043cf871f03b6 0x1f8435a81711016 0x2d2c23e809c813f 0xc4a04ec7e117b2)) (q (w 0x2434440826d082a 0x2cb4122809d1212 0x1ec424d816b1452 0x2f64405871f01da) (w 0x1ad40b8801901b2 0x16b42b188a50fc2 0xc2f6809f0372 0x16405c8013003e))) (q (q (w 0xc7454e814a813b 0x3b606c8801013f 0x2ec42ab8b3d0209 0xf341ec81a901da) (w 0x204c55d880b09be 0x1f8435a817100da 0x1c5a076c8a501b2 0xd3c224844b0366)) (q (w 0x26940788847104a 0x20040a780df165a 0x202c38f81671192 0xf420a8886820b) (w 0x1e0435d855d00f2 0x77c0fd849b096a 0xae427184e909b6 0x10dc0828bb10ad2)))) (q (q (q (w 0x8e426f83cb079a 0x1f845ec84550686 0x6403688131576 0xa3c40581a901b2) (w 0x4c00f80ed0ac6 0x5c4452809d0172 0xc2f687e10d6a 0x5e4063403d80b2)) (q (w 0x24cc44688c901be 0x1f8435a8171114a 0x2314504854c80f3 0xca40218882818f) (w 0x31c0708179059e 0xf3451c8bb10ad2 0x6406c845509be 0x1ad40b8859112b6))) (q (q (w 0x204c55d88a50fc2 0x2742f6803d00f2 0x2e402c801f0006 0x1544498403d8026) (w 0x227449d8917009a 0xe41e5404d924a 0x269405280a700ce 0x202454e81b3009a)) (q (w 0x98c427806f105a 0x6340a780e101be 0x1c7c06c85ed11a2 0x202c452806d0032) (w 0x24ec44e89250c02 0x16400f8013007a 0x7c4cd40138172 0x164452801301b2))))))) (q (q (q (q (q (q (w 0x1fc41a489a48027 0xa0436740398146 0x248c09585ed119e 0xf600988e506ae) (w 0x1365048ab508d9 0x29940ec81ed0475 0x237c46c836504da 0xbd459688dd10f2)) (q (w 0xf746268a29173e 0xd9a02cc80b0e3e 0x65c596861f0886 0x1c7c43c88d91176) (w 0x19e009866f1016 0x2e7c0988301041d 0x19c1ab818d15c2 0x1c7c1ee85ad00ea))) (q (q (w 0x1640b888a51016 0x1f8435a801f007a 0x4c33780030bda 0x28243a488da80cf) (w 0xf2c20f846d08e6 0x137c1ec88d9153a 0x10c073406f81b2 0x4c418188750162)) (q (w 0xd5c5708b9f1316 0x64033825500de 0x164452817100da 0x202c3f0871f0d6a) (w 0x4c33780030bda 0x6ea01ec03d003e 0x282c13e85050a3a 0x645ec8075081e)))) (q (q (q (w 0x22943f086b502e2 0x193435482d280b3 0xaec07986a680cf 0x49403380e3052e) (w 0x146401840678252 0x6dc504854e813b 0x95440b809d11b6 0x229402c80d901be)) (q (w 0x2cb41b3836500ce 0x236445d8b8d07ba 0x237443c88e511be 0x1c7c0a088130d62) (w 0x4c33780031016 0x16600f85ed007a 0x19e626812b1759 0x6419484311185))) (q (q (w 0xa040e580b10086 0x22944c5813102e2 0x22408080670422 0x1ad402c835715c2) (w 0x202c38f81410fc2 0x17b401e80130cde 0x15bc2b686748027 0x1bc405a82d8807b)) (q (w 0x264400940598e56 0x1ec4528117003e 0x137a009c013003e 0x32340b780d9036a) (w 0x1f845ec818480cf 0xdca03dc8eb0c02 0x13a42ae80310dba 0x7c14482b90046))))) (q (q (q (q (w 0x23cc47c88d311e2 0x1dc42d6842b11da 0x23bc001880b0f3e 0x138c65340238026) (w 0x1f2c4ed889b09d2 0x23bc4e180230a32 0x16b421588f911e2 0x1dc446988ed0c02)) (q (w 0x4c3f08bd91016 0x67454e8ab88047 0x41c988bd0c3e 0x3640b388eb0da6) (w 0x1ad446988ed13fe 0x7c00980230fc2 0x3640368023009a 0x234c00f89ff0c02))) (q (q (w 0x5f2011c01311da 0x146427484e31812 0x27fc47888fb1852 0xa5a026c8ed1386) (w 0x78445e849b082a 0x13a427185ed0ef2 0x270c026866f0572 0x23e4478887d003e)) (q (w 0x23d42b1842b11e6 0x2f6446988ed13fe 0xc00980230fc2 0x1d40598276809b) (w 0x21f44758aa51416 0x180400c88f50856 0x2f6446988ed13fe 0x31143fa40898fc2)))) (q (q (q (w 0x26bc41d8a3f012a 0x44447d81210ba2 0x13447780890b22 0x1e7c3e78bd90d6e) (w 0x180440587e10d12 0x7c476802311ea 0x4c47988f911a6 0x85c51d40138006)) (q (w 0x4a011c80b0d32 0x284a026c01f145a 0x9cc00940898852 0xc0268563003e) (w 0xefc21f81c08027 0x4e00b8012803f 0xbac33f834f0d9d 0x2aba026c0130cd2))) (q (q (w 0x17842bf85c70676 0x192432383cb0fb2 0x4c2d185a1009a 0x2561a784b6809b) (w 0x22d41e582eb0d9e 0x13433286470cda 0x1afc3cf404d8026 0x28e0f287f11182)) (q (w 0x9ac3fd85f10ff1 0x202c3cf85ff04de 0x163c3ec80a5879a 0x29e00986690c8e) (w 0x1dc1c983130145 0x103c09581fd00ea 0x1fec3fc87ff0fd6 0x9b4133826b0fe6)))))) (q (q (q (q (q (w 0xbac34d81451396 0x1fe2051c58f014e 0x1d3c13587fb0bd2 0xf343f084a900fa) (w 0x199432382eb0fb2 0x1340a380a30cda 0x136009894502ce 0x1ff449883571199)) (q (w 0x28e46d890b01d6 0x1d3c0af834509a1 0x28c3f0897f0d6a 0x2072026c945009a) (w 0x278406c883f0322 0x28e4ff814f1052 0x59c23e88d71682 0x17b42d340a78dee))) (q (q (w 0x552053c04d014e 0x664058c6010032 0x24642f680b5918a 0x236c44489271216) (w 0x1dc0aa40a7814e 0x242c05a89188173 0x2d646d8889124e 0x36406f804f102d)) (q (w 0x27d4216816f058a 0x1f844bf86b50e9e 0x21e446c88bb15b6 0x14b2063c16711ba) (w 0x5b4075c76d0822 0x25fc0cc81bf0986 0x4ac442891b12be 0x3b61bc8c4d024e)))) (q (q (q (w 0x232c550822f155d 0x31645a5826102aa 0x137c2e7849b0b06 0x36413185f909b6) (w 0x2f64193806d00ee 0x18044ff868f0f3e 0x163c40587e11026 0x202c3cf40f38b46)) (q (w 0x3ce079810182c2 0xd3c06c804f165d 0x53c4f081991082 0x40407988851186) (w 0x59c2d180c701da 0x159a079c5ed0cde 0x31c54f86cf012a 0x2ac49640958bda))) (q (q (w 0xac06c80e709b6 0x1dc24d8c5902aa 0x3640b884db00ea 0x257c45286b5064e) (w 0x3b408087e11026 0x191c1e58437012a 0x3cc336866505d6 0x29c2f688b50cde)) (q (w 0x2302015c013009a 0x242446b8b410146 0x1342f681670056 0xae2f680b50002) (w 0x1a42026c26d0755 0x1adc46b8917050e 0x169c37b868908fa 0x23643a488e6812b))))) (q (q (q (q (w 0x323405888a48147 0x29e492889d11a2 0x1dc426d89e30a01 0x1464056854901b2) (w 0xbb413d40b18256 0x1b3c136826701c6 0x230c4f083170332 0x29c1ab80b1110a)) (q (w 0x245a053c0a30202 0x28c05389090162 0xac2f680b5012a 0x29e23e88d6812b) (w 0xfc41fc834b12ed 0x18a058c72f03f6 0x29c23e891702be 0x136178804c818f))) (q (q (w 0x1e340ec81d71519 0x49421e823b03fe 0x1de03b817281cf 0x39c06b82370a65) (w 0x2804034804d00ee 0x1ca44d389e3149e 0x1df43b887770ee6 0x235c45d85190a92)) (q (w 0x15c446e887911ce 0x126c1e683b280d3 0x8dc4a484db09be 0x1d240b389ff01b2) (w 0x194c0348749122e 0x662034c75b018e 0x31e46c891b110a 0x31c11b812d123d)))) (q (q (q (w 0x246c44280130ca6 0x242449288d91186 0x4c04a875b00d2 0x8dc0a640698bda) (w 0x249c48c893113fe 0x1d6c03488db1112 0x1a60098653012a 0x2d6a022c5590089)) (q (w 0x26bc56c8ae10b1e 0x98c5f840c786ae 0xcd418b830505a2 0x24ec44e8001050e) (w 0x1b404e88d1122e 0x204c35886010256 0x28aa06bc6890d6e 0x136c19082df07da))) (q (w 0x28c45280d901be 0xec174889b0986 0x235c45d8adb014e 0x194c46e887911b2) (w 0x1d3c35a880b0ee2 0xe78fc2 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,174),(1,1117019714067316767),(3,1805962143481282566),(4,14698537099),(5,1040418382992457758),(6,1523745),(7,9150643533478849101855),(8,98967590600843),(9,136352328269855),(10,13893157015),(11,33),(15,7464233779847474707332665858228301),(16,2535598340524221206903788415500320),(17,2515318404382648894076136465227808),(18,96721149830542548432846878),(19,1892559),(20,120410080518291),(21,344404141326167569812631898524319268208671),(22,309519770349819128640803627040),(23,309514329630133965006055931930),(24,414381195644887066),(25,53198971783196262018416775),(26,3205006984895945534208767428935710),(27,32038157726939636452900870),(28,581898014790524409870815772688),(29,3925385819705525377156455075451391926396510235),(30,208915598712892),(31,309515236545769524621889232925),(34,11327975890574078750878162870874427112702353866783),(35,58830448975883),(38,1441187618577784864),(39,38385880409104717546043189541492367475),(40,8671010166566150332530),(41,8670956116225004118170),(42,8523382166934332498065),(43,14698143891),(44,122514779394514645811241173380281888104470),(45,4746653355892999837050313785360439),(46,1058472921126355058),(47,936862535705043083),(48,76171477274726769692713015),(49,4612122918173140279328),(50,123615579906890551083130902),(51,47525012556335289243958113809715167263),(52,4685791281475193810644015610331167),(53,15089589791725851959306),(55,39050494454038896384899596524366069783),(56,19647258430245742634549270),(57,71032472508611137990008890),(59,10551893424771143294983),(60,4665404849845334543729540785758234),(61,34231515354293661120805023704944992282),(62,35737886253073),(63,139104932528309),(65,932325396946477086),(66,8302016730051875758218),(67,292766414190927901),(68,129207314800754),(69,389320416189556337433442970694880738926621),(70,9187519000631897063538),(71,1058466322848276615),(72,916183833466578105988018880562),(73,12987070831176561827872),(74,38386002177844787696795803369838215199),(75,321026965525019457111936381779941646952060755439140870),(76,19109822904841900322993826641530314778),(77,7379418291746131566737),(78,4612122917621169643546),(79,8670902042239458984050),(80,76169411023201239434723360),(81,76170370253860637745037344),(82,4746623651378641684068551990313025),(83,927843784329928762),(84,1035951616198672408),(86,309514329630138465305336471574),(87,5111746643765315411758913308508191),(88,534985032062155693550524029840168015487052),(90,4543799555341645319420775858700319),(91,569507428660697427955360948256),(92,2028436574538595664733254357082127),(94,74960116142554318387806238),(95,936862533691777099),(97,1017933924792713330),(99,792356885387082334173909180448),(100,4611978784842451255321),(101,68457675924644693035218498172202795040),(102,1010270297844447314020462764125),(103,170157800778040553344680790671031628202009),(104,1121524415823773900),(105,1526775254897754184),(106,3925101312742167678799194081404364583195639833),(107,343038857168880738868561829945928069677087),(109,9298217483321558556807),(110,4422015941553539122365721855090720),(114,30829084315358019092299782),(115,2776755874217435801866341686364140055573037087),(116,8080583733674698309770),(117,67793143044010040792688822061474480142),(118,2431034426963279263726448010755176693791711259),(119,475425194379431181811578036251),(120,954876934013198478),(122,6368961373795884011951493940174897),(123,70726772624412777812230184),(124,8080511673881502826610),(125,1013396238089584704),(126,123707944271896),(128,6778789967),(129,123709286490257),(131,52178486666293329288804682820804288534),(132,1013426476873629712),(133,911224822743391332763997691981),(134,614076294640216583453972627486),(135,134697892724818),(137,53332220125216),(138,247613398103517349159771635746),(140,15089589791726120427526),(141,1121530463070601422),(143,981886983817388059),(144,940939013525403961419945697309),(150,2535598340524221206903788348391456),(151,1058466322848104562),(152,32989308600346),(154,4103507275493608906704057511201968763124858912),(155,8301899608416835862556),(156,707150362641645626),(157,120409946300555),(158,116562125750422),(159,18136064199188913963876374),(161,557129238669591904271804588063),(165,954876934147416206),(167,2398342472198974070813),(168,511805285337479959051515517612377982173218),(169,247617327407619541427951116322),(170,16616952418620175685494819693216784390),(174,5111746643762880135263422631075872),(176,202316918300751),(177,2028481148541181603076424155406370),(178,41875225666765682281068367620868407326),(180,5111721883150107574207346314051614),(184,1288047087694594062),(186,4746559272451342255168236735086624),(187,792356585627828941550120304672),(188,16616668450029234390092447658587332623),(189,168796671310351851357447636595587059949602),(191,1135036308512653446),(192,51509653890049997393332488773183012898),(194,856683827031219585549185794063),(195,1135030811692597264),(196,1193225991038563485151610531389329626622017559),(197,11806208973589176360985),(199,17614299346060539164616153832834195485),(201,960673812940915499691307376719),(202,16926990841650492131721238),(204,2028436574538595664733254357082134),(205,12765561280206480253002),(207,136904701190279),(208,360331403046674449),(209,14094114963),(210,29318849468124207614500886),(211,7018293133813522750213142809591839),(216,1058466322848497798),(223,1012658830597341971164761939978),(225,307039356319764441765379637276),(226,80273610948643),(231,98967590600871),(232,94018043199622),(233,70730240959116493882179698),(234,124804368777350),(236,14905419600110310195234),(238,95117554827398),(239,1824012830304206920),(243,4036732989058965424496084658378625555399696406),(247,1414163272303001611),(248,6369300603522197356158538094567488),(251,1837523629186318408),(252,1013423729169260689),(257,1769933346462318598),(258,2028481148842970336122312218394653),(265,63140865398124028221031242144504447048),(268,284758247968199719800367472669),(270,19647221536770239666315286),(271,1013429773462618136),(272,66196436693304502038814734),(273,37782953631507184999530530),(277,1193230081073897613502191620003070664092303370),(278,16617317568843617110169848269150330906),(280,47756148903451859592937502),(281,517972787932479526),(283,129208119345175),(286,15089702383366206349318),(291,1612398074918617126),(294,14942425704640249831496),(295,9335174021861546049650),(296,1058470170803470504),(306,144294845125146088174376983191501622296582),(309,1053947875585507377),(316,15053106169082507141192),(320,18136064266755552825303066),(326,555396320233986056471815510634630555992074),(329,9150296712870456139806),(330,71032915284509902316421174),(331,14351814606019314769930),(332,128108541395150),(333,14351832620417824284678),(334,37480722275694266527842348),(335,129207314800667),(350,1058472920723611850),(352,1135044010866016371),(354,1139514620849135674),(367,139104932905173),(368,15052993577442018426905),(369,1058472916629209118),(391,16712007737),(395,2028436574538595664740951072702495),(397,109412398879115155631464527),(400,36271464338120168576712728),(401,65892287042749350055206967),(402,1837523629186359375),(403,3449203),(404,23575307942155871548686342),(410,156547503083042128428006817740758154731546),(412,123707273224246),(413,139103993348269),(415,9298280535914895179891),(417,13892763783),(418,100955857835763100998164497),(422,2535548817784198423395765091368994),(435,1135012671697158205),(439,52174227224088951577941800193437548550),(440,5111627788824797183853636775968800),(449,85214298890262),(453,562985691509096480),(454,15100739608),(455,13355924648407215857675),(458,475425196851330895593882255386),(460,1139547610358661234),(468,247603725516224686323537100806),(469,1441187618644951072),(472,8265006138415519318049),(476,442401),(477,986403780672331923),(478,1062978719373975691),(481,127008761258150),(496,13490135175),(497,1121530463137849554),(499,23575640055607891937320966),(505,18438295717155610491609113),(507,563003285037121565),(510,10551785325185745502233),(515,11437499272096421175334),(520,436892599731879950),(521,4594454426481904971312435668162447631014182944),(525,12175328519691929477130),(533,8043645209524696244251),(541,1058466322848129171),(542,114859759342597481028821024),(544,1711502556964683836),(545,15100780697),(557,1504246261309063238),(558,1504246261309063182),(580,7859020125214430339211),(592,1522266157712302098),(596,35737886392352),(597,120410819158130),(598,1058459725644292241),(600,14698569842),(603,139103993176252),(604,981901281160478835),(611,819754099772031030),(616,9298140877039728304144),(624,9297996782740225589302),(629,1504284744283185166),(631,1630431714076123171),(635,8295815045245809864730139389345824),(642,1558295504352788506),(649,63779392602162),(659,118479157797546218477649944),(666,53332488683552),(667,563012631691485213),(668,159),(685,194620672491619),(688,129208120270962),(689,15705358563),(690,15436898419),(691,15705333875),(702,20771621605574722358410737808524582946),(708,562985691508891665),(716,13208413748962376736809),(719,13282196222757367775272),(722,9335174024061777281193),(723,927841585306673206),(733,12214255646),(748,15503376519),(757,562985691509030944),(758,183),(760,481935193277063238),(768,409860003831472142),(769,130306826453197),(778,193),(779,6715317436811363737627),(783,1013393482733314071),(790,1139539913509396685),(792,7084261372214187917342),(794,13724918087124272185396),(797,139104933027954),(798,136905641074802),(799,1053955570891857998),(801,35737886261265),(807,74960485185573316563566622),(814,1693419988130267192),(817,14698496147),(819,63779392733266),(821,136905574121529),(824,4612212999513684181024),(826,1711436585663037500),(830,9335174026812368273522),(836,432),(840,94905288935630121780789279),(842,12987052816778052313120),(844,53332220174368),(846,7084369466306188484638),(848,13577366647034503503951),(851,14315123789751604543522),(855,15089887040847405711394),(856,3449143),(857,139104596959389),(858,3514655),(859,3547451),(863,15237370936287136309265),(871,35738154893344),(873,539804123892523433964757057568),(874,14499591230488700059682),(875,32040223802813787805122570),(888,17594266599438),(891,981897974974726225),(893,3187015),(896,436884902009831455),(899,3547447),(902,3416379),(904,11806208974138932191257),(905,129207784136843),(910,711649014735487006),(912,120410617798861),(916,3547457),(917,30790016974870),(918,921139219441970303187357696050),(926,1035908187906162790),(930,15089887047994768236578),(932,563003285842821152),(935,3514703),(936,86446239720617418101612566),(937,3187027),(941,16980582514),(944,119860660609139),(947,127008291520662),(957,1053922586415644778),(963,1228871),(964,896344759403363218228358414410),(969,3416427),(971,927828391167139870),(972,29319698112917294823981078),(973,3408064),(979,579425458704555253046377447483),(980,1139547610359103688),(982,777474102996887604790609461278),(983,3416435),(985,139103926132850),(988,123709756645490),(994,120408737988662),(995,187),(996,127008761045127),(997,563003285842886688),(1000,8634062628077853401235),(1001,1794195),(1002,1135035763991093344),(1004,119860996128883),(1005,616564261504849560192244039702),(1008,428),(1014,120410079911963),(1026,14698078355),(1029,413),(1032,15638012054),(1033,420),(1034,7084387426824400338976),(1044,3357573164031870754841),(1049,15100747921),(1050,416),(1066,8634058098081557733406),(1081,139104597393612),(1083,819735405792378934),(1085,837749804301860922),(1095,1711436585058926652),(1097,11806208973589243494429),(1101,1585320401323024416),(1103,1134987379708313724),(1106,17594266632214),(1109,120410617774219),(1110,916146359274931756155043266610),(1111,129207784546474),(1114,127008224387187),(1147,14698586266),(1161,8634112177563386011744),(1168,911200039874679658851469107230),(1183,9298167939323516395550),(1190,927847082864812096),(1194,1139547610761756872),(1196,1504255607157899334),(1199,53332220182560),(1201,292766414593589277),(1204,35738154827808),(1206,10551947470165694996502),(1208,1504255607157899278),(1209,1657384043480358991),(1210,139103992914077),(1211,827043686533867342118183862342),(1212,100957333674368742474727496),(1214,14697947250),(1215,53332488618016),(1217,8486484160886587252763),(1219,837768498281513018),(1221,32989308665882),(1222,810742502202261534),(1223,864790096045736000),(1229,14698070130),(1231,66527366414392),(1233,1504253408134668358),(1234,116562259992721),(1235,3547423),(1237,139104932561010),(1238,139104932528242),(1239,68726658236496),(1241,86441775180659589822799886),(1246,1139539913509036205),(1254,563009333223759931),(1257,86446239720617418101612558),(1259,3514721),(1264,517946946456313882),(1269,864771402066083904),(1270,1008886590141939808),(1271,124806650757288),(1275,120410416455834),(1276,139104931954745),(1277,8634112159971199967296),(1279,409860003831472150),(1280,3416445),(1281,120410080493651),(1285,12765628834750780792858),(1290,8634112154473641828406),(1294,199018785882147),(1297,9150449851754554531870),(1298,16712106041),(1300,544971292731113504),(1301,69521278363136448215449715),(1302,15772377202),(1303,30225285546889652440727562),(1305,123708950945937),(1312,8633787858466026315806),(1313,1035948325114331336),(1316,517946396431958042),(1317,8486340030308973068315),(1320,2028466290842674116885172300431366),(1321,1139547610627539144),(1322,138554371612844),(1333,9298275992726473170974),(1334,68726658187306),(1336,13651153631026661179442),(1337,35738154696721),(1338,139104932765865),(1339,16980582581),(1340,1058466322848465038),(1349,16980541501),(1351,68727262240860),(1352,116562125267079),(1353,1657384043413250121),(1359,1121523315976298665),(1360,16980476085),(1361,11585073225236054728730),(1365,139104932765884),(1366,542278794823679445675146977338),(1367,98967590625448),(1368,12886204480),(1369,109412029908202684592807978),(1371,292766964819165209),(1373,3449191),(1376,116562125750471),(1378,12885426206),(1382,16710967353),(1384,70730646787462470421659686),(1389,8265069188805604884512),(1390,136905574105288),(1391,129207314800794),(1392,11806479192865622130720),(1393,136904768422005),(1397,103908211294240),(1399,93702598165047054264844328),(1401,129207314784410),(1402,8080493645739030790198),(1404,16712106153),(1406,1008919578443186230),(1407,15101231311),(1408,12987070831177366765585),(1410,1135036313881641130),(1411,86445058993852977741291542),(1412,15101173963),(1413,371),(1416,127007620407462),(1419,16980541613),(1420,1585320401054588960),(1421,11585118260681968443421),(1422,11806479192865420607517),(1425,1040451924406165709),(1426,1098995420422660244),(1427,1630371791766306890),(1430,11806461178467179749408),(1434,30225396254380090508771338),(1436,563013182521401386),(1438,1139539913509298381),(1439,139104932765880),(1441,126457931743432),(1444,123705595469969),(1446,123313975794438577060413468),(1448,11437499272096421175318),(1451,1657384043010334737),(1454,139104932503705),(1458,927840490828922958),(1462,981870484633411611),(1469,1008905284121591904),(1481,1720455),(1483,1630361895557636173),(1493,139104932561077),(1496,1612355193965133894),(1497,123617277192009961460531234),(1498,136904701657257),(1501,1058470171944280203),(1507,136904634335349),(1509,129207314800787),(1516,3514715),(1518,1098995421160906905),(1522,1843233),(1527,792729752825872427),(1532,1666466566462398514),(1543,108211921663782136115421222),(1544,139103993151661),(1545,1666466560019808338),(1555,15100797085),(1557,15503450247),(1560,1139547610627612876),(1565,16711065657),(1569,563013732276903995),(1570,15100780689),(1573,1666456664415027250),(1578,3506301),(1580,203417369329699),(1581,9298212975316300472413),(1582,136904701657289),(1584,120410080534685),(1587,15503794326),(1588,15503401095),(1590,129207314391179),(1592,708177872841491411418101317646),(1596,6368939089060312379133258705018920),(1598,111838108835827811588194388),(1605,94904698711896048877920306),(1606,9298140900131283918875),(1611,70730204092622452745166912),(1622,7084401006901038776476),(1625,1612345298024603689),(1626,8634112156672665083962),(1630,13892722831),(1638,1139547610359275727),(1642,15503999111)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404126 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x316405583ed14a1 0x126c25c8a2b08b6 0xb7c26f84db079a 0x61428a847d0202) (w 0xc9c3f08bd90e9e 0x16b406b812b1026 0x180400c80d90026 0x10c1d440ab93fe)) (q (w 0x2924070835106a6 0x2204460804d1546 0x4ac00c80ab121a 0x202c38f89ff0c02) (w 0x5c2055c6890d6e 0x230c03b815501da 0x221448d86f71212 0x35e3f086b501ba))) (q (q (w 0x1a400980e70156 0x245a055c5ad0bda 0x1d6c47340dd813a 0x3b646c80a70e92) (w 0x234449d889d02a9 0x27fc300802f0032 0x1d6c017c0dd0256 0x13aa06ec0ed0256)) (q (w 0x38c3a780d902aa 0x242446187e10332 0x374442891b0dee 0x17b400980ab01da) (w 0x13bc08081548157 0x3643f08bd9034e 0x37630089ff0032 0x244402680451545)))) (q (q (q (w 0x243c48688811182 0x194c095809d01ba 0x1a2435b880b0e3e 0xc842c98090808b) (w 0x15642618b9701b2 0x25fc143819901be 0x242446180d712be 0x2474442891b0dee)) (q (w 0xc9c3c980e7008a 0x194c409879b1576 0x2ac2f680690026 0x158c127802e808b) (w 0x2492017c0ed0256 0x246c48f812d049e 0x114076802f110a 0x4c32980ab0ac6))) (q (q (w 0x17b405a85ed00d2 0x1a042f38b64805f 0x16445240459756 0x24d4016894880b3) (w 0x1e7c209896880d3 0x126c3ed40ab9016 0x162c26b80d903d2 0x2d62d083df18ce)) (q (w 0x19a457c82c51959 0x25543238aab0bc6 0xcc55740d78796 0x56c0ab887b04be) (w 0x17243318c110292 0x2bcc25b83bd1542 0x2d406b85e10846 0x35a019c5570ace))))) (q (q (q (q (w 0x109443d40d78c5a 0x376286850f0966 0x1b8c13f82ed15dd 0x38414b82030d4e) (w 0x45c0b888a500ea 0x317406b8a5301ba 0x98c13380330f92 0x402680770156)) (q (w 0x1fcc38f86b50d62 0x68440587e11026 0x21e446b88bb014e 0xbc2f6865311ba) (w 0xce009857102ce 0x2ae13786bf0195 0x178c33481591959 0x2aac47b84a509a6))) (q (q (w 0x3761e589550c8e 0x149a073c62d18ba 0xa0c3a286d505c2 0x4740d280710f32) (w 0x67c4f7407184da 0x25d440280f383aa 0x86441b829518da 0x41653b85670b5a)) (q (w 0xd3c1bf86170131 0x131c52985e70d02 0x39c54f8c5d1196 0x9b40008a77020a) (w 0x230446388750196 0x4c40585710ca6 0x188c24d83e2820b 0x4462ab860d0c22)))) (q (q (q (w 0x1dc0aa823d02e1 0x3162092c7e10d6a 0x4943a980050942 0x130c29687690eda) (w 0x10dc08086991136 0x19bc27a8c5d14a6 0x4440a7880b0ee2 0x164098327050e)) (q (w 0x2d94529837f0089 0x1aca022ca9f18ba 0x20fc00080450c92 0xa1c08880e7000a) (w 0x204c1938105029e 0x4c01785ed0066 0x25cc2b98c7c800b 0x1d1414e89a30eb2))) (q (q (w 0x224c1a883530386 0xbac31186cf0952 0xf2c2d28af907da 0x16b44de862d098e) (w 0x1c7c2b2866f09ea 0xc9c3f0874f0f3e 0x21d446388c91026 0x1dc444d8a7705be)) (q (w 0x126c60940339016 0x4165a1804595ba 0x7dc190806b00c9 0x2e5c1c7810507da) (w 0x130c01988cb142a 0x21d457e889b0002 0x194c46088c71176 0x204c193880b0ee2)))))) (q (q (q (q (q (w 0x81406f80588067 0xc7c36784a9102e 0xfb44c385a505d6 0x13d406b89bd0c5a) (w 0x226c53b887911ba 0x166009880b0ee2 0x70c190811907f9 0x2e5c08283ed03ee)) (q (w 0x130c02c88e1196a 0x2b6c03b889b0002 0x194c46e887911ae 0x202c3b8866f09ea) (w 0x204c19387e10d6a 0x15943cd87930066 0x4c01785ed000a 0x101c566857880b3))) (q (q (w 0x1ac40e381cd111a 0x3aa032c8131576 0x226c0aa81250986 0x202c3b881010d32) (w 0x1f8435a8077029e 0x35e33784f500d7 0xc7c36783f31039 0x29dc5b285a505d6)) (q (w 0x53c41f89750c5a 0x21cc301867a81d7 0x183430886230936 0x3ac4888559020b) (w 0xa1c03280d7121e 0x204c193803300b2 0x17b4017879b0f26 0x1600980050aca)))) (q (q (q (w 0x2e4c40288ab03a9 0xb02019c4a509b6 0x4fa019c03301a2 0x75408b808117de) (w 0x1c441b813b0a1e 0x98c13380d9018a 0x15fc1b884df09ae 0x108c160858f0b02)) (q (w 0xcc1e283c9086e 0xd5c43a88c70ca6 0x1fc42b388bb11a2 0x230443a85a70156) (w 0x16632985711176 0x1c65dd87d302fd 0x1f4407f84890865 0xf2c25284db0a16))) (q (q (w 0x2b8461d86748103 0x1eac3d087291402 0xd5c160858f0d42 0x12cc43b40c58ba2) (w 0x2041e480c481a3 0x1c446580af15ea 0x402c8c5d0f92 0x23442d380ab0fe2)) (q (w 0x194c46088bb10ea 0x17b42b88005005e 0x176202cc1670026 0x45c09c88a501b2) (w 0xfdc41c80b500a6 0x159c2ab84f511ce 0x15fc335821c8103 0x126c26d84d701b2))))) (q (q (q (q (w 0xa1c30686110c46 0x2ae2ab8813064e 0x206055808111ad 0x23844d783f90b3d) (w 0x1f24058878b00e2 0x13444d80010a42 0x239c56d80a70126 0x15c427a865311ba)) (q (w 0x202c3cf87710e3e 0x1404087e10e9e 0x1c602c8013005e 0xb4040c89d00d5) (w 0x2ae27a85ad0202 0x1c7c03580c700d1 0x2272035c47d1016 0x7240e6889114da))) (q (q (w 0x1c4055806b015f 0xbc002805909ea 0x54c063406b8026 0x17ac570852105da) (w 0x220448b802d00c6 0x1c7c035890d11ae 0x4c00280591016 0x262c08b805280b3)) (q (w 0xc24279828307da 0x1c243ae80d51196 0x834063883704ce 0x17ac04985210162) (w 0x169c1ab83f700c6 0x21d44688afd09c2 0x194c46088c71176 0x1e7c3b8871f09ea)))) (q (q (q (w 0x14e3f0874f1016 0x1ae26180cf0641 0x1ac1f68a43067d 0x2b6c049804d1136) (w 0x194c46e887911ce 0x14c40587710e3e 0x1c7c063802c80e3 0x11f408080811016)) (q (w 0x1c602984f500e2 0x4d2040c4f70199 0x2ae03185eb009a 0x235c4408917005a) (w 0x14c038890f121a 0x14e405879f0e3e 0xbc009800500b2 0x30407c40598bda))) (q (q (w 0x266c4be850d0272 0x552038c4b109ea 0x1dc11080af02c2 0x202c3f0879f0d6a) (w 0x2c62b0875b0962 0x220448b812d1221 0x158403880b1121a 0x194c3e280c30eb6)) (q (w 0x4c02c85ed005e 0x8240e380e480e3 0x12c43dc808c8163 0x48c05882d6811b) (w 0x10400d828716a2 0x6e37888a505ae 0x1842058c06d13a5 0x2c9c19884091406))))))) (q (q (q (q (q (q (w 0x45c4648a151672 0xac42ca83a88183 0x184430680910166 0x204c1938abb066e) (w 0x2ce06c86890d6e 0x184430684c10941 0x128429280d2818b 0x184419784c1111e)) (q (w 0xa1c2ac8b39115a 0x48c40983270f9e 0x1744549812b1236 0x2ca063c80b0f3e) (w 0x904114860d0ade 0x27841438a490ab2 0x22940718813064e 0xdb404b80c48167))) (q (q (w 0x1c543db87550e5a 0xa5c003856f0562 0x9040e482290c1a 0x27841438a490ab2) (w 0x3843f08813064e 0x25fa003c8a501c6 0xda00fc481003e 0x3840e480430482)) (q (w 0x6600c89e11492 0xde48e809d1285 0x4c204bc4e90225 0x1e1c56840c5869e) (w 0x202c3cf801e819f 0x5c40248970803f 0x104420d404980ea 0x1dc40b6803b12e2)))) (q (q (q (w 0x1ad43a780491016 0x5409e403b8fc2 0x20a03ac3cb07b2 0x239a041ca791796) (w 0x34e46c87f31602 0x25fa053c0a70145 0x68a06ac797127e 0x312c38940d78966)) (q (w 0x10bc284850f0936 0x14d2072c0d70e3a 0x1e0412681df097a 0x29ac538860d0ab6) (w 0xc9c432886d0d2a 0x275c43780931026 0x126c08d40f98fc2 0x290430686110c46))) (q (q (w 0xc9c42c8867050e 0x1bec4bc40ff9026 0x1d3c43088550326 0x74a080c8650fc2) (w 0x44e34c829312fa 0x2fe0008473017d 0x219c3118a410c19 0xc9c3b0802715ba)) (q (w 0x31a407241199026 0x2194436802310ce 0x1e5c409832710be 0x242011c66f0b5a) (w 0x29041438b5101b2 0xc9c55d86890e0e 0xc8c29b40919026 0x396417835f10c2))))) (q (q (q (q (w 0x2091c25d0001 0x7e40004129895a 0x4d65dd80008263 0x2047c08f0001) (w 0xef4000405180a2 0x15602a80008273 0x762000c0730001 0x7c0ef82670562)) (q (w 0xeac026865d165a 0x1f0400b84e309d2 0x2144405899f0e3e 0x164430a885b10ca) (w 0x219c1638a230cde 0x1854009886310da 0x5c367401f8b5a 0x216c42c886f06ae))) (q (q (w 0xb1c511801f0c2a 0x7e29c86150026 0x9b4133835102a1 0x202c51486cf0f82) (w 0x3114417407385ea 0x1b3c09ec63106aa 0xb1c09fca2310b6 0x18540098859003e)) (q (w 0x7e29c801f17ca 0x159459e82df00e9 0x25b406c839880eb 0x234c03a808911da) (w 0x7c30a8689134e 0x51600c81708283 0x2d440df87470076 0x23ac3ad86990092)))) (q (q (q (w 0x21f446985ad0282 0x1c1c4d388ef11e2 0x18543f0874f0d12 0x16944c7403b803e) (w 0x50619d8b3d00fe 0x18540a085651359 0x2fe414c4141803e 0xa1c0a3c66d0cd2)) (q (w 0xec17581410eb6 0x1e6c3d7885b11a6 0xee00b801f0c2a 0x26aa0a0c075003d) (w 0x5044fc86cf069e 0x236a0a4c01f0076 0x53630a8859000a 0x37c4f683e11041))) (q (q (w 0x249c06e81990fa6 0x14316813501d6 0x1942b28615005e 0x2fe457c4065803e) (w 0x29dc06c898d09b6 0x218c3cb8231020e 0x1c342d6806510ca 0x1c1c30a879b0f5e)) (q (w 0x159419d801f0d12 0xec0a4814d050e 0x14e400b801f0eb6 0x1963b087a88077) (w 0x3ae2b785690c19 0x424083c47f0689 0x1992084c8d710b2 0x144c3118add1022)))))) (q (q (q (q (q (w 0x2d4406c84db0936 0x424143814705d6 0x269c01d853905be 0x1f843a786890e0e) (w 0x50400f8813064e 0x52629c88588283 0x1d6c01d8be50281 0x12ec0a9403b803e)) (q (w 0x4a465e80a30296 0x20e41b187f30002 0x2c7438084a900fa 0x234c47388dd10f2) (w 0x506405871f0c2a 0x2364242848104c9 0x45c0208adf0146 0xb340f686f1114a))) (q (q (w 0x115446f88790b5a 0x144c2c78ae2829b 0x136c1e6849b0af6 0x1c1c16b80d909be) (w 0x5464098abb0d12 0x52c3e584bb0641 0x236424184810252 0x45c56f80a301a6)) (q (w 0xb2c37888a500da 0xbac179814d02a2 0x194c42c80590282 0x185446988db11ba) (w 0xec4738c5513ae 0x4a629c88df003e 0x188c26f83d915b9 0x36426d849b0a26)))) (q (q (q (w 0x7c344870716a2 0x19c44b94141850e 0x15d40a088eb129a 0x136c24d85130c22) (w 0xa1c2038b5101b2 0x1a24383880b0f3e 0x23ec4798813064e 0x23b20a5c03b0c2a)) (q (w 0x5364ff88a5053e 0xa1c0a682cd02a1 0x185442d88f3003e 0x6fc146414d85d6) (w 0x226c02487490a42 0x54e475894d0126 0x23ec42d814b029a 0x185443e88f311de))) (q (q (w 0x202c3b8803b0b5a 0x1f843a78689134e 0xa1c409832701d6 0xa6c0a2414b8252) (w 0x9141a880e30d4e 0x269c38084a9043a 0x204c19380eb0d12 0xa6c4524145850e)) (q (w 0x54435382cd03da 0xbb407a896906a6 0x250c026814505d6 0xb4437889d1262) (w 0x1adc19380eb0296 0x202c34488130e3e 0xa1c01d801f0b5a 0x36c0d841298252))))) (q (q (q (q (w 0x14e409440db8852 0x5340a04129802e 0x1fd20a0c61511a6 0x23ac083cc45020e) (w 0x2c6c41d81410297 0x234c143812910b6 0x23ec62a874f0d6a 0x185434486b70076)) (q (w 0x506094853917ca 0x1f40db82f301f9 0x123c06c87f3160e 0x13342a8854d09b6) (w 0x18543b08add067e 0x23644738c550d6a 0x205c179807c829b 0x54651984430fe6))) (q (q (w 0x4a42b280db0299 0x53601d801f0282 0x205c13781bd0fe5 0x50c1b38ab712d2) (w 0x235c0a1c5510c2a 0xec42c814d02af 0x22920a6c1410252 0x21bc6388c8d0032)) (q (w 0x269c19380eb005a 0x6614386891026 0x159401d85ad01b6 0x61a0acc14d0282) (w 0x53c18b884f04de 0xb4437889d122e 0x564409832701d6 0xec2d6814d050e)))) (q (q (q (w 0x50629c81410252 0x4a60a08be50251 0x20e408b8aad0459 0x4097808f06ce) (w 0x234c47388dd10f2 0xec09484290c2a 0x88c204819a8003 0x120421e846d0426)) (q (w 0x1f2c28c84730906 0x34c46c8cbd0e92 0x21e409486530002 0x31544eb8bd911ba) (w 0x1343e7803b11ce 0x234c00f880b0e3e 0x28b407640018c2a 0x7c46d88590002))) (q (q (w 0x10ac04e40018252 0x23bc044809d91da 0x1d3c0a9861510b6 0x1a243f08771134e) (w 0x23bc47d885b1016 0x185443e88f111e6 0x226094803b0b5a 0x2421d808f113d)) (q (w 0x23e437814f109e 0x20a076c29f0501 0x3b44338025048e 0x8341768c790592) (w 0xd5c2f58ae1007a 0x16b406d8557011e 0x1adc40587cf0e3e 0x20e4098abb0d12)))))))) (q (q (q (q (q (q (q (w 0x5e406c809f1011 0x31c4646806d114a 0xec437889d1276 0x1b634489a70252) (w 0x17cc00ec01d0af5 0x260c539857d0652 0x2aec37882810082 0xd5c01e85eb1026)) (q (w 0x1c7c57082ed0f9e 0x59443140419016 0xb2416582850082 0x8341768c790396) (w 0xd5c2f58ae1007a 0x185422a808300da 0x4a401d86530b5a 0x1f3c38f80010112))) (q (q (w 0x7c34486b71016 0x17cc00e890e8083 0x16242be81990652 0xf42f588131576) (w 0x49c37882ed0f9e 0x202c38f8ae10502 0xb2c16481cb06ae 0x1adc1768c79050a)) (q (w 0x2b842f5820d0d12 0x202c3e7803d0e3e 0x354431401d86ae 0x1045168083805e) (w 0x224094803b0c2a 0x4a451640018002 0x110c058806e8083 0x5443a8406f8c3e)))) (q (q (q (w 0x1a244d3812900de 0x1854469803b11ce 0x234c42c804102ae 0x1be000803b0c2a) (w 0x20a429b81371031 0x14ec30a88fb11da 0x4ac10f8b6c8113 0xd5c0648ae10502)) (q (w 0x224405871f00da 0x1b601d81290002 0x31c448b807702a9 0x1b400e889d1276) (w 0xec32985ad0112 0x1a244d380010252 0x76020806f003e 0x3240128b491019))) (q (q (w 0x216c43780e506ae 0x1c7c0378041003a 0x401d86151016 0x1d2447640018a72) (w 0x200ec8fb129a 0x146403d4001802e 0x216c476842b11f6 0x23aa00fc61511de)) (q (w 0xc9c0758917005a 0x1c42012c2871026 0x21bc41682f307e6 0x52201dc80b0e3e) (w 0x218a020c615001e 0x9c000406d821a 0x20bc011804e80df 0xd3c1aa829301b2))))) (q (q (q (q (w 0x1b4318872b01f2 0x218c42d885f017a 0x16b4163886d0d3a 0x1854000800f0ae2) (w 0x1bc0208539050e 0x4f405e40238002 0x21b434e885910b6 0x430a800f058e)) (q (w 0x602011c0230a72 0xd4c1a88207038e 0x1c1c36784a9080e 0x204c19380eb0d12) (w 0x5c0114041850e 0x3c29c82e28047 0x3e01180010c2a 0x3c30a80e70001))) (q (q (w 0x37c5ae88188047 0x3c011842b032a 0x8e30a88d3050e 0x263c01182eb00fd) (w 0x3c30a8bb50676 0x2c2c08840238002 0x234c1438001001e 0x185442d80230c2a)) (q (w 0x185401380048047 0x10442c40058002 0x40118571000a 0x1403f898c809f) (w 0x2ed419d804f05d6 0x16011800f0002 0x3c30a80b501b9 0x3044079404f8002)))) (q (q (q (w 0x4e455080e90052 0x402785e10846 0x14014c557001e 0x1854013809480ef) (w 0x191c58b407b8002 0xf2a03fc8b50796 0x1dc03d408994ea 0xbcc020408f8046)) (q (w 0x15c45ae880d012b 0x168c1878040813f 0x25d401a40b18ae2 0x214404f80b113de) (w 0x23c42c886110ca 0x4011800500ee 0x29dc5bd4005801e 0x40078bb50676))) (q (q (w 0x23ba011c0050052 0x218c011861500f6 0x155c0274005800a 0x4007861501ce) (w 0xd645a80888047 0x1600b85390009 0x1632027c61501cd 0x440e78251010a)) (q (w 0x2aba008cbb514ee 0x17844578aa1176a 0x4619d804f0022 0x8543238b110795) (w 0x168c3368af90a9a 0xa40998380809f 0x27bc0278af3096e 0x1453b80110c2a)))))) (q (q (q (q (q (w 0x8a014c00f0002 0x8e0148c110846 0xd2014ca7713dd 0xd6000800f0046) (w 0xbac30a86cf0da5 0x8c0138c270cda 0xe04622834f0b46 0xa401a81e3096e)) (q (w 0x400780050022 0x1fc008c0170c2a 0x8e000800f0046 0x440118b091821) (w 0x2ec5924005800a 0x1466a876702fe 0x192c00083cb026a 0x2abc2c683c30796))) (q (q (w 0x3c5828bb50246 0x742008c001000a 0x143c331871319aa 0x40088423115e) (w 0x29243f686108023 0x8e4098327050e 0x234c46d805910b1 0x170c01140298c2a)) (q (w 0x4201ac557044a 0x3c00080050066 0x18541d880288067 0xcc21182bc809f) (w 0x318441c40778002 0x239c46b802907ee 0x5c002803511b6 0x108c00885c900ee)))) (q (q (q (w 0x14e401440358066 0xc9c308828700ef 0x5c591849b1026 0x401a8a550c06) (w 0xcc0088557000a 0xce29c83b08023 0x23ba01ac0a711b5 0x16b430a8019003a)) (q (w 0x6629c8005006a 0x4600b806f0022 0x3d444e80cb1261 0x1adc19380eb005a) (w 0x1a2440980250082 0x25da00ec2871016 0x963a381f707e2 0x1a244d38049037d))) (q (q (w 0x772016c7e10e9e 0xb442d80571856 0x1d3c2928c6d004a 0x1f844bf883b0986) (w 0x23ac4a683f70d32 0x21f447888ef11f6 0x7201ac4f50b5a 0x194c03b80350b5a)) (q (w 0x14008806f0ae2 0x6430a8001001e 0x1854019401180de 0x4600b80108033) (w 0x1d3c58d81071075 0x1a243f089a70d6e 0x23ec475885b050e 0x44002861511a6))))) (q (q (q (q (w 0x50c42c401d80de 0x2541c6403391ae 0xd62a881b70ae2 0x1adc19380eb01e9) (w 0x1a24409804112d2 0xcc01a8367050e 0x42b885ad0c2a 0x740378011000a)) (q (w 0x2f9400840058a72 0x1c446d4005800a 0x23b2008c61511a6 0x23ec4a680ad00a2) (w 0x2e4485401d91de 0x1c43788889124e 0x1bc00882370c2a 0x400285ad0016))) (q (q (w 0x8dc0378011003a 0x3c33e85ad0016 0x18541638001000a 0x23402e400b8a72) (w 0x14000800f0016 0x16440484001802e 0x21b443388591446 0x416386150026)) (q (w 0x1400080fe800b 0xd0c1f280148017 0x30c456084d6801f 0x1f4c43d40118e42) (w 0x16a00ac00f0012 0x76000849b0966 0x1cf40e280ab0ef5 0x1c7c4f5889f13da)))) (q (q (q (w 0xeea019c80b0f3e 0xfc593883b0812 0x23ec56288f513f6 0x204410403591de) (w 0x3242f589cd104a 0x1a4026803b0ba2 0x3ac405879f0e3e 0x2bc4098327050e)) (q (w 0xcc05780d7006a 0xa1c075801d0022 0xc9c30a800f002a 0x441a87931026) (w 0x1a00ac009000a 0x23bc47a89fb01de 0x19bc000861511e6 0x1644898104800f))) (q (q (w 0xc9c30a800b000e 0x402782871026 0xb4066889a803b 0x23ac42d88f50ba2) (w 0x21f447988ef11f6 0xd6405879f0ee2 0x184420684bf1699 0x244c3c489cd024a)) (q (w 0x22243ea89311216 0x1e4c1638053029e 0xa1c07584f5106a 0xfe0008813064e) (w 0x134049859300d5 0x21bc49080630d32 0x219c431885110be 0x1e7c3b8871f007e))))))) (q (q (q (q (q (q (w 0xd400286531016 0xc9c14380eb003a 0x1854000804f1026 0x3ac00e803500d2) (w 0x185400a804f050e 0x560008813064e 0x127440a817b0951 0x183433382c904fe)) (q (w 0x2b741e686230466 0x1943b083c90fb2 0x237443c8813064e 0x44708cb511be) (w 0x19bc46c861511a6 0x28c05f8b26803b 0x236c00e88e701a6 0x202c3b88cb511c2))) (q (q (w 0x1400088350f26 0x4ac19a401d802a 0x3ac4488145123e 0xd64098327050e) (w 0xa1c2ac8bc70c19 0xf9a01fc813064e 0x29240bc80e101c6 0x24744c1896d1366)) (q (w 0x3ac34489a7007e 0xd44098327050e 0x4405871f009a 0x221427e8a4880a3) (w 0x1440e48c59143a 0x202c38f804d006a 0x20d43c98813064e 0xfc49540358002)))) (q (q (q (w 0x11543b080351252 0x1408c8001000e 0x400e8287002a 0x10ac05988f4800b) (w 0x430a887d11e6 0x2cc0638c8c806b 0xda028c001015e 0x246201bc0511306)) (q (w 0x1a401b89310d22 0x434486b7006a 0x1400e8287002a 0x218c0b4885a806b) (w 0x185400e8005006a 0xbc0034005802a 0x1e02786150016 0x13c0038083003d))) (q (q (w 0x5c30a8015000a 0x1e05b8940800b 0x21ca002c5390009 0x14344fb849b021e) (w 0x36416780ce8017 0x52400ac001114a 0x32d4082800b022e 0x2e0008813064e)) (q (w 0x216400982df0211 0x1d3c34489a70c2a 0xbcc321401d8fc2 0x6b40d788170fe6) (w 0x142a8800b003a 0x2cd2005c61511a6 0x99c517401d86c6 0x7440a896905da))))) (q (q (q (q (w 0x239c59c8b270096 0x2384469804d0016 0x185446e88df196a 0x20d43c9880b0e3e) (w 0x3334009400b8002 0x14000861510d2 0x110c525401f8a72 0x219c179882500f2)) (q (w 0x14e400f85590082 0x27ec002853b058e 0x187a01ac0010c2a 0x664424826b1692) (w 0x21a4488814f062e 0xbcc0db8824806f 0x10443380791496 0x14ec16380370ab2))) (q (q (w 0x204c193828701d6 0x430a89fb039a 0x209c0c58848809f 0x104179882480a3) (w 0x6b40d580510ab2 0x4144fd8035009e 0x202c38f86150aa2 0x140008813064e)) (q (w 0xe0a01ac00b050e 0x126c221850b0c3e 0x2c6c30884091076 0x2b1447a89fb164e) (w 0x1a2435b861511f6 0x20d43c98813064e 0x2c14380050002 0x53c054404f806a)))) (q (q (q (w 0x146020886705e6 0x14e01d80c901f9 0xd9c3678a2502ed 0xb1c30a84431066) (w 0x29aa02bc80b0e3e 0x14a02dc6150026 0x1834311861500ae 0xa1c40983270ab2)) (q (w 0x13c034800500a2 0x14e40058001006a 0x1c17581468017 0xa1c16385590082) (w 0x2b72003c813064e 0xd630686230ec2 0xd400a8151023d 0x32d440983270026))) (q (q (w 0x52430a88d30002 0x1a1200ac0050016 0x10c22e85f515d6 0x130424f86230456) (w 0x1f843a786110c1a 0x173c5598813064e 0x103c2db85d30baa 0xc92027c8350f26)) (q (w 0x282c282845d097e 0x28bc35780470086 0x16dc2ea804f04fe 0x5446b8ab3081e) (w 0x1e4c3f08bd90e9e 0x237c46e8879106a 0x2c46c88e1196a 0x4405871f009a)))))) (q (q (q (q (q (w 0x1fca00ac61511a6 0x235c098801d14e6 0x2c9c18d84090096 0x13400a88e71672) (w 0x32d447088d311b2 0x1c7c30a88dd11be 0x441a87931016 0x4a00ac00b000a)) (q (w 0x185442d89fb006a 0x760008813064e 0x193c4308a330f59 0x10e16386150026) (w 0x7c0218761007d 0x1adc29c801d00a2 0xa1c00580050d12 0x189447c401d802a))) (q (q (w 0x23ec4fd87a7006a 0x16a00fc813064e 0x1442ac860d006a 0x7c0348813064e) (w 0xb1c002800b050e 0x54000801d0c2a 0xf3c08a401d8a72 0x23e45d885990c52)) (q (w 0x174c24d84c10236 0x325c30886230baa 0x23ac47a89fb0f4e 0x2aec163887d11e6) (w 0x204c193828701d6 0xd64488036803f 0xb1c30a8013027d 0x183424d86230236)))) (q (q (q (w 0x3ac01a80070c22 0x7c4098327050e 0x140058015003a 0x1e29c86150002) (w 0x160038be50009 0x16cc2d7802311d9 0x25cc4ac85f10812 0x202c3cf83f907e2)) (q (w 0x2b12003c7e10e9e 0x42c00381f7005a 0x253458c889b0986 0x21f4477802711d6) (w 0x202c3cf877111e2 0x20ea003c7e10e9e 0x154456281070116 0x1f843a78689134e))) (q (q (w 0x159c003802711d6 0x185447a88d3000a 0x522003c0170002 0x2e00286150006) (w 0x5600280270051 0xf24529401d8a72 0x9c29c80010212 0x1a244d3856718ba)) (q (w 0x1400087e10e9e 0x288a005c01d0016 0xb1c30a80030a72 0x2dea001c5710082) (w 0x29dc06b813b03ba 0x1640a788211086 0x7617986150056 0x25cc065839d1915))))) (q (q (q (q (w 0x19a4311860d0f3e 0x214442f886910c6 0x9c187858f003a 0x1adc4058c5d19aa) (w 0xa1c40983270d12 0x15c402082f505d6 0xc0008567176a 0x14e400280070016)) (q (w 0x142405284d6803b 0x188c2c785130936 0x19b44198b0908e6 0x3f41e5854d0cd2) (w 0x2cfc143856718ba 0xbcc000861515fe 0xbac001801d167e 0x15c4003800b0082))) (q (q (w 0x154400c4007800a 0x5c003400b8306 0x19a41b38440800f 0xbac17988170886) (w 0x66473861511a6 0x1f40508a330fe5 0x234c40587cf0032 0x4c47088e70ba2)) (q (w 0x540ab80010c2a 0x1c30a88d310b2 0x6fc1fc8278802b 0x25cc58c889b0092) (w 0x1dc4477802711d6 0x1a244d3880b0f3e 0x7643e87e10e9e 0x20ec00e80270295)))) (q (q (q (w 0x23d442d85d11636 0x1c002861511f6 0x1d3c34486b7134e 0x5414380eb0fc2) (w 0x760008813064e 0x1a2438382870035 0x6c621886e8037 0x144c24d84db01b2)) (q (w 0xbac14386690c46 0x7403480030082 0x1c0028571002a 0xe00b85390002) (w 0x1630a80130291 0x18544698a250d9d 0x1431d8a8b0c76 0x131431a40078006))) (q (q (w 0x26ba00aca8f0a6a 0xd34241895f07f2 0xd8c5d987bd002a 0x236c00286530042) (w 0x185446988dd10f2 0x1fcc00c807c802b 0x174430a88d3188a 0x202c3e788e711c2)) (q (w 0x841b388590002 0x1446e88790ca6 0x202c38f804d002a 0x2384473861511a6) (w 0x309c00380030002 0x14329802106ce 0x202c38f804d002a 0x234c46e88790006))))))))) (q (q (q (q (q (q (w 0x238400388e70c2a 0x1ca002c00b0002 0x21b442888650b22 0x4c29c885b10ce) (w 0xc002866f0c2a 0x18540098ac4800f 0x1e00b80068017 0x1e5c0b181130201)) (q (w 0x138c1a884a910be 0x21444328097004e 0x1b405e8a2310da 0x442d886310d2) (w 0x15c430a8013000a 0x14e400182c7000e 0xc3ad4007802e 0x14e44374007800e))) (q (q (w 0x2b140308ae1002b 0x1c002880b0e3e 0x5c30a80130002 0x1854061809c8033) (w 0x23bc47d8003058e 0x185400080070ac6 0x6c30a8ac48037 0xfe40fb401b804e)) (q (w 0x1a84049802d0a42 0x6c47586991136 0x23d4478887d000a 0x1e7c3b888ef11f6) (w 0x185400080071016 0x6e00b8615158a 0x15431e84ab17b9 0x17c04d8032803b)))) (q (q (q (w 0x13444d28a910366 0x5e401883c50792 0x32344928c7100ce 0xc16386150186) (w 0x227434489a70ac6 0xec0a7884f1276 0x1c002801b02ce 0x30c017401f8002)) (q (w 0xc1638615003e 0x7e00085630036 0x24f40f683d10af5 0x1b5c1b780f70be6) (w 0x99c2be812d0a42 0x1a2435b80af00c6 0xf42f588131576 0xbc417687cf06ae))) (q (q (w 0x86405871f15c2 0xd5c5708281024e 0x194c0028003003e 0x202c38f801b0032) (w 0x5200fc001000e 0x303a00fc01f000e 0x17cc3c1893d0592 0x15f43a2812d03de)) (q (w 0x1a2435b80af0042 0xf42f588131576 0x2b8417687cf06ae 0x6c00f880b0e3e) (w 0x1400380190ca6 0x1c200fc0010006 0x6c00f8615004e 0x18fa00ac007002a))))) (q (q (q (q (w 0x200c4af801d004a 0x17d462d8849104e 0x14a429085190a4a 0x29cc2be8745025a) (w 0x17ac32980af00c6 0x1f3c01e87e10e9e 0x1b3c17683571016 0x400380030192)) (q (w 0x541ab801f0032 0xc0ae801b000a 0x194c0008007000a 0x1e00b801b0032) (w 0x2e001875b0015 0x20ec0f8812111d9 0x23ec47a80050006 0x1a2435b880b0f9e))) (q (q (w 0x185400087e117b2 0x1c005853b01f6 0x20a406188ec802b 0x1400182c710b6) (w 0x185440c80010ac6 0x5e30a80151562 0x143447584ab15fd 0x2294476811703ce)) (q (w 0x21f4002861f1052 0x1c00188fb11ea 0x206400088350f26 0x15c400a8ac50c2a) (w 0x2e30a800b002e 0x2f40818355105d 0x1ecc00985390c9e 0x14003800b0006)))) (q (q (q (w 0x1d6c30a82c70002 0xe2c43740158006 0x185400980610a72 0x400a800b000a) (w 0x2114418812c802f 0x53c221884f1092 0x2c00380050006 0x400a80170ca6)) (q (w 0x2144432812c8033 0x4b200dc86f10d2 0x32401e8827101e 0x1f3c00c803b06ae) (w 0x5c329801b1016 0xc002800b002a 0x1c5f285390002 0x42f688568003))) (q (q (w 0xe29c86150026 0x2344461851900c5 0x185445e88bb118a 0x45c06240058002) (w 0x32f40788adf1556 0x173c1128b570fe2 0x36c21485c50b9a 0x1c03a8004800f)) (q (w 0x22ec462880b0f3e 0xc0008615117a 0x42003c5ed0aca 0x4004800f01a2) (w 0x136a004c003000e 0x27fc06c8761008a 0x285445d80091186 0x1c0018813064e)))))) (q (q (q (q (w 0x262004c00110ae 0x13841ab80c11966 0x215c00488d1000a 0x231c43a8615117a) (w 0x22ec4648a151196 0x204c1938abb0002 0x14e400388350f26 0xc3ad80078bda)) (q (w 0x142c480388013 0x22ec30a88bd000e 0x400488d110ae 0x1c001865302ea) (w 0x430a800911a2 0x32f42c487f08007 0x215c00488d10006 0x430a88bd1176))) (q (q (w 0xe01385390bda 0xa002c17511a1 0x63a001c0010772 0x1b3c11f826d054a) (w 0xd5404389691316 0x22f42d68007823a 0x20dc46388bb0c2a 0x16ec00080030672)) (q (w 0x9b404c40098002 0x22ec30a88bd072a 0x2e00088c710ea 0x194c005875b0009) (w 0xd5442b8013023a 0x22f40018339106e 0x2446588bb0c2a 0xee42f685390002)))) (q (q (w 0x16446240038002 0x430a88bd10ae 0xba002c5ed0006 0x185445e88570f8a) (w 0x142f680030002 0x9b40c440038a72 0x258c452898b0d9e 0x20dc003811d06aa)) (w 0x21d4463833910ae 0x430a88bd1176 0x3429c85ed0006 0xf8e)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h23 h55 h56 h59 h61 h95 h97 h107 h108 h110 h114
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3912,(R u1 Z8 1),(R u1 Z8 1)⟩,Z967,(R u98 Z1837 98),Z2912⟩,⟨⟨Z332,Z3993,Z332,Z332⟩,Z1241,(R u56 Z2025 56),(R (R (R Z3227 u110 110) u125 125) u128 128)⟩,⟨⟨Z565,Z4093,Z565,Z565⟩,Z1412,(R Z2299 u61 61),Z3575⟩,⟨(R Z772 u111 111),Z1547,Z2624,Z3773⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3931,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1011 82),Z1882,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z401,(R Z4017 u23 23),Z401,Z401⟩,Z1286,(R Z2086 u43 43),Z3318⟩,⟨⟨Z628,Z4130,Z628,Z628⟩,Z1441,Z2341,Z3615⟩,⟨Z793,Z1620,Z2681,Z3827⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3951,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1081 18),(R u34 Z1917 34),Z2997⟩,⟨⟨(R u65 Z443 65),Z4038,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1329 82),(R u34 Z2125 34),Z3424⟩,⟨⟨Z659,Z4156,Z659,Z659⟩,(R u95 Z1476 95),Z2450,Z3661⟩,⟨Z823,(R u34 Z1720 34),Z2736,Z3858⟩⟩,⟨⟨⟨Z275,Z3971,Z275,Z275⟩,(R Z1178 u119 119),(R Z1984 u55 55),(R Z3096 u59 59)⟩,⟨⟨Z524,Z4060,Z524,Z524⟩,Z1375,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3498⟩,⟨(R Z721 u110 110),Z1512,Z2525,Z3733⟩,⟨(R u82 Z906 82),(R u107 Z1781 107),Z2787,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3917,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z972 18),Z1852,Z2932⟩,⟨⟨Z341,Z3999,Z341,Z341⟩,Z1251,Z2041,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z597,Z4104,Z597,Z597⟩,Z1418,(R (R (R Z2323 u110 110) u111 111) u125 125),Z3582⟩,⟨Z780,(R u127 (R u95 Z1588 95) 127),(R Z2644 u123 123),Z3789⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3937,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1043,Z1892,Z2969⟩,⟨⟨Z405,(R Z4022 u23 23),Z405,Z405⟩,(R u18 Z1297 18),(R u107 Z2094 107),Z3324⟩,⟨⟨Z633,Z4135,Z633,Z633⟩,Z1447,Z2345,Z3619⟩,⟨Z797,(R Z1630 u31 31),(R (R Z2696 u114 114) u120 120),Z3831⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3956,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1089 18),(R u98 Z1937 98),Z3004⟩,⟨⟨(R u65 Z450 65),Z4044,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1343,(R u34 Z2134 34),Z3460⟩,⟨⟨Z665,Z4161,Z665,Z665⟩,(R u95 Z1487 95),Z2459,Z3680⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1739 98),(R (R Z2750 u119 119) u125 125),Z3864⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3976,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u56 Z1198 56),(R (R Z2005 u111 111) u119 119),(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨Z539,Z4065,Z539,Z539⟩,(R Z1391 u123 123),Z2240,Z3517⟩,⟨Z725,Z1521,(R u34 (R u18 Z2551 18) 34),Z3742⟩,⟨Z917,(R u107 Z1792 107),(R (R Z2800 u114 114) u120 120),Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3921,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z985 18),Z1867,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z346,Z4007,Z346,Z346⟩,Z1260,Z2052,(R u63 Z3268 63)⟩,⟨⟨(R Z615 u108 108),Z4109,(R Z615 u108 108),(R Z615 u108 108)⟩,Z1428,(R (R Z2327 u110 110) u125 125),Z3595⟩,⟨Z784,(R u127 (R u95 Z1595 95) 127),(R u56 Z2652 56),Z3801⟩⟩,⟨⟨⟨Z172,Z3941,Z172,Z172⟩,Z1058,(R Z1900 u97 97),Z2978⟩,⟨⟨(R u1 Z420 1),(R Z4028 u23 23),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1306 18),(R u107 Z2102 107),Z3333⟩,⟨⟨Z645,Z4140,Z645,Z645⟩,Z1464,(R u63 Z2390 63),Z3635⟩,⟨Z813,(R u95 Z1638 95),Z2707,Z3837⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3961,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1109 82),(R u98 Z1950 98),(R Z3017 u114 114)⟩,⟨⟨Z492,Z4049,Z492,Z492⟩,(R (R Z1363 u31 31) u59 59),(R u98 Z2163 98),Z3465⟩,⟨Z671,Z1501,(R (R (R (R Z2484 u108 108) u110 110) u111 111) u128 128),Z3688⟩,⟨(R u82 (R u65 Z862 65) 82),Z1756,(R u56 Z2755 56),Z3874⟩⟩,⟨⟨⟨Z305,(R Z3981 u23 23),Z305,Z305⟩,(R Z1203 u23 23),(R (R Z2010 u111 111) u119 119),Z3194⟩,⟨⟨(R u107 Z547 107),Z4071,(R u107 Z547 107),(R u107 Z547 107)⟩,Z1399,(R Z2245 u43 43),Z3525⟩,⟨(R Z748 u31 31),Z1530,Z2594,Z3758⟩,⟨(R Z940 u23 23),(R u34 Z1801 34),(R u56 Z2871 56),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3925,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1007 82),Z1875,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z391,Z4013,Z391,Z391⟩,Z1274,(R Z2063 u120 120),(R u63 (R u56 Z3272 56) 63)⟩,⟨⟨Z619,Z4124,Z619,Z619⟩,Z1436,Z2332,Z3602⟩,⟨Z789,(R u95 Z1600 95),Z2656,Z3813⟩⟩,⟨⟨⟨Z185,Z3945,Z185,Z185⟩,Z1069,(R u34 Z1906 34),Z2991⟩,⟨⟨(R u1 Z426 1),(R Z4033 u23 23),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1322 82),(R Z2115 u97 97),Z3341⟩,⟨⟨Z652,Z4149,Z652,Z652⟩,(R (R Z1471 u31 31) u61 61),(R u63 Z2402 63),Z3642⟩,⟨Z818,(R u34 (R u1 Z1666 1) 34),(R (R Z2722 u55 55) u61 61),Z3847⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3965,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1121 82),Z1971,Z3091⟩,⟨⟨Z512,Z4055,Z512,Z512⟩,(R u95 Z1368 95),(R (R (R u107 Z2218 107) u108 108) u111 111),Z3491⟩,⟨Z703,Z1507,Z2499,Z3706⟩,⟨(R u18 (R Z900 u2 2) 18),(R u107 Z1777 107),Z2763,Z3881⟩⟩,⟨⟨⟨(R Z323 u23 23),Z3985,(R Z323 u23 23),(R Z323 u23 23)⟩,(R Z1234 u120 120),Z2016,(R Z3201 u61 61)⟩,⟨⟨(R u107 Z556 107),Z4077,(R u107 Z556 107),(R u107 Z556 107)⟩,Z1404,Z2283,Z3560⟩,⟨(R u95 Z753 95),Z1541,(R (R Z2616 u55 55) u59 59),Z3762⟩,⟨Z961,(R u34 Z1813 34),(R u56 (R Z2880 u55 55) 56),Z3906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3913,(R u1 Z9 1),(R u1 Z9 1)⟩,Z969,(R u98 Z1838 98),Z2920⟩,⟨⟨Z333,Z3994,Z333,Z333⟩,Z1242,(R u56 Z2028 56),(R (R Z3228 u110 110) u125 125)⟩,⟨⟨Z575,Z4097,Z575,Z575⟩,Z1413,(R Z2300 u61 61),Z3577⟩,⟨Z777,Z1548,Z2630,Z3774⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3932,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1021,Z1886,Z2965⟩,⟨⟨Z402,(R Z4018 u23 23),Z402,Z402⟩,Z1288,(R Z2088 u43 43),Z3319⟩,⟨⟨Z630,Z4131,Z630,Z630⟩,Z1442,Z2342,Z3616⟩,⟨Z794,Z1623,Z2682,Z3828⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3952,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1083 18),(R u34 Z1918 34),Z2998⟩,⟨⟨(R u65 Z446 65),Z4040,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1332 82),(R u34 Z2128 34),Z3427⟩,⟨⟨Z660,Z4157,Z660,Z660⟩,Z1478,Z2453,Z3663⟩,⟨Z824,(R u34 (R Z1729 u2 2) 34),Z2745,Z3860⟩⟩,⟨⟨⟨Z277,Z3972,Z277,Z277⟩,Z1182,Z1985,Z3112⟩,⟨⟨Z529,Z4062,Z529,Z529⟩,(R u95 Z1379 95),Z2235,Z3500⟩,⟨(R Z722 u110 110),Z1513,(R (R Z2537 u97 97) u114 114),Z3735⟩,⟨(R u82 Z907 82),(R u107 Z1789 107),Z2788,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3918,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z974 18),Z1854,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z342,Z4000,Z342,Z342⟩,Z1254,Z2042,(R u63 Z3265 63)⟩,⟨⟨Z599,Z4105,Z599,Z599⟩,Z1420,(R (R Z2324 u110 110) u111 111),Z3589⟩,⟨Z781,(R u127 (R u95 Z1589 95) 127),(R (R Z2645 u119 119) u123 123),Z3794⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3938,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1044 u23 23),Z1893,Z2971⟩,⟨⟨Z406,(R Z4024 u23 23),Z406,Z406⟩,(R u18 Z1299 18),Z2096,Z3325⟩,⟨⟨Z634,Z4136,Z634,Z634⟩,Z1452,Z2351,Z3620⟩,⟨Z807,(R Z1631 u31 31),(R (R Z2699 u114 114) u120 120),Z3832⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3958,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1094 18),(R u98 Z1938 98),Z3007⟩,⟨⟨(R u65 Z452 65),Z4045,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1344,(R u34 Z2137 34),Z3462⟩,⟨⟨Z667,Z4165,Z667,Z667⟩,Z1490,Z2460,Z3682⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2751 u125 125),Z3866⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3978,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1199,(R Z2006 u111 111),(R (R Z3121 u108 108) u123 123)⟩,⟨⟨(R u107 Z542 107),Z4067,(R u107 Z542 107),(R u107 Z542 107)⟩,Z1394,Z2241,Z3519⟩,⟨Z726,Z1525,(R u34 (R u18 Z2557 18) 34),Z3745⟩,⟨Z926,(R Z1795 u97 97),(R (R Z2801 u114 114) u120 120),Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3922 u23 23),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z997 82),Z1868,Z2946⟩,⟨⟨Z347,Z4008,Z347,Z347⟩,Z1265,Z2055,(R u63 (R u56 Z3269 56) 63)⟩,⟨⟨(R Z616 u108 108),Z4111,(R Z616 u108 108),(R Z616 u108 108)⟩,Z1429,(R (R Z2328 u111 111) u125 125),Z3596⟩,⟨Z785,(R u127 (R u95 Z1597 95) 127),(R u56 Z2653 56),Z3803⟩⟩,⟨⟨⟨Z173,Z3942,Z173,Z173⟩,Z1059,(R Z1901 u97 97),Z2981⟩,⟨⟨(R u1 Z421 1),(R Z4029 u23 23),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1311,(R u107 Z2103 107),Z3335⟩,⟨⟨Z648,Z4141,Z648,Z648⟩,(R Z1468 u31 31),(R u63 Z2392 63),Z3637⟩,⟨Z814,Z1644,Z2710,Z3840⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3962,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1113 82),(R Z1955 u110 110),Z3071⟩,⟨⟨Z497,Z4050,Z497,Z497⟩,(R (R Z1364 u31 31) u59 59),(R (R Z2166 u108 108) u110 110),Z3467⟩,⟨Z694,Z1502,(R (R (R Z2485 u110 110) u111 111) u128 128),Z3697⟩,⟨(R u82 (R u65 Z864 65) 82),Z1765,(R u56 Z2756 56),Z3875⟩⟩,⟨⟨⟨Z309,(R Z3982 u23 23),Z309,Z309⟩,Z1210,Z2011,(R Z3198 u61 61)⟩,⟨⟨(R u107 Z548 107),Z4073,(R u107 Z548 107),(R u107 Z548 107)⟩,Z1400,(R Z2247 u43 43),Z3547⟩,⟨(R Z749 u31 31),Z1533,Z2597,Z3759⟩,⟨Z950,(R u34 Z1802 34),(R u56 Z2872 56),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3926,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1008 82),Z1877,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z392,Z4014,Z392,Z392⟩,Z1277,Z2064,(R u63 (R u56 Z3273 56) 63)⟩,⟨⟨Z620,Z4125,Z620,Z620⟩,Z1438,Z2333,Z3604⟩,⟨Z790,Z1606,(R u56 Z2664 56),Z3816⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3946,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1070,(R u34 Z1910 34),Z2992⟩,⟨⟨(R u65 Z434 65),Z4034,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u82 Z1323 82),Z2117,Z3384⟩,⟨⟨Z653,Z4151,Z653,Z653⟩,(R (R Z1473 u31 31) u61 61),Z2435,Z3644⟩,⟨Z819,(R u34 (R u1 Z1668 1) 34),(R (R Z2724 u55 55) u61 61),Z3848⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3966,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u95 Z1157 95),(R Z1979 u55 55),(R Z3092 u59 59)⟩,⟨⟨Z513,Z4056,Z513,Z513⟩,Z1370,(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3493⟩,⟨Z705,Z1508,Z2511,Z3725⟩,⟨(R u82 Z901 82),Z1778,(R u56 Z2767 56),Z3882⟩⟩,⟨⟨⟨Z329,Z3986,Z329,Z329⟩,Z1235,(R u56 Z2017 56),(R (R (R Z3224 u110 110) u125 125) u128 128)⟩,⟨⟨(R u107 Z557 107),Z4078,(R u107 Z557 107),(R u107 Z557 107)⟩,Z1406,Z2285,Z3564⟩,⟨(R u95 Z756 95),Z1542,(R (R Z2619 u55 55) u59 59),Z3763⟩,⟨Z962,(R u98 Z1826 98),(R u56 (R Z2881 u55 55) 56),Z3908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3915,(R u1 Z15 1),(R u1 Z15 1)⟩,Z970,(R u98 Z1841 98),Z2921⟩,⟨⟨Z335,Z3997,Z335,Z335⟩,Z1247,(R u56 Z2031 56),(R (R Z3229 u110 110) u128 128)⟩,⟨⟨Z592,Z4099,Z592,Z592⟩,Z1414,(R Z2302 u61 61),Z3578⟩,⟨Z778,(R u127 (R u95 Z1583 95) 127),(R (R Z2641 u119 119) u123 123),Z3784⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3934,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1023,Z1887,Z2966⟩,⟨⟨Z403,(R Z4019 u23 23),Z403,Z403⟩,(R u18 Z1290 18),(R u107 Z2091 107),Z3321⟩,⟨⟨Z631,Z4132,Z631,Z631⟩,Z1443,Z2343,Z3617⟩,⟨Z795,(R Z1628 u31 31),Z2693,Z3829⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3953,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1087 18),(R u34 Z1922 34),Z3001⟩,⟨⟨(R u65 Z447 65),Z4041,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1334 82),(R u34 Z2131 34),Z3445⟩,⟨⟨Z663,Z4159,Z663,Z663⟩,Z1479,Z2456,Z3665⟩,⟨Z830,(R u98 Z1735 98),(R (R Z2747 u119 119) u125 125),Z3861⟩⟩,⟨⟨⟨Z287,Z3973,Z287,Z287⟩,Z1196,Z1988,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨(R Z534 u43 43),Z4063,(R Z534 u43 43),(R Z534 u43 43)⟩,Z1381,Z2236,Z3505⟩,⟨(R Z723 u110 110),Z1515,(R (R Z2538 u97 97) u114 114),Z3739⟩,⟨(R u82 Z910 82),(R u107 Z1790 107),Z2789,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3919,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z981 18),Z1855,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z344,Z4005,Z344,Z344⟩,Z1256,Z2044,(R u63 (R u56 Z3266 56) 63)⟩,⟨⟨(R Z613 u108 108),Z4106,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1424,(R (R (R Z2325 u110 110) u111 111) u125 125),Z3591⟩,⟨Z782,(R u127 (R u95 Z1592 95) 127),(R (R Z2646 u119 119) u123 123),Z3799⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3939,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1046 u23 23),Z1894,Z2972⟩,⟨⟨(R u1 Z408 1),(R Z4025 u23 23),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u18 Z1302 18),Z2097,Z3327⟩,⟨⟨Z637,Z4138,Z637,Z637⟩,Z1453,Z2354,Z3632⟩,⟨Z810,(R u95 Z1634 95),Z2700,Z3833⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3959,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1107 82),(R u98 Z1943 98),(R Z3015 u114 114)⟩,⟨⟨Z469,Z4047,Z469,Z469⟩,Z1349,(R u98 Z2151 98),Z3463⟩,⟨⟨Z668,Z4166,Z668,Z668⟩,(R Z1498 u125 125),(R (R (R (R Z2482 u108 108) u110 110) u111 111) u128 128),Z3684⟩,⟨(R u18 (R u1 Z840 1) 18),Z1746,(R (R Z2752 u119 119) u125 125),Z3868⟩⟩,⟨⟨⟨Z300,Z3979,Z300,Z300⟩,(R u56 Z1200 56),(R (R Z2008 u111 111) u119 119),(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨Z543,Z4069,Z543,Z543⟩,Z1395,Z2242,Z3521⟩,⟨Z735,Z1526,(R u34 (R u18 Z2560 18) 34),Z3749⟩,⟨Z937,Z1799,(R (R Z2802 u114 114) u120 120),Z3899⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3923,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z998 82),Z1872,Z2947⟩,⟨⟨Z363,Z4011,Z363,Z363⟩,Z1268,(R Z2058 u120 120),(R u63 Z3270 63)⟩,⟨⟨(R Z617 u108 108),Z4112,(R Z617 u108 108),(R Z617 u108 108)⟩,Z1430,Z2330,Z3598⟩,⟨Z786,(R u127 (R u95 Z1598 95) 127),(R u56 Z2654 56),Z3806⟩⟩,⟨⟨⟨Z175,(R Z3943 u23 23),Z175,Z175⟩,Z1064,(R Z1903 u97 97),Z2989⟩,⟨⟨(R u1 Z423 1),(R Z4031 u23 23),(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1316 82),(R u107 Z2106 107),Z3337⟩,⟨⟨Z650,Z4143,Z650,Z650⟩,(R (R Z1469 u31 31) u61 61),(R u63 Z2396 63),Z3639⟩,⟨Z815,(R Z1658 u128 128),Z2719,Z3841⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z3963 u23 23),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1115 82),Z1958,Z3085⟩,⟨⟨Z498,Z4051,Z498,Z498⟩,(R (R Z1366 u31 31) u59 59),(R u107 Z2211 107),Z3488⟩,⟨Z695,Z1503,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3703⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1768 u43 43),(R u56 Z2757 56),Z3877⟩⟩,⟨⟨⟨Z315,Z3983,Z315,Z315⟩,Z1211,Z2013,(R Z3199 u61 61)⟩,⟨⟨(R u107 Z551 107),Z4074,(R u107 Z551 107),(R u107 Z551 107)⟩,Z1401,Z2276,Z3553⟩,⟨(R Z750 u31 31),Z1535,Z2598,Z3760⟩,⟨Z952,(R u34 Z1810 34),(R u56 Z2875 56),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3928,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1009 82),Z1880,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z398,Z4015,Z398,Z398⟩,Z1280,Z2070,(R u63 Z3274 63)⟩,⟨⟨Z621,Z4127,Z621,Z621⟩,Z1439,Z2335,Z3613⟩,⟨Z791,Z1617,(R u56 Z2665 56),Z3823⟩⟩,⟨⟨⟨Z194,Z3947,Z194,Z194⟩,Z1074,(R u34 Z1911 34),Z2994⟩,⟨⟨(R u65 Z437 65),Z4035,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1325 82),(R u34 Z2119 34),Z3385⟩,⟨⟨Z654,Z4153,Z654,Z654⟩,(R u95 Z1474 95),Z2446,Z3649⟩,⟨Z821,(R u34 (R u1 Z1669 1) 34),(R (R Z2726 u55 55) u61 61),Z3849⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3967,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u95 Z1166 95),(R Z1982 u55 55),(R Z3093 u59 59)⟩,⟨⟨Z517,Z4057,Z517,Z517⟩,(R u95 Z1372 95),(R (R (R u107 Z2220 107) u108 108) u123 123),Z3495⟩,⟨(R Z719 u110 110),Z1509,Z2512,Z3726⟩,⟨(R u82 Z902 82),Z1779,(R u56 Z2768 56),Z3883⟩⟩,⟨⟨⟨Z330,Z3987,Z330,Z330⟩,Z1236,(R u56 Z2019 56),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u107 Z558 107),Z4083,(R u107 Z558 107),(R u107 Z558 107)⟩,Z1407,Z2294,Z3572⟩,⟨(R u95 Z762 95),Z1545,(R (R Z2620 u55 55) u59 59),Z3764⟩,⟨Z963,(R u98 Z1828 98),(R u56 (R Z2883 u55 55) 56),Z3909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3916,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z971 18),(R Z1850 u108 108),Z2922⟩,⟨⟨Z336,Z3998,Z336,Z336⟩,Z1248,Z2039,(R u63 Z3235 63)⟩,⟨⟨Z593,Z4101,Z593,Z593⟩,Z1415,Z2320,Z3579⟩,⟨Z779,(R u127 (R u95 Z1586 95) 127),(R (R Z2642 u119 119) u123 123),Z3787⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3935,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1032,Z1888,Z2968⟩,⟨⟨Z404,(R Z4020 u23 23),Z404,Z404⟩,(R u18 Z1293 18),(R u107 Z2093 107),Z3323⟩,⟨⟨Z632,Z4133,Z632,Z632⟩,Z1445,Z2344,Z3618⟩,⟨Z796,(R Z1629 u31 31),(R (R Z2694 u114 114) u120 120),Z3830⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3955,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1088 18),(R u98 Z1932 98),Z3003⟩,⟨⟨(R u65 Z449 65),Z4042,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1341,(R u34 Z2132 34),Z3456⟩,⟨⟨Z664,Z4160,Z664,Z664⟩,(R u95 Z1484 95),Z2458,Z3670⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1736 98),(R (R Z2748 u119 119) u125 125),Z3862⟩⟩,⟨⟨⟨Z288,Z3975,Z288,Z288⟩,(R u56 Z1197 56),Z1997,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R Z536 u43 43),Z4064,(R Z536 u43 43),(R Z536 u43 43)⟩,(R u95 Z1384 95),Z2239,Z3506⟩,⟨Z724,Z1516,(R (R Z2539 u97 97) u114 114),Z3741⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z1791,Z2799,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3920,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z983 18),Z1866,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z345,Z4006,Z345,Z345⟩,Z1259,Z2046,(R u63 Z3267 63)⟩,⟨⟨(R Z614 u108 108),Z4108,(R Z614 u108 108),(R Z614 u108 108)⟩,Z1427,(R (R (R Z2326 u110 110) u111 111) u125 125),Z3593⟩,⟨Z783,(R u127 (R u95 Z1594 95) 127),Z2647,Z3800⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3940,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1053,Z1898,Z2977⟩,⟨⟨(R u1 Z417 1),(R Z4026 u23 23),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1303 18),Z2100,Z3328⟩,⟨⟨Z643,Z4139,Z643,Z643⟩,Z1455,(R u63 Z2385 63),Z3633⟩,⟨Z812,(R u95 Z1635 95),Z2706,Z3835⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3960,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1108 82),(R u98 Z1944 98),(R Z3016 u114 114)⟩,⟨⟨Z486,Z4048,Z486,Z486⟩,Z1355,(R u98 Z2152 98),Z3464⟩,⟨⟨Z670,Z4167,Z670,Z670⟩,Z1500,(R (R (R Z2483 u108 108) u110 110) u111 111),Z3686⟩,⟨(R u82 (R u65 Z859 65) 82),Z1752,Z2753,Z3873⟩⟩,⟨⟨⟨Z302,Z3980,Z302,Z302⟩,(R u56 Z1202 56),(R (R Z2009 u111 111) u119 119),Z3177⟩,⟨⟨(R u107 Z545 107),Z4070,(R u107 Z545 107),(R u107 Z545 107)⟩,Z1398,Z2243,Z3524⟩,⟨(R Z747 u31 31),Z1529,(R u34 (R u18 Z2561 18) 34),Z3756⟩,⟨(R Z938 u23 23),(R u34 Z1800 34),(R (R Z2805 u114 114) u120 120),(R Z3900 u23 23)⟩⟩⟩,⟨⟨⟨⟨Z88,Z3924,Z88,Z88⟩,(R u82 Z1000 82),Z1874,Z2948⟩,⟨⟨Z380,Z4012,Z380,Z380⟩,Z1271,(R Z2060 u120 120),(R u63 Z3271 63)⟩,⟨⟨Z618,Z4113,Z618,Z618⟩,Z1433,Z2331,Z3601⟩,⟨Z787,(R u127 (R u95 Z1599 95) 127),Z2655,Z3810⟩⟩,⟨⟨⟨Z184,Z3944,Z184,Z184⟩,Z1065,Z1905,Z2990⟩,⟨⟨(R u1 Z424 1),(R Z4032 u23 23),(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1319 82),Z2109,Z3339⟩,⟨⟨Z651,Z4147,Z651,Z651⟩,(R (R Z1470 u31 31) u61 61),(R u63 Z2398 63),Z3641⟩,⟨Z816,(R u34 (R u1 Z1663 1) 34),(R (R Z2721 u55 55) u61 61),Z3842⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3964,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1120 82),Z1962,Z3087⟩,⟨⟨(R Z510 u66 66),Z4053,(R Z510 u66 66),(R Z510 u66 66)⟩,(R (R Z1367 u31 31) u59 59),(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3489⟩,⟨Z700,Z1504,Z2488,Z3704⟩,⟨(R u18 Z890 18),(R Z1770 u43 43),Z2762,Z3880⟩⟩,⟨⟨⟨Z318,Z3984,Z318,Z318⟩,Z1214,(R u56 Z2014 56),(R Z3200 u61 61)⟩,⟨⟨(R u107 Z554 107),Z4076,(R u107 Z554 107),(R u107 Z554 107)⟩,Z1403,Z2281,Z3559⟩,⟨Z751,Z1536,(R (R Z2615 u55 55) u59 59),Z3761⟩,⟨Z953,(R u34 Z1811 34),(R u56 Z2878 56),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3930,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1010 82),Z1881,(R Z2962 u123 123)⟩,⟨⟨Z400,Z4016,Z400,Z400⟩,Z1282,Z2083,Z3317⟩,⟨⟨Z622,Z4128,Z622,Z622⟩,Z1440,Z2339,Z3614⟩,⟨Z792,Z1618,Z2671,Z3826⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3949,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z1077 18),(R u34 Z1916 34),Z2995⟩,⟨⟨(R u65 Z440 65),Z4036,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1328 82),(R u34 Z2122 34),Z3390⟩,⟨⟨Z657,Z4155,Z657,Z657⟩,(R u95 Z1475 95),Z2448,Z3651⟩,⟨Z822,(R u34 Z1719 34),Z2732,Z3854⟩⟩,⟨⟨⟨Z244,Z3969,Z244,Z244⟩,(R u95 Z1169 95),(R Z1983 u55 55),(R Z3094 u59 59)⟩,⟨⟨Z518,Z4059,Z518,Z518⟩,(R u95 Z1373 95),(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3496⟩,⟨(R Z720 u110 110),Z1510,Z2513,Z3732⟩,⟨(R u82 Z903 82),(R u107 Z1780 107),Z2778,Z3884⟩⟩,⟨⟨⟨Z331,Z3988,Z331,Z331⟩,Z1239,(R u56 Z2021 56),(R (R (R Z3226 u110 110) u125 125) u128 128)⟩,⟨⟨Z559,Z4085,Z559,Z559⟩,Z1410,(R Z2297 u61 61),Z3574⟩,⟨(R u95 Z767 95),Z1546,Z2623,Z3765⟩,⟨Z964,(R u98 Z1829 98),(R u56 (R Z2884 u55 55) 56),Z3910⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
