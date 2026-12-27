import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2395708 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1053937981860438178) (lf 123709622509769) (lf 123154966773776)) (node (lf 113811198828687) (lf 1396146124410372118) (lf 136904835915977) (lf 475171)) (node (lf 84122774184073) (lf 1745101) (lf 1892567) (lf 12885450816)) (node (lf 53330676293657) (lf 53331750412305) (lf 3473729) (lf 138554169589866))) (node (node (lf 13355835527) (lf 96218677297294) (lf 1843405) (lf 117657945423896)) (node (lf 3422724115) (lf 136901614280857) (lf 110016824868412175078228012) (lf 16241279011)) (node (lf 87421711769739) (lf 1646665) (lf 942187) (lf 15704342595)) (node (lf 123705863905425) (lf 132506252353737) (lf 3359063) (lf 123705863905425))) (node (node (lf 9597722763) (lf 132504104607917) (lf 193520556703776) (lf 113260167282716)) (node (lf 99516339658901) (lf 35738221977629) (lf 132506990739664) (lf 15704899690)) (node (lf 1302559) (lf 13893214411) (lf 3350935) (lf 15369683030)) (node (lf 1417379) (lf 16309182611) (lf 3457383) (lf 1417379))) (node (node (lf 43432789811215) (lf 3825639445) (lf 2007269) (lf 10603749406)) (node (lf 118207768879251) (lf 106115557105825) (lf 68727597867123) (lf 133053121708086)) (node (lf 35736342749213) (lf 14027432077) (lf 3260709) (lf 15704342629)) (node (lf 127005338427527) (lf 1540278906820018198) (lf 3187075) (lf 127005338427527)))) (node (node (node (lf 1204363) (lf 7315267629) (lf 123709622493337) (lf 133050571571216)) (node (lf 44531361898509) (lf 35737953558553) (lf 9150666052579048063144) (lf 1335363)) (node (lf 7969714099905612644488) (lf 1630279) (lf 2039929) (lf 12885729344)) (node (lf 106113677910173) (lf 62128917192721) (lf 3178821) (lf 136355683172466))) (node (node (lf 7305658333200028598407) (lf 35737416572945) (lf 1745053) (lf 128653061865496)) (node (lf 5570256915) (lf 9150449853405433594024) (lf 139104127639757) (lf 16912449571)) (node (lf 10671579283) (lf 15638012103) (lf 2072701) (lf 16912449603)) (node (lf 8265006124671624773776) (lf 8265082710607389065360) (lf 3318163) (lf 8265006124671624773776))) (node (node (lf 13624270987) (lf 132503030800529) (lf 123709555343520) (lf 126454307012636)) (node (lf 30238650343447) (lf 106115557138589) (lf 132506722107568) (lf 16912859260)) (node (lf 1288047087694561294) (lf 13893197963) (lf 3547567) (lf 133055269191766)) (node (lf 1482925) (lf 5973385237) (lf 3375473) (lf 1482925))) (node (node (lf 96216999387275) (lf 12685058227) (lf 1612345848116068390) (lf 10604027934)) (node (lf 100615582834823) (lf 106115490054304) (lf 139104664576181) (lf 548922)) (node (lf 53328528793625) (lf 1504246261309063238) (lf 3277107) (lf 16242221170)) (node (lf 7046832169) (lf 972895731106496662) (lf 3383707) (lf 7046832169)))) (node (node (node (lf 1543626759) (lf 12685025453) (lf 136903761928345) (lf 86871619387416)) (node (lf 114910844690577) (lf 66524816023605) (lf 1925227) (lf 15033720928)) (node (lf 7969822190145161560200) (lf 118211393167559) (lf 1693419988130136120) (lf 131954281152576)) (node (lf 106113677910161) (lf 123709085573321) (lf 3342667) (lf 106113677910161))) (node (node (lf 92919001391241) (lf 132503030849709) (lf 16980386005) (lf 138548666662936)) (node (lf 12013707411) (lf 3959840795) (lf 8855504637150434525356) (lf 12886327360)) (node (lf 10478020867438799962124) (lf 14027399305) (lf 16980484285) (lf 126457662455886)) (node (lf 417827) (lf 8855446076609772716176) (lf 3490145) (lf 417827))) (node (node (lf 15944059559947) (lf 92487031319405306755432466) (lf 1089997568963535010) (lf 136349911810076)) (node (lf 47830836371475) (lf 139101174472861) (lf 64329148424243) (lf 113261912113206)) (node (lf 720663361889681550) (lf 5436448843) (lf 3359007) (lf 15369764960)) (node (lf 1368103) (lf 16443449557) (lf 3506545) (lf 1368103))) (node (node (lf 113810124972175) (lf 16443187381) (lf 128108608413863) (lf 131951999451166)) (node (lf 118209782145171) (lf 614467) (lf 9150688575524852891828) (lf 827450)) (node (lf 18143888220177) (lf 114912858300559) (lf 3424567) (lf 128658296356966)) (node (lf 15637749927) (lf 53332287348761) (lf 10939924496) (lf 15637749927)))) (node (node (node (lf 10134560903) (lf 96768768688294) (lf 1728715) (lf 10201022488)) (node (lf 7674638256168252850316) (lf 106115288719529) (lf 129758144512170) (lf 15704342563)) (node (lf 32437673631771) (lf 127008023109831) (lf 1121530463204868280) (lf 13825065027)) (node (lf 123705863938201) (lf 123709085573265) (lf 3539279) (lf 123705863938201))) (node (node (lf 1138699) (lf 106114751783057) (lf 16980385949) (lf 100066027552796)) (node (lf 12013756563) (lf 35738222026797) (lf 1657386792527921232) (lf 15033811040)) (node (lf 103914386137229) (lf 8560262142083443769480) (lf 3260675) (lf 136353267253326)) (node (lf 1466531) (lf 14430150867) (lf 3309923) (lf 1466531))) (node (node (lf 112710479126669) (lf 1089971177395601554) (lf 958565) (lf 11678236702)) (node (lf 47832447049751) (lf 1581121) (lf 16443662515) (lf 15369420854)) (node (lf 87421510402190) (lf 1679563) (lf 3490079) (lf 133055940280416)) (node (lf 100617059377319) (lf 48934106587159) (lf 3424633) (lf 100617059377319))) (node (node (lf 113811198697611) (lf 1499191) (lf 66528037642343) (lf 1425443)) (node (lf 7896026202252887867526) (lf 11953940565911115726914) (lf 2039991) (lf 16107044922)) (node (lf 53328528777233) (lf 113813011087502) (lf 3350935) (lf 138553901154406)) (node (lf 1400875) (lf 66526963769417) (lf 105562780467216) (lf 1400875))))) (node (node (node (node (lf 1138823) (lf 1053936882281627786) (lf 123709622509721) (lf 15369109520)) (node (lf 6420178585566483398790) (lf 828762948696850582) (lf 136905372803273) (lf 1335354)) (node (lf 101715094462613) (lf 1876173) (lf 1892535) (lf 113262583201856)) (node (lf 53330676293649) (lf 62127843434513) (lf 3506497) (lf 133057014022256))) (node (node (lf 11208417415) (lf 1450033) (lf 2072801) (lf 123155503644696)) (node (lf 5570207763) (lf 106115288604825) (lf 139104396091627) (lf 16241680498)) (node (lf 10671595675) (lf 5973352521) (lf 942139) (lf 16107044931)) (node (lf 123708011454617) (lf 123709085524113) (lf 3424599) (lf 123708011454617))) (node (node (lf 11476770955) (lf 132503030833297) (lf 1585320401054597152) (lf 117658213859356)) (node (lf 117108525703317) (lf 35738221912093) (lf 132506990739632) (lf 16107552880)) (node (lf 17044242358287) (lf 129206509478091) (lf 3449251) (lf 126458199326806)) (node (lf 1417385) (lf 1744981) (lf 3211625) (lf 1417385))) (node (node (lf 43432789794827) (lf 7852204085) (lf 1892455) (lf 113260301500446)) (node (lf 87421443301511) (lf 106115288670369) (lf 112434676543674628493180980) (lf 136351656640566)) (node (lf 53328528793629) (lf 1941709) (lf 3309861) (lf 15705350250)) (node (lf 8486322021408760414342) (lf 14564384979) (lf 3219847) (lf 8486322021408760414342)))) (node (node (node (lf 1335435) (lf 11879686315) (lf 136903762026649) (lf 136349106503696)) (node (lf 97316511015053) (lf 66524816023607) (lf 8855486620552901755048) (lf 13825761358)) (node (lf 7969822190145161576596) (lf 56630687948871) (lf 66528306077753) (lf 15369502784)) (node (lf 88521357598865) (lf 123709085573325) (lf 3293509) (lf 138554706460786))) (node (node (lf 84122371432583) (lf 62126769446953) (lf 2072781) (lf 131951596797976)) (node (lf 5570453523) (lf 9150418326558640242840) (lf 139104127639725) (lf 16912769148)) (node (lf 10671579275) (lf 13490512009) (lf 8389566573) (lf 117661569302606)) (node (lf 8265006124671490523280) (lf 8855378520966094717072) (lf 3375457) (lf 8265006124671490523280))) (node (node (lf 11476885643) (lf 132504104607889) (lf 1859683) (lf 128653330300956)) (node (lf 47830836387863) (lf 139101174472885) (lf 1990771) (lf 12214288438)) (node (lf 1288046537603203086) (lf 129206509461643) (lf 3522841) (lf 136353804124246)) (node (lf 1876141) (lf 7852433429) (lf 3441009) (lf 1876141))) (node (node (lf 87420906365063) (lf 16443154611) (lf 1612345298024710182) (lf 15369224222)) (node (lf 118207768879239) (lf 106115489988768) (lf 139104933028053) (lf 13825065018)) (node (lf 35736342749201) (lf 1504246261309063182) (lf 3309875) (lf 16643981413)) (node (lf 11879653543) (lf 1777753) (lf 83572547584016) (lf 11879653543)))) (node (node (node (lf 2617368583) (lf 15906250925) (lf 9150593986187843240136) (lf 10939990040)) (node (lf 6493974569610265067656) (lf 66524816023593) (lf 130307900137643) (lf 1876131)) (node (lf 1269787) (lf 127007486189767) (lf 1693419987324829752) (lf 133053792796736)) (node (lf 123705863954577) (lf 132505178595529) (lf 3359055) (lf 123705863954577))) (node (node (lf 110511187435657) (lf 106114751783081) (lf 15101239453) (lf 86871887822876)) (node (lf 10403111059) (lf 11584825526706189451290) (lf 9298226494919463764140) (lf 1425475)) (node (lf 86322065875085) (lf 15638143177) (lf 139104597409980) (lf 128656685744206)) (node (lf 811043) (lf 1728595) (lf 3514795) (lf 811043))) (node (node (lf 24740957921293) (lf 133602945163411) (lf 827491) (lf 138548935098396)) (node (lf 47832446984211) (lf 139100905971869) (lf 7718330451) (lf 117659958689846)) (node (lf 87971601793174) (lf 7315497035) (lf 3408159) (lf 126458870415456)) (node (lf 56628540153895) (lf 2007253) (lf 3309941) (lf 56628540153895))) (node (node (lf 113811198713999) (lf 12685058197) (lf 15503777959) (lf 133051511095326)) (node (lf 100615985488007) (lf 680003) (lf 2040051) (lf 1876026)) (node (lf 35736342732825) (lf 114363102478534) (lf 3506487) (lf 131956831289446)) (node (lf 12416589993) (lf 66526426882121) (lf 11678122000) (lf 12416589993)))) (node (node (node (lf 11208302727) (lf 792729753094504590) (lf 1663131) (lf 105563317338136)) (node (lf 7674638256168252850312) (lf 106115288719513) (lf 129758144315562) (lf 15704809578)) (node (lf 32437673615379) (lf 118211393151111) (lf 1024115) (lf 14362001475)) (node (lf 106113677893777) (lf 132505178595473) (lf 3277139) (lf 106113677893777))) (node (node (lf 1006739467) (lf 132504104607919) (lf 1843297) (lf 10469457948)) (node (lf 14161436819) (lf 35738222026781) (lf 1657386792527724592) (lf 1425509)) (node (lf 10537312397) (lf 1663051) (lf 3285391) (lf 138552290541646)) (node (lf 1859747) (lf 16309199059) (lf 3342691) (lf 1859747))) (node (node (lf 918828892453707914) (lf 1482805) (lf 1876195) (lf 100066161770526)) (node (lf 47832446984199) (lf 1441187618913452064) (lf 16309313715) (lf 126456051843126)) (node (lf 1318945) (lf 15906480331) (lf 3522847) (lf 136354475212896)) (node (lf 96218610196615) (lf 1540279456911474758) (lf 3449251) (lf 96218610196615))) (node (node (lf 96217938911367) (lf 1396146674501828646) (lf 108807456308923179341512744) (lf 1425571)) (node (lf 7896026205551422750854) (lf 1679561) (lf 1990887) (lf 16241279034)) (node (lf 53330676293661) (lf 1712209) (lf 3375425) (lf 131957099724906)) (node (lf 129204361732267) (lf 66526963769369) (lf 9664225296) (lf 129204361732267))))) (node (node (node (node (lf 1204359) (lf 4094042157) (lf 119311441666201) (lf 128652524994576)) (node (lf 7600770206283894702214) (lf 1515577) (lf 136905372803241) (lf 12885426211)) (node (lf 101715094462601) (lf 1876181) (lf 1761463) (lf 117660629778496)) (node (lf 88521357631641) (lf 62128917192781) (lf 3522881) (lf 136355548954736))) (node (node (lf 13355901063) (lf 35737416605713) (lf 1843357) (lf 15369175064)) (node (lf 5570224147) (lf 136902151184553) (lf 132507057873101) (lf 16643981347)) (node (lf 10537361555) (lf 14027399367) (lf 876603) (lf 16241279043)) (node (lf 123708011454609) (lf 132505178546321) (lf 3473751) (lf 123708011454609))) (node (node (lf 10403045515) (lf 106114751733905) (lf 1585320401054597152) (lf 123155772080156)) (node (lf 954862087519248530) (lf 68723839311917) (lf 1085497268139327664) (lf 16241770610)) (node (lf 1288047087694594070) (lf 15772262603) (lf 3482023) (lf 128657222615126)) (node (lf 1482921) (lf 5973385299) (lf 3342701) (lf 1482921))) (node (node (lf 43432789794823) (lf 7852236853) (lf 57731273252903) (lf 117658348077086)) (node (lf 100615985504407) (lf 869298094524989600) (lf 139104933028083) (lf 138550679928886)) (node (lf 18144022437905) (lf 15906480269) (lf 3326245) (lf 16108003440)) (node (lf 3825541159) (lf 14430134471) (lf 3342715) (lf 3825541159)))) (node (node (node (lf 1335443) (lf 12684992683) (lf 136904298930377) (lf 138548129792016)) (node (lf 114909770817679) (lf 66524279136297) (lf 9150634525732254580904) (lf 14362001443)) (node (lf 7969822186296669536392) (lf 47834057990151) (lf 1693419988130267224) (lf 126456722931776)) (node (lf 106113677910169) (lf 132505178595533) (lf 3342661) (lf 138555109113976))) (node (node (lf 92919001325703) (lf 62126769446929) (lf 1679517) (lf 133051108442136)) (node (lf 10134659219) (lf 4094124083) (lf 139104396091597) (lf 12215238710)) (node (lf 711654513434574986) (lf 14564335817) (lf 8389566525) (lf 123159127523406)) (node (lf 1335331) (lf 8855446076609906966672) (lf 3440993) (lf 1335331))) (node (node (lf 13624369291) (lf 1466419) (lf 106994141370980030466244642) (lf 131951865233436)) (node (lf 47832447000599) (lf 106115557073053) (lf 7852679251) (lf 105565330604086)) (node (lf 88521357615247) (lf 15772246155) (lf 3391773) (lf 138552827412566)) (node (lf 1876149) (lf 1745107) (lf 3457393) (lf 1876149))) (node (node (lf 96216999387271) (lf 12685090997) (lf 15638257863) (lf 126454441230366)) (node (lf 100615985488019) (lf 106115221553312) (lf 139104933028021) (lf 14362001466)) (node (lf 53328528793617) (lf 1504246261309030414) (lf 3326259) (lf 16644874360)) (node (lf 12416524455) (lf 66526426882133) (lf 85771570872336) (lf 12416524455)))) (node (node (node (lf 4764852231) (lf 15906218125) (lf 8265118743802991411352) (lf 11678187544)) (node (lf 7674566190327676371080) (lf 66524816023577) (lf 129207851638955) (lf 15435874339)) (node (lf 17044376608787) (lf 113812943986823) (lf 16711884985) (lf 136352327729216)) (node (lf 123708011454623) (lf 114912858284177) (lf 3440975) (lf 123708011454623))) (node (node (lf 110512261243017) (lf 97318524493969) (lf 16980385997) (lf 10940022812)) (node (lf 12013723795) (lf 1548349) (lf 9298240007367613317292) (lf 13825851470)) (node (lf 103914386186389) (lf 14564270217) (lf 3162371) (lf 131955220676686)) (node (lf 1368227) (lf 47834460741651) (lf 3539297) (lf 1368227))) (node (node (lf 86321394720907) (lf 819754100241744018) (lf 860261) (lf 10603487262)) (node (lf 30238650327047) (lf 864795044384964764) (lf 7718199347) (lf 123157516910646)) (node (lf 87971601793166) (lf 5436448781) (lf 3440927) (lf 128657893703776)) (node (lf 56628540137479) (lf 1745045) (lf 3342709) (lf 56628540137479))) (node (node (lf 96217938911371) (lf 16443154581) (lf 1044962122311188646) (lf 136350046027806)) (node (lf 118208171532423) (lf 811075) (lf 2040039) (lf 15435874362)) (node (lf 53328528777241) (lf 114363102478478) (lf 3522871) (lf 133056342933606)) (node (lf 15637815465) (lf 66526426882073) (lf 100065222246416) (lf 15637815465)))) (node (node (node (lf 10134610055) (lf 96768768688270) (lf 14094516378) (lf 10201096216)) (node (lf 7674638256168252833928) (lf 106115288703129) (lf 129207784521898) (lf 16107044899)) (node (lf 32437673615371) (lf 127007486173319) (lf 1024107) (lf 15033172035)) (node (lf 123705863938193) (lf 123709085556881) (lf 3293523) (lf 123705863938193))) (node (node (lf 1812062219) (lf 132503030849681) (lf 193520556769360) (lf 105563585773596)) (node (lf 7748434236364146507923) (lf 68723839311931) (lf 1657386792259289136) (lf 1876142)) (node (lf 12684861589) (lf 43435877294091) (lf 3293443) (lf 123159664394326)) (node (lf 10773348927599370633250) (lf 16309215443) (lf 3359079) (lf 10773348927599370633250))) (node (node (lf 1171471) (lf 3825639475) (lf 1908965) (lf 10603675678)) (node (lf 87421443301523) (lf 1441187618913386528) (lf 1099011914909499570) (lf 128655075131446)) (node (lf 18144022470681) (lf 1712333) (lf 3178789) (lf 138553498501216)) (node (lf 100617059360903) (lf 1540279456911474710) (lf 3506553) (lf 100617059360903))) (node (node (lf 113810124955783) (lf 1396146674501828630) (lf 132506789404873) (lf 12214255651)) (node (lf 1253401) (lf 1745097) (lf 1990871) (lf 16643981370)) (node (lf 35736342700049) (lf 44535523155985) (lf 3408193) (lf 133056611369066)) (node (lf 129204361715851) (lf 123709622509781) (lf 113259361976336) (lf 129204361715851))))) (node (node (node (node (lf 1335431) (lf 3288702989) (lf 136904298930389) (lf 131951059927056)) (node (lf 26939175854093) (lf 66524279136309) (lf 136904835670185) (lf 12886237248)) (node (lf 6789122479188201341064) (lf 125358554317000) (lf 1117025763931635894) (lf 123158187999296)) (node (lf 88521357631633) (lf 62128917192777) (lf 3547567) (lf 138554572243056))) (node (node (lf 13356032135) (lf 62126769446957) (lf 2072789) (lf 126454038577176)) (node (lf 3422773267) (lf 136901614182553) (lf 132507057873069) (lf 16644333688)) (node (lf 10537361547) (lf 14564270279) (lf 1702428836518248506) (lf 16643981379)) (node (lf 8264866511433774596240) (lf 132506252353681) (lf 3539287) (lf 8264866511433774596240))) (node (node (lf 11476787339) (lf 132504104607913) (lf 15101272273) (lf 15369207836)) (node (lf 1237015) (lf 68723839311901) (lf 132506990543024) (lf 16644423800)) (node (lf 1288047087694594062) (lf 15772278987) (lf 3514795) (lf 131955757547606)) (node (lf 1876137) (lf 7852433491) (lf 3285391) (lf 1876137))) (node (node (lf 87420906365067) (lf 12416622771) (lf 1612345848116297798) (lf 123155906297886)) (node (lf 118208171548823) (lf 106115490054320) (lf 139104664576213) (lf 12885426234)) (node (lf 35736342749209) (lf 1695823) (lf 3309863) (lf 16241279077)) (node (lf 3825606697) (lf 14430036119) (lf 3416479) (lf 3825606697)))) (node (node (node (lf 89070240874630) (lf 15906218155) (lf 123709622395033) (lf 85772107743256)) (node (lf 97316510998665) (lf 66524279136281) (lf 9150666052578913616040) (lf 14362632278)) (node (lf 7969822190145161576584) (lf 56630687883271) (lf 1693419988130267192) (lf 128655746220096)) (node (lf 123705863954585) (lf 114912858316945) (lf 3293515) (lf 123705863954585))) (node (node (lf 110511187370119) (lf 106114751783085) (lf 2072733) (lf 136349643374616)) (node (lf 10403094675) (lf 4094124059) (lf 139104396091565) (lf 1425466)) (node (lf 10478020867438799962132) (lf 15638077641) (lf 16980549869) (lf 15369617486)) (node (lf 319523) (lf 8855446076609906933904) (lf 3473761) (lf 319523))) (node (node (lf 13624500363) (lf 63225878470707) (lf 1053968771944571042) (lf 133051376877596)) (node (lf 30238650327059) (lf 139101174472877) (lf 7852679219) (lf 12214362166)) (node (lf 88521357582479) (lf 1053955576194228362) (lf 3522845) (lf 15033213024)) (node (lf 1026919682631073954) (lf 1777877) (lf 3482023) (lf 1026919682631073954))) (node (node (lf 96217938927759) (lf 12416622741) (lf 15638257831) (lf 128653464518686)) (node (lf 118208171532435) (lf 581699) (lf 9298276040563618513108) (lf 15033172026)) (node (lf 53330676293663) (lf 1504245711217672206) (lf 3359031) (lf 16913309820)) (node (lf 11342766217) (lf 66526963769431) (lf 86871082516496) (lf 11342766217)))) (node (node (node (lf 9597689991) (lf 97318524510351) (lf 9150562459341049888920) (lf 100065759117336)) (node (lf 7674638247921714299016) (lf 106115288719541) (lf 129758144512202) (lf 15436374118)) (node (lf 17044376608779) (lf 118210990497927) (lf 136905641238713) (lf 138551351017536)) (node (lf 106113677893785) (lf 132506252353743) (lf 3457359) (lf 106113677893785))) (node (node (lf 900812294115631238) (lf 132503030849705) (lf 15101173917) (lf 11678220316)) (node (lf 14161207443) (lf 35738222026805) (lf 1974385) (lf 14362722390)) (node (lf 103914386186381) (lf 15638012041) (lf 3187075) (lf 133054732320846)) (node (lf 1400995) (lf 12470512450370236071954) (lf 3162467) (lf 1400995))) (node (node (lf 95118293082253) (lf 1089970077883973778) (lf 893029) (lf 10940039198)) (node (lf 47830836371463) (lf 1135011022027194524) (lf 16443662563) (lf 12214640694)) (node (lf 87971601760398) (lf 14027432139) (lf 3473695) (lf 131956428636256)) (node (lf 10847144904496058220550) (lf 1761367) (lf 3375481) (lf 10847144904496058220550))) (node (node (lf 113810124955787) (lf 9002857885867424759956) (lf 1908841) (lf 138549069316126)) (node (lf 118209782145159) (lf 696397) (lf 2040023) (lf 15704342586)) (node (lf 35736342732817) (lf 114363102445710) (lf 3522875) (lf 136354877866086)) (node (lf 15637881001) (lf 66526963769429) (lf 9664151568) (lf 15637881001)))) (node (node (node (lf 11208351879) (lf 96768768655502) (lf 1843413) (lf 113259898847256)) (node (lf 1204243) (lf 136902151184565) (lf 1941613) (lf 16107462768)) (node (lf 87421711769747) (lf 1035945575462789254) (lf 1024059) (lf 15435874371)) (node (lf 106113677861009) (lf 132505178579089) (lf 3342675) (lf 106113677861009))) (node (node (lf 5033287691) (lf 106114751766673) (lf 193520556769312) (lf 10469531676)) (node (lf 86321931657363) (lf 68723570860061) (lf 132506789224625) (lf 15436464230)) (node (lf 6936696433977169445004) (lf 12175328511995280900106) (lf 3326211) (lf 14362124374)) (node (lf 1384611) (lf 14430134419) (lf 3424615) (lf 1384611))) (node (node (lf 17043571204107) (lf 7852171315) (lf 1941733) (lf 105563719991326)) (node (lf 100615582834835) (lf 1441187618644951072) (lf 2007157) (lf 131953610063926)) (node (lf 18144022470673) (lf 15906513101) (lf 3195173) (lf 15436914790)) (node (lf 127005875364007) (lf 1540279456911376406) (lf 3539321) (lf 127005875364007))) (node (node (lf 113811198697607) (lf 1396146674501730326) (lf 132506789404841) (lf 12215148598)) (node (lf 84628054252200188107210772) (lf 1876169) (lf 1990839) (lf 16912449594)) (node (lf 53328528744465) (lf 62128917192783) (lf 3440961) (lf 136355146301546)) (node (lf 783720904639398026) (lf 119311441764505) (lf 117657408552976) (lf 783720904639398026))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xda222bc4570941 0xcb418344a186fe 0xde419283748f1f 0x1e4e2f485bc8f23) (w 0x15ec2a8c5e90aa1 0x1d6a3cbc1450f2b 0x18aa3ccc75308f2 0x1e6e3c2875707f6)) (q (w 0xb7c2c2c5490b09 0x1e7e2ed85d88f3b 0x101418347a18afe 0x1e962ed85ac8f47) (w 0x144422185d98bb2 0x1ea60b784428f4f 0x16aa3d5c4790a19 0x17a42eb47ad8aa2))) (q (q (w 0x1ec62f485aa8f5f 0x119c3d9c7930bad 0x17ba3dac4790f56 0x158a3dbc6710712) (w 0x1ee60de858b0b52 0x15ba2e0c5450b81 0x17a42e447af8f5e 0xe3c1ca83068f77)) (q (w 0x156e2a4855a871f 0x110a3dec0e302ad 0x18023dfc38902fe 0x9ea3e0c16f02d6) (w 0x1eec2de47c38516 0x3240a445bd8972 0x99c12a47c582d2 0x1c1c21187168f8f)))) (q (q (q (w 0x1f2e25184c08f93 0x11223e6c4a3092d 0x39c0ab47cf872e 0x1f4e04081548fa3) (w 0x1b423eac68f001d 0x3a3ebc6ad0102 0x1f66356867f00ea 0x160c3edc5b30b61)) (q (w 0x165a3efc4410fbb 0x91c17647e18b9e 0x1f961d084488fc7 0x11022a1c5430ae1) (w 0x10bc3ae45718f5a 0x1fa63ef82dc8fcf 0x3a343c687001d 0x1a0c00747eb8d22))) (q (q (w 0x1fb608f81210d07 0xe462108391060d 0x103c2048435060d 0x10d421883068fdf) (w 0xffe1ff87a28fe3 0x1e8e39680810d71 0x15ba349c693001d 0x1e8428847f38bd2)) (q (w 0x1fde3f9857a8feb 0x156413f85470ae5 0x1fe62ed85a28ab3 0x1ff61ef87fb8aaa) (w 0x175c2d0c5e90b41 0x20062a185548fff 0x165233fc67f001d 0xbaa401c3df0ff2))))) (q (q (q (q (w 0x201e1678805845e 0x1c14369828b0e95 0x202e21583069013 0x1b5436983ef0dc5) (w 0x203e2d085aa901b 0x1b54383828b0eb5 0x151c2d884409023 0x204e11781ce8a8f)) (q (w 0x15a240ac0810439 0x14ee2b082510a76 0x15863a0868f039d 0x14ca2b4c58905f1) (w 0x73a347c45f08c2 0xbaa355c76f0d56 0x15042b2476f859e 0x9843dc4541837a))) (q (q (w 0x1d40aa426185f2 0x1ee606e81528acb 0xb72409c2331025 0x1dc34348178fba) (w 0x8ec17348198e06 0x207609481529037 0x164a40fc129001d 0x20862d585e98bd2)) (q (w 0x1f842ab482386da 0x73c409876e904b 0x1a443a8875d0d72 0x1dbe2e085a48d23) (w 0x204e167824105d5 0x9cc1ea813d0189 0x209e3fe8148827b 0x194a414c0ad0279)))) (q (q (q (w 0x1bea415c2bd0576 0x3a416c64f0576 0x1a2c007482f8cf6 0x130c197848c8d17) (w 0x8cc10f4831898e 0x464324483383b2 0x132241ac6f50cda 0x173241bc32d0666)) (q (w 0xfbc36348398a8a 0xc741bb483b8d6e 0x70c0e482aa907b 0x10c02380928557) (w 0x130c1af84b28087 0x12ce0e381f70992 0xd3a41fc18502a5 0x1ad21a7c41d06b2))) (q (q (w 0xce2420c68b00f6 0x9b416b484383ee 0x140427e8774908b 0x1d0c27d8748908f) (w 0x14d2423c8471093 0x42ae884b8bc2 0xfec288484d837a 0x13cc27b8748909f)) (q (w 0x1e2427e874a90a3 0x13fc3a4485390a2 0x13f437048558da6 0x242ac8550a0a) (w 0xc7a29ac5370a6a 0x6240aa4537864a 0x8ec26448578246 0x216e012837690b3)))))) (q (q (q (q (q (w 0x217613f87af0a25 0x14de1bc853706e9 0x88410f820b0405 0x6d40db822090bf) (w 0x18ba42fc85f10c3 0xb9a431c2890516 0x70c0e2824705ae 0x1ab414586b090cb)) (q (w 0x21a61c9830690cf 0x14422a4c5490aed 0xd1c24b4577851e 0x213e147884e90d7) (w 0x21b60dd845b08a1 0x2044147818d0c45 0xde2437c75b04f2 0xcbc1d44871868e))) (q (q (w 0x1272439c4c3098e 0x144a43ac0470092 0x144a222c4450bb2 0x128c24c487788f2) (w 0x164e3dd859290f3 0x87a2a2c5450b01 0x15142e647bb804e 0x11e41c484bc8a8b)) (q (w 0x13d427984508b9b 0x13fc281845090f7 0x202e213880a90fb 0x21fe023807303fd) (w 0x9f2440c0b702a5 0x221616d88838fee 0x221e1ff80e107d1 0x22261bc83111015)))) (q (q (q (w 0x222e10682110439 0x8820f5c1eb0439 0x223e42f888d8096 0x19ee00788610cf5) (w 0x1882430c21d0d89 0x9e4404828f031a 0x224e14c82e69123 0xdda44ac2450125)) (q (w 0x11f426048978726 0xe2423c844488fb 0x226e20f83909133 0x204417489d8892) (w 0x4a4420889f80fa 0x21060ab8153008a 0x1c523dec07d0f79 0xef420e48a1851e))) (q (q (w 0x16fe2ed85be877b 0xc1a18cc31906f1 0xafc31e45db8842 0x228e1e78306857f) (w 0x2062452c08106e9 0x56240cc70300fa 0x7d424648a78252 0xc1a454c4c1098e)) (q (w 0xc1a1fec3fd0802 0x1ec35848ab881a 0x22be20f85da915b 0x882458c3f50a21) (w 0x2041bc48b383fa 0x184e309800e916b 0xbaa45bc54304f9 0x162245cc2ed04da))))) (q (q (q (q (w 0x162617c80011096 0x1f1c12a826905d1 0x6fe0df800e8f8f 0x1122425c06702a9) (w 0xc0420b88bb86ba 0x116c227430185f6 0x113e40b843e882f 0x174240bc3890885)) (q (w 0xd1c1b945b38b66 0x22fe1f8843e917b 0x97c267853b0379 0x23063d6843e8a77) (w 0x11421acc3590839 0xb6a228c4fd0a02 0x91c26147f58fea 0xdac410843c9187))) (q (q (w 0x203c22148c586fe 0x102418348c787be 0x11dc2644409881e 0xa5416f85130446) (w 0x101e20388aa9193 0x51c455c7ad0885 0x233608c81449197 0x111623c83fb0889)) (q (w 0x233e2f5815f0c1d 0x125a0f5c1eb0441 0xd0e1a184a98952 0x16c2468c18b02ad) (w 0x48c0aa45b18b66 0x234e1a6849c8b67 0x546033818b02a1 0x2356221882106d1)))) (q (q (q (w 0x9f246bc24d04f9 0x1e9421f48019002 0x22ac0a245a38b46 0x23661bf84b88f4b) (w 0x3643fec7fd0289 0x237612282ec91b7 0xbe246fc51f0d5d 0x1ec42b7458d8b1a)) (q (w 0x1ec613e843f0adf 0x231a2dec5bd08cd 0x1122470c0cd0302 0x161c2ba41a18342) (w 0x237c21386c88aeb 0xdd4010837291c7 0xfd4066880291cb 0x12e42d8843c9007))) (q (q (w 0x13240fb82ec91cf 0xe5c47248e9848e 0x23b60d182e891d7 0xc7a46fc8df0d91) (w 0xc1a472c37311ca 0x1af447188ef86c6 0x23ce06c814491e3 0xf7247ac47908cd)) (q (w 0x10f247bc5ad0ff2 0xbe247cc3df101e 0x176428642f98b16 0xdac41084408b17) (w 0xe040b6806111f7 0x173c2ab814691fb 0x1841b685978b2e 0x208e41184428b9f))))))) (q (q (q (q (q (q (w 0x23fe0658169118d 0x1ed2480c0d904f9 0x11e41bf85bd0a56 0xb6a2dec6bf0d86) (w 0x1ab23dac5130f42 0x2d40a9490381b2 0x238c2ed49058172 0xc2c2de49078d7a)) (q (w 0x112c1ae88e50d6a 0xd1440584970d92 0x16f635b86bf0d7a 0x20ec2de835d1151) (w 0x238c18389070d72 0x1b1c27e88f10d7a 0xc2c25045bd89e6 0x16f627d85bc91c7))) (q (q (w 0x105a478c061028d 0x6e412b44178376 0x13be23084ee84af 0x7fa278c46109e1) (w 0x6dc10041ff836e 0x80e0db82028403 0x9620f1c1b503c5 0x6e412a42598372)) (q (w 0x12c622f84b084ab 0x122a244c45d0911 0x1174247448b88ba 0x12d622f84b4891f) (w 0x227a246c45d0919 0x6ec43d489f80ee 0x21f60dd887c90f7 0x11ea228c1bb08a1)))) (q (q (q (w 0x1164271447b88aa 0xcfe178833e89c7 0xeda128c1b104a1 0x6bc0eb43b785e6) (w 0x11360d9844c83af 0x1d2a459c0751165 0x1a9c40f48919122 0x6e60dc87c6903f)) (q (w 0x21fa22cc4590a75 0xfc4470453b836e 0x14f629e80008f8f 0x229fc53f0001) (w 0x15740de40018a72 0x15762af81bc8a73 0x149a0dec5630379 0x179c2a645278bca))) (q (q (w 0x152e2c3854a8a9b 0x16da2a7c5870a9d 0x178c2ae455f8bc2 0x62e380008abb) (w 0x16722b1c5a90b1d 0x16a429e45878b52 0xbe62d482f88a7b 0x14fa2b6c5790ad9)) (q (w 0x6d4007453f8af2 0x6ee0dd800e836b 0x3a0d6c1ad001d 0x70400741b7836e) (w 0x15e6344800e8383 0x3a2c7c657001d 0x1a8c007459d8d2e 0x16de34f800e8b53))))) (q (q (q (q (w 0x3a2e3c635001d 0x1a6c00745e18d4e 0x3e2f8800e8bc7 0x73a003c007039d) (w 0x340e7400b8016 0x114c17a844c801b 0x11360d88458839f 0xbe61f983ed05f1)) (q (w 0xb6a1f6c345092d 0x151425d43f38576 0x14f42b5445385ba 0xd061a088e488b3) (w 0xdba2f2c57504f9 0xb3417545e78b2e 0x18d60f485408be3 0x11dc16f87a10a25))) (q (q (w 0x195e26384c10446 0x2c0068007105d 0x165e2cb836a8d13 0x1af414f82a50d11) (w 0x1a6e24f84968d2f 0xf7234fc20f0969 0x7c0da46a3819a 0x15742e1847a8d4f)) (q (w 0x1576035815688f7 0x134613e84d10a21 0xbb42e1c2230979 0x175c28982850a16) (w 0x142e2eb850d0b92 0x12f23d0c0c702a5 0xba22a2c2df0a8a 0x1ac430a82d10536)))) (q (q (q (w 0x1a22417c16f02d2 0x5ec22746898d7a 0x23860c082da90ff 0x56c0b1882f0c6d) (w 0xca419284c0905f 0x131c19784c2920f 0x144c13184e29213 0x4429f490b8a1a)) (q (w 0x461b68369007e 0xf6c1ef80a5076d 0xedc008859e921b 0x2961ed83df014a) (w 0x1a22487c19b05d5 0xfb2488c2cb048a 0xfc19f43ed894a 0x10fa489c36d06d2))) (q (q (w 0x245e16d89158fba 0x1eaa48cc0390a69 0x442c8491b899a 0x9ac278491d9226) (w 0x247e26683dc84d7 0x248636285230d5d 0x248247bc8f7087d 0xf1c3d5492389f6)) (q (w 0x16843cf80a507b6 0x10f42d585ad0bd2 0x21fa492c30b06fe 0xb2c299487f8576) (w 0x904123868909d2 0x2424111887f0d62 0x1abc29286c10946 0x237c405842f0c6e)))))) (q (q (q (q (q (w 0x1afc49286c30d7a 0x20ec49084cb1246 0x1acc33c86c70d6e 0x248e34d84b88d7b) (w 0x175422b82f71215 0x79c13185410b8a 0x12f43d585130412 0x16bc2d688390f3e)) (q (w 0x98e23c843d11ce 0x1b1221ec5710289 0x1f2a22bc52309fa 0x1aba199c32d0666) (w 0x111222bc6bd08ae 0x20a408845c5851e 0x31235ec2e9021e 0x2b60878111015a))) (q (q (w 0x1ae4414c42311bd 0x10a4183445788ae 0xd8c34f442d885a 0xc1a34fc497093a) (w 0x1e3a205c4110816 0xb6a208c3cf06ba 0xd1425442bd857a 0x1a6e19d869a8953)) (q (w 0x110a3c7c0c90289 0xd74183490b8fb6 0x249e1ae84c6924b 0x2482494c4af0a65) (w 0x239222bc45709e6 0x24ae2088373064e 0x14ca496c20f03fd 0xfc4351492f8956)))) (q (q (q (w 0xccc1e784128d47 0xc4e18983729263 0x1a222ecc5d9087d 0x8fc48849338596) (w 0x24ca488c2ed05d2 0x128c4354933859e 0x24460cf891090d7 0x24d6113822b0a81)) (q (w 0x18da49bc0d90291 0x24444334637885e 0x66c1744867850a 0x19640b186369223) (w 0x20bc481407180e2 0x56c06381570cb2 0x196619483728c6f 0x228a1c6c38d10d1))) (q (q (w 0x1e742da43338666 0xde402681548f3b 0x11fe23f88c2809b 0x1852417c3931179) (w 0x219e356828f10ce 0xddc31b830907bd 0x16843ed843f00e2 0x219c28985d70bba)) (q (w 0x1ad41bd83890be6 0x20ec35b84ff08ae 0x1afc361847909fa 0x1c627986c709f6) (w 0x98c2f9c5250d5d 0x19e435d86c300e2 0x20ec27d86bf0996 0x14a427986c709fa))))) (q (q (q (q (w 0x16f4483882e80e3 0x17cc36042638946 0x115c35a807104c6 0x1c635c892111be) (w 0x98e25c85b10885 0x110a22bc3ef0885 0xd7c183458b8b16 0x16f62d884bc86bf)) (q (w 0x54a2f9c389102e 0xb2409f463781da 0x1c641480708cf3 0x14ca357c93305d1) (w 0x9c417446b589d2 0x1afe13885328d77 0x982360c1cf08cd 0x79c10383550792))) (q (q (w 0x19fa0f3c131025e 0x147c3654207823e 0xd5614a86e284c3 0x87a361c04b036d) (w 0x48410346c78472 0xfec14a8916840f 0x10dc2198306902f 0x34005867e9053)) (q (w 0xe042fa482f8db2 0x219e11d82189077 0x87a417c007105d 0x8f410e486980da) (w 0x4a406e815891bf 0x245e03c83789207 0x7ae0f581e30441 0x9c110492183fa)))) (q (q (q (w 0x176e1e785da9267 0x209a49cc2030431 0x8f410f48278196 0x24f604083769277) (w 0x105e20b84dd0a0d 0x20ba49fc82106d5 0xa8c176482f8db2 0xba24a1c2451283)) (q (w 0x251e1648945853a 0x87a2f8c23f0be1 0x11cc0f1494980e6 0x144c3d984689297) (w 0x3e24a6c4790f67 0x78a1f3c02507ce 0x1e7c3d5494f83e2 0x254e0c882ec92a3))) (q (q (w 0x20ea4aac3631151 0x1f5e35687d700de 0x20ee14e82a3105d 0x174c128851f09c5) (w 0x18ca2b5c25f0ad6 0xe4c1b945d382f2 0x70c118883092af 0x10741e6892492b3)) (q (w 0x2076077881c879b 0x24960db81b50441 0x55a026c0770099 0x5dc16e407781ea) (w 0x24b424b495b8576 0x3bc309492d893a 0xcac084495d8c42 0x2586217864292bf)))))))) (q (q (q (q (q (q (q (w 0xde41ba83250799 0x258e0958154879b 0xec24b2c3470939 0x84c25843b186ba) (w 0x225a109c2e70a66 0x1740ac4315862a 0x259e194831e912f 0x21324b4c26904ad)) (q (w 0x1302028c05100a6 0xd6c24e40538906 0xe0c2e7435b8932 0x21361c184bc8b9f) (w 0x110a131c37f04c5 0x3641ee493f927e 0x197c0b685f892d7 0x117c24b496d8e0e))) (q (q (w 0x198c08c864092df 0x46432646418dd6 0x1d724b8c6f90ce2 0xdaa4b9c6ef0a3e) (w 0xc2c1b7497586fe 0x1c4a4bbc7350ee6 0x16a24bcc6090472 0x25ee3b4800b000e)) (q (w 0x2c00381b70431 0x25f60058007036a 0x1bcc00580070d05 0x260603d815692ff) (w 0x4a43dc498381c6 0x86402286a6930b 0x344bf46a7843a 0x25f6006897c92ff)))) (q (q (q (w 0x19ac003800b0b1d 0x13c24c3c66b001a 0x1ec34343d387a6 0x26261df83e889e3) (w 0x1442278c07509e1 0xc2c38245d98bb2 0x13ec27e898b8e1a 0x7cc0f68218931b)) (q (w 0x15760c5855c931f 0x25624c8c02f0211 0x12ac24c4993895e 0xe2439a499583f6) (w 0x63c0ab49978702 0x266e1c484449333 0x128c261499d82fe 0x1ec0f681e2933f))) (q (q (w 0x3a4d0c21d0432 0x268e03d806f00ea 0x16a4d2c07b02b1 0xd86049809b06c2) (w 0x24921b1c3630961 0x13ec20b489f913e 0x269e1f888f8882f 0xd3e0048881069d)) (q (w 0x14ca440c2a505d9 0x78410f436386c6 0x26ae0ed88689353 0xe761ce83a3060d) (w 0x26b600e8023043d 0xeb61d682fb075d 0x80a1d7c37f0881 0x70c4c7821f008e))))) (q (q (q (q (w 0x261a4c7c1f303da 0x19ca121c2430492 0x128c29942498a46 0x26c61d28306935f) (w 0xdd24d9c34706e9 0x19da1ccc39900e6 0x18624dac65d0a3e 0x123a4dbc6fd07ea)) (q (w 0xfd4311448f865e 0xfc43ad49b987de 0x18824ddc9b90c5e 0xbb24dec73d07f6) (w 0x6d24dfc2330532 0x1d2a4e0c1290256 0x18a24e1c9bb137a 0xb9a4e2c75507e2))) (q (q (w 0x8624e3c22f059e 0x1f92023c21f008e 0x19ca3f2c2fb0812 0x7c410f49c989f6) (w 0x5743c741f183ea 0x17bc0c1866683eb 0xdfc368478f8f82 0x91441747c18dbe)) (q (w 0xff422449cb847e 0x2736060811087fb 0x273e15d817b0fd1 0x273620582a11399) (w 0x442200c4010bb5 0x116c43d45db866e 0x21f622d887c90f7 0x20ea228c45b08a1)))) (q (q (q (w 0x1e3c4b6483b8536 0x251e0cb89468f1f 0x252a4a1c19f1285 0x26e44de494b804e) (w 0x15ae267856a92db 0x1572029c39300a5 0x72c4c9455d81c6 0x23fe1f888fe9327)) (q (w 0x27321a7c129069d 0xbec1a049b9839a 0x25660e589588683 0x9aa40bc181102d) (w 0x1bcc4bf426b89b2 0xc002812c89b3 0xe661a38398825b 0xba2379c02302ad))) (q (q (w 0x13ec36d46bf8d7e 0x26f61a383cc92ff 0x11c60138471129d 0x273614b82cb05cd) (w 0x13c4e8c20f0405 0x1e4c23449d38926 0x86402389d088d3 0x25f414b82e693a3)) (q (w 0x275e0e8821e93ab 0x130a234c47708d1 0x1de24ecc45d08be 0x25a24edc73b0616) (w 0x1400e828309fe 0x2776027853692d3 0x1e324efc1750c79 0x5524f0c77908f2)))))) (q (q (q (q (q (w 0xb2c4c349e38242 0x279e072815293cb 0x126424b804f03fd 0x1f603e831493d3) (w 0xc5630083830e59 0x27ae03f80790b1d 0x12d24f6c3470f21 0x1e221adc49906b6)) (q (w 0x1dfa25ac77508f2 0x24924f7c77108f2 0x16842854925801a 0x2c00685e08a17) (w 0x16a4f8c76d000e 0xdc424b436586ca 0x91c44949f3898e 0x27d61e989289127))) (q (q (w 0x1c005800d0375 0x1eec1bc49f788b6 0xcbc32c47bb80fe 0x11e428746598916) (w 0x45c08a853e93f3 0x27f61cb84c893f7 0x2924ffc30b0cc5 0x33442e40a58616)) (q (w 0x9f242ec28f07ea 0x3d44ae4a01849e 0x34309495d87ae 0x189400386250016) (w 0x2c00385e28c4b 0x6da3b1c763001a 0x1a2a501c00d000e 0x1cbc006800b000e)))) (q (q (q (w 0x281640d80708d17 0x6d40db88670d11 0x1aba503c2cb059e 0x1abe4ec82e10476) (w 0x281416782cb000e 0x13407d81069413 0x111c1d48037082a 0x1464260824b05c2)) (q (w 0x117c4ec831f018a 0x1184181830508ba 0xb44503800b05fe 0xb2c27c84f709ea) (w 0xde5048a05059e 0xb3c01b86af0019 0x130a01bca050596 0x91c50284850a62))) (q (q (w 0xe7c1834037806e 0x6dc4338696809b 0x2c0068007036a 0xa9414f845f095e) (w 0x27644be40fb806e 0xa7c344823b036b 0x24a2182c037054a 0x90401b84c30a2e)) (q (w 0xde07d8305059e 0x3ee29185210ded 0x90606c80c90c41 0x2c00680070fd5) (w 0x171c0bc800e860b 0x5e40ba85ea882b 0x7c101821c888f 0x32c36944c38006))))) (q (q (q (q (w 0x1802120c2410c2e 0x3a28bc16502d2 0x1d4418245218016 0x34003859c860b) (w 0xba2344c75f0016 0x344bd46978596 0x1bb406c86ca8d5f 0x9fa3afc4fd09fe)) (q (w 0x4640fa486781b2 0x24a60c882ea83eb 0xb6a4bdc01d02a5 0x1752502c28902ce) (w 0x8e4175456d8ada 0x281e03788de8bab 0x87a504c30b06d9 0xa544704a0b83b6))) (q (q (w 0xa341438540941b 0x1ee608f87b88a83 0x1cac2ff80731365 0x283e1bd837f0712) (w 0x872508c06f02a9 0x1fc42f4a1383fa 0x285e090884a942b 0xf0426e84950839)) (q (w 0x23ae1a388ea9433 0xe7250dc3291179 0x10242248a1d8866 0x1cf42ff8643086e) (w 0x56c0b7816b02c2 0x287e0b386210e82 0x1bb23eac04b0fa9 0x26b43ea4a218a3e)))) (q (q (q (w 0x12723eac0b3043a 0x17342ff4a2383fa 0x88c11d82390e8e 0xb3415185608b9b) (w 0x65c4a382eb05da 0x289e2d583ae944b 0x22721a0c38b0681 0x15821c5c1a30812)) (q (w 0x28944a38233045e 0x58c0b486430c42 0xa244418a04913b 0x220e36986210482) (w 0x243a502c0d50a69 0x99c40d490f8472 0xe24220426784d2 0x1d32512c7db04d3))) (q (q (w 0x1d12514ca21085e 0x28b62518a2b8a4a 0x283c25c8479108d 0x160429288390e8a) (w 0x132c3a5880905b6 0x108c0d445818e0a 0x283c51541a9847a 0x1d0a3d4c3eb0f52)) (q (w 0x1622517c47909f6 0x35401d83870792 0x1f7c1c2844f019e 0x1c6c39e88cd028e) (w 0x15ec2a8868d0e7e 0x153408c812f0262 0x108c15d82dd0afa 0x1b4c0d4812f8e8e))))))) (q (q (q (q (q (q (w 0x190c3828a210e9a 0x88c37686651452 0x4c404489ce8353 0xaec16e857d0a9a) (w 0xb742bd8551028e 0x1bb408c82bb0e7a 0x22611e85ff0446 0xe8420785db0981)) (q (w 0x1d0404485310fe2 0x226139826d0cca 0x233406387a90215 0x1f6c2bd85510e7a) (w 0xe1615d82dd0b06 0x233406387ef0215 0xb742bd8551070a 0x9b413980890e8e))) (q (q (w 0xaec3a0821105aa 0x28a432181a90446 0x28843a687050cca 0x28b429940898dda) (w 0x8c411b856109d2 0x1b4c1118089025e 0x190c3828a210e9a 0x22637686651452)) (q (w 0x14c4097c9091015 0x127c27985808353 0x1f6c50784408423 0xb6c29285830e8a) (w 0x273a1c2c4e51012 0xec0984387941e 0x156c2a78535028e 0x10f42da80cf01aa)))) (q (q (q (w 0x89c29c8a0f0882 0x1cfc38d83870456 0x96c08c82bb0d1a 0x4ba01dc6d31456) (w 0x14943a282278946 0x84429943878e82 0x1c1432182bb0e7a 0x190c15d873d070a)) (q (w 0x8461c387470e0a 0x1d321c2c01f129d 0xe1e3768a21070e 0x86400f84fb03c5) (w 0xb540e1820d1116 0x1cf41c387470076 0xee37686430e0a 0xec51084230e99))) (q (q (w 0xee04486651452 0x22401d84230421 0x28843a686ed1452 0x154415881448077) (w 0xb6c2bd88830113 0x188414486650482 0xab445b42118da6 0xabc1c3c1450aaa)) (q (w 0x90436982890422 0x1c1401d86210cca 0x148c3a4403b8dda 0x8421e4c6ed0423) (w 0x199450f86ed0076 0x1f540aa403b8e0a 0x11b445444e582ae 0x1304395893d120e))))) (q (q (q (q (w 0x1cf44e7837b0702 0xa2c429457d8e82 0x16d42c282db0a46 0x1fc439e817b0882) (w 0x1d04263890906f6 0x62c27245818c86 0xe2439585ff0102 0x160c3ed8441075e)) (q (w 0x202440b82db0c42 0x2142272c7050e96 0x13c42f45898a46 0x15f44a584a30442) (w 0x1cac0408a210e9a 0x1c1439e89cf0702 0xdd42c4803b0dda 0xe043958081127a))) (q (q (w 0xec11e82370bfe 0x190c39e89cf06f6 0x88c38286ed1452 0xdd420d8154809f) (w 0x62c2c489c28afb 0x17fc395806f0afa 0x13c3a3838906fe 0x1cf44e7887f06f6)) (q (w 0x1bb451486430076 0x1d3421182230e0a 0x11bc4a7404f9442 0x12bc4e884c90986) (w 0x11042c0837b0946 0xb6c3a385830fb6 0x1b4c39e817b09ca 0xaec01d8a210e9a)))) (q (q (q (w 0x1c143768a290c86 0x1d342118809009e 0x1624376403b9442 0xec41ba403b8076) (w 0xa74476404f8f22 0x11be29188488763 0x11042d788390b9a 0xe24217864302f2)) (q (w 0x1d1c11c85ff0e7a 0x1bb4211874b0476 0x130e01d8a210e9a 0x13960fb899f131d) (w 0x151e39e85470ba1 0x15f62b084ab1455 0x11122c0c18d1281 0x1d0409745cd86fe))) (q (q (w 0x4c404385fe8bb7 0x156c2a78943028e 0x10f425e85b50482 0x283c23c85470882) (w 0x14942918745108e 0x1d2c39e889d0232 0x158432185db0e8e 0xb2c16782d10a62)) (q (w 0x28843a686ed056a 0x2582043c03b0986 0x10fc2da855b03ea 0x1cf436986211386) (w 0x1d04257812e83eb 0xf4c517850e825f 0x16b4299879f09be 0x1d1c2be83890882)))))) (q (q (q (q (q (w 0x67c2b085ff025e 0xa140fa829d0546 0x227404382eb05ce 0xec510874d0dda) (w 0x21e3a5873d0986 0x4be3a3847908dd 0x1e7c28984771186 0xa3c0ba843f0b5a)) (q (w 0x190c2c086211386 0xb3c16885310ac2 0x7d63a5873d0596 0x4bc376899f1455) (w 0x16b43cf851308ee 0x63444889c3087e 0x19940fa82eb02b6 0x1b4c376873d010e))) (q (q (w 0x1d2c01d8a210e9a 0x28843a684230986 0x23ba01dc6ed0b12 0x2812043c4c7106e) (w 0xec35b40cf819e 0x4be25184c68077 0x21a0fac2410cc9 0x12c1e64087879e)) (q (w 0x26c2237c49d10ea 0x9b4299439f873e 0x139611b84e48987 0x24e2138c2710985) (w 0x11f2261c1d9008e 0x13fc10843a5874a 0xb6a23ec03b0dda 0xa2c31c450f8516)))) (q (q (q (w 0x116622c82508a8f 0xf822bec9370d99 0x1c22c0c2ef05e6 0x1740e88589843e) (w 0x6c405384588bb7 0x6c624284c8814f 0xb7a22cc07f1351 0x200447944858452)) (q (w 0x7ac03845ff81b2 0x190e4d680708c43 0x882332c5a112d5 0xb8410e422180fe) (w 0x17f41bf86068d1b 0xfbc46046b7932e 0xe241f787848da7 0x9f2395c441087e))) (q (q (w 0xd5430b456f8ade 0x228430d435590c6 0x334308473f90c6 0x280a3a0c3d70482) (w 0x97c053474b8016 0x1abe3b486ae8f53 0x1f56305828b0be9 0x23623f7c34d0935)) (q (w 0xeba2d8c3af0b62 0x11322dec37f0b7a 0xc4049444d8156 0x1c00685209003) (w 0x1e1c28f86f88a43 0x205e29187369013 0x20de0bd81830bd9 0x292424c0df0b1d))))) (q (q (q (q (w 0x144a052c5e90b42 0x422428c28b07de 0x11aa42fc3cf07aa 0x151c328446b8616) (w 0x1b4414587388a8f 0x1c00685c690eb 0x4840a8487f8016 0x1c00685b682a3)) (q (w 0x58c31e48838016 0x224629186e69117 0x1d2a44ec51f0dcd 0x58c31d48a18416) (w 0x13642928762916f 0x1bec292877c9183 0x1494399477d81f6 0x27e437e48d98dd6))) (q (q (w 0x27da476c6f50df2 0x2302477c2cf0596 0x1dfa49cc2cf0596 0x19724a7c6fd0a4a) (w 0x17b24b0c66f0a4a 0xd8a4c7c16302da 0x1bda1b1c1c90596 0x147437f46f78a3e)) (q (w 0x149436e451d8a4a 0xb2c4a249978d96 0x263c2e985ee928b 0x263e22f89e88ba7) (w 0x1aae26c851f0d55 0x26a6291851f0f15 0x26a437f851b0df5 0x26c60af86449353)))) (q (q (q (w 0x27460b781690c35 0x27e60b781810c21 0x280e0b481630c1d 0x280c30881750c65) (w 0x11fe251847e9407 0x1dca441c7651105 0xfec37e4a058616 0x24a611f8928941f)) (q (w 0x17b2290c6030a41 0x111e223860f02fe 0x287e312817510fd 0x1862494c2cf1251) (w 0x5fc3084a0f941e 0x5a42f54a2182da 0x1f8a510ca210bde 0x5d432647e38532))) (q (q (w 0x5d43234a298c56 0x1cc250fca1f0c4a 0x1ce42fe8735133a 0x8fc1724a2b8c3e) (w 0xb243574a2d8336 0x1bde28e86f6945f 0x1be2488c2d11221 0x27a2518c77b0a4a)) (q (w 0x1bdc3c049e98946 0x14943b8451d8a3a 0xb3451647818dea 0x66e0cd85f0945b) (w 0x28ce39b83810c11 0x1bf451ac51f0f19 0xf4c167892e946f 0x28e629184d8925f))))))))) (q (q (q (q (q (q (q (q (w 0xd1c4964a3b8d5e 0x21fe323887e947b 0x1ada1a2c3450d3d 0x1d1234fc37b06ee) (w 0xfc437649c5938a 0x19c4b14a3f8c32 0x2906094863692c7 0x1bda10ac21506c9)) (q (w 0x2044f543658a52 0x2576073895c8def 0x24ba3a0c2790e81 0x61c50b492f8392) (w 0x25a600f896893d7 0x27d2418c9d91061 0x6343e849f58392 0xbfe17f87e48fa3))) (q (q (w 0xd12043c9d9010d 0xe041b5434587da 0x3cc07681b686d7 0x3ce107874a81db) (w 0x1a5a107c4790be5 0x164c50447e5852e 0x285e18488bc8b27 0x1baa4ffc9ff0cd9)) (q (w 0x2132521c6f50616 0x148c2fb45938b26 0xf72522c609109b 0x1bf437c86f51236) (w 0x186248dc523136e 0x29263168a478a46 0x292e31485250c31 0x1bb2526c7e11411)))) (q (q (q (w 0x5942f64a4f936e 0x233e467861094a3 0x294e338815d0c99 0xb9252ac4090891) (w 0x5745284a578592 0xdec5044a51919e 0x296e1c18a0894b3 0x1c6a2c9c3830b25)) (q (w 0xfd431445818b02 0x3a41414a5d8e8a 0x1bb41f786ee94bf 0x87c0a782828ddb) (w 0xa0e1f78950829f 0x174c30089b10ccd 0x8ec45c81b492a3 0x1d320dac7e300e2))) (q (q (w 0x26a23f1c75d07de 0xb3440249b189fe 0x294e529862a900b 0x2752530c15d0c89) (w 0x224e449823b1326 0x233c31981710bdd 0xd1c02748cf94a2 0x1bd2528c08113ab)) (q (w 0x298e37e86f9041e 0x148c3c184b50be5 0x205c37545f394c6 0x107419d836b102f) (w 0x1740a682570176 0x28ec0ec8833029e 0x17cc11182e70596 0x110c52285ab0bd2))))) (q (q (q (q (w 0x1df44e38a510d6e 0x6440c689c31362 0x2ee038815b032a 0x53e37785230eb1) (w 0x28ea05dc1950176 0x2ec3f282ed0466 0x13fc03889b1138e 0xc144cd86028177)) (q (w 0x220c4f8897d0d12 0x26c43be892f0c4a 0xa6c14b828500e2 0x6440ca815b0532) (w 0x95e27f80bb05c6 0x136429184ff0d5d 0xa5c14c8257100e 0x2ee03889b10176))) (q (q (w 0xc1212bc2330985 0xb8e2b089f107de 0x1cda124c2490cb9 0xc2c3cf87f91236) (w 0x1740a488270aaa 0x8e40ec88331292 0x1bd2261ca490196 0x220e3ba86258a46)) (q (w 0x92451d83c90986 0x8e417382cb1386 0x1df4497815b034e 0x130e4d880710176) (w 0x88c52285f3029d 0x130c48882d105ce 0x130e4d889c302b6 0x130c14b82991475)))) (q (q (q (w 0xa5e4d8877d125e 0x19d4333820f0bdd 0xd1c2988496841f 0x20cc0238969010a) (w 0xb9c1658a3b03b2 0x24bc43685f30446 0x148c37c44c3948a 0x53a2f9c7830a63)) (q (w 0xa6c05d80710986 0x56c3be8297033e 0x148c37e40bb9362 0x1bb214dc789052f) (w 0x53c14d83ef0422 0x26c205dc0bb0423 0x1bf205dc0bb0846 0x149452e44c38dda))) (q (q (w 0x2ea48dca4f129e 0x8cc17640bb89fe 0x201c4df8a3a9337 0x26c405d87e500e2) (w 0x1d5205dc50509fe 0x26fe37787e58a4a 0xd5c1d481950109 0x27cc24b8909011a)) (q (w 0x11c4b484a3025e 0xa640ec883304ae 0x25f40da889310da 0x264c4ec89cd09fe) (w 0x26c405d80710476 0x91417240478a06 0x6d64e081548177 0xd6a0ecc0691425)))))) (q (q (q (q (q (w 0x27e432f4257836e 0x5fc2fc429993a2 0x13c40c189a286af 0xea60c0861286b7) (w 0x13c637381810c31 0x56c072835b02ad 0x224e03788d09067 0x2122468c06f0355)) (q (w 0xecc47b484981ca 0xd5c30d4969883a 0x56c4f3884b06af 0x163c4248152939b) (w 0x5d430d46138c26 0x4840ab863d01ca 0x197a424c04502b6 0x394307488b9116))) (q (q (w 0x1f6c1d749e78242 0xc400549f18b06 0x148c27f871293e7 0x13fc3ba4a138dce) (w 0x234a528c6f50a46 0x13fc3be48d383fa 0x148c27f85a894bb 0xe244734a638d06)) (q (w 0x125c039849f148a 0x291643683470a6e 0xc2c131869b11a9 0x148c375469b86fe) (w 0x291434d881694cb 0xfbc52e84ff10da 0x1414528847908fa 0x5bc319469b80e2)))) (q (q (q (w 0x222e4458a4582f6 0x183a309c1810c25 0x2124090817b0302 0x163a090c0091066) (w 0x298a528c68702de 0xea2531c6370aca 0x48409486871066 0x222a090c15b14c6)) (q (w 0x49452843a9885e 0x4841d44127824e 0x1c44d880470d36 0x148c27f87828243) (w 0x48609083a98df2 0x48609084ff0535 0x121234dc06911bd 0x8344fa42938526))) (q (q (w 0x2562242c9e910f2 0x27640d444a7894e 0x6a615a844f0446 0xcae193832b0219) (w 0x2922227c98b0e05 0x9d414a80bd01be 0x9ac1e9879f0a22 0x10fc29985ad09be)) (q (w 0x284c21384190352 0x234c24b8211036e 0x14143be84a310f2 0x11c43689a900e2) (w 0x6a627f81210876 0x9d64ed851f1485 0xf4e251841b092d 0x48443689a90efa))))) (q (q (q (q (w 0x1a0a0d4c4ff0352 0x1cea419c5e30a4a 0x6042f548df8a3e 0x39442589598306) (w 0x1a1a072c15b139a 0x18dc0a980e50c26 0x279a072c15b0282 0x21240ab817b0302)) (q (w 0x171a309c15b008a 0x1a1c091863782f6 0x56c52080e50c26 0x18f40bc85f881cb) (w 0x5bc3854613906e 0xcc02648498cd6 0x1a402184290132 0x10e11e869b00aa))) (q (q (w 0x11c38980471121 0x1340b78248809b 0x13602381a901ca 0x1341e082530179) (w 0x10c52880df017e 0xa64038815b0242 0x2124445843b0f1e 0x49c02381a901ca)) (q (w 0x11c0d480e51116 0x1360ee8a148087 0x1a622d81cb131d 0x2f622e845f0981) (w 0xce205fc74103e9 0x5dc2f540df8912 0x49e073889281cb 0x17b20d4c3f50c3d)))) (q (q (q (w 0x183a0fac17302fa 0x70412b40e581ca 0x94e2c283f28383 0xbb20ddc1bb0381) (w 0xaac42241c183da 0x25ba12bc2ed05d6 0x9bc06242ab88b6 0x392214c109021e)) (q (w 0x5cc31d40e583ea 0x1cfc36641f58c32 0x5ac0b085ec88bb 0x1306030860c8913) (w 0x288431185170ccd 0x17b611d80708a2f 0x1a6e3aa816f0e1d 0x19ba3a0c1830c09))) (q (q (w 0x8f42fc469b8d36 0x186c0ae865e9093 0x59c307484b8c7a 0x1c3c0c0862892df) (w 0x1d063a087549317 0x2564311817d0c01 0xd761ae895492b3 0x25ba4aac3a30891)) (q (w 0xa8c4cd496f82c2 0x6861d181a0931f 0x199a1d1c98b0ea9 0x222c383864502c2) (w 0x15662ac81449317 0x266e331837f0ce1 0x1c2148c2910a71 0xd5c38349cd847a))))))) (q (q (q (q (q (q (w 0x6944aa435792b2 0x201c4a1887e92ab 0x2242f249e7928a 0x18440b986328113) (w 0x21a22f2c84b12de 0x8dc505484b83c2 0x112e225892c90d3 0x17ba496c103027d)) (q (w 0x1cb24b7c63302ee 0x23440ac49f59456 0x12244b748d182a6 0x90405f865a8913) (w 0x8c61188070817f 0x78a120c7fb07c1 0x25f200fc21d003e 0x8724b7c2a5053e))) (q (q (w 0x5221c2c219070a 0x224c0384a0b80c2 0x285603d86c49427 0x1122440c2231101) (w 0x20944ba4a21810e 0x28ae08c8146904b 0x16a2520c0730c11 0x5442ae8153023e)) (q (w 0x1ac03385a882a3 0x60c0a8860880d7 0x604316817b0c9e 0x5460ad816f0ce6) (w 0x37407189eb0b51 0x18b4327860902a2 0x6040bd81830ce6 0x1d4362415182de)))) (q (q (q (w 0x16a24f1c15b13c6 0x1aba4f5c0e301ba 0xb341648137112a 0x225611c86c4826f) (w 0x18240ad806b0b65 0x278c4f5862d02fe 0x55403786c49487 0x5fc3048a430166)) (q (w 0x56c4f189eb0c5a 0x12c44a886093c7 0x18244f5806702aa 0x193c0ba81790c5a) (w 0x544389815b13c6 0x24c08282ec80cf 0x416304871312f2 0x24c51682450d5d))) (q (q (w 0x40608081030182 0x15402281050d89 0x1aba02ac6090c5a 0x9140888103853a) (w 0x2540498411047e 0x13ba049c7690202 0x96413b83d11222 0x1abc14e89b90222)) (q (w 0x16402b8137048a 0x40a082c64f0266 0x41417281338546 0x6409b809300ae) (w 0x1542d4801d01d2 0x182431687130166 0x4cc17640198c9e 0x193c44a805700ab))))) (q (q (q (q (w 0x1abc12288008127 0x40409f82cd0592 0x19e2049c64f0126 0x22c12286af0182) (w 0x24b4516408b80aa 0x24c0458057059a 0x18b4304864f0032 0x19cc0b4816d02c6)) (q (w 0x544389815b00ce 0x30446e86ae8033 0x28ba033c5f10266 0x19c083813f0062) (w 0x1aba033c5f10266 0x30409c808b8176 0x295c35740938266 0x24c0838031011e))) (q (q (w 0x193c2f8813300ce 0x19cc0b681630c12 0x544389815b02a6 0x251c35740678032) (w 0xc609981070062 0xc409a80c10115 0x1824327819b0266 0x1c4c0ad816d02c6)) (q (w 0xc6033801902a2 0x11408f8a150b51 0x224c362408b82ae 0x22c32781790c12) (w 0x56c03380310ce6 0x1ac0ab40318032 0x18243278153023e 0x5a40bf81750ce6)))) (q (q (q (w 0x56c00c80310c5a 0xc629489a88033 0x1d6401884230f15 0xa2c37040198032) (w 0x19e2ad81488063 0x208a035c7691015 0x15b4128408b86fe 0xc9c45e408f89c6)) (q (w 0x20841b54093865a 0x1c3205dc3810882 0x138445840c189f6 0x406120814a81d3) (w 0x1ac2082c1190bfd 0x20403841359092 0x2c0038924826f 0xc03c89dc8273))) (q (q (w 0x1c209fc2010406 0x7c10c414b902a 0x54603c8070803f 0x80626e887d082d) (w 0x202a10cc35508b9 0x128c3be405380a6 0x14e05e84f300a6 0x202a11fc1cb1015)) (q (w 0x73440542458726 0x60c11187e884a3 0x1a3c30189d9056a 0xe5c122870b0ea2) (w 0x14e029837b0736 0x14e02984f3102d 0x107212cc8750e05 0x13e40234277868e)))))) (q (q (q (q (q (w 0xb3617f8828808f 0x682193c3d50189 0xd563f881a1881e 0x12621c9c37f0885) (w 0x78411043d190f6 0x105e23983788443 0xb320f4c1e908f5 0x175c46441998332)) (q (w 0x133448642cd8af6 0x11762cf83db078e 0x123a23dc5230dc1 0x13d423a84bf03e2) (w 0x147c40586e488eb 0x1b2c1a387910db2 0x259a247c9970102 0x984372446d88da))) (q (q (w 0x25fa24cc42304c3 0x1b2a25fc6e10616 0x6d445944dd8a46 0x26144c187d90cfe) (w 0x1de03d8076836b 0x6d431c81750c2d 0x28240ad805d0b66 0x1f8436a8997118e)) (q (w 0x13cc40683df0b4a 0x1b6c185849909fa 0x123c36886e109f6 0x4ba0dac4dd10aa) (w 0xdfc2fa86df047a 0x1b940da837b0702 0x123c36889970a3e 0x6d636584990daa)))) (q (q (q (w 0x132416681d108d1 0x8f430b86cd043e 0x1b7c0ad818b0322 0xe041bf81570bea) (w 0x1b8c36a837b0fae 0x126427e84f3101a 0x1b8427d86db0616 0x137442a848f0da2)) (q (w 0x16d2234c1b5018e 0x1b3410c863904a6 0x56c0c881870886 0x1b54037889302ae) (w 0x1b8427e84f3101a 0x31c365849909ba 0x247210cc469036a 0x2941ed82f7076a))) (q (q (w 0x16ac29285e90b42 0x81a1dac30b0886 0x54c0ab863900f6 0x17d41da815b02f2) (w 0x6d406384690432 0x13cc36d880d0d96 0x1b8442a84fd09f6 0x1b4424c86d509ba)) (q (w 0x6d633e86cf091e 0xb6c11282290521 0x16e4360420785ba 0x8963cb82da8433) (w 0xa4637e828b0dcd 0x1b843398019126d 0x123e4e8870688d3 0xaf650087f70579))))) (q (q (q (q (w 0xeda270c9b30ef9 0x138e1ef83e1078a 0x6f2277c4231351 0xd2c51141bd856e) (w 0x106020805a856f 0x4321a5c34708dd 0x2084221446f805e 0x86e0ed821a8adb)) (q (w 0x11a22f8c05d13d9 0x12d425e44698102 0x42c19a88a2897b 0x67c04e4107820e) (w 0x3641208936866b 0x199c0b3848e8483 0x18b214cc2990c46 0x1d5a247c6310a36))) (q (q (w 0x276218ac6b7062a 0x137c2ec46798476 0x1a3e0c682ec8cff 0x1ac637a851f0ef1) (w 0xbb235bc1fb00e1 0xf7a0d2c1a50472 0x1e5e1f88779819a 0x2043e980b302ad)) (q (w 0x1f6646f86ea8faf 0x221a3f4c1dd00e1 0xfbc3d547f7877e 0x20561f7843e9003) (w 0x247a410c23d0991 0x1b403848238b42 0x218603f80709093 0x1c3a079c45f01e5)))) (q (q (q (w 0x130a43ac6e70a4a 0x142423e83ef0fca 0x17dc29286048fcb 0x221e27d878090fb) (w 0x1df244ac4230a39 0x13f410048a389e6 0x14743be84e70776 0x139e1d986648777)) (q (w 0x1574332c9631065 0x18ec292864a9067 0x20ce4c288329163 0x5e443e81751496) (w 0x22ce0ad816312c2 0x22cc464c42f1161 0x2254459c9bf0a3a 0x237e16885d491bb))) (q (q (w 0x17e2486c423137d 0x122431e865f02be 0x14e01b80528913 0xd1205ec0bd1151) (w 0xbec1ae43458952 0x7a622a81e886bb 0xd72021c5090085 0x13f401d43038606)) (q (w 0x115623281d686bb 0x11361ee844d0a21 0x22a6151829d000d 0x240428880130f51) (w 0x1df23d4c03d10ce 0x13f43be491189f6 0x247e07189a4923b 0x97c1e580a1011d)))))))) (q (q (q (q (q (q (q (w 0xa3c2bb80ff04fa 0x15d42a583f5019a 0x23e2d085d70b4e 0x26fa050c123107d) (w 0xfac1e5c423087e 0x38c00280c5021a 0x10bc16a483f885e 0x160c3ed883e85ab)) (q (w 0x20fe11181f305be 0x20fc038807b0435 0x147446e81c30406 0x253c14583bb0006) (w 0x28c210dca5d132e 0x1e044c9830b129a 0x24f40e881e111b2 0x104c195832d0052))) (q (q (w 0x266406287e5021a 0x141eb807b0142 0x2304038894f01c6 0xb6428e821b0552) (w 0x265c4a7828b0776 0x108c3f2402994ba 0xb411f88c08143 0xa628e8029005e)) (q (w 0x7a2016c2510a39 0x144c16186810616 0xb6c16f83f307b6 0x16b42c285a10f3e) (w 0x22c41e585b50b56 0x1f446c842f03d3 0xf5c05084b1096e 0xc8417d825b0392)))) (q (q (q (w 0x236416981e88437 0x96c25b807d0a66 0x1f6190877d09d2 0x8b403888930bed) (w 0x16d42c282df07e6 0x236421788b10726 0xb7c111814a83d3 0x108c4df81e9122a)) (q (w 0xb410d807d1462 0x13a410182010766 0xa2c05080290392 0x147446e877d129e) (w 0xc52e899707ae 0x1762014c8a301c6 0xab413e402d8512 0x23c2c2857505b6))) (q (q (w 0x8041d983dd0b4e 0x22544df802d09be 0xa24451894f1236 0x132c0148a4b019a) (w 0x147429488dd0efa 0xa652e899707ae 0x14e2016c3ef11ed 0x1a04341807d9232)) (q (w 0x1a6403e85e2811f 0x21f203ec08f0a4a 0x2322047c2291426 0x149437840a18582) (w 0x1494374414b8ec2 0xfbc48a41c98e42 0x814047807c83d3 0x52c0f482db05be))))) (q (q (q (q (w 0x1194443407d8392 0x1e7c13d83db0a26 0x15fc12f87f30b42 0x28416d87f50af6) (w 0x34c06d8a4b00fa 0xf0401680c7019a 0xfbc145877d0766 0xb433f8200805b)) (q (w 0x147446e877d07de 0x253c145802907ae 0x14744868a5d132e 0x1a8a014c77d09e6) (w 0x29744cb88dd0b46 0xa3c33f402d87e2 0x23743be894f0402 0xfc452e899707ae))) (q (q (w 0x1df401684f30766 0xa8c14e88c0805b 0x23e4c7807080fb 0x28c2050c2e91272) (w 0xa1403e88131132 0xfbc27d87810142 0x20cc43e88a3129e 0x1df40168a4b031a)) (q (w 0xa443a851d11ba 0x1762014c51d121a 0x1154286402d87de 0x29c26f85670502) (w 0xa1c14682010a7a 0x1ea434083b3002a 0x25ac1ef8117022a 0x1e7c4798937119a)))) (q (q (q (w 0x16b42ad85750b42 0xfbc21f85b50b56 0x26fc45888a3129e 0x1df42658423085e) (w 0x7241eb851d11ba 0x265c014896101b2 0x20940a4402994ba 0x2860f482da80fb)) (q (w 0xb0401e8013014d 0x24dc47988671202 0x16142ad857505b6 0x34e14785d88027) (w 0x1df452e802906b9 0x1e441af837481b7 0x81626086768297 0x188a10dc4f10ddd))) (q (q (w 0x2012114ca0314c2 0x7ec00f423f832e 0x29e12e80a684a3 0x111212ec2910d95) (w 0xa3c4ce425f852a 0x184433885ef04f7 0x199c336865b0cea 0xa5614785cc8523)) (q (w 0x1bfa17dc23900e1 0xb1e415863b058e 0x2542190c30b07b5 0x22f2196c517128e) (w 0x3cc24e435d9136 0x4a434340f3892e 0x147c38b435f8256 0xf2e50287348777)))))) (q (q (q (q (q (w 0x102c1ef80cd1491 0x11ec365441387d6 0x1f8425085f2888b 0xccc20385a5029e) (w 0x21ec1a289a90826 0x205c185833b088a 0x13dc01d877d068e 0xcce27a888309f2)) (q (w 0x7340e381cb1475 0x56c44084f088ab 0x33441c88c70976 0x53c52485a506fe) (w 0x1be4203840b0826 0x127c222834507d6 0x115419984970946 0xc2c3be89a910f6))) (q (q (w 0x220c27c84f70076 0x16ac1c9447b89ea 0x101c209814f0b42 0x104e29187830032) (w 0xd141f5830b08f6 0xec22284f51106 0x125c25184f909ee 0x26a443d84550666)) (q (w 0x13d4495447b8efa 0x12c622a833309ee 0x231c373815b0d2d 0x29241bf80cd0f8e) (w 0x1be4203840b029e 0x11141a2851507d6 0xc2c4d484970946 0x220c27c84f70076)))) (q (q (q (w 0x205c23d80f309ea 0xccc3be887b0962 0x205c185841308aa 0xec24b84a30962) (w 0xccc1a28883088a 0x13d427c887b09ee 0xfac22a89a90efa 0xd1621789a88667)) (q (w 0x75a203c42b1351 0x2404140856703ca 0xc2c18685750a7a 0x16d408e82b10236) (w 0x36422187a5118e 0x46e29186a10e4a 0x5ec52489450dcd 0x64291863b02ea))) (q (q (w 0x4761a289a902b6 0xca42d888bd102d 0x75e3be8477065e 0x1bec51f84d507b9) (w 0x238438941e58792 0x9f40f28a01055a 0x16ac2c285750b42 0x292406688bf0b6a)) (q (w 0x1464142829f0542 0x26bc24f85f303ae 0x11543be880b0a66 0xccc27c844509da) (w 0x26a408e84f70792 0x14c1a3865883af 0x7144d4877d102e 0x120c40541e589ea))))) (q (q (q (q (w 0x244c1a98452853f 0x16ec2b188e3126a 0x1e4c23381cf0b72 0x289c1bf830b0bd2) (w 0x124435087670e26 0x134c23341cf8efa 0x289c2d0879307c2 0x1f1c524810d018e)) (q (w 0xcdc0e785230dce 0xa7c2f9848b06fe 0x146423b81e50616 0xad4165827304da) (w 0x71422a811d03ae 0x13e422284ed04b6 0x13d444183331352 0x53a08ec4f70792))) (q (q (w 0x47608e81cf89de 0x75e22a880b1351 0x21b451d899500e1 0x1df40eb8481090e) (w 0x269a0ebc11d1352 0x1adc51d41e5819a 0x73a12dc77d023a 0xd1c40b833b11c6)) (q (w 0x148c38941cf8efa 0x96c1e8429f8dce 0x26a43be8a3b0956 0x148c0fa425b823a) (w 0x20b2150c3450032 0x238413e83dd09aa 0x16ac2c285750b42 0x3341f888bf0b6a)))) (q (q (q (w 0x108c0a784f70792 0xa94524829f0542 0x11141a28285054e 0xa7e4d4825b09f2) (w 0x56c01ac0350159 0x16ac0f283af1492 0x205c2f4837f0616 0x53c24b8347039e)) (q (w 0x26a43be84230a5e 0x76c03840ad868a 0xf240568306839f 0x21ec27b84eb1106) (w 0x111414f851909ea 0x17cc0eb825b09f2 0x101c19984551352 0x8dc4f440ad823a))) (q (q (w 0x21ec1e888a10416 0x2b4251880b1212 0x1df44d48455023a 0x1b6c0668626815b) (w 0x180208ec32107ba 0x184c322870702ee 0x18c428f861883af 0x1c441bf870283b7)) (q (w 0x96e1bf86f883cb 0x18320d8c2370361 0x194a11bc5f70a3e 0x2b214fc63b0a3e) (w 0x203c19040ad89e6 0x1fc4f642a18726 0xa9e0c285b2854b 0x11f20f3c32303cd))))))) (q (q (q (q (q (q (w 0x22ba186c3ef09fa 0x28741fe432f8342 0xb2c1d84333886e 0xd4e0af887e866f) (w 0xa8c20480350fe1 0x10c421c81c5038e 0x9bc0844035886a 0x201c038426f821e)) (q (w 0x106020809a8763 0x10fa166c3f50599 0xb7416d844103ce 0x15442a6857b0b56) (w 0x1d6a0f3c2bb0aa6 0x5ec317860b06aa 0xb6e3b6817302ee 0xf263ad81830c15))) (q (q (w 0x183c311817b0c35 0xff60b9864487a3 0xe040308a4d0aad 0x24c183440b9416) (w 0x114424e4413879e 0x260c06e86c28857 0x10c64498a11140e 0x20641e0812904ed)) (q (w 0x128c1d244358e06 0x25d41b78711089e 0x13cc38a43a586ce 0xe942f485ab102a) (w 0xe961eb80bb0bf2 0xecc38287a107c1 0x75c091841d077a 0x1fe42d5844102b6)))) (q (q (q (w 0x26341b685950bd2 0x1c1c2fc838100ba 0xf8644e8716877b 0x2ec0eb8437885e) (w 0x1742fc83bd0676 0x1bc03840bb8e0e 0x1c205dc0bb077b 0x108c05d443980f6)) (q (w 0x1c1205dc43507c2 0x13fc366443589fa 0x1c52222c2410883 0x2822229c3ef015a) (w 0x1b42fc83810ada 0x1c1402e845300e2 0x13ec27e87030e1a 0x13fc2be445390c2))) (q (q (w 0xcec1b785990ab6 0x13f4382805d083a 0x44c46d844088ab 0x17422283b308aa) (w 0x110627e87050cbe 0x15a423b855f0d81 0xd4419188af0672 0x16fc3f08a0906f6)) (q (w 0x44c2aa85570bce 0xf641e284550292 0x1244265805d0766 0x5c38087090e16) (w 0x1c1c38687050cbe 0x113c229844107d6 0x22b4430870309fa 0x113c222802109f6))))) (q (q (q (q (w 0x22b432f805d10c2 0x8627d84fd0e0a 0x22bc2f2840f0851 0x56c385841f084a) (w 0xc8c424878e8647 0x7400b88ad0042 0xd445044017800a 0x179c2ab833f0fc2)) (q (w 0x22ba010c1191456 0x262c19183398066 0x14fc2c880210912 0x32c06880d70c36) (w 0x1c2c08c8101018e 0x18f432f86850e02 0x262c19785e48043 0x8437340cb8912))) (q (q (w 0xecc0a88703089e 0x2401c8049083a 0xf5c05d849100ba 0xe92010c43708c6) (w 0x1c5c3e4880b1116 0x1074381833b113a 0x8434383c104ee 0x2ec00b870b00ba)) (q (w 0x205438a4021886e 0x16ac28f80ad0f92 0x1b9c01cca2b0aa2 0x102419c81088093) (w 0x56c4c585e50842 0x1c2c02e80850092 0x22ba024c63d0cbe 0xd74210840912be)))) (q (q (q (w 0x1c2c0ad898b0bca 0x2cc37380490072 0x840228687015e 0x5c02e84370c7a) (w 0x10d406080bb0cbe 0x75c2d9878e802f 0x9c29b402182b6 0x48c4bd85b28073)) (q (w 0x12649d8070808b 0xbf44de842d0259 0x1ddc22b8752810b 0x7442d40bb8e86) (w 0x136001804c8183 0x4060e381cb1181 0x1c20a8c4a700e1 0xa94038404d809a))) (q (q (w 0xa964d8804d1016 0x13415283470555 0xa9605b81b6809b 0x53c155c5030085) (w 0x2b4026829b09de 0x16841ed404d89fe 0x2dc05982768537 0x19ac0b086468167)) (q (w 0x8b42a243238e16 0x7bc02181e28673 0x1ec341401b8036 0x28420aac1550aca) (w 0x7040f141938326 0x8e40378191043e 0x164a0e0c005008e 0x88c11d86f908f2)))))) (q (q (q (q (q (w 0xd46351847c83c7 0xeda0cec19d0665 0x2ac199c56b0b0e 0x15d406686a304fa) (w 0x2ae2d585a10b6a 0x267c418808d03e1 0x7fc11d8873025e 0x21e424b834d068e)) (q (w 0x13dc4d4892f0946 0x1df422883ed0a02 0xbb42728830811b 0x125c1a681ff0476) (w 0x1df449784a310f2 0x114428084f71352 0x7fc277808c83ff 0x12e451285d0811b))) (q (q (w 0x7fe1c48497093e 0xcec1a388fd0e6d 0x7fe00c877d03fe 0x42c17482730d5d) (w 0x18b406381331286 0x26ca085c7c50292 0xdfc39b89650a76 0xd76228877d06f6)) (q (w 0x1f1408583ff0c59 0x215400c87690ae2 0x7fc304835d0952 0xf5c2288501096a) (w 0x13dc497808d0f06 0x1714316410b8efa 0x18241ae810b033e 0x24bc3c184b503fe)))) (q (q (q (w 0x13dc00c877d011a 0x214c280884710aa 0x1df2085c45107ae 0xf1c055435d84ee) (w 0x16843a486a30157 0x1e9c3ba85ab0a02 0x641bf82950726 0x22ba1d2c28f07f6)) (q (w 0xd2c51e42ff85fe 0x21e04387ce8697 0xf1618583ef07bd 0xf6620e833b11f5) (w 0xf640898571028d 0x103e1a2882c87db 0x263c17488070205 0x1e22081c6c5031a))) (q (q (w 0x11d21d2c0ad074a 0x88441e8379092a 0x1fc22c831d03c2 0xc7621187588443) (w 0x1e0a216c2dd0e25 0xa3c13f4435847a 0x88c11d842c84ff 0x1da408989bc885b)) (q (w 0x11061fa8778886f 0x17404081470ce5 0x10b436244458d8a 0x114e3b48226885b) (w 0x22f451944558efa 0x193c48389cf06f6 0x108c217880b0eb2 0x88c11d823d0e26))))) (q (q (q (q (w 0x1da43be84a308aa 0x115628f878b0d8a 0xdfc39b844509c1 0x193c0f389cf06f6) (w 0x1a84211842f0eb2 0x147c3c587670e4a 0x116638984550f06 0x116223ac07309c1)) (q (w 0x11144ea44598446 0x16d42ad877d0472 0x11543c1875904d2 0x1b1422c82d912f2) (w 0x1a8c14780aa888b 0x14043168749109e 0x1cdc47886730206 0x88c28484bd088a))) (q (q (w 0x1abc16580470dc2 0x147c3c58233045e 0x16842da855b0712 0x1e7c2d788390b56) (w 0x1e0c3ac82690b5a 0x116416c897908aa 0x2b43c440ab8d8a 0x27b2055c4ef0156)) (q (w 0x1ac147899d1482 0x1b143be80ad0f12 0x1bea222c6e10eea 0x8ec3474455855e) (w 0x4ce099868e88b3 0x10a23dc197131d 0xdda0eec1dd03be 0x1322238c21f08e2)))) (q (q (q (w 0x26a2236c8bd08da 0x2343dd846d048a 0x1df41a386c50ed2 0x1b1402e8468811b) (w 0x141c20b821e88d3 0x110c2da855b08d2 0x10ec00c87490422 0x2b43be83470d8a)) (q (w 0x16a419287f6882f 0x1114469806b0c5a 0xdec20b850108a2 0xd1c3dd89a90ed2) (w 0x111620386c50efa 0x19cc1c4810b082d 0x1384452860900ba 0x1e0c4d4844508ea))) (q (q (w 0x1df43628347011a 0x4cc339408d808e 0x8441d2811b0c5a 0x1bec4d480ad125e) (w 0x10ec00c878306fe 0x1cdc02386e10efa 0x26a2085c749011a 0x19ca08dc77d08a6)) (q (w 0x67c0c6860903fe 0x114423c862d00aa 0x24bc3c48847074a 0x42c4d480ad07ae) (w 0x23439b811b0f06 0x1563be80470dc2 0x641f9828b10a9 0xc44035408d87ae)))))))))) (q (q (q (q (w 0x1cdc0268445117a 0x193c3c4808d13e2 0x1bec1a289a9015a 0x154389877d0032) (w 0x1ac08d878280d7 0x1cdc150877480d7 0xa2c370804d0a06 0xc2046c0190142)) (q (w 0x1dd410f83f303be 0x16d4185805d0b0a 0xdfc1c988d5118a 0xd7420e87370676) (w 0xaaa018c08d0766 0x18b437081dd14be 0x1b141f98a0d0516 0x6440a408d8032))) (q (q (w 0xacc0fc86a68217 0x1524046824d0172 0x44c08585b50b0a 0x193c37d840f0d8a) (w 0x2360568789068a 0x23436280190061 0xd14327840f0df6 0x282018c0ad0f12)) (q (w 0x103c00c8031050a 0x89c3c180ad0f12 0x1da44d480ad0422 0x154389877d0876) (w 0x10d2018c06b0e92 0xd9c3628a3306fe 0xc6c03f837880ab 0x40c316406b868e)))) (q (w 0x1b8435783a50596 0x1e0c023822f0466 0x1b1416e842d0e26 0x26a401882230032) (w 0x15400c84550fbe 0xc400c80ab0062 0x558df6 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(8,8296332496021207130562548075782162),(9,589388002770738417019819339684221330645021),(11,1094503914953367616),(12,16241279009),(13,1035919732711039073),(15,8486322025807343861928),(16,1008911879312097313),(20,15704932439),(22,4464634536726639345696),(24,133052719054945),(26,9335065917327406268569),(27,139104932995265),(28,69521130766660912129826958),(29,14362787926),(32,4219246330294658346999938901188744),(33,1035928528602734689),(34,87971601817735),(35,1581239),(36,132502292406414),(38,1695927),(39,8855446075510126411918),(40,16616688715103144019930474951534026758),(41,139104932995150),(42,1089958528649273423),(51,1950076232918024206),(52,15772459182),(53,1058464123825021063),(56,174),(59,968370137890807943),(62,279803768244540444497489870862),(66,71032804577037606257279111),(67,8892344067807264506016),(68,1072180897788982561040507330582),(69,34155733468823776454246414),(71,106114214789273),(73,129207180583113),(82,68623707732133345900019043124610875426),(83,282270278373169389826809610246),(85,8929021331485590028314),(86,249),(89,129206509035667),(93,871584749544235018415329902624),(94,9150670557827942711496),(95,963870386419859479),(96,114363102060679),(101,1026926278761218081),(103,117570471175457090184601610),(105,36574286124865179208646681),(109,1917106),(111,5030631862445675805811126671048840),(114,702645114417717281),(116,113643639274792352479641625),(118,824252750724522122),(121,1058470170803470504),(125,1917043),(128,15705350324),(130,215419400557778545337688121373),(131,68916298818366239090589844),(142,846820506821127387566534443087),(144,9150666050926625734753),(147,968370137823649937),(150,86871888846983),(151,1139543212648169648),(154,1085473075191349264),(155,13892837519),(156,8412526041763293757582),(158,12684796050),(159,8634112172072002486443),(165,8744783628215493673102),(167,16242180192),(168,1117025214511497389),(170,6457081089160232714298),(201,1013406134097363089),(204,1085492869622636697),(205,106114483200145),(206,1026944424528289937),(208,123708548259985),(210,1013416031379906705),(212,7600743172038122463310),(214,80273610948643),(216,1121528812326477993),(218,100067303481398),(219,94018043199622),(220,869294795654430866),(221,9298240006262598221958),(222,1000285777286429109445917474850),(223,92918531571846),(224,8486371564852415193233),(228,1916995),(231,11342766215),(235,1008911880117420065),(236,1058442681200550027),(237,16912678936),(238,824254950284402785),(241,32071215818126529335816958526319894542),(242,8855365002463449587776),(243,47688082829924539403196348378600677402),(244,1445722007349682208),(245,8486322025257252274310),(248,128104850071694),(250,702645109116059681),(256,74962403921718345767469234),(257,128654404575370),(258,9297870661063897899023),(259,7870367244415686452791706793541649),(263,41210611520316187947307356373102362654),(264,1117025763528982617),(265,626471413208890021335142990008),(266,130302598029450),(268,122114716163302961300955206),(269,1008911879848280097),(272,1058472919918043271),(274,19647258430245742634549270),(275,1139543212648333488),(276,8264852999535111446559),(280,16174686381),(283,16912613392),(287,869290946961055897),(288,26297162157928485549760526),(289,8892141388778314014750),(290,1139543212178415823),(292,16241639454),(296,71032878224385271357874344),(297,15975173134247602159645),(298,100067639189650),(299,623996740321910729909820686488),(300,9150512907648506642489),(301,1080917242319331386),(302,1116998272918437945),(303,299615645461932312132623532057),(304,16912924726),(305,34156139369260888915304480),(307,1085473625216540847),(308,1585329197751205905),(309,136355885252787),(311,7969808679346279465096),(312,139104060121269),(314,1135033563759697991),(315,129206710821018),(317,36574175471427282517827601),(319,11437526291493953937430),(321,127243907148985244444270679),(328,5030631862445970836599073125040158),(329,11806461178465904492561),(330,299615645461932311582196629529),(331,16643981427),(332,1008911880251703329),(333,1860035030454779974),(335,16912711708),(336,279805582297415733729571758112),(338,950353539753918598),(339,87421711753358),(347,1058470171138973835),(350,309519768837001462063827255318),(351,7084252354570109820987),(355,138548934615101),(358,1020135437826175645975857856537),(362,1139516271526052012),(365,9335169459979681013789),(369,74961665921321318558793817),(380,122408203798455938494070850),(381,12953460881),(383,1085492869622661273),(384,9150598488137598763160),(385,136355616964813),(386,1008905284121591904),(390,133598783742041),(393,1040445877025063113),(394,1080987069696835665),(396,1040449725315760270),(398,139104462192736),(400,12618036865563303231567),(401,1031429878388588577),(403,98966516703378),(405,7416487435122425118868),(406,8265010639266368323617),(407,125359426314385),(409,4317051569790614134802),(410,62871263855890825760309384),(411,1139534413736353945),(412,34155991687204313848086545),(415,1486246156249423882),(416,1035951623716331725),(417,1139539913509298381),(418,1982621),(421,1058471271925932206),(423,1053955573241077907),(424,12618536770069407916057),(425,54408008319310170467590161),(426,1139536065151049873),(427,1008911879848984609),(428,14094540954),(429,58034896418080613427060769),(431,864778550032515136),(432,435806883542358030672054009992),(433,9335151511563211907253),(434,1917053),(437,12322861933837510909966),(450,8597218666330316988586),(451,151046518514938761147261861910),(453,8412728721340859162777),(454,1085492868750647503),(455,1026937277300465809),(456,1026944424327389391),(457,12987016787981637378080),(460,1058469621383159953),(462,1026944424327389329),(463,1085492868750647441),(465,8634085138375918829601),(468,16107626608),(470,1080987069898670224),(471,1585329197751590944),(472,139101174341792),(474,1271282688770091462077457424766480533688680471),(475,1522279351851835410),(477,138551350526011),(478,10671497359),(482,103367622153040725921095702),(484,9150593946049359388705),(485,8855473096552094556231),(486,1026934528051200142),(488,8265006121922442043416),(489,1139543212648317083),(492,63474287563835883835883534),(496,16913006656),(499,896316391606640786),(502,63472184558449734371762190),(505,11806208973589243494429),(510,8264843959344669401113),(511,1026940026482163865),(512,125359426838743),(515,1982669),(516,1026944424662892697),(517,255044967754003262176997064721),(520,15302598865),(521,1058471271321952460),(522,47153494062834282639663137),(532,534854175943384603354314457224),(533,129207046324394),(536,8892118861434395500689),(539,8929282591396838916123),(540,10671480967),(542,3579028655864109285398),(544,12618117929805699014681),(547,702645114417979425),(549,1058456974784544867),(550,511841506800300719987525046715560516452374),(551,8486466157489234174016),(552,1859799),(555,12987052816778589241376),(556,8892199939422901493913),(558,15054083459546891345990),(565,13208332681419566997542),(567,65289410679054060817121415),(568,70427603770432002836521102),(573,869290946692620441),(574,1753174),(575,9335137998015349399721),(578,76473708765689471985008814),(580,864778000343892001),(582,1117020816129196200),(583,138554706690072),(588,15100985398),(592,12322934001327489499206),(595,9150670557278186627245),(596,139103993348301),(601,76171219020309195453202601),(607,6715128301021855014966),(609,1117015867252219962),(616,7626953570371634206016490371997718),(620,98967590600762),(622,12214755382),(625,103375628089502813068115986),(626,1139543209292456105),(627,15237960912789815353375),(631,1982689),(645,849285203524070375709834149968),(647,11806461178467179749408),(651,1008893188151312417),(654,2064618),(656,810742502202146832),(659,1837536825339363386),(664,16107069552),(666,14351864145614343323654),(667,8486466158039661658246),(668,14315123789751604543522),(670,14942159955973048975366),(672,123617129618052973334986786),(673,3449143),(675,9150404801458388541468),(677,3547417),(679,3547421),(680,3383583),(684,16926990787607296603275286),(685,3547423),(686,87421443252359),(688,963869287847886934),(690,788217906391629963),(695,1589801458478759958),(698,3547447),(699,13872496542762075086873),(700,80273610948675),(704,188030850195478),(706,3547457),(708,11812520078),(709,36574286156395326617550880),(710,15052993570294320398402),(711,711649014735487006),(715,24181431311140196295327758),(718,1035908187906162790),(720,3383639),(721,188572754444320),(728,4169450606599229530144),(729,87971601817742),(731,1080944184179867760),(734,4169432588351221137440),(735,3449191),(736,3481959),(737,1657421977235554384),(738,299615645461932312131952443417),(739,702641815480746012),(742,299615645461932311582263738393),(743,34155069304946488477171729),(745,711654512695975969),(746,869298093920878737),(748,4464634536726706454560),(749,11811479567),(752,1116972981198831736),(754,864778000343957537),(756,3383631),(758,16174817457),(760,129206509445135),(767,26296202859679909463449626),(784,1035927981263011974),(786,15435980902),(794,123616539322239865447612450),(795,47153494035810483368894497),(800,927828395126538267),(801,11812397191),(811,596758433233301074223644999712),(818,8633796889857422925958),(828,132506520658095),(829,80273879416966),(833,80273610948666),(835,864771402066083904),(836,1035926881885814886),(837,927840490828922958),(838,7121294489000137203854),(840,67706967152371988312326240),(841,125903880405126),(845,8634085138376321482785),(847,8855328947281171587153),(853,138550546104488),(856,16913317990),(858,1139544312226742453),(861,1103488024195801248),(862,7969862735736417230984),(863,9335115456924582584480),(867,869290946491195534),(873,1292599620019085344),(886,1008923972396064826),(889,752189109372567687),(891,932341339932188702),(917,106394622792065170033344529),(927,1116998270905163831),(928,8634085111984552419361),(933,1026919682631098536),(943,133594555342871),(945,1053941280395296874),(951,2941271),(958,1982698),(960,15705358438),(967,1008911880251637793),(969,3383655),(970,2629919),(971,12618009843414642122777),(972,9150621011627119288416),(973,9150666047626010296409),(974,1589806406348177440),(975,3449209),(977,1008893737302753358),(978,29319698112917294823981078),(981,13872496542763753201752),(982,2892063),(983,3088695),(984,29319698004843549425926166),(985,36573843430029008950460454),(986,36573843362462369485094944),(987,8855148803293056737310),(988,720663362091032723),(989,932356185352691847),(990,932333094467477639),(991,12987016787981636935697),(992,8855364996965891448886),(993,11437526296992653131814),(997,1139543212648366288),(998,1139543212648317130),(1000,968380033428299918),(1001,932341340871843994),(1002,9150404794861318774800),(1003,932341340871843987),(1004,16913121358),(1005,3514721),(1006,2892097),(1008,3481935),(1009,9298167937122211668057),(1010,1053965472469295193),(1011,123155839418464),(1012,12282290311),(1013,1008886590141939808),(1014,716158662817660986),(1015,129758144053387),(1017,3383607),(1020,3449175),(1021,2810143),(1022,26599578080260235488083990),(1023,3088727),(1024,113643491678320666228826199),(1025,12359863512773765292057),(1026,869290946961080477),(1027,1139516820342284448),(1028,16913399920),(1029,16980410568),(1030,9150593984536427307062),(1031,2892119),(1032,9150593972441799458873),(1033,1139543209829310624),(1034,1585333595798167584),(1037,1085473625686343855),(1038,118208238706835),(1039,9150301218122102784120),(1040,1085495067505189009),(1041,15237537589268316872726),(1043,26599578080260235488075790),(1044,125359426699421),(1047,819754099772031030),(1048,9150670557827942449320),(1050,1035914786183626779),(1051,702640713217089569),(1052,3481969),(1053,869296444452053046),(1056,87971601760334),(1057,65289669010057027776749704),(1058,1135011022362738844),(1060,9731956871),(1061,1040428282691068039),(1062,9664618512),(1063,13872496542762679066649),(1064,113643491624268673533354039),(1067,106113543676046),(1068,1085495067505336495),(1070,4464580488031405129753),(1071,959354691829022856),(1073,1116976274834137143),(1074,9298244486775031799964),(1075,11437373169657520111647),(1076,1085463728806281351),(1077,1139543212648317135),(1078,16242229475),(1079,74961665682618988334882871),(1080,129206509420686),(1081,72846488503903778604712080),(1082,15705047104),(1083,13872496541113814548536),(1084,1139543212648317098),(1086,15704653840),(1087,810742502202245148),(1090,19647258430258388293386262),(1092,9335079440223466766478),(1094,788221204657979531),(1095,1053938531213467790),(1096,12885844032),(1097,788217356233130129),(1098,1917153),(1099,87421510402063),(1100,299615645461932316530066063377),(1101,125359426773199),(1103,7637740263871517638790),(1105,2040042),(1106,936862535503962271),(1107,87421241942158),(1108,8412584594056007590023),(1109,1292586425275514912),(1111,15302664392),(1112,15704752156),(1113,15705309217),(1114,932356186829086879),(1115,702614872076328991),(1116,106115020226720),(1117,123709555318944),(1118,129206576603334),(1119,1585320400987095065),(1121,1085497268139204777),(1123,29319698144468883111936022),(1125,29319698112917294823981070),(1126,10551803340134145040406),(1127,711654513233231905),(1128,554655172496268449266531500182),(1129,129207784300683),(1130,29319698112943136233275424),(1131,1396214294534086678),(1132,15705161806),(1133,26599578080272879938953242),(1135,9334921792243121758353),(1137,100949475365906288218857546),(1138,8486466158589753508040),(1139,4169450606599229603920),(1140,1085481872358973600),(1141,1085496717913743495),(1142,113648177709826064551198776),(1143,1139535513248047272),(1145,10551929453568162258970),(1146,13208413754460270772294),(1148,3579064714900986707990),(1151,3579060207452397232153),(1153,87421443268750),(1154,98417029406867),(1155,132506990485703),(1156,132506990485680),(1157,1932097572362125344),(1159,869298093920854161),(1160,1917159),(1162,176478126538784),(1163,932356186829086859),(1166,1917143),(1167,788217356300263559),(1168,71032878224384719387189382),(1169,111229846392185101606518864),(1171,132506990518448),(1172,1139516820207952017),(1175,9335169527061300125869),(1176,76473708761182573084483798),(1177,896312544523829383),(1178,123616834470152191827386402),(1179,10551929453568162258958),(1181,1085463728604979342),(1183,29319698112943136232964110),(1184,869291496448458905),(1185,106114214731921),(1186,1139516820744831129),(1187,106115020071065),(1188,932341891634348177),(1189,109413622153383),(1191,16644915320),(1192,1008893188419747873),(1193,869295894964723857),(1194,1013428676904624273),(1195,1085481323207401670),(1196,1008889889078911009),(1197,11806208973588706598929),(1198,968361341193633816),(1200,15704768542),(1201,87971601719435),(1204,61056435924611024069853206),(1206,1008923974476701785),(1207,75264044855604722401665196),(1208,1080950782457413659),(1209,16913268832),(1211,827016490278240978391219650574),(1214,8412526042313250930856),(1216,788217906391597191),(1217,788217906391621767),(1218,87971601784979),(1219,810742502202261534),(1220,972895730300797075),(1221,1008911880251736097),(1223,869290946692645017),(1224,65289410570967669760229511),(1226,1139539913509036205),(1227,15704965174),(1228,1013397337601654926),(1229,8855364983771751915550),(1230,36574175471427282584936465),(1231,1139543212648366256),(1232,69520060742900351029821599),(1233,788217355763310608),(1236,2064626),(1237,792729753027223687),(1238,96768768532615),(1239,1139544862318485692),(1241,129206576603278),(1242,16912728094),(1243,1116976276444995642),(1245,1117015863091470423),(1246,1058471270650429582),(1247,15705309280),(1248,91819892498566),(1249,1117015867252736089),(1250,8634085150470546735193),(1251,1139516820946280621),(1252,127004197142558),(1253,7121262966551994310710),(1254,16174686353),(1257,15906463915),(1259,96768768458791),(1261,9298194954321929101383),(1263,7084252339176946802713),(1264,9298276032309361516649),(1266,76471679385112646035685406),(1267,626455997006279912467534585884),(1268,9335137998015013699756),(1270,129206509445262),(1271,9150639029324163661929),(1272,1445717609303105568),(1273,68915413320603656676008073),(1274,5030631862445970944682165109637176),(1275,124806650757288),(1276,711652310518341665),(1277,123615100178952994481725446),(1278,1085495068646301872),(1279,8486430102296889712670),(1280,11437499272096421175318),(1281,711654513232846881),(1283,1085463728873529489),(1284,12322888959833724805134),(1285,10551893412126692392977),(1287,1116976276981882938),(1288,788217906391629969),(1289,87421443293329),(1291,129206576603207),(1292,73753441172555982942978195),(1293,1058474019497042121),(1295,54408008319310178454085665),(1296,1085491219214500000),(1300,8855139800492855271457),(1304,16108044400),(1306,138555109081147),(1307,16913465464),(1308,98967590600819),(1311,963853889651286074),(1314,711654509541597217),(1315,10201489432),(1317,15704719384),(1319,1117010365533331514),(1321,8855148809893817745441),(1322,8412728721890614706329),(1324,12323366350190788861966),(1325,100949475365900790123339790),(1330,13825368142)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2395708,get4 s2395708 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2395708 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19cc046c1190155 0x1bec018801900aa 0x23202ac3450c9e 0x193c37d80310032) (w 0x10dc055408d868a 0x1cdc04686730102 0x1df401886fb00aa 0x132200cc0190d8a)) (q (w 0x6418e403188e2 0x68c52a40199352 0x23627e801880ab 0x28621184fd091d) (w 0x62055c5230119 0x284430a410389f6 0x46e27980188217 0x27e41e881230215))) (q (q (w 0x188c0ad82d912b2 0x182c03087388217 0x182c395875a8267 0xc2c1c088c683bf) (w 0x21e1cb808683f3 0x620ffc4e906c5 0x18452d42ab89ae 0xb6609585648567)) (q (w 0x122419183550775 0x32a16ec98b0bca 0x42c30d40cb8646 0xb7616e86e68637) (w 0xc762f781670bd5 0xc740be816b0c21 0xc764f7877a82fb 0x62191c4ff0031)))) (q (q (q (w 0x136c00c435d89d2 0xe961e0801886c7 0x21b21d9c4cb0a0d 0x1d7c00c43c18996) (w 0xf5e50c801887a3 0x26a2207c4cb125d 0x132c0a744178996 0x10b62658484829f)) (q (w 0x842124c4cb0491 0x80400c42118996 0x10d626584ee8403 0xd12203c4cb080d) (w 0xc3400c43458996 0x5e00b8018861b 0x6221bc6b50031 0x47c0eb401983fe))) (q (q (w 0x7fe0e184b2823f 0x111600180751241 0x19ba229c37f11a9 0x3ea22ac64b02c6) (w 0xd542fa44698826 0x11c621186d488db 0x18e4168890f0d59 0x5fc0ba86cd0bea)) (q (w 0x11d630b84710302 0x254c17482cb1395 0x1ab2240c9291076 0xd419b882f100e) (w 0x12042fa81790daa 0x1b5201ac47502b6 0x5ec0bb833788da 0x57c19b446d8db2))))) (q (q (q (q (w 0x196a19bc6d902c6 0x11b43668337006a 0x10bc31c403588ea 0xd61308035066f) (w 0x1ab2236c26d0551 0x9740164475836a 0x2422240c6fd0dde 0x72c40584af0462)) (q (w 0x1c5416d86508463 0x1216503807085b7 0x1bba1e4c3c90e29 0x121e373863b02f6) (w 0x1e3a245c23b044d 0x58c323432d865a 0xcd2247c7510cd6 0x92c1cf83070066))) (q (q (w 0x16c24ac427066b 0x12b4493449d8012 0x127411444ab8496 0x8c44a884ab091e) (w 0x280a24ec42f1316 0x16c24e8667092a 0x2544118848f0956 0x1256004842f1316)) (q (w 0x1276454802b0221 0x12b614e82a30015 0xb9408882cb13e5 0xf5424e858f095a) (w 0xcc0204111879e 0x4441cf8307066a 0x123c24a86671406 0x56c4a884ab0496)))) (q (q (q (w 0xbb2019c98b0462 0x58c2e34041895a 0x741b041118fd6 0x444015833510be) (w 0xcc114804100b6 0x123c12584ab0462 0x12540ad898b12a2 0xce2ea8070803b)) (q (w 0x1063f5816d001d 0x180a00ec42f0039 0x123c0b682d10066 0x4460ad87510cd6) (w 0xff2172c98f130d 0x277c38343358302 0x199a18dc31b066a 0x148c31d43359406))) (q (q (w 0x108c0a7842f02ea 0x5c43224175948e 0xd8622386010c46 0xf3e151829d0609) (w 0x5e6290817910fd 0xba416782cb011e 0x75c0a7817502b6 0xa741d88178859f)) (q (w 0x75c0a782cf0546 0x75e211817502b6 0x201c4c782cb0609 0x58c35c82cf8baa) (w 0x279c03842e982b6 0x2792174c15b05d2 0x1c42ea8807131e 0x108c4c582e9060b)))))) (q (q (q (q (q (w 0x75e0eb817502b6 0xdfc05283c70641 0x2b440640a58b42 0x16ac406829a85d3) (w 0xbdc1db83af0236 0xfc2c8859f067e 0x19f4250836d0022 0x23401d80350d9e)) (q (w 0x461bf843b0922 0x17a42d582e90725 0x10ec04680350022 0x17d411e86ac8023) (w 0xed41bd8381025e 0x1b6c130811b101a 0x10ec00886df0206 0x1b2c01a86cf0cfa))) (q (q (w 0x46046803b01a2 0x12fc00884990da9 0x4e2008c08d0076 0xd6c3f5403f83e2) (w 0x280203ac07500f6 0x1ee36a86ef019a 0x55214dc6370d0d 0x1a0a0aac18d130a)) (q (w 0x1c5a174c1290256 0x1d9215fc2c7057e 0x71c35542f78cf2 0xc8621181cd0396) (w 0x26144b1855d0d25 0x56c50f811102f2 0x1d440e581c7039a 0x117c230853305a2)))) (q (q (q (w 0x238c17b41118642 0xd1c034833b0e5e 0x16ac2f4810101e6 0x1a241718561087e) (w 0x734081811b011a 0x1d440e581c708b6 0x7340888a390642 0x73416a81cb038e)) (q (w 0x117c23085330396 0x3ce0f4850e80d3 0x1a435541018a5a 0x1a60e581c7039a) (w 0xd52088c19300e1 0x1ffc289417980d2 0x71e22482988327 0x1b9a0e5c7e30f19))) (q (q (w 0x163a0e6c2bf058e 0x5a430c40418082 0x1a40ce41e98cba 0x1a411f897c833b) (w 0x7fc25288c2857f 0xc1a0fbc1f7048e 0x1a41ff41ff80d2 0xb8e034880a85ab)) (q (w 0xe4217bc0691111 0x1a4204430780d2 0x36034800c8643 0x1a005c0690015) (w 0x1a4208400780d2 0xd5603483cc867f 0x226a1adc0690739 0x1a41c6436d80d2))))) (q (q (q (q (w 0xe46034897c871b 0x1d2a1c5c0690715 0x1a4457439d80d2 0xf560348828879b) (w 0x4e21cfc069073d 0x1a44b7413980d2 0x666034819887fb 0xe3a083c069020d)) (q (w 0x1a4122438f80d2 0x52e034814a848b 0x26f21ffc0691151 0x1a417f440980d2) (w 0xd2e034834a85ff 0x104a042c0690109 0x1a4197441180d2 0x89e0348226865f))) (q (q (w 0x122a02ac06900a9 0x1a4200441380d2 0x116e03484688803 0x9fa01fc069007d) (w 0x251c15f4069819a 0x89a13fc23b08f6 0x117e14582df0446 0x118637485230205)) (q (w 0xe6c1cb823b06ad 0x15e43de80c1135a 0x2040ad87d702ae 0xfd4463871c86af) (w 0x30430e837b072e 0x55c2bc80c70f7a 0xd5c04082ef0fae 0x8ec16f87008183)))) (q (q (q (w 0xdec23b84c90446 0x16ac2eb84430a26 0xf6c2d385a10b0a 0x11a617982ef07de) (w 0x1c0422085a10599 0x63c1cb81950c3a 0xd5c06084690e3a 0xbbc222811b0e4e)) (q (w 0x1022060c46104f2 0x9040a2805d0226 0x90606c82f305de 0x26cc29b80850719) (w 0x8ec04342cd868e 0x5ac0b687010e3a 0x56c16680730bf6 0x16042d3855b0482))) (q (q (w 0x1184060866101b2 0x20842fd40878e36 0x119c030837b08ee 0x1f842e0836f06d2) (w 0xbbc06c85810b4a 0x1c7c38d82f505e2 0x147c39440c188c2 0x1f2c120c6e902d7)) (q (w 0x119c1bd82cd88ee 0x16943f085c106d2 0xbc4177858106af 0x11a6230871f05ea) (w 0xbd417882ef06ad 0xfbc08d872686af 0x119a245c9990e3a 0xdbc2ca85bf059a))))))) (q (q (q (q (q (q (w 0xbd4178848b00ba 0xbbc179835707b6 0x9064cf8240859b 0x60c31f81990e39) (w 0x1c042fd82df02ee 0x904111823b047a 0x16142df846708ee 0xdec1b485990b2a)) (q (w 0x31c066861d059a 0x1c64060866108d2 0xbc4177871b010e 0x21e230871f05ea) (w 0x21a120c0ad0e4d 0x21e3748523011a 0x1aca166c5230dd1 0x13dc4724087810e))) (q (q (w 0x132400f89d30906 0x6c60d8823b098e 0x65c4328a1b0919 0x8ec09784c905da) (w 0x2b4393828b0e02 0x1c64043828508c2 0xe44165816a85e3 0x914432416b8476)) (q (w 0x206c176819702d6 0x129c14587010476 0x21c14284610e4e 0x1c6417880ad0dd2) (w 0x87c4a5887082d7 0xe4416481a70102 0x1c6a00fc01f03f6 0x62427b866111fe)))) (q (q (q (w 0xe5c38e801f10ca 0x1874177837b0736 0x6c411d82ed1036 0xa24393870100a6) (w 0x9e40b5861d051e 0x1c64043828508c2 0x14e1458240803f 0x187406084590cc1)) (q (w 0x148c393828f011a 0x7c0298701015a 0x1acc3748087050a 0x108c38e401f8392) (w 0xbcc17783db07de 0x27b417140538e36 0x23d43b78052810f 0x2b428f87270e52))) (q (q (w 0x7c39182f505de 0xb34046871f0dd2 0xc8c367401f88c2 0x162a00fc2cd003e) (w 0x53a029c2a1099a 0x2b423184b70242 0x14a060c4170846 0x16ca029c37f08f2)) (q (w 0x60c24382491346 0x844029815b02de 0xa5c29186e7029e 0x14211847d015a) (w 0x105c282804714ca 0xe7c26340538182 0x148c02986f88183 0x15ba029c625009a))))) (q (q (q (q (w 0x5a42ec843f099e 0x291a090c28f0192 0x49c0b5c625052a 0x8b410f85f703c2) (w 0x224412e82df0446 0x148c4f8850509ba 0x1ac53280ad052e 0x1f440b5412781f6)) (q (w 0x2b414b81270a02 0x1ac532850509ba 0x108c377412781f6 0x105c291812702d7) (w 0xf4a093c15702b6 0x1c409386f908a2 0x148c07d889705d2 0x20c2093c05d082e))) (q (q (w 0x17dc11e899f03e2 0x1f341a38a6500c2 0x148c251850108a2 0x3ec056805d082e) (w 0xcfc19283e88313 0x7bc1df809705c6 0x8d44d5821f0d06 0xd144ca805b0a46)) (q (w 0x3ec20b8451080e 0x87c4a583e8834f 0x16f430c822305aa 0x10640eb814f052a) (w 0x1842fb81a7086a 0x17424b834714ca 0x141426e8407068a 0x189423c841708a2)))) (q (q (q (w 0x2b414b80fb0a02 0x49c32e81890a62 0x16c40a741a78a46 0xd1c17b41b183ae) (w 0x299421181b08393 0x11e40d3849f0392 0x17420b85010c4a 0x3ec1a280ad052e)) (q (w 0x49c32e81890a62 0x482093c0710a46 0x291c0a7812187f6 0x62621184dd0cba) (w 0x1a0c07880ef01c2 0x105c29180ad052e 0xa5a077c12701c3 0x3d407580ad0312))) (q (q (w 0x148c09380ef01ee 0x7f421540ef882e 0x3ec077834d00e2 0x3c6106839c81df) (w 0x29a07bc1c304a1 0x24dc1408867007a 0x7c2ad857511e6 0x17e40b2865e814f)) (q (w 0x9a2093c17d0c36 0x1d720b2c1830f3a 0x604329817d884a 0x200c1b7418982e6) (w 0x1074081833b13b6 0x3e405980b70e76 0x147402281530f1a 0x48c02e80ad082e)))))) (q (q (q (q (q (w 0x1d3407e827910ae 0x19dc0b4817c816f 0x62438b815b016e 0x95c11c86c8816f) (w 0x183407e8279015a 0x1c5c05b865302e2 0x23205bc15b0312 0x2de05b80f9882e)) (q (w 0x5560aa898305d1 0x6bc0d9846b0d29 0x62628184dc82fb 0x1d5a0d3c3f10885) (w 0x16ac3c28423102a 0x23cc2a88809015a 0x19c4089808d0e8e 0x14c41d486df0252))) (q (q (w 0x1d5c1978606835f 0x19c4529816302be 0x4a40d781b18c9a 0x10bc4044125824a) (w 0x6c436988cc835f 0x1be43ab81af0c9a 0x1d1c33880d90f0a 0x108c40441af811a)) (q (w 0x18aa0d7c1af0363 0x25dc3cb805d1206 0x28c413b81030796 0x4941d2841d0676) (w 0x16842f4808d0e8e 0x1e143a388150b56 0x1b7c0468757035e 0x28a43ab41258236)))) (q (q (q (w 0x2614404842f0846 0x4920d7c15b035e 0x46c13c81af0362 0x14c4092c3230dbe) (w 0x6c60c38a10835f 0x6ce2878795126d 0xbe20e1c22f01ed 0x7c00041d7803e)) (q (w 0x78600f853c8003 0x14d20f7c01f0b19 0x7c02841f1803e 0x7ee00f89fa80a3) (w 0xed2067c01f019d 0x7c009420d803e 0x79e00f81e68027 0x8a200fc01f0149))) (q (q (w 0x6e2052c3350282 0x11ec15f41b9808e 0x8d602382568453 0xc64001804b03d5) (w 0xd5402680790692 0xd52025c0790692 0x14dc48b8473111a 0xd2400180790096)) (q (w 0x8340fc400380e2 0x57c21986528097 0x1e633b832f0c1a 0x18340af84250ca5) (w 0x1e40ff81a10cee 0x11c05b86e480f3 0x1e431881670e2e 0x2b40e540798cee))))) (q (q (q (q (w 0x1bfc291804b0876 0x12e3a683810d52 0x13420afc36d0891 0x255c47241678516) (w 0x9060c782fe8343 0x187a036c06d1275 0x17f2128c739051e 0x227a12bc06f0102)) (q (w 0x91c4a042698de6 0x20144c785208513 0xa8c29042a1928e 0x37444942bf853a) (w 0x5bc32e42c980e2 0x5bc38b42cd8dce 0xdfc1f642ef8cee 0xbce1f788aa85e3))) (q (q (w 0xbd631583cb0881 0x18620fec1fd0fdd 0x34e37e8a0f01a6 0xbde075802b04dd) (w 0x105a17cc8b70cb9 0x1c20bac08d02ea 0x5c432943199346 0xf320b8c51b0c1a)) (q (w 0xe44038432592aa 0x27a423f83c0866b 0xd3622a87548693 0xd5620280eb1321) (w 0x2e003800b0081 0x1c4403898f1471 0x56c0ba8945011a 0x56c0ab404181f2)))) (q (q (q (w 0x25207ac0f50872 0x210a04ac0591092 0x15c0ff8007062e 0x1414154400780b2) (w 0x43c04e84f703e6 0x1040ad802b05ee 0x11243c7405781d6 0x3d4020815b00ae)) (q (w 0x3d4020815b038e 0x1040ad81c680af 0x4ec1aa405981ea 0x30c003409d87aa) (w 0xac17b810f0212 0x164075809d0f1e 0x3d4020815b00ae 0x1c224898a800f))) (q (q (w 0x1e07a804102b6 0x25202bc2cd0ddd 0xb544c5878f0056 0x3d4020815b0806) (w 0x6740934007800e 0x1c14c80598bca 0x1222003c0f50082 0x3d4020878f07aa)) (q (w 0x179204ac0070662 0x2540158299033a 0x162015c0f50082 0xc9a02cc0f50082) (w 0x100c1378109084a 0x140ad805901d6 0x26ac03840058056 0x141427b82a903e6)))))))) (q (q (q (q (q (q (q (w 0x56c075810f05ee 0x143c782990056 0x1c19f804101ea 0x1e177875c800b) (w 0x107c046835b02e1 0x1004050815b0892 0x54c07384250846 0x2574509402b82b6)) (q (w 0x5dc0b9800f0142 0x4ac091835f0b8e 0x207400280410056 0x1d4038400582b6) (w 0x18ec0b0865c801f 0xd1429184868057 0x160028041011a 0xd14291802b1121))) (q (q (w 0x104002808d0057 0x10648281b8800b 0x1d8a02cc0db02b6 0x18a40cd89471286) (w 0xd340b681690c0a 0x16621d80590cde 0x192c4c280450cc9 0x1a6c1d1874102f6)) (q (w 0x56c21d80590e1e 0x36c4c281b880b3 0x46c3bf4075831a 0x1eac3bd409587de) (w 0x46c1bb877f071a 0x276184830b0e66 0x1e7c04e81030ee1 0xf1c1e1805d0b5a)))) (q (q (q (w 0xf4000859b076e 0xf7c49b80150d32 0x156c47980a901f6 0x16ac2d083dd0b6a) (w 0x1b7406c8059087e 0x1d1403a866f008e 0x1d1407d8095123a 0x13dc4e24001923a)) (q (w 0x18a41fd877f0876 0x235c10040158002 0xb42da84df0aea 0x216418e403d887e) (w 0x69c289837b08ee 0x15cc3f987db0bae 0x2343a280cd04fa 0x1dfc147801500b2))) (q (q (w 0x1b7400086291146 0x36c12680fb008e 0x603880fb0206 0xa3c06d824d0f61) (w 0x208c2d5401587f6 0x922016c8bf005a 0x1d60a784dd0242 0x231a04ac37b0cad)) (q (w 0x10bc322409d841a 0x177c04485d68143 0x2a62d187968113 0x1a422084650ea5) (w 0x150c3fc81030a26 0x1102061c28f0f3e 0x59c1ee40e78ff6 0x3ae3cf85430ff2))))) (q (q (q (q (w 0x70a000c0010ea9 0x42603880f5808e 0x8fc005c00d0015 0x56c4c7832d12a2) (w 0xf427385aa801b 0xd7416989ae807b 0x48611e80c0821f 0x4606c80110da1)) (q (w 0x49e1d788150e71 0x23643c0840b10f9 0xe041798a0a8257 0x59e1fb81ee8277) (w 0x3640b8c08d08f9 0x1ce422f86d082e7 0xae40de41758e06 0x7c40f082070526))) (q (q (w 0x66e14585fe82f7 0x7c42da806500cd 0x45c08a83af019e 0xcf41fc816680cf) (w 0x33c03185971196 0x24d429c8067087a 0xb7c16182c10456 0x36407540638a1e)) (q (w 0xfbc40a85ad09ba 0x1912033c50108fa 0x36408282bd0fce 0x2044127850108fa) (w 0xa5c03386ef0daa 0x40c44881030a06 0x1bf42118a3480cf 0x40c21a8066819f)))) (q (q (q (w 0xf341b6831280cf 0x147c00340eb868e 0x4164c58007885e 0x40c03381410055) (w 0x1bf440a86ee8057 0x2054093878480cf 0x35606a8148822f 0x3641f7803d1029)) (q (w 0x1841c0893e807b 0x1b428285f70986 0x1bbc365804303ba 0xcec29186eb0dfa) (w 0xf04251842d092e 0xdaa021c0fb0056 0x89c11e85f700c2 0x1bbc22f857b0bd2))) (q (q (w 0x10b402186eb0dfa 0xf0425184970676 0x10e07d85230056 0x10c01583c110d5) (w 0x14c038404381f6 0x1b2c12e806280a7 0xd1431d89f100a6 0x1bc414b86eb06fe)) (q (w 0xac02186f90d02 0x1b6116816480c7 0x109c0a580730bee 0xd1c24b804d04ba) (w 0xf0437c80630696 0x53c291802b0086 0x224421a841701f6 0x18e21180a08087)))))) (q (q (q (q (q (w 0x231a050c0430645 0xfbc1bf808b0286 0x245422f803c8117 0x11f437e816b07de) (w 0x10bc31d41278d96 0x5ac42885df0026 0x97409386f908f2 0x23423e80a10d96)) (q (w 0xac37e86ff0dea 0xc2c04541278086 0x50441a86410c9a 0x52e0b988848287) (w 0x52a0b2c5470c72 0x10bc3c682610516 0xac415780a102ca 0x49e02181270232))) (q (q (w 0x2f20a5c3890671 0x17c0bd40bd8652 0x128c05e87ca80bf 0x59611e8226817b) (w 0x892044c0890a25 0x79c3284167870e 0x108c217881102d7 0x23423e80d902ce)) (q (w 0x1dac0218127028e 0x28437186fd0d4a 0x486090807082f7 0x128c213817b0266) (w 0x11c2099c367129e 0x117c00886db078a 0x11f42aa87f906ce 0x10c2a8857b011a)))) (q (q (q (w 0x3641e2417b8056 0x108c3c08997137e 0x1fe4046847d02f6 0x5ee021802b0aaa) (w 0x10c0cec01102e1 0x5cc4cb41a786ce 0x5ec0a281a7037b 0x28409380430266)) (q (w 0x91405e88bc8267 0x5ee4a78739017b 0x66a05ec0bd02e9 0x2f406d8997049a) (w 0x10c0bd808d08fa 0x9144d940bd8056 0x5d6046847d0022 0x5140a3805d037a))) (q (q (w 0x4cc05e857b0aa2 0x2f605081270086 0x1f540bc81170eb5 0x1b8c0b382b30e7e) (w 0xac3bb86fd0f0a 0x1f841b380bd0142 0x5142a885ab0aae 0xe4c3b94133824e)) (q (w 0x59a0bcc3ef078a 0x108c37786d51022 0x1fe42d5813302f2 0x440a285550aa2) (w 0xac1b3808d08fa 0x2f402180a1024e 0x1dac217816a8267 0x23cc211875b0d4a))))) (q (q (q (q (w 0x1bf4371808d08fa 0x964008816682d7 0x5e602186d10dd6 0x143c16f82651269) (w 0x97437c852711da 0x1e7c37886810d96 0x5ee2a8857b0aaa 0x16ac21188150da9)) (q (w 0x59a0cdc1450aa2 0x5140bd819b0516 0x5ee24880430056 0x14dc2fa8085071d) (w 0x51c02e805f1366 0x20542da85850ab6 0x1b5c33e84230daa 0x35c06c80d10d96))) (q (q (w 0x11f40bc834702f6 0xac099816b011a 0x50402180a1024e 0x17fc23e405f817a) (w 0x265c046824d0516 0x59a05ec94f01b6 0x1e34372828b02e6 0x28405e805f0dfe)) (q (w 0x23202fc043024e 0x4042ec40bd8086 0x1bf437784c301a3 0x7ec2cf40d788fa) (w 0x219c13a81d509c6 0x1742d387f30812 0x6cc08a80130af6 0x10940e6863b0a1e)))) (q (q (q (w 0x11f406c80d706ca 0x17c2948113017a 0x1bd437e86810086 0x28412e86cb0056) (w 0x23b40cc89b68027 0x74c3cf87f9089a 0x15540e682c50a5a 0x23cc2ff82250ab2)) (q (w 0x2f423e80d701b2 0x1bd4365825d0026 0x28402f85290dfa 0x4e02f851f0056) (w 0xb8c12289070341 0x17e1a3808d0946 0x10241d2807f0bc1 0x25a206bc00304ee))) (q (q (w 0x18f2080c1450226 0x4563738119085e 0x15543fc83c502e1 0x4540508175028a) (w 0x1c54373851f0e2e 0x10c00b802b0e1a 0x28600987030e0e 0x1c0c23e844f0115)) (q (w 0x8343d2408b811a 0x2f423e411587de 0x1c440f2808b022a 0x1a1402187030142) (w 0xac38687150dce 0x14da045c0130e0e 0x5c1a38085011a 0xe341c7804e8143))))))) (q (q (q (q (q (q (w 0x5041a389b30142 0x4c021808b002e 0x108c1dd40438056 0x21d402180130dce) (w 0x1cc22540138026 0xdcc1ba830911ea 0x22e03189728087 0x1094009816f02c2)) (q (w 0x28600981410196 0x17242e5801f0505 0x1c37340bd87de 0x4c050814105ba) (w 0x28421282dc800f 0x1e00381410026 0x96c3754013815a 0x32e03280d48143))) (q (q (w 0x21e44f4820b044d 0x128c254887281ab 0x4ce21a8102824f 0x201c11c89450721) (w 0x53a0b0c19f131e 0x140423e41678266 0x584426416b81b2 0x11f409d8075148e)) (q (w 0x1bf40a080470a02 0x5ac2918071082e 0x40c532813302ce 0x17ac0cb82a080eb) (w 0x137405680748277 0x53a03ac103008e 0x4020b0c4170846 0xd1c40a81018f5a)))) (q (q (q (w 0x10ec14b80fb0422 0x140423e807502c2 0x57a03ac0ad02d6 0x1d426e41618346) (w 0x19a03ac103008e 0x59e21d85510b56 0x5ae05f827f0c71 0xd1c40a83ef0201)) (q (w 0x5be0d182fe8203 0xbe20b9c1a90e71 0x5d60a086ef068a 0x8e4117832d0015) (w 0x5e60ad82ed0466 0x1d603a852302e9 0x263c00582390721 0x2e0ad8805128e))) (q (q (w 0x5d6192840d0799 0x1c203ac43500e9 0x5ee17c81e90016 0x18640ae84250c75) (w 0x1643aa415d82de 0x6292800080b3 0x7aa03ac0750205 0x1a220ccc3791266)) (q (w 0x263c345419b931e 0x69e21786508343 0xcec4ed84530e75 0x72c51b89690202) (w 0x50a0d4c47d015a 0x6a40d38101085e 0x11f408980ad00ea 0x25c421787868287))))) (q (q (q (q (w 0x23423e80d90286 0x147c29180010282 0xcdc13041438232 0x11c08c808b0286) (w 0xf1408087d88117 0x50e05686b1146e 0x4b429b807303bd 0x45c1a380d7085e)) (q (w 0x205423e80750282 0x1d423e8143015a 0x15542a887f90b56 0x23423e80d911e6) (w 0x25b40cf82ce822f 0xacc18586010ffa 0x22f4198810c825b 0x144c1848623050a))) (q (q (w 0x15543cf88db0186 0x125a061c09311e6 0x127c13882a313ee 0xdec19884b9021a) (w 0x22f41e7832a821b 0x2bc061896d021a 0x1fac05983a504ee 0xb8c04989ed00fe)) (q (w 0x4b43968003068e 0x23cc2ab88390fc2 0x25cc046847d01b2 0x1d4c3ab875b0f32) (w 0x2b403a80f5022e 0xb8c2f8814680ff 0x24e40a85b50ab6 0x24c36887c10229)))) (q (q (q (w 0x234371826108fa 0x1fc36d867d0daa 0x11c29180ad0116 0xb8a03fc00100ea) (w 0x16ac3c98043072a 0x10e0018347102a 0x87a03fc07f00e1 0x1cc1a388710072)) (q (w 0x22e09d89508073 0x2b451b88df0ca1 0xe4415180a4815f 0x17540bc88b905a2) (w 0x23e2059c23902b6 0xfbc13a87d906fe 0x2bc05988090072 0x58c0b4808b0472))) (q (q (w 0x3640ad814102da 0x11c01a800508fa 0x145a01cc07501ea 0xe44b980b3001a) (w 0x3603a814101ea 0x21c40ff8085063d 0x34038403993da 0xc2006c00100fe)) (q (w 0x35a018c39b00e6 0xdc1d940738202 0x3640b5407f808e 0x76a042c141008e) (w 0xa7c3f1827f0152 0x1d41138a3704ea 0x8ec000851f015a 0x148c046847d0232)))))) (q (q (q (q (q (w 0x89c13040a9801a 0x46404280730152 0x405680470226 0x34046847d0476) (w 0x24c00840738a46 0x11c06c82610dc6 0x46046847d015a 0x11f403a84130285)) (q (w 0x15543fc8085811a 0x148c0398011028a 0x46038800d0002 0x25cc039c41300e1) (w 0x18c2049c00d0002 0x22e405982d70452 0x8ec253808b05d6 0x147c05680750282))) (q (q (w 0x5b40ad800d0002 0x1c4049801102d2 0x7a400582f8801b 0xc444c4400b8dde) (w 0xd0c171868308b6 0xf0420b82b700d6 0x36423e808d0023 0x11c3658075018e)) (q (w 0x1ac070408b801a 0xadc080847d0022 0x4605686fd0782 0x22c008810102e1) (w 0x3405686fd0dde 0xeb406f401180ea 0x10a4062819f038a 0x1a0c01783ff08de)))) (q (q (q (w 0xefc1dc83e503fe 0x234c17884a907c6 0xf041a2841701de 0x1bac14a861901ea) (w 0x2b437e86f90022 0x31c37780750dea 0x3436580d908fa 0xbe00683d1008e)) (q (w 0x155c19d88391245 0xecc077814900fa 0x1bac37780470782 0x1d437a84790022) (w 0x1ae00680ad0dfa 0x11f4261830b118d 0x284017806b011a 0x1be437780110dd6))) (q (q (w 0x3405680750dea 0x174101868c805f 0x5244e381070426 0x59c525828504d6) (w 0xd6417e8015007a 0x2c405c80d905c6 0x11f400483a5016a 0x36c00c808d04aa)) (q (w 0x1b2c017851d01f6 0x2b437e86ef008e 0x2a004c071001a 0x24038800d0282) (w 0x2e00880708013 0x8ec09389431061 0xf0420b84a3085a 0x18641e88011815a))))) (q (q (q (q (w 0x11c36580750192 0x66006800b0012 0xcec097837b127d 0x1f34507823b01de) (w 0x105c008842d00fe 0x1bac05686ef0782 0xbe4eb80a68023 0x11f40a480cb00ba)) (q (w 0x2142d3808d0ab6 0x1bbc02386cb0476 0x2c00880190dd6 0x1c403a800d0012) (w 0x34377814102f6 0x2e41b889688017 0xe1410e82550992 0x1c4023823b04ce))) (q (q (w 0x8c406d86ef027e 0x2b426180090a3a 0x3ec046847d01b2 0x3436580750016) (w 0x176c1404011808e 0x169c2ad85750292 0x1bac09583c50496 0x1bf437786f50022)) (q (w 0x36c1268009015a 0x3ec046847d01b2 0x3436580750016 0x2c28e801d008e) (w 0x285a004c1410012 0x293c20f8827060e 0xe41c5805d0c32 0x23423e80ad0682)))) (q (q (q (w 0x5040048075086a 0x3621a80088017 0x136403081e31171 0x68c197898f0bee) (w 0x4603a86f50012 0xa3c00cc1930881 0x1bf430c8a4f003b 0x11f4185801108fa)) (q (w 0x1d437a80f5011a 0x2b437e80470d96 0x1bac00680710023 0x2b437e84790016) (w 0x2e03a86f50df2 0x2341a0838b017d 0x5040048075008e 0x22201cc047033a))) (q (q (w 0x76c1fa8261051e 0x28dc4f0841102c2 0x11f421183411012 0x2b403a8047011a) (w 0x2c29180390a3e 0x2ac005403d8012 0x1ae212800880c3 0x10ec08c8063053d)) (q (w 0x2962035c06b0012 0x15435887d9040a 0x1d419784210846 0x1f840a080090a3e) (w 0x11f403581450aae 0x148c01c803d00c2 0x5cc43b40558016 0x1cd4398873904a2))))))))) (q (q (q (q (q (q (q (q (w 0x9d422081da80fb 0x1fe402a8423146e 0x11f403581450aaa 0xe4056807500c2) (w 0xf4004800b0a46 0xfac19285f480ab 0x46418587fd0b9e 0x1b44046863908fa)) (q (w 0x15436d86df084a 0x2403a8047007a 0x2e00585230072 0xca4041823b13f9) (w 0x10841e6841112aa 0xc47589b3117a 0x2c0048141072e 0x19411d802e807b))) (q (q (w 0x209c03885a700ba 0x1864527830b07be 0x2b403a86f50dd6 0x39c0a2402f88fa) (w 0x98423e802f00d6 0x108c51b827503b6 0xe40b7808d08fa 0x2c0048075008e)) (q (w 0x2e01e800d015a 0x360af83410821 0x263c14e8353057d 0x109419888cf0d7a) (w 0x50422488bb0756 0x11e4008402f82b6 0x1d437a86eb0dfa 0x108c03c4011815a)))) (q (q (q (w 0x6fc09280110a3e 0xc0413683911356 0x6942ea823903b2 0x3d40568141065e) (w 0x56c002800d086a 0x4603a80090016 0x109446784210641 0x50407a8011005e)) (q (w 0x2c0ad8005001a 0x3603880750012 0x108c28f80b703b5 0xd4004816f02ba) (w 0x2e00680470016 0xcbc0ba82390469 0x2c44a8008801b 0x2e04080868013))) (q (q (w 0x22d41f380e3113d 0xd9c03888410fae 0xc02383470023 0x1f5c134888e805f) (w 0xc03887d30102 0x1f5c222889e8007 0x3dc4c78390806b 0x83c11180711172)) (q (w 0x19c402183ef0522 0x234336805f08fa 0x258433a82491392 0xe60568009008e) (w 0xf6017804101b5 0x2401e80390ccd 0xe401e89b48073 0x13941c840398012))))) (q (q (q (q (w 0x10b411d82ed1172 0x24124403d806e 0x16dc4c1862a8083 0x23c51c4055835e) (w 0x103c14a8a47128a 0x29943128531052e 0x1860a78039015a 0x19640e80770375)) (q (w 0xf2030c061082d 0x1140db403d8462 0x22e417589a105ae 0x234c07a823b05da) (w 0xff4176406b808e 0xeca03ac0f50476 0x1c40358075103a 0x11c030803d0082))) (q (q (w 0x1bc36340618782 0x1be222807080d7 0xba203ac9830bc1 0x291a03bc1531302) (w 0xf74266857702aa 0x1c42918077018e 0x16ac2d685a10f3e 0x14c414b82110726)) (q (w 0x11f427a804114ca 0x53c01c80610a02 0x27dc35d89ae80ef 0x8c423f803d11de) (w 0xf60308077082e 0x3ea030c2d900e1 0x2684176403d807a 0x1c403bc0470476)))) (q (q (q (w 0x22e407882ea80f3 0x1de038823b00ee 0x27203fc0f505c9 0x20e23e89ff07de) (w 0x26d44a2807f00e1 0x19b433182950c22 0x1fe00486711392 0x199c03f80ad0ce9)) (q (w 0x1fe004803d0072 0xaac12388ef135d 0x8c420989e9044e 0x2403f89b5010b) (w 0x263c348407f807a 0x22e4a281a08113 0x21744fa81d100d5 0x3d4045861f04a2))) (q (q (w 0x1cd439c873108f2 0x23423e808b80e2 0x7c40040938fb2 0x25140cd40a787de) (w 0x9f405183328153 0xa3c051c3c701fe 0x189c08e80cd0aee 0x1e7c0be80a70152)) (q (w 0x152c2ba85a10f26 0xe4c2da85ab0b5a 0x181a053c3ef008e 0x260401181f900d6) (w 0x1dcc02a85b7019a 0x111407a80a7035e 0x11f403883ef008e 0xf403f8093011a)))))) (q (q (q (q (q (w 0x111403a40238072 0x270c4c2807580e2 0x23423e830b013a 0x1ddc352878506fe) (w 0x24c02380230dfa 0x8e01c803d00fe 0x16ac29586a9003d 0xfbc22b82630b16)) (q (w 0xdfc23c808d08fa 0x8c51b88090d62 0x1fc01e80390126 0x251404486b8803f) (w 0x188c4b6801c8047 0x23423e830b0046 0x1cb43ad87990a3e 0x1bbc3ab89730ea6))) (q (q (w 0x46c01e8039003e 0x7601e8103007a 0x76c1bd80cd118d 0xfbc03b828911d2) (w 0x40c03f8a3704ea 0x214046847d0236 0x25cc01c803d003a 0x7601e801d010a)) (q (w 0x36a00fc00912c1 0xe400f834f0372 0x11c0da401d803a 0x7402384dc807b) (w 0x27408d880c80ff 0x1b2c046847d0616 0x11c36d86d50cfa 0x1b543e0807f0206)))) (q (q (q (w 0x11c00e80390da2 0x23bc35f882e8073 0x21401e842d0692 0x196c01b88130946) (w 0xe413080470012 0x744cb8047003a 0x13dc507401d808e 0x14041a84039947e)) (q (w 0x26742888625099a 0x16b414785a10f3e 0x1efc05682970b56 0x1be430c85f70072) (w 0xd2c04081c88073 0x1c203fc3c10766 0x148c01c4089914a 0x740208191031a))) (q (q (w 0x1440984039829e 0xad404f8113061e 0x1bdc1b183d708ba 0x125c24d854105ce) (w 0x137c038854f0b42 0xa1414682870446 0x16d42d5849f0412 0x239c44c820f0b16)) (q (w 0x11f402783ef08ae 0x19b423c8347011a 0x19c44e486750c66 0x17bc3db86690caa) (w 0x240cf818d032e 0x11f2020c039003a 0x19b4148808d0086 0x11c33889c90cea))))) (q (q (q (q (w 0x9ec37a40438012 0x14630c85f70dfa 0x13e0388081009d 0x25a4184814d10e1) (w 0x24e1a380cd0f2e 0x740c88347009d 0x46c02080390086 0x23404140418072)) (q (w 0x198c4cd86750cda 0x10400486550cba 0xc2c04e40438072 0x334051884e809f) (w 0x4743138777051e 0x1e7c03e817d009e 0x152c2ba85a10f26 0x110c2da85ab0b5a))) (q (q (w 0x23403ec47d1386 0x63402380510107 0x740218191062a 0x1be204fc0390082) (w 0x64418a809f0106 0x740238043031a 0x40c08d80390082 0x244da80418072)) (q (w 0x28dc2e281da8087 0xe2411b409f8d62 0x6340c88809013e 0x40c020801d0086) (w 0xe408d40418072 0x1e8c04340418082 0xc2c00c404386ce 0x27d4046847d1386)))) (q (q (q (w 0x6440c686230086 0x24333886f0eb6 0x25cc3ab87990ea6 0x74020811b0206) (w 0x10e00f80418072 0x634020800100a1 0x28c400e80430322 0xe408140018082)) (q (w 0x1044df80ad0002 0x197429180848003 0x272201cc0010012 0xe44da40418492) (w 0x104c06a40398012 0x1c4040803e8087 0xb841658873133e 0xf0415589af0606))) (q (q (w 0x8c401b84a30086 0xe40c88001007f 0x203c40a4051803a 0x20651b81db0126) (w 0x76c11b80cd03f1 0x270c04087d90d62 0x63420b808d08fa 0x14400e80390322)) (q (w 0x148c0694051815a 0x10c47789af09be 0x740c6803708fe 0xe400080510206) (w 0xe60288103082e 0x33423e401f803e 0x253c5258015011a 0xe4000803701f6))))))) (q (q (q (q (q (q (w 0x147400e801f031a 0x64401f40158072 0x25cc4df80090cce 0xde03989be803f) (w 0x11f403d87af01d1 0x40c3ad886f0a02 0x7c01b875d09ea 0x54333818d0c46)) (q (w 0x24023801d0002 0x26d200ac4230003 0xb64032401d8012 0xecc00e819500e2) (w 0x260c0dd401f808e 0x142a01bc2d9130a 0x76c1c1844107ea 0x20240068037046e))) (q (q (w 0x1c40ca802f0fb2 0x202413a8479001b 0x109423e86b1146e 0x740ca802f011a) (w 0x7e0008015003e 0x225201cc47905e9 0x7e0568001003e 0x211200ec0150039)) (q (w 0xbb417583a107aa 0x65411d80f51442 0x400e803f80e2 0x444a8015003e) (w 0x7601b8070802b 0x1c200fc21700e1 0x260c03840379292 0x1463dd80708087)))) (q (q (q (w 0x1c2032c39900e1 0x2344038407383b2 0x206425807080f7 0x1c2043ca1100e1) (w 0x21a403840938272 0x28e48f8070813f 0x1c2053c22100e1 0x10c403840ab8382)) (q (w 0x2c60d88070815f 0x1c2059c1fd00e1 0x2c03840b584ae 0xf601e80708017) (w 0x1c2018c03100e1 0x1ac03840b782ca 0xd601a807080d7 0x1c205cc19900e1))) (q (q (w 0x2a4038405580aa 0x2a6002847c80e3 0x10bc05283050ba5 0x4004866702b6) (w 0x21c2052c009136a 0x4dc01a8157004a 0x294000815b008e 0x73c1658334804b)) (q (w 0x1ac01982fb1382 0x2f42e14033810e 0x1540d68479066a 0x23c02189450046) (w 0x14a407e898500ea 0xcc18a804700de 0x10bc1b040238212 0xd40118070806b))))) (q (q (q (q (w 0x424054815b0066 0x22c00280470766 0x29400080a902b6 0x31c47c4023804a) (w 0x6ea01ac12902a6 0x2ac03583bd0de6 0x294000815b12c6 0x5fc11b40558046)) (q (w 0x56c00e897303b6 0x8c052800100aa 0x11c1d980848047 0x1560118001000a) (w 0x124c0a982a50839 0x1ac4398123008a 0xbac0f681f7108a 0x1bc03c807705da))) (q (q (w 0x56c02385ed02a2 0x15401180a50002 0xa2011c0ad004a 0xc054834f0372) (w 0x40ad80a50046 0x111c02184148047 0x10bc223898502b6 0xec4030803302b6)) (q (w 0x40c20b8249029e 0x8c000815b0012 0x2401e865a8003 0x60008023808e) (w 0x9600a891101d6 0x26d4014c4230001 0x56c01780098012 0x960008895004a)))) (q (q (q (w 0x28dc23c84250019 0xa440486b104ea 0x2a400480250002 0x108c01f400d802a) (w 0x4cc0048001001a 0x444a80ad0002 0x41440a40018046 0xec42885dd0fb6)) (q (w 0x199c32e8279011a 0x19b423c80010cbe 0x1c33a86710492 0x1c12440098002) (w 0x90c060400d8002 0x199c522878f021e 0xea00ac4a30cbe 0x1f6c333808d102a))) (q (q (w 0x109c00a845f0b06 0x197c13c8009001a 0x26d400080070cea 0x110a004c001000e) (w 0x6140c3869f0f36 0x190c2c48157004e 0x15ec2d582df0446 0x7441118588802b)) (q (w 0x2413c807e8047 0x9e0008890804b 0x15740c582e9010d 0xa540a58a47109a) (w 0x1bac23c8345090e 0x437786f50df2 0x2429180270516 0xdaa014c297004a)))))) (q (q (q (q (q (w 0x15ec2fb85e901de 0x1bf4375845f016e 0x143e6833b0dde 0x9c13c83c10766) (w 0x962918029004a 0x1c12005c00b0011 0x1c0c186804f011a 0x1a14386870703ca)) (q (w 0x19ea013c0010dce 0xef4509855d01ba 0x97c0a586190bee 0xa637a80a108f2) (w 0x15d43e1802305bd 0x1ed42ef82ad0b0a 0x23401d83ef10a2 0xf62011c28b04f2))) (q (q (w 0xc54017c129074a 0x1741de8319016a 0xa2c23c814b0046 0x16d412986488067) (w 0x23403e80bb054e 0xdfc0048279004a 0x167201ec00b0e62 0xf402e8439005e)) (q (w 0xa4019873106fe 0x1bc01280270516 0xa6004800b04f2 0x270c03182bb0f69) (w 0x1802017c67b1206 0x62019c3150672 0x6639e86231386 0x641de855d005d)))) (q (q (q (w 0x23439e830b0066 0x1bbc3a9872d0f32 0x1bc013828b0052 0x24012800b04f2) (w 0x541f9864c8053 0xe42d385a10b0a 0xec02783150aba 0x10e4011830d011a)) (q (w 0x6bc3b987350b6e 0xa437c87570d3a 0x2c01280270516 0x56004827900de) (w 0x55c18d80e30535 0xfbc00b85b3006a 0x438381e5089e 0x8e054800502b6))) (q (q (w 0x2614013c00f0cf5 0x40c0810b0086 0x284c08f402982b6 0x10c3f580dd02a6) (w 0x1cb43cc830b0032 0xa2c01487530eae 0x56c00280a90046 0x2c0128001002a)) (q (w 0x56004827900de 0xf6402e89030105 0xdfc40f85e1074a 0x1bc3c2875b0e72) (w 0x9e400480250016 0x182a00cc0150dfa 0x23403e855d00da 0xdfc00087150032))))) (q (q (q (q (w 0x2c3c2875b0e72 0x1bf413c8009004a 0x1741ec4019802a 0x207c2f083a51206) (w 0x8b44f8895a8047 0x1574153860b0ca2 0x6443180230872 0x2413c806f004a)) (q (w 0xdfc00087150dfa 0x1e143ad800b0e72 0xa9c0854019802a 0xf2416d8181077a) (w 0x5438a875b0032 0x4ba00ac0090002 0x2741bd8381026a 0x1c1c381844f07de))) (q (q (w 0x437386850e1a 0xfbc04a84568033 0x11b409e846e805f 0x27c07182e3135e) (w 0x240c3e687eb0556 0x28241b4805d0676 0x23401d830b1262 0x75c23b82188067)) (q (w 0xdec1be87cb0cae 0xc2c22086230066 0x1d3c3a9872d0c02 0x16843c987db005e) (w 0x2dc2bd85830bd2 0x2c00c828b08be 0x1bc25184910002 0x2400a808d0076)))) (q (q (q (w 0x82005c279004a 0x9400b84270242 0x400a84a30016 0x20dc3dc8026802f) (w 0x60408580af0086 0x2614007401982b6 0x109c09089590042 0x4005815b002e)) (q (w 0x2e00480150946 0x9c4139846f05c5 0x27c0718093086e 0x13c4dd80230872) (w 0x109c090860b0702 0x1ddc00c805f0e72 0x1bf438a875b0d4a 0x23401d89310016))) (q (q (w 0x2413c800100de 0x542518231004a 0x3e00083e08017 0x440288091046d) (w 0xd1c4d9814b0a6e 0x2024358808d08f2 0x1bc09b841712e6 0x2c007828b04f2)) (q (w 0x2c00740118012 0x8dc0c5801c802b 0x11e42e6814b03b6 0x25cc40487d90d62) (w 0x2400880150516 0x1bc01440118016 0x9e4008800f12e6 0x2c51b800b0012)))))))) (q (q (q (q (q (q (w 0x4dc09184088023 0x160c186890a802f 0x224163837b0a1e 0x342010c347002e) (w 0x82011c03b0dda 0x540058009082e 0xa2c13c80228043 0x2c00a86ff01f2)) (q (w 0x61c10a84c48047 0x1ecc04d809708ee 0xef402481d10036 0x13c11b837b139a) (w 0xec0e5804b13b6 0x1f6420b806f01f2 0x8c28f86a90d62 0x2c00482790042))) (q (q (w 0x25cc00a828b0022 0x1bc00c401b8016 0x240008279002a 0x2c4b9801b0022) (w 0x240058a368013 0x2421189b48013 0x72005c001000e 0xfd40c94011831e)) (q (w 0x108c00440158882 0x8dc1bd83388033 0x3c09b80651366 0x5618580148037) (w 0x1f6400a808d0075 0x4423c81db0036 0xa2c20b82791012 0x11942204011801e)))) (q (q (q (w 0x15ec3f985a100d2 0x7341fa850f0f6a 0x23421281db0076 0x9e400080110482) (w 0x1ac4007828b082e 0x4600580090032 0x5e00b806501c9 0x76c00b80150fb1)) (q (w 0x202400e828b08f2 0x56c00486b1001e 0x2c00c80110152 0x27341de8098802b) (w 0x1094072805b074e 0x140ad82410602 0x54007815100de 0x44005800904f2))) (q (q (w 0x33c00440058032 0x2c2002c0ad000a 0x60c02185f70fda 0x1bbc373821b090e) (w 0xc2004c15b0002 0x29c174400b939a 0xac32e81370812 0x3e00285230002)) (q (w 0x291c01d80c70059 0xb24280807b1386 0x1cc040867b05d2 0x88c116884d077a) (w 0x19741a289f105be 0x1b9c12e86f90dd6 0x401586ef0dfa 0x9e4002800f0a46))))) (q (q (q (q (w 0x40158248801f 0x10d40074011800a 0x562918008801f 0x44200bc00f0022) (w 0x10c0bb85f705d2 0x1b9c1a281f50c76 0x3c0ad80110002 0xba007c523002e)) (q (w 0x117c280803b0fba 0x97420b82790946 0x9e437786fd0dce 0x148c0078001000a) (w 0x105c2118011002a 0x3c0818004801f 0x3c27a8004801f 0x40048056800b))) (q (q (w 0x3e00280fa8013 0xdc05040118236 0x1f0c22b822303a2 0x16142ba87db05be) (w 0x17dc42885df0bba 0x11e4046814b0076 0x1be4373800f0f02 0x1406d824d129e)) (q (w 0x4056827904ba 0x5600786ef0206 0x5400bc0051129 0x5400b8008802b) (w 0x22c409180b08013 0x1f9430287b50576 0xc7402c808d0296 0x28c429289610516)))) (q (q (q (w 0x1443a894f137e 0x4003800f0012 0x26008800f0206 0x46000800510e9) (w 0x2582004c0170011 0x560008007000a 0x188405c841b0145 0xc005813f0356)) (q (w 0x1413c8001026e 0x144a001c0090462 0x1e7c16f845d0c6a 0xb0c13285850b42) (w 0x12042da85ab0b5a 0x1bac185806701e6 0x130c217863b0006 0x1bf412e86ef0dea))) (q (q (w 0x4400086810de2 0x54046803b0206 0x3ca001c279001e 0x144df88b10576) (w 0x10bc4a782790076 0x23400880050006 0x225400288b3001e 0x1428e80ad000a)) (q (w 0xc02684748007 0xc8c32d4005801a 0x2600080070006 0xc8c23a400b800a) (w 0x1600280030016 0x12005c00309b9 0x4c32d4005815a 0x3a008c001001f)))))) (q (q (q (w 0x4006800f89f2 0x400780090006 0xc00840098006 0xc23a400d8646) (w 0x2a008c009001f 0x36006801380a6 0x340098323001d 0x40038040801b)) (q (w 0x140c0064001801a 0x60568001001e 0x1cc07688a7036d 0x162400587e9090a) (w 0x44e68009077a 0x106c0ac400781f6 0x2cc093801f01da 0x1425187cd10f2))) (q (w 0xf0420b80010012 0x607d80070016 0x10d400080030311 0x110646) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h23 h59 h61 h93 h95 h97 h109 h110 h111 h119 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u46 := (R u110 Z2329 110)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u123 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2395708 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1071 u93 93),Z2254,Z3909⟩,⟨Z346,(R (R Z1367 u31 31) u59 59),Z2681,(R Z3985 u93 93)⟩,⟨Z593,(R u98 Z1739 98),(R u127 (R u123 Z3061 123) 127),Z4065⟩,⟨Z796,Z2020,Z3617,Z4161⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1181 u95 95) u119 119),(R u110 (R u109 Z2357 109) 110),Z3929⟩,⟨(R u1 Z414 1),Z1436,Z2778,Z4011⟩,⟨Z646,Z1799,(R u63 (R u61 Z3135 61) 63),Z4093⟩,⟨Z821,Z2054,Z3716,Z821⟩⟩,⟨⟨(R u65 Z221 65),Z1223,(R (R (R Z2459 u46 46) u47 47) u64 64),Z3949⟩,⟨Z497,Z1512,(R (R Z2906 u119 119) u128 128),(R Z4029 u23 23)⟩,⟨Z724,(R u109 Z1880 109),Z3328,Z4117⟩,⟨(R u82 Z902 82),(R u109 Z2109 109),Z3789,(R u82 Z902 82)⟩⟩,⟨⟨Z309,(R u18 Z1302 18),(R u98 (R u82 Z2587 82) 98),Z3967⟩,⟨Z542,Z1646,Z2966,Z4047⟩,⟨Z780,(R u98 Z1944 98),Z3493,Z4143⟩,⟨Z962,(R (R Z2196 u47 47) u59 59),Z3866,Z962⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u18 Z1089 18),Z2262,Z3915⟩,⟨Z357,Z1400,Z2695,Z3991⟩,⟨Z613,Z1746,Z3071,Z4071⟩,⟨Z806,Z2031,Z3632,Z4165⟩⟩,⟨⟨Z139,Z1199,(R u110 (R u109 Z2362 109) 110),Z3935⟩,⟨(R u1 Z424 1),Z1442,Z2787,Z4015⟩,⟨(R u109 Z657 109),(R u98 Z1828 98),Z3177,Z4101⟩,⟨Z827,Z2059,Z3756,Z827⟩⟩,⟨⟨(R u65 Z233 65),Z1227,(R (R Z2486 u111 111) u128 128),Z3955⟩,⟨Z518,Z1538,(R (R Z2910 u119 119) u128 128),(R Z4033 u23 23)⟩,⟨(R (R Z749 u31 31) u47 47),(R u109 Z1893 109),Z3339,Z4121⟩,⟨(R u82 Z910 82),(R u34 Z2132 34),Z3826,(R u82 Z910 82)⟩⟩,⟨⟨Z329,(R u82 Z1319 82),(R (R Z2619 u55 55) u59 59),Z3973⟩,⟨Z546,(R (R Z1655 u95 95) u128 128),Z2998,(R Z4051 u93 93)⟩,⟨Z784,(R (R Z1979 u47 47) u55 55),Z3559,Z4148⟩,⟨(R u18 Z983 18),(R Z2218 u111 111),Z3881,(R u18 Z983 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1113 82),Z2269,Z3919⟩,⟨Z399,Z1407,Z2700,Z4000⟩,⟨Z617,Z1777,(R (R Z3094 u59 59) u64 64),Z4075⟩,⟨Z811,Z2042,Z3670,Z811⟩⟩,⟨⟨Z184,Z1212,(R u110 Z2367 110),Z3939⟩,⟨(R u65 Z440 65),(R u61 Z1466 61),Z2802,(R Z4019 u23 23)⟩,⟨(R Z695 u46 46),(R u98 Z1838 98),(R u110 Z3223 110),Z4108⟩,⟨(R u18 (R u1 Z838 1) 18),Z2063,Z3762,(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨Z249,Z1260,(R Z2538 u97 97),Z3959⟩,⟨Z525,Z1542,Z2922,Z4038⟩,⟨(R Z771 u95 95),(R u34 Z1906 34),Z3460,Z4134⟩,⟨Z917,(R u98 Z2157 98),Z3831,Z917⟩⟩,⟨⟨Z335,(R u82 Z1329 82),Z2630,Z3977⟩,⟨Z554,(R u34 (R u1 Z1666 1) 34),Z3015,(R Z4057 u93 93)⟩,⟨Z788,Z1988,Z3575,Z4153⟩,⟨(R u82 Z1000 82),Z2230,Z3899,(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1177 u95 95) u119 119),(R u110 (R u109 Z2307 109) 110),(R Z3924 u93 93)⟩,⟨Z403,Z1425,(R (R Z2748 u119 119) u125 125),Z4007⟩,⟨Z621,Z1789,(R Z3123 u128 128),Z4079⟩,⟨Z816,Z2046,Z3688,Z816⟩⟩,⟨⟨Z194,Z1216,(R u110 Z2371 110),Z3944⟩,⟨(R u65 Z449 65),Z1502,(R (R Z2880 u55 55) u64 64),(R Z4025 u23 23)⟩,⟨Z714,Z1850,Z3323,Z4112⟩,⟨(R u82 (R u65 Z864 65) 82),(R u109 Z2091 109),Z3773,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨Z288,(R Z1287 u93 93),(R u34 (R u18 Z2561 18) 34),(R Z3963 u23 23)⟩,⟨Z531,Z1606,(R u123 Z2942 123),Z4043⟩,⟨(R (R Z776 u95 95) u111 111),(R u110 (R u98 Z1936 98) 110),Z3465,Z4138⟩,⟨Z948,Z2174,Z3860,Z948⟩⟩,⟨⟨Z342,Z1341,Z2652,(R Z3981 u23 23)⟩,⟨Z562,(R u34 (R Z1729 u2 2) 34),(R u127 (R u123 Z3051 123) 127),(R Z4061 u93 93)⟩,⟨Z792,(R (R Z2010 u111 111) u119 119),Z3613,Z4157⟩,⟨Z1023,Z2240,Z3903,Z1023⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1074 u93 93),Z2256,Z3911⟩,⟨Z347,(R Z1388 u95 95),Z2690,(R Z3986 u93 93)⟩,⟨Z594,(R u98 Z1740 98),(R u127 (R u123 Z3062 123) 127),Z4067⟩,⟨Z797,Z2021,Z3618,Z4162⟩⟩,⟨⟨(R u65 Z128 65),Z1182,(R u110 (R u109 Z2358 109) 110),Z3931⟩,⟨(R u1 Z415 1),Z1437,Z2781,Z4012⟩,⟨(R u109 Z648 109),(R u34 Z1810 34),(R u63 (R u61 Z3137 61) 63),Z4095⟩,⟨Z822,Z2055,Z3719,Z822⟩⟩,⟨⟨(R u65 Z226 65),Z1224,(R (R Z2460 u47 47) u64 64),Z3950⟩,⟨Z498,Z1514,(R (R Z2907 u119 119) u128 128),(R Z4030 u23 23)⟩,⟨Z735,Z1881,Z3333,Z4118⟩,⟨(R u82 Z906 82),Z2117,Z3794,(R u82 Z906 82)⟩⟩,⟨⟨Z315,(R u18 Z1303 18),Z2594,Z3969⟩,⟨Z543,Z1649,Z2990,Z4048⟩,⟨Z781,(R u110 (R u98 Z1948 98) 110),Z3495,Z4144⟩,⟨Z967,(R u123 Z2199 123),Z3868,Z967⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1103 82),Z2265,Z3916⟩,⟨Z382,Z1401,Z2696,Z3994⟩,⟨Z614,Z1763,Z3086,Z4072⟩,⟨Z808,Z2039,Z3639,Z4166⟩⟩,⟨⟨Z172,Z1200,(R u110 (R u109 Z2363 109) 110),Z3936⟩,⟨(R u1 Z426 1),Z1444,Z2788,Z4016⟩,⟨(R u109 Z659 109),(R u98 Z1829 98),(R u61 Z3182 61),Z4103⟩,⟨Z829,Z2060,Z3758,Z829⟩⟩,⟨⟨(R u65 Z237 65),Z1228,Z2488,Z3956⟩,⟨Z519,Z1539,Z2912,(R Z4034 u93 93)⟩,⟨(R (R Z750 u31 31) u47 47),Z1894,Z3439,Z4122⟩,⟨(R u82 Z912 82),(R u34 Z2137 34),Z3828,(R u82 Z912 82)⟩⟩,⟨⟨Z331,(R u82 Z1323 82),(R (R Z2620 u55 55) u59 59),Z3974⟩,⟨Z547,(R (R Z1656 u95 95) u128 128),Z3003,(R Z4053 u93 93)⟩,⟨Z785,(R (R Z1982 u47 47) u55 55),Z3560,Z4149⟩,⟨(R u82 Z997 82),Z2223,Z3895,(R u82 Z997 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1115 82),Z2270,Z3921⟩,⟨Z400,Z1412,Z2736,Z4004⟩,⟨Z618,Z1778,(R (R Z3096 u59 59) u64 64),Z4076⟩,⟨Z812,Z2043,Z3680,Z812⟩⟩,⟨⟨Z185,Z1213,(R u110 Z2368 110),Z3940⟩,⟨(R u65 Z443 65),(R Z1468 u31 31),Z2804,(R Z4020 u23 23)⟩,⟨Z702,(R u98 Z1839 98),(R (R Z3225 u125 125) u128 128),Z4109⟩,⟨(R u18 (R u1 Z840 1) 18),Z2064,Z3763,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨Z261,Z1277,(R u34 (R u18 Z2551 18) 34),Z3960⟩,⟨Z528,Z1545,(R u61 Z2929 61),Z4039⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 Z1911 34),Z3462,Z4135⟩,⟨Z926,(R u110 (R u98 Z2160 98) 110),Z3848,Z926⟩⟩,⟨⟨Z336,(R u82 Z1331 82),(R u123 Z2640 123),Z3978⟩,⟨Z555,(R u34 (R u1 Z1668 1) 34),(R u127 (R u123 Z3045 123) 127),(R Z4058 u93 93)⟩,⟨Z789,(R (R Z2005 u111 111) u119 119),Z3578,Z4154⟩,⟨(R u82 Z1007 82),Z2231,(R Z3900 u23 23),(R u82 Z1007 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1178 u119 119),(R u110 (R u109 Z2311 109) 110),Z3925⟩,⟨Z404,Z1426,(R (R Z2750 u119 119) u125 125),Z4008⟩,⟨Z630,Z1790,(R u63 (R u61 Z3125 61) 63),Z4081⟩,⟨Z817,Z2047,Z3703,Z817⟩⟩,⟨⟨(R u1 Z195 1),Z1217,Z2435,(R Z3945 u93 93)⟩,⟨(R u65 Z452 65),Z1503,(R (R Z2883 u55 55) u64 64),(R Z4026 u23 23)⟩,⟨(R u110 Z715 110),Z1852,Z3324,Z4113⟩,⟨(R u82 (R u65 Z866 65) 82),(R u109 Z2096 109),Z3774,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R Z298 u66 66),Z1288,(R u98 (R u82 Z2577 82) 98),Z3964⟩,⟨Z532,(R (R Z1629 u31 31) u64 64),(R u123 Z2953 123),Z4044⟩,⟨Z777,(R u98 Z1937 98),Z3467,Z4139⟩,⟨Z949,(R (R Z2191 u47 47) u59 59),Z3861,Z949⟩⟩,⟨⟨Z343,(R (R Z1363 u31 31) u59 59),Z2670,(R Z3982 u23 23)⟩,⟨Z564,(R u98 Z1735 98),(R u127 (R u123 Z3055 123) 127),(R Z4062 u93 93)⟩,⟨Z793,Z2011,Z3614,Z4158⟩,⟨Z1053,Z2242,Z3904,Z1053⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1087 18),Z2258,Z3913⟩,⟨Z348,Z1394,Z2691,Z3987⟩,⟨Z599,(R u98 Z1742 98),(R u127 (R u123 Z3063 123) 127),Z4068⟩,⟨Z804,Z2025,Z3619,Z4163⟩⟩,⟨⟨(R u65 Z129 65),Z1196,(R u110 (R u109 Z2359 109) 110),Z3933⟩,⟨(R u1 Z421 1),Z1438,Z2782,Z4013⟩,⟨(R u109 Z651 109),(R u98 Z1826 98),(R u63 (R u61 Z3139 61) 63),Z4097⟩,⟨Z823,Z2056,Z3721,Z823⟩⟩,⟨⟨(R u65 Z231 65),Z1225,(R (R Z2461 u46 46) u64 64),Z3952⟩,⟨(R Z510 u66 66),Z1515,(R Z2908 u119 119),(R Z4031 u23 23)⟩,⟨(R (R Z747 u31 31) u47 47),(R u109 Z1886 109),Z3335,Z4119⟩,⟨(R u82 Z907 82),(R u34 Z2119 34),Z3817,(R u82 Z907 82)⟩⟩,⟨⟨Z318,(R u18 Z1306 18),Z2604,Z3970⟩,⟨Z544,(R Z1653 u95 95),Z2992,Z4049⟩,⟨Z782,(R u98 Z1950 98),Z3496,Z4146⟩,⟨(R u18 Z972 18),(R u123 Z2210 123),Z3872,(R u18 Z972 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1107 82),Z2266,Z3917⟩,⟨Z388,Z1403,Z2697,Z3995⟩,⟨Z615,Z1764,(R (R Z3092 u59 59) u64 64),Z4073⟩,⟨Z809,Z2040,Z3641,Z4167⟩⟩,⟨⟨Z175,Z1202,(R u110 (R u109 Z2364 109) 110),Z3937⟩,⟨(R u65 Z434 65),(R u61 Z1454 61),Z2793,(R Z4017 u23 23)⟩,⟨(R Z665 u93 93),(R u98 Z1836 98),(R u61 Z3184 61),Z4105⟩,⟨Z830,Z2061,Z3760,Z830⟩⟩,⟨⟨(R u65 Z238 65),Z1235,Z2513,Z3957⟩,⟨Z522,Z1540,(R u61 Z2918 61),Z4035⟩,⟨Z752,(R u109 Z1898 109),Z3452,Z4123⟩,⟨(R u82 Z914 82),(R u110 (R u98 Z2148 98) 110),Z3829,(R u82 Z914 82)⟩⟩,⟨⟨Z332,(R u82 Z1325 82),(R u123 Z2628 123),Z3975⟩,⟨Z550,(R (R Z1657 u95 95) u128 128),Z3004,(R Z4054 u93 93)⟩,⟨Z786,(R (R Z1983 u47 47) u55 55),Z3561,Z4150⟩,⟨(R u82 Z998 82),Z2226,Z3896,(R u82 Z998 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1121 82),Z2271,(R Z3922 u23 23)⟩,⟨Z401,Z1413,Z2745,Z4005⟩,⟨Z619,Z1779,(R u123 Z3107 123),Z4077⟩,⟨Z813,Z2044,Z3683,Z813⟩⟩,⟨⟨Z187,Z1214,(R u110 Z2369 110),Z3942⟩,⟨(R u65 Z446 65),Z1500,Z2805,(R Z4022 u23 23)⟩,⟨Z703,(R u98 Z1840 98),Z3317,Z4110⟩,⟨(R u82 (R u65 Z859 65) 82),Z2068,Z3764,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨Z275,(R Z1282 u93 93),(R u34 (R u18 Z2557 18) 34),Z3961⟩,⟨Z529,(R Z1547 u93 93),(R u61 Z2931 61),Z4041⟩,⟨(R (R Z774 u95 95) u111 111),(R u34 Z1918 34),Z3463,Z4136⟩,⟨Z937,(R u110 (R u98 Z2161 98) 110),Z3849,Z937⟩⟩,⟨⟨Z340,(R u82 Z1334 82),(R Z2643 u119 119),Z3979⟩,⟨Z556,(R u34 (R u1 Z1669 1) 34),(R u127 (R u123 Z3049 123) 127),(R Z4059 u93 93)⟩,⟨Z790,(R (R Z2008 u111 111) u119 119),Z3579,Z4155⟩,⟨(R u82 Z1009 82),Z2233,Z3901,(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1179 u95 95) u119 119),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3926⟩,⟨Z405,Z1432,(R (R Z2752 u119 119) u125 125),Z4009⟩,⟨Z632,Z1791,(R u63 (R u61 Z3126 61) 63),Z4085⟩,⟨Z818,Z2052,Z3704,Z818⟩⟩,⟨⟨(R u1 Z205 1),Z1218,(R (R (R Z2456 u46 46) u47 47) u64 64),Z3946⟩,⟨Z455,Z1504,(R (R Z2884 u55 55) u64 64),(R Z4027 u23 23)⟩,⟨(R u110 Z716 110),Z1856,Z3325,Z4115⟩,⟨(R u18 (R Z900 u2 2) 18),(R u109 Z2102 109),Z3784,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨Z300,(R u18 Z1290 18),(R u98 (R u82 Z2583 82) 98),(R Z3965 u93 93)⟩,⟨Z539,(R (R Z1630 u31 31) u64 64),(R Z2963 u125 125),Z4045⟩,⟨Z778,(R u110 (R u98 Z1942 98) 110),Z3488,Z4140⟩,⟨Z960,(R (R Z2193 u47 47) u59 59),Z3863,Z960⟩⟩,⟨⟨Z344,(R (R Z1364 u31 31) u59 59),Z2679,Z3983⟩,⟨Z565,(R u98 Z1736 98),(R u127 (R u123 Z3056 123) 127),(R Z4063 u93 93)⟩,⟨Z794,Z2015,Z3615,Z4159⟩,⟨Z1065,Z2250,Z3906,Z1065⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u18 Z1088 18),Z2261,Z3914⟩,⟨Z356,Z1398,Z2693,Z3988⟩,⟨Z612,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u123 Z3068 123),Z4070⟩,⟨Z805,Z2028,Z3620,Z4164⟩⟩,⟨⟨(R u65 Z130 65),Z1197,(R u110 (R u109 Z2361 109) 110),Z3934⟩,⟨(R u1 Z423 1),Z1440,Z2783,Z4014⟩,⟨(R u109 Z653 109),(R u98 Z1827 98),(R u61 (R Z3149 u45 45) 61),Z4099⟩,⟨Z825,Z2057,Z3724,Z825⟩⟩,⟨⟨(R u65 Z232 65),Z1226,(R u110 Z2472 110),Z3954⟩,⟨Z512,Z1516,(R (R Z2909 u119 119) u128 128),(R Z4032 u23 23)⟩,⟨(R (R Z748 u31 31) u47 47),(R u109 Z1892 109),Z3337,Z4120⟩,⟨(R u82 Z909 82),(R u34 Z2125 34),Z3823,(R u82 Z909 82)⟩⟩,⟨⟨Z328,(R u82 Z1316 82),(R (R Z2615 u55 55) u59 59),Z3972⟩,⟨Z545,(R (R Z1654 u95 95) u128 128),Z2997,(R Z4050 u93 93)⟩,⟨Z783,Z1958,Z3505,Z4147⟩,⟨(R u18 Z981 18),(R u123 Z2216 123),Z3875,(R u18 Z981 18)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z1109 82),Z2267,Z3918⟩,⟨Z391,Z1404,Z2699,Z3996⟩,⟨Z616,Z1766,(R (R Z3093 u59 59) u64 64),Z4074⟩,⟨Z810,Z2041,Z3668,Z810⟩⟩,⟨⟨Z176,Z1210,(R u110 (R u109 Z2365 109) 110),Z3938⟩,⟨(R u65 Z437 65),(R u61 Z1457 61),Z2794,(R (R Z4018 u23 23) u93 93)⟩,⟨(R Z694 u46 46),(R u98 Z1837 98),(R u110 Z3220 110),Z4107⟩,⟨(R u18 (R u1 Z833 1) 18),Z2062,Z3761,(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨(R u65 Z239 65),Z1248,(R Z2537 u97 97),Z3958⟩,⟨Z524,Z1541,(R u61 Z2919 61),Z4036⟩,⟨Z755,(R Z1901 u97 97),Z3458,Z4133⟩,⟨(R u82 (R Z916 u66 66) 82),(R u110 (R u98 Z2154 98) 110),Z3830,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨Z334,(R u82 Z1328 82),(R u123 Z2629 123),Z3976⟩,⟨Z551,(R u34 (R u1 Z1663 1) 34),Z3012,(R Z4056 u93 93)⟩,⟨Z787,(R (R Z1984 u47 47) u55 55),Z3572,Z4152⟩,⟨(R u82 Z999 82),Z2229,Z3897,(R u82 Z999 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1158,Z2273,Z3923⟩,⟨Z402,Z1421,(R (R Z2747 u119 119) u125 125),Z4006⟩,⟨Z620,Z1781,Z3112,Z4078⟩,⟨Z815,Z2045,Z3684,Z815⟩⟩,⟨⟨(R Z190 u66 66),Z1215,(R u110 Z2370 110),(R Z3943 u23 23)⟩,⟨(R u65 Z447 65),Z1501,Z2859,(R Z4023 u23 23)⟩,⟨Z705,(R u98 Z1841 98),Z3318,Z4111⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z2089 u45 45),Z3765,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨Z287,(R Z1286 u93 93),(R u34 (R u18 Z2560 18) 34),Z3962⟩,⟨Z530,(R Z1551 u93 93),(R u123 Z2940 123),Z4042⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1932 98),Z3464,Z4137⟩,⟨(R Z940 u23 23),Z2170,Z3858,(R Z940 u23 23)⟩⟩,⟨⟨Z341,Z1337,Z2647,Z3980⟩,⟨Z558,(R u34 Z1723 34),(R u127 (R u123 Z3050 123) 127),(R Z4060 u93 93)⟩,⟨Z791,(R (R Z2009 u111 111) u119 119),Z3596,Z4156⟩,⟨(R u82 Z1011 82),Z2235,(R Z3902 u93 93),(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1180 u95 95) u119 119),(R u110 (R u109 Z2356 109) 110),Z3928⟩,⟨Z406,Z1433,Z2753,Z4010⟩,⟨Z645,(R Z1796 u97 97),(R u63 (R u61 Z3128 61) 63),Z4091⟩,⟨Z820,Z2053,Z3706,Z820⟩⟩,⟨⟨(R u1 Z207 1),Z1222,(R (R (R Z2458 u46 46) u47 47) u64 64),Z3947⟩,⟨Z486,Z1510,Z2904,(R Z4028 u23 23)⟩,⟨Z718,(R Z1877 u45 45),Z3327,Z4116⟩,⟨(R u82 Z901 82),(R u109 Z2103 109),Z3787,(R u82 Z901 82)⟩⟩,⟨⟨Z302,(R u18 Z1297 18),(R u98 (R u82 Z2586 82) 98),Z3966⟩,⟨Z541,(R (R Z1631 u31 31) u64 64),Z2965,Z4046⟩,⟨Z779,(R u98 Z1943 98),Z3489,Z4142⟩,⟨Z961,(R (R Z2195 u47 47) u59 59),Z3864,Z961⟩⟩,⟨⟨Z345,(R (R Z1366 u31 31) u59 59),Z2680,Z3984⟩,⟨Z588,(R u98 Z1737 98),(R u127 (R u123 Z3057 123) 127),(R Z4064 u93 93)⟩,⟨Z795,Z2019,Z3616,Z4160⟩,⟨(R Z1070 u93 93),Z2253,Z3907,(R Z1070 u93 93)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
