import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 3408255) (lf 141838208024582) (lf 141838208024582)) (lf 11879686315) (lf 101553901350691461298487368) (lf 13577380161132188794928)) (node (node (lf 97317584773261) (lf 133053390143546) (lf 97317584773261) (lf 97317584773261)) (lf 12416622771) (lf 8120967257) (lf 16712016089)) (node (lf 10404224881745549475850) (lf 102816283967642) (lf 139103053766861) (lf 3326245)) (node (lf 1482921) (lf 50033081294923) (lf 66528037642343) (lf 3318163))) (node (node (node (lf 891803995751907463) (lf 131951059927056) (lf 891803995751907463) (lf 891803995751907463)) (lf 11142112669538808283150) (lf 132506252353681) (lf 1666395641519816754)) (node (node (lf 12013723795) (lf 131955220676686) (lf 12013723795) (lf 12013723795)) (lf 11437260579666835947558) (lf 136904298930377) (lf 139104664527037)) (node (lf 120409073868939) (lf 139100905906333) (lf 6510338127) (lf 3408183)) (node (lf 127005875364007) (lf 129207314768011) (lf 1080992019110232232) (lf 3539303))) (node (node (node (lf 2885902347) (lf 138548666662936) (lf 2885902347) (lf 2885902347)) (lf 132503030833297) (lf 133055135768722) (lf 13724936101522781667380)) (node (node (lf 3691192343) (lf 131956831289446) (lf 3691192343) (lf 3691192343)) (lf 31339772715033) (lf 121510733439179) (lf 8658034801)) (node (lf 8117288054694580748428) (lf 5302198343) (lf 123709890896033) (lf 3178821)) (node (lf 12416524425) (lf 14832771277) (lf 129207784521898) (lf 3375473))) (node (node (node (lf 918828892453732493) (lf 138550143057966) (lf 918828892453732493) (lf 918828892453732493)) (lf 102816485367955) (lf 14832803989) (lf 1990887)) (node (lf 119307817394327) (lf 1531963) (lf 51133398294557) (lf 3383707)) (node (lf 53328528744465) (lf 7047028807) (lf 1892455) (lf 3162451)) (node (lf 102815948431499) (lf 13960339658) (lf 132507057627309) (lf 3309941)))) (node (node (node (node (lf 9799024774) (lf 3539327) (lf 9799024774) (lf 9799024774)) (lf 11879686285) (lf 123709085573321) (lf 132507057660081)) (node (node (lf 936845490254913676) (lf 1785946) (lf 936845490254913676) (lf 936845490254913676)) (lf 12685090997) (lf 8120901657) (lf 1121530463204868280)) (node (lf 14698127515) (lf 33539064438813) (lf 123709890928797) (lf 3309867)) (node (lf 30239724216359) (lf 50033081278475) (lf 66528037642313) (lf 3473761))) (node (node (node (lf 110511187370119) (lf 85772107743256) (lf 110511187370119) (lf 110511187370119)) (lf 11812593834) (lf 1728595) (lf 16443662515)) (node (node (lf 14161436819) (lf 126458467762266) (lf 14161436819) (lf 14161436819)) (lf 101717107957927) (lf 1117015867454554312) (lf 139104597409980)) (node (lf 51129505521691) (lf 4228341807) (lf 1843297) (lf 3522871)) (node (lf 1035927981128999046) (lf 1053962173398212746) (lf 59930565173323) (lf 3342697))) (node (node (node (lf 13624254603) (lf 113260167282716) (lf 13624254603) (lf 13624254603)) (lf 1080961229026328720) (lf 7852433491) (lf 139104664576181)) (node (node (lf 10268893319) (lf 136355146301546) (lf 10268893319) (lf 10268893319)) (lf 66524279021593) (lf 120960977617098) (lf 3187075)) (node (lf 8117414157133615890572) (lf 56630151012359) (lf 123709823844512) (lf 3293509)) (node (lf 32438747504683) (lf 15906480269) (lf 68727060930637) (lf 3482023))) (node (node (node (lf 43433863553039) (lf 119858981978166) (lf 43433863553039) (lf 43433863553039)) (lf 837769598330101906) (lf 5973368855) (lf 2039929)) (node (lf 7969822190145161576596) (lf 11584834534455804051482) (lf 68725987057749) (lf 3244315)) (node (lf 15100813469) (lf 7047159881) (lf 1612345848116297798) (lf 3424599)) (node (lf 129204361715851) (lf 53331750412365) (lf 1135039063399170220) (lf 3408249)))) (node (node (node (node (lf 4764852231) (lf 100065222246416) (lf 4764852231) (lf 4764852231)) (lf 15906218125) (lf 123709085573265) (lf 132506990543024)) (node (node (lf 5570224147) (lf 1966192) (lf 5570224147) (lf 5570224147)) (lf 16443220149) (lf 66526963769417) (lf 68727329235005)) (node (lf 120407060603019) (lf 68723570745373) (lf 139103053717661) (lf 3408175)) (node (lf 56628540137479) (lf 12175328519691929477130) (lf 13282196226605859799080) (lf 3162467))) (node (node (node (lf 900812294115631238) (lf 113259898847256) (lf 900812294115631238) (lf 900812294115631238)) (lf 62125695688749) (lf 7718264915) (lf 2007157)) (node (node (lf 86321931657363) (lf 138553095848026) (lf 86321931657363) (lf 86321931657363)) (lf 100617327796375) (lf 1794139) (lf 1139544861982818492)) (node (lf 85837127537679366701088780) (lf 696393) (lf 53332287299617) (lf 3440955)) (node (lf 3825606697) (lf 7315497035) (lf 1630362445917274154) (lf 3457387))) (node (node (node (lf 909820593553113227) (lf 131951865233436) (lf 909820593553113227) (lf 909820593553113227)) (lf 32439284441139) (lf 14564368595) (lf 139104664330421)) (node (node (lf 819738705199775878) (lf 138554572243056) (lf 819738705199775878) (lf 819738705199775878)) (lf 101717107875993) (lf 990912328639266970) (lf 3293443)) (node (lf 10738679958) (lf 113812943986823) (lf 63229100089443) (lf 3342667)) (node (lf 58827831894059) (lf 44535523139599) (lf 13429788193594314162220) (lf 3391859))) (node (node (node (lf 1187857) (lf 136351656640566) (lf 1187857) (lf 1187857)) (lf 1482805) (lf 1540282755513466902) (lf 70926621024345)) (node (lf 1269787) (lf 103916399648939) (lf 68725718491165) (lf 3211553)) (node (lf 123705863938201) (lf 15638012103) (lf 15638257891) (lf 3178841)) (node (lf 1053944578930204810) (lf 62128917192783) (lf 62129722695729) (lf 3187075)))) (node (node (node (node (lf 13355786375) (lf 119856431841296) (lf 13355786375) (lf 13355786375)) (lf 25841409253391) (lf 132505178579089) (lf 64329148555347)) (node (node (lf 10403094675) (lf 119860592590926) (lf 10403094675) (lf 10403094675)) (lf 31339772796951) (lf 103972048137830297449857048) (lf 14020102025498824769596)) (node (lf 12550627467) (lf 103916399599773) (lf 9298167940976811278492) (lf 3522863)) (node (lf 96218610196615) (lf 120410282221707) (lf 136905372803273) (lf 3408231))) (node (node (node (lf 2885787659) (lf 128653061865496) (lf 2885787659) (lf 2885787659)) (lf 132503030849709) (lf 133605361361107) (lf 68727329415253)) (node (node (lf 954862087519248530) (lf 133055940280416) (lf 954862087519248530) (lf 954862087519248530)) (lf 828762948696850582) (lf 12765570287955625001034) (lf 210015311609918)) (node (lf 121506840682651) (lf 1745097) (lf 106390194929471084095471648) (lf 3309885)) (node (lf 12416524455) (lf 14027432139) (lf 129207851638955) (lf 3244397))) (node (node (node (lf 774704907479523466) (lf 1425454) (lf 774704907479523466) (lf 774704907479523466)) (lf 63225878437907) (lf 14832836821) (lf 1135043461982617780)) (node (lf 84628054252200188107210772) (lf 136901614182553) (lf 53332555817037) (lf 3449251)) (node (lf 1318945) (lf 113263121064070) (lf 133606435250403) (lf 3457359)) (node (lf 10994736874783114616842) (lf 12322848423038629232654) (lf 139104127639757) (lf 3539315))) (node (node (node (lf 44533509398543) (lf 123157785346106) (lf 44533509398543) (lf 44533509398543)) (lf 4094107701) (lf 6510288981) (lf 13872528070709319761976)) (node (lf 50029725442059) (lf 846779546229620890) (lf 139103322218715) (lf 3195173)) (node (lf 368681) (lf 15638143177) (lf 127008828350631) (lf 3473755)) (node (lf 4094042157) (lf 53331750395921) (lf 62129454063665) (lf 3416479))))) (node (node (node (node (node (lf 1138823) (lf 3441023) (lf 1138823) (lf 1138823)) (lf 12684992683) (lf 123709085573325) (lf 13577380161131920359472)) (node (node (lf 114910844690577) (lf 136351925076026) (lf 114910844690577) (lf 114910844690577)) (lf 12685058227) (lf 6510288921) (lf 16711884985)) (node (lf 10537361555) (lf 1548349) (lf 121510733389981) (lf 3211559)) (node (lf 1482925) (lf 58829174317131) (lf 62129454243913) (lf 3375457))) (node (node (node (lf 13745036271623) (lf 133050571571216) (lf 13745036271623) (lf 13745036271623)) (lf 97318524510375) (lf 8265082710607389065360) (lf 1666395641519685682)) (node (node (lf 14161207443) (lf 136353267253326) (lf 14161207443) (lf 14161207443)) (lf 11437260579666835947542) (lf 123709622395033) (lf 139104664395965)) (node (lf 8043618171440365453450) (lf 851282596235411612) (lf 778331) (lf 3424567)) (node (lf 127005338427527) (lf 981897982156300426) (lf 1117020816129196200) (lf 3211625))) (node (node (node (lf 5033385995) (lf 95667980976156) (lf 5033385995) (lf 5033385995)) (lf 132503030800529) (lf 1089990970819895442) (lf 13724936103172250435636)) (node (node (lf 3691175955) (lf 133056342933606) (lf 3691175955) (lf 3691175955)) (lf 66524279136297) (lf 121510733439131) (lf 8658034785)) (node (lf 8117414157133615939732) (lf 56630151028807) (lf 123709622460577) (lf 3195205)) (node (lf 15637881001) (lf 15906513101) (lf 1941613) (lf 3408241))) (node (node (node (lf 43431850270731) (lf 102266795671606) (lf 43431850270731) (lf 43431850270731)) (lf 133603213615283) (lf 16443416725) (lf 1990839)) (node (lf 101715631349897) (lf 33539064487963) (lf 68725718605901) (lf 3211535)) (node (lf 1297054836503805968) (lf 4899528713) (lf 57731273482311) (lf 3375445)) (node (lf 129205167038635) (lf 13960339654) (lf 139104127393965) (lf 3342709)))) (node (node (node (node (lf 1105927) (lf 83572547584016) (lf 1105927) (lf 1105927)) (lf 15906250925) (lf 132505178595529) (lf 132506789224625)) (node (node (lf 936845490254913672) (lf 1835104) (lf 936845490254913672) (lf 936845490254913672)) (lf 12416622741) (lf 66526963769429) (lf 2072701)) (node (lf 102814874558611) (lf 68723570860077) (lf 139103322218701) (lf 3326251)) (node (lf 30239724199943) (lf 58829174300683) (lf 66528037642281) (lf 3490145))) (node (node (node (lf 92919001391241) (lf 100065759117336) (lf 92919001391241) (lf 92919001391241)) (lf 11812593830) (lf 6107603027) (lf 134706483716275)) (node (node (lf 7748434236364146507923) (lf 128657491050586) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12416639155) (lf 1117015867454554264) (lf 139104597278908)) (node (lf 51129237069837) (lf 4228309039) (lf 53332555800609) (lf 3211577)) (node (lf 1035927981531652230) (lf 1679437) (lf 59930564976683) (lf 3359083))) (node (node (node (lf 11476885643) (lf 119857237147676) (lf 11476885643) (lf 11476885643)) (lf 1080961229026295952) (lf 7852466261) (lf 139104933028053)) (node (node (lf 12282175639) (lf 138554169589866) (lf 12282175639) (lf 12282175639)) (lf 11511308765289616048152) (lf 990912328639266970) (lf 3195139)) (node (lf 10805797015) (lf 6912794631) (lf 123709823778976) (lf 3342661)) (node (lf 58827026571307) (lf 8707854109071898132620) (lf 68727060930605) (lf 3506545))) (node (node (node (lf 43433863536651) (lf 123157516910646) (lf 43433863536651) (lf 43433863536651)) (lf 1089973376620331187) (lf 5973270551) (lf 70926621122649)) (node (lf 7969822186296669536392) (lf 11584834534455803985946) (lf 53332555767837) (lf 3391773)) (node (lf 10805780625) (lf 7047028745) (lf 1612345848116297766) (lf 3473751)) (node (lf 129205167022219) (lf 44535523155985) (lf 1974385) (lf 3424633)))) (node (node (node (node (lf 2617434119) (lf 102264245534736) (lf 2617434119) (lf 2617434119)) (lf 8707709976289488486540) (lf 132505178595473) (lf 132506722107568)) (node (node (lf 3422773267) (lf 1982578) (lf 3422773267) (lf 3422773267)) (lf 16443154581) (lf 53332287234073) (lf 68726792364093)) (node (lf 120409073885339) (lf 11658900734476825231388) (lf 139103053652125) (lf 3440943)) (node (lf 10846928735012546469894) (lf 120410416455883) (lf 136905372803303) (lf 3309923))) (node (node (node (lf 900812294652502150) (lf 119856968712216) (lf 900812294652502150) (lf 900812294652502150)) (lf 62125695688745) (lf 6107586579) (lf 68727597867123)) (node (node (lf 99516339626131) (lf 126458870415456) (lf 99516339626131) (lf 99516339626131)) (lf 12282388647) (lf 51133398278219) (lf 1056863)) (node (lf 85837127663781805736280076) (lf 696397) (lf 106390194929471084095537232) (lf 3473723)) (node (lf 7046832169) (lf 6241787981) (lf 1630361895557480490) (lf 3506539))) (node (node (node (lf 42333143965709) (lf 136349911810076) (lf 42333143965709) (lf 42333143965709)) (lf 63225475784723) (lf 14832804051) (lf 1135043461982863540)) (node (node (lf 1253401) (lf 136355683172466) (lf 1253401) (lf 1253401)) (lf 136901614297257) (lf 120410617757850) (lf 3326211)) (node (lf 1310874) (lf 127007083520135) (lf 194620672491619) (lf 3359055)) (node (lf 58827026554891) (lf 12322848423588720623686) (lf 139104396091627) (lf 3424627))) (node (node (node (lf 44531361898509) (lf 1523770) (lf 44531361898509) (lf 44531361898509)) (lf 3825639475) (lf 1540282755513368598) (lf 13872528070710125199448)) (node (lf 32437539397651) (lf 103916399648923) (lf 105181121517887267174711324) (lf 3277089)) (node (lf 123705863938193) (lf 14564335817) (lf 15638257831) (lf 3359067)) (node (lf 1053944579064422538) (lf 53331750412305) (lf 70926084186193) (lf 3219847)))) (node (node (node (node (lf 11208417415) (lf 123154966773776) (lf 11208417415) (lf 11208417415)) (lf 11142112670088899674150) (lf 132506252353737) (lf 64329148424243)) (node (node (lf 12013707411) (lf 123159127523406) (lf 12013707411) (lf 12013707411)) (lf 34638307680295) (lf 136904298930389) (lf 14020102025498287898684)) (node (lf 14698111115) (lf 139100906021037) (lf 9298154428528259072156) (lf 3162419)) (node (lf 127005338443943) (lf 129207314800843) (lf 136905372803241) (lf 3424615))) (node (node (node (lf 1812062219) (lf 131951596797976) (lf 1812062219) (lf 1812062219)) (lf 97318524493969) (lf 120410819158163) (lf 68727329415221)) (node (node (lf 1237015) (lf 136354475212896) (lf 1237015) (lf 1237015)) (lf 1515577) (lf 12765570287955625000986) (lf 8658067577)) (node (lf 121506572230805) (lf 1745101) (lf 106390194929471083827036192) (lf 3162431)) (node (lf 15637749927) (lf 14832738507) (lf 129758144512202) (lf 3309933))) (node (node (node (lf 918820095555379338) (lf 123156980039726) (lf 918820095555379338) (lf 918820095555379338)) (lf 11289668611578937106450) (lf 16443449557) (lf 2040051)) (node (lf 84628054252200188107210760) (lf 833265998702641304) (lf 68725987057755) (lf 3482023)) (node (lf 18143888220177) (lf 126457260597382) (lf 15705358563) (lf 3490127)) (node (lf 102816082665643) (lf 114912858300615) (lf 139104127639725) (lf 3178869))) (node (node (node (lf 44533509529617) (lf 126456320278586) (lf 44533509529617) (lf 44533509529617)) (lf 3825639445) (lf 8120901717) (lf 16712114409)) (node (lf 50031738724379) (lf 103366643826858) (lf 123709890977949) (lf 3227941)) (node (lf 434217) (lf 14564270217) (lf 15503777959) (lf 3490139)) (node (lf 7315267629) (lf 62128917192777) (lf 13577380161132188991568) (lf 3441021))))) (node (node (node (node (node (lf 1204359) (lf 3473791) (lf 1204359) (lf 1204359)) (lf 15906218155) (lf 132505178595533) (lf 132507057856721)) (node (node (lf 936836693155217544) (lf 138550948364346) (lf 936836693155217544) (lf 936836693155217544)) (lf 12148170901) (lf 8120901705) (lf 136905641238745)) (node (lf 10537361547) (lf 33539064504349) (lf 139103053766813) (lf 3309863)) (node (lf 12081004712) (lf 58829979623499) (lf 66527500755017) (lf 3408225))) (node (node (node (lf 40133852274697) (lf 136349106503696) (lf 40133852274697) (lf 40133852274697)) (lf 96768768688294) (lf 8855378520966094717072) (lf 1666395090623021106)) (node (node (lf 12013756563) (lf 138552290541646) (lf 12013756563) (lf 12013756563)) (lf 11437260579666835849238) (lf 136904298930329) (lf 139104127525053)) (node (lf 1286173) (lf 1135011022027194524) (lf 6376087631) (lf 3473719)) (node (lf 127005875298439) (lf 1053955576194228362) (lf 1117024664621220008) (lf 3260777))) (node (node (node (lf 10403029131) (lf 102265050841116) (lf 10403029131) (lf 10403029131)) (lf 797232803100295312) (lf 133055538421906) (lf 139104933028083)) (node (node (lf 3691175943) (lf 136354877866086) (lf 3691175943) (lf 3691175943)) (lf 66524279136281) (lf 121510733373595) (lf 8657969249)) (node (lf 8117414157133615939724) (lf 6912860231) (lf 123709823844560) (lf 3227973)) (node (lf 8560118009301034123400) (lf 14027432077) (lf 68727060930667) (lf 3441009))) (node (node (node (lf 25839664226311) (lf 1490998) (lf 25839664226311) (lf 25839664226311)) (lf 102816619585683) (lf 9003002018649834406036) (lf 1892535)) (node (lf 6789122479188201341064) (lf 32439015923739) (lf 51133398229021) (lf 3522833)) (node (lf 10805813401) (lf 5973352521) (lf 57731273482279) (lf 3359063)) (node (lf 102816082649227) (lf 13893189830) (lf 1080994218401956012) (lf 3252619)))) (node (node (node (node (lf 1543626759) (lf 85771570872336) (lf 1543626759) (lf 1543626759)) (lf 12684992653) (lf 114912858284177) (lf 132506990739664)) (node (node (lf 1812127763) (lf 1884262) (lf 1812127763) (lf 1812127763)) (lf 16443187381) (lf 53332287332377) (lf 68727329366109)) (node (lf 120407060603027) (lf 68723570860061) (lf 123709890863261) (lf 3457325)) (node (lf 56628540203047) (lf 58829979607051) (lf 13282160193960348811304) (lf 3514795))) (node (node (node (lf 110512261177481) (lf 102264782405656) (lf 110512261177481) (lf 110512261177481)) (lf 11745444006) (lf 7718215763) (lf 16309313715)) (node (node (lf 15944596496403) (lf 131956025983066) (lf 15944596496403) (lf 15944596496403)) (lf 12416639143) (lf 1117012018828214424) (lf 139104060407996)) (node (lf 51131384569883) (lf 1432179320012849198) (lf 53332555735073) (lf 3359035)) (node (lf 3825541159) (lf 5436448843) (lf 1630362445917470794) (lf 3391851))) (node (node (node (lf 13624369291) (lf 123155772080156) (lf 13624369291) (lf 13624369291)) (lf 1080961228892078224) (lf 7852499029) (lf 139104933028021)) (node (node (lf 12282159251) (lf 133057014022256) (lf 12282159251) (lf 12282159251)) (lf 101717107974297) (lf 120960977617050) (lf 3227907)) (node (lf 10738679958) (lf 12027736546106405347334) (lf 123709555343520) (lf 3162439)) (node (lf 58827831877675) (lf 1695823) (lf 13429734148749316948012) (lf 3539313))) (node (node (node (lf 43433863536647) (lf 126456051843126) (lf 43433863536647) (lf 43433863536647)) (lf 1089971177462849682) (lf 5570617367) (lf 66528306077785)) (node (lf 7969822190145161576584) (lf 11584825526706189451290) (lf 68725987057741) (lf 3522845)) (node (lf 15100813465) (lf 14027399367) (lf 1612345848116068390) (lf 3490135)) (node (lf 837765199746654346) (lf 53331750412361) (lf 70926084186217) (lf 3449251)))) (node (node (node (node (lf 4764917767) (lf 1179664) (lf 4764917767) (lf 4764917767)) (lf 1433647) (lf 132506252353741) (lf 1085497268139327664)) (node (node (lf 5570256915) (lf 2031736) (lf 5570256915) (lf 5570256915)) (lf 1499191) (lf 66526963769369) (lf 14020102025498824900700)) (node (lf 12550627475) (lf 103916399665309) (lf 8265136760400524181660) (lf 3457327)) (node (lf 10847144907794660253702) (lf 129206509478091) (lf 132506789404873) (lf 3342691))) (node (node (node (lf 900812294652559497) (lf 123155503644696) (lf 900812294652559497) (lf 900812294652559497)) (lf 62125695688721) (lf 7718199315) (lf 66528306159701)) (node (node (lf 810733705035423890) (lf 128657893703776) (lf 810733705035423890) (lf 810733705035423890)) (lf 12282388631) (lf 51133398278171) (lf 1056831)) (node (lf 88521223397517) (lf 178126521466952) (lf 106389051217826615441096736) (lf 3506491)) (node (lf 7046897705) (lf 7315529805) (lf 130307900334283) (lf 3539307))) (node (node (node (lf 95117487743115) (lf 138548935098396) (lf 95117487743115) (lf 95117487743115)) (lf 32439284424723) (lf 16443416787) (lf 1117027414004367540)) (node (node (lf 48929945346069) (lf 138555109113976) (lf 48929945346069) (lf 48929945346069)) (lf 136901614297241) (lf 1810525) (lf 3350935)) (node (lf 1310870) (lf 127007486173319) (lf 194621209362531) (lf 3408207)) (node (lf 58827831861259) (lf 12322848423588720623630) (lf 132507057873101) (lf 3473779))) (node (node (node (lf 26940249612303) (lf 113262180548666) (lf 26940249612303) (lf 26940249612303)) (lf 4094074931) (lf 1540282755110715414) (lf 13872528070710125199416)) (node (lf 50029725442067) (lf 103916399583387) (lf 123709890978005) (lf 3293473)) (node (lf 123705863905425) (lf 15638077641) (lf 15504007367) (lf 3391835)) (node (lf 3020251149) (lf 62127843434513) (lf 62129722499121) (lf 3375485)))) (node (node (node (node (lf 13355901063) (lf 126453501706256) (lf 13355901063) (lf 13355901063)) (lf 11142112670088899674126) (lf 123709085524113) (lf 63228563054643)) (node (node (lf 14161191059) (lf 126457662455886) (lf 14161191059) (lf 14161191059)) (lf 30239992635415) (lf 123709622493337) (lf 14020088509751603462204)) (node (lf 14698373275) (lf 139100906021021) (lf 6510338139) (lf 3309875)) (node (lf 127004935774343) (lf 120410416439435) (lf 132506789159081) (lf 3457383))) (node (node (node (lf 2885804043) (lf 133051108442136) (lf 2885804043) (lf 2885804043)) (lf 132503030849705) (lf 133605361344659) (lf 68727597867093)) (node (node (lf 1677910035) (lf 138553498501216) (lf 1677910035) (lf 1677910035)) (lf 31339772813337) (lf 12765570287955624935450) (lf 8658067569)) (node (lf 103914654638229) (lf 14228750536) (lf 123709890961617) (lf 3350935)) (node (lf 12416589993) (lf 15906480331) (lf 129758144512170) (lf 3342701))) (node (node (node (lf 918828891648401546) (lf 131953073193006) (lf 918828891648401546) (lf 918828891648401546)) (lf 102816619602099) (lf 14564368533) (lf 2040039)) (node (lf 119307280507029) (lf 1116994424628740264) (lf 53332555816989) (lf 3514795)) (node (lf 53328528777241) (lf 1646665) (lf 16242229475) (lf 3539279)) (node (lf 96218878664843) (lf 114363102478534) (lf 139104396091597) (lf 3195253))) (node (node (node (lf 82209907356971112272592904) (lf 128655343566906) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 7852204085) (lf 5973385241) (lf 16712114393)) (node (lf 50031738707987) (lf 103366643826842) (lf 139103053766869) (lf 3260709)) (node (lf 160532187676712) (lf 8560262142083443769480) (lf 1044962122311188646) (lf 3539291)) (node (lf 7315365933) (lf 53331750363153) (lf 13577380161132188991536) (lf 3359103))))) (node (node (node (node (node (lf 1204363) (lf 3506559) (lf 1204363) (lf 1204363)) (lf 12685025453) (lf 114912858316945) (lf 132507057856689)) (node (node (lf 936845489248239752) (lf 1687630) (lf 936845489248239752) (lf 936845489248239752)) (lf 16443154611) (lf 5973286937) (lf 136905641238713)) (node (lf 12550643867) (lf 68723570860085) (lf 139103322218709) (lf 3244331)) (node (lf 1368103) (lf 58829979639883) (lf 66527500754985) (lf 3440993))) (node (node (node (lf 84122371432583) (lf 138548129792016) (lf 84122371432583) (lf 84122371432583)) (lf 96768768688294) (lf 8855446076609772716176) (lf 16443662547)) (node (node (lf 14161240211) (lf 123159932829786) (lf 14161240211) (lf 14161240211)) (lf 11437260579116744491030) (lf 136903761928345) (lf 139104597410012)) (node (lf 33537319477275) (lf 4228341815) (lf 778319) (lf 3506487)) (node (lf 1035923583082487942) (lf 1053962173263995018) (lf 1925227) (lf 3309929))) (node (node (node (lf 11476770955) (lf 1277980) (lf 11476770955) (lf 11476770955)) (lf 1080961229026328744) (lf 1744981) (lf 139104664576213)) (node (node (lf 10268893331) (lf 138553901154406) (lf 10268893331) (lf 10268893331)) (lf 66524279119897) (lf 120410684874907) (lf 3162371)) (node (lf 8117414155484147122316) (lf 5302181895) (lf 1013430876934635680) (lf 3260741)) (node (lf 1400875) (lf 15906611405) (lf 68726792478765) (lf 3457393))) (node (node (node (lf 43431850270727) (lf 113261912113206) (lf 43431850270727) (lf 43431850270727)) (lf 133603213598867) (lf 5973368903) (lf 136355684073654)) (node (lf 7969714099905612644488) (lf 11584834534455804051498) (lf 68725718605853) (lf 3522841)) (node (lf 10805813393) (lf 7047094345) (lf 57731273252903) (lf 3408215)) (node (lf 129205167055019) (lf 1712209) (lf 1135037413930401964) (lf 3375481)))) (node (node (node (node (lf 2617368583) (lf 95667175669776) (lf 2617368583) (lf 2617368583)) (lf 15906349229) (lf 132506252353743) (lf 132506990739632)) (node (node (lf 3422740499) (lf 1917034) (lf 3422740499) (lf 3422740499)) (lf 12685058197) (lf 66526426865689) (lf 68727329366077)) (node (lf 102814874558603) (lf 68723570810909) (lf 139103322218653) (lf 3359023)) (node (lf 56628003266567) (lf 12175328513094859710474) (lf 13282196222757367775272) (lf 3539297))) (node (node (node (lf 110512261243017) (lf 1245208) (lf 110512261243017) (lf 110512261243017)) (lf 1450033) (lf 63227623530515) (lf 1099011914909499570)) (node (node (lf 46731190542357) (lf 136354072559706) (lf 46731190542357) (lf 46731190542357)) (lf 12416639127) (lf 1117015867454455960) (lf 1139544861982818492)) (node (lf 51131384602653) (lf 630857) (lf 70925010280529) (lf 3391803)) (node (lf 7046766631) (lf 6241755211) (lf 1630362445917470762) (lf 3441003))) (node (node (node (lf 13624500363) (lf 128653330300956) (lf 13624500363) (lf 13624500363)) (lf 1466419) (lf 102762974726248130400632852) (lf 136905641074869)) (node (node (lf 12282159239) (lf 136355548954736) (lf 12282159239) (lf 12282159239)) (lf 136901614297269) (lf 120960977551514) (lf 3260675)) (node (lf 10738679958) (lf 127007486189767) (lf 1859683) (lf 3162443)) (node (lf 32438747488267) (lf 44535523139655) (lf 13429788191944845393964) (lf 3359091))) (node (node (node (lf 9961593089371192508422) (lf 131953610063926) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 1089973376486105234) (lf 1540282755513466950) (lf 66528306077753)) (node (lf 7969822190145161560200) (lf 11584834533905444192282) (lf 68725987057693) (lf 3178785)) (node (lf 15100813457) (lf 14564270279) (lf 1612345298024710182) (lf 3539287)) (node (lf 1053937981860438154) (lf 44535523123217) (lf 62129722695761) (lf 3539321)))) (node (node (node (node (lf 11208302727) (lf 113259361976336) (lf 11208302727) (lf 11208302727)) (lf 26941189316623) (lf 123709085556881) (lf 1990771)) (node (node (lf 10134659219) (lf 2064508) (lf 10134659219) (lf 10134659219)) (lf 34638441930803) (lf 66526426767385) (lf 14020102025498824900668)) (node (lf 14698111123) (lf 139100906021045) (lf 9298167940976811344028) (lf 3506479)) (node (lf 100617059377319) (lf 129207314784459) (lf 132506789404841) (lf 3359079))) (node (node (node (lf 1138699) (lf 126454038577176) (lf 1138699) (lf 1138699)) (lf 62125695639569) (lf 12470512453668838203410) (lf 66528306159669)) (node (node (lf 954862087250813074) (lf 131956428636256) (lf 954862087250813074) (lf 954862087250813074)) (lf 12282290327) (lf 51133398212635) (lf 778303)) (node (lf 103914654638235) (lf 1679561) (lf 106390194929471084095537184) (lf 3522875)) (node (lf 11879653543) (lf 7315628109) (lf 130307900137643) (lf 3178861))) (node (node (node (lf 95118293082253) (lf 102266258800686) (lf 95118293082253) (lf 95118293082253)) (lf 63225878470707) (lf 14295916693) (lf 1135041812513849524)) (node (lf 48932092846103) (lf 136901614280857) (lf 53332555817045) (lf 3416479)) (node (lf 1261718) (lf 126457663258823) (lf 194621209395299) (lf 3440975)) (node (lf 10994520702001000833034) (lf 12322848423588720590862) (lf 132507057873069) (lf 3506547))) (node (node (node (lf 44532435656719) (lf 119859250413626) (lf 44532435656719) (lf 44532435656719)) (lf 7852171315) (lf 1777753) (lf 13872528070710125068344)) (node (lf 32437539397643) (lf 102816351084699) (lf 123709890977997) (lf 3178789)) (node (lf 1008894837687255184) (lf 14027399305) (lf 15504007335) (lf 3440987)) (node (lf 7315234859) (lf 62128917192781) (lf 70926084153393) (lf 3391869)))) (node (node (node (node (lf 13356032135) (lf 128652524994576) (lf 13356032135) (lf 13356032135)) (lf 11142112670088899641358) (lf 132505178546321) (lf 1666395641519816786)) (node (node (lf 10403111059) (lf 128656685744206) (lf 10403111059) (lf 10403111059)) (lf 34638307581975) (lf 136903762026649) (lf 139104664527069)) (node (lf 120409073868947) (lf 139100905971869) (lf 794719) (lf 3359031)) (node (lf 100617059360903) (lf 129206509461643) (lf 136904835670185) (lf 3506535))) (node (node (node (lf 5033287691) (lf 136349643374616) (lf 5033287691) (lf 5033287691)) (lf 132503030849681) (lf 119860996235410) (lf 68727597867061)) (node (node (lf 1677910023) (lf 128658296356966) (lf 1677910023) (lf 1677910023)) (lf 66524279136309) (lf 12765570287405265141786) (lf 8658067553)) (node (lf 121508719763613) (lf 1630279) (lf 123709890961569) (lf 3547567)) (node (lf 15637815465) (lf 13758980237) (lf 129758144315562) (lf 3285391))) (node (node (node (lf 918828892453707914) (lf 133052584837166) (lf 918828892453707914) (lf 918828892453707914)) (lf 100617462112403) (lf 16443482325) (lf 2039991)) (node (lf 101715631349911) (lf 1116994424494424216) (lf 68725718605909) (lf 3547567)) (node (lf 53328528777233) (lf 5436416071) (lf 16242262243) (lf 3211601)) (node (lf 129204361732267) (lf 114363102478534) (lf 139104396091565) (lf 3277173))) (node (node (node (lf 82209907429036952849072140) (lf 131953878499386) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 7852236853) (lf 6510288969) (lf 16712114361)) (node (lf 50031738707979) (lf 103366643761306) (lf 121510733455517) (lf 3309861)) (node (lf 1417385) (lf 1663051) (lf 1908841) (lf 3244381)) (node (lf 90673421238059478307651596) (lf 62128917192721) (lf 13577312604388730732592) (lf 3383707))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x235e40a823510b1 0x23661f8852107a5 0xf8246dc3730679 0x180a46ec3e506da) (w 0x1ffc3cb48df91ae 0x23863f687128f2f 0x238e45985811175 0x20ea472c495106d)) (q (w 0x239e46788b7092a 0x239646288e51165 0x1f12474c7ed0fd5 0x180c475c7eb0fda) (w 0x23be3ff870e91db 0x1fac478c7ed0f0d 0x23d62c0867291e7 0x1b7447bc8070d71))) (q (q (w 0x1b843fe86b891f3 0x1f9a47ec7e711f7 0x1ffc3c148ff8ffe 0x1e0c3ff87fc9203) (w 0x241629d89038d72 0x23d42b487970fcd 0x1ffc39649078b02 0x2072485c7831213)) (q (w 0x1bfa486c8c107fe 0xcd40be87490f02 0x244647e8676921f 0x15bc489c6db0f39) (w 0x245e47e88f4922b 0x132247fc8ff0e3d 0xee446d49198736 0x1f0248ec3e31237)))) (q (q (q (w 0x24863fe891f8ffe 0x248e2c086b90c06 0x101e203840d0679 0x173c3a287e50f71) (w 0x79c11645cf866a 0x249e0c6821a924b 0x2022476c8ed11e9 0xf8a494c6b90dbe)) (q (w 0x3240aa492b867e 0x24be1948858925b 0x237a48ec91d07c9 0x74410e48df8b02) (w 0x24ce240853a9263 0x99c004493582b2 0x24de0b7815484cf 0x1a5a38dc7f10e35))) (q (q (w 0x24e635d863f060e 0x8ce119858b0bf9 0x24ee33c88eb0bf9 0x24f610182050d51) (w 0x225a49fc1711115 0x2506444888b09f2 0x246a4a1c5d30c19 0x13342a4854b08a2)) (q (w 0x174c2dd4945899e 0x2526251854c928f 0x252e44b831d10e5 0x25363fb87f90f09) (w 0x1e2a4a7c40f0a99 0x1f243ac49518f1a 0x254e20d854c8eb3 0x1c5c3adc78d0eb5))))) (q (q (q (q (w 0x255636c87228e2f 0x1e0c4abc7ff0ee5 0x1cd636e873492b3 0x1dea4adc7f90e5d) (w 0x1afc44b47358e6a 0x42c087800892bb 0x25864ab87f492bf 0x40c4b1c1050011)) (q (w 0x259e204833c92cb 0x15242a6850b0a0e 0x259e27b896692d3 0x152a401c8030d71) (w 0x127419e850b0806 0x1ca24b5c9690946 0x141c19e49299252 0xe74443496d8a16))) (q (q (w 0x25c636d871492df 0xcf24b9c51f1115 0x25de44389758806 0x45c4bcc11b0011) (w 0x1c7e3ff871e92f7 0x1da236ec6dd0e4d 0x1ffc3b2497d8fda 0x1f324bfc7e70ecb)) (q (w 0x20123e6c6030dbe 0x1c5635c87150f92 0x1b7c38c4981843e 0x26163b7821f1307) (w 0xcf24c3c97d0ead 0x120443849898a02 0x1d943c1498b90d6 0x263e3fc87f6931b)))) (q (q (q (w 0x5f439587f30df1 0x264608c81528e57 0x8b24c9c7410669 0x1b543804995856e) (w 0xe7426746d582fa 0x265e05184cc8e03 0x21cc4ccc9910011 0x267606381509337)) (q (w 0x21cc4cd899f822a 0x268608e81569337 0x4644d1c1150011 0x269e08c8156934b) (w 0x16fa4d4c32b10b1 0x256c39049ab83ce 0x26be15382e9135b 0x14e24d8c39d0011))) (q (q (w 0x1ffc3a949b38a3e 0xf5c4dac7830ea7 0x26e620d896c936f 0x1d9c3bac7f90ee9) (w 0x22524dec4bb1377 0x1e6c2b649bf8d76 0x270e36088949383 0xcf44b684150a95)) (q (w 0x27024e2c8971122 0x1b0c44a49c18db2 0x244c3b549c79116 0x11cc4e5c56d1393) (w 0x1c8e4708722939b 0x8b2470c7ed0ead 0x10c445449cf8342 0x2224218889293a3)))))) (q (q (q (q (q (w 0x27562c0856c93a7 0x2e24ebc5231111 0x4ee04c84610276 0x8a24ecc5511169) (w 0xdd42d149db83ca 0x201a4eec6110c1e 0xde430948078f1a 0x1b6c3e349df86e6)) (q (w 0x22f427388a68f8f 0xf0c2f449e1909a 0xce419d842693c7 0x279e3ff87aa93cb) (w 0x23ac33c49e98fce 0x324063897893d7 0xf8a4f6c15502a6 0x29413649ef86aa))) (q (q (w 0x1f4a4f8c2fb05fe 0x27d639889f38fda 0xf8c1f283b9074d 0x1eae48f87aa93ef) (w 0x184a3e7c7ff0f9d 0xcdc1e187ff8b46 0x54248fc9dd0bce 0xeec1d249f982ca)) (q (w 0xbf24fdc4cd09a6 0x63445449fd84ca 0x279c3fa49ff90d2 0x19e2501c5ad1403) (w 0x1eac2d84a058fce 0x1b643fd47ab8c02 0xbf236cc7eb0d32 0x1fa23f5c2810512)))) (q (q (q (w 0x80c0f747fb931e 0x1b1a503c2fd0602 0x437b8a098fe2 0x18d433b4a0b82fa) (w 0x283e3fc87d0941b 0x1e62508c1d10441 0x225a509c7d10ff2 0x1b1c0004a158c66)) (q (w 0xdb41ad46c78d92 0xf941f086650d93 0x1c1ce80d1142f 0x3340044a198006) (w 0x263c3e14a1b819e 0x287e50c8156943b 0x55a510c01d07c5 0x287a4cbc117132e))) (q (q (w 0x18cc3114a1f8236 0xf9436483e09447 0x289610081f08d93 0x286a513c7f90e21) (w 0x8aa514c0cb143e 0x21ca512c22d144a 0x4742664a2b83a2 0x28be141826c945b)) (q (w 0xbba518c40b0679 0x1cda519c6b704ae 0x18cc34c46df8dbe 0x28d616286768e6f) (w 0x15ba51bc0bb02ad 0x24243fa4a39831a 0x28f636d87249477 0x28fe025804d0b81))))) (q (q (q (q (w 0x7b44f186090455 0xe6c1f24a41840a 0x170452085ba9487 0x18441ba84229483) (w 0x16045024a458c1e 0xffc11a8602948f 0x292e2c086789493 0x1a9a526c5d30b79)) (q (w 0x7c1154a4f8c62 0x294e0f3822894a3 0x1aaa52ac3170309 0x180a52bc6310606) (w 0x26b415049eb93d6 0x29662e986a6935b 0x296e435865f1175 0x7b4352804b099d))) (q (q (w 0x157252ec5c10b76 0x157252fc65d0cb6 0x298e3318a618cca 0x13244c4c4fd1311) (w 0x299e00e800894cb 0x1952534c0a302a1 0x289c3e84a6b88b6 0x289e18d81848fa3)) (q (w 0x170c5274a6d862e 0x47c2664a6f8c3e 0x29ce3e487b094e3 0xa443534a758e66) (w 0x82c1144a778d5a 0x81c1144a79840a 0x29e43568a7b8406 0x29fe0db822894fb)))) (q (q (q (w 0x8b40db801b0351 0x12c1164a818452 0x28f43ce4a83944a 0x1a9c14886548f3b) (w 0x95c1744a3d8d5a 0x2a1e0e885b0950b 0x29d62d88a7505d5 0x1fe43d64a8983a2)) (q (w 0x1a9a546c7211517 0x11542204a8f8c4e 0x19842ad862e9523 0x2a5620583e29527) (w 0x179254bc28704d9 0x31c0044a998c12 0x16ca54ec0c91537 0x170c3564a9f8aa2))) (q (q (w 0x1adc17585b10606 0x1eba3d6c7ad0e5e 0x187c2d687d30fda 0x2a8636f82e68fa7) (w 0x15f2551c5950c19 0x117c3564aa5830e 0x1d043f88760954f 0x2aa62bf85688ec3)) (q (w 0x20ba3a7c7f10e9d 0x25cc0aa8aab82da 0x1c8415180c10176 0x13d44b34aad8d6e) (w 0x2abe2a4854d12cf 0x13e4558c40f0a89 0x2ad655589729567 0x54a55bc39b09a5))))))) (q (q (q (q (q (q (w 0x20cc4168ab9823a 0x2af64d281529577 0x2aec4f68877125a 0x15f255ac523156a) (w 0x8d433386030afe 0x157c19e88570936 0x204c43f85491506 0x1acc08e84c50736)) (q (w 0x10241f283b907ce 0x25cc1f18411081e 0x27c068801d13ae 0x185c3e1815302aa) (w 0x304152818701a6 0xa545568257156a 0x21ca3e1c7210d6e 0xc9242bc889023a))) (q (q (w 0x93454881810d4e 0x15042078a99099a 0x741f283e30726 0x1a243334abb800a) (w 0xdc41a787eb0522 0x13dc1f1833d064a 0x14fc2a084f509f2 0x79c55d80d1132e)) (q (w 0x8ac100887305fa 0x25cc0b78169045a 0x15042674abb82ae 0x281c4394abf87c2) (w 0x286455d8abf0736 0x215c4b981571112 0xa940c387c31433 0x1adc55a80d30182)))) (q (q (q (w 0xa5430b87210a46 0x221c5568257049e 0x1acc52547c38a4e 0x198444a888d0912) (w 0x95c50c4a4b8cb6 0x93c0c38a4b1126 0x20bc06082a3054a 0xa5429186b70e42)) (q (w 0x7ba525c97302da 0xa0c12682ff0456 0xe6c13681810306 0x21cc0ab8abf0142) (w 0x287c0b78a1910ae 0x149c44385231112 0x1a6a42bc97302da 0x280434d4a198b8a))) (q (q (w 0x17140e383030b62 0x13544a0830105fa 0x14a435989970142 0x222408e815712e6) (w 0x28a42f588569403 0x150426684390036 0x741f1840912ee 0xe6c4478a010012)) (q (w 0x5b450f8abf06fe 0x2224439811d02ae 0x25cc29388870a46 0x133c053897890af) (w 0x10241f04a018992 0x280427a84f7067a 0xe6c514c973003e 0x148c4448527110e))))) (q (q (q (q (w 0x149c443839b07ca 0x221a556c5231112 0x2aee2938ab587ca 0x170c2e2860d1121) (w 0x148c5148888957f 0x28a655d8527110e 0x1eb430085c5112d 0x1c4437086d70f82)) (q (w 0x235c0e8821b0e1e 0x1c3e35b86b310b2 0x1a9c35682910309 0x171444b8a7d0f5b) (w 0x9341144ac18b86 0xb1444a4ac383e2 0x196c3f48a4b158b 0x95c3fb88930dae))) (q (q (w 0xc3431889af0d2e 0x29f405a889708ca 0x3045608ac30306 0x1c3c0cf819910ca) (w 0x103c2a1833d1122 0x1acc1f183e70812 0x2ab444781870d6e 0x221c1c9839d06fe)) (q (w 0x3c400f80050a4e 0x5bc51484c7098a 0x4744398109108e 0x20bc291888902ae) (w 0x25cc00d815502da 0x292e35688968333 0xc9417e4a7d8b86 0x2a040bf818103e2)))) (q (q (q (w 0xf8c2bd81ab0352 0x5a426684f90a82 0x54c05180cd0142 0x6644bd800902ae) (w 0x28a41ce8aad12e6 0x148c4448527110e 0x6ae00d81568333 0x1802514c4c702ad)) (q (w 0x5fc1924aad8b8a 0x1fb63f6879a9583 0x25de443840912ed 0xcf2561c4f7099d) (w 0xc344234ac789ee 0x2b2e02581529593 0x15ba566c4590679 0x13dc2644acf8aa2))) (q (q (w 0x2b4e00f83e495a3 0x216256ac1830499 0x17143d54ad7845a 0x179419186ad112e) (w 0x22440bf818111ae 0xf9c204840f006a 0x66435983e30042 0x21cc447885903a2)) (q (w 0x18440df85a295b3 0x171444885a38c1a 0x1b6c3d885b10b86 0x1adc18682eb0e66) (w 0x170c1818a7495b7 0x2b6c44b86a70d56 0xcf42a2849b08b6 0x2b641aa835107b6)))))) (q (q (q (q (q (w 0x223c512885903a2 0x211c1cd839310e6 0x25ec262811d02de 0x221c44480f1009a) (w 0x55c0aa816902da 0x1adc4b985270a46 0xcf21edc37f0332 0x81c1914a7588b6)) (q (w 0x2b6e0b4854a95b3 0xcf256ec4a10679 0x95c4324adf86de 0x2b8e32e889495c3) (w 0x5fc16f4ae5911a 0x2aee1ed8aba85bf 0x17f410d85650b5d 0x1b6c3e087110f62))) (q (q (w 0x1cbc39986e10dae 0xc342e282eb0e5a 0x1b6e0e886b70d66 0x1b6a388c4f5158d) (w 0xbf443946db91ae 0x1cce181830d0e5b 0x18cc3d8c4890ced 0x2ba61f0888695cf)) (q (w 0x2162575c3db0a4e 0x29044478a830db6 0x21cc07881990d16 0x2974126822a8db7) (w 0x83c19185e50302 0x1b6c44b86a70d56 0x10e4446855d1122 0x100c208840f08aa)))) (q (q (q (w 0x221c4bb8355108e 0x280408d811d0212 0x66426484cf0a4e 0x275c5758abb07b6) (w 0x92c0bf824887b7 0xf6c2a081548493 0x223a125c97315d6 0x16b21edc88d0aa2)) (q (w 0x1e7415246db94de 0x7a4116479d8ada 0x28cc4ad87c293af 0x223416286611126) (w 0x126c0c681d1112a 0x2a0c557870f10b2 0xe6c447837f0332 0x286c4328a9d105e))) (q (q (w 0x52c26280f1073a 0x222408e88730496 0x10444bb83e70a46 0x149c443840f1122) (w 0x149c44383e312e6 0x148c444897b003a 0x280c34d470f8496 0x122451a47c38d66)) (q (w 0x196c54988950c62 0x154436b88930fd2 0x2afc34d87c30fee 0x2444680a10e66) (w 0xf8c00e8371069e 0xe6c447837f0d66 0x286c4328a9d105e 0x250426a824b073a))))) (q (q (q (q (w 0x13d419e89770a3e 0x211c29388870726 0x1c3c266897309f6 0x16c236bc5231112) (w 0xdbc1f1473394e6 0x235c0e887aa8f87 0x215c1708a2510b2 0x103c44885c502a6)) (q (w 0x1acc1f183e70822 0x223c1bf89730332 0x34400e870f0736 0x286c54e86d70146) (w 0x22242938887073a 0x17920ccc24b0a46 0x1c3e35586b3841e 0x225c22a87ab8d4e))) (q (q (w 0xf8c0cc8977081e 0x28c26080d1003a 0xe7454e8a1b0dae 0x25cc125839b0726) (w 0x148c4448527110e 0x280400e8ab48333 0x149c29181991112 0x25dc1f0424b8496)) (q (w 0x148c444824b09ea 0x664293888712e6 0x92e20489748333 0x1c6236bc40f07b9) (w 0x1fd434d47198f9a 0x28243a046e18dc2 0x8c3a0c3350002 0x36c05780ad004a)))) (q (q (q (w 0x282a011c15b01b2 0x1962012c25104aa 0xcf2056c6a30522 0xf042a440af8836) (w 0xdcc2a440d98a9a 0x116c35346598a96 0x215e0b781528f9b 0x25d635182910649)) (q (w 0x1462016c02d0679 0x14ea28bc5170676 0x1e343e5451987fe 0x28260b6899e9407) (w 0x1aaa519c39b07b9 0xeec2664a3589f2 0x15e42ae4a4189a6 0x29be319891094bb))) (q (q (w 0x2002549c9030a6d 0x1ae425c8aaf8eea 0x147435f84db1577 0xe041c48740957f) (w 0x2bae10786a68703 0x1334264804d0749 0x2bbe1e385e695db 0x1892578c11d05f9)) (q (w 0x1dca172c5b305ca 0x19ca370c4b90dc2 0x16b23b9c57f0c62 0x164c3094af38b8a) (w 0x11cc4c6853a95eb 0x10cc215874095ef 0x128c24e833c95f3 0x2b7624d8adc95f7)))))))) (q (q (q (q (q (q (q (w 0x2bba057c415015d 0x2bf6309860d0416 0x8b257fc4db0979 0x1341f04a7f94fe) (w 0x200640086b89603 0x2c0e25d89590a6d 0x1dec30f878d0fad 0x23e647c877a960b)) (q (w 0xe3c369873d0ea1 0x17642dd4b078002 0x552585c3951613 0x280c3c54b0d82d6) (w 0x280e08481528f17 0x532494c9290545 0x1b743b6414d82d6 0x201640286b88dbb))) (q (q (w 0x1da63b488f10a6d 0x1db2478c3ed0a75 0x2a4a403c6b9100e 0x8140f64b0f89de) (w 0x2c4e3fc88009623 0x2c5634a87f78fee 0xcd258bc4db1525 0x8142e0474b8e96)) (q (w 0x24042994b198bd2 0x1e343b647fd8ffa 0xbbc36f88088edb 0x1cfc39449018d72) (w 0x30416289288e53 0x2c761f383dc9637 0xf9258fc30d05d1 0xf82590c157003a)))) (q (q (q (w 0x5b44964b23881e 0x2c9e4ac8538964b 0x2ca61e383c30a89 0x15a2490c9210d71) (w 0x25f42384b2b8b02 0x1d1419a4b2d8f0e 0x1cbe589872e8e8b 0x19143534b1385d6)) (q (w 0x2cc61ca83e0965f 0x2b42599c33d0496 0x1d2419a4ad1872e 0x173e0fd85ce8e93) (w 0x164259ac8f30ce5 0x2cde2b4856f035e 0xe023fec7fd0d71 0xcd2219c4330856))) (q (q (w 0x26dc29d47618ec2 0x1dee3c6877a936f 0xba23c6c12109a5 0x13c1d1472f8e5e) (w 0x1e6a59cc5bd0b76 0x141c353479b91c2 0x14e259dc64711c3 0x2abc25d4b3d9206)) (q (w 0x11642a64aaf8d72 0x25b43534b3f8a96 0x2d0e1a283d29683 0x183246cc34511b1) (w 0x61c2b54b458b26 0x2b622f80ac968f 0x2bfa47ac6c111e9 0x1b041194aff8a3a))))) (q (q (q (q (w 0x241e36089068467 0x24d228cc6c50a31 0xc9c4d749358a3e 0x2bde28f8af6935f) (w 0x2c0a58bc51d162d 0x1b440004b038a3a 0x1b4e36980008da3 0x2365c6cb0001)) (q (w 0x1b3c00046cd8d9a 0x1b3e37b817c8003 0x5f237bc6f902f9 0x1bf40be46f98df6) (w 0x5f637f817c8df7 0xcb20ffc70d03fd 0x1d0c19a432d8e76 0xcd63a383348dfb))) (q (q (w 0x1ae2227c763089d 0x1fe437546b99012 0x7fe3e481fe8dd7 0x1b9a372c73f0dc9) (w 0x1cfc37646e78e7e 0x1bfe3f887908ddb 0xcb2386c7f10e99 0x1fcc3ee432d8fe2)) (q (w 0x1b2e3f986ca8e77 0x1bf237bc7f30ded 0x1f9436646fd8fe6 0x1be63f286f88d9b) (w 0x1e9239fc7e50e89 0x1efc00047438f7e 0x1bee3df86fa8003 0x1bd219ac7bf0669)))) (q (q (q (w 0x1e0436846f58f02 0x1d163c087488da3 0x1b4a385c73d0e15 0xf0c54c46d38e7a) (w 0x1d1e36189348e7b 0x2c5a3a4c6c111bd 0x27242b4474d8d7e 0x121423d87448ec7)) (q (w 0x1e4600f80088f03 0x1d523d2c3871685 0x5fc3ff47bf8eea 0x2c7a3e4c5e70416) (w 0x28ec34b47dd81f6 0x1fc61e386108fcb 0x243a3f9c365121d 0xc923fcc5850b0e))) (q (q (w 0x29c50347ff8406 0x24843004809800e 0x19dc4bf847091bf 0x27261c983e0926b) (w 0xf6254cc4290c5d 0x17742d14b17930e 0x2d0e4dd84be963f 0x1834309820b0bcd)) (q (w 0x1c3e38788e08bcf 0x12f2470c10705f9 0x139c07d869b12c2 0x740aa4b49861a) (w 0x2d3649085fa9697 0x51404b828f016d 0x1e5205bc1510282 0x5cc2a541458da6)))))) (q (q (q (q (q (w 0x53a5a7c50d082e 0x140914b518176 0x237e2e288de96a7 0x1ab42cb82070489) (w 0x2d562ee860d0c22 0x2d5e07884290999 0x187c5acc9f30ead 0x2d763df84b896b7)) (q (w 0x11c25afc9610975 0x12ea5b0c4bb1376 0x1a625b1c7d70ef6 0x30449a4b658fee) (w 0x12e43bd879e926b 0x2d9e1c383450ad2 0xc3407d8b5f0d31 0x187c2d4869496bf))) (q (q (w 0xf8a5b4c98f0972 0xe9c5b5c00306b6 0x12ea5b7c3e116db 0x2dc634c87dd0c36) (w 0x16ea5b9c7c70e91 0x11543554b758b86 0x2c6658c85ba96ef 0x24d25bcc0c108e1)) (q (w 0x1b6433b4935858a 0x2dee3a287a68db3 0x187a5bec6d30f51 0x174c59c4b7f941e) (w 0x17343a287ba9703 0x5142a947bb83fa 0x16b4539876a828b 0xe1c1a2855108de)))) (q (q (q (w 0x27a45794b838862 0x27a6319855111ea 0xf825c2c11d099d 0x33c0aa4b87898e) (w 0x2d7e2738b5e9713 0x243a5c5c0bb02a9 0x1eaa5c6c5cb0b92 0x192c3534b8f8c96)) (q (w 0x10a41bf84c89723 0x2e561cd8b189727 0x2dc627380fb16e1 0x1dda5cbc2910d59) (w 0x2c1425c4b9993e6 0x2e6e2bf860c960b 0x16ea55dc3871575 0xfc43fe4b9d8776))) (q (q (w 0x2e7e0da858c8ffb 0x2e8628885130679 0x1b543de4ba38d5a 0x1f3622c87cc8f7b) (w 0x171434a4ba5947a 0x17363dc85cc974f 0x2ea61b8836d0c19 0x2eae30883750c1d)) (q (w 0xd1c239800d07b1 0x19e413e8640975b 0x17745764baf8ce6 0xebc1e94bb18ba6) (w 0x343694bb38766 0x2ed61eb83d3007e 0x11bc2398091086d 0x10de08484cc8123))))) (q (q (q (q (w 0x2e7e3398b9f0ced 0x225dbc29904b5 0x1dfc2794bb98146 0xe5c2dd44f38e7e) (w 0xfc1c8477f8baa 0x173a5ddc3d707a6 0x16042fd8603076e 0xedc1d785ac8b9f)) (q (w 0x1a644a68536876f 0x2e9e3198ba6977b 0x2efe09083a1099d 0x7ba5e0c97f0ce5) (w 0x14da5e1c3010636 0x2e6c2b44b2d965a 0x2f1e1f3860c978b 0xc045e4ca2f05fd))) (q (q (w 0xdcc1bc89429797 0x1ca412782a2979b 0x43e08782fe979f 0x29c2204bd183d6) (w 0xe5c5688bd3899e 0x152a568c33b09ee 0xd142374bd5815e 0x2026054880897af)) (q (w 0x133a5ecc5c90bf5 0x1c0538bdb874a 0x15725eecaed0882 0x174c4a18b390b2a) (w 0x3bc04b80b897bf 0x13fc19e4be181da 0x1c1c0ec44ff8a06 0x1d3c4c945038df2)))) (q (q (q (w 0x177435347079776 0x10a41bf86da9777 0x16ea36dc4cd099e 0x166419e4be38baa) (w 0x13a423c853297cb 0x129c24f833c97cf 0x11641e088da893f 0x2fa62ea860c91b7)) (q (w 0x13225f5c1bd0309 0xe5c5844bd397a6 0x176c18d86ac9613 0x193418b86aa97db) (w 0x200c4f9861e97df 0xa46148865697e3 0x250a5f9c3210d59 0x256425e4bf5815e))) (q (q (w 0xf9c3094bf78a6e 0x2f5e2188bd697f3 0x5425f4c0af17d1 0x201c5eb4bfb81e2) (w 0x2ff62708740900f 0x13225ffc2410c29 0xcf2600c3c7077a 0x177c3544c038782)) (q (w 0xcf42ee8b2e980b 0x302621c8989180f 0x54a5b8c30d16e1 0xe4c5e94c0b82ce) (w 0x303e1448322981b 0x1d3e4c9874f071d 0x187c31282770c85 0x117c22a891884ef))))))) (q (q (q (q (q (q (w 0x2de62418b789823 0xcf25c7cb8f0679 0x14e25c8c9891722 0x1a22609c3ff02be) (w 0x640754c158c62 0x180260bc35b003a 0x541a64c198f16 0x28f21a6c47108de)) (q (w 0xf7260dc33d0bb2 0xe545f14c1d869e 0x24645c384ce97c7 0x23cc29b4b878736) (w 0x307e19c851491e7 0xf82610c61b0545 0xeec5664c2386fe 0x309e1de860c984b))) (q (q (w 0xcf2518c4051461 0x30a62e98bcd0f9a 0x12a619b833b0951 0x30ae1f2804d02a5) (w 0x179a3e4c3bd0f91 0x1f242d14c2d984e 0x23f647e86788f93 0x14ea617c7450fc1)) (q (w 0xf92618c5fb0f16 0x10ec2664c3386aa 0x7560ea85b2986b 0x14ea61bc1030155) (w 0x1db43eb4b35966a 0xcec2ee8a3c9873 0x30f61e1833c9877 0x1aac35383c30d65)))) (q (q (q (w 0x30fe19d85e48d67 0xffc28c878b0c05 0x31061a883e28f17 0x53a621c43108e1) (w 0x10c42374c458206 0x31262c08602988f 0x542625c26705f9 0x10c449a4c4d819a)) (q (w 0x23ec5234c4f8c66 0x12e44dd8474948f 0x314e39a82ea98a3 0x2f4a606c4f71819) (w 0x306a62acadd09ee 0x12844b64c1b92da 0x1e9262bc54d0a96 0x1a9a62cc38716ba))) (q (q (w 0x2dfc3b34c5b8c0a 0xcf41e3860c98bb 0x183434286a698bf 0x95c4d74c618bba) (w 0xcf42288aec935f 0x3196054844098c7 0x1f82633c40315b9 0x82c35447e18da2)) (q (w 0xffc60c851898d3 0x31ae2778bbc9833 0x31b6277815f1779 0x23b2637c0cb02a9) (w 0xa5c12d48ed8b02 0x154c30f8621085e 0x1b5436787950e36 0x18cc36c4297971a))))) (q (q (q (q (w 0x18f45c6471b8d6a 0xefc02e4b8d8c7e 0x162c2c4829698e3 0x23d4188830f061a) (w 0x2e9c34a86770ce6 0x1f3c35a86330d32 0x23a43c2898f0f06 0x3ec25d42978f0e)) (q (w 0xc464818518861f 0xbfa2c4c1e90b7d 0x40c004490383ca 0x31d60f3830098e7) (w 0xc0263bc04b0011 0x12545494c7983d6 0x1434284833c98f7 0x31fe08e84d298fb))) (q (q (w 0x320617f82830601 0x2c0a641c5070d59 0x15cc1124c8589ba 0x322618e86ac990f) (w 0x8a2645c1e705fd 0x32360f389ab0c12 0x8a2647c60b0455 0x31c0ab4c918472)) (q (w 0x15cc6474c93822e 0x323e228843e8ae7 0x325653f81a90459 0x26f264bc2830d55) (w 0x8b24decc470862 0x11645634c99803e 0x133c05384c8958f 0x126c5f48adc9937)))) (q (q (q (w 0x41c0b4815297d3 0x156c3178666993b 0x28163b28a04993f 0x256629b89590971) (w 0x2c5c5eb4ca189ba 0x2d0c5eb4b17868a 0x26ec2374b438862 0xef41d149bb897e)) (q (w 0x12ba651c5c10b7a 0x2eba255c4ab0672 0x8fc4ef44af985e 0xf8c1dd8ade975f) (w 0x15ec0d44adf87c2 0x81c10586ac985f 0x329e3368694994b 0x172654c2070c21))) (q (q (w 0x1760a08143041a 0x16f20a0c34f0679 0x244c5e2420d94be 0x32ae4c484cc978b) (w 0x2772656ca130c3d 0x872657c17f0472 0x1c6410f4cb19306 0x32ce1dc84228e33)) (q (w 0x2265ac2830649 0x114c6014cb78142 0x1a5a601c4d3099e 0x7945e54cb98b8e) (w 0x26b64d682e89977 0x2c462e08b110b75 0x300a65ec33f0add 0x32fe1f283e106da)))))) (q (q (q (q (q (w 0x16ca660c11b02a5 0x95c3114cc394e6 0xdfc2e185be998b 0x33262bf856a998f) (w 0x86a665ca0f0c45 0x95c1504ccd9306 0xa463518290999f 0x1a52668c6330ce9)) (q (w 0x28c0ab4cd38c66 0x133a66bc11719ab 0xbf266cc1090a0a 0x114c2674bc39786) (w 0xe743c6c78d0882 0xc00380d099b7 0x1fee3fd869699bb 0x2a5266fc4530881))) (q (q (w 0xdc41f14a9586a2 0x179e20585e719c3 0xce427e8b771955 0x338e205835a96ef) (w 0xc9c128830705cd 0x1534284824a860f 0x3240044ce58a92 0x1bf43af840099cf)) (q (w 0x178e2f186ac8803 0x1d7e0e885510b5d 0x2b7e2a68b3f15bd 0x33a64b48c6718ad) (w 0xd6a675c37106b5 0x4140a94ced86de 0x33c62bd822c99df 0x1702679c5990c19)))) (q (q (q (w 0xf5a67ac5bd077a 0xd5c0104cf7868a 0x33ee1fa860299f3 0x219238ac7150441) (w 0xfc461849a99352 0x1d344444c318d8a 0x2344587885099fb 0x2b0e1cb8ac299ff)) (q (w 0x14da680c10702a1 0x175c2de4d0389de 0x153409c851a9a0b 0xd141ec4d078a8a) (w 0x221a684c8a11182 0x34362fd8d0b87e2 0x12f2550caa10d71 0x1adc35a84dd164e))) (q (q (w 0x75c3688708964f 0x1c2608b899c83af 0x2c0a4cec4811605 0x46417f4d0f8862) (w 0x344e0ed82289a23 0x110e26184530885 0x130e354845f0ca9 0xaac17d4d158d5a)) (q (w 0x1ad43fd86749a2f 0x34660ed81848ff7 0x1fee2e285810ff5 0x18cc3fd89dd1121) (w 0xc0c44686631126 0x6141078207112a 0x1fee14482bb05a2 0x6f468dc1b90455))))) (q (q (q (q (w 0x1fec4d482dd1a3b 0x29ec0c247fb8512 0x1fec16a82d91352 0x346411647fb8512) (w 0x219419388731352 0x6f411589a89a3f 0x31c08a81569a43 0xe1c1f98b269a47)) (q (w 0x2c0c54c88929a4b 0x8419f8481137a 0x5640b680e31116 0x222442384e7125a) (w 0x1ad4078811d020e 0xa342d3855b0d6e 0xa0416b88950192 0xc9c4398d211a3e))) (q (q (w 0x24064815710ca 0xc9c439822d03ca 0xbf254cc9a910ca 0x347c1408a99022a) (w 0x219419388731a42 0x120438d4a998ff6 0x211c445830d09de 0x348654188589a3f)) (q (w 0x187a693c8730652 0x211c21884e716c6 0x349c08e81071112 0x21ca5b1c6b701e2) (w 0xbf40b2816d1a3e 0x18cc2a88b6302a2 0x32c2d386631126 0x2a6416a88950556)))) (q (q (q (w 0x1fee3fd888d0576 0x22244fb8d25110d 0x47442388151116 0x5940b5816d01e2) (w 0x169c496815702b2 0x21cc54cc0c90006 0x21940d48327003e 0x19da5b1c7fb0372)) (q (w 0xab45b148f391e6 0x57c69247fb8ff6 0xa04144872c96c7 0x1cb643282dd064e) (w 0x21cc180820305f9 0x6840c288590652 0x6e439682cd0552 0xa0415482dc9a3f))) (q (q (w 0xc9c4cd42a98372 0x266e4d488650346 0x21644d2832910e5 0x21ca0d2c1a1034a) (w 0x21940d18327134a 0x134a0d2c1a51352 0x37c0ab4d278152 0x266e3fd81a51336)) (q (w 0x6944cd82d51a3d 0x1984449499b8ff6 0x255c25d84311a3f 0x3c427786b70f06) (w 0x24bc4394d2982ae 0x2694696ca251a57 0x82697c9ef1602 0x45c08d800906aa))))))))) (q (q (q (q (q (q (q (q (w 0xf9c29c8d291112 0x1ad444381571a5e 0x34a627785a70d6e 0x222408e811b1a59) (w 0x55c2d380f11a4a 0x5640b588151a52 0x5b44458165108e 0x34b633184409a53)) (q (w 0xc9c697c66510c9 0x37c0718d289a63 0x21ca071c99b0ff6 0x24116832703ca) (w 0x32406389a910ca 0x266c07181550196 0x16f410782fa81c7 0x6140f18a630556))) (q (q (w 0xca416682d110e6 0x223c155c8591352 0x5b438447fb81c6 0x13bc273888b1112) (w 0x34a61a2888c9337 0xbfc4394d338cc2 0x61419381df14f6 0xb5416b82d910ca)) (q (w 0xc9c16688649a6b 0x6f469bc873030a 0x8b411581e703be 0x22244cd84bc9a73) (w 0x40c08b877b108e 0x1342b580090f3e 0x16fc2c0854f06fe 0x8e410588910b7a)))) (q (q (q (w 0x1adc166819f030a 0x61c07880e3111e 0x55c0d2888d0372 0x21ca4cdc7fb0446) (w 0xc9c1448d3b85f6 0x88c4cd886505ba 0xaa444a81b90ff6 0x79c0ef8d369337)) (q (w 0x614105820c9a6f 0x34dc114899b05ae 0x38c4478d390372 0x10c45af47fb8ff6) (w 0x34d669a872c9337 0x34e443981b9134a 0x3244d48865064e 0x38c44787fb0196))) (q (q (w 0x34e40dc8d3481c7 0x1aa4322826c8ff7 0x61418d820b05f6 0xa2417d4d3585ae) (w 0x34d415482dd1a7b 0xc9c43987fb022a 0x8a4071889710ca 0xab469c81b91a6e)) (q (w 0x6e411242a99a72 0x130c5f647fb837a 0xaaa261c31b0bb6 0x198c32a42a98552) (w 0xb5435686a908be 0x61407188970636 0x345a155c2cd05a2 0x225c18d82ab040a))))) (q (q (q (q (w 0xb34168818501c6 0xaa454181568557 0x21cc19488590196 0x2672155c2ad0556) (w 0x3c4156c6b50862 0xb5c14482fd112a 0x219419388730502 0x222c26e81590556)) (q (w 0xb560b2884702da 0x8b411581bd1a31 0x345e18d89f0933b 0x26740dc81851a32) (w 0x21cc4d482d51a6b 0x225c1558865064e 0x269216ac89301c6 0x60416b872d125a))) (q (q (w 0xaac432832710e6 0x38c44b8d3505aa 0x219419388731352 0x31a411442d58556) (w 0xb7468c831b0c8a 0xb764ce81b9030a 0xf824cec01f1531 0xf1c39e8a99874e)) (q (w 0x349435586a9110e 0x5640b688151116 0x26741158155161a 0x269408380c9108e) (w 0xbec39681e501e2 0xa0414682d70512 0xb5416e81810306 0x26a4154888f1112)))) (q (q (q (w 0xaac432832710e6 0xb72154c0e3112e 0xa2416e42d58502 0x225c4d482d505fa) (w 0x21cc154811d01c6 0xb561558865064e 0x38c44b82891a69 0x219419388731352)) (q (w 0x34d216ec2d50556 0xb5416e82fd0502 0xc9c43982a9023a 0x225c15589a910ca) (w 0x2a9c32a40e381c6 0x8b40ef8a248553 0xb562ef8cae8557 0xb760ef85db0b79))) (q (q (w 0x1cb60ed8a7b05fd 0x194a4cec2811a79 0xffc45042a98552 0x137442a465387e6) (w 0x349443b48a189b6 0x21f443a8813108a 0x3c408c811b154f 0x45408b8aa698d3)) (q (w 0x2a9e634800901e2 0x552634c9a510f1 0xe1c5a44d2582da 0x321635a8c849693) (w 0x34d642984951051 0x34de45784951065 0x26da69cc0af0c25 0x26de35b86b507e6)))))) (q (q (q (q (q (w 0x21cc69ec32710c9 0x21e426e88449a7f 0x350e2e9860e9a83 0x155636a87950aa9) (w 0x54a6a2c38707a5 0x47417f4d479506 0x1adc5ae83d89a93 0x212c27788b096bb)) (q (w 0x18cc411484b9142 0x9b41804823904e 0x1adc35a8c4e9143 0x1adc5b04c4f8912) (w 0x352e32286a896c3 0x2cb23b4c7691885 0x20426a6c6b70d6a 0x24b44174d4f80d2))) (q (q (w 0x354e1e385e49aa3 0x2662015c02b0115 0x26666a8882f133e 0x328a6a8c10702a5) (w 0x1e944464d5583ce 0x22542a6865d07ce 0x266435b84770912 0x356669988929aaf)) (q (w 0x356e35b84731886 0x356c2418d571115 0x1de43bb875912fa 0x3c44cc86b7097a) (w 0x1cf42a54d57870e 0x137444b888b0d5a 0xbd46ab84d509ce 0x8ac116888703b6)))) (q (q (q (w 0x55400e801b13ee 0x266406085a70232 0x26a4432811d1112 0x355e00d81549333) (w 0x244cc888f124a 0x4646a889a9108e 0x79c2e0499982a6 0x35763308c9e9ab7)) (q (w 0x26664cc811502a5 0x29a60038a6913f5 0x146e19b83390a35 0x27826afc62f1125) (w 0x354c35549e19096 0x35861468d538d52 0xcf26b1c1a30455 0x8aa20bc417083a))) (q (q (w 0x8e40c24d658036 0x262428a4d67847a 0x117c5d083c112da 0x34160ef8d049ad3) (w 0x6c413c83b30fe5 0x1a5c34a85fb03f2 0x108a0d8c6bd0bfa 0x6f430747f38676)) (q (w 0x35b61f885389ad7 0xf4a6b7c5810bf9 0x2eda6b8c46f130e 0x2962139c273011e) (w 0x1ab25cbc5d3172e 0x183a5dbc6a91ad2 0xc5c3544d698b26 0x2bc2a24d738c9a))))) (q (q (q (q (w 0x35de2e986a89aeb 0x12f26bcc64d0d4d 0x107c19e4d7b870e 0x35fe08984cc9afb) (w 0x15a23cdc79b0ad1 0x17145a64cad995a 0xc7c3554b4d8d7a 0x360e1bc85a49b03)) (q (w 0x87a6c2c1d10b5d 0x122449a4d878e2e 0x36261cd83e0926b 0x222a6c5c41107c1) (w 0xc84358495d92ba 0x24544024d8d9742 0x10c462849158aa2 0x21c4244882a9b1f))) (q (q (w 0x20bc24488949b23 0x3656218830e9b27 0x364c6cbc65f10c9 0xdd42d24d99864e) (w 0x33c0cf80208b4b 0x120424488349b37 0x20fc24188ba9b3b 0x284c3124d9f9b3a)) (q (w 0xcec2124a138ad2 0x120c4184da18672 0x22d424188389b47 0x141c2f286b09073) (w 0x120444a45e58676 0x222c6d3c65f1b4b 0x34926d4c2e11a7e 0xb846d48d3f0196)))) (q (q (q (w 0x7a41144d999b32 0xcdc57d89529b53 0x310c61c86249b57 0x6ec1154c398862) (w 0xcdc2f341bb837e 0xcdc1d388dc8bcf 0x36be06681569b5b 0x55a6d8c34515ed)) (q (w 0x79465b4db3934a 0x1d426dac2fd05fe 0x12402f470b8e16 0x251627d89449b6f) (w 0xa4239ec20b0e79 0x29c221429188be 0x31c60248c708887 0x2ab2617c01f185d))) (q (q (w 0x102c6794aad8d7a 0x1cde35d87369b73 0x310a50cc6bd1431 0x3245864c438a46) (w 0x1e9629287a49b77 0x2f5a5f3c51f17cd 0xdcc3e14bd78a4a 0x30c62908c308f87)) (q (w 0x130a6b6c6c51ad9 0x149440344c38306 0x1b6635a86d8900f 0x245a534c11714d1) (w 0x1aec53749178d82 0x2eb62938bac94df 0x2d0a3fec6c50ff9 0x148c4dd4b438a4a))))))) (q (q (q (q (q (q (w 0x30663628c189377 0x31b2628c52318a1 0x1b146864c6d8d7e 0x35c62938d709a1b) (w 0x315259ac6c31669 0x149c5b34c558936 0x2f9e35f8be696cf 0x311a5bcc51f16f1)) (q (w 0x14846b64c478a46 0x2e9e3608ba69adb 0x1ff265dc0071975 0x149455d47fd8a42) (w 0x2f7e19b8bde9577 0x2c5a4dec5231379 0x149c62c4b178a4e 0x363e2918d8e98b3))) (q (q (w 0x173a5c1c5271705 0x1a41eb45cf8d82 0x36f628f834507e6 0x18b62bb862d0ab9) (w 0x36fe02684c5074d 0xf5a6e0c4311909 0x370e35b8067068e 0x343a6e2c4d50999)) (q (w 0x343e6cc86b501f6 0x2d4a6e3c5510ad5 0xe6c65f4b538006 0x22941f988269b93) (w 0x20341f988489b97 0x13c10281f09b9b 0x2e0c4494dcf8b6e 0x374e15b81569ba3)))) (q (q (q (w 0xe8a6eac3450ad9 0x2cc61b4dd78772 0x45c4cd88888167 0x18cc05988471b5e) (w 0x27740c285d3112e 0x1adc35a81970566 0x298c6828665019a 0x198c44982e11a56)) (q (w 0x8ac69e865f112a 0x55a059c2e11a56 0x34f406680b3014e 0x7c410289dc8167) (w 0x197c1158229032e 0x1c1708d2b0cca 0xf92059c0b31a7a 0x374a159c3e119c6))) (q (q (w 0x8a40cf80090096 0xb8469580b30456 0x29413740b39a7a 0xd14463499b8cc6) (w 0x19940d34c37914a 0x1ad46354dd98302 0x40c6264c6b8d6e 0x240ac8aca9bb7)) (q (w 0x1ad405d80cd15ee 0xd6a6eecd3d1b32 0x77c6efc9f71b5a 0x13c3644de1830a) (w 0x343e26e8d0e9bc7 0xbb635a87e505d9 0x225a3f2c65f1a79 0x1194318865116be))))) (q (q (q (q (w 0x1ad44bb85430a82 0xdfc4dd4b5f8d6e 0x2d7c1f183e1067e 0x564642888b110e) (w 0x34f433188930862 0x272c5eb4b5f9b32 0x2d7c6f04de5868a 0x67c0cb866502aa)) (q (w 0x22241708d2b1a7a 0x40c0538847110e 0x8a402580090132 0x67c4bd88891bca) (w 0x34ac0788d99030e 0x1604331889305c2 0x224469e8665111a 0x8ac3f288950166))) (q (q (w 0x211a6f0c2e11a56 0x12c1144de582ba 0x33c06680091bcf 0xb846958d3d1bc2) (w 0x273635b89cc9bc3 0x273419f83451569 0x684027888d0b02 0x241158229030e)) (q (w 0x366405d80cf019a 0x22541708d2b1a7a 0x55c3f280b31122 0x281423940b39bc2) (w 0x1adc35a83450b02 0x1f9635a8db08343 0x160446a4a0587e2 0x18cc6364ab5918e)))) (q (q (q (w 0x31b66cc86b7061a 0x7b26d8c0cb02a1 0x37862de85bb009e 0x2fda12fc25f0571) (w 0x67c0044bf789ba 0x13141cd89971506 0x59c4238d0f1112 0xb840aa815702b2)) (q (w 0x34f43318893125e 0x55a687cd3d1436 0x37a6580804f132a 0x205444383e11a1e) (w 0xf82687c92f1a7a 0xfc46874de99bd2 0x1532687c3e707fe 0x2140198deb86f6))) (q (q (w 0x221c1fa88150476 0x13402280cb07c2 0xc1f3815302aa 0x160432f8894810b) (w 0x2ec4468187139a 0x13c0ab89cf045a 0xf8c1f08b01067e 0x5bc40a83f5110e)) (q (w 0x34f46cc888b010a 0x24bc68783e70166 0x206c1fa889a810b 0x37b621889ba939b) (w 0x6040de826f0571 0xaac0aa816f049a 0x37be004819f019e 0x3c408b8ded1111)))))) (q (q (q (q (q (w 0xf840ab833f06fe 0x20541fa888707c6 0x224c6f780cd126e 0xb8433180851116) (w 0x24bc0598d3d1b32 0x21668783e70bd6 0x17a2687c30d0e6d 0x351a2f4c5bd19ea)) (q (w 0x234a6a3c155056e 0x22469c8c30b02 0x351c06680cf147e 0x351e531815502a6) (w 0x5640b7853b1115 0x180c3e589511a8e 0x223444a824d0b02 0x1adc35a81810306))) (q (q (w 0x2cc1178d9905c2 0x199404285eb125e 0x25026f7cd3d0cbe 0x1aaa6cac4d51b2a) (w 0x211c6ca8ca50646 0x222c3198169112e 0x2544474853b11ea 0x1f043e587c512ae)) (q (w 0x224c44a85810c06 0xb8435b86b5111a 0x214059822f1b32 0x34f432f86630cca) (w 0xb846a38def02b2 0x22523e2c92f1a7a 0x366435a888d11da 0x199404280b3045e)))) (q (q (q (w 0xae2042cd3d0cbe 0x2123e5c19f019e 0x1b22042c7c50c62 0x229a3e2c003073e) (w 0x12fa476c8b91886 0xe1c2d94def870e 0x37ce3318d3c9be3 0x7a40048a1b04bd)) (q (w 0x8e40c285c10446 0x24bc69e80b3047a 0x37cc2ae80851122 0x1b6c44b425f9a62) (w 0x222c37b85410b8e 0x54c0c98ddd0e06 0x22241f38dc302ae 0x16cc2e183870c1a))) (q (q (w 0x15fc11681c70b5e 0x15bc2b48187035e 0x1d644898a73141e 0x1adc239876b0ece) (w 0x20541938d990652 0x8e40c28271047e 0x24bc0428891047a 0x22342a883450166)) (q (w 0x97c4478a371a62 0xacc4438df31126 0x64e69880851122 0x34f40c982af02ad) (w 0x286c02789948327 0x24bc69e819302ae 0x211c0ac8b268327 0x45c08181551112))))) (q (q (q (q (w 0x103c0048a1b1116 0xf8c1bf804d07ce 0x2144488d3d07ca 0x338a12fc19301e2) (w 0x97c04288911a62 0x1adc35a8bf684bf 0x22245af8846855f 0x29c04c810302aa)) (q (w 0x2c040048a1b022e 0x61469e888704be 0x214448823d0472 0x64c07880b3125e) (w 0x97e5cb8896814f 0xe1c26a84e7111e 0x6146cc8ded137a 0x214448823d0472))) (q (q (w 0x224a193c0b3125e 0xd1419383298cc6 0x45c0818889108e 0x34c44468d3d0012) (w 0x1c0e053819301e2 0x37cc4498345064d 0x46c0828889108e 0x3c4698888d0e06)) (q (w 0x222a053c0a70326 0x225c3048c6d0a8a 0x131c52c84510b76 0x205454884410886) (w 0x24bc0428891047e 0x366a0c9c8930166 0x366a193c357006a 0x16dc5d48d7506f6)))) (q (q (q (w 0xbb2381c3390992 0xaec2e182b9049e 0x135426286d90b76 0x222c69283270e06) (w 0x3664636830d0c66 0x8fc40a823d1a62 0x71c05980851122 0x64c0788893045a)) (q (w 0x197c44a88470246 0x298c33180cf02ae 0xc69e819f144a 0x29c002892f05c2) (w 0x174c26285ba8327 0x48c0c98897172e 0x224411e8239030a 0x289400280b3010a))) (q (q (w 0x67c0ab8a6305c2 0x29c067892f0006 0x136c44b41939a7a 0x22245cb888b055a) (w 0x564084813902d2 0x18242dd42ed81e2 0x48c0c9839b07c2 0x55c449889505da)) (q (w 0x298c331865f1a8e 0x140cf80cf144a 0x8f40c280a70006 0x34f417088910472) (w 0x216042892f0166 0xbf2053c3c900bd 0xb2448740b3813e 0x177c1548c048327)))))))) (q (q (q (q (q (q (q (w 0x16e02d82128593 0x1a22176c25d0309 0x29441f243278afe 0x1b6631988708793) (w 0x19d2381c54307c1 0x349c17e492f8b02 0x1ad46094995823e 0x287455646b78d6e)) (q (w 0x8fc1144a199432 0x294614b8536943b 0x12aa548c1831ac1 0xfd455644ab8a7e) (w 0x2fde2448c4296bf 0x354c68a8c3f0ca9 0x304c1058d149827 0x17a410585bc987f))) (q (q (w 0x338e1bf84d298db 0x1cda693c4291b89 0x1cda3fbc6bb0fee 0x1a224a6c537129a) (w 0xa8a148c2910a7e 0xc5c17e453f84ae 0x2bae57586aa9a63 0x34f644e818d10cd)) (q (w 0x1f4631087d10435 0x218a544c0851511 0xa82431c0850656 0x15440c68d85151a) (w 0x2dea546c2570656 0x6cc2c883b10892 0x16cc312862106c2 0x2a3410d856b0ade)))) (q (q (q (w 0x244c4b8855103a2 0x1c84507872514e6 0xcac0c682570542 0x310c4c685348e43) (w 0x16a29ac0c10906 0x6343ce405b83e6 0x1e763618b3c83e7 0x21e441686c318f5)) (q (w 0x574405497392e6 0x1b0c482498d82be 0x2dee0428cce951b 0x7440c6821b0e46) (w 0x21ac43c88b51166 0xf52391c8631172 0x1ae238bc21d0e2e 0x104c3094863999a))) (q (q (w 0x21435e880498f7 0x1cbe042872e999b 0x271a667c255054d 0x33126a3c95d0c9a) (w 0x235c4484cc58862 0x36662e28d849ac3 0xb7a4a4c16d1291 0xfd446f42df8306)) (q (w 0x314c25e4dc38d7a 0x3716274874498a7 0x1d2a5ecc3f717b1 0x23c26eec4ed09d2) (w 0x13b46e248f18922 0x65600981949b8b 0x14ca6f6c1c90da9 0xafc36a4ca7994e))))) (q (q (q (q (w 0x17bc34a4df38586 0x37de08580089beb 0x16ba6fcc10b05f9 0x136c29c4dfb94e6) (w 0x37fe1cd8c9a9bfb 0xf82700c19f0455 0xe6c5914e03873a 0x381e12683c89c0b)) (q (w 0x1732704c08511f5 0x3c40ab45cd8df2 0x103c0b6854c8df3 0x1a6c2d584bc9c17) (w 0x383620189c88b57 0x37f2606c33b1819 0x350a6fec6bd07fe 0x2bc3084e0f8b2e))) (q (q (w 0x384e5d589889c23 0x2bea70ac3e70a89 0x92c2a24e178786 0x386e26e830e9c33) (w 0x34e270ec4490c85 0x126c2a44e1f8b32 0x11740a44e2197aa 0x2a160428a848293)) (q (w 0x15242a5849d082d 0x191632286aa9c47 0x1b3a712c2570e5d 0x1b044974e278612) (w 0x38ae0ba854c9c53 0x15ac2b783610b21 0xb0c0c482a09c5b 0x38c62ab856a9c5f)))) (q (q (q (w 0x2a8604281d11541 0x254a4d6c0851359 0x143456e4e3395ba 0x154a286c54b0a9a) (w 0x28c271ac6cf0dfe 0x38743124e378c96 0x18dc3104e1d8c42 0x18de3c9817d0aa6)) (q (w 0x18042fe83670b1d 0x18422c7c1f903fa 0x10842a54e398ba6 0x143c3564e3b82de) (w 0x152470b8ba49c7b 0x184a70bc4f90a96 0x25b42a44e3f881e 0x17040258cbe9c83))) (q (q (w 0x80410585be9c87 0x184c2f08be49c8b 0x10646be45e18c22 0xb9a2f0c5e117cb) (w 0xfb41e94d7d83a2 0x1d443a583910686 0xa3414486a88723 0x391e2a886248ea3)) (q (w 0x1742724c41f1545 0xdfc1ef47bd8f7a 0x2e8e7248ba29c97 0x15444008a8b0b65) (w 0x2a1e1c38a869c9b 0x1522727c7c316d9 0x5d47114e5195ba 0x388e034821c82eb)))))) (q (q (q (q (q (w 0x188a67eccfd112d 0x7940874e538862 0x3956021874e821f 0x14e424083f31145) (w 0x1ffc1804e578a6e 0x8ac42c47ff85fa 0x8bc0c382171cb3 0x396e26d8698842f)) (q (w 0x35a272ec3451471 0x2bda72fc20f040e 0x39861a0847f07da 0x14dc731c4811049) (w 0x37344994e579cae 0x372c4994e6590a6 0x395c73284ef11aa 0x205c1f888209267))) (q (q (w 0xa5c35b46538ca6 0x120c417429789de 0x205e1f988988d6f 0x395e29b853b09b6) (w 0x184a5b2c4db16c9 0x3996209859b0486 0x8aa562cac5105d 0x39a611d8e67832e)) (q (w 0x24124c0c18d1301 0x15fc5fc4e6b87e2 0x39b61d085be97f3 0x39be44380691029) (w 0x118c05c4e71843e 0x136c40c40998132 0x1b1c3db4463904e 0x12e404a86c69ce7)))) (q (q (q (w 0x1b403583d1097a 0x6346c38cf687a3 0x2a144fa8cc49b0f 0x39de5d58cb29ceb) (w 0x1a5434c83b50f75 0x6141768d308f77 0xc601880ee9cf3 0x38c2077c3ad1ca9)) (q (w 0x9946fc4e318dfe 0x1b3437481009bf3 0x1b362a7856e8203 0x1892374c18d1ba9) (w 0x1b426eac2570862 0xb2a73dc0fd01fe 0x135426842cb8e56 0x134621484d08e57))) (q (q (w 0xbba73ec42d0e81 0x27d635a862513ea 0x1a5273fc4dd108d 0x8040c2496192c2) (w 0x371a741c1bf1d03 0x12544514e85831a 0x12544054e879062 0x14e474383f3104a)) (q (w 0x58440645398a6e 0x23524c6c98d1052 0x2292743c841092a 0x372a744c84909de) (w 0x3a2e29d853709b6 0x3a3629c84db1d0d 0x3a2a747c4831081 0x120c41b4e8b9d1a))))) (q (q (q (q (w 0x3a461cd8b109d1b 0x3782749c44d095d 0x2ddc6324de18ba6 0x44c2828d7f05fa) (w 0x22c469b8e568227 0x118e29c8e8b08c6 0x233232bc45f0cad 0x3a22466c8d114de)) (q (w 0x319629b853b07e2 0x23d2466c8cd119d 0x209448688211046 0x208e0f585c09043) (w 0x21da467c28704dd 0xfec749490d9a82 0x2a4c48b87e707ee 0x34de2c088fb151a))) (q (q (w 0x33ea6a0c4db1299 0x2922490c2351242 0x8d43c54a498b02 0x33ee2a886da8f17) (w 0x23ec3c18c6519fd 0x33fe2e28b1498cb 0x395e6e584ef1b99 0x214640683ff10a1)) (q (w 0xc46413831111a1 0x2142468c4831051 0xc44549890509de 0x3a26319891690a3) (w 0x36fa4b9c9731105 0x8440534dbf8776 0x2661498098814f 0xba2108c2151ac1)))) (q (q (q (w 0x2141754293810a 0xbae04282ee85d3 0xcb2173c08505cd 0x2143ee42ef810a) (w 0x1f760428930865b 0x2a42293c52719ed 0x14946a249318512 0x33de28e8e1a9523)) (q (w 0x2ca6a2c16719dd 0x1af45ec40b38142 0x23c629088f097b3 0x37f26b0c6c11add) (w 0x1b045244d6f8a3a 0x1c3e283870e9493 0x36ba164c1830591 0x2146294dfd822a))) (q (q (w 0x386e19c8e1e98a7 0x24024c0c32b1301 0xcac0f94901810a 0x14d628f853483e7) (w 0x2d920bcc1790b1d 0x214589458f8d7e 0x1da628e87689627 0x2dc2089c31d0225)) (q (w 0x2145534b65810a 0x2dc60cc8d94954f 0x329a28fc51f1265 0x14941e849338d86) (w 0x14fe042853e87a3 0x38ba478c6c311e1 0x1afc72d4ca78656 0x14962928d7a9b2b))))))) (q (q (q (q (q (q (w 0x1c3a6bdc0851af9 0x148c61c470f8c8e 0x237e35e88de8a47 0x163a2f0c2410bc1) (w 0xcac6c3451d8a3a 0xe4629083908b1f 0x1fca290c3f307a9 0xffc41047f38672)) (q (w 0x114c19d8bda9043 0x1e2a5edc9fb0882 0x3ec427478b8b02 0x30e662e846e909f) (w 0x2da63ba8a0f16d1 0x27cc33985630c3d 0x12ec4de877711d2 0x15fc30a4d7d8862))) (q (q (w 0x387e6a280089b0f 0xae242ac0fb10a9 0x2ad26ecc2831bb2 0x152255ac8fd14de) (w 0x1fda0a4c5090292 0x22ec45c88bd13c2 0x38be2148d7e8a13 0x246e2a5891b17a5)) (q (w 0x152472dc49d17a9 0x310c1a288a89d17 0x24e42aa4e9388e6 0x8ce2e28d990466) (w 0x17a22aac3f50a4d 0x13e42a545e9841e 0x358447588f49273 0x3666132800891d7)))) (q (q (q (w 0x1f9c26d88211159 0x23ec5498311120a 0x208624088788623 0x233447e8ab511a5) (w 0x22f624088bc919b 0x343a469cd351099 0x170c4754ab589ce 0x343e26e88ae91d7)) (q (w 0x54a528c4ef14a1 0x16046684d3592f6 0x3a1c47387e7107a 0x233447d849511ca) (w 0x23360ac8abc907b 0x2234448878b1029 0x211a472c8590f17 0x224444b889314a2))) (q (q (w 0x29464728d4511cf 0x2944668c15902a5 0x336a528c0090232 0xc44004865312be) (w 0x14a46cf8a8d10a2 0x319466d884a8623 0x212e08c8d451526 0x214644b8e891125)) (q (w 0x2944188884b0011 0x2052188c5291b3e 0x2334188484b82c2 0x5fc0b383248623) (w 0x69c47282fd0302 0x45462682b902b2 0x2b024afc265019a 0x59c0d382fd0302))))) (q (q (q (q (w 0x33408a8c4d0572 0x367c4af41a784ca 0x2242188c3110a52 0x34ac428c88d10a2) (w 0xc940b388e492bf 0x27f4626828902b2 0x20f416f8a51022a 0x367c4af83110576)) (q (w 0xc6417c42df8a52 0x29fc116824d0562 0x5dc08c81e513b6 0x2408c815702a6) (w 0x239a16fc2df0a52 0x14a46cf815302ce 0xb7e6fe82df134a 0xc462948d9f10a1))) (q (q (w 0xc4241ec1210011 0x21ca16fc8cd05be 0x214416f8311810a 0x214216fc5291b3e) (w 0xb7a473c873010a 0x59c62642df8cc6 0x2cd458e888692bf 0x82c4f149fd9862)) (q (w 0xe7c11485bf07c2 0xa5c42f49e383d2 0x203c421886110ba 0x53414bc1650f16) (w 0xa5a407c11902a2 0x203c004899f034e 0x5520d3c0cb01c6 0x32c0d3829782b2)))) (q (q (q (w 0xdfc19f89fc834f 0x27a42a885c5120e 0x224c44785810c66 0x8a2407c88d112e) (w 0x203c421c1e718da 0xb7c44881a70aba 0x69c0ac8c6e834f 0x369c4288da705be)) (q (w 0x198c24088e70cc6 0x1da46a28e7e834f 0x55c05d80cd0012 0x2450f888685bf) (w 0x223405d80cd140a 0x239416f888902ae 0xb7e4d2889319a2 0x36c40ac816b0f15))) (q (q (w 0x369c4d2885905be 0x29fc0c242df8cc6 0x2418b831b03ca 0x1e2e4d280cd1b6a) (w 0x203e17f831b1cf1 0x8aa428c4dd0ed1 0x21760cb82b9037a 0x217e1808d311a31)) (q (w 0x2224430cdc1108d 0x217c078811f0216 0x269c004826510ba 0x22085c8cd0f16) (w 0x1e2e18e810f1bf2 0x198c4498da70215 0x21443981a705be 0x78473c410b9122)))))) (q (q (q (q (q (w 0x170c35742df901e 0x21766cc82fc901f 0x133c21484d51659 0x212c41748cd89a6) (w 0x23966d780089097 0x211c065815d105d 0x5760ac810502aa 0xcfc595861908dd)) (q (w 0x39ac1f3888707c6 0x1db448b8d37151a 0x369c40187ed11ee 0x42c0d3868b111a) (w 0x79c13283008217 0x239e73f8888834f 0x141426649079526 0x27f6668810a93d3))) (q (q (w 0x223c4448def110d 0x287e04f8154940b 0x5760ae81590012 0x42e448810b13fa) (w 0x22524fec39d197d 0x28dc428410b8216 0xbe2528c8891126 0x1da412784db1296)) (q (w 0x55c02780bb0a46 0x35c23b4c2e10d92 0x221c69483f3070e 0x10c444685510ed2) (w 0x1b823b4cd45102a 0xc0c4a5837f09b6 0x16f45e885c10b86 0x223a370c2e103d6)))) (q (q (q (w 0x294442386e10ed2 0x224c44484310902 0x5946d846e18aba 0x1b8633186e08ed3) (w 0x1e12528c04f07c1 0x10c4319853716d2 0x224c44788970902 0x2c763f58dd89583)) (q (w 0x224c42384311941 0x174c2dd837f165b 0x35044a54bd1864a 0x2c745e883031126) (w 0x2174180820303de 0x2413280cd1b4e 0x2c762ae82e10216 0x2c725e8c4311c8d))) (q (q (w 0x136c5604b1d8dc2 0xacc4434ac1912e 0x1e2c596837f070e 0x42c58e8ac1111e) (w 0x69c004478b9b4e 0x198c3708b1d0f16 0x1d3444b41a79112 0xd2c1af8af88dc3)) (q (w 0x310c461847308e2 0x2a343b684d9146e 0x120401b88f71526 0xde33181a70622) (w 0x250a0d3cb1f0679 0x13541f38a590ee6 0x200c5498a8d11d2 0x1e2e11e8e668ee7))))) (q (q (q (q (w 0x378452682030591 0x1b8618886e09187 0x61201bc03711c9 0x10140d34ac18f16) (w 0x65c1124b1d8676 0xdc4444197847a 0x29341018de0806f 0x13c003878c965b)) (q (w 0x25ba618cd4910ba 0x202461c8009068a 0x13546bf84cf0852 0xc0c6358bbd108e) (w 0x224c44785511862 0x2176481885c92df 0x65c3ea81c71985 0x10a40c2837f0c3e))) (q (q (w 0x35fc18c8315099e 0x31ac5de884709aa 0x15444b7885d0606 0x38ba0cbc893111e) (w 0x2a4c5f8884709aa 0x15440cb8319961e 0x224c446810b111e 0x2efc66b8008832f)) (q (w 0x2ef442384d51afe 0x240e618830318d6 0x19cc214856308dd 0x13543f3876d1afe) (w 0x23ec47b8319108e 0x18cc4818b0f1526 0x223401b81971126 0x225c6d388930c66)))) (q (q (q (w 0x283c27e86da832f 0x1dac3b3802d14e6 0x11cc1f38243010e 0x32c69487e502ee) (w 0x1240ab88870176 0x1c3c6839d0732 0x224c44685510a52 0x2f0a18ccab90226)) (q (w 0xc6416f43999b32 0x268216fc88f0732 0xb7c52681eb1436 0x33ec44742df8aba) (w 0x13544f98a8b0633 0x2a4c40188010ee6 0x65c16f888d1126 0xb7e6d3810b006e))) (q (q (w 0x2b021ccc6a51c25 0xb7c16a885d062e 0x325a0cbc10b032e 0x65c18842df850e) (w 0x223418c8892832f 0x10a451b84708633 0x2a4c3b684d5099a 0xdc240819711ee)) (q (w 0x65e6948886806f 0xf7201bc663006d 0x268c01b43dd9462 0x1b8436dc0370232) (w 0x20f2370c4811112 0x13bc4234773823e 0x20f654987e5912e 0x20f2088c1110622)))))))))) (q (q (q (q (q (q (w 0x4441888009021a 0xdc37084810ee6 0x44648582e8821b 0x1e0c1f287971979) (w 0x154429b8aa7030e 0x21f44868a1d045a 0x214695887b1102 0x241c025804d0a52)) (q (w 0x1b6c08580370246 0x1b86240803712c6 0x220443b8dc11089 0x205c40c4773810a) (w 0x40c3b98906902f 0xdc370848101e2 0x1d4415c46e18db6 0x1e2c4ee8223030a))) (q (q (w 0x32bc00480a5013e 0x174c52688c3147e 0x4342ae80370dc2 0x11ba086c6db0216) (w 0x2c042648429032e 0x1db426a8009009a 0x2a4c48283e711ee 0x1b6c08680370622)) (q (w 0xde0868037022e 0x224a086c04d0d91 0x223c44688730ebe 0x198c24080368623) (w 0x225a36dccd1006f 0x15446f846e193d2 0x2224447875f910e 0x57c40a47739126)))) (q (q (q (w 0x57436d4819908e 0x104c1f14037806e 0x1b6e21a8e7c82bb 0x380a41ec0371129) (w 0x2c741d3485d8826 0x22060b4815490fb 0x1aac356863111d5 0x2e5417a8a3491d7)) (q (w 0x2892481c39b0b82 0x7941804907833e 0x24364b685449217 0x1e32132c2651785) (w 0xba23c6c0070242 0x45c61a496383a2 0x1c0608d870092df 0xc024d1c1e70489))) (q (q (w 0x79c42c4aa7856a 0x2b061ce878c9573 0x14fa193c2bb064d 0x11402c48ff91fe) (w 0xcec21c8aec808b 0x2ef666e8156961f 0x268a5dfccb702ad 0x16f430681bf0402)) (q (w 0x5fc61749a38c22 0x2dea618ca2503e2 0x5b42a44c35830e 0x31360f28c949873) (w 0x2e2632ca2f0601 0x31ae07380ed0516 0x23ea637c3c30b75 0x2b1443248fb8332))))) (q (q (q (q (w 0x215642a88b0992f 0x225c2e286bd1691 0x211c444888f110e 0x20525a4c1991122) (w 0x66447c4ca1847e 0x6640c6871491f3 0x39141e087f08e2b 0x1af444847f18776)) (q (w 0x2a1e2e28a86995f 0x224265ec41d1c55 0x66470449c39386 0x325c49488649987) (w 0x8fc1154cdb8332 0x34ae2e98baa99f7 0x224260fc337183d 0x212c4454d318d8a))) (q (q (w 0x221c3fe88909097 0x26fe4df88968ffb 0x20541c3806907b1 0x35060cc8887111e) (w 0x204640e818d1021 0x312a40ec2631a31 0x207417e4c4b821e 0x99c503481d85fe)) (q (w 0x43c6fb8c4a9a8b 0x312e6578896821f 0x26aa657c1e50011 0x21ba6bfc3c70776) (w 0x200a6d8c8c1031a 0x5bc2a648038332 0x1a438c4dd9883a 0x224440a821107ea)))) (q (q (q (w 0x2abe0cc8aae8e33 0x37be2e98bb70b45 0xcb26fbc59b0c19 0x23ca51dcab51476) (w 0x66423748f38332 0x14ee0cc853a88df 0x12f229bc1990a6d 0x66425d44bd8332)) (q (w 0x12e60cc84b88977 0x11ca299c1990a65 0x66423a44738332 0x11c60cc847088eb) (w 0xf5225fc199097d 0x6641eb43d58332 0xf4e0cc83d287af 0x2a4a1ecc19907b1))) (q (q (w 0x66428c4a938332 0x29be0cc8a6e8a33 0x2c6a494c1991251 0x6644884b1b8332) (w 0x1ae60cc86b89223 0x23da400c1991001 0x66440248f78332 0x2c160cc8b04900b)) (q (w 0x2ed249ac1991269 0x6644804bb58332 0x2460cc80909203 0x2eca5b2c19916c9) (w 0x6643834bb38332 0x30660cc8c188e0f 0x34221a6c1990699 0x6644824d098332)))))) (q (q (q (q (w 0xc3e0cc830e920b 0x24525a6c1991699 0x6645f849158332 0x2cd60cc8b3497e3) (w 0x245a59ec1991679 0x66438b49178332 0x2c560cc8b148e2f 0x1cba3fbc1990fed)) (q (w 0x664629472f8332 0x370e0cc8dc298a7 0x1e72546c1991519 0x664666479d8332) (w 0x16ae0cc85aa999b 0x237a550c1991541 0x66449948df8332 0x37e60cc8e4c9267))) (q (q (w 0x2602431c19910c5 0x6642c749818332 0x2c4e0cc8b128b1f 0x389229cc1990a71) (w 0x66469b4dfd8332 0x291e0cc8a469a6f 0x33fa6bec1991af9 0x6644904cff8332)) (q (w 0x14260cc85089243 0x1482704c1991d25 0x66468145218332 0x118e0cc84629a07) (w 0x2da247ec19911f9 0x6644a64b698332 0xde0cc8036929b 0x42a502c1991409)))) (q (w 0x664735410b8332 0x248e0cc89229c27 0x2562466c1991199 0x66441e49598332) (w 0x20f607884be8333 0xfac031806715f1 0xd141c387a507b2 0x3896540815680c7)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(17,5679292589441038684265956960772106),(18,17833685210871661313736710),(21,7674638261117061898385),(22,954875282531164297),(24,4381495706021261492624337325392006),(27,74961887142613322904313953),(34,774704908217745549),(45,321265438430319699119964784956359499186314),(46,544755278406032920444406988938),(49,826976288808747867348331462673),(66,516155),(72,103375628089504463544025158),(76,134700644655253),(83,130302598029450),(86,136355885326525),(87,132506252378321),(89,103366643605651),(91,66498742218954119836795020),(108,123709555318944),(113,12416393279),(119,32039633637626512138633243),(128,2139948428184489377798),(133,74962256289190918019350625),(134,1035941724151701638),(135,8965964399368870273158),(136,1589803657770385434),(137,1139543761330069661),(157,121508115734677),(160,1040448076048335047),(162,3911169165215450349574),(164,8301994203254759858316),(166,84672664223889),(174,132505044304017),(186,123709823328401),(188,911232676960712175905661231149),(190,222104838832168),(201,299606879753503323454850826265),(202,10847144907794660253719),(203,15436726343),(204,9150620989088540393569),(208,299615645461891779186087362582),(210,127004801458239),(211,76473708761179823500034248),(213,11208441991),(216,63145794036037720617211347521329856569),(221,15637799081),(234,13355924648406880313355),(235,17531121683048928624328710),(249,31435871654542306642878486),(255,128452353101016640017219596),(262,136905037275306),(264,131951059410991),(267,3288653839),(281,4237642543515028428393852329292736487647207468),(292,131953275027600),(293,123709286916303),(303,1085496717577986172),(306,626468388938756412872705859722),(307,1094477525801844870),(313,1378133375638200343),(315,921139219441970303187357958226),(328,616567288136508743590943850657),(329,1414163272303001626),(331,1228833),(340,9150688575525389566132),(341,837765749569536138),(342,299616249703458678611739148314),(343,240187873930720264126225162266),(345,1085493967926673542),(356,9335169527061702738093),(357,4427475311459307946008),(362,9335169526511208620205),(366,1139539913509036205),(367,139102986346675),(370,7505387856700126030729720984199195),(371,1414163272303001642),(372,1414163272302936090),(373,1414162721943142426),(374,842273747646120104),(375,213859239903278),(387,11585118260682304167978),(391,12765561280206010277917),(392,109416715953224384858914863),(396,7505387898413048040905252072546458),(403,1121530462130217017),(404,1499250),(406,11585118278274758623261),(410,220457719136328),(422,103375185313602399072010312),(448,27506161805062804009533446),(456,67797402372312750923445173886997069834),(460,9335137990317962666160),(475,1630361895557636173),(484,932356185352691847),(488,963221926042033300959301853199),(489,1504246261309063238),(490,1504246261309063182),(491,1504246261309030414),(492,1504245711217672206),(493,128658296430691),(494,1085484072322023622),(512,33853465102418673280843848),(515,116562259992721),(523,123709286916241),(537,3357681263619953197062),(539,120960977617053),(545,133055739748507),(551,124523639479311455545344020),(561,58491143595840572172175143684769849376),(567,188022394601542),(568,188022394601494),(569,188022394503190),(570,188021991850006),(591,136903761952921),(596,136354476007629),(597,1117014218186694808),(599,62476312257366017395436919340032163912),(604,1558296054712647754),(605,1558296054712647706),(606,1558296054712582170),(607,1558295504352788506),(609,9335169527061300076717),(616,990912328102002771),(633,37480131907821365445066780),(639,121510733349021),(641,32038452888361113923944458),(644,5111781311527983705351631355232316),(646,1121520016233332893),(651,1135030266232520860),(652,12987016787981636993041),(653,1135028616763613340),(654,4612208489316584243260),(655,7140032177226189398194074076061728),(656,12322861933837510909966),(657,4243192539750364233750),(658,12765628834750780792858),(659,1504258905759932430),(665,12987084341976316444752),(666,284755528881373899097089769497),(667,12987084341976316444704),(668,7140022261010161706786314215194656),(669,12987084341976047943712),(671,11437499272096421175318),(682,12322934004626023915534),(697,1085495618804785327),(708,1062978718233125003),(711,31132791689943105130586126),(721,9150670557827942711496),(722,1117024664621293736),(725,63145347830456800377835441619514777626),(742,33853944816841031007174696),(743,61147003124512628533347499552801423432),(752,1121528812594897041),(753,1139531665762648237),(754,626471413208890032881357258924),(755,1135039612953682121),(756,76171182140359338062487722),(790,15235178663),(795,8195009592078595304595239553302568),(802,1139547611231649980),(809,1080977169931051089),(811,1135041812513923252),(812,123709823721632),(857,9335151511563212128465),(859,10201342041),(860,28992077886),(867,213856219643910),(868,126457730384006),(869,216055242899462),(870,1612413468081176614),(871,213308745809960),(872,222652312666118),(873,224851335921670),(874,224853617901608),(875,1085491219147604166),(876,9150404784419448447030),(877,4243124977508542398470),(878,2810167),(879,3547451),(880,986403777652408444),(882,3547409),(883,3547417),(884,13208337187767436369967),(885,3416349),(886,3547421),(890,3318049),(891,216057524879400),(892,1228827),(893,220455571390504),(894,216059672625224),(895,3187043),(896,120960977592459),(897,1013429227063165089),(899,6774587278111916776881606179225670),(900,120407261913235),(901,2711851),(902,3187015),(903,76473524289237686672859340),(904,123709890977992),(906,38689426536200734379425806),(907,198094285300995605387404460046),(908,594254744909323559267631226918),(909,309521584070553927758970847288),(911,3383607),(912,2434173912501107104681488659439663),(913,40213893525861084426401216250113294383),(916,3547447),(917,986403780672307293),(918,102816082665626),(919,576493741612089370),(921,1914089222441615402),(922,2842939),(923,14020088512500852293692),(925,3219829),(926,130307833077937),(927,218258695880776),(928,3099395317538511470598),(929,3285353),(930,222656742391880),(931,1585355587641417808),(932,111227595520068409375907920),(933,224306009833544),(934,4612122917624927993888),(935,32039633624114613744893962),(936,139104060121269),(937,3383631),(940,3481935),(941,3514703),(943,109415387251655096578826282),(944,186372858675272),(945,1544791853705740358),(946,3383639),(948,100615851294873),(950,3514711),(953,109416715953217789131284522),(954,3416411),(957,3514715),(959,1085496717980950733),(960,222659225526348),(965,132503433502889),(966,1089991519904424075),(968,109412615340170),(971,3383655),(973,1508763056686776390),(974,4464548965584470523936),(978,12322906983029065515087),(981,9335151511563212128460),(982,1139540462862172328),(984,13872528070710124806169),(989,63140926257732844179407098236942032968),(990,37480832969660159670714408),(991,2842959),(993,14564319433),(994,129208052998283),(995,3481969),(996,623996742093032377856596467912),(997,828762948696924295),(998,139104060383445),(999,3383667),(1000,2353044269853599608671035514503206),(1001,35063092006408789468790858),(1006,11142315338119512449038),(1008,205060126621702),(1010,138548934877277),(1013,102816753819802),(1014,3449191),(1016,1085496717645291693),(1017,1008923428546789520),(1019,4612231017210392854588),(1020,36573880323514957748928556),(1021,101716571013289),(1022,8855364950236311781438),(1023,9298001285247925452954),(1024,27918336062),(1025,28186771518),(1026,28455206974),(1027,38689869442725882091921470),(1028,1053958323832209555),(1031,1139544860908814445),(1032,8486322008206566809616),(1035,8043708236831950323793),(1036,85771571437601),(1038,8965964399368870363290),(1040,1008908579233275962),(1041,1058470170803527819),(1052,1053965468308422745),(1054,1558330689328922698),(1057,9298240006267967332527),(1061,123155504037921),(1063,8633778846318163615771),(1064,316947410253449497209351675926),(1066,9298140883638609731611),(1067,15100756113),(1070,1085487920612253835),(1071,9334894772295631700122),(1072,386272052453430792605783031834),(1073,4722645732437975711782),(1086,42041866001037499677332957946021740682),(1088,15100780694),(1104,73146911988722732079726738),(1118,1135030259722166361),(1121,626472622208528154501192302766),(1126,542278793643060787966204182550),(1127,1103514962096447634),(1128,702645111263797276),(1129,9150593952648576835612),(1131,95667176218673),(1132,12322934004627232383050),(1133,14832836817),(1134,13893189833),(1135,4612194984014522073136),(1136,103366643826845),(1137,9150621011627119288416),(1138,100615649837190),(1139,119857237205085),(1140,3449209),(1141,626464157735001993102588837936),(1142,103372086810108639601950742),(1143,3383599),(1144,12987052816778052313120),(1145,316949224343182217754622492704),(1146,13872496542763753201752),(1147,28723642430),(1148,23287824446),(1149,27717009470),(1150,4722911475605067776056),(1151,13909362977973501091862),(1152,576493191252230170),(1153,40546322231644941599426053730656018587),(1154,4722803380417380991008),(1155,8633913996643820191879),(1156,3383611),(1157,842270998598467723),(1158,1139534415280079048),(1159,3099395317540793450536),(1160,4722911482202137542712),(1161,3481959),(1162,38689869460746876463071270),(1163,4464634545523806371902),(1164,1058466873409683663),(1165,73148314112430563477061792),(1166,119311240388806),(1167,623996742093032377854448730280),(1168,38689795660246588066226193),(1169,38690090848697359413002288),(1170,129205167055014),(1171,91277699689437103546294314),(1172,4722645736836559159318),(1173,13960339527),(1174,10738671751),(1175,113643749955257346237980728),(1176,1139542662825058485),(1177,7708187196958688130282974519984208),(1178,4722911482201734832153),(1179,15100723345),(1180,1139534415481405600),(1181,316949224232551299505336025136),(1182,139104596893867),(1183,88521223381088),(1184,121504357154906),(1185,1139543212648366288),(1186,1013430323420307610),(1187,1139543212648317130),(1188,123709018415257),(1189,103914385932346),(1190,2596457950851484390713205973286944),(1191,1085491219751624864),(1192,3514721),(1193,1085491219751575712),(1194,3449143),(1195,3383643),(1196,316941969902793790644325793824),(1197,3416379),(1198,16913268865),(1199,824245053807550609),(1200,12802616916633994494044),(1201,11585037196439035699226),(1202,10537361542),(1203,1013431426891784399),(1204,1139534415280070816),(1205,1139534414675706009),(1206,139103322218696),(1207,120960977641619),(1208,3481903),(1209,614085966194320428728758779936),(1210,1103503417425625244),(1211,123709286916174),(1212,120406926311558),(1213,14698111110),(1214,3449175),(1215,3088727),(1216,4722830383871055749134),(1217,3547439),(1218,12654745684133082873870),(1219,2810191),(1220,139103053766856),(1221,1117015865104736310),(1222,702645114417979425),(1223,3416445),(1224,12550668427),(1225,213310893555784),(1226,986399381686542483),(1227,14765744275),(1228,102816552321087),(1229,837770148085915803),(1230,102816753819818),(1231,102815075868819),(1232,14698373270),(1233,72846488553454369890590864),(1234,12550627462),(1235,12550586507),(1236,12215238719),(1237,1062978718233223343),(1238,18136064262251954405949466),(1239,34758831188952051053969430),(1240,986402131471908998),(1241,12987084341976316379168),(1242,2892111),(1243,240186966904296145429062623246),(1244,1139543211977187537),(1245,3357703783267290365978),(1246,4243165518152600174618),(1247,16913465473),(1248,1896072624640409638),(1249,16644964481),(1250,8301989706252201984112),(1251,16644833409),(1252,120410483581133),(1253,1544791853705510950),(1254,8265069165717538734161),(1255,127005875364010),(1256,1035947768780996691),(1257,16242131027),(1258,13208413754460270542886),(1259,129204361674891),(1260,8634085096041432768608),(1261,102816149790859),(1262,9150670557827942449320),(1263,132505715417264),(1264,1135030266030686301),(1265,9298240006266692165771),(1266,1080987070167130256),(1267,3383659),(1268,1139531116342124698),(1269,316949224232533276310196650032),(1270,14698152089),(1271,127007553347719),(1272,8929070911221921120426),(1273,3449203),(1274,319423290368873197568212156442),(1275,1053962173465280650),(1276,86321998798998),(1277,8634062630277010899082),(1278,120410416038027),(1279,8486484158686758821927),(1280,120960977551494),(1281,14698152093),(1282,12766200861180406939674),(1283,8633918497494601515146),(1284,123707608735891),(1285,1918659564040838266886),(1286,113643749955256794804297784),(1287,3416435),(1288,91277847263391892178780174),(1289,34760454700612563551961138),(1290,138546586230899),(1291,113813010964614),(1292,37783101309053563100954672),(1293,12282159242),(1294,132502896590993),(1295,10738688147),(1296,114363102060679),(1297,13651153631026661179442),(1298,1053944579131490442),(1299,1139514622124392616),(1300,120410684874902),(1301,102261762416683),(1302,120960977617083),(1303,1089975025887764626),(1304,132505379938511),(1305,1058466322915647686),(1306,1139544861244612796),(1307,1261591),(1308,13208332681418425950255),(1309,37783396492986988307562525),(1310,9335169527061367455956),(1311,129207784136843),(1312,120410617782426),(1313,129207314800838),(1314,72846488503903778604712080),(1315,38690090848697359949873208),(1316,111225640025575111036100625),(1317,129757137567868),(1318,1139543212648317098),(1319,139104060407925),(1320,114363102224523),(1321,129205167063215),(1322,1139514622124327080),(1323,139102985822269),(1324,1139544862318485724),(1325,123153356161078),(1326,133056142303399),(1327,2040035),(1328,16242204855),(1329,1859767),(1330,1139531116342493384),(1331,109411541598346),(1332,1053962723153674387),(1333,1117027414004408500),(1334,139100906021032),(1335,4612231017210124419128),(1336,990912328639144083),(1337,3481963),(1338,134704738697416),(1339,139104060407989),(1340,15906234541),(1341,12685009069),(1342,120958896537709),(1343,11745444009),(1344,1035927981598785687),(1345,1053944579131490459),(1346,11585073225236054728730),(1347,896306371543924372040243961903),(1348,32644945066126123295170586),(1349,3416427),(1350,4464548963385447268384),(1351,1139544312227004627),(1352,12322906976431257542726),(1353,4722803382616941117472),(1354,132505044328583),(1355,1103514961828012178),(1356,8634058125577939419274),(1357,84122774093958),(1358,10268893322),(1359,13355960682153647882282),(1360,4722848401019082522671),(1361,1085497268072218825),(1362,1044962122311188519),(1363,842273747041992855),(1364,1612416766616289350),(1365,15100813336),(1366,13577366650333239574576),(1367,4722780864068645797914),(1368,1085491220020134095),(1369,9335137992516986142927),(1370,114852565094406981922807837),(1371,1058466323049865370),(1372,129205167022126),(1373,38689574245281106435366974),(1374,12550668422),(1375,4612122917624525439038),(1376,1089991520239968395),(1377,1058469622188712090),(1378,136349642858551),(1379,1013431426891849928),(1380,85770296074299),(1381,11476926603),(1382,121510599164104),(1383,13208386729563971436582),(1384,1090000317541212365),(1385,113813010833543),(1386,1080963428250878096),(1387,11409866798),(1388,851282596235452572),(1389,123709823778973),(1390,136904298930380),(1391,1013431426153570464),(1392,100063276130355),(1393,1892472),(1394,983142),(1395,113643749973274493660364825),(1396,13960298574),(1397,139104597278893),(1398,8634067138824709456076),(1399,1135037413930541228),(1400,120409141239986),(1401,13356005721448725102666),(1402,1121528813870252208),(1403,38689205292379185615208470),(1404,3357681261970483920902),(1405,123709622419609),(1406,9298244509318241820880),(1407,12765709902292852490266),(1408,114363102093451),(1409,316941969902793790644325449754),(1410,35063091961364546388115530),(1411,32039412254177976394006534),(1412,1139539913509396685),(1413,1139539913509298381),(1414,10268885137),(1415,8966171583096624423118),(1416,8670987639222433071242),(1417,576493741612023834),(1418,4722929496601989447742),(1419,34760417753075722844979214),(1420,9298240006267967471818),(1421,4722911452513108901913),(1422,76473708761179823164465352),(1423,76473708761179823231574216),(1424,113813010727047),(1425,132506252337354),(1426,15100747911),(1427,240187873635572358946872336410),(1428,130307229155533),(1429,13208413754460270772294),(1430,76473450479738993235148974),(1431,1139547611231781084),(1432,129206576603341),(1433,1058469621718966472),(1434,36574286156395326617550880),(1435,891425031574052344718489616454),(1436,8707921672962785788108),(1437,1139544312227045589),(1438,4722803382616404246560),(1439,123709354016928),(1440,1139544861982859464),(1441,34760417753075722844979226),(1442,1121528814205984976),(1443,1612380482799722594),(1444,76171182126839191989092411),(1445,13355974791),(1446,4612194984016132833342),(1447,123708816728209),(1448,10738679831),(1449,981886983818403975),(1450,626470506182420868841535291536),(1451,120960976576539),(1452,3039567),(1453,1508769654561849426),(1454,227808473316528056540720521230),(1455,111225787599529898527817745),(1456,27808651554919737570050070),(1457,264948488215860274008162517009),(1458,7708172398800220013494626989596701),(1459,264950604278852041718247342159),(1460,8458081755156015649691427482067026),(1461,1035942277397676171),(1462,579425459663903088503338655944),(1463,70730646931628794983317704),(1464,104580237416055585389371421),(1465,128454788449576875115470928),(1466,129207784521837),(1467,1139531116543705242),(1468,1540284404378034201),(1469,11437499272096421175334),(1470,198463056855046),(1471,1878064824006230098),(1472,76473450479738995181469900),(1473,34760602292582301121052751),(1474,120960977551547),(1475,1058466873409667279),(1476,12282232967),(1477,1310743),(1478,37783396502006285545832488),(1479,76473745650166570851860680),(1480,9335174027361318961352),(1481,120960976576587),(1482,76171182131347190535807180),(1483,1139543212648267957),(1484,3039579),(1485,132506990542953),(1486,1062978719844114637),(1487,7627077366491404415415201427030088),(1488,139103053611165),(1489,76473450484245341574242449),(1490,9335169527061367455961),(1491,114852565094406983399596124),(1492,132506990485703),(1493,132506990485680),(1494,12619077197076688879623),(1495,1085486820698218641),(1496,76473450488742895968469198),(1497,1504253408134668358),(1498,123624987840968476690931730),(1499,1139540462124204220),(1500,116008611299462),(1501,1139544862318362829),(1502,100065894137995),(1503,98416626581638),(1504,12655042961845294792792),(1505,76473192009122789901680778),(1506,128457260727661745998151750),(1507,132506990739537),(1508,73146911988722182323912850),(1509,8929066404872709161106),(1510,1139543212648243401),(1511,15975686546254390026262),(1512,13651108587333000847410),(1513,1089992070801293514),(1514,1085491220020101280),(1515,12618090917005437370447),(1516,13577366650333038387277),(1517,73148646149313139567640714),(1518,73148646153823889913397452),(1519,626470808782878213465190285513),(1520,534854176828936409132123234440),(1521,1085496717980852429),(1522,132505379938449),(1523,1585335794821406800),(1524,9187564045425740357849),(1525,101716906614956),(1526,1139539913106481325),(1527,1139547609687875765),(1528,4722888963654916128830),(1529,1139540462862180509),(1530,9335137998015416770772),(1531,12618117945200270843926),(1532,132502963167313),(1533,10738647067),(1534,230284353173706338266110836742),(1535,8892393620597372199057),(1536,130306826453197),(1537,986403230916870298),(1538,1139544862318100653),(1539,76473745663681218024734920),(1540,76473745663681217957617864),(1541,10537353361),(1542,1089994819580321997),(1543,851282596570955932),(1544,1103511116020621519),(1545,626472622208523650349258932396),(1546,1121523865061097589),(1547,69521204522110359302250644),(1548,34156139337730741036646417),(1549,76473708765686172778922184),(1550,1040445877025063113),(1551,1008927827197239452),(1552,767558189680284468151704805398),(1553,13960339531),(1554,121510599155912),(1555,1085495067505434827),(1556,1139543212648243404),(1557,113812742340747),(1558,9298244509318241714379),(1559,109413622153383),(1560,70729503089366741116346506),(1561,127007486197895),(1562,11437733490063571353655),(1563,1135033563760001095),(1564,123709823844505),(1565,9335169527061703000269),(1566,130306356682952),(1567,626472622208523650349258932401),(1568,114363102470279),(1569,1540294300586934294),(1570,87971467542675),(1571,1540294300586934342),(1572,111225898316026437949849648),(1573,16913399937),(1574,8486344547104015343750),(1575,37783396492986988576038937),(1576,3394610782213591580694),(1577,27808651491857247890653210),(1578,9187568543526937108682),(1579,1139547610023592096),(1580,32342566118351713591754831),(1581,9335151512112900833489),(1582,1544798451580813394),(1583,8892375600151817486536),(1584,76473745654662473696542925),(1585,70730278001255868154872008),(1586,73146985798218124566413458),(1587,1121520016837714127),(1588,1008891537675518010),(1589,534854175943384603354314457224),(1590,9298240006267967250602),(1591,1058470171273437386),(1592,111611974123661),(1593,86322065784966),(1594,1058448728716075162),(1595,94018647244934),(1596,1058448728715903115),(1597,1085495067438088337),(1598,123709890822301),(1599,120410617757883),(1600,102816485294234),(1601,1139540463198052540),(1602,240187873930756292923244126234),(1603,1049465718582927530),(1604,1139540462862295197),(1605,1058449279075868826),(1606,8892389104352958570671),(1607,119861331779730),(1608,132502896615594),(1609,14698094739),(1610,1035927981598785670),(1611,136351656902713),(1612,109413152407687),(1613,120960977551507),(1614,15101026461),(1615,74962403881183749829214386),(1616,132503030849552),(1617,8670987648019868237962),(1618,139102986313901),(1619,11437526291494759424041),(1620,1085497266528559277),(1621,1139531116342476954),(1622,35063091988392191936053318),(1623,842269349062525062),(1624,15975159617400802197518),(1625,8265082710607321956496),(1626,1135011021960085660),(1627,98416425255046),(1628,114852675792886373519163437),(1629,8929066404873044705419),(1630,1013428676904296593),(1631,120410416431258),(1632,14698152075),(1633,27717009467),(1634,13651113095329869160503),(1635,129204025663563),(1636,1612416766616289318),(1637,1878064824006098994),(1638,233104854622267),(1639,93694038682141518159069203),(1640,1261601),(1641,114852675792889122835497052),(1642,14161232019),(1643,14698569875),(1644,139102919409821),(1645,74960116115567355374223382),(1646,100065759912075),(1647,133055739748498),(1648,128107064975561),(1649,120410617364555),(1650,1013428677307007133),(1651,84122774159498),(1652,1139547610023583904),(1653,128108541304966),(1654,126458401448070),(1655,10738704523),(1656,127006949105834),(1657,1121528814205796553),(1658,129207784546474),(1659,12765583798204147130397),(1660,69520835587210740887519367),(1661,132502896558225),(1662,9298140851200600817696),(1663,38690238436166247341850686),(1664,102815075901590),(1665,106390195055573522660458525),(1666,1085496717980590253),(1667,623989789920938291659305222299),(1668,100954161410918088182415374),(1669,113257281757265),(1670,13577731441903123890273),(1671,9150566911255912357917),(1672,103366643761291),(1673,102816149790893),(1674,9335169527061367193780),(1675,76473487157030168680571050),(1676,842272098110234792),(1677,101716638163113),(1678,12416573609),(1679,1892466),(1680,1053944578527420462),(1681,12550611091),(1682,15100747926),(1683,120406858768467),(1684,15435685959),(1685,1139543212648112304),(1686,116562394013842),(1687,1892406),(1688,16107184225),(1689,16308101191),(1690,14698152070),(1691,21270163250965454835942610632910028832),(1692,1085495068646342832),(1693,103366039781434),(1694,8486430115490425069607),(1695,12483739711),(1696,100953939941868726341124143),(1697,1139543212648366256),(1698,73450877460084016599351430),(1699,134705208270977),(1700,120409141239978),(1701,1139547611231781052),(1702,29319845722926171457585174),(1703,6715263404610951700495),(1704,12550668445),(1705,9335151511563211866284),(1706,71032730812578761746538634),(1707,11208491143),(1708,7651057735),(1709,1058470170803527855),(1710,74962403921718345498804402),(1711,1099002567986659442),(1712,13577348635934797389872),(1713,127005405601927),(1714,96768768532615),(1715,132503232192687),(1716,1121528814205984944),(1717,1085497268139139241),(1718,12987016787981905813536),(1719,106390084321065885076029457),(1720,3246996296128092782662),(1721,1139547610761617589),(1722,1085491220020134100),(1723,1139544862318485692),(1724,1139547610761887925),(1725,11585037196439035723823),(1726,2596448045820012860174318277689370),(1727,1058467422225785007),(1728,1139544860908757149),(1729,1117024664621359272),(1730,13355929156955920621615),(1731,1085497266528452713),(1732,129207314809039),(1733,123708951314577),(1734,9335151509361906786461),(1735,4243165518151660650518),(1736,1116992773347287094),(1737,16644243545),(1738,14020088509750865256508),(1739,2039862),(1740,842273747645841542),(1741,891813343278465159),(1742,123155503849561),(1743,136354475475033),(1744,1080981022584717456),(1745,927825092632322126),(1746,16643792985),(1747,12281716825),(1748,129204428857483),(1749,1085491218744606873),(1750,1053962173465305226),(1751,12282183827),(1752,8855473083357954695207),(1753,12550586502),(1754,6936818041062713122950),(1755,918845935957803149),(1756,1121528814205788361),(1757,10268844167),(1758,12322888965331215573009),(1759,128657693171867),(1760,284755528844466890803396190234),(1761,37783101309046415067316241),(1762,1824026575072108616),(1763,13208386729564038815782),(1764,129207314800794),(1765,9298086833846011830353),(1766,7600761199081552486428),(1767,130305752514731),(1768,73143997065346777417973839),(1769,12282290330),(1770,13651108582384392953911),(1771,981899631557959818),(1772,123709555286161),(1773,100616052646035),(1774,1837537373954220104),(1775,8634112174271025463430),(1776,76473450479738993033724076),(1777,1035941725225443462),(1778,85768416796697),(1779,96768768565387),(1780,936862534228893835),(1781,1013424278857842825),(1782,15089702393262884872232),(1783,76473708761182573486997692),(1784,13355924648408021327914),(1785,1842038771873669164),(1786,940873120095325175170542043217),(1787,1121528814205796521),(1788,38689869460746876731506730),(1789,1914089222441812010),(1790,4722884429816101527578),(1791,1058466873409659027),(1792,100617126535303),(1793,120410483581067),(1794,1085496717913841871),(1795,594273788221420419294094819463),(1796,103371644061172647422713878),(1797,1085491219751624857),(1798,123709756661965),(1799,9335137998015349260457),(1800,1085497267669598384),(1801,38689795628726339617931296),(1802,123709823844433),(1803,76473708765680674817704089),(1804,1013430876934668495),(1805,1121528813467541680),(1806,921139219441970303187357696050),(1807,86321461862534),(1808,1121528813467697312),(1809,91276814245717717129969681),(1810,1035927981598785690),(1811,14314948153214964662301),(1812,13872496542763753201720),(1814,891425031574052344718489354278),(1816,117581244339748101895807014),(1817,9187564039926302974112),(1818,3911169165217732329512),(1819,9335174032310597722319),(1820,1139543212648169648),(1821,132506252443793),(1822,1139540463197847709),(1823,1085495068646301872),(1824,1139534415280013472),(1825,8670987648569691422859),(1826,129206173704365),(1828,1085497268072161425),(1829,114363102445643),(1831,579425459663943621449942139083),(1832,1121520017038999712),(1833,1666395641519759410),(1834,32039633624114613744893979),(1835,76169927396920719559073873),(1836,11812519982),(1837,8892344074405005230233),(1838,13208332681419029930031),(1839,1121528813870096557),(1840,4722803375469108658198),(1841,1116971878935371792),(1842,1121528812259319953),(1844,100617059377297),(1846,1062978719373934731),(1847,113259361722383),(1848,91281500088015305449005094),(1849,200662080110598),(1850,35063091929821754662772762),(1851,596758433823993266230007300240),(1853,1824007880823758854),(1856,98967926169768),(1857,128105185681579),(1858,108203104088588605979025455),(1859,9298275989428407902297),(1861,1085491220019675289),(1862,1035911484024823897),(1863,1134990677303369817),(1864,71032730817082911062605962)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x103c56e8681184d 0x38ae1148858984f 0x1db42394e2f80d2 0x231c3b1846e9c8f) (w 0x4d40224763986e 0x18441e580810412 0x4d64e5846e808b 0x11ca4e5c169108d)) (q (w 0x1ad4060818d130a 0xd143cd83d8930b 0x393632d88928f37 0x211c439830d1af5) (w 0x314a733c897111e 0x182c2a64c5381f6 0x10543028b389cd7 0x39f65f486889cf3))) (q (q (w 0x123624684930e95 0x542249c5df1951 0x1e0a73fc10702ce 0x12042998e8991f6) (w 0x71c2df4e938d86 0x152409d80e69d2b 0x31e608c8c788277 0x1aaa74bc98f1001)) (q (w 0xdec0194a97952e 0x3a660e889008067 0x564078810710c1 0xdc067815502ae) (w 0x21443986b51b4e 0x218632f88950cca 0x6f41bf8b230499 0xbdc19f87cb1376)))) (q (q (q (w 0x8b411589f703b6 0x3c44d2819f124a 0x222449b89a702ae 0x8b274dc08510e6) (w 0xadc0678a1b1bc6 0x12244174e9d8cca 0x3a746928e9b1d3f 0x222421888611116)) (q (w 0x31e2430c65f112a 0x35544d382b5856a 0x13744454e9b94c6 0x54c0b78167108e) (w 0x2814078838718a2 0xd1423a87670eea 0x3a762d383cd0962 0x327442380f517f9))) (q (q (w 0xfcc1f780671116 0x281401d8e9d102a 0x1dd454883d91766 0x31443b587670eb2) (w 0xf34042887308ea 0xd1425885a7070e 0x1d646a082ee80cf 0x30424387791326)) (q (w 0x3c44178a051376 0x2ec25881571a4a 0xf3427284e105df 0x5a46804bfd80e2) (w 0x2144398bfd108e 0x19143b94bfd8176 0xbfc44a8a8b038e 0xc7408384810eaa))))) (q (q (q (q (w 0x225c4238d710f4a 0x222c26d84dd07e6 0xf34042887317fa 0xd1425885a7070e) (w 0x222a322c4d500ce 0x39fc42384dd126e 0x2144398645102a 0x222a322c0670176)) (q (w 0x5bc0b587738d6e 0x11bc03380bb02aa 0x191425c877712fa 0x20ba5fec345070e) (w 0x222c69282ef08fa 0x2ff440a83eb07e6 0x31643bb897d08de 0x19c05d86450972))) (q (q (w 0xd141e685a7070e 0x2d7403983d280cf 0x2f406a83810262 0x1bb43ac897d08ea) (w 0x12ec3be87790eee 0xf4a06ac48708fa 0x32342a241319c2a 0x29fc114820b049a)) (q (w 0xe1c44781e71356 0xbbe1bf8b851112 0x33406782b50011 0x224c14b82ac856b) (w 0x11f632f8663112a 0x11f2243c19f1249 0x211c07882b509ba 0x11f608e8889020e)))) (q (q (q (w 0x1ddc4be80d517ad 0x22340cb84310976 0x122457140d5910e 0x2d840608d2e8c8b) (w 0x56400580d50c8a 0x2224449843101e2 0x222c1f989b281ab 0x56406a882f02da)) (q (w 0x255c3c186b5110e 0x3c444984310976 0x120c6e040d59112 0x5bc0b5888b105e) (w 0x56444980d5102a 0x219206ac88901e2 0x398444780c108fa 0x2c0c1578433070e))) (q (q (w 0x5bc444888b0906 0x21cc35a8159023a 0x191600580f1010a 0x1916322816b105d) (w 0x221a581cc431111 0x15444464b5d870e 0x47c05189fa97fb 0x21cc53682fa9a03)) (q (w 0x19944464d2f810a 0x385621880669a83 0x1ec2730cd55111e 0x12c4730497f92fe) (w 0x3986443808510e6 0x25fe5fb863312fd 0x39846ef81e71929 0x26a40428873111a)))))) (q (q (q (q (q (w 0x139c4e54e7f9112 0x197473f4e9d9116 0x1fac68e8d189d43 0x26a405081150602) (w 0x3a8e0428873019a 0x259c3888ce10521 0x10344c488969d4b 0xcfc30c83e30d32)) (q (w 0x279c4c784730b66 0x35343c187850eca 0x222c0bb84830a6e 0x20bc35a88931d4a) (w 0xc0c09f84d502b2 0x15ec1be46198cb6 0x8ec2068c9f0456 0x13f40bb81bb005a))) (q (q (w 0x225c65584f910be 0x12246ae88930e36 0x186444a8c970956 0xc0c4478d0112ea) (w 0xdfc0e381e703b6 0xc0417e84d5027e 0x2ec5388a4109a6 0x28c0508115000e)) (q (w 0x2664063882f1352 0x3a8c0428873019a 0x12e46d68b5c805b 0x225c445877512da) (w 0x25fc21888510ece 0x56435a889317ee 0x222404288731332 0x3574244888f09aa)))) (q (q (q (w 0x20bc44a80ad192e 0x21cc4cc813f108e 0x157c750423b810a 0x8ec32d840d9126) (w 0x1c002840c8477 0x26a408a8c750cb6 0x221a206c08510e6 0xcfc4fb84ab9a66)) (q (w 0x19dc3f3876508e6 0x225435a8d5d0c62 0xcec2568b288af7 0x8f43d586a7066e) (w 0x66c428822b1116 0x24d442f88470c62 0x10c473f88971296 0x15ec449855f12fe))) (q (q (w 0x103444a8c970912 0x219400380050d6a 0x22244cc8159105e 0x21cc08a89a918ea) (w 0x1c002823b010a 0x21cc08a89a918ea 0x136c74e423b810a 0xb411d82fc881b)) (q (w 0x33405080a3018e 0x2ec0428873022a 0x38546278ae4805b 0x34cc628423b911e) (w 0x8f468c4619870e 0x6842bd889104c6 0x359444a8c970912 0x22340d0c65b1502))))) (q (q (q (q (w 0x224c30c84290cc2 0x219405d840d0476 0x223c04288731332 0x221c064882f1112) (w 0xb4004801d13ee 0x2ec0d0423b9352 0x27dc44380c9105e 0x26a40168009003a)) (q (w 0x1984446808510e6 0x2ec30c84290343 0x27dc4438889111e 0x18660168009003a) (w 0x1ddc4be8bf715c5 0x10c470a84b9111a 0x20bc05d86191126 0x27dc44383870192))) (q (q (w 0x22240168009003a 0xc5c54b4619911e 0x15f40dd818510be 0x157c70a888d0e5a) (w 0x21cc44789a91126 0x10a4033471b810a 0x223c33081a1111a 0x225c30c84d50e36)) (q (w 0x744fb88870476 0x52c44480090036 0xb404288731332 0x8ee39681848343) (w 0x794180826314fe 0x32ec04288730c33 0x26640a589a90342 0x27ea0d0c08510e6)))) (q (q (q (w 0x51c26084ff152a 0x93418a82fd050a 0x31c40428873030a 0x30642e2894a850b) (w 0x8f4136889105fa 0x359411782850302 0x2444781590e5a 0x21cc4cc814b1976)) (q (w 0x5dc40a89a9010a 0x52c65d80090192 0x26a404288731332 0xcec22044ff9116) (w 0x20c1f189fb074a 0x120c4668d6509fe 0x56405d86b51116 0x24064882f003a))) (q (q (w 0x26640a581a11976 0xb44d4808510e6 0x1eac13687fe89ff 0x93451684550302) (w 0x3034207854112ee 0x5a40b783cd1442 0x32ec0048d650e5a 0x21443989990296)) (q (w 0x32ec27f8bdb1352 0x26640a589a9005a 0x13fe04288730342 0x15044bb84391459) (w 0x1b8238dc08510e6 0x22445bc8aad0852 0x1e2411e87650f8e 0x120c29d82850f06))))))) (q (q (q (q (q (q (w 0x8bc38d888b02ee 0x1cb46b283e70106 0x1ad41e68a21197e 0x52c0ac89a910ca) (w 0x21cc0d0888f1332 0x32441784ff010a 0x2242142c02d0012 0xfcc1f88815047e)) (q (w 0x1d946b287830a76 0x219435a848316f2 0x21cc4cc81591352 0x1c6e064882f010a) (w 0x15fc6168afd099d 0x1d9424487e70cf2 0x196c23a8895192e 0x20743308317032e))) (q (q (w 0x1ad411e80af030a 0x20bc04288731352 0x25042e18a8e8f13 0x1ad45568601112e) (w 0x1d942558474903b 0x22441fa881d0f82 0x1cb46b2822f0f12 0x12c444789a90176)) (q (w 0x205427f84390192 0x10a438d888b02de 0x221c0d0814b13f6 0x26640168009050a) (w 0x13fc30c808510e6 0x21cc4cc814b1352 0x98c0c241a1810a 0x31d43968a7f145e)))) (q (q (q (w 0x52c0d081e71916 0x21443989a91332 0xa1633181a1805a 0x2470a878d1111) (w 0xad4447802d019e 0x224c04288730342 0x68414288871a82 0xa160d080cf142e)) (q (w 0x21443989a5154d 0x33c0048285009e 0x15ba016c02d0342 0x22220d0c6250536) (w 0xb404288731342 0xa6e0168156850b 0x225c5ea840d01a9 0x222c1fa8c1b1122))) (q (q (w 0xcec3ac852107aa 0xea44238779066e 0x269408384bf0746 0x21cc14d80f10232) (w 0x10c430b84b1010a 0xdfc1e68669050a 0x2fc1b18740856b 0x12245fb807d1ae2)) (q (w 0x4ac07a84e509c2 0x5b4423882f01f2 0x5643a3888b02d2 0x12e425f80f102a2) (w 0x1b943ba897d0f06 0x1d743aa87570ea6 0xa14218802d07aa 0x8c07c84be80fb))))) (q (q (q (q (w 0x1dbc3b386e70eea 0x219464b80c117ee 0x199441786690862 0x11dc4238b17111a) (w 0x152c2a2816902da 0xf9c1f583f31116 0x334a011c28500fa 0x170c2e98897081a)) (q (w 0x298c4d4407d8d6a 0x1f603e89ab0b76 0x11dc6238767131e 0x2244445854b0a8a) (w 0xf9c1e783f507e6 0x21cc1428387111e 0x1f443940f9810a 0x15dc492407d810a))) (q (q (w 0x185c2ae86651352 0x1f043b28bd686c7 0x235c3328601111a 0x16ec0f385c31352) (w 0x21cc14286b50b82 0x261c5eb43a9810a 0xd8c1d443eb8a4e 0x1f4448808510e6)) (q (w 0xa140b6882f0912 0x11dc1f5407d931e 0x26643328549111a 0x1c4042887300fa) (w 0x3e41428387111e 0x542038c2b50046 0x214439899908fa 0x1da405e882e80fb)))) (q (q (q (w 0x137426b88470702 0xa141c3888f08fa 0x188a1b1c08510e6 0x283431a871d04e6) (w 0x1ad404283810da2 0xd8c25d43898712 0xe24061808d10ca 0xd1c3b288e91886)) (q (w 0x26dc3c187870682 0x120403e81590e8e 0x10c401680711116 0x3e41428387111e) (w 0x283c3ba82b50046 0x20bc0608bf680e3 0x26643a3888b02da 0xa14042887310ca))) (q (q (w 0x1d9c1eb81970cca 0x3e403887850eaa 0x8e1e682b50046 0x21cc0a88b891349) (w 0x1f60168071810a 0x23a462383410711 0x1e0c3c387650f9e 0x3d405f89590a6e)) (q (w 0x211c4288dc109ba 0x59c445882f1b3a 0x1ad40ac816f02d6 0x266207ac2850862) (w 0x21443980f500fa 0x3d6016815480fb 0x22342ae89a71cc1 0xa14016808510e6)))))) (q (q (q (q (q (w 0xad61e680f98c2e 0x21ca1a0c1a31b65 0xd8e01680851b66 0x29cc2068a7d0b61) (w 0x2814423877901aa 0x55c078810705ea 0x12c4016808510e6 0x223c14284310c2e)) (q (w 0x223c1c38363038e 0xad41a08925045a 0x8c737885901ea 0x21cc1e6807d102a) (w 0x8e142802d010a 0xd041aa892513ed 0x1204642407d934e 0x185c430866681eb))) (q (q (w 0x12c40ab89a500fa 0x214439802d050a 0xdfc25f43638cd2 0x1f0417a89570b82) (w 0x8442c085fd11d6 0x1ad42e185d31122 0xe26078808510e6 0x16f453b82f51a29)) (q (w 0x19a404288730712 0xf9c5b987d48713 0x2ac42a2861f1122 0x185c3538ba50c62) (w 0x2d1c15c43a98cd2 0x1f0415d82f30f2e 0x235c2fe893b11d6 0x21f4591447d8b02)))) (q (q (q (w 0xea42e1847d1122 0xe244478dad0aa2 0xa1421884b10d6a 0x223453188590cd2) (w 0x5bc08c89a90cca 0x20bc244802d02aa 0xd8c14d89a5164a 0x221c04288730c2e)) (q (w 0x10346be43898046 0x12241c488970c66 0x26940aa8b25105e 0x1994446829b01e2) (w 0xb404288730d6a 0x221c1b189a9050a 0x3d442340238046 0x55c0ac80f1020e))) (q (q (w 0xb4042887302aa 0x10c4011888b050a 0x197c4d44023850a 0xad632e82b486c7) (w 0x249414f8acf111d 0x7c1bf88651b1e 0xf8c1f0865f067e 0x56444689b307ce)) (q (w 0xad4443815500fa 0x1de44ab89130f06 0x41c42384dd0976 0x21cc35a80f1134a) (w 0x10c4258802d010a 0xa7e1b1888b050a 0x8c44a802d02ae 0x244c50781a0856b))))) (q (q (q (q (w 0xcfc23a876b0ece 0x12c444789f70aa2 0xb44d382850862 0x9320d0c08510e6) (w 0x29fc53c8add1562 0x79c2de8cf514a6 0x197c43280c10342 0x157407c8d25105e)) (q (w 0x21cc49b865d111a 0xad430b802d010a 0x225a07cc023112a 0xd8a0d0c6ab081a) (w 0x8e011889501f2 0x1e0c6aa87970d99 0xfcc5b189b3111e 0x211c26e8645102a))) (q (q (w 0x21cc35a80f1020e 0xf3414284b1010a 0x34a40ab800302b2 0x61c1a08db3111a) (w 0x21cc01686631332 0x8c72640f9810a 0x18c1b58678856b 0x1b9c3ac87e701b6)) (q (w 0x11cc3b7876b0eca 0xa1435a834500ce 0x198444640db8912 0x325c06080db0683) (w 0x5bc40a815910ca 0x198c44a816d105e 0x21cc331899881b7 0x61c4924363810a)))) (q (q (q (w 0x11cc3b589130ade 0x153c2ac888d1a52 0x26a406089a71aaa 0x223c244866310ca) (w 0xd8c0b680db105e 0x21cc14284b1005a 0x36e44a83cd010a 0x21443980f91249)) (q (w 0x222c33180f99352 0xabc423436b81b6 0x21443980f1020e 0x198c4cc829b02b2) (w 0x12041b5888f070e 0xad444a80db1116 0x224c142808510e6 0x161459a42b58046))) (q (q (w 0xf8457c863107ce 0xdfc1c683851aba 0x120407a82af0852 0x11540d08b6081eb) (w 0x3042bd8429087e 0x5b44178c970912 0x196c44a80f51116 0x7c11682f505ee)) (q (w 0x3c40ac888f13ee 0x224c1b18119022a 0x41c423800b0046 0x26a403e888d10ca) (w 0x12c44d282b5110e 0x214439802d050a 0x160424489ea81eb 0x196c4488895192e)))))))) (q (q (q (q (q (q (q (w 0x222c0b6840f105e 0x8bc1bf83e7164e 0x7c11483e507c6 0x223407a892503ce) (w 0x12c435a89a900fa 0x26940788159050a 0x224c15a888706c6 0x41c423802d0046)) (q (w 0x224c331808510e6 0x198c4d440238046 0xb4011815680fb 0x196c06d88868047) (w 0x2664011854107c6 0x36e04288730cc6 0x6146028083084d 0x221c13182f307c6))) (q (q (w 0x145407c8d2f0c8e 0x36c4458517183e 0x29fc1148999003e 0x79c6bf8663124a) (w 0x269401182850962 0x214439829b020e 0xfbc031407d80fa 0x1de440a87590f4a)) (q (w 0x19e292864500ce 0x7c44689f7110e 0x135414284b1034a 0x269408c80f10046) (w 0x223c14d8107108e 0x21cc331899900fa 0x19c14240db810a 0x2694078802309aa)))) (q (q (q (w 0x223c14d8107108e 0x21cc331899900fa 0x2edc28b4067810a 0x8ac2a0873d05ea) (w 0x221c6d683e1045a 0x41c08c82850962 0x26a4011807d1b7e 0x21443986631332)) (q (w 0xd0203ec0db0536 0x2662033c07d00ce 0xb41e680d500e2 0x8c26a82850962) (w 0xa6c0838847134a 0x1c6033808510e6 0x222c14f82ad1129 0x3c401184d5050a))) (q (q (w 0x5540ac80671126 0x225203ec29b005a 0x11d424480c11b2e 0x20bc1f1833f188e) (w 0x55403e854102da 0x1ddc4be8071110e 0x19c44984310976 0x8c26a829b01e2)) (q (w 0xf8a011c02d050a 0x10c4557402d8a82 0x107c20c8b9080cf 0x1f61f383d280e3) (w 0x216206ac431097d 0xa2435540db9942 0x3e611e885881eb 0x14320d0c55116cd))))) (q (q (q (q (w 0x26fc56e841502d2 0x312a0d2c95d1896 0xf844ae89bf184e 0x25744df8add082a) (w 0x16ec46542859896 0x15742bf87630aa2 0x2d143068431118e 0x185c56383c71112)) (q (w 0x105425084771c9a 0x257462589bf15ba 0x10c409a429b850a 0x8b426581871112) (w 0x91400380470882 0x166c104808100b2 0x11430883cb0afe 0x11dc72686170c1a))) (q (q (w 0x2b7420a854b0936 0x1164ae8c4b137e 0x232c5c18c551111 0x30dc02285c30baa) (w 0x11dc7268617118e 0xa6c1428887034a 0x257462589bf15ba 0x1742022c9bf0cba)) (q (w 0x16cc0fb803d1ce6 0x1db45458bad0b5a 0x10d43cf87990eb6 0x15fc3b185690f36) (w 0x393446585510c1a 0x221c1d584770bd6 0x2d1461b88c706fe 0x2b7420a8045077a)))) (q (q (q (w 0xa144ae89bf1896 0x221471d89a2807b 0x2b444448b4310aa 0x2d14463855d007a) (w 0x1141bf83bd184a 0x185c0d28285110e 0x105425084771c9a 0x257462589bf15ba)) (q (w 0x139c4e5854a807b 0x105425c804589aa 0x2f5c3b387750862 0x128424d8b33110e) (w 0x2fa42c9888d08ee 0x185c5688889007a 0x26fc56e8c4b1c9a 0xdfc2dd404792ba))) (q (q (w 0x17542c9855d008e 0x2b74726861717d2 0x11e4ae8c4b137e 0x310c02cc0c11b2d) (w 0x3934252882f08ee 0x2ba2040c95d137e 0x1dd425c837f070e 0x105402280810ece)) (q (w 0x11c01e888f15ba 0x26fc6258e4d0862 0x335c220404592ba 0x219406089ae8103) (w 0x28940048187033e 0x132c078811b022e 0x4d65c28873061a 0x4d40d2c6811859)))))) (q (q (q (q (q (w 0x185c73788590102 0x38ec252882f0936 0x1c442a58169108e 0x105425080451112) (w 0x393401e804715ba 0xf64ae89bf1896 0xdfc1de8b9b0f35 0x22342a8803d18aa)) (q (w 0x11c4478e4d0c2e 0x2b7420a80451112 0x221c4ae8c4b137e 0x222460689bf0cba) (w 0x393430b8add008a 0x39f201ec95d137e 0x1160c081bd0cae 0x8b4023c16f0489))) (q (q (w 0xf842db83e3185e 0x2bf4105865f008a 0x103c4a78e3f0c1a 0x393430b803d1562) (w 0x4d64ae89bf1896 0x363c7058059105d 0xdfc44484d5067e 0x393455883e10e22)) (q (w 0x16644ae840f007a 0xf8c62589bf026a 0x166625895d081e 0x2aaa09ac3bb0745) (w 0x365a104c95d0182 0xc343be86df150a 0x225c42380fb061e 0x22244df8e4d0862)))) (q (q (q (w 0x260c7378220850b 0x82423a876f02de 0xd142a686b5031a 0x221c01e865d111a) (w 0x26fc726843100b2 0x71c32f886512ba 0x21cc6aa85c110b2 0x157426a8135050a)) (q (w 0x151402c86170cba 0x26fc7268889007a 0xa14439429b92ba 0x363c1bf8823050b) (w 0x26fc72688890412 0x13542a6829b1b2e 0x197444683450aba 0x257472686170a8a))) (q (q (w 0x16444389bf007a 0x151427a80808537 0xf44df8e4d0c2e 0xc3434e429f92ba) (w 0x39f43188897108e 0x25543fa853f0576 0x3c417587311212 0x17040e3829f09a6)) (q (w 0x170c32e855d09aa 0x1534104859919e6 0x197c432887304ae 0x185c2a2829b0e22) (w 0x312c01e895d1c9a 0x30bc1be429f937e 0x15320d4c1a9002e 0x11e01e895d008e))))) (q (q (q (q (w 0x8b449285b7053d 0x175c02281a9008e 0x16646798e1b0cbe 0x151432e829b0e22) (w 0xf44ae8e4d0c2e 0x15340b489bf1896 0x223a022c03d12ba 0x1c4444484310342)) (q (w 0x221c57e857f0b32 0x197444684d500b2 0xf44ae8e4d0a8a 0x11602289bf1896) (w 0x12ec23a80f116a1 0x1d543ab877512fa 0x22241a285270862 0x19742a08711111a))) (q (q (w 0x221c4df8e4d09aa 0x257420d83e700b2 0x8246cb40479896 0x8a40f382848537) (w 0x18240238e6f10b2 0x31f4388855d1672 0x393430b84d50cba 0x10542108059137e)) (q (w 0x257462580450836 0xaec3188e7c808f 0x1ca4507853f198a 0x10c423a876f0ece) (w 0x11402c88891cf2 0x393430b865d0aba 0x197c43282091896 0xf40238549137e)))) (q (q (q (w 0x2e4c23a428592ba 0x1c9c3ac876d07a6 0x193c73e429f8e4a 0x341411e860b030a) (w 0x61c0c688590456 0xa7c29f82a70576 0x221c35a8257050a 0x11405783e700b2)) (q (w 0x185c32e855d111a 0x21941048c4b1c9a 0x11c2a489bf0cbe 0x149a142c95d007a) (w 0x1dac42c87591cde 0x10c4304847514a6 0x16444388891672 0x11420a842107ce))) (q (q (w 0x185c32e855d111a 0x21941048c4b1c9a 0x11c2a489bf0cbe 0xa14439895d007a) (w 0xdfc6468858855b 0x221c29383d31cde 0x312c21083e700b2 0x10a451642af92ba)) (q (w 0xabc3ab897d08ea 0x8241428873055a 0x1974446865f10ca 0x11c2a48045137e) (w 0x26fa023c95d007a 0x11c1a2888d0cba 0x1892023c059110e 0x10a432f887315c2))))))) (q (q (q (q (q (q (w 0xdfc3888aed170a 0x283c54883d31112 0x15a43cf87990eb6 0x164c44683450aa2) (w 0x221c4df8e4d0afe 0x106c20a83e700b2 0x223c4ae8c4b008a 0xdfc5c24285808e)) (q (w 0x14fc3ac887307a6 0x82423a829f0ed6 0x1a2415d865f10ca 0x2bb42a4842908aa) (w 0xf44df8e4d0e22 0x10541f38059110e 0x312c02280af0836 0x826142804712ba))) (q (q (w 0x11d426a829b0a91 0x1d5c3ba897d0972 0x10c41c38a910eaa 0x26fc72682091112) (w 0x164443803d12ba 0x11c447804507ce 0x11632e888c807b 0x221c4df803d068a)) (q (w 0x124053403d80b2 0x21a023c3e1010e 0x81c0c24059847e 0x826698888a810f) (w 0x223c449872110c9 0xa6e42c8285911a 0x1aa214fc4930489 0xab601e8d73144e)))) (q (q (q (w 0x25b4157cba907c5 0x270c4e3840f1562 0x37a464a42b5807a 0x270c4e3840f1b5a) (w 0x10a42188d5e86c7 0x1224705882e86d7 0xc3c3bb897d08de 0x143c26a8895108e)) (q (w 0x13e41f1833f1112 0x271c207803d1562 0xd8c42c43899386 0x223c36f82eb03a2) (w 0x15b21b1c88901f6 0x3140c884730ce2 0x12f41c6838515f2 0xd8c3b7877d0f42))) (q (q (w 0x224c07d866310ca 0x223c44a888d108e 0xdac127843106ba 0x13541c488890ab6) (w 0xd3c1a8833f0a1e 0x2ac44b684f907c6 0x270c4e3840f007a 0x21cc4d282fe869f)) (q (w 0xd44352869f069e 0x25b415a85d307c6 0x271c207803d1562 0x29446d642ff9386) (w 0x25b415a85d305fe 0x270c2078ab109f2 0x2a6215ac03d138e 0x142c4bb82ff94a2))))) (q (q (q (q (w 0xd3e1e6803d0a0e 0x1a240de87510309 0x182c3048a310c96 0xeec1f043638402) (w 0xd3c104836305fe 0x19ec5dd434f807a 0x8242ee860d0713 0xe3601e854505fe)) (q (w 0x25da1d4c3630079 0x6ec0de86890c96 0xea41048249049a 0xf4100834f071a) (w 0x8221c6c2b5079a 0x141c5c743a992ee 0x82420484030752 0x24f21d5c3cd007a))) (q (q (w 0x378a1e3c03d0c96 0xfbe0f883cb8006 0x183c23ec59b0559 0xf2e1e581ee8957) (w 0x138616b82d90309 0xe9c27fc3c90d91 0xf1c1f783cb13b6 0xe34518865d080a)) (q (w 0x2a621d5c2b50756 0xf1e3088a510bba 0xf434584311281 0x142c17f45179a62) (w 0xeac1e382090a8a 0x31421c6c03d071a 0x250441788650182 0xdfc26a803d0d16)))) (q (q (q (w 0x5b41f183e1067e 0x224c28b82091a62 0x15142a6865f0cb6 0x17fa1d5c209056a) (w 0x1f04193c2a5064e 0x86c38988ef12aa 0x1ad442c88d7031a 0x14860c08e06878f)) (q (w 0xf1c0f383230d92 0x5a40b6882f0182 0x1974448888d10ca 0x1a9c2e185b70cbe) (w 0x141c4b4893d0d56 0xeac1f383a90c96 0x71c15a83cd0412 0x21ca1d5c03d071a))) (q (q (w 0x1a242cd82ad18a6 0x25f45bc882f09c2 0xdfc21884b90eee 0x196c43285bb1126) (w 0x211c445865f14be 0x13545d0896d0606 0x71c49e8a590d52 0xcf22acc03d0ba6)) (q (w 0x192c2bdca311662 0x174c6dc88890ab2 0x36e42bd4559807a 0xeac2ac82b48af7) (w 0x21c5db438d871a 0x182c34481bd0ea2 0x27d21d5c03d0e7a 0x2194423825701f6)))))) (q (q (q (q (q (w 0x1544114885903a2 0x197c32d88930862 0x2e84447888d1112 0x12ac43986a7007a) (w 0x19741c6803d0c96 0x101419e864b0756 0x12ae15a840b007a 0x20bc4c684dd0a69)) (q (w 0xc74445884710ca 0x216414288730a6b 0xa240c287fb05b2 0x1a2432f88930576) (w 0x12ac2ef86050cb6 0xf9c2f5838d0cd2 0xcf432e864b1112 0xf415a840b080a))) (q (q (w 0x26744f844ab881e 0x196c14288730ab3 0x17fe15d86690cbe 0x18663448605176d) (w 0x19162f585ff1c55 0xe341d584ab0c32 0x101419e865d0c96 0xeae01e82b50816)) (q (w 0x2932255c0fb1359 0xad401e83ab14be 0x6f430943ab871a 0x16645b746578b36) (w 0x184457a86130bba 0xa240c2469d9c72 0x1aa2366c03d0926 0x1a1e34e86070d0e)))) (q (q (q (w 0xf8c32f8c2f0459 0x1a1c30685df048a 0xf434e838d0d9a 0x1a1e15a83ab0cae) (w 0xd44373c65f1929 0x63443243518cba 0xc443da89830436 0x223411e885903a2)) (q (w 0x27c44398185111e 0x197c32e864d0d42 0x177c2e986070d12 0x196c11786b50b86) (w 0x124c0c246a1807a 0xf43568a770e27 0x29341d383bb0e37 0xf842ae859b16d6))) (q (q (w 0x1a846dc8b450c1a 0xeac34e86870cb6 0xeae1c682b5007a 0x84c02d804907c1) (w 0xdc434482910d3e 0x142c2a683e312da 0x16e32d85450a1e 0x92402d865f1a2d)) (q (w 0x196c1d58209071a 0x25b202dc03d056a 0xe3402d83e306a2 0xad41d582090a8a) (w 0x176c106405b807a 0xf415a838d00b6 0x33145cc830e80b7 0x18c44f8886510e6))))) (q (q (q (q (w 0x167c344865f0522 0x614444884712da 0x13542a6838d00b6 0x196c44985170a1e) (w 0x8242a2803d056a 0x33842d0405b8756 0x60432686890cba 0xeac01e82b500b6)) (q (w 0x224c6118d8e80b7 0xdf432d80c1067e 0xb640e081c3105e 0x222402d84d5056a) (w 0x8242a2803d12da 0x2dc469d41c18756 0x34c4345865b1126 0xf4104850f108e))) (q (q (w 0x63415287270ef6 0x1ad4446822910b2 0x16c15d838d056a 0x21941d582090a8a) (w 0xb5c41780c10cba 0x61412682810512 0x16c15a88650382 0xb4c0c241c18756)) (q (w 0x16c15a81c1059e 0x70e32f82b48383 0x15340e1816d05b5 0x60c02d83ab0412) (w 0x35202dc1c102fe 0x5a44b441c186fe 0x70e1d58209007a 0x21cc18080a1145d)))) (q (q (q (w 0x83607880fb02ae 0x216446b818d064d 0x21cc5f7818514fe 0x1ca436f87c7150a) (w 0x83425f877d0ef2 0x10c40b6882f0182 0x170c2ed830306fe 0x219444685c11126)) (q (w 0x196c3d586a70d56 0x1ad432f865d14be 0xad432583e7071a 0xea401e89690a0e) (w 0x8241e6805b0806 0x211c44483ab1122 0x604126405b8386 0x7b429083228387))) (q (q (w 0x170448181370012 0x176c35584cf1936 0x2e4432587c50736 0x383420483a9171e) (w 0x82427c85450a92 0x297c32e803d079a 0xa6a106c2b500b6 0xa0615d88731a3a)) (q (w 0x131c14dc0b508c9 0x10ec51742cf823e 0x8ac1678cab140e 0xa040898ac1170a) (w 0xa240c282d90372 0x19a430286090d12 0x19742f5865b0cbe 0xce45c88aeb0d56))))))))) (q (q (q (q (q (q (q (w 0xad43258a590676 0xb3e01e805b041a 0xb4e2cd86570d11 0x2acc16dc17702a5) (w 0xc3e01e805b041a 0x131c1878c1707c5 0x614147831f08ca 0xb3c1f082d30d9a)) (q (w 0xce432586ab15d6 0x16c10682b50cba 0x20426642cf807a 0xad402d82cf0cb6) (w 0x45c54a8008861f 0xe4c1ce833d061e 0xad432d82cf17a6 0x142167c05b041a))) (q (q (w 0x1461ce8b0114a2 0x16c16788dd1311 0x1fac512430f807a 0x914028830f098a) (w 0xb4c34481850352 0x1a7c2e9861300c2 0x36e420585990bbe 0xb3c4c485010a0a)) (q (w 0x16c32f865d041a 0x822028c03d056a 0x1b3202dc9c30942 0x142030c9c70cae) (w 0x2a24715420d8f86 0xdfc516887307de 0x18241cd888f01e2 0x1f342ef85c307c6)))) (q (q (q (w 0x197465586ab0606 0x116c01e898908a2 0x1441068393067a 0xb3e20783e2856b) (w 0x289215ac2b5138e 0x2a240048859003e 0x223c4b78a2d10e6 0xc0c3e685c308a2)) (q (w 0x3c401e845b0d56 0xcf42288cab056a 0xf410680511312 0xe6c1ce839306fe) (w 0x270c56e8208856b 0xad60288393056a 0x126c187c65b17a5 0x1444e1820909f2))) (q (q (w 0x1102193c2b5007a 0x299464d84511812 0xf410680511312 0x271a1a8c327056a) (w 0xc9c1a8837d9646 0x543f042b5856a 0x311c13b80fd01fe 0x25f44f982e91886)) (q (w 0x7443da87af0dbe 0xf434588730622 0x223c44985510862 0xf429a8327911a) (w 0x224c1f3805108ee 0xd4618182b51112 0x18241a884ff10b1 0x197c35587cd0b86))))) (q (q (q (q (w 0x127c61488db0cd2 0x28c422d8447080a 0xdf459183e10cba 0xdf432d803d00a2) (w 0xf841e683a886a3 0x270c02882090936 0x86403f435186a2 0x54080812b0ad6)) (q (w 0x17b40e881d3017a 0x311c25f84b90be6 0x1dec2d685b31886 0x1b944898a730eda) (w 0x10c43ec87d50fae 0x293c30f407f8aa2 0x224c218855100fe 0x20bc1de8159165e))) (q (q (w 0x12946338add0a96 0xf410488910422 0x222440a837f08ee 0x1441a88c25056a) (w 0xa7c358407f841a 0x1a7430686850b36 0x14401e84050bba 0x182435340bd856a)) (q (w 0xad41d38b6b007a 0x309405e833d08b6 0x4ae0288351041a 0x183c2e1865b064d) (w 0xc840c2859b0256 0x51c181831d063e 0x19a44448477007a 0xe9c001810d0092)))) (q (q (q (w 0xcf422e8447056a 0x8346128215017a 0x43416d805106a2 0x127c1d38add0006) (w 0x223415a807f017a 0x8340288351184a 0x2db2024c5a7042a 0x271c4e18b1d081e)) (q (w 0xf42d3804900ff 0x1261a882b5041a 0xcf44e1849b0411 0x14401e83951852) (w 0x1be205ec351041a 0xcfc67689bb003a 0x224c218847707c6 0x319c56e83bd165e))) (q (q (w 0x22241bf803d0412 0x1441a88c25056a 0x31841d3412b841a 0x309415a803d16d6) (w 0x2f4106805106a2 0x13c37341478256 0x51c20283a70006 0x21641a882b50256)) (q (w 0x1fc05e888f0092 0xad4106803d017a 0x19744e3404986a2 0x272a095c04900ff) (w 0x1994632414781f6 0x26ea0e9c03d0d56 0x74c4398431028e 0x2cfc19f8d1f0c2e)))))) (q (q (q (q (q (w 0x13c026840f07c6 0xe9c4e18889000e 0x116c22c849b017a 0xad402884770676) (w 0x4ac024835106fe 0x270c5aa803c817b 0xa7c11c87ac853f 0xef4308860d0b2e)) (q (w 0x12b42078afb184a 0x834028803d1386 0x2f4095804906a2 0x22ac6bd884e80a3) (w 0x12432e8050817b 0x14619f891c8093 0x4ae19e836f1239 0xdfc544805910b1))) (q (q (w 0x170c42e84c9014e 0x1240b7854a80b3 0x5c11f8226814f 0x2a2402c88590066) (w 0x5e2e184cd01e2 0x10a4228805108dd 0x5c727403388ee 0x16b43d7897d0066)) (q (w 0x127c1f083ef06fe 0x2fbc43985dd0b86 0x224c2a8831f0606 0x22342e9888f0cb6) (w 0x6146a386ab0cba 0x399401e871b0bbe 0x29c4e380490412 0x11c00c83e2802f)))) (q (q (q (w 0x11945b5843b0012 0x1664303833d0d3a 0xa3c32e80170d12 0x351c3558061063e) (w 0x1c6c2ef85dd030a 0x29c4e382091cca 0x82200bc03d0092 0xce02484130822)) (q (w 0x1a2442c83cb0bfd 0x250c352869f047e 0x36e42f0865d0c26 0xf44c484fd0b32) (w 0x17ac4e380330092 0x17fc34440478412 0x174c3528607069e 0x197411f88590bd6))) (q (q (w 0x1a7412081851a8e 0x399401e8033008e 0x1464e382090092 0x15741d381ed1499) (w 0xf8432d8b6b0776 0x19740288db91ae6 0x1a74120823f030a 0xcc00b803d008e)) (q (w 0x271c02482091cca 0xf42ee812a808f 0xcc00b804708b2 0x1a0430640518412) (w 0x271c104804700a2 0x1f0c6ec40478066 0x5c023804912da 0x221c00bc03d0066))))) (q (q (q (q (w 0x170c5e2876a8067 0x15441a28b8317ae 0x9dc22687d2808f 0x16b43d789f3096a) (w 0x82423b80468093 0x271c4448e4d0066 0x26246308c62808f 0x1f7472e8d4e80a3)) (q (w 0x1ed43d789830fda 0x90c11e88590622 0x154417080330412 0x8bc447888d1126) (w 0x3c21a8b7c80b3 0x86c2378b3700d6 0x260c4be87ed0fba 0x74418887b50f5e))) (q (q (w 0x17ac4e386690d6a 0x224c2a882e10412 0xcc4468345111e 0x1e8c0e686f680c3) (w 0x15bc59b85af035e 0x1dac4898a730ad2 0x2ebc0bb8b8b08e6 0x197c02c818504e2)) (q (w 0x154410485eb0cd2 0xd14253888f1126 0x2f742828033111a 0xf419c8337002e) (w 0x8bc4e3806110b2 0x170c2ef847706ba 0x196c02889df19e6 0x5c01e888f008e)))) (q (q (q (w 0x11e4468209138e 0xf402386811285 0xab2023c209138e 0x174c4a18df70d0a) (w 0x16610489c7007a 0x271c306868508f9 0x2e0c72640618412 0xcc4e384771112)) (q (w 0x1e8c0e586f6814f 0x15bc59b85af035e 0x4ae4898a730ad2 0x1dac23980bb1341) (w 0x3872095c8590256 0x71c39d82fb049e 0x283c59b85af0f46 0x1dac3b3891314e6))) (q (q (w 0x2ebc0bb8b8b08e6 0x11dc34582710256 0xd1410485eb0cd2 0xf4089835d0066) (w 0x271c32d88930aa2 0x13c3c64113911e 0x6144f8823d03de 0x196c5ee86a50226)) (q (w 0x177c2e180170cbe 0xf410485dd093e 0x1444ef8339138e 0x223c03085c3014e) (w 0x2234023887300b2 0x8244e38017007a 0x1f42023c9c70cba 0x14635a818d04ae))))))) (q (q (q (q (q (q (w 0x1a9a02cc0171cdd 0x236c30480618cfa 0x11c4e38209007a 0x4ae1f588888227) (w 0x2cbc038888d1126 0x8244e3803d1ad2 0x112038c3e70066 0x1064614888f014e)) (q (w 0x271c03885c3007a 0x82423b88db0226 0x11446148aed008e 0x5c01e8be50832) (w 0x1c602388db0412 0x1b7c5c2896310e5 0x18c42a8861f0fb2 0x223c21480f10606))) (q (q (w 0x13246018bb70d4e 0x108c1e18cb30efe 0x5c3f98c071126 0x4ac4e3803d0412) (w 0x224c6b4888d0aba 0x1fcc2118c070786 0x5c01e811300e2 0xcc10489c708ee)) (q (w 0x11c1b988db07ce 0x170c5c1804480e3 0x2224447803308ee 0x236c20c8c2915da) (w 0x114432d8893002e 0x271c104804717ca 0x11c5f287cd007a 0x164053c209007a)))) (q (q (q (w 0x35e40c2407180e2 0x271c01e8239047a 0x1a145dd41138412 0x108c1e181130c1e) (w 0xdcc0388859014e 0x271c104804711b6 0x2f52023c017007a 0x150c29e803d0f9a)) (q (w 0x105456e4071808e 0x95c25540a7808e 0x21cc4328c97108e 0x66c0c28317063e) (w 0x35c419f857d030e 0xc0c332803d0862 0xf430b855f0d56 0x11c29e83e708ee))) (q (q (w 0xc8c003805c8257 0x347a02ec269014a 0x2bec30285df0256 0x2bb4444838708b6) (w 0x14f42a18bd508a2 0x223c01980a7002e 0x1054038803d0ba6 0xbc411440a5808e)) (q (w 0x1aac16f866300ba 0x18242ef84210c5e 0x2f54228845d08b6 0x11c20a853d0a86) (w 0x1c42e980a50ab6 0x2944468dd1007a 0x2f542288aed1112 0x170c2e98033111e))))) (q (q (q (q (w 0x11dc00b803d00e2 0x11c2a184150a7a 0xf544c38bf680e3 0x2194737882f0182) (w 0x2e0c4468665112a 0x216421080170b86 0xcc1c383e700e2 0x105401e8c29111e)) (q (w 0x22245d28477008e 0x126c24e8c2915da 0x105429e8017007a 0x11a038c0471126) (w 0x114403840a5815e 0x298c6ae4071814a 0x2d4423940a58c5e 0x1e94179875712fa))) (q (q (w 0x198c446805d068a 0xb7c01984770cc2 0x177c44480a5007a 0x2cec4478aed0d56) (w 0x30a422d845108ba 0x1c430b8e4d17aa 0x14f420a84210a86 0x11c00b803d07ce)) (q (w 0x20bc060886480bb 0x219464b82a280e3 0x1c4239876f0e52 0x1984331888d068a) (w 0x11dc35a80a5049e 0xcc24e845108b6 0x126c01e833b1852 0x141ac40a7808e)))) (q (q (q (w 0x184c0db81d30afa 0x61444681c70b2e 0x177c18b8b830b62 0x21cc5d286ab0b86) (w 0x1dd425f80f1028e 0x11dc3b5876714e6 0x17459f845b0672 0x157c4478033070e)) (q (w 0x222405388930862 0xcec2288c2915da 0x126c01e801708b2 0x1994038412b808e) (w 0x2f5c446849d1886 0x224c23b80330256 0x30a45768889014e 0xf400b845908a2))) (q (q (w 0xba2053c33b008e 0x2f72095c1fd03ee 0x135425c41cb89f2 0x1d9c2e18775174a) (w 0xe1c5eb8b830862 0xf444681cb1112 0x5c443804708ee 0x142c61d41d3911e)) (q (w 0x1ca4152886483db 0x325c0388c430ede 0x15f44448665030e 0x157c1bc836f0396) (w 0x30a40e9833d15f6 0x5c01e86b503da 0x11c44980a708ee 0x74e0238add0397)))))) (q (q (q (q (q (w 0xf40e9850b18c1 0x72e02381cb00ba 0x29c01e8561034d 0x1740e586171c9a) (w 0x165c38941d386f2 0x29dc02e81d3111a 0x174306803d0d5a 0x8361a2898483a7)) (q (w 0x5c44384770682 0x277a113c1cb10ca 0x198c1134269845e 0x177457d882f10b2) (w 0x11c0e5803d03a6 0x9c671d8e6e844f 0x21641388269044d 0x1774053833d002e))) (q (q (w 0x89e023803d03a6 0x61c5128a831779 0x11bc3b78729054a 0xd144328c9700e2) (w 0x10a4330888d0cc6 0xb7c35580a5062e 0x277c11e81850c92 0x177457d833d044e)) (q (w 0x11dc35a81d30bbe 0x5c443803d014e 0x11c0e586171c9a 0x165c04386ac83a7) (w 0x174c4a18e39172e 0x1740e98bcd034e 0x185c726803d014e 0x19840e540878396)))) (q (q (q (w 0x1dbc5e7836a814f 0x325c038847318a2 0x222435a866310ca 0x74e34f860c834f) (w 0x156c4468345034e 0x22244478387014e 0x13e42518bcd06f2 0x221c04384d512da)) (q (w 0x1740e586171c9a 0x11c23b8017007a 0x21e32d89c280bb 0x19744e140a780ba) (w 0x65c6b841cb80ba 0x89e1c38477002e 0x7dc007809303ad 0xec29185b305ca))) (q (q (w 0x15441a28b830ade 0x244c3ac88c11a12 0x12fc507876b14e6 0x10c423887670eea) (w 0x2e0c446400f870e 0x72c113800f0be6 0x10c410a8477002e 0x3e02e80a71126)) (q (w 0x2ec02286f91685 0x11dc0538893001e 0x3e1c3805d1386 0x29e0b784170a95) (w 0x2c5c0ebc32910c9 0x5c1088e6f041a 0x270c252882f08ee 0x3c42c8387008e))))) (q (q (q (w 0x29c02e81cb111a 0x16c24d833d0a16 0x17402389c3007a 0x72e1de8060801f) (w 0x72a106cc5d08dd 0x126c02d833d0a16 0x17401e89c3008e 0x126c19e850b061e)) (q (w 0x2224023805b1386 0x3e01e805d001e 0xf428585d900c1 0x16c4e1849b067a) (w 0x174019800f111e 0x5cc2a4400f808e 0x261c23a40478a1e 0x5c35a8e7080b7))) (q (q (w 0x1c412b82a680bb 0x17442c8d9b10ca 0x1ca43f6856d0bee 0x4c43ae87571306) (w 0x19740c3888d032e 0x52c00488730042 0x1ad408b811d0236 0xddc1bf816d1122)) (w 0x109432d889306da 0x5c2a4816f0772 0x3c10484f90a8a 0x2ec03d1386)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(7,1777793),(11,1695873),(17,63),(18,17833685210871661313736710),(21,7674638261117061898385),(22,1013431426086387873),(24,4381495706021261492624337325392006),(25,1056846),(27,74961887142613322904313953),(30,2064513),(34,2039910),(35,1139534415279661201),(36,506360767446465011121712687435460838506523),(40,21436154476303134535663187721095340074),(44,79173494628367),(45,184173701152790),(46,8855423555309812064335),(49,826976288808747867348331462673),(51,4722884447410435112986),(56,12215058455),(62,1504317179809054790),(63,15503982721),(64,133055605539027),(66,516155),(67,16309420161),(72,103375628089504463544025158),(76,134700644655253),(82,9150684072475383972018),(83,123709823811729),(86,136355885326525),(87,132506252378321),(89,103366643605651),(91,66498742218954119836795020),(94,52176945458194211648724393209652174875),(106,1558308699096301594),(108,123709555318944),(109,132503029792784),(113,12416393279),(119,32039633637626512138633243),(122,1139544860908789941),(124,132503030800430),(128,2139948428184489377798),(133,74962256289190918019350625),(134,1035941724151701638),(135,8965964399368870273158),(136,1589803657770385434),(137,8707872130065598111873),(149,1414190210337841178),(154,995415378242396298),(157,557138306314228841378277933192),(160,1040448076048335047),(162,3911169165215450349574),(163,1013398432951787547),(164,8301994203254759858316),(166,84672664223889),(174,132505044304017),(186,123709823328401),(188,911232676960712175905661231149),(190,222104838832168),(201,299606879753503323454850826265),(202,10847144907794660253719),(203,15436726343),(204,9150620989088540393569),(208,284758551638698843234070315087),(210,76171514199766512984260811),(211,337600654368627544166969641801722179960902),(212,574473699432974587808892387495),(213,11208441991),(216,63145794036037720617211347521329856569),(221,15637799081),(224,1558357079218675738),(225,1080963428250910864),(233,9335156015712461103312),(234,13355924648406880313355),(235,933942),(246,9335169527061703041229),(249,31435871654542306642878486),(255,128452353101016640017219596),(260,16107962497),(262,4280162592939739594822),(264,131951059410991),(267,3288653839),(281,4237642543515028428393852329292736487647207468),(285,842272098110210202),(292,131953275027600),(293,123709286916303),(303,1085496717577986172),(306,626468388938756412872705859722),(307,1094477525801844870),(313,1378133375638200343),(320,4908922549542187450466483064209520),(322,4908922549542039583741427319242799),(328,616567288136508743590943850657),(329,1414163272303001626),(331,1228833),(333,4949452702198146668784348896100498),(340,9150688575525389566132),(341,837765749569536138),(343,1085497266528706761),(345,1085493967926673542),(356,9335169527061702738093),(357,4427475311459307946008),(359,132506252337350),(361,9187577559522083471529),(362,9335169526511208620205),(366,1139539913509036205),(367,139102986346675),(370,7505387856700126030729720984199195),(371,1414163272303001642),(372,1414163272302936090),(373,1414162721943142426),(374,842273747646120104),(375,557139516568335637498991075403),(383,8634058125577939419307),(387,11585118260682304167978),(392,109416715953224384858914863),(396,7505387898413048040905252072546458),(404,1499250),(406,11585118278274758623261),(410,220457719136328),(416,1990758),(422,103375185313602399072010312),(433,626472924402976965725456310443),(437,1099002565838463059),(448,27506161805062804009533446),(452,9335174030111037685965),(456,67797402372312750923445173886997069834),(460,9335137990317962666160),(475,1630361895557636173),(483,22747340215909276050153672531483270125377395441686),(484,932356185352691847),(485,8634112168221497196715),(488,963221926042033300959301853199),(489,1504246261309063238),(490,1504246261309063182),(491,1504246261309030414),(492,1504245711217672206),(493,128658296430691),(494,1085484072322023622),(512,33853465102418673280843848),(515,116562259992721),(518,88519075405915),(523,123709286916241),(537,3357681263619953197062),(539,120960977617053),(545,133055739748507),(551,124523639479311455545344020),(561,58491143595840572172175143684769849376),(567,188022394601542),(568,188022394601494),(569,188022394503190),(570,188021991850006),(579,1058448729051619463),(582,1837521980254421017),(585,1139543210836074669),(591,136903761952921),(596,136354476007629),(599,62476312257366017395436919340032163912),(604,1558296054712647754),(605,1558296054712647706),(606,1558296054712582170),(607,1558295504352788506),(609,9335169527061300076717),(616,990912328102002771),(624,136901614207129),(633,37480131907821365445066780),(641,32038452888361113923944458),(644,5111781311527983705351631355232316),(646,1121520016233332893),(652,12987016787981636993041),(653,1135028616763613340),(654,4612208489316584243260),(655,7140032177226189398194074076061728),(658,12765628834750780792858),(659,1504258905759932430),(665,12987084341976316444752),(667,12987084341976316444704),(668,7140022261010161706786314215194656),(669,12987084341976047943712),(671,11437499272096421175318),(682,12322934004626023915534),(684,8929070911222122463402),(697,1085495618804785327),(701,9187564045975697391823),(708,1062978718233125003),(711,31132791689943105130586126),(721,9150670557827942711496),(722,1117024664621293736),(725,63145347830456800377835441619514777626),(742,33853944816841031007174696),(743,61147003124512628533347499552801423432),(752,1121528812594897041),(753,1139531665762648237),(754,626471413208890032881357258924),(755,1135039612953682121),(756,76171182140359338062487722),(767,616564870210915885059058565167),(780,5132066197616804036663893900624056),(790,15235178663),(795,8195009592078595304595239553302568),(802,616566985978863316084414873770),(809,1080977169931051089),(812,123709823721632),(846,76473745654661373580927152),(857,9335151511563212128465),(859,10201342041),(860,28992077886),(867,213856219643910),(868,126457730384006),(869,216055242899462),(871,213308745809960),(872,222652312666118),(873,224851335921670),(874,224853617901608),(875,1085491219147604166),(876,9150404784419448447030),(877,4243124977508542398470),(878,2810167),(879,3547451),(880,986403777652408444),(884,13208337187767436369967),(885,3416349),(886,3547421),(890,3318049),(891,216057524879400),(893,220455571390504),(894,216059672625224),(895,3187043),(896,120960977592459),(897,1013429227063165089),(899,6774587278111916776881606179225670),(900,120407261913235),(901,2711851),(902,3187015),(903,76473524289237686672859340),(904,123709890977992),(906,38689426536200734379425806),(907,198094285300995605387404460046),(908,594254744909323559267631226918),(909,8892393614000302391425),(911,3383607),(913,40213893525861084426401216250113294383),(916,3547447),(917,986403780672307293),(918,102816082665626),(919,576493741612089370),(921,1914089222441615402),(922,2842939),(923,14020088512500852293692),(926,130307833077937),(927,218258695880776),(928,3099395317538511470598),(929,3285353),(930,222656742391880),(931,1585355587641417808),(932,111227595520068409375907920),(933,224306009833544),(934,4612122917624927993888),(935,32039633624114613744893962),(936,139104060121269),(937,3383631),(940,3481935),(941,3514703),(943,109415387251655096578826282),(944,186372858675272),(946,3383639),(948,100615851294873),(950,3514711),(953,15033630809),(954,3416411),(957,3514715),(959,1085496717980950733),(960,222659225526348),(965,132503433502889),(968,109412615340170),(974,4464548965584470523936),(978,12322906983029065515087),(981,9335151511563212128460),(984,13872528070710124806169),(989,63140926257732844179407098236942032968),(990,37480832969660159670714408),(991,2842959),(993,14564319433),(994,129208052998283),(996,623996742093032377856596467912),(997,828762948696924295),(998,139104060383445),(999,3383667),(1001,35063092006408789468790858),(1006,11142315338119512449038),(1010,138548934877277),(1013,102816753819802),(1014,3449191),(1016,1085496717645291693),(1019,4612231017210392854588),(1020,36573880323514957748928556),(1022,8855364950236311781438),(1023,9298001285247925452954),(1024,27918336062),(1025,28186771518),(1026,28455206974),(1027,38689869442725882091921470),(1028,1053958323832209555),(1031,1139544860908814445),(1032,8486322008206566809616),(1035,8043708236831950323793),(1036,85771571437601),(1040,1008908579233275962),(1041,1058470170803527819),(1052,1053965468308422745),(1054,1558330689328922698),(1057,9298240006267967332527),(1061,123155504037921),(1067,15100756113),(1073,4722645732437975711782),(1088,15100780694),(1104,73146911988722732079726738),(1118,1135030259722166361),(1121,626472622208528154501192302766),(1127,1103514962096447634),(1128,702645111263797276),(1129,9150593952648576835612),(1132,12322934004627232383050),(1133,14832836817),(1134,13893189833),(1135,4612194984014522073136),(1136,103366643826845),(1137,9150621011627119288416),(1138,100615649837190),(1139,119857237205085),(1140,3449209),(1142,103372086810108639601950742),(1144,12987052816778052313120),(1145,316949224343182217754622492704),(1146,13872496542763753201752),(1147,28723642430),(1148,23287824446),(1149,27717009470),(1150,4722911475605067776056),(1151,13909362977973501091862),(1152,576493191252230170),(1154,4722803380417380991008),(1155,8633913996643820191879),(1157,842270998598467723),(1158,1139534415280079048),(1159,3099395317540793450536),(1160,4722911482202137542712),(1161,3481959),(1162,38689869460746876463071270),(1163,4464634545523806371902),(1164,1058466873409683663),(1165,73148314112430563477061792),(1167,623996742093032377854448730280),(1168,38689795660246588066226193),(1169,38690090848697359413002288),(1170,129205167055014),(1171,91277699689437103546294314),(1172,4722645736836559159318),(1173,13960339527),(1174,10738671751),(1175,113643749955257346237980728),(1176,1139542662825058485),(1177,7708187196958688130282974519984208),(1178,4722911482201734832153),(1179,15100723345),(1180,1139534415481405600),(1183,88521223381088),(1184,121504357154906),(1185,1139543212648366288),(1186,1013430323420307610),(1187,1139543212648317130),(1188,123709018415257),(1190,2596457950851484390713205973286944),(1192,3514721),(1193,1085491219751575712),(1194,3449143),(1195,3383643),(1197,3416379),(1199,824245053807550609),(1200,12802616916633994494044),(1202,10537361542),(1203,1013431426891784399),(1204,1139534415280070816),(1205,1139534414675706009),(1206,139103322218696),(1207,120960977641619),(1208,3481903),(1209,614085966194320428728758779936),(1212,120406926311558),(1213,14698111110),(1214,3449175),(1215,316950433453550337362281832470),(1216,4722830383871055749134),(1217,3547439),(1220,139103053766856),(1221,1117015865104736310),(1222,702645114417979425),(1223,3416445),(1224,12550668427),(1225,213310893555784),(1226,986399381686542483),(1227,14765744275),(1229,837770148085915803),(1231,102815075868819),(1232,14698373270),(1234,12550627462),(1235,12550586507),(1236,12215238719),(1237,1062978718233223343),(1240,986402131471908998),(1241,12987084341976316379168),(1242,2892111),(1244,1139543211977187537),(1246,4243165518152600174618),(1248,1896072624640409638),(1249,16644964481),(1250,8301989706252201984112),(1251,16644833409),(1252,120410483581133),(1254,8265069165717538734161),(1255,127005875364010),(1256,1035947768780996691),(1257,16242131027),(1258,13208413754460270542886),(1259,129204361674891),(1260,8634085096041432768608),(1262,9150670557827942449320),(1264,1135030266030686301),(1265,9298240006266692165771),(1266,1080987070167130256),(1268,1139531116342124698),(1270,14698152089),(1271,127007553347719),(1272,8929070911221921120426),(1273,3449203),(1275,1053962173465280650),(1276,86321998798998),(1277,8634062630277010899082),(1278,120410416038027),(1279,8486484158686758821927),(1280,120960977551494),(1281,14698152093),(1282,12766200861180406939674),(1283,8633918497494601515146),(1284,123707608735891),(1285,1918659564040838266886),(1287,3416435),(1288,91277847263391892178780174),(1289,34760454700612563551961138),(1290,138546586230899),(1292,37783101309053563100954672),(1293,12282159242),(1294,132502896590993),(1295,10738688147),(1296,114363102060679),(1297,13651153631026661179442),(1298,1053944579131490442),(1300,120410684874902),(1301,102261762416683),(1302,120960977617083),(1304,132505379938511),(1305,1058466322915647686),(1306,1139544861244612796),(1307,1261591),(1308,13208332681418425950255),(1309,37783396492986988307562525),(1310,9335169527061367455956),(1311,129207784136843),(1313,129207314800838),(1314,72846488503903778604712080),(1315,38690090848697359949873208),(1316,111225640025575111036100625),(1317,129757137567868),(1318,1139543212648317098),(1320,114363102224523),(1321,129205167063215),(1322,1139514622124327080),(1323,139102985822269),(1324,1139544862318485724),(1325,123153356161078),(1326,133056142303399),(1327,2040035),(1328,16242204855),(1329,1859767),(1330,1139531116342493384),(1331,109411541598346),(1332,1053962723153674387),(1333,1117027414004408500),(1334,139100906021032),(1335,4612231017210124419128),(1336,990912328639144083),(1337,3481963),(1338,134704738697416),(1339,139104060407989),(1340,15906234541),(1341,12685009069),(1343,11745444009),(1344,1035927981598785687),(1345,1053944579131490459),(1346,11585073225236054728730),(1347,896306371543924372040243961903),(1349,3416427),(1350,4464548963385447268384),(1352,12322906976431257542726),(1353,4722803382616941117472),(1354,132505044328583),(1357,84122774093958),(1358,10268893322),(1359,13355960682153647882282),(1360,4722848401019082522671),(1361,1085497268072218825),(1362,1044962122311188519),(1363,842273747041992855),(1364,1612416766616289350),(1365,15100813336),(1366,13577366650333239574576),(1367,4722780864068645797914),(1368,1085491220020134095),(1369,9335137992516986142927),(1370,114852565094406981922807837),(1371,1058466323049865370),(1372,129205167022126),(1373,38689574245281106435366974),(1374,12550668422),(1375,4612122917624525439038),(1376,1089991520239968395),(1377,1058469622188712090),(1378,136349642858551),(1380,85770296074299),(1381,11476926603),(1382,121510599164104),(1384,1090000317541212365),(1385,113813010833543),(1386,1080963428250878096),(1387,11409866798),(1388,851282596235452572),(1389,123709823778973),(1390,136904298930380),(1391,1013431426153570464),(1393,1892472),(1395,113643749973274493660364825),(1397,139104597278893),(1398,8634067138824709456076),(1399,1135037413930541228),(1400,120409141239986),(1401,13356005721448725102666),(1403,38689205292379185615208470),(1406,9298244509318241820880),(1407,12765709902292852490266),(1408,114363102093451),(1409,1540350927046377494),(1410,35063091961364546388115530),(1411,32039412254177976394006534),(1412,1139539913509396685),(1413,1139539913509298381),(1414,10268885137),(1415,8966171583096624423118),(1416,8670987639222433071242),(1417,576493741612023834),(1418,4722929496601989447742),(1420,9298240006267967471818),(1421,4722911452513108901913),(1423,76473708761179823231574216),(1424,113813010727047),(1425,132506252337354),(1428,130307229155533),(1429,13208413754460270772294),(1430,76473450479738993235148974),(1433,1058469621718966472),(1435,891425031574052344718489616454),(1436,8707921672962785788108),(1437,1139544312227045589),(1438,4722803382616404246560),(1440,1139544861982859464),(1444,76171182126839191989092411),(1445,13355974791),(1446,4612194984016132833342),(1447,123708816728209),(1448,10738679831),(1449,981886983818403975),(1451,120960976576539),(1452,3039567),(1453,1508769654561849426),(1455,111225787599529898527817745),(1458,7708172398800220013494626989596701),(1460,8458081755156015649691427482067026),(1461,1035942277397676171),(1462,579425459663903088503338655944),(1464,104580237416055585389371421),(1466,129207784521837),(1467,1139531116543705242),(1468,1540284404378034201),(1469,11437499272096421175334),(1471,1878064824006230098),(1472,76473450479738995181469900),(1473,34760602292582301121052751),(1474,120960977551547),(1475,1058466873409667279),(1476,12282232967),(1477,1310743),(1478,37783396502006285545832488),(1479,76473745650166570851860680),(1480,9335174027361318961352),(1482,76171182131347190535807180),(1483,1139543212648267957),(1485,132506990542953),(1486,1062978719844114637),(1487,7627077366491404415415201427030088),(1488,139103053611165),(1489,76473450484245341574242449),(1491,114852565094406983399596124),(1492,132506990485703),(1493,132506990485680),(1496,76473450488742895968469198),(1497,1504253408134668358),(1498,123624987840968476690931730),(1499,1139540462124204220),(1500,116008611299462),(1501,1139544862318362829),(1502,100065894137995),(1503,98416626581638),(1504,12655042961845294792792),(1505,76473192009122789901680778),(1507,132506990739537),(1508,73146911988722182323912850),(1509,8929066404872709161106),(1510,1139543212648243401),(1512,13651108587333000847410),(1513,1089992070801293514),(1514,1085491220020101280),(1516,13577366650333038387277),(1517,73148646149313139567640714),(1518,73148646153823889913397452),(1519,626470808782878213465190285513),(1520,534854176828936409132123234440),(1521,1085496717980852429),(1522,132505379938449),(1523,1585335794821406800),(1525,101716906614956),(1526,1139539913106481325),(1527,1139547609687875765),(1528,4722888963654916128830),(1529,1139540462862180509),(1530,9335137998015416770772),(1531,12618117945200270843926),(1532,132502963167313),(1533,10738647067),(1534,126451555590243),(1535,8892393620597372199057),(1536,130306826453197),(1538,1139544862318100653),(1540,76473745663681217957617864),(1541,10537353361),(1543,851282596570955932),(1544,1103511116020621519),(1545,626472622208523650349258932396),(1546,1121523865061097589),(1547,69521204522110359302250644),(1549,76473708765686172778922184),(1550,1040445877025063113),(1551,1008927827197239452),(1552,767558189680284468151704805398),(1556,1139543212648243404),(1557,113812742340747),(1558,9298244509318241714379),(1559,109413622153383),(1560,70729503089366741116346506),(1561,127007486197895),(1562,11437733490063571353655),(1564,123709823844505),(1565,9335169527061703000269),(1566,130306356682952),(1567,626472622208523650349258932401),(1568,114363102470279),(1569,1540294300586934294),(1570,87971467542675),(1571,1540294300586934342),(1572,111225898316026437949849648),(1574,8486344547104015343750),(1576,3394610782213591580694),(1579,1139547610023592096),(1580,32342566118351713591754831),(1581,9335151512112900833489),(1583,8892375600151817486536),(1587,1121520016837714127),(1588,1008891537675518010),(1589,534854175943384603354314457224),(1590,9298240006267967250602),(1591,1058470171273437386),(1593,86322065784966),(1594,1058448728716075162),(1595,94018647244934),(1596,129205167079563),(1597,1085495067438088337),(1598,123709890822301),(1599,120410617757883),(1600,102816485294234),(1601,1139540463198052540),(1603,1049465718582927530),(1604,1139540462862295197),(1607,119861331779730),(1608,132502896615594),(1609,14698094739),(1610,1035927981598785670),(1611,136351656902713),(1612,109413152407687),(1614,15101026461),(1617,8670987648019868237962),(1618,139102986313901),(1619,11437526291494759424041),(1620,1085497266528559277),(1621,1139531116342476954),(1622,35063091988392191936053318),(1623,842269349062525062),(1624,15975159617400802197518),(1626,1135011021960085660),(1627,98416425255046),(1628,114852675792886373519163437),(1629,8929066404873044705419),(1630,1013428676904296593),(1631,120410416431258),(1632,14698152075),(1633,27717009467),(1634,13651113095329869160503),(1635,129204025663563),(1636,1612416766616289318),(1637,1878064824006098994),(1638,233104854622267),(1639,93694038682141518159069203),(1640,1261601),(1642,14161232019),(1643,14698569875),(1644,139102919409821),(1645,74960116115567355374223382),(1646,100065759912075),(1647,133055739748498),(1648,128107064975561),(1649,120410617364555),(1650,1013428677307007133),(1651,84122774159498),(1652,1139547610023583904),(1653,128108541304966),(1654,126458401448070),(1655,10738704523),(1656,127006949105834),(1657,1121528814205796553),(1658,129207784546474),(1659,12765583798204147130397),(1660,69520835587210740887519367),(1661,132502896558225),(1662,9298140851200600817696),(1663,38690238436166247341850686),(1665,106390195055573522660458525),(1667,623989789920938291659305222299),(1669,113257281757265),(1670,13577731441903123890273),(1671,9150566911255912357917),(1672,103366643761291),(1673,102816149790893),(1674,9335169527061367193780),(1675,76473487157030168680571050),(1677,101716638163113),(1679,1892466),(1680,1053944578527420462),(1681,12550611091),(1682,15100747926),(1683,120406858768467),(1684,15435685959),(1685,1139543212648112304),(1686,116562394013842),(1688,16107184225),(1689,16308101191),(1690,14698152070),(1691,21270163250965454835942610632910028832),(1692,1085495068646342832),(1694,8486430115490425069607),(1695,12483739711),(1696,1499238),(1697,1139543212648366256),(1698,73450877460084016599351430),(1699,134705208270977),(1700,120409141239978),(1701,1139547611231781052),(1704,12550668445),(1705,9335151511563211866284),(1706,71032730812578761746538634),(1707,11208491143),(1708,7651057735),(1709,1058470170803527855),(1710,74962403921718345498804402),(1712,13577348635934797389872),(1713,127005405601927),(1714,96768768532615),(1715,132503232192687),(1716,1121528814205984944),(1717,1085497268139139241),(1718,12987016787981905813536),(1719,106390084321065885076029457),(1721,1139547610761617589),(1722,1085491220020134100),(1723,1139544862318485692),(1728,1139544860908757149),(1729,1117024664621359272),(1730,13355929156955920621615),(1731,1085497266528452713),(1732,129207314809039),(1733,123708951314577),(1734,9335151509361906786461),(1736,1116992773347287094),(1737,16644243545),(1738,14020088509750865256508),(1740,842273747645841542),(1743,136354475475033),(1744,1080981022584717456),(1745,927825092632322126),(1746,16643792985),(1747,12281716825),(1748,129204428857483),(1749,1085491218744606873),(1750,1053962173465305226),(1751,12282183827),(1752,8855473083357954695207),(1754,6936818041062713122950),(1755,918845935957803149),(1756,1121528814205788361),(1757,10268844167),(1758,12322888965331215573009),(1759,128657693171867),(1761,37783101309046415067316241),(1762,1824026575072108616),(1763,13208386729564038815782),(1764,129207314800794),(1765,9298086833846011830353),(1766,7600761199081552486428),(1767,130305752514731),(1769,12282290330),(1770,13651108582384392953911),(1771,981899631557959818),(1772,123709555286161),(1773,100616052646035),(1774,1837537373954220104),(1775,8634112174271025463430),(1776,76473450479738993033724076),(1778,85768416796697),(1779,96768768565387),(1781,1013424278857842825),(1782,15089702393262884872232),(1783,76473708761182573486997692),(1784,13355924648408021327914),(1785,1842038771873669164),(1786,940873120095325175170542043217),(1787,1121528814205796521),(1788,38689869460746876731506730),(1789,1914089222441812010),(1790,4722884429816101527578),(1791,1058466873409659027),(1792,100617126535303),(1793,120410483581067),(1794,1085496717913841871),(1796,103371644061172647422713878),(1798,123709756661965),(1799,9335137998015349260457),(1800,1085497267669598384),(1801,38689795628726339617931296),(1803,76473708765680674817704089),(1804,1013430876934668495),(1806,921139219441970303187357696050),(1807,86321461862534),(1808,1121528813467697312),(1809,91276814245717717129969681),(1810,1035927981598785690),(1811,14314948153214964662301),(1812,13872496542763753201720),(1813,11812552750),(1814,891425031574052344718489354278),(1815,792726998207307791),(1816,117581244339748101895807014),(1817,9187564039926302974112),(1818,3911169165217732329512),(1819,9335174032310597722319),(1820,1139543212648169648),(1821,132506252443793),(1822,1139540463197847709),(1824,1139534415280013472),(1825,8670987648569691422859),(1826,129206173704365),(1827,235851150311446),(1828,1085497268072161425),(1829,114363102445643),(1830,2039922),(1832,1121520017038999712),(1833,1666395641519759410),(1834,32039633624114613744893979),(1835,76169927396920719559073873),(1836,11812519982),(1837,8892344074405005230233),(1838,13208332681419029930031),(1839,1121528813870096557),(1841,1116971878935371792),(1843,94909975052706117683920943),(1844,100617059377297),(1845,8892380105950736294048),(1846,1062978719373934731),(1847,113259361722383),(1850,35063091929821754662772762),(1851,596758433823993266230007300240),(1853,1824007880823758854),(1856,98967926169768),(1857,128105185681579),(1858,108203104088588605979025455),(1859,9298275989428407902297),(1860,23690477630),(1861,1085491220019675289),(1862,1035911484024823897),(1863,1134990677303369817),(1864,71032730817082911062605962),(1865,544988887400448062),(1866,129758144315435),(1867,25569525822),(1868,4722848400468722704410),(1869,8670951612624504545455),(1871,10201538649)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568064 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5bc32d8da10101 0x3c2a280170a92 0x13e402e84cd1386 0x2f4a02ec03d0412) (w 0x5bc6d0805d010e 0xf427c85450a92 0x176104800f002e 0x10c43d2855116b5)) (q (w 0x5bc6ec8e4080c3 0x18c4030888e810f 0x109459486a70b76 0x222400b896d0a8a) (w 0x224440a83f500ba 0x224c32e888d14be 0x3c10480870cb6 0xbaa098c9c3007a))) (q (q (w 0x71c43980fb04ae 0x223c42c85c105de 0x149c1e98a911cde 0x1dbc3b586df0eb2) (w 0x5b4423807108ea 0x20541fa854902d2 0x197c4328a5f1122 0x5c32e8197111a)) (q (w 0x21c32d88930862 0x270c01e800f0412 0x21ca0e5c05d1112 0x1d9c0f3877516e2) (w 0x3c3458475078e 0x211c44889c31a62 0x71c01e82090a1e 0x13841ba8688844f)))) (q (q (q (w 0x1a7c11380711292 0x16ec2e085c30bb6 0x72c26a8c59111e 0x65c44984310262) (w 0x297c32d8865111a 0x270c00b865f0cba 0x20541fa805d1112 0xf40078209010e)) (q (w 0x1efc25c41319122 0x22241a2843107a6 0x3c043881507ea 0x82426a837f1122) (w 0x3934098805d007a 0x1164e180451386 0xe8c026865f1779 0x15142a483b902da))) (q (q (w 0x5c02e8131008a 0x11610489c3001e 0x39a02ec4e50e81 0x5a42a441318172) (w 0x254c72041cb8a1e 0x2bc0e98d748413 0x7ca0e9c64b0cf6 0x89e4328c9700e2)) (q (w 0x1e7c3b68d9308e5 0xa0c1b5854f0ad2 0xb540c286490d52 0x15fc2ce81f310b2) (w 0x18344328c9700e2 0x2a8c44683450cc6 0x2cec0578d7512da 0x3c104816d1126))))) (q (q (q (q (w 0x10c472689c7007a 0x3c471241f3808a 0x1dec2d88525038e 0xa8c392872714e6) (w 0x135434f8d5d049e 0x2d2134c3870b86 0x357404dc09b05be 0x9a46ba864708ca)) (q (w 0x198c4328c9700e2 0x5b40e586b50cc2 0x223c4e3800f0412 0x9a601e80450ba6) (w 0x191c232809b0149 0x1d64031409b8a0e 0xa8c3388725104a 0x36442348c97044e))) (q (q (w 0x15842ad81a70cc6 0x223c1c384b10d6a 0x1140078d7509aa 0x10a4052824f138e) (w 0x9a442c80870682 0xcf41ae8d750d3e 0x8240b685d30136 0x3c4e388930396)) (q (w 0x393401e81f30bba 0x34cc02284290862 0x277204dc4311126 0x32945268d430ae2) (w 0x320c191820302fe 0xee457685d3172e 0x13245168d750a8a 0x271c44481cb09f2)))) (q (q (q (w 0x69e0078017007a 0x2d408a809702ad 0x1aac2ef828f0646 0x2bc2a084650d4e) (w 0x26c0d381d30396 0x114104816d0852 0x151205ac03d001e 0x14a434580b51282)) (q (w 0x2d604d803d001e 0x124c10385e11ced 0x29dc356864b0646 0x2ec400b803d0d4e) (w 0x13242668a2d0212 0x163a0f9c03d002e 0x1d44344422780b2 0x9a6007803d1a8e))) (q (q (w 0x216432e82271119 0x8bc022823d044f 0x22342a8805084e3 0x224c447865d03a2) (w 0x2d641ea405190b2 0x153c1bf82778c42 0x18c40288a4d0b7e 0x80442c86a900b2)) (q (w 0x9c40c28239040e 0xf9c20f822f04ae 0x197c6798bab10ca 0x9a432d889310e6) (w 0x22240f989890b32 0x26c0d380b5007a 0x27ea14fc0450852 0xc6c6a4804f03c6)))))) (q (q (q (q (q (w 0x2282156c11d09a6 0x9c215ac007009e 0x250c69583e7083e 0x197c43282b513f6) (w 0x47426982ad030a 0x196c00b8269053e 0x22240f989890b32 0x10a404d81a7016a)) (q (w 0x216214fc03d008a 0x17fc0ab82db9502 0x5c26283a5009e 0xb7e32f803d0a02) (w 0x216430481a90459 0xa040f882850c8a 0x134c08e811b10e6 0x1a2432f82bb05be))) (q (q (w 0x174c352869f0cba 0x166432d829f0bbe 0x2d444481f31312 0x10a404d81a70cd2) (w 0x1142f5800f007a 0x18240d48a248137 0x191432f828110b2 0x7c432e86890bfe)) (q (w 0x17ac2ef86a50d3e 0x3c2cc865b0cd2 0x14205ac03d138e 0x81c11c86a90c62) (w 0x107c1178271030a 0x33cc5d5886507ce 0x196c05a82690cbe 0x1140f989890b32)))) (q (q (q (w 0x21cc08d803d138e 0x297c2dd4051823a 0x11426980510ba6 0x9da028c03d138e) (w 0x18c412b80590a9e 0x1aa44398859149a 0x81c15682390402 0x107c4328271030a)) (q (w 0x34ac134865f07ce 0x224c00b85d31286 0x7cc4c485990cb6 0xdfc01e89c7008a) (w 0x16438b40b580a2 0x2eac1f3841f045e 0x1ad443981d119e6 0x1144e381f31312))) (q (q (w 0x223c028837f007a 0x197c15a4059816a 0x271c0f984c50cb6 0x9c611e81848353) (w 0x1645d58d6710b1 0x26242cc82690352 0x7cc28080b5074a 0x5c01e8045138e)) (q (w 0xb7c344405980a2 0x164352869f0cba 0x26242cc8051016a 0x17ac007803d03e6) (w 0x1102028c9c7008a 0x1c4e3865b0672 0xf42e985dd074a 0xad41404059802e))))) (q (q (q (q (w 0x1a24144865f030a 0xcf4325865d16ee 0x5c26383a500b2 0x17742ef86690bd6) (w 0x271c007865b0ba6 0x303c3444059807a 0x26243258b850d56 0x33644e3800f067a)) (q (w 0x110c66a40b5807a 0x174c00b8bdd0882 0x2d419c89c70cb6 0x16401e85df0bba) (w 0xd1412b8a1280b3 0x2fbc2a8886510e6 0x614446865f1126 0x166c2c989891812))) (q (q (w 0x223c02c857f0b32 0x26c02285df0ba6 0x166028803d138e 0x16645c889890711) (w 0x183a05ac03d138e 0x44c11341a9840e 0x183c1f38be5045e 0x1a9c32580450c1a)) (q (w 0x197c43289c7007a 0x271c02c8045016a 0x16427e808080b3 0x271c01e80510cb6) (w 0x1d0c1b28b3680a3 0x1f7c5c183450f4a 0x1dec25f84b90092 0x1ebc3d987ed0eb6)))) (q (q (q (w 0x17ac34585510b5a 0x224c1c38669008a 0x16601e89c70cb6 0xee41dd8df70e35) (w 0x5c01e85bb1702 0x361c6564081938e 0x18c40c28345040e 0xf435686a714ee)) (q (w 0x20444785510136 0x1fc44686170aba 0x11402889c71c9a 0x1a9c3188060816b) (w 0xf405a83e700c3 0x204447888d1112 0x393430b807f0aba 0x2d60228051138e))) (q (q (w 0x223444480610079 0x1fc2ae8081111e 0x1444e38e4d0c2e 0x2d42cd8bc7008a) (w 0x296a030c045138e 0x15bc312852f053a 0x244c4be89f3188e 0x1ddc1a28c5918a2)) (q (w 0x18426a84b90ef2 0x20444783870aa2 0x223444486690136 0x393430b807f0aba) (w 0x1860228051138e 0x170c2e98059111d 0x222403f888d00c2 0x26c022803d00a2))))))) (q (q (q (q (q (q (w 0x1664302890c80a3 0x18601d86c680b3 0xf9c54883d50692 0x12426a87db0a8a) (w 0x189425f84b90126 0x1ecc4f9875b0ef6 0x19a42a885ad0f5e 0x170c345888d070e)) (q (w 0x26c0288e4d0cba 0x223c444803d001e 0x12601e80450ba6 0x4745c282b517b5) (w 0x28d434482890646 0x35d432f864b12de 0x174c02c804909f2 0x3c0e580170bbe))) (q (q (w 0x1447268617007a 0xe1c5824049808a 0x3c0e9804480b3 0x2faa03fc03d00a2) (w 0x1d44354860f0352 0x3c01e807f0d12 0x2d0203fc049008a 0x12403f867b0b32)) (q (w 0x12601e804500a2 0x170c306857f0341 0x29cc02285510b5a 0x26c1c384b90ef2) (w 0xa9419f8aa480ff 0x219464b807108ea 0x165433280818d6a 0x1ca44be807f111a)))) (q (q (q (w 0xe1c25c877d0eee 0x15045ef888f0abe 0x26c00b84d512da 0x3c022820902da) (w 0x222430b8051007a 0x25f4040407f8092 0x38bc40a408192aa 0x1d5c2d883d5038e)) (q (w 0x26c33280810f5e 0x124104816d010e 0x14401e800f008a 0x402089c387016b) (w 0xd0c01d814700ba 0x12fc25c80930692 0x1dec31283d307aa 0x1ebc3d989f30eb6))) (q (q (w 0x44c44685510b5a 0x223c2af85c3070e 0xf9c3028609088e 0x15146ba8a590d4e) (w 0x144104809b00fe 0x185c01e800f008a 0xf9c3d2405d9112 0x13543ea85450eb2)) (q (w 0x223c2a880590c3e 0x5c2b0855d1702 0x185c0f6809b001e 0x222401e804500a2) (w 0x16602e86310092 0x205442c806907a9 0x183c040823d0eae 0x199418d81850b2e))))) (q (q (q (q (w 0x21c04d814710e6 0x3c022820902da 0x185c2af8051007a 0x1fe024888f070e) (w 0xc6c0c285970101 0x1ddc439803d0cca 0xc0c03f84bf1cea 0x8240b6809b176e)) (q (w 0x19944328631001e 0x185c2af8059111a 0xf9c444888f070e 0x11405786510836) (w 0xf402e80510092 0x181430480b480ff 0x164446807f0b86 0x223c1c386170abe))) (q (q (w 0x1fe02283e71112 0x151434f8aa312d9 0x216471188148203 0x16fc4d5822f038e) (w 0x31e40c283a31c1e 0xa8c439824f17da 0x260c39480710a7e 0x2e042a7861f0fb2)) (q (w 0x2bc03f86510ba6 0x219464b81010a82 0x1ad402c888d0cca 0x5b4043809b002e) (w 0x185c0f6800f0412 0xf402280510092 0x2cda02cc05d0c62 0x1f5437e89130f46)))) (q (q (q (w 0x187c33883690706 0xd14656820d0fa6 0x86456b405d8aa2 0x15bc2d78187038e) (w 0x1d644898a730a4e 0x19ac44a407f868a 0x17403f876b08de 0x26c2f583450aa2)) (q (w 0x21ca02ec0450092 0x133c5c280f1150a 0x2194040837f0e62 0x1744468665016a) (w 0x157c2e186050c12 0x29643538303111e 0xf9c2238455146a 0x13e40d385451aea))) (q (q (w 0x26c30b80590962 0x114024820902da 0x126028803d001e 0xd1402d40599a3e) (w 0x222433187a500e2 0x15146ba83e7161e 0x8240b6809b002e 0x14401e800f008a)) (q (w 0x223c44680491126 0x198c038405b80b2 0xe1c1a28c5100bb 0x16c26a84f91112) (w 0x8240b6809b111e 0x14401e800f008a 0x16444680491126 0x1db402e847480b7)))))) (q (q (q (q (q (w 0x153c1a285690f3e 0x13e4285857f1702 0x174c59d8d7517ea 0x224c02c888d00b6) (w 0x5b404d80170092 0xf400780450412 0x177c679400f80a2 0xf668d8184802f)) (q (w 0x1a22022c5df17e5 0x3c019404998b6 0xce4c486aa801f 0x74028cb5302ad) (w 0x6146b983e319d6 0x1a9c3548ba10926 0x16642cd867b0c0e 0x2ef41d340598d3a))) (q (q (w 0xb5c35583e11b7e 0x197c32686890512 0x16430685dd1286 0x176218847480b7) (w 0x21644008a8b0621 0x325413683011352 0xe9c00180071602 0x177417f805b07c2)) (q (w 0x1644a1860d0b86 0x197432f865b001e 0x265c34f82d280b3 0x192c169405b830a) (w 0x2454a8185067a 0x27241f0839d00b6 0x26244b7405b80b2 0x1adc549407f867a)))) (q (q (q (w 0x54c42c81590e46 0x34fc0f884d5192a 0xa2416b87eb0d56 0x184c344822f0576) (w 0x2408b807f0b32 0x2acc32f865b001e 0x174c32e80591392 0x1192040c05b0c9a)) (q (w 0xf8c147801d1452 0xf8419e89890066 0x16c3268081152a 0x16e02c8e031392) (w 0x16a040cdb91721 0x1644e480810bbe 0x16e0078cc280b3 0x2060078b3d1115))) (q (q (w 0x26e2cd8d6b0d11 0xf9c05ac00f1679 0x24b401841019a7e 0x104c0808159131a) (w 0xa3c18b888b0816 0x197c0c28289063e 0x1a94351809b081e 0x196c6fe88b88063)) (q (w 0x21e44c488a701f6 0x26e007886b109a 0x34fc04d88191679 0xc0c01883210636) (w 0x103c32f840b001e 0x2c82018c3e70826 0x26e1d380090246 0x55c0a980df19b9))))) (q (q (q (q (w 0x1b2206fc003021a 0x37c1d3809b000a 0x26245d086190ab2 0x197c202840b1c6e) (w 0xc432d855d149a 0x4062e98bb68137 0x37c0dc8c2f13ed 0x26241b186190456)) (q (w 0x102c080865f1c6e 0x38dc60283ca8227 0xc404d81010226 0x38dc35540318816) (w 0x1b245a583e48137 0x61416c884a8227 0x103c10a89a90102 0x26c024828907ce))) (q (q (w 0x197c71b86a70bbe 0x122040c0310826 0x37e32f8e3701be 0x1a9c2ef86090079) (w 0x38dc02482890cfe 0xf40408858807b 0xe9a018c0310136 0x1fe00486c900fe)) (q (w 0x2a2c188811d0631 0x3c401880113e6 0x119409e81768103 0x2041d384450226) (w 0x170c16c807f000a 0x28c432d81850d4e 0x12435382890bbe 0x26a442c8e3714b2)))) (q (q (q (w 0x135404d80df007a 0x103c209865f0062 0x197402c84050816 0x16ec1dc8b388063) (w 0x12611c8d12807b 0x29343f882030d59 0x27cc40140598bbe 0xc4443407f8c42)) (q (w 0x2063b688f68063 0x26e1c7870b03b1 0x1dd406fc00f1001 0x4f600788f68227) (w 0x11d20a3c00f1251 0x3a5c34b41a18eda 0x6a60078bf0834f 0x37a0e9c76d0279))) (q (q (w 0x332c40041d98046 0x8363ac880483e7 0x201210cc4130c21 0x31f474542278e66) (w 0x136c29b42699b56 0xa0623b890484ef 0x4c2142c00f1525 0x91a098c33906e6)) (q (w 0x2012123c1810306 0x1af40d3428994e6 0x5b44b541a78b8a 0xab60078980853f) (w 0xf841f183930281 0x2a41364141880e 0xb4e2518cbc856b 0x14ea16bc17512da)))))))) (q (q (q (q (q (q (q (w 0x3c47d42df87e2 0xbc60d1822c85df 0xbce0c1864d1aa5 0x25b428385951a71) (w 0xc3e0cd822a85ff 0x24120b8c17104d1 0xe1c113426987ce 0xc4600786b8844f)) (q (w 0x152218cc9d31409 0xeec5b643278e22 0x2cac446434187c2 0x168c2da83e08687) (w 0x1d2a1a7ca5f0ab6 0x1e921a8c47908fe 0x157c2be4359841a 0x6ec2d2435d8cc2))) (q (q (w 0xd8e32e857d0c16 0xda635f84ef1679 0x30c21b5ccf11929 0xf8c1f0836b009e) (w 0xdce041824c86db 0x2141bec00f1209 0xe3672388f68713 0x3c401438f868a)) (q (w 0xe963198b148747 0xea61fc83fd1325 0x63e2ab818f0add 0x12e21d5c9311825) (w 0x11ba1ddc43111f2 0xa242d943c38102 0x31e40f58bc88513 0xbf405684cc878f)))) (q (q (q (w 0x2b632d86290c4e 0x83e10786a515dd 0x2a821f5c00f0511 0x177c4ee43ef801e) (w 0x95c480417f82fe 0xd4e1a9857c87fb 0x14fa203c6bd11ed 0x30a401844098dba)) (q (w 0x10ee00788628833 0x1702221c5d50af5 0x296222ec39f03d2 0x102c51889891822) (w 0x129e1cd8e4288fb 0x1c08f880913f5 0x3ae01480ea823f 0x12ae71c81bf1285))) (q (q (w 0x1962270c39b11b9 0x6dc49244e582d2 0x2b320dbc1e70452 0x39607280e906f6) (w 0x3a624e84a31835 0x344227fc31d11c1 0x154403f451783d6 0x1486007838e80ff)) (q (w 0x202a291c9d91165 0x349c238452f8906 0x14d6401897d1526 0x31f45a781731ca1) (w 0x1761a2805c8a7b 0x178a1dfc3bf1b6d 0x23da2a1c50b0636 0x391c2acc00f0046))))) (q (q (q (q (w 0x164e70488988af7 0x165632989cd116d 0x11ca134c26907c5 0x166e24185978182) (w 0xd3a2ceca1f02a5 0xe5420283dd0aea 0xd3e19b833b17c6 0xf761258c411665)) (q (w 0x341a202c01f13ed 0x15d6676835b0672 0x286c3e281e9139d 0x436001810c8b3f) (w 0xf8a2d0c6090499 0x25b22d9c3e50772 0x103c4b4854b0f86 0x17660ac8b888b6b))) (q (q (w 0x22344498bd11111 0xdfc6fc45dd911e 0x223403f88928bc3 0x345a03fc00f111e) (w 0x120447a45e38306 0xce432580328bdb 0x17ce24085368067 0x55c2fbcd2319cd)) (q (w 0x181606781568bff 0x116e2a4845b1235 0x1c3a309c0b302ad 0x1afc68146198676) (w 0x14062808c3a8c3f 0x2b6a313c10312bd 0x77464846298a1e 0x1916195892683bb)))) (q (q (q (w 0x338213bc6bf04ed 0x1b1416f437586ea 0xde361803685bf 0x992328c6bb15cd) (w 0x1b0c4794265800e 0x66600781988ca7 0x4c232bc6bb12fd 0x1294074413186ee)) (q (w 0x19ae35e8cfe81d3 0x248a338c6bb1299 0x8f4187467b8d82 0xf1e00383c6861f) (w 0x336a03fc02300fd 0x8c38c4687801e 0xde33480368d13 0x1c5234ec6c1148d))) (q (q (w 0x1aec1d2432b8656 0x1a7e3628e12874b 0x18ba343c0230d0d 0x3240ab40ad815a) (w 0x1a8608489f88c5f 0x242a329c4810ca5 0x30f41f041218242 0xc2c65c46a591ba)) (q (w 0x1ad61bf807c8d63 0x10542288c2915d9 0x234220ac93917aa 0x1aee4828e8f06d2) (w 0x2a4a2aac20d0aa9 0x183235fc9051cae 0x175401e86111d06 0xb1448845d599ea)))))) (q (q (q (q (q (w 0x43e18e810e8d83 0x3a222eac5d51701 0x19246c046c5801e 0x1b361a2846e8c93) (w 0x134a372c1671711 0x168a267c4cf19be 0xf8c20c84d386e2 0xf344a185d317c6)) (q (w 0xd9c5e0846e8dcf 0x24fc4234485890a 0x222c26a84e70a8e 0x4c4ea87bb0a8f) (w 0x20bc3c983810aa6 0x11ec2448781011e 0x1fb4623847508ee 0x7cc5f8876d0fea))) (q (q (w 0xe1c47b88fb1006 0x12141f38023075a 0x4e00784310c66 0x11dc2448547105d) (w 0x1d9c2a98b7e8a8f 0x1e4c2a3846f100e 0xeec1d984df0e8a 0x18cc24283e70046)) (q (w 0x4e009800f0862 0x23dc2a3876d08dd 0x8c00780131576 0x12e2009c43107ce) (w 0x10041d683b512c2 0x311c23d85470cd6 0x12141f380230102 0x4c00784310c66)))) (q (q (q (w 0x1d3c0218aae8103 0x11ec2a383bb075a 0x18cc24283e70046 0x204009800f0862) (w 0x3c21880230786 0x4c24083c28027 0x4e2188023001e 0x7f413c83b50b99)) (q (w 0x19dc6ca8695036a 0x18cc3f387f50ce6 0xf3c583408189b6 0x23c00a83ad0086) (w 0x11c425c84bb1446 0x10c43b289570f9e 0x19ca00ac48109b6 0x1f9c3fa80811bea))) (q (q (w 0x120426d8633002a 0x545b48800802b 0x56218863309b6 0x1b5c339857f1859) (w 0x2aec5b488870fd2 0x18cc3458023001e 0x1f9c5cf40818b4e 0x1d141a287a711f6)) (q (w 0x2041d984df0802 0x10c431983e71122 0x54445835f067e 0x20600780230026) (w 0x9cc2c586b102f9 0x1d1423886730e3a 0x9e43b687e70fea 0x7cc53783b309be))))) (q (q (q (q (w 0x19ac0d388f711f6 0x18cc011800f0102 0x206009835f0862 0x2aec139c3e3110d) (w 0x10c41f380810a8e 0x8c0098015067e 0x24c12d4081801e 0x19c38e827905c6)) (q (w 0x1d2c33a8df303e6 0x17242f785cb0f02 0x1fd434a86990f76 0x11ec2a388fb0fce) (w 0xd7c218863307ce 0x3c0118013002a 0x17bc3dd40158102 0x1f9c3fa86730d2a))) (q (q (w 0x24e1af863311f6 0x6d42f781fd0b99 0x19dc34a869904f6 0x1f9c3fa844f0ce6) (w 0x24c47d83330c66 0x158c2a940938862 0x23ec3f3867317e2 0xecc26f87450f26)) (q (w 0xd7c04080150126 0x8c00784310026 0x33bc00440138c66 0x64a040cddb002b) (w 0x2aac2478497058e 0x6c2049c5c90b96 0x24bc04983a509be 0x1f044448633122e)))) (q (q (q (w 0x3c47d87f50fce 0x22542c0854d0046 0x12244958c468127 0x24c44b829f105e) (w 0x200c4be8889112a 0x15b2049c023001e 0x6342fc83df067e 0x29420c9c3e70c8a)) (q (w 0x59435b41b1881e 0x3c4828369108e 0x2212dc1590046 0x96a13cc62f1926) (w 0x2884514425b87ce 0x32240bb427b87c2 0xf94041873d0982 0x746b28a25112e))) (q (q (w 0x222c0ab81ab04b6 0xb8e66b800904f6 0x4742638ad31449 0xb8e66b800905c6) (w 0x222c0bb825b0dc1 0x28940418a2d12ce 0x2adc0d58a211aca 0x6ae0ab815304f2)) (q (w 0xa9412b8e4d192d 0x21cc41780c1054e 0x21944018955030e 0x6ac08e8a25033e) (w 0x3aa12dc023001e 0x1eac213867f0132 0x11dc24088950062 0x222c4d989050fca))))))) (q (q (q (q (q (q (w 0x1e0c12d8dbb02da 0x16cc47d84c507ce 0x289400f83e507c6 0x4741e68023001e) (w 0x6ac0a581590212 0x71c08889b28133 0x225c116888b061a 0xf9c00f84d512ce)) (q (w 0x290c48c88dd14ca 0x56404c839b1b12 0x47443980f1001e 0x2660d58109108e) (w 0x6c00e8a431449 0x47404c815501d7 0x259c0bb40998356 0x120c29a41118106))) (q (q (w 0x8c00781ab9116 0x9e441781590176 0x2644bd815302ae 0x1ffc5d481c284b7) (w 0x96c27c816f0e22 0x4fc107811107c6 0x8ac3098a7103b6 0x9e40a9822d144a)) (q (w 0x55c00480a1156e 0x30ba088c09912f6 0x259c3ff83e30302 0x29c412d813f09f2) (w 0x2846d781530c26 0x2644bd81570012 0x259c1b641118222 0x6ac4bd8ab7099a)))) (q (q (q (w 0x2ec0ac882f0222 0x55c0a982791b5e 0x3c04c897b0012 0x237c44b40998046) (w 0x103c22a88910f56 0x130444782e30496 0xf942d98a43045e 0x55c13c801d1aca)) (q (w 0x2413d83e70046 0x2e52088c09919ae 0x6042ae8323146a 0x100c126843908aa) (w 0x305a09fce050496 0x6040de80b90502 0x8c00789e5049a 0x157205cc88b07ce))) (q (q (w 0x182451885bb0872 0x20c09f81770172 0x7c1158a250556 0x9ec46e83e506aa) (w 0x25ec08d8099098e 0x56408e81170212 0x2644fe81108133 0x25ec08d80ea8133)) (q (w 0x2640a98155023a 0x12fc39a82ea8133 0x241205cc43104ae 0x205444580eb82c2) (w 0x1a744488413081e 0x196c44a8c970912 0x2e44498661111a 0x8b449281c710e6))))) (q (q (q (q (w 0x24064801b105e 0xf8c615837f07ce 0x2224011800f07ca 0x54c078859d0132) (w 0x2e60aa859f10ca 0x275c64a85790b81 0x74004804d0096 0x54c2ce859f0172)) (q (w 0x3c1fe40b982aa 0x136c52c88968223 0x1764040413f89aa 0x20540af884702b2) (w 0x185c53040819116 0x249408a879082bf 0x16fc105824c82c3 0x266c15c41ab94fe))) (q (q (w 0x88c1268181037a 0x55c04181ab03be 0x373c30741ab82aa 0xd8a0deca530452) (w 0x16f20e1c5b90446 0x18240e1822d0aee 0xf8c2b983e5037a 0x116446d8c5e837b)) (q (w 0x82e40c888a83bf 0x1c1a107cd0b1121 0x280a111c3d3075e 0xfb46ee425b82ca) (w 0x11ba13cc5370a76 0x107429e427b867e 0x196453a42818a1a 0x310a023c50f008e)))) (q (q (q (w 0x95c51d42e383a6 0x311c06b847485d7 0x8d42c743338862 0xc4fb423580d2) (w 0x2234497889486c7 0x3c47d87e71122 0x2234624889486db 0x2aea1d2c00f1122)) (q (w 0x3c03343af801e 0xf0e00788048777 0x352c44943cf9226 0x221c1fa83a4883b) (w 0xf62227c891102a 0x39a237c8050eb2 0x2a8a073c0ed0516 0x23e418c428b8bbe))) (q (q (w 0x7445894319801e 0x2a1452b8cc488f7 0x383a242ca0f12b6 0x199403f448f847a) (w 0xbec1278bed0c62 0x2bac18d86ad040a 0x200c4f985dc892f 0xbec1278023001e)) (q (w 0x13e433282050636 0x197c68a4205892e 0x81618d8183040a 0x198c102865f0985) (w 0x360c2d2854c840b 0x20541088b5e892f 0xa3407a44c39122 0x373426e881681eb)))))) (q (q (q (q (q (w 0xcaa146ca93120a 0x333a26fc1cf00d6 0x1284599453d8186 0x308423845638936) (w 0x16b22b9c7650e3e 0x15aa1d6c3ad076a 0x110a0d6c1b5035a 0x379444543b58676)) (q (w 0x12044824443905e 0x325400f83628af3 0x7443224363845a 0x163e01183108b17) (w 0x31da2e4cb0102ad 0x54c50e892d018e 0x3c10645cb961a 0x38e42558244841b))) (q (q (w 0x3c694846e8957 0xb4c388446f8046 0x223c1c3846e85a7 0x2e745c045cd9112) (w 0x11ac15245d98ba6 0x155c3ca8df311fa 0x1ca440289130ad6 0x103c10845578d72)) (q (w 0x280c10545ef8822 0x31cc0a845f982b2 0x196e26d8e928cb3 0x3aa2bcc00f0af1) (w 0x17841f040eb87e6 0x241444783e703a2 0x47442c88731d22 0x224c00780230132)))) (q (q (q (w 0x222447389bc8bc3 0xd54446855d0bc2 0x120c0788893067e 0x120c1348dbb105e) (w 0x5640b7882f1116 0x2e243728dbb02ae 0x240078023019e 0x84455642698cc6)) (q (w 0x369c48245e19122 0x8c207888b0102 0xe92330c3e7001e 0x1984108866b8cbe) (w 0x23ec3e083e107ce 0x216233fc00f0046 0x199433f8695920e 0x19945fe88928cff))) (q (q (w 0x21cc0e882890cc6 0x223c011837f001e 0x19fe004867f0d2a 0x292a34ac0f10c09) (w 0x1994373469995fe 0x14ec44b889107ce 0x255c3c182770a32 0x20bc44584830d32)) (q (w 0x59409b81690272 0x2e240ab81590246 0xdfc40a800f019e 0x67c11685b70b72) (w 0x241cd88890d2a 0x136c12f46998cfe 0x26f4449425f89aa 0x3a04331848304be))))) (q (q (q (q (w 0x5a411e882f1116 0xcfc09181ab02ca 0x2e241f283e102ae 0x67c115822d019e) (w 0x1a6433f88890012 0x6ae00486950132 0x19aa11eca631d21 0xf841f283e706aa)) (q (w 0x224c21884bf06fe 0x23dc3e0877b0cc6 0x3c011821111f6 0xf8212fc8890d2a) (w 0x1dec25f837f0cc2 0x1a54011800f11ee 0x97c33188930862 0x6ac11e888910b2))) (q (q (w 0x24a0d5c0090cfe 0x170c44b83dd0f9a 0x358400983e71116 0x197c44a83a51492) (w 0x222440a88910422 0x223447d87c11126 0x4e3318023001e 0x2afc27183650801)) (q (w 0xcfc44b84b9188e 0xf841f186e706fe 0x1dec3b6843107ce 0xf34011800f11ee) (w 0x151c62340938bd6 0x12e419f8897112a 0xdfc1f186e70cbe 0x10c44458b23081e)))) (q (q (q (w 0x8f6331855d1126 0x14a40408da70a75 0xcf42238093047a 0x1dec0098a9517c6) (w 0x23ec47b87830eda 0x198c44986650aba 0x24007802310b2 0x133a009c88904d2)) (q (w 0x4c1cd8663023a 0x9a40d58009090e 0x2408e86048027 0x1a92040c2690356) (w 0x2c8c3d586a70676 0x139c1bf888b112e 0x12fc42384d511ce 0x1814078810700ce))) (q (q (w 0x2224218800f0046 0x2fc431886631126 0x154404088890862 0x15643bd8665111a) (w 0x3c01186631126 0x223c13481ab0012 0x19e00280138026 0xb3415c40818006)) (q (w 0x11c2049ce8105da 0x198c13741ab8eda 0x205428c8890847b 0x8f415c425f9116) (w 0x9a60018906847b 0x2ada137c39f0b11 0x3132166c0a3013e 0x8e411242ed8006))))))))) (q (q (q (q (q (q (q (q (w 0x2b52200c19f03b6 0x18c432944878302 0x14662f485bc89c7 0x4160b38105029d) (w 0x53e44b85e1111d 0x17922a3ce8d1165 0x105c023814900ae 0x11e287854b169e)) (q (w 0x3a2a02bc4810c3d 0x1c420a4cdab0e22 0x13de71084f71c66 0x1ab2253c4a71d21) (w 0x11ca2c4c31b0bbe 0x1ab22f2c3450902 0x174c71c84ab040e 0x12ac24982c88bd3))) (q (q (w 0x187e1bf8afe8957 0xa92330c01b1249 0x14c04d4663858a 0xba425e81f50072) (w 0x1bac4ad87750266 0x26e24485968073 0x4020fac39914b1 0x2edc30845979a56)) (q (w 0x3c589466b9756 0x119632784648cff 0x27da259c4b307a5 0x36b2327c3e5009e) (w 0x1a561ad86c9009e 0x17022cbc5971c71 0x15f22e0c3e514ba 0x83454846998c0e)))) (q (q (q (w 0x181e3038228841b 0x23f2352c337163d 0x12242bd46b7801e 0x1b5e07d88468af7) (w 0x1cfc129842f0c49 0x1ef43db87b90d8e 0x7ec0d985f10ba2 0x218c1b0803f0022)) (q (w 0x1ae44c18dc70442 0x200450788051226 0x462a882890762 0xfe09481270e6d) (w 0x69a0d9c30d0fed 0xc3439741a78c66 0x1f3425641fb8d7a 0x1492110c5d3179a))) (q (q (w 0x10cc1e942538226 0xe3c23a847f0a62 0x23dc3b6875b068a 0x14ac23484ba8513) (w 0x1b41a383d686c3 0x11e429584b90702 0x264a1a3c47f0a62 0xd821c7c4d709b2)) (q (w 0x1b341a38475011a 0x1b4144408d868a 0x23429884690a4e 0x23dc3ad876d0ef6) (w 0xa262598532811b 0xf641c3818f0865 0x14b44c986ff07a2 0x244c14483ed07d2))))) (q (q (q (q (w 0x1564402877b12a2 0xd1421584310046 0xff45ab81f2831f 0x324098428984ae) (w 0x22dc11a889a868f 0x216c459886b1036 0x30443743618b2a 0x265426743b19076)) (q (w 0x1b0c29d43d1823a 0x20cc24488ae87af 0xff623984750862 0x10ae41a80c111d9) (w 0x13e42da84150411 0x8244b68e5a882b 0xcfc725442f9b56 0x12b627c84cc8867))) (q (q (w 0x1212259c61d1c99 0xfd411a448589aa 0x32040db823a846b 0x69c448423b83ce) (w 0x21620d3c897111e 0xd0c44844bb94a6 0x20440348d3c8687 0x98e131889289af)) (q (w 0x224a26cc6170ca9 0x185c2af426784ce 0x14ae31588928a4f 0x14ea136c61704d9) (w 0x3c29b4531801e 0x14ee32388928a6f 0x19e22afc00f0ced 0x3c33945b5801e)))) (q (q (q (w 0x187600786748ba3 0x110221cc4391125 0x185c22244418c2e 0x10f621e8892888b) (w 0x17ea300c00f0c01 0x3c34d45fb801e 0x17f600785fc8c57 0x26ca323c00f0d2d)) (q (w 0x3c2994655801e 0x199e30b86668a67 0x180a135c61704d5 0x185c2ae4603801e) (w 0x19ce30b8a6a8abb 0x2c6a33ac00f15ed 0x2cec4494677801e 0x186630c88928cf3))) (q (q (w 0x244234bc6171479 0x3c5cf469b801e 0x1af600789348d73 0x2f4a361c00f16c9) (w 0x185c56846e18c2e 0x1bae00788068dcf 0x12ba37cc6171975 0x185c15444af801e)) (q (w 0x1bfe00789148553 0x3452164c6170591 0x185c14847078c2e 0x1c2e30b8c3e8523) (w 0x1cba387c00f0f61 0x185c70b4713801e 0x16ae00785aa8e2b 0x37e20bcc00f02f1)))))) (q (q (q (q (q (w 0x3c3dd4717801e 0x147e007851e8e33 0x37f229cc00f0a71 0x3c69b471b801e) (w 0x1c7e00789208e3b 0x118a284c6170a11 0x3c0854463801e 0x1c8630b88c28217)) (q (w 0x2b02280c6170a01 0x3c19547238c2e 0x1a2600786888657 0x224a392c00f155d) (w 0x185c0f647279a8a 0x1cbe30b8bda83db 0x224a398c61713e1 0x3c11340a5814a))) (q (q (w 0xf1e30b83c6844f 0x17ca1acc00f06b1 0x3c29a45f3801e 0xe36007838c8a6b) (w 0x1fa2eec6170bb9 0x3c35d407f8c2e 0x1cce30b8bca8d77 0x3a222dc61708b5)) (q (w 0x3c35f40e98c2e 0x7ce00781f28d7f 0x1552056c0ad1125 0x3c3584555801e) (w 0x178e30b85e28d63 0xa32267c617099d 0x185c18c428d801e 0x43e08788928633)))) (q (q (q (w 0x3a62324c6491125 0x3c3604735801e 0x9e600782788d83 0x11ea26fc00f09bd) (w 0x185c255447b801e 0x1cee30b88ce8957 0x3aa15ac6170569 0x3c2ab40eb801e)) (q (w 0x170630b85c08aaf 0x232008c00f0021 0x3c0c7408d801e 0x3e0078288831f) (w 0xf42144c6170755 0x185c21543ab8c2e 0x5d6169817487a3 0x2222169cd0f1175))) (q (q (w 0x10ae447888d0ebe 0x94a284c0230a11 0x97a129c02309ce 0xba230bc2ef0f06) (w 0x3ec273830d0b56 0x16ae1f980b485d3 0x1cfe00181e91929 0x211a2d5c5ab110d)) (q (w 0x13c11447438d86 0xf0c2a88dfa8453 0x229c24088ae8e9f 0x22ec67b88528ea3) (w 0x1d5e2c08dc68eab 0x1d76432825700fd 0x22344478e8510c9 0x1d8e12b87348ebf))))) (q (q (q (q (w 0x1d9e05286310d35 0xeea254c50b0951 0x13bc0d9476b81f6 0x132422886e08edf) (w 0x1dde0b68c968dc3 0x2de19e83c5016d 0x19fa1e2c7830a61 0x118407245319d2a)) (q (w 0x4244a240e58676 0x136c05a446182d2 0x222c24082848ef3 0x82c44a80230efb) (w 0x14143c0c4d50482 0x26242ef8bab09f2 0x1e361f38e928f13 0x81c3c8cd1f02fd))) (q (q (w 0x177c3c486ad0f2b 0x81c1cc47899c9a 0xf9c6794399980a 0x1a41564797816a) (w 0x1e66117823910b2 0x5c5f2881b0cd6 0x13f401887971166 0x13e41cc89890d46)) (q (w 0xe6601185df09aa 0xe6423b85371115 0xbbc3c184d509f2 0x107c5ff43998046) (w 0x107c1058398883f 0x13e42ef89890b32 0x13421ccc65d0a0a 0x95c38d862301e2)))) (q (q (q (w 0x18c424983b910e6 0x2e4401183a313e6 0x177c35683030b32 0xe6457587890b12) (w 0xe6435682070c1e 0xfbc44743998bbe 0x1c8442c887304ae 0xc6c181855d05aa)) (q (w 0xee63c483990592 0x223c1f78c8710b1 0x183c101830304ae 0xb2410385df0772) (w 0xc6c43987890732 0x107e3c483990592 0x183c20f85710b79 0xb2410382030772))) (q (q (w 0xe662ef87890732 0x95c44188210d35 0xc8460f43b9828e 0xce42ef82c90d2e) (w 0x11a412b81f2883f 0x225434d83b91042 0xee60ac82090046 0x2bac26a8e931115)) (q (w 0x2254120861107ce 0x8c2ef8d8d0416 0xee431881590412 0x5641cc8209083e) (w 0x185410382c88773 0x1164254833d06f2 0x19cc57585df11b6 0x1c1a1dcc1830772))))))) (q (q (q (q (q (q (w 0xee420fc1830636 0x347c45943b98bbe 0x157c240881b0f32 0x116601183a311d2) (w 0x221c19e8a31055d 0x1aa429d863108b2 0x144c44a83b90bbe 0xee43c885df0d5a)) (q (w 0x9043c842af8416 0xcf2157c3b9055e 0x11dc34d44598a16 0xabc44a80af0a9a) (w 0x1aa4318853b0046 0x1e541dc81590bbe 0x2b2c10942af8772 0x1562ef824100aa))) (q (q (w 0x3a4c44680770559 0x8e440a889510b2 0x347c26a822f0482 0x222c16486ad0cd6) (w 0x177c0118ac5085e 0x1e32109c2af02b2 0x22544458ca911ce 0x5641cc85df085e)) (q (w 0xabc56280230642 0x2340c742138426 0x2224423888d19ee 0xfbc05e408d8046) (w 0x157412b871b165a 0xc4436f88731c9a 0xe641058a1d10b2 0xc8472f83030046)))) (q (q (q (w 0x2f6109831b0406 0x56471089b918ad 0x2f610980bd031f 0x267c101cdbb0011) (w 0x221c046888a855f 0x15442c82af10e6 0xf0c3ac81590b96 0x110c01180df0eea)) (q (w 0x82c12082191ad2 0x177c1cc8213017a 0x23621881f280ab 0x95c44486a90c62) (w 0x8c02a8d5110e6 0x2f420e81590732 0x84c0c782130bbe 0xc842ef8e3c80ab))) (q (q (w 0x11400b8ba0817b 0x22d43d288b2802f 0xf0c05a8759114e 0x177c20e855d0bb2) (w 0xc41e684d50642 0xe6400b83e70cba 0x11405e802300aa 0xa144be83d0802f)) (q (w 0x5c23b849f0746 0x2f402284d50a26 0xe642ef841d0046 0x223200bc32100aa) (w 0x143c3be40458b16 0xc842ef86ad09aa 0x5c44a802300aa 0x2f61e7856a802f))))) (q (q (q (q (w 0x22ba0c7c023028d 0xb4c42942138eaa 0x2d605a8579055f 0x1645c083cd0831) (w 0x1a146dc81de80b3 0x37c40e3873085a7 0x236c3064321911e 0x1d7c2bf83210062)) (q (w 0x1ab42a8804910b2 0x2224439888f0636 0x177c0c1829500b2 0x29cc1d187ed0aba) (w 0x1261cc80230786 0xc862ef841f10e5 0xee645489d1075d 0xee401882d31139))) (q (q (w 0xc6c35686a909aa 0x164024887b117e 0xe6401185df0642 0x18c43ae40498aba) (w 0x71c1818a4d0d52 0x222407d81110e36 0x15741cc85df052a 0x12600b88470092)) (q (w 0x222202cc65d0591 0xc0c54282d38dae 0x1b7c024801700b2 0x21cc01183990622) (w 0x177c024865d083e 0x12472687910093 0xf0468f85a280b3 0x14540248c1f083a)))) (q (q (q (w 0x1ab41cc86a908be 0x5c2ef8059040e 0x393417f817e80b3 0x2c1a17fc04900b2) (w 0x73c029825500ca 0xa4c25e82ad0f32 0x205402286450266 0x222442382d3111a)) (q (w 0x260c37686df0eea 0x1541cc831101be 0x8bc26a8023002e 0xbfc11c88590482) (w 0x114145896c808b 0x177c33c80af00b2 0x3842022c04900b2 0x19e402286ad040e))) (q (q (w 0x11602480590bbe 0x1872029c58910e5 0xe8c47480559736 0x21cc18d86a90c62) (w 0x19e40578023008a 0x19602480590bbe 0x19406fc9491589 0x19e4057805312da)) (q (w 0x1640248e4d008a 0x12472688950bbe 0x221c73785cc808b 0x23a402a889480a7) (w 0x2bc31880230746 0x107435686a908be 0x1242ef80450606 0x10744b680af01be)))))) (q (q (q (q (q (w 0x1ab4354845f0092 0x1562ef80450606 0x14541e087810c21 0xe6402a86a908be) (w 0xc0c20e80170d5a 0x5e02485df008a 0xa82022c3f70a65 0x1dca024c2a3032a)) (q (w 0x74c58140558a1e 0x156282808500aa 0x21cc02a80bb052d 0x1540ac8d5080ab) (w 0x8c3758d4080ab 0x1c4171405984e6 0x105c23b836f00b2 0x25040ad88151bb2))) (q (q (w 0x8c423882f12da 0x110c28385290d16 0xd1c004405580aa 0x141c0ac84591292) (w 0x564504899100b3 0x21fa032c20b00aa 0x51c3e082570c02 0x170c42c821105de)) (q (w 0x2166a986a913ae 0x1c04280bb0261 0x542042c32307ce 0x16406fc0c70276) (w 0x38c43284d9010a 0xaec16881b905b2 0x36ac0178be100ca 0x61422c84a31292)))) (q (q (q (w 0x82c283805502b2 0x211c3b58940805f 0x14a426a868b10e6 0x244c8820b0046) (w 0xddc07380c9018e 0xbc22c84a31292 0x82c283805502b2 0x4c40f08ce6805f)) (q (w 0x60c1028a090bc6 0x37c00440599292 0x141a340658306 0x51c12b8872810b) (w 0x4c405d80cb10ca 0x1640428065000e 0xddc5f082bb01c6 0x60c22c84a31292))) (q (q (w 0x141c02a8159005e 0x347c446402f8416 0x1663d386b880ab 0x196216844d0351) (w 0x162042c4310699 0x1664388dc50db2 0x2161c7870d0109 0x61206fc0ff0221)) (q (w 0xa0c13540e38376 0x4c631986bc81cf 0x22c445782c514dd 0x7ca099c0c105c6) (w 0xb8c3198a6f0532 0x20cc420883f0862 0x46437c413b9056 0x6566d1889a82b7))))) (q (q (q (q (w 0x222a0dcc52f1035 0x816444843116f2 0x2954103c1150c25 0x66c0d1815b0012) (w 0x90649282398cca 0xc5c17e82610011 0x1c3c30d827a84c3 0x20bc343835d0912)) (q (w 0x25f42ff80e3192e 0x55c1d180bb11d2 0x19740ad831705ea 0x8b412086650046) (w 0x9c438540e38472 0x1aa400e869884d7 0x55c17e828704c2 0x47418c42618a4e))) (q (q (w 0x8c130827181e2 0x2bc4078831884c3 0x9846a9828705fa 0x8c0ad80e304d6) (w 0x8e432e82410456 0x38e32e88950cca 0x15f430581bf0b49 0xff20dfc9ef06aa)) (q (w 0x2644fb833f03a6 0x348c08a81570176 0x8ac07181bf195e 0x8e41208527045a) (w 0x19940ad865d0046 0x10c409840e390b2 0x264444882f112e 0x6fa098c8651a46)))) (q (q (q (w 0x4c40048d630346 0x19940ad865d0a4e 0x15dc0de88428263 0x79c49282f106d6) (w 0x4c457141bd8cca 0x68409e4131837a 0x211c27387f6827b 0x1cba0d0c8971112)) (q (w 0x28b463a81bd99ae 0x139c444811d0242 0x225442387f709aa 0xbc40044121912e) (w 0x45408c82f5037f 0xc5414181208473 0x48609880230606 0x6146cf830f0c2d))) (q (q (w 0xc9464e816702ca 0x8e40a981590242 0x69c44a41218046 0x145c10381be834f) (w 0x81c00441bf83ce 0x147c43541a38346 0xbbc4aa8783054e 0x5b40b5824f0746)) (q (w 0xbe405d815902ca 0x269c08c815319ba 0x8c0c381a303ca 0x22bc1278af08347) (w 0x15fc43286b7028e 0xb8c1c6833f0afa 0x17dc64b8d9f03cf 0x7940df85270046)))))))) (q (q (q (q (q (q (q (w 0x39ac24b4207845a 0xcfc2be82fd0296 0x51c1278af107fa 0x325c0f384771b22) (w 0x2af20a3c3a312fa 0x81c0a380c902da 0x6040df85270046 0x9c40ab41478456)) (q (w 0x79c05d814683cf 0x51e0d181bf0046 0x7940f380b314cd 0x66c0dd8a7f0afa) (w 0x6fc2938147030a 0x38c01181310242 0x2ce42c86650cba 0x7ca071cac9112d))) (q (q (w 0x10c438d83bb0d22 0x17143a7412184ae 0xca439184448263 0x66e0e98470828f) (w 0xca20d1c1991115 0x28c00941bb888a 0x6fe1ce83e48027 0x4c0df80a30375)) (q (w 0x6ee011813c8027 0x6fe05d833f0852 0x22f446a40138026 0xbbc3e083a483a7) (w 0x222c2bc889483cf 0x38e0718872840f 0xf9c11cc023040d 0x986327822c8483)))) (q (q (q (w 0x121c353826d0ffd 0x6c1158a250e7a 0x52c0688cdd1b92 0x10442a48c3902d2) (w 0x114c2288455081e 0x9ae05184450496 0x79e68f8e4d03cd 0x34400d822b045e)) (q (w 0x28c011826b1872 0x114c228840f07ce 0x17bc0f3426b8496 0x9ac42c840f07ce) (w 0xcfc09e41e78046 0x9c66e48444827b 0x79e0a581e70146 0xbbc3e087ab029d))) (q (q (w 0x103c20883e703ce 0x92c22984550806 0x1524011826b10b2 0x53e125845108a6) (w 0x15342a58711191d 0x28c068816d1292 0x34b20a7c14f1442 0x53c051854508a6)) (q (w 0x79c2288d2c83cf 0x22520f3c14f0146 0xca2135c82f0af6 0x103450c427184e2) (w 0x222430c80e3112e 0x22444478169088a 0x240a3870104e7 0x103c1f388590bde))))) (q (q (q (q (w 0x92c22984510a92 0x1b24117822884f7 0x51c04c866504e6 0x52c138827b0012) (w 0x103c22884530a92 0x33c0f383e70496 0xf120a3c0a3029e 0x51c445414b8eca)) (q (w 0x28841f3814a829f 0x2194068848316f2 0x4c0518429105e 0xe4c21f4013829e) (w 0x84c441414b8676 0x4c1cf8a9c829f 0x2dac1f3820683cf 0x51c0118d1f1c9a))) (q (q (w 0xe9c21f8339088a 0x26c40f380a30296 0x4e00980a30192 0x4e00981bf07c9) (w 0x3240a38e4d1b3d 0x10a405d80230336 0x54a0a3c0a3088a 0x741f28147098e)) (q (w 0x51e00981591772 0x8c09e81591855 0x4c0a384290176 0xc4426b8cb08027) (w 0x4cc432413d8876 0x389a099c0230276 0x3cc1f786c7060a 0x62c3b1825701ee)))) (q (q (q (w 0x304331413b8312 0x52e5d485a2828f 0x35d20c4c0230785 0x66e19c84f9179a) (w 0x169c01183db07d5 0x6fe1c381d10652 0x79e31386e51c3d 0xd6437483e71b0d)) (q (w 0x17d41ac42078046 0xe8c3f682071122 0x10ec11782270b86 0x22340df8865031a) (w 0x36220dfc1d10046 0x81e5ca839b18de 0x84e1ea87530789 0xa12113c4c514ed))) (q (q (w 0x1ac3634229892a 0x59c622406b80da 0x9d413f808c84e3 0x9d62ec8b9684e7) (w 0x1dc213dc1650a3d 0x12641ec84bf00c2 0x8c36240618702 0x2f601180bc84ff)) (q (w 0x1aec35f83f30371 0x12041eb41b98046 0xa1e01182ee8507 0xa2e277830d0ce1) (w 0x175214bc02306f9 0x8c55f42ad84ea 0xb66011836885a3 0x8c37f829d08e9)))))) (q (q (q (q (q (w 0xbbe13f8654853b 0xeea142c0230509 0x197c0d142f98046 0x8c0c6814685fb) (w 0xbfe011869a828f 0x87210fc023043d 0x8c10d421d8046 0xa8e01182a28437)) (q (w 0xa82152c0230549 0x8c15342a18046 0xc3e0118a6e854f 0x19da188c0230e99) (w 0x8c1d143158046 0xc8601183ae8637 0x2d321a3c0230dd5 0x8c37f434d8046))) (q (q (w 0x6a601181a886ab 0x2a321acc0231b85 0x8c3ce435d8046 0xdae01188de86d3) (w 0x10ea1bbc0230e2d 0x8c28e437d8046 0xe36011871c870f 0x1c7a1c7c0230d39)) (q (w 0x8c35b43938046 0xe8e011869e8733 0x33f21d2c0230cf5 0x8c3fe43af8046) (w 0xeee01187248773 0x14821e0c0231d25 0x8c1f543c38046 0xf3e0118406878b)))) (q (q (q (w 0x1afa1e8c0230a69 0x8c0f943d58046 0xf5e011855483e7 0xc62146c0230519) (w 0x8c1b643198046 0xf66011857286db 0x14f21f5c0230d81 0x8c4b943f78046)) (q (w 0x101e011865a8807 0x155a075c02301d5 0x8c00844118046 0x3e011800e8023) (w 0x15e2106c0230419 0x8c0d0441d8046 0x2d601180b48343 0x1dba09ec0230279))) (q (q (w 0x8c2d5441f8046 0x4c60118130885f 0xb8a0d9c0230365 0x8c3bc42e38046) (w 0x10fe011876a8877 0x1d9a228c0230e9d 0x8c50844538046 0x69e01181a688b3)) (q (w 0x482024c0230091 0x8c03241218046 0x44e011811280cb 0x232114c0230451) (w 0x8c139408d8046 0x5860b0823a8047 0x9ce439871b10c9 0x27f222fc3e705dd))))) (q (q (q (q (w 0x1a410944938236 0x84e489818880d3 0xd4224bc1c70cfd 0x30c2358bb51766) (w 0x156430d81aa8933 0xb1406083eb031e 0x6ae56f854a831f 0x8920a4c16d0291)) (q (w 0x2fac11e422598da 0x24dc243423d8456 0x249400182ab047a 0xb160cf822b000a) (w 0xf620786090079 0xdbe1bd836f0041 0xce41b78d0702ad 0x19942ae803d066e))) (q (q (w 0x67c16283290456 0xdbc01a8cf886df 0xc155823d0302 0x14162866519f6) (w 0x168a1b7c19f124a 0xdee5918a950b6e 0xf41bd8d2506dd 0x199432f822b0aba)) (q (w 0x67c11682c50652 0x8b401e837b04ea 0xc155823d0456 0xca432f86650aba) (w 0x67c4928005058a 0x8ae27c8b96807b 0x16dc2d183790c19 0xd213ac5450dc2)))) (q (q (q (w 0x106c1ab80210292 0x33ec0c0822d04ea 0xf4702865f0cca 0x1400182ab047a) (w 0xb14194819f124a 0x3c433f88728043 0x8427d80e302ae 0x8f4162803d0456)) (q (w 0xc49282ab000a 0x33c0cf822d038e 0xd61c581d48043 0xf617380410525) (w 0x22020ca2b111d 0x167400441d59aae 0x1962116ccef125a 0x31c5864275925a))) (q (q (w 0xd5e05d805c858b 0x39b21b7c4790701 0x1594310437983d2 0x6860d0889486f7) (w 0x19fc0e481cf0049 0x962c786df0526 0xa9a1c0c2eb108d 0x38d4310438b830e)) (q (w 0x289442c43eb994e 0x127e071871a8837 0x128e11786110421 0x222a254ca1d10b1) (w 0x216225fc5811a1a 0x39420b44c5847e 0x131e03586ce81cb 0x104620889c10635))))))) (w 0x5f429681f90c55 0x2e343a285fb0bfa 0xfcc63d17b2 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220453289410566),(7,66499000275189672045895722),(8,2515303550009019421672902249234470),(9,14161666199),(10,87971467509894),(11,139104395567159),(16,1058469619772547207),(17,63228026003509),(18,18136064257743956060880902),(21,7674638261117061898385),(22,1013431426086387873),(23,9335047882586253582369),(24,1139547611097399374),(25,1139547609620979900),(26,13355924648407215857675),(27,1035928528602734689),(28,4649849668905177246855952763819621033412083729),(30,1414163272303001611),(31,114852565094406978030247963),(32,128655343083563),(34,12987016787981905887309),(35,626470204061668936626499461265),(36,767611684168065468537604784168),(40,981886983818363015),(41,8634112174270958403631),(42,933990),(43,12987070844371908952093),(44,4192877687674215211631825992392432482469347382),(45,3383355),(46,12618090917005437296662),(48,258938448241298791826545500775206501218662569782427654),(49,826976288808747867348331462673),(50,63228496027733),(51,113811735527559),(52,240186966941230172021448769553),(53,1751943688910684175),(56,12215058455),(62,1504317179809054790),(63,1053968764427460658),(64,13893034119),(66,6936868841489094409861329377149000),(67,139103322177681),(70,63779392675890),(72,103375628089504463544025158),(73,3793263735438554786575352534868118),(76,14698537135),(77,1540297597712261145),(82,9150684067525970772082),(83,123709823811729),(86,68312389427989571186147442),(87,132506252378321),(89,1040434329803448366),(90,74961665939322517894856736),(91,544757698065646727009408336024),(92,129206509232288),(94,57181517660198),(106,1558308699096301594),(108,123709555318944),(109,132503029792784),(111,4243160996958571937803),(113,138550948626493),(114,557139818541522605079736270993),(115,851282596369686643),(116,9335110970919087186035),(117,436897547668365329),(119,32039633637626512138633243),(122,139102986379445),(124,132503030800430),(128,9335137998013873062076),(130,86321730297995),(133,9150666050926625734753),(134,126457729998987),(135,9334894770645156020338),(136,517946396431958042),(137,347),(143,8634062628076712738963),(144,4612203982416274448410),(149,1414190210337841178),(152,4612203994514123972650),(153,76171477202666982470475864),(154,995415378242396298),(157,34760565182894980355907613),(158,69520835506133846121111594),(159,9003096604679584063579),(160,1040451924674601105),(162,3911169165215450349574),(163,11437526317883374034969),(164,132506252435609),(165,9150670557827942711495),(166,84672664223889),(167,856729468851422489244722987090),(173,842273197621600371),(174,132505044304017),(175,15235211379),(176,1058455326389821578),(184,132506251927705),(186,123709756219537),(188,111234457600773039487164461),(190,222104838832168),(191,9335169526511208628397),(196,424),(199,544998782736457753),(201,59489078611643519304379446552884011050),(202,1008919576429928526),(203,15436726343),(204,1117019163707097185),(205,9335137998014946959561),(208,9298276025714439249980),(209,1117019166458962054),(210,76171514199766512984260811),(211,9298276037814301646908),(212,63779392733266),(213,123709018464416),(214,1612345298024603689),(216,1085491219147350155),(217,4612231017210392829981),(219,129205167055017),(220,5111721879523256576128576716922912),(221,5503500310),(222,70730241071732872912650355),(223,8485984209099603533871),(224,1558357079218675738),(225,581901641641864836435907305643),(229,139103322177693),(233,1135043460572610649),(234,91819959533706),(235,933942),(236,416),(238,132502896615563),(239,1085495068377948360),(243,12282208401),(246,9335169526510873321587),(249,63779392602162),(250,76473561187229983072297136),(252,4237642504136567913723482110011364865160314913),(253,4612194957624229470234),(255,128452353101016640017219596),(257,84122438606986),(258,12618581872588349693977),(259,9298240006267967594703),(260,1139543211977146528),(261,123155772473377),(262,481935193277063238),(263,131955220553809),(264,131951059410991),(265,359),(267,3288653839),(268,1085497266461343889),(269,1360113478899417126),(270,1360113478899417102),(271,1360113478899384334),(272,9335169526511544508568),(273,6774587279018832520536411041497158),(274,76171182131347187582714022),(275,9335115471219240378523),(276,544988887400054809),(277,9335137998014946959541),(278,10738704537),(281,4237642543515028428393852329292736487647207468),(282,4169428074854378496017),(284,136354474885152),(285,129205167055002),(286,460569009612024922586586726546),(288,136354475941920),(291,131953543487662),(292,131953275027600),(293,123709286916303),(297,4612167953620597448730),(301,14698127513),(303,12987588814957059964960),(304,8634058125027579388070),(305,102816485367922),(306,76473192009125538680750227),(307,842271545871089778),(308,1053944579668435079),(309,136349642965014),(310,819754100241612915),(311,1062978718568669323),(312,86321730314385),(313,837769593967050778),(314,720662262310944906),(315,12987070831177367224352),(316,123323420671523352985853984),(317,7140032177226189420717021088981024),(319,353),(320,1121520013012082833),(321,1585333595798110240),(322,53332488683552),(323,413),(324,626472622134709627167687671923),(325,309521584070576445756839034909),(326,65894057930196371574030368),(328,616564265563687257995042103411),(329,1414163272303001626),(331,53332220182560),(333,4949452702198146668784348896100498),(334,846785747436581176239911788595),(335,139103322103961),(336,1396146674501828646),(337,1396146674501828630),(338,1396146674501730326),(339,1396146124410372118),(340,9150688572223633391731),(341,837765749569536138),(342,9335137998015014060238),(343,9150593986733705986141),(345,1085493967926673542),(346,950359589014364275),(354,10268860561),(356,9335169526508390031475),(357,4427475311459307946008),(358,1058466322848080019),(359,132506252337350),(360,563003285842837578),(361,119857236893723),(362,9335169526511208620205),(363,139103321661585),(364,563003285104230429),(365,1035927981263085614),(366,1139539913509036205),(367,12987016787981637378080),(369,63228026224662),(370,7505387856700126030729720984199195),(371,1414163272303001642),(372,940939013525403961419945697309),(373,37783396492986988307603485),(374,1035930730847658123),(375,53332488618016),(376,127005338452103),(377,9335174029561348718773),(380,63228093358106),(382,126458871079046),(383,66528238829624),(387,11585118260682304167978),(391,563016481593032760),(392,563003285842886688),(394,66524144877593),(396,1053962173397491738),(397,420),(400,481935743771099215),(403,1013430327178756256),(404,1499250),(405,463901001343385614),(406,11585118278274758623261),(409,12618090910406958063641),(410,220457719136328),(416,70730646945145091490701512),(417,13208949747138566045766),(419,517970588104065103),(422,563012083009781840),(423,132506923425997),(424,224306882355276),(425,8560329705973458714759),(426,517972787932479526),(427,12618253053189897805903),(428,4612194984014454849553),(430,544988887132012576),(432,594280740356679559741478928480),(433,70730646931628243549544618),(436,544988887400448032),(437,563012083009585200),(438,1117024664419205176),(439,240187873967636276871535149062),(441,8855378505021028368545),(442,15638061257),(443,517972787932512298),(444,1062978719373975691),(445,111829918476949987696984103),(446,26391433527334),(448,47152719195987748139262007),(451,563013731606028348),(452,436897547735752736),(453,1396207697397170198),(454,307045703955184262902547415072),(455,544997684231733304),(456,67797402372312750923445173886997069834),(457,508963937799495697),(460,66527433523256),(465,508960090113040416),(466,544997684231667760),(468,1747449987371507729),(469,986399381686542451),(470,1630361895557537869),(471,1135026959375073312),(472,1080963976328511511),(474,1121528814138679501),(475,1630361895557636173),(476,1080977166776893528),(477,50583642456090),(479,111611974221965),(480,66526963794000),(481,56630755057686),(482,58830449360938),(483,8670811987839701573747),(484,932356185352691847),(485,8634112168221497196715),(487,28723617905),(488,8080367511959618453526),(489,1504246261309063238),(490,76169927396920719559032864),(491,508963388043436046),(492,124825907931286049741266966),(493,128658296430691),(494,1058469621718966407),(501,4126059831970073725397927969633190445918314540),(503,481918149437308975),(507,1396148323769171987),(510,103372308143979643743551510),(512,8892172917275381571719),(513,74961665795205130460020768),(514,8634058125025498710151),(515,563016480385097808),(516,12654984380961251581974),(518,88519075405915),(520,299615947804099218073278840870),(522,1139543211977171104),(523,123709286916241),(524,9335174030111171772494),(525,1053944578527281198),(526,66526963695648),(527,4612231017210728374301),(533,109416420787298211269074986),(535,927794855726546961),(537,114363101438023),(539,120960977617053),(540,120410819158130),(541,563003285842821152),(542,120410684416114),(543,517964540789874717),(544,116562393710707),(545,123155772538913),(546,119860928594035),(551,111230326070596812242288688),(552,517973337956999210),(553,614088989394430290376474165304),(556,11142315338119445266446),(557,9039918026994815860851),(558,1058470171138973835),(559,114905475416096),(560,15101288605),(561,7140032177226632345236223594078240),(562,75263749811297729922900116),(567,126449139400718),(568,188022394601494),(569,188022394503190),(570,188021991850006),(573,481918149437284378),(574,9335137998014544224463),(578,1032518461565267796311451033626),(579,131953543487632),(582,1837521980254421017),(583,9335137998015349252265),(585,14698537099),(587,94012271190042),(588,826973266125254940452681342999),(591,76169189527141825707958298),(593,1062963870932803631),(595,8670987648569691291822),(596,132502560841774),(597,626472622171607629909111996531),(598,1139534415481421978),(599,7626493056676983223126425174900808),(601,136895842115635),(604,1558296054712647754),(605,129205167063086),(606,1558296054712582170),(607,111229440473698957228081255),(609,111230030490288337657126959),(610,132503030603822),(611,23878203610465966420541455),(615,986399379404505203),(617,74962293209728157436477639),(623,3800385095994014294027),(624,129207314800841),(625,9039449585005080543264),(626,123709823721629),(633,37480131907821365445066780),(635,1121528813467689120),(639,139100771729565),(640,9335169526510470668403),(641,32038452888361113923944458),(644,623996741465770981068261556284),(646,1121520016233332893),(652,9298240006267967348906),(653,1135028616763613340),(655,871585959134056323021737304096),(657,8634112177563386011744),(658,12765628834750780792858),(661,134705409581170),(664,8707921659758041849882),(667,1585320401323098144),(668,871584748658467005220858331168),(669,139104664330354),(671,11437499272096421175318),(673,1139534414541709485),(675,1035951069798907993),(684,428),(686,15436898419),(687,1693419988130136120),(689,1121525514932789455),(698,5111736740548413292361075397976198),(709,91277847448039477437923375),(711,432),(713,846820508149536170097108516886),(714,1080987069696835665),(715,1139543212648005808),(717,1540284403572727833),(718,1310867),(719,1058459724167897239),(720,8744698040578771058832),(721,9150670557827942711496),(729,13893214406),(730,1693419987324829752),(736,8670902070828439232627),(740,114363102052491),(741,1085463728202391697),(743,61147003124512628533347499552801423432),(744,1693419988130267224),(750,13651644583316340760626),(752,111230030490288337657135151),(754,12618117938603604172822),(755,1135039612953682121),(756,76473450479735695975235728),(758,13872496542763753201761),(759,1013424829015400495),(761,1585333595798208544),(764,123160000331809),(765,1657386792527921232),(769,1657386792259289136),(770,12282183815),(771,1085497817961980074),(777,103366643630227),(782,1693419988130267192),(783,12766061198457352970266),(788,139103322112157),(789,1711436585126035516),(790,15235178663),(791,10336018567),(795,8195009592078595304595239553302568),(803,1711436585663037500),(804,1139531664151781490),(807,1053962173465280683),(808,13872514559911175585817),(809,4464634536726974890016),(810,1585320401323032608),(811,37783396492986988106031126),(816,1058448728514551943),(819,136354878374003),(826,3579064711052024610838),(828,1139540463198052466),(831,32989308600346),(835,1116992773346967574),(836,8855085730906832756774),(842,70730646931628244690362502),(848,120407060586646),(850,9335169526511208890573),(856,14020088509751536082989),(857,9335151511563212128465),(858,1504317188130594886),(860,931039717331005828323848421448),(865,940939013525403965817992208413),(867,213856219643910),(868,126457730384006),(869,216055242899462),(870,1540287703315791951),(872,222652312666118),(873,224851335921670),(874,224853617901608),(876,9150404784419448447030),(877,4243124977508542398470),(878,2810167),(879,3547451),(882,100615851221127),(883,1058469622188712051),(884,13208337187767436369967),(890,3318049),(891,216057524879400),(892,6899902034917157068915),(893,220455571390504),(894,216059672625224),(897,1013429227063165089),(900,120407261913235),(904,123709890977992),(905,32989308665882),(906,76473708689116178658041971),(908,7707625169460437423097580949741640),(909,517946946456313882),(915,70729060313450380912541810),(916,3547447),(917,986403780672307293),(918,102816082665626),(920,6936818044912748806259),(921,6899902032168378056819),(922,481917599077490714),(923,14020088512500852293692),(925,1103484175300837491),(926,130307833077937),(927,1058472368484507787),(928,3099395317538511470598),(929,940939013525543582905609707579),(931,1585355587641417808),(932,111227595520068409375907920),(933,224306009833544),(936,1117015867520663641),(939,108203325485551235583762470),(940,3481935),(941,3514703),(942,8634112154473709068347),(943,108207494967663784778072111),(944,186372858675272),(945,4243233054552609906714),(948,100615851294873),(950,3514711),(955,1117016414861140025),(957,3514715),(959,1085496717980950733),(965,132503433502889),(981,9335151511563212128460),(994,129208052998283),(996,623996742093032377856596467912),(997,828762948696924295),(998,139104060383445),(999,3383667),(1006,11142315338119512449038),(1010,138548934877277),(1013,102816753819802),(1014,3449191),(1020,36573880323514957748928556),(1023,9298001285247925452954),(1031,1139544860908814445),(1041,1058470170803527819),(1052,1053965468308422745),(1054,1558330689328922698),(1057,9298240006267967332527),(1067,15100756113),(1088,15100780694),(1129,9150593952648576835612),(1132,12322934004627232383050),(1137,9150621011627119288416),(1138,100615649837190),(1139,119857237205085),(1140,3449209),(1144,12987052816778052313120),(1151,13909362977973501091862),(1159,3099395317540793450536),(1161,3481959),(1167,623996742093032377854448730280),(1170,129205167055014),(1173,13960339527),(1174,10738671751),(1177,7708187196958688130282974519984208),(1179,15100723345),(1180,1139534415481405600),(1184,121504357154906),(1185,1139543212648366288),(1186,1013430323420307610),(1187,1139543212648317130),(1192,3514721),(1197,3416379),(1202,10537361542),(1203,1013431426891784399),(1206,139103322218696),(1208,3481903),(1212,120406926311558),(1213,14698111110),(1214,3449175),(1217,3547439),(1220,139103053766856),(1221,1117015865104736310),(1223,3416445),(1224,12550668427),(1225,213310893555784),(1232,14698373270),(1234,12550627462),(1235,12550586507),(1242,2892111),(1250,8301989706252201984112),(1258,13208413754460270542886),(1259,129204361674891),(1264,1135030266030686301),(1265,9298240006266692165771),(1268,1139531116342124698),(1270,14698152089),(1271,127007553347719),(1273,3449203),(1275,1053962173465280650),(1277,8634062630277010899082),(1279,8486484158686758821927),(1280,120960977551494),(1281,14698152093),(1283,8633918497494601515146),(1285,1918659564040838266886),(1290,138546586230899),(1293,12282159242),(1296,114363102060679),(1297,13651153631026661179442),(1302,120960977617083),(1304,132505379938511),(1305,1058466322915647686),(1307,1261591),(1308,13208332681418425950255),(1311,129207784136843),(1313,129207314800838),(1314,72846488503903778604712080),(1318,1139543212648317098),(1320,114363102224523),(1324,1139544862318485724),(1327,2040035),(1329,1859767),(1332,1053962723153674387),(1334,139100906021032),(1337,3481963),(1340,15906234541),(1341,12685009069),(1343,11745444009),(1345,1053944579131490459),(1347,896306371543924372040243961903),(1349,3416427),(1354,132505044328583),(1357,84122774093958),(1358,10268893322),(1359,13355960682153647882282),(1361,1085497268072218825),(1363,842273747041992855),(1364,1612416766616289350),(1368,1085491220020134095),(1370,114852565094406981922807837),(1371,1058466323049865370),(1372,129205167022126),(1377,1058469622188712090),(1387,11409866798),(1388,851282596235452572),(1390,136904298930380),(1398,8634067138824709456076),(1401,13356005721448725102666),(1406,9298244509318241820880),(1409,1540350927046377494),(1412,1139539913509396685),(1413,1139539913509298381),(1414,10268885137),(1416,8670987639222433071242),(1420,9298240006267967471818),(1425,132506252337354),(1430,76473450479738993235148974),(1444,76171182126839191989092411),(1445,13355974791),(1448,10738679831),(1449,981886983818403975),(1451,120960976576539),(1466,129207784521837),(1468,1540284404378034201),(1469,11437499272096421175334),(1475,1058466873409667279),(1476,12282232967),(1477,1310743),(1479,76473745650166570851860680),(1480,9335174027361318961352),(1483,1139543212648267957),(1489,76473450484245341574242449),(1491,114852565094406983399596124),(1492,132506990485703),(1497,1504253408134668358),(1499,1139540462124204220),(1501,1139544862318362829),(1502,100065894137995),(1503,98416626581638),(1505,76473192009122789901680778),(1507,132506990739537),(1523,1585335794821406800),(1526,1139539913106481325),(1527,1139547609687875765),(1530,9335137998015416770772),(1531,12618117945200270843926),(1532,132502963167313),(1533,10738647067),(1536,130306826453197),(1541,10537353361),(1546,1121523865061097589),(1550,1040445877025063113),(1551,1008927827197239452),(1556,1139543212648243404),(1561,127007486197895),(1562,11437733490063571353655),(1564,123709823844505),(1568,114363102470279),(1569,1540294300586934294),(1571,1540294300586934342),(1579,1139547610023592096),(1587,1121520016837714127),(1588,1008891537675518010),(1589,534854175943384603354314457224),(1597,1085495067438088337),(1599,120410617757883),(1600,102816485294234),(1609,14698094739),(1610,1035927981598785670),(1611,136351656902713),(1612,109413152407687),(1614,15101026461),(1617,8670987648019868237962),(1619,11437526291494759424041),(1621,1139531116342476954),(1623,842269349062525062),(1626,1135011021960085660),(1627,98416425255046),(1631,120410416431258),(1632,14698152075),(1634,13651113095329869160503),(1635,129204025663563),(1636,1612416766616289318),(1638,233104854622267),(1640,1261601),(1643,14698569875),(1646,100065759912075),(1649,120410617364555),(1650,1013428677307007133),(1652,1139547610023583904),(1653,128108541304966),(1655,10738704523),(1657,1121528814205796553),(1661,132502896558225),(1679,1892466),(1680,1053944578527420462),(1681,12550611091),(1682,15100747926),(1685,1139543212648112304),(1690,14698152070),(1704,12550668445),(1706,71032730812578761746538634),(1708,7651057735),(1709,1058470170803527855),(1712,13577348635934797389872),(1714,96768768532615),(1718,12987016787981905813536),(1719,106390084321065885076029457),(1722,1085491220020134100),(1723,1139544862318485692),(1730,13355929156955920621615),(1732,129207314809039),(1733,123708951314577),(1740,842273747645841542),(1743,136354475475033),(1744,1080981022584717456),(1745,927825092632322126),(1746,16643792985),(1747,12281716825),(1748,129204428857483),(1749,1085491218744606873),(1750,1053962173465305226),(1751,12282183827),(1752,8855473083357954695207),(1754,6936818041062713122950),(1757,10268844167),(1758,12322888965331215573009),(1764,129207314800794),(1765,9298086833846011830353),(1769,12282290330),(1770,13651108582384392953911),(1771,981899631557959818),(1772,123709555286161),(1773,100616052646035),(1775,8634112174271025463430),(1776,76473450479738993033724076),(1779,96768768565387),(1781,1013424278857842825),(1782,15089702393262884872232),(1783,76473708761182573486997692),(1785,1842038771873669164),(1791,1058466873409659027),(1792,100617126535303),(1794,1085496717913841871),(1798,123709756661965),(1804,1013430876934668495),(1806,921139219441970303187357696050),(1808,1121528813467697312),(1812,13872496542763753201720),(1813,11812552750),(1814,891425031574052344718489354278),(1816,117581244339748101895807014),(1820,1139543212648169648),(1821,132506252443793),(1826,129206173704365),(1828,1085497268072161425),(1830,2039922),(1833,1666395641519759410),(1834,32039633624114613744893979),(1836,11812519982),(1838,13208332681419029930031),(1841,1116971878935371792),(1843,94909975052706117683920943),(1844,100617059377297),(1847,113259361722383),(1853,1824007880823758854),(1856,98967926169768),(1859,9298275989428407902297),(1869,8670951612624504545455),(1871,10201538649)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568064 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfec1e0868d0bf5 0xb0c15f85d103f2 0xe644c787c10fce 0x7e624081d9050e) (w 0x194a091c0c70245 0x2fe41cc44d18c66 0x76c42c44d7852e 0x1006200885883b7)) (q (w 0x216226cc3450a8d 0x153c55444fd8e5a 0x6de0db88588a17 0x63472e84b3054d) (w 0x21a41a3886c8967 0x1024621451390ce 0x8ee11d88588813 0x21228ac1870549))) (q (q (w 0xa5c3b68c4706be 0x242042c559050a 0x2ecc27483ed0ec2 0xa1414b897d0eb2) (w 0x164a048c31b0312 0x3044be84e985c6 0x2162289c5130636 0x1b4438245179ab6)) (q (w 0x148624083108a3b 0xe3214bc3fb052d 0x14ec518438d8902 0x7e62c081f887f7) (w 0x2e8c15481810489 0x174c16485971aee 0xaa604d882e8303 0xb261f484ed0ca9)))) (q (q (q (w 0xcf40fa84551955 0x7d628085971a56 0x30721f4c989172d 0x1cda22ac71112ce) (w 0x13ec27c894101c6 0x12c629484b109aa 0x9e2293c2d71029 0x122c13c435186a2)) (q (w 0x9e616488f10e96 0x16602c83670ba1 0x5060a0844709e5 0x105422d86b31271) (w 0x12442e7441589f2 0x2162223c7c10916 0x124438c426184c2 0x136c21d83110916))) (q (q (w 0x16ba22dc2870fea 0x11a245c1cd0b8e 0x5fc191404782e6 0x66c1158def15b2) (w 0xa1c3c185f282e7 0x66e12c86d282ff 0x8ae2e984d31285 0xc8e156850b1285)) (q (w 0x2302134c26910b1 0xb7e24085e505be 0xa0c26a83e7170d 0x380442c44d38be6) (w 0x179c3e48b2289e7 0x8fc10c450b881e 0xe6c23e83e08433 0x10a431880a4847f))))) (q (q (q (q (w 0xe8c2238368814b 0x331c3154369850e 0x1ad42644447897a 0x21dc21d888488fb) (w 0x37841008596897b 0x2912100cb2d149a 0x1a9a264c5d31612 0x18c421487ab1802)) (q (w 0x223a296c6210c4a 0x10a4229452f8fba 0x14ce214872a88a7 0x14d61f28c991929) (w 0xa5a29ec37f06ed 0x17443a42978922 0x1b8a248c87b10ee 0x3752037c06f0d96))) (q (q (w 0x2a0a0a2c0c5028a 0x7560a9859d03aa 0x28e21d4ce310751 0x18c440740118022) (w 0x12d425b81f30b62 0x7ce0ec8a8b09aa 0x7442c580790655 0x12d6319845a80f3)) (q (w 0x54c1b1804b03a9 0xc2c03981fe8097 0x22039c2330fba 0x88a0ffc59d0e7e) (w 0x11e41f88d6d068a 0x12041d1422388fe 0x314061836e8467 0x12441f6831105a2)))) (q (q (q (w 0x1db443a84bd110a 0x133a1b7c4310ab2 0xe86003811b0742 0x232145c4810515) (w 0x36121f6c2570c66 0x131c22c40118022 0x4ec182830901e6 0x260c12b83ef0ec6)) (q (w 0x2c341d840f38b1e 0xb7c1d185950176 0x25443b68481083a 0xc4404842df8ab2) (w 0xf8427084268123 0x6e40ca43058736 0x338c1e241b987aa 0xc6c4f986250852))) (q (q (w 0x234c07588488613 0xb62075c829101a 0x204c422887507e6 0x13bc29c42d9910a) (w 0x3ae1ea80eb1d0e 0x18721d8c5670731 0x95c3198b7b06f6 0xf16244818e86f7)) (q (w 0xbe2031c0631049 0xa463543d5890a 0x7a442c40298192 0x67e0cf885883d3) (w 0x9120f7c21503dd 0x79442c4245842a 0x92610a824883cb 0x2162213c2150e91)))))) (q (q (q (q (q (w 0x29ec42c445994f2 0x12464eb8858890b 0x216225eca7f10b1 0x85458844c7992a) (w 0x13be37c885889c3 0x216229cc2151785 0xaac42c42d585aa 0x152e6aa88588557)) (q (w 0x21622aac92510b1 0x1f2c42c45579b6a 0x15ae6b288588acb 0x21621e4c3c910b1) (w 0x85425345739cd2 0x15de4f18858894f 0x2162100c2150401 0x36a442c45798f16))) (q (q (w 0x15f610a8a068af7 0x21622c4c2150e4d 0x8541e545939d36 0x16666f388588797) (w 0x9920eec1dd10b1 0xb7442c4265842a 0x117622e885885bb 0x91a08fc215023d)) (q (w 0xbc442c4247842a 0x16762cf885885e3 0x216204cc09910b1 0x2e442c41c38386) (w 0x5860b088588173 0x21622cfc2150bd1 0x854255426f84de 0xd8e1b188588957)))) (q (q (q (w 0x21622d2c5cb10b1 0xbb442c45ab99f6 0x16be421885885db 0x21622e3c66110b1) (w 0x8541b045cb8c0e 0x43e087885886c3 0x21622e6ccaf10b1 0x56c42c45cf8e7e)) (q (w 0x8f611e885882b7 0x21621bcc37910b1 0x89442c40218042 0x123e2478858844b) (w 0x21620c0c2150301 0x7fc42c41d583aa 0x85629a885883ff 0x2162025c04b10b1))) (q (q (w 0x1dc10f42198432 0x64675407780f6 0x3246cf421f8116 0x2ec04f80090786) (w 0x27e0ac815302aa 0x12e025849303a9 0x4a609781290e25 0xfac0e4830b05cd)) (q (w 0x1ca436f89f3057e 0x95c2c7831b061e 0x1cd409383ee825f 0xfae14a8666824f) (w 0x2229ac1650459 0x5641c645d58e12 0x86a2ecc88d0172 0x10444c181c90462))))) (q (q (q (q (w 0x86e0c685810b1e 0x225444588910bb2 0xfac34585a7111a 0xda4443441190e6) (w 0x22344458891041e 0xda6208868b0b4e 0x223404fc09f110d 0x173c20883690bb3)) (q (w 0x22421b4c895052a 0xda4439888d0436 0xda644a85a707d6 0xe2115c22b07c5) (w 0x1e1409f884705a6 0x222c44488150506 0x296428885a710e6 0x102c5db853b0606))) (q (q (w 0x86411583e71462 0xda42e983cd047e 0x36c71c421987d6 0x12041c483e707e6) (w 0x864439888b110e 0x56405c40db86d2 0x8642e785d88433 0x36e44a829501b6)) (q (w 0x28c41e0853b027d 0x2f42bf894307ce 0x2f6446823f1112 0x2f444382131cb9) (w 0x223444a888b031a 0x36c100854f07d6 0xf9c1e040bd86d2 0x15fc52c894309aa)))) (q (q (q (w 0x120417f83990c62 0x4fe24083ae81b7 0xf9c21d42138132 0xcfc52183e31112) (w 0x244c109818d0ada 0x224444b8ccd0b02 0x2f4439888d1116 0x222c16f888686d3)) (q (w 0x225a16fc369052a 0x2234445889103f2 0x225416f80bd03f3 0x120426983ae85bf) (w 0x2f444582870f06 0x325c54e86a086d3 0x12d41bd88471112 0xb7c2f585a7083e))) (q (q (w 0xa1c3f3888b111a 0xc6c4f9858f0e52 0x173c43980bd112e 0x12040484389852a) (w 0x222c1c48091832e 0xda444380bd112e 0xcac2c38dec8713 0x1b4c1a4800d0ada)) (q (w 0xa84152808f04a2 0xc6c3f6858f0e52 0x1b4a006c4df031a 0xcac173806d04aa) (w 0x346f981c90616 0x1b7c13c838909be 0x221c143858f0f06 0x2234445889706d2))))))) (q (q (q (q (q (q (w 0x27a006c0bd10e6 0x56414a85cf0172 0xfe40b1406d911a 0x1fe437b89330de2) (w 0xc2c186868f0d22 0x2ec0628bfb004a 0xa942c3863d0c7e 0x12040ac839905fe)) (q (w 0xa1c3fa8783031a 0x962c78729028e 0x372420981090415 0x24ac2b6408f9b12) (w 0x101c1c383e70cde 0x1fb40c6808f1112 0x1742047c88d0636 0x2f9c27686910ff2))) (q (q (w 0x1bc40b180770782 0x1204185830d0dee 0x260c14387e70f06 0x72417340778b1e) (w 0x137c06282991416 0x1dc04788870786 0xfdc01282c3057e 0x163c39486df028e)) (q (w 0x223444b806d031a 0x120416f80bd10e6 0x3644a888b001a 0x3a7a036c40f0455) (w 0x3ec298408f853e 0x250427c81350606 0x17ec2e186a70d52 0x2054047888707ea)))) (q (q (q (w 0x18c40e58087108e 0x14a41c78e2908ee 0xa1c3f387c10d16 0x31c692408f8b02) (w 0x24b405ec009013f 0x22440478c970eee 0x3414a85cf111a 0x5c4110408f90e6)) (q (w 0x2bc19140fb8396 0x221c1f58d590cf2 0x223407d817300da 0xc6c3f6808f0ba6) (w 0x16dc1f2408f801a 0x92c00e82db0f9a 0x7fc0e586291102 0x11ac15240af82d2))) (q (q (w 0x27542c787290732 0xc6c3f68581031a 0xb5c34488868443 0x16041108c97053e) (w 0xa544468891031a 0x6346648bf48457 0x153c2ae888d0cf2 0x1fb411585d30402)) (q (w 0x23e047800d0636 0x8ae4968a9b04e9 0xe2128c1691d3e 0x22241698815081a) (w 0xf3405c809902de 0x111a01cc8470b4e 0x222416984e7092e 0x15643bd82870fea))))) (q (q (q (q (w 0x5b44f64255908e 0x38c12a8e9f04eb 0x225c439838f04a2 0xb6e071825484a3) (w 0x325c3bb82750456 0x21cc446889704a2 0x224414a85cf001a 0x65c1544251811e)) (q (w 0xaa60b481710172 0x356404d8149105d 0xb7e2ac876d04aa 0xb0c15f81f70a05) (w 0xdec01e82e70c8e 0x221c16f82570c66 0x225c15480e30072 0x7642d38873111a))) (q (q (w 0x1ca414387f50fce 0x15643b6858f0dbe 0x34128831b13e6 0x11b41534039811e) (w 0x163c39482571446 0xc6c3f689d513e6 0x86e44b818d0436 0x23c2d38873111a)) (q (w 0x5c403842ff8072 0x9540a480708617 0xa54152830b01c6 0x225c439858f0e52) (w 0x5c40a482da861b 0x225c0c6830d192e 0x3414a8873111a 0xe417f889105b7)))) (q (q (q (w 0x103c0d54039811e 0xbfe2b3809a8357 0x211c16f803f0e35 0x1fd43b682a901c6) (w 0x225c44382870ab2 0x9440ac81ab10e6 0x360068039011e 0x21cc446821b1121)) (q (w 0xe6006808f0b4e 0xe4006808f05b5 0x14d4417400d912a 0x10c41698b790073) (w 0x26444483d5007f 0x88c25b83d4811f 0x221c1d18d6d11b2 0x22344458891011e))) (q (q (w 0xa1c3c181d910e6 0x23e2ac876d0eb6 0x23a0d5c1650455 0x23e0068e4d0b4e) (w 0x31c0d58b0d0415 0x86e0ac892d0012 0x20bc2218a030409 0x173c2ac876d0436)) (q (w 0x56414a800d1c9a 0x1f6c321408f811e 0x113413e80c50d8e 0xa9c1fb80ff0972) (w 0xf542188cc50542 0x22344448257031a 0x1ca40ec868b10e6 0x27cc2ac877b0b1e)))))) (q (q (q (q (q (w 0x1f14270837f0636 0x34334855d094e 0x340478e4d0437 0x35b424c82a684a3) (w 0x83c12b818d0746 0x22344458891110e 0x1ca4143878310e6 0x39342ac875b0b1e)) (q (w 0x946006808f04a2 0x95c0c68b8b054d 0x163c3948873111a 0x9440ac808f0543) (w 0x946726800c811f 0x23e006808f1c99 0x26416983d51111 0x76414a8873015e))) (q (q (w 0x10fc42340af811e 0x72c154c4d51282 0x14fc03884a51872 0xb6e294868b052a) (w 0x129461c81ab0551 0x11f42a242a98a52 0x22244a084770852 0x1c419983c30376)) (q (w 0xb6c2e782a9105e 0x21cc4468887032e 0x23c294868b052a 0x1db43ad858f0e52) (w 0x3934057800d0ab2 0x149c03840af801a 0x221c0c682a7046a 0x1ca414a888d1122)))) (q (q (q (w 0x86c43982570b1e 0x3472680af011e 0x211c0b38814811f 0x2e444486c31ade) (w 0x81c4458891112e 0x1fd43c1855d011e 0x1dec2c786df050e 0x88a057c8730ab2)) (q (w 0x221c10783a30876 0x222c10dc891112e 0x1d6c1438783111a 0x23c2d380af0ab2) (w 0x3b40138008815f 0x59c0828271105e 0x205415d80bb01ae 0x35bc5bd82a7108e))) (q (q (w 0x22240c686c308ee 0x22344488897075e 0x157404784a704ae 0xa1c3fa878310e6) (w 0x1dec2c786df0e52 0x86c44640ed8ab2 0x15643ad82870f06 0x169c057888b01da)) (q (w 0x27b409140af811e 0x20bc0aa81530456 0x65c1e7876d0b36 0x222c44888970172) (w 0x56414a85cf011e 0x2fec09040ed815e 0x2ec2ae84a71112 0x95c446818d054e))))) (q (q (q (q (w 0x4162c7872910e6 0x3b405781590541 0x22240b48742815f 0x225c43982070172) (w 0x38c0b4894481db 0x71c08882e701e2 0x1c41538187044a 0x1ca4439825704ea)) (q (w 0x2bc2ae858f0dbe 0x8aa091c295011e 0x174423807102d2 0x221c09188890d86) (w 0x157414a85cf01da 0x1dec3b68873015e 0x225c4468891079e 0x1b7c14387f5011e))) (q (q (w 0x319c28640ed8b1e 0x211c091c16919ca 0x129c44b8889065a 0x2054072854c8437) (w 0x8d42528c3902da 0x2ec10d888700e2 0x6345bd82a70576 0x21cc12b888d1122)) (q (w 0x2bc2ae808f052a 0x3b42c786df0e52 0x160c487408f801a 0x83c21d8888815f) (w 0x95444b40e5912e 0x23e047825081db 0x10ec090847f01dd 0x225c1d782d10c72)))) (q (q (q (w 0xd3c20c8431198a 0x26444483cd0b4e 0x20bc0b2810481df 0xa9c36180d7108e) (w 0x225c1d7888916f6 0x3bc10084a7031a 0x21cc446888b04ae 0x1ca414387f5011e)) (q (w 0x15643bd858f0dbe 0x1574006831b13e6 0xf34585841881af 0x37e0e780de81df) (w 0x305206bc0d704a1 0xf2210dc6470b96 0x362415985bb0c12 0x56408242238736))) (q (q (w 0x8642ae80ef112e 0x3934006808f01ae 0x288402840d7801a 0x48c1f1851b06b6) (w 0x2ac420c840f1c0a 0x341e6834f15ba 0x35da028c08f01ae 0x3e474083030c9a)) (q (w 0x2e440e38d2b05ce 0x35e3bf85d3149a 0x140c2de81f70435 0x169c01e82e7038e) (w 0xdfc03e8cf2820b 0x1dfc2e989471722 0x1a8458682d880fb 0x166c416807d153a)))))))) (q (q (q (q (q (q (q (w 0xd142ac875b0eda 0x14443c887b10ea 0x23c00685cf0aba 0x10bc40a407d852a) (w 0x2a743508b0d0fca 0x222c0cb859b105e 0x8660b585a483ef 0x1b7c3b680d703ed)) (q (w 0x173c2ae858f0ab2 0x3403e8257052a 0x21da03ec051011e 0x1f4156887906de) (w 0x7de028808f0aba 0x13140aa856b12c9 0x211c40a81671816 0x225c26d86c3085e))) (q (q (w 0xa1c3fa888b1112 0x15643bd858f0dbe 0x14403e82ad03ee 0x82a03ec08f0aba) (w 0x166c41782190456 0x1db40ac888b032e 0xa542e7807d0ab2 0x347268051011e)) (q (w 0x314369835080fb 0x137c15382c907ee 0x221c44b8257031a 0x1e0c439888d1116) (w 0x1442c78729050e 0x1f4047855d0402 0xcc4196839083ef 0x1bcc2c88163065e)))) (q (q (q (w 0x31436980010f52 0x2dec15383f7036a 0x137c6de86e90b36 0x225c0cb8257031a) (w 0x21cc446888b110e 0x1d6c2c786df0e52 0xc6c3f685590eda 0x169c2ae820103ee)) (q (w 0x1f404785eb0cd2 0x34726800d00a2 0x1f606b82ac8003 0xaec16082bd0209) (w 0x20bc03880e30a7e 0x1b9c56e816d02d2 0xa1c3fa800109ee 0x1f444b82950e52))) (q (q (w 0x21cc12b858f0dbe 0x3404780510aba 0x174185884681af 0x225c06b88890d86) (w 0x1b7c3b6877b00fa 0xa1c2c785590fea 0x21cc446888704ae 0x144047800d052a)) (q (w 0x3b2028c55d0002 0x1c4185814901c6 0xa54446818d054e 0x157404782010002) (w 0x21cc12b858f0e52 0x60068e4d00a2 0x30cc00481171b91 0x212006c4930736))))) (q (q (q (q (w 0x225444588890902 0xf34000856100a3 0x211a006c001001a 0x8cc443407d8072) (w 0x23e44a888b1122 0x2ec692400d801a 0x61c24880bc81af 0x5b449680d7054e)) (q (w 0x163c18a8729105e 0x20fa05ec89504ae 0x2f443940d78182 0x8b442340ed801a) (w 0xc541e0882f0252 0x225444580b9041e 0x170424840b982b2 0x2e2026c04d03d2))) (q (q (w 0x2e6076887304ae 0x2e2076c0e90395 0x30e205cc873017a 0xbe07482d7005e) (w 0x35da05ec92d12c9 0x2e5c18f84d509c6 0x41600b848f030a 0xe8429f81ab00e1)) (q (w 0x136c3f788890e52 0x18cc24086530abe 0x41614a8105112e 0xa540828535192d) (w 0x14740244105912a 0x16d418181af007a 0x35dc06280c316f6 0xf6439486df11d2)))) (q (q (q (w 0x1e3c3c187870c62 0x120426a85370ca6 0x5c2478185172e 0x1342024c2570ac2) (w 0x12602488970fca 0x2426080c70155 0x71c31783a10b7e 0xa4c17380f105a6)) (q (w 0x2ae18180e7051e 0x29344a18ba90385 0x153c2bf8989128e 0x394c31085d11112) (w 0x2ac6bb85970c62 0x1e1c36f87cf11d2 0x135429b878f0f06 0x123c0c28b970902))) (q (q (w 0x414a80170ba6 0xa2c44b40ab84ae 0x211c0248c970156 0xa5444a888b020a) (w 0x12643980b90002 0x14d4055c0710d0d 0x86422140e7852a 0x21cc12b80e70416)) (q (w 0x2222024c0b90092 0xc2c44b882f0cae 0x5c42308c97112a 0x2502073c29501f6) (w 0x6142448b970812 0x1a2c14a882f00e2 0x8240b68777002e 0xa540f6848f1852)))))) (q (q (q (q (q (w 0x23fc32840fb8a52 0x52464b882f00e2 0x211c44b82eb1112 0x407d8105852a) (w 0x2e4024887301ce 0x13ec21b4049912a 0xfb451188890852 0xc5441780ed112e)) (q (w 0x27cc44a800d04ae 0x222205cc8730636 0x288c0fd84d516ae 0x222426a843e81cf) (w 0x3ee07487150a92 0x225c1c080e70365 0xc54417816d01f6 0xc6c4f980b9108e))) (q (q (w 0x21cc12b88951122 0x2d44238400d801a 0x42428284cd0852 0x30c06f81448173) (w 0x362206fc8891606 0x4a41e083b907ce 0x39e4458481108e 0x225c0a2c633025d)) (q (w 0x120406f80e70172 0x1db412b85a71116 0x56418d89f30ab2 0xbe076802e8173) (w 0x1e4c0e7818b0da1 0x154c258800f054e 0x1884444843508d2 0x18cc1f68a23025e)))) (q (q (q (w 0x20bc05c802f112e 0xc543fa872913e6 0x95c02d858f0636 0x15842d38873112a) (w 0x3600680010092 0x225a007c39b099d 0x222442383ed01f6 0x20bc0b6814902e2)) (q (w 0x95c44a800d062a 0x62c153402f90e6 0x329c31b40b9818a 0x72405c86d1112a) (w 0x35dc18182e7007a 0x189431084350c62 0xc6c39486df13e6 0x95c2b085a70b1e))) (q (q (w 0x21cc02482010a9e 0x512006c001001a 0x169c44588970902 0x1584439800d112a) (w 0x3601780490002 0x347a017c16b19b9 0x55a006c001001a 0x3944454049822e)) (q (w 0x222401f812081bf 0x3201fc88b112e 0x1772000c0010cba 0x4006c31b13e6) (w 0x55c00e869481cb 0x71c327811101e2 0xa5404c80e786c6 0x135429640ed8002))))) (q (q (q (q (w 0x222c10783db05de 0x412b831b13e6 0x4006887301da 0x127a076c87304ae) (w 0xe2a07dc0f10212 0x124c0ab841b0176 0xdfc29941118002 0xf6c5798d6d0c4a)) (q (w 0x225c4488887111e 0x27cc14387831116 0x4440ec8a8b0636 0x42c7872901f6) (w 0x446076887304ae 0x21cc000829501cd 0x3b408880df0222 0x280c101844281cf))) (q (q (w 0x5646608a690bf2 0x3b412b800c81db 0x39c0ac88730096 0x14b2006c001052a) (w 0xc6c4f984f907b6 0x21cc12b800d0002 0xd3411b80ae81cf 0x18e41fa83590706)) (q (w 0x20542458af30c76 0x221c44783db0eba 0x2a2c44688971122 0x26407d885703b2) (w 0x414a887301ce 0x21cc12b80e5001a 0x6bc0c88a0a801b 0x18ec1aa8569086a)))) (q (q (q (w 0x65c24580350c4a 0x221c44783db0eba 0x1fb414a888d112e 0x27cc12b81d91516) (w 0x17c46c240af8636 0x223c1ed875f0b16 0x21cc14a888d1122 0xc6c3f6858f1306)) (q (w 0x3400081d91516 0xf3404c8050801b 0x2aa072c08f0ac2 0xb4c18c40ab853e) (w 0x14d40b6871501cf 0x3940558315105e 0x95c0068295112a 0x3432e800110e6))) (q (q (w 0x26420a80ec81cb 0x211c094843f1112 0x225418a882f0a6a 0x56443982570002) (w 0x39600680e50cba 0x69c18a803901c5 0x19740728001112a 0x54c07d803e8073)) (q (w 0x15643b6815910e6 0x21cc12b8038807f 0x5040284039801a 0x97c04283b3025a) (w 0xf34240817f06ba 0xa5c14387830ac2 0x23c448888b112a 0x223c1f78763001a))))))) (q (q (q (q (q (q (w 0xe443982570002 0x216345800d0cba 0x50c0a880dd016d 0x5a40238da109ca) (w 0x211c314850f0396 0x2ac653888701e6 0x163c3948295112a 0xfbc181876301e2)) (q (w 0x1974023c257111e 0x401c800d010a 0x11044f4408590e6 0xffc2f040338066) (w 0x2ae6058891102a 0x399c14387c11116 0x95c078858f0dbe 0x223c3b18085112e))) (q (q (w 0x2de01c800110e6 0x12dc21484cb1111 0x3c45d38a2309aa 0x130c44340dd86fe) (w 0x2254072c1230502 0x16c405b816901ba 0x399c0e887630b8a 0x1f04448888f112e)) (q (w 0x163c36f82870fea 0x764545831b13e6 0x21cc12b80010072 0x2c42204085810a) (w 0x14144f4814308ae 0x18d41af89928163 0x311c1e080450d8e 0x3fc0f980fd198a)))) (q (q (q (w 0xc5441780b11112 0x1db414387830902 0x95c18d89f30ab2 0x5e4189404581e2) (w 0x39ec01187390f4e 0xcc04e81428047 0x8c444850513d2 0xc0c078868b112a)) (q (w 0x11c4454023908e 0x211c0118669008a 0xfbc09380b90606 0x223c12b81d10ec6) (w 0x342b088731122 0x163c39482870f82 0x2140ac80010072 0xa1c3e080aa801b))) (q (q (w 0x8c072888a8047 0x3c42d880dd112a 0x7443b185c51cce 0x2244447889704ae) (w 0xa1c3fa87c110e6 0xc6c4f9858f0dbe 0x401c81d91516 0x36006808502b2)) (q (w 0x145469040239c9a 0xe3444a40338176 0x34345888d1116 0x2ec2f240399122) (w 0x22540258155110e 0x414a888d1116 0x15643b6804582b2 0x112423840398072))))) (q (q (q (q (w 0x1f8c39a86410532 0xd2c5058df30076 0xfdc16182bf0462 0x162c195848113aa) (w 0x22540c682210bda 0x1f9c345888d1116 0x163c3948983050e 0xc6c3f685590eda)) (q (w 0x21cc01c800d03a2 0x347c4488001111e 0x225201cc023001a 0x23c01c888b0426) (w 0x16c41bf8192808f 0x16042e2834d097e 0x1f044468897112a 0xc6c3f6858f1306))) (q (q (w 0x74444881d91516 0x401c8287111e 0x3468f804710e6 0x5540198152808f) (w 0x2252019c1590002 0x347c023803903f2 0xe60068e4d001a 0x65c1a185a907a5)) (q (w 0x221c40a83f50bf6 0x22342c0829f05ae 0x11e44a88911a3e 0x20bc64b8489071d) (w 0x347c4468047010b 0x223c4488295112a 0xa1c3e08039001a 0xc6c3f685590eb6)))) (q (q (q (w 0x27601180478002 0x2ae6608a690011 0x14d4496804b1692 0x21cc000829502da) (w 0x224444680850072 0x2aa025c295112a 0x211c17488890132 0x223c0b68535125a)) (q (w 0x3468f804a810b 0xba4423404b813a 0x27604c81231112 0x752025c0230095) (w 0x1ca055c16919de 0x84440a85e11ac2 0x9aa039c5c503a2 0x22240ba80711ab2))) (q (q (w 0x1cc6c58887150e 0x225c2e285b106fe 0x62401c800d112a 0x163c4c187f50f82) (w 0x74444881d91516 0x40238287111e 0x8c0258873052a 0x396464b8c34801b)) (q (w 0x21cc14a84c50432 0x34840ab4023801a 0x221c1f982828073 0x12e473817e808f) (w 0x1e0c44a80470132 0x8c40a887300b6 0xe2011c58f0e52 0x2dec01cc0bb030e)))))) (q (q (q (q (q (w 0x8c29a8c970d0e 0x414a858f0e52 0x2c0a011c87304ae 0x6c69a82a70dba) (w 0x120405d8d21030e 0x8c0ac815502a6 0x2254439800104ae 0x264443401b9116)) (q (w 0x14d440a88e707e6 0xbfc15240238432 0x325c41780710732 0x11411c82850046) (w 0x163c2ac87290eda 0x6c68f888d0902 0x3444a82951116 0x5c414f80e68037))) (q (q (w 0xc5444a40238292 0x6c011882f04ae 0x8e000800d10e6 0x8246d5849d1389) (w 0x11e34585eb02da 0xa9424483b10135 0x11c64b882f00e2 0x163c2ac87290eda)) (q (w 0x6c0118d1f111a 0x6e44a800d052a 0x222442381650161 0x22540bf81f3025a) (w 0xc0c3b180f103a2 0x6c439825707de 0x1d2a011c001111e 0xf04369835f070a)))) (q (q (q (w 0x3fc62384b90c6a 0x10c466281f301fa 0x2e442380b11112 0x8c0ac81270902) (w 0x1dec3b681d1112a 0x27cc2c787290ab2 0xc0c3b180f10636 0x6c439825707de)) (q (w 0x20ba011c001111e 0x21cc12b8023062a 0xac40a4023912a 0xf9c2c58079045e) (w 0x1354324818500aa 0x5c0b2841d0be6 0x15644a8889510e6 0x223c00d858f1306))) (q (q (w 0x222c0118001001a 0x9c1df8a008057 0x20540b5808b0112 0xf9c2c58079045e) (w 0x2421e84cc804f 0x1564f7849312f6 0x163435c817b0c81 0x1bf425787df0f46)) (q (w 0x15444388f1066a 0x239c2758027111a 0x17cc1f383b309aa 0xac4238481083a) (w 0x21cc00b868b0bd6 0x1f9c2ac8951112a 0x6c2c78983050e 0x8c000800d111e))))) (q (q (q (q (w 0x87c1f140179116 0x221c013cc7b0826 0x20540b186ef00d6 0xcac1fb822f00ea) (w 0x744446818d0b16 0x260c0928d1f02b2 0x114a015c58f0e52 0x221c1e186cd0532)) (q (w 0x22342c5822f004e 0x347c127888f112a 0xac1058847024e 0x34c00b81590902) (w 0x15643b68873112a 0x223c00d858f1306 0x222c0118001001a 0x9e0a3888c802f))) (q (q (w 0x347c015c58f0e52 0x222c0118017105e 0x211a00bc01b112a 0x14fc5bd830b0276) (w 0x8e2c78729052a 0x163c39480271129 0x6c00b8047105e 0x325c0118d1f001a)) (q (w 0x223c00d8017008e 0x34000829510e6 0x6e10c820a802f 0x9e5bd80390a7d) (w 0xe6000858f0e52 0xf6c0e8818d0021 0x2a2c3f6888f111a 0x9a008c31b03b2)))) (q (q (q (w 0xe443940278002 0x21cc34580010022 0x11440fe82e68073 0x6b43ef86fb039a) (w 0x22341ed827d1c3a 0x163c36f888f00fe 0xe418d89f30fda 0x1a2c000887304ae)) (q (w 0x5c72680170cd2 0x2eea00bc0170cba 0x1fa01cc33703be 0x95c023c895142a) (w 0x156000801710e6 0x9cc01e80950da1 0x123201ec257052a 0x1a441428655075a))) (q (q (w 0x1e8c7168191007a 0xb2c0be86f70daa 0x122c3128027035a 0x22341ed88970c76) (w 0x17ac447888b00fe 0x1b7c39482870f06 0x76454587ed0b1e 0xc6c4f982570cd2)) (q (w 0x3400b805510e6 0x1a3c6c240278002 0x1fc1ed801107de 0x95c0ec8a8b111e) (w 0x4013801190e6 0x2ba013c017007e 0x225c12b8047013a 0x1fd40138873111e))))))))) (q (q (q (q (q (q (q (q (w 0x1dec2c786df050e 0x9e00080170ab2 0x4601380010021 0xba403e40279c9a) (w 0x225c1d78889092a 0x2640488886807b 0xa1c3fa8011007a 0x15643bd858f0dbe)) (q (w 0x225c000888f10e6 0x393444a403f802e 0x44445803f00ab 0x30424483c2807f) (w 0x1ae4468099110e 0x222417480ab108d 0x214417888f00d6 0xa1c3fa858f0dbe))) (q (q (w 0x5c2ac877b112e 0x15600880550002 0x211a01fc873007e 0x51c02b882f04b6) (w 0x225c39482870f06 0xfc00b888d0b1e 0x225409f88951116 0x15e013888b002e)) (q (w 0x22243888deb0115 0x6fc2108e3b02de 0x142a035c8871cde 0x8bc02b806b004e) (w 0x22340e8858b0656 0x163c4c1800d111e 0xfc4398001002e 0x11cc1a5806e807f)))) (q (q (q (w 0xfbc01d82990bca 0xb0c03b807508f6 0x1204183832b07ee 0x162c0c68025028e) (w 0x260c022889503a2 0x1db42c786df0e52 0xfc000888f0ab2 0x5c44b888d10e6)) (q (w 0x460088e4d1116 0x96008805510e5 0xcac117850b00d5 0x223c44681d10b16) (w 0x163c4c1800d10e6 0x940088001002e 0x302c40a4011804e 0x1f94443810907e6))) (q (q (w 0x8e401e85f30132 0xa1c3fa87831116 0x15643bd858f0dbe 0x14d43434025912a) (w 0xa5408282570616 0x21cc0128d1f112a 0x5c006888f0022 0xd9c35c40258002)) (q (w 0x1ea4240835d0ba2 0x18cc65386b10daa 0x158400685eb04ae 0xa1c3fa87e70022) (w 0x1b7c0e883070e52 0x5c44b88730b1e 0x399a013c0111a3e 0x8c12b8c9702e2))))) (q (q (q (q (w 0x340008017052a 0x222c011cd1f10e6 0x1b7c0088895004e 0x94000888f0b1e) (w 0x325c29a801a804b 0x6e00682950066 0x23441781491111 0x347c12b8633062a)) (q (w 0x21cc44b88950036 0x342c787290022 0xf02006c025002e 0x14bc0b1869300f6) (w 0x10c01d86f50b62 0x2e43588a0b02fa 0x63c04a83ef194e 0x95c3198a23083e))) (q (q (w 0x260c14387f50ec6 0x2a2c18d89f30e52 0x223c0e8830703b2 0x42c786df001a) (w 0x120400b889710e6 0x347c01288951116 0x4444780230022 0x34000858f0dbe)) (q (w 0x1332000c0110cba 0x3d411e400d8872 0x2439d819f0aca 0x4dc09c81030d56) (w 0x662008c15702aa 0x5e445809916a6 0x3624364808309e5 0x16740aa839b060a)))) (q (q (q (w 0xdfc08980d48037 0x2d4c08586c9114e 0x2c2c16e80110036 0x55c078855d08ba) (w 0x6e00088650b3a 0x8f2011c00110c9 0x67c27982ab090e 0x5540b381030012)) (q (w 0x42c284402582ae 0x55c01280e316a6 0x81c2bb80230b3a 0x98200dc55d0036) (w 0xcfc20d83e5073a 0x238c3ab8569030e 0x22cc45d8523116a 0x8c134810b116e))) (q (q (w 0x6e00d831b0fda 0x6c012c00103ad 0x9e33280228037 0x197c011401b8036) (w 0x35200dc01b0067 0x27cc2ac877b05ca 0x10c40ec8a8b0636 0x286c02480088077)) (q (w 0x704364403d8926 0x6c010803d1112 0x8c2ce815701e2 0x8c19485590ef6) (w 0xfe15b8ad68037 0x377c086804f02ae 0x8c134803d0d92 0x52a00dc0270036)))))) (q (q (q (q (q (w 0xf8c1bf85ad0b86 0x5a021c40f1646 0x1b40ab826f0022 0xb54011859d0ba6) (w 0xec45a40118036 0x66443c8523114e 0xf413486c906fe 0x1722022c2690077)) (q (w 0x1a941d381b1007e 0xf4022840f1646 0x8c00d801104d2 0xf6111801a8023) (w 0x1340048103002d 0x19c011859d02ae 0x8c2ce8157009a 0xf8c1ca8574802f))) (q (q (w 0x5c20780211646 0x6c2ce8157007a 0x5e008855d0046 0x5c134850b0075) (w 0x197c011801b0022 0x199401183290046 0x1b945a940118046 0x36ba00bc0cf02ae)) (q (w 0x10c4004837f107a 0x129c44487c50d92 0x20400dc0110aba 0xca401185590ef6) (w 0xf9c219403b8046 0xf7c1f38426807b 0xd0c1bf833f1b16 0x22541ed81d106ee)))) (q (q (q (w 0x21cc448888f111a 0x1fb414387c10076 0x42c44580110636 0x20401140118046) (w 0x8c19480110077 0x1dec00d83288023 0xca200dc0230ab2 0x764545804307b6)) (q (w 0x664445801b111e 0x199401d80230022 0x1062008c0330046 0xbe200dc3cd076a) (w 0x369c1d1403b91ce 0x4448888710ca 0x55a01fc88b0022 0x85c2b640438236))) (q (q (w 0xf5c3e089130c06 0x16c0c4858107ea 0x223444a8815032e 0x1160088873110e) (w 0x215c06780cd12f1 0xfc0228049926e 0xd5c49b404d8046 0x221c44680451112)) (q (w 0x1342ac876d0022 0x84004403f807e 0xcc01f88908043 0xe4c40a4025804a) (w 0x223444a85810092 0xfe0088891110e 0x225c0438477068d 0x4444388730d86))))) (q (q (q (q (w 0x20540f388470652 0xe4c3bd895b131e 0x22242c0855903b2 0x2244443888d112a) (w 0x9c01240498022 0x5bc6ec8326804b 0x128438880a6809b 0x222a026c04d0936)) (q (w 0x21940ac8b890216 0x1242012c0250002 0x15649b8a1b056e 0x215c02a82b71a41) (w 0x44328025126e 0x219401f804880ab 0x11402a80250002 0x222c01d8888804b))) (q (q (w 0x219433280248077 0x219432f88910002 0x126c20b40258002 0x135a01fc08718ae) (w 0x21c464b882b092a 0x116012800110d6 0x2784071867f0805 0x55c0788117055a)) (q (w 0x15ec50d800904e2 0x12a40e3855d0022 0x396410c8045033e 0x374a024c025098a) (w 0x396416a81f10b32 0x25946054055804a 0x286c0ee891e80af 0x67c2b9897b02ae)))) (q (q (q (w 0x12a426280551cb2 0x6642844067804a 0x15402b80e300ce 0x3964022819f0092) (w 0x942548219098a 0x6141138156808b 0xde42648a1b01f2 0xb542e982ad128e)) (q (w 0x222a024c0250022 0x4414387830a3e 0x15e06586a100ab 0x19e0b280bd0ed1) (w 0xf4202ac02300aa 0x6e4084806b946e 0x1540088d9f1116 0x1e0c231888a80db))) (q (q (w 0x1b4143806f8022 0x8c2ae804900aa 0xfcc20e4049808a 0x156464889f103e) (w 0x228c4628063029d 0x154240847f0ea2 0x1dec0c48759051a 0x2b5a02ac0110ab2)) (q (w 0x68c001819f03e2 0x124011802505aa 0x38c02a850880c7 0x18c036806f00ce) (w 0x1140118049050e 0x36ec02185d4808b 0xa12021c0cb02d6 0xdc37284810fca))))))) (q (q (q (q (q (q (w 0x22542ae80250402 0x80444580570093 0x114011855d004a 0x2254302803680ab) (w 0x154075810900af 0x15644a8888b0092 0x442ae80250402 0x1d02024c0450046)) (q (w 0xd41db84eb04b2 0x223c39a88f10452 0x221c41783db108e 0x29cc2ac895110e6) (w 0x55c07880110312 0xdc00580cf0dca 0x2912021c043112a 0x1f74228822f0b86))) (q (q (w 0x22347378041111e 0x260c008802510e6 0x8c44580430b1e 0x66a020c0250a02) (w 0x11c4478279006a 0x21cc443889707b6 0x2c0c48a730022 0x222c44a80370082)) (q (w 0x8c024855912a2 0x5c0cc400b808a 0x19c28f40178046 0x1574012820100de) (w 0x15644a882870046 0xd644580170022 0x5c01a801100a5 0x9c022800b1116)))) (q (q (q (w 0x5cc2808aec8017 0x4aa00bc0250022 0x16143fc86db01ee 0x174432384f1058e) (w 0x38c31981b3061e 0x10a42168017112e 0x12241e186cd017e 0x444438027111a)) (q (w 0x1f9c0128149105e 0x15643b6858f0dbe 0x1fd42588461108e 0x5e44a887300b6) (w 0x2e2400a40358016 0x2c0b480159bb6 0x225c15683188017 0x222442382d3156a))) (q (q (w 0x1574012801110e6 0x1fd4011800b0023 0x8c3328035050e 0x2fdc417400b912a) (w 0x5443240259112 0x4200ac1590002 0xa1c44587f5002e 0x2e2444a8027006e)) (q (w 0x540ac800110ca 0x17441b40018016 0x13a2005c8311066 0x2008c5590eda) (w 0x601183290066 0x61200acd9f07a1 0x200bc1dd0af2 0xe6c10a402385c2))))) (q (q (q (q (w 0x157419480011572 0x9e000839b0a2e 0xc0427782b513f5 0x2019c0011902) (w 0x98c000403584ba 0x10618b8000806f 0x2021c1e30001 0x2ae4000404583d6)) (q (w 0x1261338000808f 0x202ac11d0001 0xbdc000405b8232 0x18e083800080bb) (w 0x2033c1150001 0xc74000406d85f6 0x1ce180800080df 0x203ac1db0001))) (q (q (w 0x784000407783ca 0x1ee17a800080f3 0x203ec9a50001 0x2fb4000407f8fd6) (w 0x22e5f78000810b 0x2046cc9d0001 0x13bc00040919342 0x27629c8000812b)) (q (w 0x2011c02318d1 0x152c00040a79a46 0x2be2aa80008157 0x2058c4fd0001) (w 0x29b400040b78aae 0x2f64d380008173 0x205fc7ff0001 0x162400040cd8afa)))) (q (q (q (w 0x3562c9800081a7 0x206ec8230001 0x28b400040e38e62 0x39e553800081cb) (w 0x2075c2650001 0x47c00040ed836e 0x3d61e3800081e7 0x207bc5430001)) (q (w 0x12ec00040fb98fe 0x3fe309800081fb 0x2081c7330001 0x2b4000410589fe) (w 0x41e0b08000815b 0x2084c2ed0001 0x24c000410b8b5e 0x43620080008127))) (q (q (w 0x2088c5c70001 0xeac00041139902 0x45e6a88000822b 0x2087c10f0001) (w 0x56c00041198b9a 0x4764c880008237 0x2059c0b30001 0x8ec000411f9b32)) (q (w 0x2c425e81848003 0x10f405641218226 0xae2024c1190092 0x65c23941258512) (w 0x4a62028e58824f 0x35b2095c1c70855 0x4fc44a412d91ce 0x4de51f80aa825f)))))) (q (q (q (q (q (w 0x157409b80950155 0x4e604081988157 0x377a09dc4dd05f1 0x4fe08489f71696) (w 0x1aa0a0c0bb0121 0x1ae44580551b4a 0x1d1a0a1c05519a2 0x4440aa889504fe)) (q (w 0xf8c1f38047098e 0x51644585cf020e 0x176c72281350d5d 0x1b401b852b030a) (w 0x15bc46240378172 0x62424084671226 0x222444b83110776 0x61c01b89e11116))) (q (q (w 0x4dc2a780af01da 0x3c40318e2b028a 0x199c02385cf0002 0xef435640378286) (w 0x36b41f08341074e 0x2e439e8bb68173 0x2e66ef81291b5a 0x1d440e9861f07c1)) (q (w 0x156414283e70ef6 0x18c07889e1016a 0x740ab807b0172 0x4241b189f71bbe) (w 0x4a64458143006e 0x55c6cf80bb024d 0x49e2ac876d0c5e 0x43c44a88e70be5)))) (q (q (q (w 0x1e0c0a18667024e 0x1492087c129050e 0x2324451885309ba 0x3c4031804b115e) (w 0x50c2ac877b021e 0x4bc44580370252 0x1f201bc88b0286 0x110c0a9810f925a)) (q (w 0x7fa093c159022e 0xda088c13f0222 0x4440aa4037824e 0x32c6cf82e28223) (w 0x229c01181570176 0x8e04083290272 0x32e44c813b1091 0x39640bb80f90125))) (q (q (w 0x224408685ab15ae 0xca405a80cb07e2 0x24067819f1712 0x3c4031805b00ce) (w 0x6a202bc02300ae 0x10c41a385690cda 0x62419485511226 0x22cc1a288a7116a)) (q (w 0x15c45d889b01aa 0x8e01b806b0046 0x2e2402bc07d02a5 0x8e01b802302b2) (w 0x29cc41c8a9f0a8d 0x324c056818907a2 0x131c0048cb7038e 0x2ec013855b0926))))) (q (q (q (q (w 0x55c0098cbf06fe 0x117c510403780aa 0x4c26684d5006e 0x201bc05502ae) (w 0x335c4fd406b80aa 0x154019811b0232 0x8c726803700d6 0xf4426c8da28127)) (q (w 0x10a405d80cb8376 0xc31789fb0122 0x15401b806b0126 0x27ec214829c806f) (w 0x148c08d81c70612 0x22d443580550066 0x1db4459889b068a 0x1ac0118e4d0ab2))) (q (q (w 0x377a019c0370132 0x55c00089f7003a 0x120c28940378212 0x31c08c810280d7) (w 0x1ac0ab80bb0016 0xcc01b85590eda 0x2a048c0231c9a 0x2ec726800b80d6)) (q (w 0x2443b6862f02ae 0xcc01180370ab2 0x16f422c85a080d7 0x3f407680470aba) (w 0x3f41f180831c9a 0x2e2041c111020e 0x14f41f0409180b6 0xbe41f388a91156)))) (q (q (q (w 0x39341b181c705de 0xd8c03d809113c2 0x3c401980230106 0x20e035805b00c6) (w 0xcc01180ab1c99 0x32400540938106 0x3c418c400b8176 0x1ac04180930133)) (q (w 0x1ae0118e4d0066 0x3bc16e837307c5 0x20e08380ed01fa 0x20c1b1807b0121) (w 0xdc08881090046 0x20c4f082f88107 0x3c403588a70aba 0x3934019803700c6))) (q (q (w 0x19403040838046 0x31406080c306ca 0x834190875b0ef6 0x22d42ac85230376) (w 0x21ac0558431068e 0x22cc44d8345114e 0x1ac0418e4d00c3 0xce01186690066)) (q (w 0xcc0ac805502a5 0x1f4005815480cb 0x1842ac876d19a2 0x39340ac81110cd2) (w 0x197c011803300ca 0x310419e40238046 0x13d400640338496 0x1247068032801b)))))))) (q (q (q (q (q (q (w 0x124c01381210ab6 0x22aa006c023001a 0x22b445488b10262 0x1a0433e8038804f) (w 0xdd457e403395ba 0x69438140398682 0x103c01c8e211562 0x2a2c09581208073)) (q (w 0x9444a404983b2 0x10a40cb81ba804b 0x504151824f015a 0x163c39481530eee) (w 0x156c006802310ca 0x3602a86670002 0x1214085862d00d9 0xb4207824d010a))) (q (q (w 0x2bc07680fd07c6 0xb60b78047020e 0x1c41b680a50375 0x17403d80b90a16) (w 0xb44fb8363067e 0x44401b816d0eee 0x3433380230212 0x1860b68152801b)) (q (w 0x20bc44a81970135 0x184032c5590eda 0x1ae0118865001a 0x8c036c16d021d) (w 0x20c03288648107 0x442006c00d00d6 0x402a8137005a 0x8c00685cf14be)))) (q (q (q (w 0xc9403f82908003 0xf8c5108371016e 0x39425689670e22 0x55c72680130162) (w 0x8c0918153006e 0x6f44fd4013801a 0x4c0068e4d012a 0x4c024402d8002)) (q (w 0x340008e4d005a 0x10c403881ba8027 0x1ec05c8039004e 0x39340b6833f038e) (w 0x8c09f89f706c6 0x34000805500b6 0x4c02a80990026 0x94c44b40018002))) (q (q (w 0x223c4438889108e 0x340008e4c8027 0x360cf80088003 0x55a013c0811bbd) (w 0x403b802d9436 0x2b5a01cc073006f 0xe408f80bd0562 0xde0008605006e)) (q (w 0xca404081250025 0x17403d8a1b0232 0x154078804700ea 0x16c033800d00c6) (w 0x82009c001006e 0x9a010c06700b6 0x2b5a013c05b00aa 0x16c033800d0026))))) (q (q (q (q (w 0x47a006c001006e 0x181401c8035002e 0x262006c00d0002 0x3402a8021004e) (w 0x197c00080230652 0xf3402840018002 0x4e38884cc801b 0x222444b84e705f1)) (q (w 0xbc40044017908e 0x19c02d800100ea 0x219403882a68043 0x8405880b28047) (w 0x468f80010166 0x93c0e380728003 0x9e0c6837c8043 0xd60c489710439))) (q (q (w 0x225201bc51901c5 0xe6444888b0a42 0x11e45881d31885 0x262c20e80590be5) (w 0x12636c887110d6 0x332020c04105e5 0x1460008493023e 0x235202cc39f01b9)) (q (w 0x17645d88af04ee 0x60201cc039112d 0x4b4445406580de 0x59c08b406b910e) (w 0x14136809c80eb 0x5ac5de40778006 0x1aa03dc1530012 0x403d889101e6)))) (q (q (q (w 0x1dc03a855912a2 0x15418c406b8002 0x1ae035807581e2 0x71c01ace6f0069) (w 0x2efa03bc2110206 0x1dc003809d000a 0x120c33a40778002 0x65c4178071041e)) (q (w 0x21616280839116 0x24607a865d0012 0x244041cdbb0105 0x10403540918cba) (w 0x244041807c80d7 0x5da035c65d00d6 0x2efc0048105014e 0x71c09e409182a6))) (q (q (w 0x24400280938206 0x197403b800101ea 0x1de000806b0422 0x15403188e705dd) (w 0x1ac2ca836100ee 0x1ae32f865d0002 0xbe0ab802f02a5 0x40c136818303dd)) (q (w 0x2efc0664077819a 0x21403d40918002 0x20e32e80830cba 0x40c0398007177d) (w 0x84432e813d038e 0x24a042c0010106 0x20c04280050422 0x37a041c0010cba)))))) (w 0x197c035808300aa 0x3d403c83ca80d7 0x1ac00080090206 0x6b8cba))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,46),(5,6937153602761000607210226263679073),(6,74961665939350556649504800),(7,8670956116771672834163),(8,8486484171882576412694),(9,1013430326776103066),(10,614085967411814577780541358102),(11,1135026963334717466),(13,1139547611097555151),(16,10335182891),(17,1396215950243938342),(18,12618689958981890105366),(19,463901001410535466),(20,534854177456035633446475939975),(21,1035894438440067097),(22,12282183818),(23,100065894080651),(24,1139547611097399374),(25,1139547611097473241),(26,927820691297132586),(27,623994324019996164526555086963),(28,1135043460573380640),(29,1008926173768343578),(30,113804889907271),(31,1139547610023198865),(32,1139547611030438069),(33,15772000427),(34,15771984011),(35,846827158348429816400565919766),(36,511843170911498219201274289049696333119520),(37,981870488794701856),(38,136904298946705),(40,8634062628626199953542),(41,8634112174270958403631),(42,1794203),(43,1310854),(44,129207784562827),(45,1269899),(46,871585959134137421898279747616),(48,15100756121),(49,1286299),(50,626472622171607642552354627631),(51,1269907),(52,240186966941230172021448769553),(53,5050914270234684124991497167593504),(54,15100764313),(55,16980091037),(56,12215058455),(57,11946770586),(58,128656686145651),(59,70728875755933253222948911),(61,819739804375851142),(62,1269894),(63,12416622746),(64,13893034119),(67,139103322177681),(69,139104932823221),(70,1843357),(71,1117024664017289248),(72,128653196345478),(78,9335106441476708581423),(79,15100747923),(83,1253523),(90,74961665939322517894856736),(95,1135006074090520730),(101,38219848680847551889147906153381101590),(102,1053940179675463727),(105,8633769856713981050927),(107,1116976278525108247),(108,123709555318944),(109,9335137998007966638136),(113,846776797584769139),(114,14765744338),(115,100616723710103),(116,9335110970919087186035),(117,9335106444225487724591),(122,1058445978326098035),(123,139103322087597),(125,14698561738),(127,12617728147),(128,9335137998013873062076),(129,819748601005752435),(137,12148097178),(138,120410080772211),(139,1310877),(142,1310859),(145,136904298848413),(147,1835041),(153,76171477202666982470475864),(154,995415378242396298),(158,69520835506133846121111594),(166,84672664223889),(174,132505044304017),(175,15235211379),(202,1008919576429928526),(204,1117019163707097185),(208,9298276025714439249980),(209,1117019166458962054),(221,5503500310),(233,1135043460572610649),(250,626472622171607635956560248947),(258,12618581872588349693977),(260,1139543211977146528),(261,123155772473377),(264,131951059410991),(287,1139543212648259791),(288,136354475941920),(290,797231703320035375),(291,131953543487535),(292,131953274781743),(303,12987588814957059964960),(317,7140032177226189420717021088981024),(321,1585333595798110240),(322,53332488683552),(323,413),(326,65894057930196371574030368),(328,616564265563687257995042103411),(333,4949452702198146668784348896100498),(342,9335137998015014060238),(343,9150593986733705986141),(354,10268860561),(358,1058466322848080019),(359,132506252337350),(360,563003285842837578),(363,139103321661585),(369,63228026224662),(380,63228093358106),(382,126458871079046),(391,563016481593032760),(392,563003285842886688),(397,420),(404,1499250),(405,463901001343385614),(425,8560329705973458714759),(437,563012083009585200),(446,26391433527334),(464,129207314243699),(466,544997684231667760),(468,59485265268544525803150469104295788561),(471,1135026959375073312),(482,66528171450393),(488,8080367511959618453526),(494,1058469621718966407),(500,9335137998014544150709),(509,9335156015710917484658),(510,103372308143979643743551510),(518,88519075405915),(523,123709286916241),(541,563003285842821152),(545,123155772538913),(546,119860928594035),(551,111230326070596812242288688),(554,8523409193480704614602),(557,309521584107537497796823965728),(562,75263749811297729922900116),(567,126449139400718),(570,188021991850006),(585,14698537099),(593,1062963870932803631),(597,626472622171607629907098492975),(598,1139534415481421978),(601,7261870236191087621675607182925846),(604,1558296054712647754),(615,986399379404505203),(655,871585959134056323021737304096),(666,1286297),(675,1035951069798907993),(684,428),(686,15436898419),(689,1121525514932789455),(711,432),(719,76473450479735695974989871),(721,9150670557827942711496),(729,13893214406),(755,1135039612953682121),(759,1013424829015400495),(769,1657386792259289136),(770,12282183815),(789,1711436585126035516),(791,10336018567),(810,1585320401323032608),(811,37783396492986988106031126),(819,136354878374003),(868,126457730384006),(916,3547447),(950,3514711),(957,3514715),(1014,3449191),(1067,15100756113),(1138,100615649837190),(1192,3514721),(1203,1013431426891784399),(1206,139103322218696),(1242,2892111),(1264,1135030266030686301),(1279,8486484158686758821927),(1296,114363102060679),(1305,1058466322915647686),(1307,1261591),(1320,114363102224523),(1324,1139544862318485724),(1329,1859767),(1354,132505044328583),(1361,1085497268072218825),(1371,1058466323049865370),(1377,1058469622188712090),(1409,1540350927046377494),(1420,9298240006267967471818),(1466,129207784521837),(1476,12282232967),(1479,76473745650166570851860680),(1503,98416626581638),(1507,132506990739537),(1551,1008927827197239452),(1611,136351656902713),(1617,8670987648019868237962),(1626,1135011021960085660),(1627,98416425255046),(1640,1261601),(1643,14698569875),(1646,100065759912075),(1652,1139547610023583904),(1653,128108541304966),(1679,1892466),(1682,15100747926),(1722,1085491220020134100),(1743,136354475475033),(1744,1080981022584717456),(1750,1053962173465305226),(1751,12282183827),(1752,8855473083357954695207),(1757,10268844167),(1758,12322888965331215573009),(1764,129207314800794),(1765,9298086833846011830353),(1771,981899631557959818),(1791,1058466873409659027),(1804,1013430876934668495),(1828,1085497268072161425),(1830,2039922),(1834,32039633624114613744893979),(1841,1116971878935371792),(1847,113259361722383)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568064 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x20bc24183d10409 0x222c2ac876d00e2 0x20e053807990ca 0x32403c406b80d6) (w 0xea035c06b02ae 0xee078805500c6 0x221a035c65f00d6 0x3344035407988de)) (q (w 0x110c6dd807c810b 0x1ac04280630416 0x97a042c08f00d7 0xf144a8882f058a) (w 0x21424980090ab2 0x1ac44a848110ca 0x53412f408f9116 0xb8c4a8882f0176))) (q (q (w 0x23c4448559078a 0x222c43288950902 0xf44581408f80d6 0x367c2ac876d1116) (w 0x23c0ab80bb0192 0x68a047c03b00d6 0x1814047806b0cca 0x204042406b811e)) (q (w 0x1ac02d80670012 0x133a035c127011e 0x2160818009009e 0x3d4017865d00a5) (w 0x20c00080850012 0x24e07a8008811f 0xa3444383f31cc5 0x54c0688165016a)))) (q (q (q (w 0x214004802f02ae 0xf42017c88b011e 0x29c0478d9f00e2 0x1941574085805e) (w 0x214099828501b6 0x23c0358d9f192e 0x244000802f014e 0x23c333802f000e)) (q (w 0x21ac1e28834810b 0xbc05380851176 0x12cc415402f811e 0xf440ca85470906) (w 0x1fb42c787290196 0x19740008a370636 0x55a042c02f0c5e 0x2142ac876d0016))) (q (q (w 0x2232005c02f0cba 0xfa40c240858656 0xd4a047c2431c92 0x9143058423033a) (w 0x7d4333808f0956 0xe5c021806b0002 0x40c26785b70b72 0x2ec00a408f800a)) (q (w 0x1a200ac1571b76 0x74c45288271b96 0xf4418780d680d3 0x1240b28c971b3e) (w 0xa1c4a887e70a3e 0x540a980690ab2 0x5600284cf06fe 0x23c00a85610ccd))))) (q (q (q (q (w 0x1ac01785eb0002 0x2f1c05a40158016 0xab42e980650ae2 0x4ca024c06b0002) (w 0x9ec0a940659b3e 0x1572032c0651b76 0x254403282ad0092 0x1ac00580150ab2)) (q (w 0xc0008077005e 0x2e445802f000a 0x2c32f86650331 0xbe53182ac802b) (w 0x222c00586050029 0x5633282fc8017 0x11fc23c83f91ca9 0x10ec21882f905a2))) (q (q (w 0x225c1d78815081a 0x24a024c88b1112 0x1bc08040658106 0x28840ae81770092) (w 0x54c6e480c9003a 0x169c0328a9502ae 0x76035800b079a 0x1260008cb70139)) (q (w 0x38452880310481 0x1c08e8cdd0206 0x1ac00583cd0092 0x332024c157003a) (w 0x1960008493196e 0xf8c1f386551115 0x179c0b2835b13c2 0x3442ac895102a6)))) (q (q (q (w 0x1c05080cc80d3 0x124000865d00d2 0x2c00e806500d6 0x74032800d00df) (w 0x1584034400d8016 0x1940358049001a 0x172006c00b003a 0x31c6cf8c97061e)) (q (w 0x1940378047001a 0x25443b6800b0176 0x55c024801d0ab2 0xc00280768017) (w 0x2e000801d0016 0x1994364804f01cd 0x181400a800a801b 0x16c004400b8016))) (q (q (w 0x49c01d800a802b 0x2a8c12380888017 0x10c2db805f0cce 0x54465b8073017e) (w 0x2b0c0b7804d082e 0x3ec0098339095a 0x2c1d0809319ae 0x128c01a40138002)) (q (w 0x1cc2a081c70b6e 0x3940098bbf02a6 0x40498cd701f6 0xe8401683a10016) (w 0x7642b800a8027 0x15643b680bb0049 0x4f41568210805b 0x197401640358aba)))))) (q (q (q (q (q (w 0x35d2016c001006a 0x2dd4315403588ca 0x84401a84d5026a 0x1574008813d08ee) (w 0xa1c0d087f50cba 0x25c05180bb0016 0xb405f8001112e 0x3fc0398303038e)) (q (w 0x3d400e8bbf02ae 0x55a009c0130126 0x36bc004804501ce 0xf1444a40138026) (w 0x234005401d905e 0x175c65a40138026 0x1cc07185bd006e 0x13e46ff402d8226))) (q (q (w 0x960388024806b 0x8a01ac00b006a 0x22340c680270042 0x197400d821110ca) (w 0x163c3b68729006a 0x2c42b80010ab2 0x1fc67582908037 0x54405f86671466)) (q (w 0x2a408a845512ce 0x2adc1cd8dff059a 0x92010c0930016 0x8e2ac876d0cba) (w 0x9643280271119 0x17bc25185b707c1 0x71c01280278002 0x84011855d005a)))) (q (q (q (w 0x2c42b80010036 0x225200dc0130126 0x225c03888890cae 0x2192010cc97105e) (w 0x6c091801d803a 0x16200dc00b0026 0x4c00d88e502be 0x6e06881568027)) (q (w 0x4c00d80070121 0x14c1bf84ce800f 0x215c737866500f2 0x40058013000e) (w 0x12e200dc0071b5e 0x2ec3bd81bb007a 0x156421884e706d6 0x2224423889102ae))) (q (q (w 0x55a011c897111e 0x40758009001a 0x36009801b000e 0xb3a011c2110045) (w 0x5a41fe8023067e 0x240ab811d0176 0x342ac876d00a2 0x6c42b80070cbe)) (q (w 0x36bc00080130016 0x39bc0424007800e 0x215c000800990ca 0x40c0e3800b0cba) (w 0x2232006c007000a 0x180c21884750ace 0x1db43e08db113fe 0x103c2ac828706fa))))) (q (q (q (q (w 0x9c05d8a2107ce 0x71c0068157001e 0x14000865d0206 0x1dc005800710ae) (w 0x1c00280030002 0xe0038605003a 0xe00180610015 0x21a441983c5115d)) (q (w 0x1e03e8002800b 0x3642108dd71631 0x2ec00884770a9a 0x197401f855d02aa) (w 0x5bc001805500b6 0xb8c002400d8016 0xc02a808708ee 0x5bc0aa80bb1712))) (q (q (w 0x1c5c480210016 0x2c0b7800300aa 0x71c0044005801a 0x197c32e855d1946) (w 0xc02a805b0002 0x3600e8009800a 0x84414387c1089d 0x40068665005e)) (q (w 0x24002800300aa 0x15403180f1002e 0x1600180750006 0x1c6d080290849) (w 0x3a410480d90a9a 0xc033806305ae 0x5c005800502da 0xc02a806301e2)))) (q (q (q (w 0xa6a002c00300ea 0xf74283864b0116 0x18c2b1844500fa 0x2c001805500ce) (w 0x20400e4009800a 0x14001800900fa 0x1a0c34081c48013 0x38640c28019003e)) (q (w 0x2e3c19d80f70b66 0x1041248dad12da 0x33a40b7807d00b6 0x154004800b000a) (w 0xc2004c0010006 0x141e6800b0066 0x1a004c01d0012 0x1600280090102))) (q (q (w 0x15403180f1002d 0x2c03680050006 0x1672680038006 0x2003c0031a3d) (w 0x260018d1f0056 0x20ba005c0551b91 0xc19488650012 0x34a004c005112a)) (q (w 0x1ea006c4930c5e 0x154006400f80fa 0x3600480030002 0x15a008c5350011) (w 0x4e004816b1b76 0x224440a83ff0749 0x844445888d112a 0x1c00080050026))))))) (q (q (q (w 0xb146dd800e8027 0x26d4141400f8012 0x221c44a83f31b7a 0x3c445888d102a) (w 0x1600380050002 0x452c83fb0b3d 0x9042d140178006 0x8fc2e98017183e)) (q (w 0x1c7268011001e 0x5e00980050006 0x34445804b1129 0xc0088e4d002e) (w 0x1fb41d44011800a 0xc4421d866d0896 0x22240c6845b0636 0x20540058895112e))) (q (q (w 0x4432888b111a 0x44002800f0bd6 0x4c0018e4d0b4e 0x4401c4001800e) (w 0x147268001001a 0x56408b40018006 0x600780010416 0x34940a980c90029)) (w 0x4004816d013e 0x30652 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h59 h61 h71 h79 h95 h96 h97 h107 h123
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u43 := (R (R (R Z4068 u32 32) u96 96) u107 107)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3882,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z1103 82),Z2032,(R Z2883 u55 55)⟩,⟨⟨Z393,Z4062,Z393,Z393⟩,(R u82 Z1316 82),(R u43 Z2229 43),(R u123 Z3105 123)⟩,⟨(R Z639 u15 15),(R (R Z1499 u95 95) u125 125),Z2363,Z3496⟩,⟨(R u82 Z907 82),Z1854,Z2652,Z3756⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3914,(R Z139 u71 71),(R Z139 u71 71)⟩,(R Z1155 u55 55),Z2057,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u65 Z446 65),Z4110,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1363 u59 59),Z2266,Z3221⟩,⟨Z664,Z1546,(R u63 Z2390 63),Z3574⟩,⟨Z961,Z1898,(R Z2696 u114 114),Z3792⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3939,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1224,(R (R Z2114 u97 97) u107 107),(R Z2990 u50 50)⟩,⟨⟨(R u43 Z522 43),Z4154,(R u43 Z522 43),(R u43 Z522 43)⟩,Z1402,Z2307,(R u63 Z3269 63)⟩,⟨Z719,(R u43 Z1751 43),Z2476,Z3632⟩,⟨(R u82 Z1010 82),(R u98 Z1942 98),(R (R Z2752 u119 119) u125 125),Z3826⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4033,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1267,(R u98 Z2161 98),(R u127 (R u123 Z3055 123) 127)⟩,⟨Z598,Z1447,Z2336,Z3341⟩,⟨Z795,(R u34 Z1802 34),Z2594,Z3697⟩,⟨Z1057,(R (R (R Z2008 u71 71) u111 111) u119 119),Z2795,Z3848⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3886,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u82 Z1114 82),Z2042,Z2901⟩,⟨⟨(R Z403 u71 71),(R (R Z4069 u32 32) u96 96),(R Z403 u71 71),(R Z403 u71 71)⟩,(R u82 Z1325 82),(R u43 Z2233 43),(R Z3123 u128 128)⟩,⟨(R u79 Z648 79),Z1508,Z2368,Z3524⟩,⟨Z922,Z1867,Z2664,Z3761⟩⟩,⟨⟨⟨Z176,Z3918,Z176,Z176⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),Z2064,(R u123 Z2942 123)⟩,⟨⟨(R u65 Z452 65),Z4127,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1369,(R Z2270 u107 107),(R (R Z3225 u125 125) u128 128)⟩,⟨Z675,(R u63 Z1568 63),Z2435,Z3579⟩,⟨(R Z967 u81 81),(R Z1904 u97 97),Z2706,Z3800⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3949,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1232 u96 96),(R u34 Z2125 34),Z2998⟩,⟨⟨(R u79 Z543 79),Z4160,(R u79 Z543 79),(R u79 Z543 79)⟩,Z1414,(R (R Z2323 u111 111) u125 125),Z3318⟩,⟨Z723,Z1765,(R (R Z2484 u111 111) u128 128),Z3639⟩,⟨Z1025,(R u98 Z1950 98),Z2767,Z3830⟩⟩,⟨⟨⟨Z310,Z4040,Z310,Z310⟩,(R Z1282 u81 81),(R u43 Z2174 43),Z3071⟩,⟨Z614,(R Z1470 u61 61),Z2341,Z3445⟩,⟨(R u79 Z807 79),(R u34 Z1813 34),(R (R Z2615 u55 55) u59 59),Z3719⟩,⟨Z1065,Z2013,(R Z2805 u114 114),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3901,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1121 82),Z2046,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u1 Z421 1),(R (R Z4075 u32 32) u96 96),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1332 82),Z2240,Z3196⟩,⟨Z653,Z1520,Z2374,Z3538⟩,⟨Z937,(R Z1877 u33 33),(R Z2673 u50 50),Z3765⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3928,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1186,(R u43 Z2076 43),Z2965⟩,⟨⟨Z486,Z4132,Z486,Z486⟩,Z1381,Z2276,(R Z3229 u128 128)⟩,⟨Z693,(R u34 Z1720 34),Z2453,Z3593⟩,⟨(R u18 Z981 18),(R u34 Z1911 34),(R (R Z2724 u55 55) u61 61),Z3806⟩⟩,⟨⟨⟨(R Z244 u71 71),Z3957,(R Z244 u71 71),(R Z244 u71 71)⟩,Z1236,(R u98 Z2145 98),Z3010⟩,⟨⟨(R Z562 u107 107),Z4164,(R Z562 u107 107),(R Z562 u107 107)⟩,Z1428,(R Z2327 u125 125),Z3325⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),Z1779,Z2499,Z3670⟩,⟨Z1038,Z1962,(R Z2779 u50 50),Z3835⟩⟩,⟨⟨⟨Z353,Z4048,Z353,Z353⟩,Z1288,(R (R u43 Z2193 43) u59 59),Z3088⟩,⟨Z618,Z1478,Z2349,Z3470⟩,⟨Z816,(R u98 Z1828 98),(R u123 Z2622 123),Z3725⟩,⟨(R Z1074 u81 81),Z2019,Z2872,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3908,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1141,Z2053,Z2920⟩,⟨⟨(R u65 Z437 65),Z4104,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1344,Z2249,(R Z3200 u61 61)⟩,⟨(R u79 Z658 79),Z1534,Z2379,Z3543⟩,⟨Z949,Z1887,Z2690,Z3786⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3935,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1212,Z2096,Z2971⟩,⟨⟨(R Z510 u66 66),Z4138,(R Z510 u66 66),(R Z510 u66 66)⟩,(R Z1388 u95 95),(R Z2297 u61 61),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨Z701,(R u98 Z1736 98),Z2459,Z3603⟩,⟨(R u82 Z998 82),(R u98 Z1932 98),Z2745,Z3813⟩⟩,⟨⟨⟨(R Z294 u66 66),(R (R Z4019 u32 32) u96 96),(R Z294 u66 66),(R Z294 u66 66)⟩,Z1254,(R u98 Z2154 98),(R Z3017 u114 114)⟩,⟨Z588,Z1440,Z2331,Z3333⟩,⟨Z777,(R (R Z1794 u97 97) u107 107),Z2525,Z3684⟩,⟨(R Z1046 u17 17),(R Z1984 u55 55),Z2787,Z3841⟩⟩,⟨⟨⟨Z363,Z4056,Z363,Z363⟩,(R u18 Z1299 18),(R u43 Z2224 43),(R Z3096 u59 59)⟩,⟨Z627,(R Z1494 u95 95),Z2358,Z3489⟩,⟨(R u18 Z890 18),(R u98 Z1839 98),Z2636,Z3738⟩,⟨(R u18 Z1087 18),Z2026,Z2878,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3883,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1107 82),Z2039,(R Z2884 u55 55)⟩,⟨⟨Z399,Z4063,Z399,Z399⟩,(R u82 Z1319 82),(R u43 Z2230 43),(R u123 Z3107 123)⟩,⟨(R u79 Z645 79),Z1500,Z2364,Z3500⟩,⟨(R u82 Z910 82),Z1855,Z2653,Z3758⟩⟩,⟨⟨⟨Z146,Z3915,Z146,Z146⟩,Z1156,Z2059,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u65 Z447 65),Z4112,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1364 u59 59),Z2267,Z3222⟩,⟨Z669,(R Z1547 u96 96),(R u63 (R u43 Z2394 43) 63),Z3575⟩,⟨Z962,(R Z1900 u97 97),(R Z2697 u114 114),Z3794⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3943,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1227,(R Z2115 u97 97),(R Z2991 u50 50)⟩,⟨⟨(R u43 Z528 43),Z4155,(R u43 Z528 43),(R u43 Z528 43)⟩,Z1403,Z2309,(R u63 Z3270 63)⟩,⟨Z720,Z1752,Z2479,Z3633⟩,⟨(R u82 Z1011 82),(R u98 Z1943 98),Z2753,Z3827⟩⟩,⟨⟨⟨Z304,Z4034,Z304,Z304⟩,Z1268,(R u98 Z2163 98),(R u127 (R u123 Z3057 123) 127)⟩,⟨Z608,Z1453,Z2337,Z3384⟩,⟨(R (R Z798 u15 15) u32 32),(R u34 Z1803 34),Z2597,Z3707⟩,⟨Z1058,(R (R (R Z2009 u71 71) u111 111) u119 119),Z2799,Z3849⟩⟩⟩,⟨⟨⟨⟨Z88,Z3895,Z88,Z88⟩,(R u82 Z1115 82),Z2043,Z2904⟩,⟨⟨(R Z404 u71 71),(R (R Z4070 u32 32) u96 96),(R Z404 u71 71),(R Z404 u71 71)⟩,(R u82 Z1328 82),Z2235,Z3177⟩,⟨Z650,Z1509,Z2369,Z3525⟩,⟨Z934,Z1868,Z2665,Z3762⟩⟩,⟨⟨⟨Z184,Z3923,Z184,Z184⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),(R u43 Z2065 43),Z2947⟩,⟨⟨Z455,Z4128,Z455,Z455⟩,(R u123 Z1371 123),(R Z2272 u107 107),(R (R Z3226 u125 125) u128 128)⟩,⟨Z680,(R u63 Z1571 63),Z2448,Z3582⟩,⟨(R Z969 u81 81),Z1905,Z2710,Z3801⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3951,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1233 u96 96),(R u34 Z2131 34),Z3003⟩,⟨⟨(R u79 Z544 79),Z4161,(R u79 Z544 79),(R u79 Z544 79)⟩,(R Z1420 u32 32),(R Z2324 u111 111),Z3319⟩,⟨(R u79 Z751 79),(R u43 Z1766 43),(R (R Z2485 u111 111) u128 128),Z3641⟩,⟨Z1027,Z1955,Z2768,Z3831⟩⟩,⟨⟨⟨Z316,Z4041,Z316,Z316⟩,(R Z1283 u81 81),(R u43 Z2179 43),Z3083⟩,⟨Z615,(R Z1471 u61 61),Z2342,Z3452⟩,⟨(R u79 Z808 79),(R u34 Z1815 34),(R (R Z2616 u55 55) u59 59),Z3721⟩,⟨Z1069,Z2015,Z2859,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3902,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1126,Z2047,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u1 Z423 1),(R (R Z4076 u32 32) u96 96),(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1334 82),Z2241,Z3197⟩,⟨Z654,(R Z1526 u32 32),Z2375,Z3539⟩,⟨(R Z938 u17 17),Z1880,Z2678,Z3773⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3930,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1189,(R u43 Z2077 43),Z2966⟩,⟨⟨Z491,Z4135,Z491,Z491⟩,(R u123 Z1382 123),Z2281,(R u63 Z3235 63)⟩,⟨Z695,(R u34 Z1723 34),Z2456,Z3594⟩,⟨(R u18 Z983 18),(R u34 Z1916 34),(R (R Z2726 u55 55) u61 61),Z3808⟩⟩,⟨⟨⟨Z262,Z3959,Z262,Z262⟩,Z1245,(R u98 Z2148 98),(R Z3013 u114 114)⟩,⟨⟨Z565,Z4165,Z565,Z565⟩,Z1429,(R (R Z2328 u111 111) u125 125),Z3327⟩,⟨(R (R (R u79 (R Z774 u71 71) 79) u95 95) u111 111),Z1782,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3680⟩,⟨Z1039,(R Z1979 u55 55),Z2781,Z3837⟩⟩,⟨⟨⟨Z357,(R (R Z4050 u32 32) u96 96),Z357,Z357⟩,(R u18 Z1290 18),(R (R u43 Z2195 43) u59 59),(R Z3092 u59 59)⟩,⟨Z624,Z1479,Z2354,Z3472⟩,⟨Z818,(R u98 Z1836 98),(R u123 Z2629 123),Z3733⟩,⟨(R Z1075 u81 81),Z2020,Z2873,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z3909,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1151 u55 55),Z2054,Z2922⟩,⟨⟨(R u65 Z440 65),Z4105,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1352,Z2261,(R Z3201 u61 61)⟩,⟨(R u79 Z659 79),Z1535,Z2380,Z3553⟩,⟨Z950,Z1892,Z2691,Z3787⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3936,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1214,Z2097,Z2972⟩,⟨⟨Z512,Z4139,Z512,Z512⟩,Z1394,(R Z2299 u61 61),(R u63 Z3265 63)⟩,⟨Z704,(R u98 Z1739 98),Z2460,Z3606⟩,⟨(R u82 Z1000 82),(R u98 Z1936 98),(R (R Z2747 u119 119) u125 125),Z3816⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4025,(R Z295 u66 66),(R Z295 u66 66)⟩,(R Z1256 u17 17),(R u98 Z2157 98),(R u127 (R u123 Z3045 123) 127)⟩,⟨Z590,(R Z1441 u96 96),Z2332,Z3335⟩,⟨Z788,(R (R Z1796 u97 97) u107 107),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3686⟩,⟨Z1051,Z1985,Z2788,Z3842⟩⟩,⟨⟨⟨Z373,Z4059,Z373,Z373⟩,(R u18 Z1302 18),(R u43 Z2226 43),(R u123 Z3099 123)⟩,⟨Z628,(R (R Z1495 u95 95) u125 125),Z2359,Z3491⟩,⟨(R u18 Z891 18),(R u98 Z1840 98),(R u123 Z2640 123),Z3739⟩,⟨(R u18 Z1089 18),Z2028,(R Z2880 u55 55),Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3884,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1109 82),Z2040,Z2897⟩,⟨⟨(R Z401 u71 71),Z4064,(R Z401 u71 71),(R Z401 u71 71)⟩,(R u82 Z1322 82),(R u43 Z2231 43),Z3111⟩,⟨(R u79 Z646 79),Z1506,Z2365,Z3505⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1860,Z2655,Z3759⟩⟩,⟨⟨⟨Z159,Z3916,Z159,Z159⟩,(R (R Z1177 u95 95) u119 119),Z2060,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u65 Z449 65),Z4113,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1366 u59 59),Z2268,Z3223⟩,⟨Z671,(R Z1552 u96 96),(R u63 Z2396 63),Z3577⟩,⟨Z963,(R Z1901 u97 97),(R Z2699 u114 114),Z3797⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3945,(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1229 u96 96),(R (R Z2116 u97 97) u107 107),Z2992⟩,⟨⟨(R u43 Z532 43),Z4156,(R u43 Z532 43),(R u43 Z532 43)⟩,Z1404,Z2311,(R u63 Z3272 63)⟩,⟨Z721,(R u43 Z1763 43),(R (R Z2482 u111 111) u128 128),Z3635⟩,⟨Z1021,(R u98 Z1944 98),Z2755,Z3828⟩⟩,⟨⟨⟨Z306,(R (R Z4035 u32 32) u96 96),Z306,Z306⟩,Z1273,Z2166,(R u127 (R u123 Z3062 123) 127)⟩,⟨Z612,Z1464,Z2338,Z3399⟩,⟨(R u79 Z804 79),(R u34 Z1810 34),Z2598,Z3716⟩,⟨Z1063,(R (R (R Z2010 u71 71) u111 111) u119 119),(R Z2802 u114 114),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3896,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1119 82),Z2044,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u1 Z417 1),(R (R Z4073 u32 32) u96 96),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1329 82),Z2236,Z3194⟩,⟨Z651,Z1510,Z2370,Z3531⟩,⟨Z935,Z1872,(R Z2670 u50 50),Z3763⟩⟩,⟨⟨⟨Z186,Z3924,Z186,Z186⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),(R u43 Z2067 43),(R u123 Z2953 123)⟩,⟨⟨Z460,Z4129,Z460,Z460⟩,(R u123 Z1376 123),(R Z2273 u107 107),(R (R Z3227 u125 125) u128 128)⟩,⟨Z681,(R (R Z1574 u15 15) u32 32),Z2450,Z3589⟩,⟨(R u18 Z972 18),(R u34 Z1906 34),(R (R Z2721 u55 55) u61 61),Z3803⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3952,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1234 u96 96),(R u34 Z2134 34),Z3004⟩,⟨⟨(R u79 Z550 79),Z4162,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1423,(R (R Z2325 u111 111) u125 125),Z3321⟩,⟨(R (R u79 (R Z771 u71 71) 79) u95 95),(R Z1769 u33 33),(R (R Z2486 u111 111) u128 128),Z3642⟩,⟨Z1032,Z1958,(R Z2776 u50 50),Z3832⟩⟩,⟨⟨⟨Z319,Z4044,Z319,Z319⟩,(R Z1285 u81 81),(R u43 Z2185 43),Z3085⟩,⟨Z616,(R Z1472 u61 61),Z2343,Z3458⟩,⟨(R u79 Z810 79),(R u98 Z1826 98),(R (R Z2619 u55 55) u59 59),Z3722⟩,⟨(R Z1070 u81 81),Z2016,Z2870,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R (R Z3903 u32 32) u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1129,Z2051,(R Z2911 u128 128)⟩,⟨⟨(R u1 Z424 1),(R (R Z4077 u32 32) u96 96),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1341,Z2242,(R Z3198 u61 61)⟩,⟨(R u79 Z656 79),Z1532,Z2377,Z3540⟩,⟨(R Z940 u17 17),Z1881,Z2679,Z3774⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3931,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1192,(R u43 Z2080 43),Z2968⟩,⟨⟨(R Z506 u66 66),Z4136,(R Z506 u66 66),(R Z506 u66 66)⟩,(R u123 Z1383 123),Z2283,(R u63 Z3236 63)⟩,⟨Z699,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2457,Z3595⟩,⟨(R u18 Z985 18),(R u34 Z1917 34),Z2732,Z3809⟩⟩,⟨⟨⟨Z276,Z3960,Z276,Z276⟩,Z1247,(R u98 Z2151 98),(R Z3015 u114 114)⟩,⟨⟨Z569,Z4167,Z569,Z569⟩,Z1430,Z2329,Z3328⟩,⟨(R (R (R u79 (R Z775 u71 71) 79) u95 95) u111 111),Z1791,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3682⟩,⟨Z1043,(R Z1982 u55 55),Z2782,Z3839⟩⟩,⟨⟨⟨Z361,Z4053,Z361,Z361⟩,(R u18 Z1293 18),(R (R u43 Z2196 43) u59 59),(R Z3093 u59 59)⟩,⟨Z625,Z1481,Z2356,Z3473⟩,⟨Z821,(R u98 Z1837 98),(R u123 Z2634 123),Z3735⟩,⟨(R u18 Z1082 18),Z2021,Z2875,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),Z3912,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1153 u55 55),Z2055,Z2932⟩,⟨⟨(R u65 Z441 65),Z4108,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1355,Z2262,(R Z3202 u61 61)⟩,⟨(R u79 Z660 79),Z1536,(R u63 Z2385 63),Z3560⟩,⟨Z953,Z1893,Z2692,Z3789⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3937,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1215,Z2109,Z2977⟩,⟨⟨(R u43 Z516 43),Z4140,(R u43 Z516 43),(R u43 Z516 43)⟩,Z1397,(R Z2300 u61 61),(R u63 Z3266 63)⟩,⟨Z709,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2472,Z3613⟩,⟨(R u82 Z1007 82),(R u98 Z1937 98),(R (R Z2748 u119 119) u125 125),Z3817⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4030,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1262,(R u98 Z2158 98),(R u127 (R u123 Z3049 123) 127)⟩,⟨Z595,(R Z1442 u96 96),Z2333,Z3337⟩,⟨Z790,Z1799,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3688⟩,⟨Z1052,(R (R Z2005 u111 111) u119 119),Z2793,Z3843⟩⟩,⟨⟨⟨Z375,Z4060,Z375,Z375⟩,(R u18 Z1303 18),(R u43 Z2227 43),(R u123 Z3100 123)⟩,⟨Z637,(R (R Z1496 u95 95) u125 125),Z2361,Z3493⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1850,(R Z2643 u119 119),Z3741⟩,⟨(R u18 Z1094 18),Z2029,(R Z2881 u55 55),Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3885,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1113 82),Z2041,Z2898⟩,⟨⟨(R Z402 u71 71),(R (R Z4067 u32 32) u96 96),(R Z402 u71 71),(R Z402 u71 71)⟩,(R u82 Z1323 82),(R u43 Z2232 43),Z3112⟩,⟨(R u79 Z647 79),Z1507,Z2367,Z3521⟩,⟨Z917,Z1866,Z2656,Z3760⟩⟩,⟨⟨⟨Z172,Z3917,Z172,Z172⟩,(R (R Z1178 u71 71) u119 119),Z2063,(R u123 Z2941 123)⟩,⟨⟨(R u65 Z450 65),Z4124,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1367 u59 59),Z2269,(R (R Z3224 u125 125) u128 128)⟩,⟨Z674,(R u63 Z1566 63),(R u63 (R u43 Z2399 43) 63),Z3578⟩,⟨(R Z966 u81 81),(R Z1903 u97 97),Z2700,Z3799⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z3946 u32 32) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1230 u96 96),Z2117,Z2997⟩,⟨⟨(R u79 Z539 79),Z4157,(R u79 Z539 79),(R u79 Z539 79)⟩,Z1410,Z2320,Z3317⟩,⟨Z722,(R u43 Z1764 43),(R Z2483 u111 111),Z3637⟩,⟨Z1023,(R u98 Z1948 98),Z2762,Z3829⟩⟩,⟨⟨⟨Z307,Z4038,Z307,Z307⟩,Z1280,(R u43 Z2172 43),(R u123 (R Z3068 u107 107) 123)⟩,⟨Z613,(R Z1469 u61 61),Z2339,Z3439⟩,⟨(R u79 Z805 79),(R u34 Z1811 34),Z2604,Z3718⟩,⟨Z1064,Z2011,(R Z2804 u114 114),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3900,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1120 82),Z2045,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u1 Z420 1),(R (R Z4074 u32 32) u96 96),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1331 82),Z2239,Z3195⟩,⟨Z652,Z1519,Z2371,Z3536⟩,⟨Z936,(R Z1875 u33 33),(R Z2671 u50 50),Z3764⟩⟩,⟨⟨⟨Z187,(R (R Z3925 u32 32) u96 96),Z187,Z187⟩,Z1182,Z2074,(R Z2963 u125 125)⟩,⟨⟨Z472,Z4131,Z472,Z472⟩,(R u123 Z1377 123),(R Z2274 u107 107),(R Z3228 u125 125)⟩,⟨Z687,(R u34 Z1719 34),Z2452,Z3591⟩,⟨(R u18 Z974 18),(R u34 Z1910 34),(R (R Z2722 u55 55) u61 61),Z3805⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3956,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1235,Z2140,Z3007⟩,⟨⟨(R u79 Z555 79),Z4163,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1424,(R (R Z2326 u111 111) u125 125),Z3323⟩,⟨(R (R u79 (R Z772 u71 71) 79) u111 111),Z1778,Z2488,Z3661⟩,⟨Z1037,Z1959,(R Z2778 u50 50),Z3833⟩⟩,⟨⟨⟨(R Z322 u15 15),Z4046,(R Z322 u15 15),(R Z322 u15 15)⟩,(R Z1286 u81 81),(R (R u43 Z2191 43) u59 59),Z3086⟩,⟨Z617,(R Z1473 u61 61),Z2345,Z3469⟩,⟨(R u79 Z812 79),(R u98 Z1827 98),(R (R Z2620 u55 55) u59 59),Z3724⟩,⟨(R Z1072 u81 81),Z2018,Z2871,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3906,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1135,Z2052,Z2912⟩,⟨⟨(R u65 Z434 65),(R (R Z4078 u32 32) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1342,Z2243,(R Z3199 u61 61)⟩,⟨(R u79 Z657 79),Z1533,Z2378,Z3542⟩,⟨Z948,Z1886,Z2680,Z3784⟩⟩,⟨⟨⟨Z194,Z3934,Z194,Z194⟩,Z1201,(R Z2089 u33 33),Z2969⟩,⟨⟨(R Z509 u66 66),Z4137,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u123 Z1387 123),Z2285,(R u63 Z3246 63)⟩,⟨Z700,(R u98 Z1735 98),Z2458,Z3596⟩,⟨(R u82 Z997 82),(R u34 Z1922 34),Z2736,Z3810⟩⟩,⟨⟨⟨Z287,Z4018,Z287,Z287⟩,Z1248,(R u98 Z2152 98),(R Z3016 u114 114)⟩,⟨Z575,Z1436,Z2330,Z3331⟩,⟨(R (R (R u79 (R Z776 u71 71) 79) u95 95) u111 111),(R (R Z1793 u97 97) u107 107),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3683⟩,⟨(R Z1044 u17 17),(R Z1983 u55 55),Z2783,Z3840⟩⟩,⟨⟨⟨Z362,Z4055,Z362,Z362⟩,(R u18 Z1297 18),Z2223,(R Z3094 u59 59)⟩,⟨Z626,Z1490,Z2357,Z3488⟩,⟨(R Z829 u96 96),(R u98 Z1838 98),(R u123 Z2635 123),Z3737⟩,⟨(R u18 Z1083 18),Z2025,Z2877,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z3913,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1154 u55 55),Z2056,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u65 Z443 65),Z4109,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1358,Z2265,Z3220⟩,⟨Z663,Z1545,(R u63 (R u43 Z2388 43) 63),Z3572⟩,⟨Z960,Z1894,Z2693,Z3791⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3938,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1218,(R (R Z2112 u97 97) u107 107),Z2978⟩,⟨⟨(R u43 Z521 43),Z4153,(R u43 Z521 43),(R u43 Z521 43)⟩,Z1398,(R Z2302 u61 61),(R u63 Z3267 63)⟩,⟨Z713,Z1746,Z2474,Z3620⟩,⟨(R u82 Z1009 82),(R u98 Z1938 98),(R (R Z2750 u119 119) u125 125),Z3823⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4031,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1264,(R u98 Z2160 98),(R u127 (R u123 Z3051 123) 127)⟩,⟨Z597,(R Z1446 u96 96),Z2335,Z3339⟩,⟨Z792,(R u34 Z1800 34),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3690⟩,⟨Z1053,(R (R Z2006 u71 71) u111 111),Z2794,Z3847⟩⟩,⟨⟨⟨Z377,Z4061,Z377,Z377⟩,(R u18 Z1306 18),(R u43 Z2228 43),(R u123 Z3101 123)⟩,⟨Z638,(R (R Z1497 u95 95) u125 125),Z2362,Z3495⟩,⟨(R u82 Z906 82),Z1852,Z2647,Z3745⟩,⟨Z1100,Z2031,(R Z2882 u55 55),Z3881⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
