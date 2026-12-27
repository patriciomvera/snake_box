import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2242575 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 66526426865689) (lf 133053792796736) (lf 9518817198302440800262)) (node (lf 7969822186296669536392) (lf 1908841) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1360113478899384334) (lf 3350935) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 1728707) (lf 14362542104) (lf 1728707) (lf 1728707))) (node (node (lf 110511187370119) (lf 14698569931) (lf 16913186940) (lf 110511187370119)) (node (lf 121506572230805) (lf 139104396091627) (lf 121506572230805) (lf 121506572230805)) (node (lf 12550856883) (lf 3178821) (lf 12550856883) (lf 12550856883)) (node (lf 7896134315035445444742) (lf 102265185058846) (lf 7896134315035445444742) (lf 7896134315035445444742))) (node (node (lf 97316511015053) (lf 8265136760400524181660) (lf 97316511015053) (lf 97316511015053)) (node (lf 6509813789) (lf 134156727894194) (lf 6509813789) (lf 6509813789)) (node (lf 101167352135830) (lf 3244397) (lf 101167352135830) (lf 101167352135830)) (node (lf 15906480331) (lf 105564793733166) (lf 15906480331) (lf 15906480331))) (node (node (lf 117108525703317) (lf 15101305041) (lf 117108525703317) (lf 117108525703317)) (node (lf 1368103) (lf 1024115) (lf 1368103) (lf 1368103)) (node (lf 139101174472891) (lf 3383707) (lf 139101174472891) (lf 139101174472891)) (node (lf 133605092909203) (lf 105565599039546) (lf 133605092909203) (lf 133605092909203)))) (node (node (node (lf 1204363) (lf 123709622509721) (lf 14631329882) (lf 1204363)) (node (lf 87421711769747) (lf 131957033582792) (lf 87421711769747) (lf 87421711769747)) (node (lf 96768768655502) (lf 3211543) (lf 96768768655502) (lf 96768768655502)) (node (lf 1679555) (lf 138548666662936) (lf 1679555) (lf 1679555))) (node (node (lf 11476787339) (lf 53332555817037) (lf 138553095848026) (lf 11476787339)) (node (lf 846763051944411276) (lf 138554573168844) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 16308920467) (lf 3457359) (lf 16308920467) (lf 16308920467)) (node (lf 15638077641) (lf 119857371365406) (lf 15638077641) (lf 15638077641))) (node (node (lf 936845489248256140) (lf 1843415) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 4362330129) (lf 13724936101522781798484) (lf 4362330129) (lf 4362330129)) (node (lf 12953526455) (lf 3457393) (lf 12953526455) (lf 12953526455)) (node (lf 1695823) (lf 14362722350) (lf 1695823) (lf 1695823))) (node (node (lf 30238650327047) (lf 106994141370980030466244642) (lf 30238650327047) (lf 30238650327047)) (node (lf 3825606697) (lf 942187) (lf 3825606697) (lf 3825606697)) (node (lf 12953559197) (lf 95667175669776) (lf 12953559197) (lf 12953559197)) (node (lf 14832804051) (lf 133053390143546) (lf 14832804051) (lf 14832804051)))) (node (node (node (lf 13355786375) (lf 136903762026649) (lf 133054732320846) (lf 13355786375)) (node (lf 120409073885339) (lf 130307900334251) (lf 120409073885339) (lf 120409073885339)) (node (lf 62126769446959) (lf 3359023) (lf 62126769446959) (lf 62126769446959)) (node (lf 1745101) (lf 105563585773596) (lf 1745101) (lf 1745101))) (node (node (lf 112710479126669) (lf 139103322218709) (lf 133056611369066) (lf 112710479126669)) (node (lf 990895282651824268) (lf 1657386792259289136) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1466517) (lf 3473761) (lf 1466517) (lf 1466517)) (node (lf 58829979639883) (lf 128653464518686) (lf 58829979639883) (lf 58829979639883))) (node (node (lf 10403111059) (lf 1794255) (lf 10403111059) (lf 10403111059)) (node (lf 6509797393) (lf 16443662549) (lf 6509797393) (lf 6509797393)) (node (lf 136902151184537) (lf 3342709) (lf 136902151184537) (lf 136902151184537)) (node (lf 62128917192783) (lf 126455514972206) (lf 62128917192783) (lf 62128917192783))) (node (node (lf 87421443301511) (lf 893029) (lf 87421443301511) (lf 87421443301511)) (node (lf 129204361715851) (lf 745531) (lf 129204361715851) (lf 129204361715851)) (node (lf 1581121) (lf 123154966773776) (lf 1581121) (lf 1581121)) (node (lf 16443482325) (lf 113262583201856) (lf 16443482325) (lf 16443482325)))) (node (node (node (lf 11208417415) (lf 8265118743802991411352) (lf 15705227370) (lf 11208417415)) (node (lf 8043618172539944263818) (lf 129758144315562) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 132504104607889) (lf 3195187) (lf 132504104607889) (lf 132504104607889)) (node (lf 118210990497927) (lf 133051376877596) (lf 118210990497927) (lf 118210990497927))) (node (node (lf 96217938927759) (lf 139103322218653) (lf 96217938927759) (lf 96217938927759)) (node (lf 87421510402190) (lf 1990771) (lf 87421510402190) (lf 87421510402190)) (node (lf 2007229) (lf 3342691) (lf 2007229) (lf 2007229)) (node (lf 8043708269824413548682) (lf 138549069316126) (lf 8043708269824413548682) (lf 8043708269824413548682))) (node (node (lf 7748434236364146507923) (lf 1695903) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 6510092305) (lf 1693419987324829752) (lf 6510092305) (lf 6510092305)) (node (lf 103366643826842) (lf 3449251) (lf 103366643826842) (lf 103366643826842)) (node (lf 132506252353681) (lf 136351119769646) (lf 132506252353681) (lf 132506252353681))) (node (node (lf 1253401) (lf 127558852821190) (lf 1253401) (lf 1253401)) (node (lf 7315267629) (lf 139104597278908) (lf 7315267629) (lf 7315267629)) (node (lf 614467) (lf 86871619387416) (lf 614467) (lf 614467)) (node (lf 118211661586583) (lf 12885729344) (lf 118211661586583) (lf 118211661586583))))) (node (node (node (node (lf 1138823) (lf 66526963769417) (lf 136352327729216) (lf 1138823)) (node (lf 972878684850667656) (lf 66528037642343) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1360112928808026126) (lf 3449251) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 1859779) (lf 119856968712216) (lf 1859779) (lf 1859779))) (node (node (lf 110511187435657) (lf 120410684874907) (lf 123159932829786) (lf 110511187435657)) (node (lf 121506572230797) (lf 132507057873101) (lf 121506572230797) (lf 121506572230797)) (node (lf 16308953267) (lf 3227973) (lf 16308953267) (lf 16308953267)) (node (lf 1646665) (lf 105563719991326) (lf 1646665) (lf 1646665))) (node (node (lf 97316510998665) (lf 9298167940976811344028) (lf 97316510998665) (lf 97316510998665)) (node (lf 2080579601) (lf 134156727763122) (lf 2080579601) (lf 2080579601)) (node (lf 66524816023607) (lf 3342701) (lf 66524816023607) (lf 66524816023607)) (node (lf 14832771277) (lf 11677491246) (lf 14832771277) (lf 14832771277))) (node (node (lf 1237015) (lf 15101272273) (lf 1237015) (lf 1237015)) (node (lf 56628540203047) (lf 1024107) (lf 56628540203047) (lf 56628540203047)) (node (lf 12685107357) (lf 83572547584016) (lf 12685107357) (lf 12685107357)) (node (lf 133605361344659) (lf 14362820666) (lf 133605361344659) (lf 133605361344659)))) (node (node (node (lf 1597587) (lf 119311441666201) (lf 15705071722) (lf 1597587)) (node (lf 102815008792731) (lf 136355080093896) (lf 102815008792731) (lf 102815008792731)) (node (lf 1450033) (lf 3473695) (lf 1450033) (lf 1450033)) (node (lf 1745091) (lf 86871887822876) (lf 1745091) (lf 1745091))) (node (node (lf 11476885643) (lf 139103053766869) (lf 128657893703776) (lf 11476885643)) (node (lf 990878240020267148) (lf 1657386792527921232) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 133603213598867) (lf 3490127) (lf 133603213598867) (lf 133603213598867)) (node (lf 15638143177) (lf 123155906297886) (lf 15638143177) (lf 15638143177))) (node (node (lf 936845489248256136) (lf 1843407) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 6509813777) (lf 139104933028083) (lf 6509813777) (lf 6509813777)) (node (lf 12416639129) (lf 3482023) (lf 12416639129) (lf 12416639129)) (node (lf 1504246261309063238) (lf 119858445107246) (lf 1504246261309063238) (lf 1504246261309063238))) (node (node (lf 10256524826167014998022) (lf 133606435250403) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1400875) (lf 942171) (lf 1400875) (lf 1400875)) (node (lf 16980123837) (lf 102264245534736) (lf 16980123837) (lf 16980123837)) (node (lf 16443416787) (lf 138550948364346) (lf 16443416787) (lf 16443416787)))) (node (node (node (lf 10134610055) (lf 123709622395033) (lf 14631485530) (lf 10134610055)) (node (lf 102815008776339) (lf 130307900137643) (lf 102815008776339) (lf 102815008776339)) (node (lf 106114751783057) (lf 3440943) (lf 106114751783057) (lf 106114751783057)) (node (lf 116561924391106) (lf 14362574876) (lf 116561924391106) (lf 116561924391106))) (node (node (lf 1171471) (lf 123709890928797) (lf 138554169589866) (lf 1171471)) (node (lf 1288046537603203086) (lf 132506990739664) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 2007219) (lf 3490145) (lf 2007219) (lf 2007219)) (node (lf 50033081278475) (lf 131951999451166) (lf 50033081278475) (lf 50033081278475))) (node (node (lf 12013723795) (lf 1794207) (lf 12013723795) (lf 12013723795)) (node (lf 6510092317) (lf 16980582645) (lf 6510092317) (lf 6510092317)) (node (lf 1531963) (lf 3252619) (lf 1531963) (lf 1531963)) (node (lf 123709085556881) (lf 128654538260526) (lf 123709085556881) (lf 123709085556881))) (node (node (lf 118208171548823) (lf 958565) (lf 118208171548823) (lf 118208171548823)) (node (lf 129205167022219) (lf 2072701) (lf 129205167022219) (lf 129205167022219)) (node (lf 12953551032) (lf 133050571571216) (lf 12953551032) (lf 12953551032)) (node (lf 14564384979) (lf 14362869824) (lf 14564384979) (lf 14564384979)))) (node (node (node (lf 13355901063) (lf 1794139) (lf 16107880560) (lf 13355901063)) (node (lf 8043618172539877081226) (lf 129207784521898) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 131954281685166) (lf 3359031) (lf 131954281685166) (lf 131954281685166)) (node (lf 127007083520135) (lf 10603487262) (lf 127007083520135) (lf 127007083520135))) (node (node (lf 96217938911371) (lf 139103053717661) (lf 96217938911371) (lf 96217938911371)) (node (lf 2080612377) (lf 134706483716307) (lf 2080612377) (lf 2080612377)) (node (lf 2007189) (lf 3359079) (lf 2007189) (lf 2007189)) (node (lf 7315628109) (lf 11677319203) (lf 7315628109) (lf 7315628109))) (node (node (lf 86321931657363) (lf 1843297) (lf 86321931657363) (lf 86321931657363)) (node (lf 417827) (lf 136904835801273) (lf 417827) (lf 417827)) (node (lf 103366643761306) (lf 3506553) (lf 103366643761306) (lf 103366643761306)) (node (lf 133605092925651) (lf 138550143057966) (lf 133605092925651) (lf 133605092925651))) (node (node (lf 828746454143238280) (lf 127558852821158) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1433647) (lf 139104060407996) (lf 1433647) (lf 1433647)) (node (lf 811075) (lf 95667712540696) (lf 811075) (lf 811075)) (node (lf 972895731106496662) (lf 126456722931776) (lf 972895731106496662) (lf 972895731106496662))))) (node (node (node (node (lf 1204359) (lf 66526963769369) (lf 138551351017536) (lf 1204359)) (node (lf 972878684850651272) (lf 66528037642281) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 96768768688294) (lf 3482023) (lf 96768768688294) (lf 96768768688294)) (node (lf 696397) (lf 123155503644696) (lf 696397) (lf 696397))) (node (node (lf 10403029131) (lf 1810525) (lf 128657491050586) (lf 10403029131)) (node (lf 121506572181645) (lf 139104127639757) (lf 121506572181645) (lf 121506572181645)) (node (lf 12550824083) (lf 3293509) (lf 12550824083) (lf 12550824083)) (node (lf 14564270279) (lf 13087522846) (lf 14564270279) (lf 14564270279))) (node (node (lf 114910844559501) (lf 9298167940976811278492) (lf 114910844559501) (lf 114910844559501)) (node (lf 4362330137) (lf 133605831098546) (lf 4362330137) (lf 4362330137)) (node (lf 66524279136297) (lf 3375473) (lf 66524279136297) (lf 66524279136297)) (node (lf 15906611405) (lf 13087653934) (lf 15906611405) (lf 15906611405))) (node (node (lf 30238650343447) (lf 123709823844560) (lf 30238650343447) (lf 30238650343447)) (node (lf 127005338427527) (lf 1024091) (lf 127005338427527) (lf 127005338427527)) (node (lf 16980091067) (lf 85771570872336) (lf 16980091067) (lf 16980091067)) (node (lf 8043744303020015894674) (lf 119859250413626) (lf 8043744303020015894674) (lf 8043744303020015894674)))) (node (node (node (lf 106662426919046) (lf 136903762043033) (lf 16241942642) (lf 106662426919046)) (node (lf 102814874558611) (lf 136355549880520) (lf 102814874558611) (lf 102814874558611)) (node (lf 62125695688749) (lf 3490079) (lf 62125695688749) (lf 62125695688749)) (node (lf 1679561) (lf 95667980976156) (lf 1679561) (lf 1679561))) (node (node (lf 13624500363) (lf 139103053766861) (lf 133055940280416) (lf 13624500363)) (node (lf 990895282651873428) (lf 1657386792527921200) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1515699) (lf 3318163) (lf 1515699) (lf 1515699)) (node (lf 15638012041) (lf 10604027934) (lf 15638012041) (lf 15638012041))) (node (node (lf 936845489248239752) (lf 1843359) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 6510092319) (lf 16712114419) (lf 6510092319) (lf 6510092319)) (node (lf 12953526425) (lf 3506545) (lf 12953526425) (lf 12953526425)) (node (lf 1504246261309063182) (lf 123156980039726) (lf 1504246261309063182) (lf 1504246261309063182))) (node (node (lf 87421443301523) (lf 128658297348290) (lf 87421443301523) (lf 87421443301523)) (node (lf 102816082649227) (lf 942139) (lf 102816082649227) (lf 102816082649227)) (node (lf 139101174472861) (lf 105562780467216) (lf 139101174472861) (lf 139101174472861)) (node (lf 14832836821) (lf 12885450816) (lf 14832836821) (lf 14832836821)))) (node (node (node (lf 11208351879) (lf 136904298930329) (lf 15034138720) (lf 11208351879)) (node (lf 102815008776331) (lf 129758144512202) (lf 102815008776331) (lf 102815008776331)) (node (lf 132504104607919) (lf 3457327) (lf 132504104607919) (lf 132504104607919)) (node (lf 1630279) (lf 119857237147676) (lf 1630279) (lf 1630279))) (node (node (lf 43433863667727) (lf 139103322218701) (lf 133057014022256) (lf 43433863667727)) (node (lf 10671579287) (lf 132506990739632) (lf 10671579287) (lf 10671579287)) (node (lf 1548473) (lf 3514795) (lf 1548473) (lf 1548473)) (node (lf 129207314784459) (lf 133051511095326) (lf 129207314784459) (lf 129207314784459))) (node (node (lf 12013756563) (lf 1761487) (lf 12013756563) (lf 12013756563)) (node (lf 6509764625) (lf 1693419988130267224) (lf 6509764625) (lf 6509764625)) (node (lf 102816351084699) (lf 3375481) (lf 102816351084699) (lf 102816351084699)) (node (lf 132505178579089) (lf 131953073193006) (lf 132505178579089) (lf 132505178579089))) (node (node (lf 118207768879239) (lf 1612345848116297798) (lf 118207768879239) (lf 118207768879239)) (node (lf 102266259726474) (lf 139104664527069) (lf 102266259726474) (lf 102266259726474)) (node (lf 12953551024) (lf 138548129792016) (lf 12953551024) (lf 12953551024)) (node (lf 14564384919) (lf 119859653066816) (lf 14564384919) (lf 14564384919)))) (node (node (node (lf 13356032135) (lf 6241869899) (lf 16242098290) (lf 13356032135)) (node (lf 86322065875085) (lf 1941613) (lf 86322065875085) (lf 86322065875085)) (node (lf 1466419) (lf 3424567) (lf 1466419) (lf 1466419)) (node (lf 127008023109831) (lf 95668115193886) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 7600842271574514024582) (lf 139103053652125) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 2080612369) (lf 134706483716275) (lf 2080612369) (lf 2080612369)) (node (lf 1396146674501828646) (lf 3424615) (lf 1396146674501828646) (lf 1396146674501828646)) (node (lf 14027432139) (lf 12885426211) (lf 14027432139) (lf 14027432139))) (node (node (lf 10537312403) (lf 1585320401323098192) (lf 10537312403) (lf 10537312403)) (node (lf 811043) (lf 136905574121656) (lf 811043) (lf 811043)) (node (lf 12953559227) (lf 3187075) (lf 12953559227) (lf 12953559227)) (node (lf 133605361361107) (lf 105565330604086) (lf 133605361361107) (lf 133605361361107))) (node (node (lf 972861642219094152) (lf 127558852591782) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1360113478899417126) (lf 3162371) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 1630403) (lf 102264782405656) (lf 1630403) (lf 1630403)) (node (lf 1777753) (lf 128655746220096) (lf 1777753) (lf 1777753))))) (node (node (node (node (lf 1597575) (lf 119311441764505) (lf 1753283) (lf 1597575)) (node (lf 1269787) (lf 132506789404873) (lf 1269787) (lf 1269787)) (node (lf 96768768688270) (lf 3514795) (lf 96768768688270) (lf 96768768688270)) (node (lf 11953940565911115726914) (lf 133051108442136) (lf 11953940565911115726914) (lf 11953940565911115726914))) (node (node (lf 10403045515) (lf 53332555817045) (lf 133055537627226) (lf 10403045515)) (node (lf 121508719730829) (lf 131957302051020) (lf 121508719730829) (lf 121508719730829)) (node (lf 16308986035) (lf 3359055) (lf 16308986035) (lf 16308986035)) (node (lf 15638012103) (lf 14362591262) (lf 15638012103) (lf 15638012103))) (node (node (lf 936828446616682632) (lf 1843419) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 6509813785) (lf 2007157) (lf 6509813785) (lf 6509813785)) (node (lf 66524279136281) (lf 3441009) (lf 66524279136281) (lf 66524279136281)) (node (lf 15906480269) (lf 113261375242286) (lf 15906480269) (lf 15906480269))) (node (node (lf 30238650327059) (lf 1859683) (lf 30238650327059) (lf 30238650327059)) (node (lf 100067236438150) (lf 1024059) (lf 100067236438150) (lf 100067236438150)) (node (lf 139100906021021) (lf 86871082516496) (lf 139100906021021) (lf 139100906021021)) (node (lf 14564368595) (lf 123157785346106) (lf 14564368595) (lf 14564368595)))) (node (node (node (lf 1105927) (lf 123709622493337) (lf 14362984526) (lf 1105927)) (node (lf 102814874558603) (lf 1925227) (lf 102814874558603) (lf 102814874558603)) (node (lf 62125695688745) (lf 3326245) (lf 62125695688745) (lf 62125695688745)) (node (lf 1745097) (lf 102265050841116) (lf 1745097) (lf 1745097))) (node (node (lf 86321394720907) (lf 139103053766813) (lf 138553498501216) (lf 86321394720907)) (node (lf 990895282651873420) (lf 1657386792527724592) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1548467) (lf 3440993) (lf 1548467) (lf 1548467)) (node (lf 50033081294923) (lf 126454441230366) (lf 50033081294923) (lf 50033081294923))) (node (node (lf 3422740499) (lf 1794263) (lf 3422740499) (lf 3422740499)) (node (lf 6509797401) (lf 16980549875) (lf 6509797401) (lf 6509797401)) (node (lf 16711622809) (lf 3309941) (lf 16711622809) (lf 16711622809)) (node (lf 1712209) (lf 11677769774) (lf 1712209) (lf 1712209))) (node (node (lf 118207768879251) (lf 827491) (lf 118207768879251) (lf 118207768879251)) (node (lf 129205167055019) (lf 876635) (lf 129205167055019) (lf 129205167055019)) (node (lf 16980091037) (lf 14362476560) (lf 16980091037) (lf 16980091037)) (node (lf 16443449557) (lf 13087801408) (lf 16443449557) (lf 16443449557)))) (node (node (node (lf 13355835527) (lf 136903761928345) (lf 15436791910) (lf 13355835527)) (node (lf 8043618172539944263826) (lf 129758144512170) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 132503030849681) (lf 3506479) (lf 132503030849681) (lf 132503030849681)) (node (lf 127008023060679) (lf 123155772080156) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 96216999387271) (lf 123709890863261) (lf 138554706460786) (lf 96216999387271)) (node (lf 10671579279) (lf 132506990543024) (lf 10671579279) (lf 10671579279)) (node (lf 2007225) (lf 3162467) (lf 2007225) (lf 2007225)) (node (lf 129207314768011) (lf 136350046027806) (lf 129207314768011) (lf 129207314768011))) (node (node (lf 14161436819) (lf 1761439) (lf 14161436819) (lf 14161436819)) (node (lf 6510092313) (lf 1693419988130267192) (lf 6510092313) (lf 6510092313)) (node (lf 103366643826858) (lf 3424633) (lf 103366643826858) (lf 103366643826858)) (node (lf 123709085524113) (lf 133052584837166) (lf 123709085524113) (lf 123709085524113))) (node (node (lf 118209782161559) (lf 1612345848116297766) (lf 118209782161559) (lf 118209782161559)) (node (lf 128654538793098) (lf 139104597409980) (lf 128654538793098) (lf 128654538793098)) (node (lf 12953518256) (lf 85772107743256) (lf 12953518256) (lf 12953518256)) (node (lf 14430134423) (lf 123158187999296) (lf 14430134423) (lf 14430134423)))) (node (node (node (lf 84122371432583) (lf 6107521051) (lf 16644751480) (lf 84122371432583)) (node (lf 103914386186389) (lf 110016824868412175078228012) (lf 103914386186389) (lf 103914386186389)) (node (lf 11289920815357025861650) (lf 3473719) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 127008023044231) (lf 100066161770526) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 79724190736521) (lf 9298167940976811344076) (lf 79724190736521) (lf 79724190736521)) (node (lf 4362330141) (lf 134156727894226) (lf 4362330141) (lf 4362330141)) (node (lf 1396146674501730326) (lf 3506535) (lf 1396146674501730326) (lf 1396146674501730326)) (node (lf 14832738507) (lf 102266258800686) (lf 14832738507) (lf 14832738507))) (node (node (lf 10537345173) (lf 15101305049) (lf 10537345173) (lf 10537345173)) (node (lf 1315106069726691362) (lf 136905573990584) (lf 1315106069726691362) (lf 1315106069726691362)) (node (lf 106115557187741) (lf 3219847) (lf 106115557187741) (lf 106115557187741)) (node (lf 133605361377491) (lf 14362787894) (lf 133605361377491) (lf 133605361377491))) (node (node (lf 972878684850667668) (lf 127008761233574) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1360113478899417102) (lf 3187075) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 1663171) (lf 105563317338136) (lf 1663171) (lf 1663171)) (node (lf 66526963769429) (lf 131954281152576) (lf 66526963769429) (lf 66526963769429))))))
set_option maxRecDepth 65536 in
private def p2242575 : Prog := (q (q (q (q (q (q (q (q (w 0xc4a138c271053d 0xcf619e843986b2 0xd1a21dc35906ad 0x9e21abc35706b2) (w 0x82c0c9435984d6 0xc461b083108417 0xe9a21ec28305a9 0x3bc0ab443f819a)) (q (w 0x110e1b083448883 0xa7c19183530681 0xd2c185429f830e 0x3241b84323862a) (w 0x4ac0064341819a 0xd4e0a1813c8257 0x43e08782850559 0xaca142c4430675))) (q (q (w 0x57c1f5433b8542 0x59c1f04445880a 0x32222c44502da 0xcd41994447880e) (w 0xca61a583288893 0xc72195c3350655 0xb941f543038606 0x59c217434b87ca)) (q (w 0x8c40c943eb87ce 0x81c1054231846a 0x82e1828314840f 0x25e04c8009012d) (w 0x64a04cc3610635 0xc1c186422d845a 0xc1e1908186846b 0x37e06f8301061d)))) (q (q (q (w 0xc72180c0ef0531 0xf14006430d8872 0xc560768106861f 0xe4a182c3050691) (w 0x4d40ac431b81a6 0xd7417e431d825a 0xd8605e83708693 0xbf617f82fd0001)) (q (w 0xe2a05dc0bb0709 0xa7414b42ff819e 0x110c193443981d6 0x8ae115822c864f) (w 0x8b61c580d106cd 0xdc61d580c306e1 0xdba221c16b05f1 0xa2c159444b81aa))) (q (q (w 0x5dc09a81748517 0x41a483208567 0x6940d04001830e 0x90c0c882448693) (w 0x91619a834c8487 0x219ac1f1057d 0x64a000c1af0366 0x55a107c213041e)) (q (w 0xcca109c1330272 0x77c1e54245848a 0x77e17082e507ae 0x5dc08c816b0551) (w 0x3341b483c102e6 0xf340c8839d0196 0x64412b83c88323 0xcce12483c88323))))) (q (q (q (q (w 0x4b416141918322 0xf020c8c191026e 0x4b416f444d819a 0x114612783c8889f) (w 0xafa229c2550791 0x5b40b9445585a2 0xaac142827488af 0x5da13ac28303a2)) (q (w 0x91412e4285829a 0x74415742458556 0x116e09682dc88b3 0xa9422ec2e507b5) (w 0x6461e281910326 0xf2a22fc3330799 0x6460c8846188a2 0x118e15f81330589))) (q (q (w 0x61c19b835d0641 0xa940ef83da8643 0x6441e281db0326 0x46414241918792) (w 0x31c1e0836906f6 0xb020efc0cd0196 0x740d04285859a 0x9e219bc27904f6)) (q (w 0xc940c3435d851a 0xc960b0844c830f 0xada14fc0f9053d 0xb40dc41d583aa) (w 0x792226c297052a 0x5f40d041e58302 0x6e60bf81b88343 0xb220bec17d0691)))) (q (q (q (w 0x36c08f427384e6 0x37606e826881b7 0xc62000c1790001 0xcb40c3411f86be) (w 0x9bc0bd80dc82f3 0x5ee0c1826c81bb 0x320c3c1830019 0x10340064269874a)) (q (w 0xae01580f684db 0xb1207bc1e90669 0x7920f5c2c103d6 0xc9c0e5426f80ae) (w 0x5340b941cb8556 0xc6600a800c8593 0xbda193c2570739 0x8f40c9432d825e))) (q (q (w 0x5b417d823b8476 0x304066838d0782 0xc9e193823d878a 0xf6a19ac2eb0795) (w 0xbbc1e98191064e 0xcd41eb83c90796 0xcd609782c2864f 0xd2612b81df0739)) (q (w 0x5021afc11902e9 0x9ac14a44658296 0xb5613982d488cf 0xf04234c16b02e5) (w 0x6d414a446b81a6 0x5341bd446d8546 0x34c067846b0782 0xac40dd829e88d7)))))) (q (q (q (q (q (w 0x2ba0ddc2830556 0x69c13d429f805e 0x87412e41a784fe 0x56415e82f6843b) (w 0x9c40c282d488df 0x3a406f834306a2 0x10ec15882d901f2 0x914198832f060a)) (q (w 0xb52074c28304ba 0x5e41a3834f0876 0x3a411482270376 0x6bc19040f98506) (w 0xa0c13a81cb01ba 0xc9417d417983a2 0xb020bcc179053a 0x9ac0c2c2cf024e))) (q (q (w 0xbc0b380ae8377 0x32c1c68369011e 0xf6c17883bf08d6 0xc3c039839d05ca) (w 0x8141bd806f00ea 0x20c0a683c080e7 0xa7a057c021019a 0xe341b48445011e)) (q (w 0xc3c23580cb019a 0xf6c17883bf015e 0xe740fd81e105ca 0xf2c17583d704ae) (w 0x72c0ca81788397 0x7fc102837b00e6 0x6ec1e880f903fa 0xf540e883270346)))) (q (q (q (w 0xf3c12b839d0692 0xefc1ec83bb0786 0xf4c17283db05e2 0xf2c17583d705de) (w 0xbda039c3c908a2 0x23c0ad40f98576 0x8f20cac0f302f3 0xf6c17583d70322)) (q (w 0xf2c17783d305ca 0xf2412b839d08a2 0x1d4037830e8323 0x23402d805880df) (w 0x7ec0cc830f0256 0x7f4102837b00de 0x77c1ea81d101d2 0xf641dd83cf078a))) (q (q (w 0xf4412b839d044a 0xf2417583d70376 0xb941ed8167032a 0x63c12d818d0482) (w 0xbbc1e980730322 0x11441e582f1077e 0x1be07c844c80b3 0x3a410280af06f5)) (q (w 0x1bc15083d503a2 0x7840fb81f3061e 0xf440b3819500b2 0x6340c781bb0482) (w 0x89412b839d0322 0xf5c1ed83d300e6 0xbac17282ef077e 0xf2422883cb05e2))))) (q (q (q (q (w 0xeec1e783c504b6 0x79202cc3d90392 0x562004c1b90012 0x16422f402b8056) (w 0x9e400e80e680b3 0x69419b401d84f6 0x8440c9406f84f2 0x5440b94073842e)) (q (w 0xe341bd83c102da 0x1d606080c7019a 0x2be169816505f1 0x1182074c13902e5) (w 0x1d41ce40f988ba 0xf3407c83c904ae 0xb0a02cc33300b2 0x9bc1604075824e))) (q (q (w 0x114c1e340f9857e 0x6ac1ae405980b2 0x4ac0ac415184f2 0x6460d5828c8257) (w 0x64a0ccc0190019 0x56a0d1c2370466 0x79c15f41a582c6 0x4403d41bb83de)) (q (w 0x7040dc40118036 0xb2200dc29b052e 0x234056416982d2 0xaa4233405d80ba) (w 0x72e0d581928393 0x55a0efc1270509 0xeaa02ac15b00aa 0x320f3c397017e)))) (q (q (q (w 0x39c13f41ef80a6 0x7ee06b838281cf 0x81600a801704fd 0x72e09681cb05b9) (w 0x72a10bc2a50659 0xb0415f82170302 0xb0422781bb0596 0x70414d42178596)) (q (w 0x6ac14441c1852e 0xe8c065836c8357 0x6ac22d422587ee 0x5f407341ab8582) (w 0x9fa0bec0f50006 0x3c400680e50022 0x864093813102fa 0xa6c037818d05b6))) (q (q (w 0x88412382510392 0x60410b81f301f2 0x6ec16082bf00ae 0x11b40e540118356) (w 0x6ec00881f301f2 0x113c16082bf0302 0x7440e640118582 0x5f6069838a80df)) (q (w 0x6ae1f880350745 0x6ee1b981130801 0x41c08280270631 0xeaa013c15b00aa) (w 0x4dc160410581b2 0x72e12b83f2820f 0x55a0d3c1a70341 0x7a40f24219826a))))))) (q (q (q (q (q (q (w 0x88612b82f90586 0xad210cc12d0431 0x40e642278542 0x8a60ae81728003) (w 0xa9a119c1270881 0xbdc077823d838a 0x91609b821905f2 0x24e049806d0171)) (q (w 0x8f617b823d05f1 0x9160ae824502e5 0x74e0e981d70325 0x75e00980190211) (w 0x70c118822b0481 0xab2115c1f10476 0xbac1d442318506 0x8ac17d4251876a))) (q (q (w 0x59417b422b85ee 0x35c1d1425b85a6 0x35c1bc425d86f2 0x9c606a837884df) (w 0xe9a13ac2ff06f1 0x67c1d3419d833a 0x9e6016812904d2 0x160d0800503c9)) (q (w 0x7960cf81e104d1 0x160c981b50009 0x66c22681e304d1 0x7ac0f28005031a) (w 0xa4c0168279058a 0x160ce826b074a 0x6d60f181b704d1 0x65c0cd84630012)))) (q (q (q (w 0x140e0819d031e 0x77422a400984d6 0x140e080090326 0x11520c7c26b074a) (w 0xc0d0819b83b6 0x240c9818f0372 0x9ac1d280050382 0x9ac0cd4005833a)) (q (w 0x48c08381408013 0x118c0fc828d003a 0x68400481930546 0x6741d2800301e2) (w 0x9ac002829b08ce 0x9ac0f28462800b 0xe9a002c005074e 0xb34002c005032e))) (q (q (w 0x7613582168013 0x9ac09180090021 0x9ac0028285000a 0xa8c1438192800b) (w 0xa340c681c88013 0xb34008c2cf0012 0x39c09182c103d6 0xc01680f108ce)) (q (w 0x141ac826b074a 0x15c07282688007 0x77c15f82c101ea 0x39407a40f1859a) (w 0xb0402b812704d2 0xb440084057857e 0xe9414980f100ae 0x141ac826b04fe))))) (q (q (q (q (w 0xb941d440118006 0x3d40ac822301e3 0xee409c801108ce 0x15c09982cf08c6) (w 0x9ac002827f0006 0x9a40f083a68023 0x9fc231801101ca 0xe001800504d6)) (q (w 0x37c100835104e5 0x43c16c82d7021a 0x2641828355055a 0xde40a3813d063e) (w 0x3ec07380190102 0x9fc07083ad0736 0xbc41d44011873e 0xe7407281b50033))) (q (q (w 0x4b409883a10022 0xb0408e8123024e 0x5440d682cf057e 0xa841db83b3051a) (w 0xa0415c82f3003a 0xa6c002835904fe 0x9ac0018297053a 0x440e082a88023)) (q (w 0x461358003052e 0xb4415f81db074d 0xd641d280110012 0x9ac0018297000a) (w 0x1601d83148007 0x5640ad80ed03dd 0xd0408283668013 0x7602f80848023)))) (q (q (q (w 0x172008c0110449 0xb40dc403b82c6 0x882016c295052e 0xce406e405784a6) (w 0x2060de81b880bb 0x5ca04cc0f701f1 0x69c13f40dd8292 0x146028815881cf)) (q (w 0x50206ec15d01b9 0x3bc01340f580ee 0x5ec0cf827c804f 0x3e619e810081ef) (w 0xe0207dc16102ad 0xe12032c3df00ca 0x10b2082c3ab018a 0x1052083c42f059e))) (q (q (w 0xb94083410f84ae 0x4dc074410785d6 0x108c127841481d3 0x43c1d54107820e) (w 0x8dc203820e821f 0x12209ec2090726 0x44c0ba41418236 0x60c0c08462828f)) (q (w 0x49609281588293 0x37e086814501bd 0x39a086c08d088d 0x33420a40e7840a) (w 0x53e0a782de828b 0x2e20a8c0230325 0x5da036c06d0112 0x5a41c94089826a)))))) (q (q (q (q (q (w 0x63e129841282ef 0xbe20cbc06905f9 0x104a0cdc16f059e 0x10820cec24705e2) (w 0x65a0d0c3e305ce 0x10520cbc0b300ce 0x63c1d341a7887e 0xe4c117819a831f)) (q (w 0xbc420984150182 0x94c1d382ed083a 0xf8c17884130342 0x68615082b68337) (w 0xe9a032c065074d 0x5ac16441ad849a 0x66c0ce83e2836b 0x4dc09a82f6833b))) (q (q (w 0xb8c1728424836f 0x70617084268373 0x702076c0ed02f1 0x94c1ca417985ca) (w 0xbac21b41c18716 0x53a0bcc1790852 0xbbc218414f85a6 0xac0ab41c985d6)) (q (w 0x1ce15280728057 0xd4a0edc11108b1 0x11920eec103061a 0xb9c21441df8242) (w 0x796093802a83c7 0x72421282e9084d 0x436047810c83d7 0x78a0f7c0310155)))) (q (q (q (w 0x60c01641e385e2 0x52c09180f483f3 0x48e106814e81eb 0x49c17b829102ad) (w 0xe5c1f58107030a 0xb9421783e7017e 0xbbc21582eb085a 0x3340a2824f0846)) (q (w 0x514127842305e2 0xbc42114107819a 0x52e083818e828b 0x10820c7c071088d) (w 0x8160a5820185ca 0x1ce12d8073029d 0xb2c049812700ad 0x2dc09381588413))) (q (q (w 0x84412042098412 0x96c0a780af038a 0x9b2057c15b0116 0xbac03980070016) (w 0x82405781c901e6 0x41c0a583a70436 0x2e045831a800f 0x55a057c2ef0831)) (q (w 0xb3c02b414f824e 0x2e202bc14f02aa 0x3cc0498057031e 0x52c1d380af029e) (w 0xa4404c4057820e 0x105a04cc2f705f2 0x38c04c82bd01ce 0x47420f81dd01c2))))) (q (q (q (q (w 0x15c01980b702b2 0x86c057814f01d6 0x1640a583a704b2 0x64a003c007020e) (w 0x61c0e281ed0042 0xbe403f807b0306 0x84c10c801b05ee 0x15405a80950262)) (q (w 0x6e12c815702b6 0x2e403882eb04d9 0x6c07980930016 0xbda010c1c90436) (w 0x76c21a40558266 0xc441a282eb0822 0x15414e82a101fe 0x8401980b702b2))) (q (q (w 0x1c0e4801b01d6 0x41c02c83a704b2 0x6741ef814b0436 0x4840ac4007840a) (w 0x67408383a70016 0xbbc1d84007800e 0x95c12783a90017 0xea417283b88037)) (q (w 0xc22010c257049e 0x13c03580db023e 0x3c1818353027e 0x23407e82690626) (w 0x6540ab815901d6 0x38c069838b024e 0xbac1da8003075e 0x8409183b70286)))) (q (q (q (w 0xe8403c839f0036 0xe12b824f0752 0x1dc12b81df0741 0x41c02c80070006) (w 0x1e15181d48007 0x10ca007c1110835 0x6e0dc842905de 0x69c12980af0825)) (q (w 0x8ac0e181f88067 0x68415081a905f6 0x164102800f044e 0x94c12c80030216) (w 0x8aa007c033034e 0x89c0d082a10352 0xe9408580210016 0x93c1d481110766))) (q (q (w 0x164001800f04ae 0x58c1c94003820e 0x67400180d30017 0x95c0b1817c801f) (w 0x3c12b83a1020e 0x672001c003020e 0x62007c00302a6 0x41c0078257049e)) (q (w 0xa0411340038006 0x6340de828a801f 0x86150802d052a 0xe0838003021d) (w 0xb616c80df0561 0xfca019c0030395 0xbbc027c3f5049e 0x874037405587fa)))))))) (q (q (q (q (q (q (q (w 0x15e0e8832b0892 0xd3413b802d00b9 0x38c02b835b067e 0xb614181d105d6) (w 0x6cc10f8197060d 0x8d4195806f035e 0x40c21c82aa80af 0x80c02b8317069a)) (q (w 0x744141802d03fe 0x85c201802107fe 0x38c1f683bd07f2 0xfc414783dd07f6) (w 0x861fa82eb0802 0x11ba02ec3ef00e5 0x304043839102ce 0x8740e6406b8166))) (q (q (w 0x9da037c4490656 0x684140810b01f2 0x42c00740738676 0xc5c19f810104ee) (w 0xffc03981cf00de 0x38c1de83f9005a 0x1a4000400f851e 0x1cc03581cf00ce)) (q (w 0xcac02b83ff0542 0xfb41de83f9046a 0x100417883e101c6 0xffa000c26705d6) (w 0x42c1408283044e 0xc5c19f810104ee 0x3c0ff82030002 0x84133805d0806)))) (q (q (q (w 0x6ac1fa82f107c2 0xfcc12a824f07e2 0xfec07183a307ee 0xb94027400187ba) (w 0x154000800f880a 0x600183c10066 0x13a010c00300a9 0xce200802d85d6)) (q (w 0x9ac178818507c1 0x3c0168401009e 0x601080010006 0xfd2007c0f507e5) (w 0xc019402185d6 0x60018001001e 0x2001c0c10721 0x3041d0400f88d2))) (q (q (w 0x3040658364805b 0x7dc0f9807e8067 0xce019822c809f 0x66c12781e30695) (w 0x641d0400f801e 0xeac1b083968033 0x53400740338066 0x8a4000400f8002)) (q (w 0x6000814d001e 0x8f2007c3230165 0xbc41f44055859e 0x31c1bf405785d6) (w 0xbb4213405d819a 0x9ba02bc05707ca 0xbac1c34067819a 0x3041bb40698706))))) (q (q (q (q (w 0xe02035c275018e 0x32c138406f8896 0xd9c063836280e7 0x22c0ad407380e6) (w 0x146029805080ef 0x10f2029c1b10831 0x1e614e823106ae 0xe8a02ec05d04b9)) (q (w 0xbc41fa40038006 0x3341c5407f87c2 0x1fa001c00301a6 0x1e200cc019019a) (w 0x1e617c82fb058e 0x1ce03983710709 0xfd203fc0cd07e9 0xea2049c42303f6))) (q (q (w 0x2fc1ca407f80fe 0x1fc21140958752 0x2be08c82b28133 0x924211825700fd) (w 0x2de0638382816b 0x30602e810507ed 0xfda06dc0c70771 0x512001c00303ce)) (q (w 0x54c12b80190492 0x95c12480028033 0xe5c05d83aa81bf 0x6d40f1406b80d6) (w 0x64124825700d6 0x5a40a3807280d7 0x2da05dc16d00e7 0xea405d80b78002)))) (q (q (q (w 0x78c03582f10846 0x6612b82490032 0x8fa035c2570005 0x2ee0c4818b0492) (w 0x4aa070c2490485 0x95c1d040e381da 0x9241f083e7019a 0x23400640e78032)) (q (w 0x176000805c801b 0x9fa046c2490131 0x38a04cc19f01ca 0xdf2006c0ed001a) (w 0xe840b480e3818e 0x39c12483e704ae 0x38a079c01901c2 0x6fc18040e38002))) (q (q (w 0x7c403a40f5838a 0x92407a823f03d2 0xe2200dc0f30036 0xb9421783b9018e) (w 0x92400d82570002 0x1ca03ac0b50037 0x92421180b702be 0x38403a82570752)) (q (w 0x6e00d801907ca 0x32c1b5814701c5 0x1ce0b682570742 0xf9c1c782570059) (w 0x39c03980190492 0x6412483e70036 0x3dc14380548033 0x59c00680e50132)))))) (q (q (q (q (q (w 0xb40bd8184805b 0x40338104805b 0x95c11c802d00cf 0x6c06f80190476) (w 0x19c0b3823280e7 0x6412b823900e6 0x172033c01b01be 0xb612b83f7005a)) (q (w 0xfdc016823300b9 0x8e412b823b00ce 0x6c00c80df02ce 0x5d408a81e4805b) (w 0xb40b0805502c2 0x6da02ac01b0032 0x3ec0b981850522 0xb402a812702c2))) (q (q (w 0x102a00cc01b0032 0x60c0bf82ef052a 0x102405d82bf05ea 0x6600c81830302) (w 0xe1a00dc2490839 0x992016c0d70002 0xb42164055841e 0x9940fe8078805b)) (q (w 0x92c124840e80bb 0x1ce09c833480cf 0x1d601b801f0095 0x1d4223810d0249) (w 0x105203ac11701da 0x34c05f8079835a 0x1d405ac3930133 0x2a03ac14707e6)))) (q (q (q (w 0x1d40ae83f30132 0x1d60ae835e8017 0x1b408481990171 0xe9c0458039000a) (w 0xfcc06980cd0726 0x2c0ec841500ea 0x1608b8407033a 0x2e06b80c500f1)) (q (w 0xe04005807507e5 0xfca002c19d000a 0x2005c0af0016 0x28c02a406d849a) (w 0xac00f8007009a 0xc7409a812d021a 0x14203800103b2 0x2d40058381033a))) (q (q (w 0xfca003c0af07e6 0x1d6057802b8132 0xbc02480290349 0x8c0d180548053) (w 0x126024804b038e 0x1b408680290079 0x101c00080490496 0x20c0e3820e8053)) (q (w 0xa400f8013009a 0x40ec82b70092 0xe0400380750726 0x67400284070016) (w 0x2c412f807c800f 0x2e00f80410026 0x15400e80a30639 0x11c00ec031041e))))) (q (q (q (q (w 0x17c0b1801f0016 0x2a4021801c8017 0xe0402f800b021a 0x101c12683a7018a) (w 0x1c0b180af07e6 0xe9a003c1d9033a 0x35c066838100da 0xfcc0028007082a)) (q (w 0x1d41c94005815e 0x3740ce4005800a 0xd400780fe800f 0x21c10c80eb00ce) (w 0x9341d38065063a 0xacc08983c90216 0x6740ae8173029a 0x22c18e4007800e))) (q (q (w 0x33c0638393074e 0x5341c08007082a 0x1e0ce815d02e6 0xfc03e400b8056) (w 0x101c0b180090152 0x3e0058393033a 0x7612f81ef041d 0x111c02d800f0079)) (q (w 0x2c1c980c50702 0x3e00383f3074e 0x1f2014c1630151 0x68c05380230012) (w 0x740ce80290076 0xe04223805b080e 0xfcc12683a7018a 0xae0058393000e)))) (q (q (q (w 0x29c011805100f9 0x740ce803b0346 0x3141c0844700b6 0xe9c203800b0726) (w 0x8e00383f3049a 0x8c05582610281 0x16c00e800f0056 0x2c1c98407088e)) (q (w 0x3141c0824b000a 0x1c1f9824d074e 0xe4c0178028801f 0x3c02f819d0016) (w 0x3141c0800b0726 0x1c1f9824d074e 0x13401b811a801f 0x7c0028023808e))) (q (q (w 0xe0403081d3001e 0xfcc12683a7018a 0x101c0058393000e 0xc405280548053) (w 0x101c03081d30052 0x3141c0800b0726 0x1c1f9824d074e 0x7418e80848053)) (q (w 0xe04007801f0052 0x101c12683a7018a 0xe4c00383f3033a 0xa64029400f8016) (w 0x3fc0e6829d01d6 0xc141058329055e 0x44401a80b30616 0x1140b180b0803b))))))) (q (q (q (q (q (w 0x18c00e805903ae 0x73c131808100fa 0x104c04780870836 0x92c00280670122) (w 0xe9c0628381003e 0x3c08683f30116 0x1c0ce800b0726 0x1540188022803b)) (q (w 0x7c0028407003a 0x22c1d380c50702 0xe4c007810d07e6 0x76003819d0016) (w 0x28c03e8013008d 0x7c00e813d04c2 0x22c1d380c50702 0xe4c007810d07e6))) (q (q (w 0x4e003819d0016 0x9f420b805d0401 0x42c10a841f0322 0x1341328017002a) (w 0x28404f81d3008e 0x7c0098061013a 0xe9c20980c50702 0x3c086808b0122)) (q (w 0x674002841b080e 0x2c1c9800707e6 0x1c40b18008800b 0x1b404580390172) (w 0x35c0668381074e 0x2c1c98005082a 0x101c003819d07e6 0x1bc0bb83f2800b)))) (q (q (q (w 0xdbc20a80d901a2 0x5a41f94007800a 0xdbc12683a70192 0x6b2004c007000a) (w 0xdbc0048393017a 0x6b2004c007000a 0xdbc00483810186 0x1002002c007000a)) (q (w 0xc7422b40078042 0x84c17c40098116 0x3e0b380768017 0x4e2068165004d) (w 0x33c1da80090731 0x40038069018e 0x10b40bc8057005a 0x3540dd40158036))) (q (q (w 0x3c1cc401781ae 0x1c06680d3076a 0x4c00b8387036a 0x6c216801501de) (w 0x4e0f5817900ae 0x334069800f0381 0x2a007c17100fe 0x93404a81670472)) (q (w 0xbac0bc800f0846 0x15c0f580ef0026 0x9c08a82448017 0x15c005800702c2) (w 0xbac20481eb02f2 0x1b404940078026 0x1c00982eb049a 0x1e003806c8017))))) (q (q (q (q (w 0xe5412680cf0845 0x1c034800b0012 0x4c175817900ae 0x108c1248412800f) (w 0x94400982eb018e 0x5cc0a68069000e 0x260bc805702c2 0x24003808d0825)) (q (w 0x62003c01305d6 0x2240a34009849e 0x81c03e400b8226 0x94058400f8062) (w 0x3a009c09b012e 0x58c00680b1003e 0x17c12480010012 0x108c172842e801b))) (q (q (w 0xa007c249049e 0xb3c17c816f02d6 0x9240048257001e 0x32c00583748007) (w 0xee406d83890002 0x2412482570886 0xe0a007c0e90006 0x93c07880c705ca)) (q (w 0xe12b800f0006 0x40b4800b0065 0x612482570006 0xe03d81f50109) (w 0xb0c0f981f70105 0xe001813b0262 0x2e124800100d5 0x4a4007c0130159)))) (q (q (w 0x93c0938131025e 0x4e004800b04ae 0x4dc01881510005 0x1cc16180b105a2) (w 0x52402f80110026 0x95c12480010182 0x3a001c0090016 0x784027800d026a)) (w 0x17c0a4800303ee 0x400580110182 0x241248257049e 0x2824f000e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2242575 : (runProg 5 (evenMask 217) (s2242575,get4 s2242575 0) p2242575).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h16 h31 h43 h61 h84 h86 h90 h95 h111 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u59 := (R u63 (R u61 Z3237 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2242575 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z2239,Z4076,(R (R u1 Z18 1) u2 2)⟩,⟨Z615,Z2647,Z615,Z615⟩,⟨(R (R Z1154 u31 31) u55 55),Z3328,(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z3929 u43 43),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩⟩,⟨⟨Z176,(R u111 Z2313 111),(R Z4123 u43 43),Z176⟩,⟨Z704,Z2781,Z704,Z704⟩,⟨(R u90 Z1262 90),Z3632,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z1794,Z3965,Z1794,Z1794⟩⟩,⟨⟨Z382,Z2377,Z382,Z382⟩,⟨(R u16 Z781 16),(R (R Z2960 u123 123) u125 125),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3813,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u98 Z1937 98),Z4019,(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩,⟨⟨Z498,(R u111 Z2463 111),Z498,Z498⟩,⟨Z917,(R u63 (R u61 Z3125 61) 63),Z917,Z917⟩,⟨Z1530,Z3881,Z1530,Z1530⟩,⟨Z2106,Z4050,Z2106,Z2106⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z2256,Z4084,(R u65 Z28 65)⟩,⟨Z645,(R (R Z2696 u84 84) u114 114),Z645,Z645⟩,⟨(R (R Z1180 u95 95) u119 119),Z3424,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R u98 Z1731 98),Z3939,(R u98 Z1731 98),(R u98 Z1731 98)⟩⟩,⟨⟨(R u65 Z232 65),Z2331,Z4132,(R u65 Z232 65)⟩,⟨(R Z718 u80 80),(R (R Z2805 u86 86) u114 114),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u90 Z1271 90),Z3684,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u98 Z1837 98),Z3971,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩,⟨⟨(R Z403 u80 80),(R u127 (R u111 Z2414 111) 127),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u16 Z785 16),(R Z2990 u26 26),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u90 Z1421 90),Z3829,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z1958,(R Z4023 u43 43),Z1958,Z1958⟩⟩,⟨⟨Z529,Z2513,Z529,Z529⟩,⟨(R u18 Z981 18),(R u63 (R u61 Z3135 61) 63),(R u18 Z981 18),(R u18 Z981 18)⟩,⟨(R u90 Z1538 90),Z3900,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u98 Z2148 98),Z4062,(R u98 Z2148 98),(R u98 Z2148 98)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2265,Z4111,(R u65 Z118 65)⟩,⟨Z654,Z2733,Z654,Z654⟩,⟨Z1191,Z3536,Z1191,Z1191⟩,⟨(R u98 Z1739 98),Z3946,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨Z288,Z2367,Z4159,Z288⟩,⟨(R Z723 u80 80),(R (R Z2884 u55 55) u64 64),(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z3761,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z1866,Z3976,Z1866,Z1866⟩⟩,⟨⟨(R u65 Z443 65),(R u127 (R u111 Z2422 111) 127),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u16 Z792 16),(R u90 Z3001 90),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1439,Z3849,Z1439,Z1439⟩,⟨Z2019,Z4028,Z2019,Z2019⟩⟩,⟨⟨Z543,(R u34 (R u18 Z2560 18) 34),Z543,Z543⟩,⟨Z1065,(R u63 (R u61 Z3140 61) 63),Z1065,Z1065⟩,⟨Z1606,Z3909,Z1606,Z1606⟩,⟨(R u98 Z2160 98),Z4067,(R u98 Z2160 98),(R u98 Z2160 98)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2271,(R Z4119 u43 43),(R u65 Z128 65)⟩,⟨Z668,(R (R Z2750 u119 119) u125 125),Z668,Z668⟩,⟨Z1228,Z3555,Z1228,Z1228⟩,⟨Z1781,Z3958,Z1781,Z1781⟩⟩,⟨⟨Z334,Z2371,Z334,Z334⟩,⟨(R (R Z771 u80 80) u95 95),Z2912,(R (R Z771 u80 80) u95 95),(R (R Z771 u80 80) u95 95)⟩,⟨(R u90 (R u82 Z1332 82) 90),Z3774,(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨Z1900,Z3980,Z1900,Z1900⟩⟩,⟨⟨Z455,(R u127 (R u111 Z2428 111) 127),Z455,Z455⟩,⟨(R u16 Z797 16),(R (R Z3096 u59 59) u64 64),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3861,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨Z2057,Z4032,Z2057,Z2057⟩⟩,⟨⟨Z565,(R (R Z2641 u119 119) u123 123),Z565,Z565⟩,⟨(R u18 Z1089 18),(R (R Z3226 u125 125) u128 128),(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3919,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩,⟨Z2211,Z4071,Z2211,Z2211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2240,Z4077,(R u65 Z24 65)⟩,⟨(R Z616 u80 80),Z2652,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R (R Z1155 u31 31) u55 55),Z3333,(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩,⟨(R u98 (R u65 Z1695 65) 98),Z3930,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩⟩,⟨⟨Z185,Z2320,Z4124,Z185⟩,⟨Z706,Z2782,Z706,Z706⟩,⟨(R u90 Z1265 90),Z3635,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z1799,Z3966,Z1799,Z1799⟩⟩,⟨⟨Z391,Z2378,Z391,Z391⟩,⟨(R u16 Z782 16),(R (R Z2961 u123 123) u125 125),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1401,Z3817,Z1401,Z1401⟩,⟨(R u98 Z1942 98),Z4020,(R u98 Z1942 98),(R u98 Z1942 98)⟩⟩,⟨⟨Z512,(R u111 Z2466 111),Z512,Z512⟩,⟨Z935,(R u63 (R u61 Z3126 61) 63),Z935,Z935⟩,⟨(R u90 Z1532 90),Z3895,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2109,(R Z4054 u43 43),Z2109,Z2109⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2258,Z4094,(R u65 Z32 65)⟩,⟨Z647,(R (R Z2697 u84 84) u114 114),Z647,Z647⟩,⟨Z1182,Z3464,Z1182,Z1182⟩,⟨(R u98 Z1732 98),Z3940,(R u98 Z1732 98),(R u98 Z1732 98)⟩⟩,⟨⟨(R u65 Z237 65),Z2361,Z4136,(R u65 Z237 65)⟩,⟨(R Z719 u80 80),(R (R Z2880 u55 55) u64 64),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1280,Z3686,Z1280,Z1280⟩,⟨(R u98 Z1839 98),Z3972,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩,⟨⟨(R Z404 u80 80),(R u127 (R u111 Z2416 111) 127),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u16 Z786 16),Z2992,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u90 Z1423 90),Z3830,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R (R Z1979 u47 47) u55 55),Z4024,(R (R Z1979 u47 47) u55 55),(R (R Z1979 u47 47) u55 55)⟩⟩,⟨⟨(R Z534 u43 43),Z2525,(R Z534 u43 43),(R Z534 u43 43)⟩,⟨Z1023,(R u63 (R u61 Z3136 61) 63),Z1023,Z1023⟩,⟨(R u90 Z1539 90),Z3902,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u98 Z2151 98),Z4064,(R u98 Z2151 98),(R u98 Z2151 98)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z2267,(R Z4114 u43 43),(R u65 Z125 65)⟩,⟨Z656,Z2736,Z656,Z656⟩,⟨Z1216,Z3539,Z1216,Z1216⟩,⟨(R (R u98 (R Z1745 u66 66) 98) u114 114),(R Z3950 u43 43),(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R u98 (R Z1745 u66 66) 98) u114 114)⟩⟩,⟨⟨Z300,Z2368,Z4161,Z300⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z2906 u119 119) u128 128),(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,⟨(R u90 (R u82 Z1323 82) 90),Z3762,(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨Z1867,Z3977,Z1867,Z1867⟩⟩,⟨⟨(R u65 Z446 65),(R u127 (R u111 Z2424 111) 127),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u16 Z793 16),(R u90 Z3004 90),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1447,Z3854,Z1447,Z1447⟩,⟨Z2052,Z4029,Z2052,Z2052⟩⟩,⟨⟨Z545,(R u34 (R u18 Z2561 18) 34),Z545,Z545⟩,⟨Z1069,Z3177,Z1069,Z1069⟩,⟨(R (R (R Z1655 u80 80) u95 95) u128 128),Z3915,(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R (R Z1655 u80 80) u95 95) u128 128)⟩,⟨(R u111 Z2197 111),(R Z4068 u43 43),(R u111 Z2197 111),(R u111 Z2197 111)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2276,(R Z4120 u43 43),(R u65 Z129 65)⟩,⟨Z670,(R (R Z2752 u119 119) u125 125),Z670,Z670⟩,⟨(R (R Z1230 u84 84) u86 86),Z3572,(R (R Z1230 u84 84) u86 86),(R (R Z1230 u84 84) u86 86)⟩,⟨Z1782,Z3961,Z1782,Z1782⟩⟩,⟨⟨Z340,Z2374,Z340,Z340⟩,⟨(R u16 Z778 16),Z2946,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u90 (R u82 Z1334 82) 90),Z3784,(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨(R u34 Z1922 34),Z3981,(R u34 Z1922 34),(R u34 Z1922 34)⟩⟩,⟨⟨Z486,Z2435,Z486,Z486⟩,⟨(R u18 (R u1 Z838 1) 18),Z3117,(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3863,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨Z2093,Z4033,Z2093,Z2093⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z2642 u119 119) u123 123),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1129,(R (R Z3227 u125 125) u128 128),Z1129,Z1129⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3922,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩,⟨(R Z2220 u123 123),Z4073,(R Z2220 u123 123),(R Z2220 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2242,Z4078,(R u65 Z25 65)⟩,⟨(R Z617 u80 80),Z2665,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R Z1177 u95 95) u119 119),Z3335,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u34 Z1723 34),Z3931,(R u34 Z1723 34),(R u34 Z1723 34)⟩⟩,⟨⟨(R u65 Z225 65),Z2329,Z4128,(R u65 Z225 65)⟩,⟨Z715,Z2787,Z715,Z715⟩,⟨(R u90 Z1267 90),Z3639,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u98 Z1827 98),Z3968,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨Z395,Z2379,Z395,Z395⟩,⟨(R u16 Z783 16),(R (R Z2964 u123 123) u125 125),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1403,Z3826,Z1403,Z1403⟩,⟨(R u98 Z1948 98),Z4021,(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩,⟨⟨Z518,(R (R Z2487 u80 80) u128 128),Z518,Z518⟩,⟨Z962,(R u63 (R u61 Z3127 61) 63),Z962,Z962⟩,⟨(R u90 Z1533 90),Z3896,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2112,Z4055,Z2112,Z2112⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z2259,Z4098,(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z650,(R (R Z2699 u84 84) u114 114),Z650,Z650⟩,⟨Z1186,Z3465,Z1186,Z1186⟩,⟨(R u98 Z1735 98),Z3943,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R u65 Z239 65),Z2363,Z4138,(R u65 Z239 65)⟩,⟨(R Z720 u80 80),(R (R Z2881 u55 55) u64 64),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u90 (R u82 Z1316 82) 90),Z3756,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R u98 Z1841 98),Z3973,(R u98 Z1841 98),(R u98 Z1841 98)⟩⟩,⟨⟨(R Z405 u80 80),(R u127 (R u111 Z2418 111) 127),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u16 Z787 16),(R u90 Z2995 90),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u90 Z1432 90),Z3831,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R (R Z1982 u47 47) u55 55),Z4025,(R (R Z1982 u47 47) u55 55),(R (R Z1982 u47 47) u55 55)⟩⟩,⟨⟨Z539,(R (R Z2537 u81 81) u114 114),Z539,Z539⟩,⟨Z1063,(R u63 (R u61 Z3137 61) 63),Z1063,Z1063⟩,⟨Z1542,Z3903,Z1542,Z1542⟩,⟨(R u98 Z2154 98),Z4065,(R u98 Z2154 98),(R u98 Z2154 98)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2268,(R Z4115 u43 43),(R u65 Z126 65)⟩,⟨Z658,(R (R Z2747 u119 119) u125 125),Z658,Z658⟩,⟨Z1217,Z3540,Z1217,Z1217⟩,⟨Z1746,Z3951,Z1746,Z1746⟩⟩,⟨⟨Z320,Z2369,Z4162,Z320⟩,⟨(R u111 Z763 111),(R (R Z2907 u119 119) u128 128),(R u111 Z763 111),(R u111 Z763 111)⟩,⟨(R u90 (R u82 Z1325 82) 90),Z3763,(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨Z1886,Z3978,Z1886,Z1886⟩⟩,⟨⟨(R u65 Z449 65),(R u127 (R u111 Z2425 111) 127),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u16 Z795 16),(R (R Z3092 u59 59) u64 64),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1490,Z3858,Z1490,Z1490⟩,⟨Z2053,Z4030,Z2053,Z2053⟩⟩,⟨⟨Z547,(R (R Z2615 u55 55) u59 59),Z547,Z547⟩,⟨(R (R Z1070 u81 81) u86 86),Z3220,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R (R (R Z1656 u80 80) u95 95) u128 128),Z3917,(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R (R Z1656 u80 80) u95 95) u128 128)⟩,⟨(R u111 Z2203 111),Z4069,(R u111 Z2203 111),(R u111 Z2203 111)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u61 Z2284 61),(R Z4121 u43 43),(R u65 Z130 65)⟩,⟨Z702,Z2753,Z702,Z702⟩,⟨Z1235,Z3575,Z1235,Z1235⟩,⟨Z1789,Z3963,Z1789,Z1789⟩⟩,⟨⟨Z352,Z2375,Z352,Z352⟩,⟨(R u16 Z779 16),Z2947,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R (R Z1363 u31 31) u59 59),Z3787,(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩,⟨(R u98 Z1932 98),Z3987,(R u98 Z1932 98),(R u98 Z1932 98)⟩⟩,⟨⟨(R u90 Z491 90),(R (R Z2456 u47 47) u64 64),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z3119 u123 123) u128 128),(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,⟨(R u90 Z1527 90),Z3866,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2096,Z4035,Z2096,Z2096⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z2645 u119 119) u123 123),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R Z1151 u31 31) u55 55),Z3317,(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z3924,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2223,Z4074,Z2223,Z2223⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2253,(R Z4082 u43 43),(R u65 Z27 65)⟩,⟨Z618,Z2679,Z618,Z618⟩,⟨(R (R Z1179 u95 95) u119 119),Z3337,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3937,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨(R u65 Z231 65),Z2330,Z4130,(R u65 Z231 65)⟩,⟨Z717,(R (R Z2802 u86 86) u114 114),Z717,Z717⟩,⟨(R u90 Z1268 90),Z3680,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u98 Z1828 98),(R Z3970 u43 43),(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨(R Z401 u80 80),(R u127 (R u111 Z2411 111) 127),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u16 Z784 16),Z2965,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1404,Z3828,Z1404,Z1404⟩,⟨(R u98 Z1950 98),Z4022,(R u98 Z1950 98),(R u98 Z1950 98)⟩⟩,⟨⟨Z524,Z2488,Z524,Z524⟩,⟨(R (R Z964 u81 81) u84 84),(R u63 (R u61 Z3128 61) 63),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z1536,Z3897,Z1536,Z1536⟩,⟨(R u98 Z2145 98),Z4056,(R u98 Z2145 98),(R u98 Z2145 98)⟩⟩⟩,⟨⟨⟨Z88,Z2262,(R Z4103 u43 43),Z88⟩,⟨Z652,Z2700,Z652,Z652⟩,⟨Z1189,Z3496,Z1189,Z1189⟩,⟨(R u98 Z1736 98),Z3945,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨Z275,Z2365,Z4140,Z275⟩,⟨(R Z721 u80 80),(R (R Z2883 u55 55) u64 64),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u90 (R u82 Z1319 82) 90),Z3760,(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨Z1854,Z3975,Z1854,Z1854⟩⟩,⟨⟨(R u1 Z420 1),(R u127 (R u111 Z2420 111) 127),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u16 Z790 16),(R u90 Z2998 90),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u90 Z1436 90),Z3848,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2011,Z4026,Z2011,Z2011⟩⟩,⟨⟨Z542,(R u34 (R u18 Z2551 18) 34),Z542,Z542⟩,⟨Z1064,(R u63 (R u61 Z3138 61) 63),Z1064,Z1064⟩,⟨(R u90 Z1545 90),(R Z3907 u43 43),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u98 Z2157 98),Z4066,(R u98 Z2157 98),(R u98 Z2157 98)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2269,(R Z4118 u43 43),(R u65 Z127 65)⟩,⟨Z667,(R (R Z2748 u119 119) u125 125),Z667,Z667⟩,⟨Z1218,Z3542,Z1218,Z1218⟩,⟨Z1780,Z3952,Z1780,Z1780⟩⟩,⟨⟨Z332,Z2370,Z4166,Z332⟩,⟨(R u111 Z765 111),(R (R Z2909 u119 119) u128 128),(R u111 Z765 111),(R u111 Z765 111)⟩,⟨(R u90 (R u82 Z1329 82) 90),Z3765,(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨Z1898,Z3979,Z1898,Z1898⟩⟩,⟨⟨(R u65 Z452 65),(R u127 (R u111 Z2427 111) 127),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u16 Z796 16),(R (R Z3093 u59 59) u64 64),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3860,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨Z2055,Z4031,Z2055,Z2055⟩⟩,⟨⟨Z548,(R (R Z2616 u55 55) u59 59),Z548,Z548⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R Z3225 u125 125) u128 128),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R (R (R Z1657 u80 80) u95 95) u128 128),Z3918,(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R (R Z1657 u80 80) u95 95) u128 128)⟩,⟨(R u111 Z2209 111),Z4070,(R u111 Z2209 111),(R u111 Z2209 111)⟩⟩⟩,⟨⟨⟨Z172,(R u61 Z2296 61),(R Z4122 u43 43),Z172⟩,⟨Z703,Z2778,Z703,Z703⟩,⟨(R Z1260 u26 26),Z3577,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z1792,Z3964,Z1792,Z1792⟩⟩,⟨⟨Z380,Z2376,Z380,Z380⟩,⟨(R u16 Z780 16),(R (R Z2959 u123 123) u125 125),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R (R Z1366 u31 31) u59 59),Z3791,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩,⟨(R u98 Z1936 98),Z4018,(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩,⟨⟨(R u90 Z497 90),(R u111 Z2462 111),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),(R (R Z3120 u123 123) u128 128),(R (R u18 (R Z900 u2 2) 18) u26 26),(R (R u18 (R Z900 u2 2) 18) u26 26)⟩,⟨Z1529,Z3868,Z1529,Z1529⟩,⟨Z2102,(R Z4039 u43 43),Z2102,Z2102⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z2646 u119 119) u123 123),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R (R Z1153 u31 31) u55 55),Z3318,(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z3925,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2235,Z4075,Z2235,Z2235⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2242575 ok2242575)
