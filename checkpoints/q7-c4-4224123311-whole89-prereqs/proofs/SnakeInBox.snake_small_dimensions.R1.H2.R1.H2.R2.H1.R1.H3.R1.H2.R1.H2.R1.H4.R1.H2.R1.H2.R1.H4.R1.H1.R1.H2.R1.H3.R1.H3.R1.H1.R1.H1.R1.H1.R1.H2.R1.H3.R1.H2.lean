import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2577967 : Store4 := (node (node (node (node (node (lf 548871) (lf 56630687948871) (lf 57731273252903) (lf 3539315)) (node (lf 14765236372) (lf 13893198023) (lf 132507057660081) (lf 11678220334)) (node (lf 1433647) (lf 16443416787) (lf 16376496348) (lf 102266795671606)) (node (lf 106115288719513) (lf 14765744338) (lf 3195205) (lf 119860592590926))) (node (node (lf 1400971) (lf 5436416009) (lf 13282196226605860028488) (lf 3408255)) (node (lf 19596607522) (lf 62128917192721) (lf 16443662547) (lf 16644276344)) (node (lf 106114751783081) (lf 1540282755446358086) (lf 3260675) (lf 12482797626)) (node (lf 12550815914) (lf 14832853149) (lf 3408215) (lf 133055269191766))) (node (node (lf 14027202705) (lf 58829979639883) (lf 1630362445917274154) (lf 117657408552976)) (node (lf 100617059377319) (lf 8265082710607389065360) (lf 2040023) (lf 14362632278)) (node (lf 63225878470707) (lf 66526963769417) (lf 3195173) (lf 117660629778496)) (node (lf 4362543137) (lf 53332555800657) (lf 3514795) (lf 136354475212896))) (node (node (lf 1253523) (lf 7315529805) (lf 16175177933) (lf 105563317338136)) (node (lf 102816082665643) (lf 120410819158163) (lf 13872528070710125068344) (lf 100067235512366)) (node (lf 31339772796967) (lf 123709622395033) (lf 3424567) (lf 15033172035)) (node (lf 1859779) (lf 106993846205060452603936802) (lf 3441003) (lf 133056611369066)))) (node (node (node (lf 1335435) (lf 98530627489893313900199942) (lf 1612345848116068390) (lf 3342709)) (node (lf 53328528744465) (lf 62127843434573) (lf 132506990543024) (lf 1278019)) (node (lf 1360121175480811558) (lf 14564368533) (lf 778303) (lf 113261912113206)) (node (lf 136902151184565) (lf 1810525) (lf 3211591) (lf 126457662455886))) (node (node (lf 13892722827) (lf 14027399367) (lf 136905372803273) (lf 3539327)) (node (lf 1417385) (lf 123709085573321) (lf 66528306159701) (lf 12215148598)) (node (lf 132503030849681) (lf 1777753) (lf 3416479) (lf 119859250413626)) (node (lf 12550815914) (lf 123709890863261) (lf 3539287) (lf 15369715802))) (node (node (lf 5570453523) (lf 129207314784459) (lf 129758144512170) (lf 15369109520)) (node (lf 1035927981128999074) (lf 8855446076609772716176) (lf 1990839) (lf 15033720928)) (node (lf 102816485367955) (lf 123709622509781) (lf 3326245) (lf 15369502784)) (node (lf 12953518256) (lf 106389051217826615441096736) (lf 3342691) (lf 15705350250))) (node (node (lf 1499283) (lf 15906480331) (lf 8855504637150434525356) (lf 117657945423896)) (node (lf 102816082649227) (lf 8043744303020015894674) (lf 16712114361) (lf 13087653934)) (node (lf 1396149973036711974) (lf 9150593986187843240088) (lf 3277113) (lf 1876163)) (node (lf 1745091) (lf 8634112179769926238370) (lf 3244397) (lf 136355683172466)))) (node (node (node (lf 106663500726410) (lf 963883583378350274) (lf 1044962122311188646) (lf 3449251)) (node (lf 319523) (lf 62128917192783) (lf 64329148555347) (lf 14631010394)) (node (lf 96768768688294) (lf 9003002018649834406036) (lf 8658034753) (lf 12214640694)) (node (lf 136902151184537) (lf 123709890978005) (lf 3440975) (lf 136353267253326))) (node (node (lf 1433739) (lf 15638077641) (lf 9150634525732254580904) (lf 10939924496)) (node (lf 1876141) (lf 132505178595473) (lf 16443662549) (lf 12886237248)) (node (lf 106114751733905) (lf 53332287348809) (lf 3547567) (lf 126456320278586)) (node (lf 4362592315) (lf 8265136760400524181660) (lf 3490139) (lf 133055537627226))) (node (node (lf 1466515) (lf 129207314768011) (lf 62129722712141) (lf 133050571571216)) (node (lf 12416589993) (lf 63228026200147) (lf 1117025763931635894) (lf 15704342563)) (node (lf 6863008549520194945170) (lf 136904298930391) (lf 3408175) (lf 133053792796736)) (node (lf 1597507) (lf 106390194929469984315408416) (lf 3457383) (lf 16242221170))) (node (node (lf 1253401) (lf 1062970472298815690) (lf 70926084186193) (lf 15369175064)) (node (lf 6862972516324592599178) (lf 1744981) (lf 136905641238713) (lf 123156980039726)) (node (lf 1515577) (lf 51133398278219) (lf 3350935) (lf 15705071722)) (node (lf 1745101) (lf 860261) (lf 3457393) (lf 1745101)))) (node (node (node (lf 1188989885655097350) (lf 5973286983) (lf 66527500755017) (lf 3219847)) (node (lf 1368227) (lf 62127843418129) (lf 1666395641519816754) (lf 15436316774)) (node (lf 62125695688721) (lf 12617996333166656897094) (lf 3162371) (lf 131953610063926)) (node (lf 9150418326558640242840) (lf 14832853205) (lf 3211601) (lf 15369683030))) (node (node (lf 113261375783050) (lf 1663051) (lf 59930565173291) (lf 105562780467216)) (node (lf 30239724199943) (lf 132506252353737) (lf 16443416757) (lf 1597603)) (node (lf 7084346957107568115856) (lf 48934106505241) (lf 3375377) (lf 136351925076026)) (node (lf 4228341807) (lf 6376087639) (lf 3375457) (lf 126458870415456))) (node (node (lf 99516339626131) (lf 5436448843) (lf 132507057873101) (lf 10939990040)) (node (lf 1400875) (lf 102157552558725185994768402) (lf 66528305946681) (lf 16241279011)) (node (lf 12416622741) (lf 136904298930389) (lf 3522863) (lf 14362001475)) (node (lf 811075) (lf 15101296848) (lf 3309929) (lf 131956831289446))) (node (node (lf 972878684850651272) (lf 1504253957957607498) (lf 13577380161132188794928) (lf 133051108442136)) (node (lf 11879686315) (lf 7852466261) (lf 16376496348) (lf 128654538260526)) (node (lf 66524816023577) (lf 12765570287955625001034) (lf 3506497) (lf 16241942642)) (node (lf 1630279) (lf 1908965) (lf 3391859) (lf 1630279))))) (node (node (node (node (lf 548883) (lf 47834057990151) (lf 56631493189671) (lf 3178869)) (node (lf 1802397) (lf 114363102478534) (lf 132506789224625) (lf 12215091254)) (node (lf 11142112670088899674150) (lf 14295916693) (lf 16376496348) (lf 105565330604086)) (node (lf 136902151184567) (lf 14765744330) (lf 3227973) (lf 123159127523406))) (node (node (lf 1663115) (lf 7047159881) (lf 136905372803303) (lf 3441023)) (node (lf 1384611) (lf 101553901350691461164236816) (lf 16443662515) (lf 11677319203)) (node (lf 132503030849705) (lf 14564384979) (lf 3293443) (lf 13087752250)) (node (lf 12550815914) (lf 15101305045) (lf 3424599) (lf 136353804124246))) (node (node (lf 1204243) (lf 12175328519691929477186) (lf 1630361895557480490) (lf 119856431841296)) (node (lf 127005338443943) (lf 8855378520966094717072) (lf 2039991) (lf 14630469667)) (node (lf 63225610002451) (lf 53332287234073) (lf 3227941) (lf 119859653066816)) (node (lf 4362477601) (lf 53332555800609) (lf 3539297) (lf 15435874405))) (node (node (lf 1499289) (lf 7315628109) (lf 16175177901) (lf 10201096216)) (node (lf 129204361732267) (lf 133605361377491) (lf 13872528070709319761976) (lf 102266258800686)) (node (lf 11437260579666835947558) (lf 136904298930329) (lf 3473719) (lf 15033983072)) (node (lf 11953940565911115726914) (lf 106994141352965631956762658) (lf 3457387) (lf 136355146301546)))) (node (node (node (lf 1597579) (lf 118211393167559) (lf 1612345298024710182) (lf 3252619)) (node (lf 53330676293657) (lf 44535523155985) (lf 132506722107568) (lf 1597596)) (node (lf 11879702699) (lf 16443482325) (lf 210015311609918) (lf 117659958689846)) (node (lf 136901614280857) (lf 53332555817045) (lf 3162443) (lf 128656685744206))) (node (node (lf 1433745) (lf 14564270279) (lf 136905372803241) (lf 83572547584016)) (node (lf 1482921) (lf 132505178595529) (lf 1675403390463279188) (lf 12482723875)) (node (lf 106114751766673) (lf 53332287348821) (lf 3449251) (lf 123157785346106)) (node (lf 12550815914) (lf 15101304989) (lf 3211609) (lf 126458467762266))) (node (node (lf 1220755) (lf 129207314800843) (lf 129758144315562) (lf 126453501706256)) (node (lf 11879653543) (lf 1728595) (lf 1892567) (lf 1335397)) (node (lf 102816619585683) (lf 136903762043093) (lf 3211559) (lf 126456722931776)) (node (lf 1581240) (lf 106390194929471084095537184) (lf 3359079) (lf 16107044965))) (node (node (lf 1761427) (lf 14832771277) (lf 1974385) (lf 119856968712216)) (node (lf 129205167055019) (lf 8929188018558074372242) (lf 16712016089) (lf 113261375242286)) (node (lf 12416639155) (lf 9150562459341049888920) (lf 3244349) (lf 15435874371)) (node (lf 1679561) (lf 8929260084949279064226) (lf 3342701) (lf 1679561)))) (node (node (node (lf 2617319431) (lf 1035945575462789314) (lf 1908841) (lf 3473785)) (node (lf 352291) (lf 53331750412305) (lf 64329148424243) (lf 15033663584)) (node (lf 1450033) (lf 1761367) (lf 8657969249) (lf 15369420854)) (node (lf 136901614182553) (lf 123709890977997) (lf 3457359) (lf 119861129461846))) (node (node (lf 1695883) (lf 14027399305) (lf 9150666052578913616040) (lf 95667175669776)) (node (lf 1876149) (lf 132506252353741) (lf 16443662517) (lf 548899)) (node (lf 132504104607913) (lf 66526963769431) (lf 3383707) (lf 128655343566906)) (node (lf 4362592311) (lf 6510338139) (lf 3244381) (lf 136354072559706))) (node (node (lf 1728659) (lf 8043708269824413548682) (lf 1639370194860933196) (lf 136349106503696)) (node (lf 11879653513) (lf 63228026216531) (lf 2039929) (lf 15704809578)) (node (lf 8929043885775664726162) (lf 123709622509721) (lf 3440943) (lf 136352327729216)) (node (lf 581699) (lf 123709890961617) (lf 3506535) (lf 16643981413))) (node (node (lf 48932092911641) (lf 1695823) (lf 62129454063665) (lf 126454038577176)) (node (lf 8633859947400709554314) (lf 6241820755) (lf 136905641107641) (lf 11677769774)) (node (lf 35737953558553) (lf 6241869907) (lf 3375425) (lf 16107044931)) (node (lf 1876173) (lf 893029) (lf 3482023) (lf 1876173)))) (node (node (node (lf 110512261243017) (lf 7047028807) (lf 66528037642313) (lf 3416479)) (node (lf 1400995) (lf 62128917192777) (lf 1666395641519685682) (lf 15704752234)) (node (lf 62126769446929) (lf 1540282755513507922) (lf 3187075) (lf 133053121708086)) (node (lf 1531963) (lf 121510733455517) (lf 3162451) (lf 126458199326806))) (node (node (lf 44533509398537) (lf 50033081294923) (lf 59930564976683) (lf 9664225296)) (node (lf 56628540203047) (lf 123709085524113) (lf 9150688575524852891828) (lf 13825064995)) (node (lf 8855234388183685070992) (lf 66526426882073) (lf 3375385) (lf 12885450816)) (node (lf 4228309039) (lf 6376087631) (lf 3440993) (lf 128657893703776))) (node (node (lf 117108525703317) (lf 6241755211) (lf 132507057873069) (lf 95667712540696)) (node (lf 58827831894059) (lf 102158438020455122562727954) (lf 66527500640313) (lf 16241680498)) (node (lf 16443187381) (lf 123709622493337) (lf 3195187) (lf 14362894422)) (node (lf 1630403) (lf 15101264080) (lf 3342697) (lf 133056342933606))) (node (node (lf 6107389971) (lf 1504253957957607494) (lf 13577380161131920359472) (lf 136349643374616)) (node (lf 15906218155) (lf 7852499029) (lf 1999084) (lf 131953073193006)) (node (lf 1405189058262908952) (lf 121510733439179) (lf 3522881) (lf 16643981379)) (node (lf 47834058006599) (lf 1941733) (lf 3424627) (lf 47834058006599))))) (node (node (node (node (lf 1161964990027153414) (lf 56630151012359) (lf 1612345848116297798) (lf 3277173)) (node (lf 14765236372) (lf 1712209) (lf 132506990739664) (lf 12483526714)) (node (lf 1360121175547961386) (lf 14832836821) (lf 1056863) (lf 12214362166)) (node (lf 101717107875993) (lf 120960977617098) (lf 3293509) (lf 13825253454))) (node (node (lf 13624500363) (lf 5973286921) (lf 132506789404873) (lf 3473791)) (node (lf 1417379) (lf 123709085573325) (lf 1099011914909499570) (lf 11678277678)) (node (lf 106114751783057) (lf 14564384967) (lf 3326211) (lf 113262180548666)) (node (lf 1532082) (lf 123709890928797) (lf 3473751) (lf 123159932829786))) (node (node (lf 417811) (lf 120410416455883) (lf 130307900334283) (lf 123154966773776)) (node (lf 127005875364007) (lf 8855446076609906966672) (lf 1990887) (lf 14631067738)) (node (lf 11289668611578869858322) (lf 66526963769369) (lf 3260709) (lf 123158187999296)) (node (lf 35737953509409) (lf 53332287299617) (lf 3162467) (lf 15436914790))) (node (node (lf 1761433) (lf 14027432139) (lf 132507057627309) (lf 13087473688)) (node (lf 102815948431499) (lf 120410953375891) (lf 16712114409) (lf 105564793733166)) (node (lf 1396149973103861810) (lf 136903761928345) (lf 3506487) (lf 827459)) (node (lf 1646787) (lf 106994141370980030466244642) (lf 3506539) (lf 133057014022256)))) (node (node (node (lf 1335443) (lf 127007486189767) (lf 15638257891) (lf 3375481)) (node (lf 53330676293649) (lf 53331750412361) (lf 1085497268139327664) (lf 13825704014)) (node (lf 11879702695) (lf 14832803989) (lf 8658034801) (lf 119858981978166)) (node (lf 106115288604825) (lf 53332555817037) (lf 3359055) (lf 131955220676686))) (node (node (lf 1695889) (lf 15638012103) (lf 132506789159081) (lf 10470162448)) (node (lf 1876137) (lf 132506252353743) (lf 1675405039932047444) (lf 12483584058)) (node (lf 132504104607917) (lf 66526426882133) (lf 3482023) (lf 12483076154)) (node (lf 2588730) (lf 14832803997) (lf 3359067) (lf 128657491050586))) (node (node (lf 12013707411) (lf 120410416439435) (lf 129207784521898) (lf 128652524994576)) (node (lf 12416524455) (lf 50033618231379) (lf 1892535) (lf 15435874339)) (node (lf 133603213631667) (lf 119311441764505) (lf 3162411) (lf 128655746220096)) (node (lf 1581232) (lf 106390194929471084095471648) (lf 3408231) (lf 16108003440))) (node (node (lf 1761463) (lf 15906513101) (lf 70926084186217) (lf 123155503644696)) (node (lf 129204361715851) (lf 8929206032956583854226) (lf 16711884985) (lf 117659421818926)) (node (lf 1515703) (lf 9150593986187843141784) (lf 3277117) (lf 15436636262)) (node (lf 1745097) (lf 8929278099347788546210) (lf 3285391) (lf 1745097)))) (node (node (node (lf 4765048839) (lf 1646665) (lf 66528037642343) (lf 3539321)) (node (lf 417827) (lf 62127843434513) (lf 63228563054643) (lf 1278053)) (node (lf 35737416622097) (lf 52232775721043) (lf 8657969217) (lf 126456051843126)) (node (lf 9150449853405433594024) (lf 15101305051) (lf 3490127) (lf 123159664394326))) (node (node (lf 13892968587) (lf 15638143177) (lf 1925227) (lf 100065222246416)) (node (lf 1026919682631073954) (lf 123709085556881) (lf 16712114389) (lf 1597475)) (node (lf 132503030800529) (lf 53332287348761) (lf 3522823) (lf 131953878499386)) (node (lf 4362592303) (lf 6510338135) (lf 3293533) (lf 15033213024))) (node (node (lf 14161436819) (lf 8634004080183119200394) (lf 1639371844329701452) (lf 10470227992)) (node (lf 15637815465) (lf 50033618214931) (lf 66528306077785) (lf 16107044899)) (node (lf 12416622771) (lf 136903762043081) (lf 3457327) (lf 13825065027)) (node (lf 614467) (lf 123709823844560) (lf 3211625) (lf 16644874360))) (node (node (lf 10330573028833030774792) (lf 44535523139655) (lf 13577380161132188991568) (lf 128653061865496)) (node (lf 8633913990596238000266) (lf 7852433491) (lf 1121530463204868280) (lf 15369355310)) (node (lf 66524816023607) (lf 6241869899) (lf 3440961) (lf 16107724912)) (node (lf 1876181) (lf 958565) (lf 3506545) (lf 1876181)))) (node (node (node (lf 92369178460297) (lf 5973352521) (lf 13282160193960349040712) (lf 3359103)) (node (lf 1466531) (lf 53331750363153) (lf 1666395090623021106) (lf 16107405424)) (node (lf 106114751783085) (lf 1540279456911474758) (lf 3219847) (lf 136351656640566)) (node (lf 3959840811) (lf 14832853197) (lf 3277139) (lf 128657222615126))) (node (node (lf 44533509529617) (lf 58829174317131) (lf 1630362445917470794) (lf 13087408144)) (node (lf 56628003266567) (lf 132505178546321) (lf 2040051) (lf 13825761358)) (node (lf 1466419) (lf 66526963769429) (lf 3424537) (lf 13087801408)) (node (lf 1581121) (lf 6376054863) (lf 3473761) (lf 131956428636256))) (node (node (lf 954862087250813074) (lf 7315497035) (lf 15906726093) (lf 100065759117336)) (node (lf 1342104577880973346) (lf 120410953392339) (lf 13872528070710125199448) (lf 16643981347)) (node (lf 16443154581) (lf 136903762026649) (lf 3359031) (lf 14630469699)) (node (lf 1663171) (lf 1859683) (lf 3359083) (lf 136354877866086))) (node (node (lf 1286292) (lf 1504253957890457670) (lf 132507057856721) (lf 1277987)) (node (lf 15906250925) (lf 14564368595) (lf 1999068) (lf 133052584837166)) (node (lf 106115288719541) (lf 120960977617098) (lf 3547567) (lf 16644595832)) (node (lf 56630151028807) (lf 2007269) (lf 3473779) (lf 56630151028807))))) (node (node (node (node (lf 1204363) (lf 56630687883271) (lf 1612345848116297766) (lf 3309941)) (node (lf 35736342700049) (lf 53331750412365) (lf 132506990739632) (lf 12886179904)) (node (lf 1360121175547961382) (lf 16443449557) (lf 1056831) (lf 13087719478)) (node (lf 106115288703129) (lf 14698561738) (lf 3342661) (lf 15369617486))) (node (node (lf 1187979) (lf 7047028745) (lf 132506789404841) (lf 3506559)) (node (lf 1482915) (lf 132505178595533) (lf 2007157) (lf 12214255651)) (node (lf 132504104607919) (lf 1761491) (lf 3350935) (lf 117660227125306)) (node (lf 1532074) (lf 15101305037) (lf 3490135) (lf 14630559834))) (node (node (lf 679955) (lf 129206509478091) (lf 129758144512202) (lf 9664503824)) (node (lf 819750800968704162) (lf 8855446076609906933904) (lf 1990871) (lf 15033172003)) (node (lf 102816619602099) (lf 103972048106303450790821912) (lf 3309861) (lf 12885729344)) (node (lf 96718788228421268019740704) (lf 106390194929471084095537232) (lf 3309923) (lf 15704342629))) (node (node (lf 14429905049) (lf 14832738507) (lf 15906480301) (lf 113259898847256)) (node (lf 129205167038635) (lf 133605361344659) (lf 16712114393) (lf 11677491246)) (node (lf 1396149973103861798) (lf 8265118743802991411352) (lf 3522871) (lf 1597541)) (node (lf 1679555) (lf 133606435250403) (lf 3539307) (lf 136355548954736)))) (node (node (node (lf 1597587) (lf 127008023109831) (lf 15504007367) (lf 3424633)) (node (lf 1335331) (lf 62127843434569) (lf 1990771) (lf 14362574934)) (node (lf 11745452199) (lf 16443416725) (lf 8658034785) (lf 123157516910646)) (node (lf 136902151184553) (lf 1567303803656110156) (lf 3408207) (lf 133054732320846))) (node (node (lf 13892968593) (lf 14564335817) (lf 9150666052579048063144) (lf 9663963152)) (node (lf 1482925) (lf 123709085573265) (lf 16712114419) (lf 12885426211)) (node (lf 132503030833297) (lf 48934106603545) (lf 3514795) (lf 15369453626)) (node (lf 2588736) (lf 14832738461) (lf 3391835) (lf 131956025983066))) (node (node (lf 14161191059) (lf 129206509461643) (lf 1941613) (lf 131951059927056)) (node (lf 11342766217) (lf 63227757764691) (lf 1761463) (lf 15436374118)) (node (lf 133603213598867) (lf 123709622509769) (lf 3359023) (lf 131954281152576)) (node (lf 12953518256) (lf 106390194929471083827036192) (lf 3424615) (lf 16241279077))) (node (node (lf 117659959230610) (lf 15906611405) (lf 62129722695729) (lf 10201374744)) (node (lf 129205167022219) (lf 8929206034056095482002) (lf 136905641238745) (lf 119858445107246)) (node (lf 1499315) (lf 1794139) (lf 3309885) (lf 15704342595)) (node (lf 1876169) (lf 827491) (lf 3375473) (lf 1876169)))) (node (node (node (lf 1179981587828244487) (lf 5436416071) (lf 62129454243913) (lf 3187075)) (node (lf 811043) (lf 62128917192781) (lf 1666395641519816786) (lf 1876124)) (node (lf 62126769446959) (lf 52232641470535) (lf 8657838145) (lf 128655075131446)) (node (lf 9150449853405433594008) (lf 123709890977949) (lf 3539279) (lf 14362124374))) (node (node (lf 1695919) (lf 8560262142083443769480) (lf 59930565173323) (lf 102264245534736)) (node (lf 1368103) (lf 132505178579089) (lf 16712114357) (lf 1335363)) (node (lf 132504104607889) (lf 66526426882121) (lf 3293449) (lf 133053390143546)) (node (lf 4228341815) (lf 6510338127) (lf 3318163) (lf 15369764960))) (node (node (lf 86321931657363) (lf 8634058123378647646346) (lf 16175177963) (lf 10200834072)) (node (lf 15637881001) (lf 63228026183699) (lf 66528306077753) (lf 16107462768)) (node (lf 16443154611) (lf 119311441666201) (lf 3506479) (lf 13826023502)) (node (lf 680003) (lf 15101296856) (lf 3260777) (lf 128658296356966))) (node (node (lf 12416393365) (lf 12322848423588720623686) (lf 13577380161132188991536) (lf 131951596797976)) (node (lf 8633913991695749628042) (lf 6241853525) (lf 16443613405) (lf 126455514972206)) (node (lf 66524279136281) (lf 6107586635) (lf 3473729) (lf 16241279043)) (node (lf 1026937276964864194) (lf 1876195) (lf 3539313) (lf 1026937276964864194)))) (node (node (node (lf 109962438246537) (lf 7047094345) (lf 13282196222757368004680) (lf 3383707)) (node (lf 1859747) (lf 62127843385361) (lf 16443662563) (lf 16241623154)) (node (lf 132503030849709) (lf 1540282755513507910) (lf 3252619) (lf 105565599039546)) (node (lf 483371) (lf 121510733389981) (lf 3359063) (lf 131955757547606))) (node (node (lf 10035389090458612408328) (lf 58829979623499) (lf 1630362445917470762) (lf 113259361976336)) (node (lf 10846928735012479320070) (lf 132506252353681) (lf 2040039) (lf 14362001443)) (node (lf 32439284424723) (lf 53332287332377) (lf 3178789) (lf 113262583201856)) (node (lf 4362543153) (lf 1843297) (lf 3490145) (lf 133055940280416))) (node (node (lf 954862087519248530) (lf 6241787981) (lf 15906726061) (lf 102264782405656)) (node (lf 1342130966965346338) (lf 133605361361107) (lf 13872528070710125199416) (lf 16644333688)) (node (lf 1499191) (lf 136904298930377) (lf 3408183) (lf 14631329882)) (node (lf 1728707) (lf 63229100089443) (lf 3391851) (lf 131957099724906))) (node (node (lf 14765236372) (lf 14027448523) (lf 132507057856689) (lf 1335452)) (node (lf 129754184655018) (lf 14832804051) (lf 1933532) (lf 136351119769646)) (node (lf 106115288719529) (lf 120960977617098) (lf 3178821) (lf 117661569302606)) (node (lf 56630687899719) (lf 1892455) (lf 3506547) (lf 56630687899719))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fae32281190de1 0x1b923f6c3f308a5 0x18e23f7c1190236 0x1fbe3f78633022e) (w 0x1fc614883b704ed 0x1fce0e981d90809 0x1fd60488097080d 0x11ea3fbc22f03ed)) (q (w 0x187c2e547f98fde 0x1ff630885528ff7 0x1ffe3dc84150f81 0x1f9c3de83450ced) (w 0x15ee298857a9003 0x15d4401c6110c1d 0x201608d81c68aeb 0x1b821abc35703ed))) (q (q (w 0x16ea403c1b50366 0xf3c307c60f0c22 0x1372405c4e11013 0x1874285480d882a) (w 0x187c306480f8a66 0x204e30f85b89023 0x16e440ac61f0c39 0x20661e788178a16)) (q (w 0x192a40dc7fb0c19 0x151a40ec7d90542 0x78c05085850b6e 0x1742410c38b103f) (w 0x209620588238a5a 0x142c40ac8150c19 0x1572414c80d104f 0x92c1be48119022)))) (q (q (q (w 0x20b607581a29057 0x20be0ee81e1088d 0x17ba418c2650fed 0x20d630e88338c3e) (w 0x28241bc50b08f6 0x15c04245478a8e 0x20ee12683829073 0x150c41ec60b0bd1)) (q (w 0x160a41fc0a108a6 0x114e0f18453107a 0x150c28f856b0359 0x2ec08141ad8142) (w 0x150e0a681a28a3f 0x142a2b5c117038d 0x6e4372483d8c4e 0x6c40d987009083))) (q (q (w 0xecc1da87929087 0x1e541dc87a4908b 0x10543fc4845908a 0x211e06d81048ff3) (w 0x21260da81b10dc5 0xf3c26dc4db08f5 0x15cc2dc85ef038e 0x21360ba81629097)) (q (w 0x5422e5c8330b95 0x3ec27d484f82aa 0x1d0c1ca874490a3 0x215622b848490a7) (w 0xf5c1ec82fd1061 0x111a42bc3830702 0x61c05a485988ae 0x21761b083da90b7))))) (q (q (q (q (w 0x1bb242fc2ad07b5 0x194385486180ca 0x1b04008486380c6 0x219e01888658eb6) (w 0x21a637080370e11 0x1c1c35480310021 0x17042df486b8dc2 0x164a437c57910db)) (q (w 0xd8c27a45938be6 0x21ce15c83da90e3 0x155c2cac5c10b29 0x1a1c28b869290eb) (w 0x21e6295856090ef 0x1caa2d6c61f0b59 0x1d0a43dc71f0a2e 0x4243ec7a50a2e))) (q (q (w 0x4243fc75f0d8a 0x42440c73d0d62 0x42441c6c90ec6 0x7da442c7230d5a) (w 0xe9c1d188878552 0x222e1eb83db1113 0x221a107c20f0505 0xb9400848878726)) (q (w 0x188e311850a911b 0xe9c447c2a507b1 0xd841ad889183ee 0xe8c0fb48939116) (w 0x73244bc3a7112b 0x216a44cc4ff01fa 0x9141c1485b831a 0xd5a44ec39d1137)))) (q (q (q (w 0xdc3c0434d869a 0xef43c943578dde 0x224c3bf489f8776 0xee41dd87990eb6) (w 0x21fc01987809143 0x22961ca88569147 0x41c453c52d0aa9 0xff427d48a98aee)) (q (w 0xcc3c148ab87f6 0xcc00848ad9106 0x1d6c360877f115f 0x1e52458c8ad076a) (w 0x22c4459c3b7077a 0x22d603080651163 0x22de3c180370de1 0x1d02446c88d070d))) (q (q (w 0x1bb245cc745076a 0x22dc1da877f006e 0x22f615281f69177 0x1ea245fc7490e7e) (w 0xdf2460c7990772 0x1ea2461c1dd03be 0x1592462c7b70766 0xff427c48c78a5e)) (q (w 0xdf441888c987f6 0x168a465c39507b2 0x187c2cf45a38c22 0x17da466c60d0b3f) (w 0x422fbc47b0a62 0x1892467c7070d52 0x155628585550be6 0x14c42ac48d1820e)))))) (q (q (q (q (q (w 0x234e2d185908a63 0x1e8a46ac11d0399 0x235e3a0870b02ea 0x1c7246cc39d03ed) (w 0x236e387870b0666 0xc7c46ec59f0b71 0x1d140ba87c091bf 0x16fc1e648e18e1e)) (q (w 0x47405a48e38a5e 0x239e464885691cb 0x216c0dd811d0dc5 0x23a6356872f0e02) (w 0x23ae3cc86c10169 0x68a476c57f03c5 0x216a477c09b013a 0x152242dc8ef1156))) (q (q (w 0x1b92293c0a10a4e 0x1c0c44081bb0062 0x484472454980c2 0x23be030801091cb) (w 0x1c9a478c7070d52 0x2202479c72b076a 0xc437548f58066 0x23d439f48f78066)) (q (w 0x23e60dd86e491eb 0x23ee39f8703006e 0x23ec0da81b310d1 0x23f61f3844891f7) (w 0x163247fc3950701 0x240e2dc89018c3e 0x16842d7c61b0b5d 0x241e2e78408920b)))) (q (q (q (w 0x1d4a484c5110f45 0xf62485c50d0a2a 0x7dc486c8970566 0x243e39e87490e9e) (w 0x1f02483c52b120d 0x1d4a488c50d0a26 0x1f02489c7450a1e 0x244e48985170a22)) (q (w 0x2456387850f0e39 0x1edc37888e50399 0x1ff42b048e58d92 0x245e09681cc8ffb) (w 0x164248cc1db0425 0xb4c3d5491b8c22 0x247e20a8408923b 0x69a490c5cb08f5))) (q (q (w 0x1ba4008492381d2 0x1af400849258d4a 0xf7c3dd49278eae 0x1ee428787dc9253) (w 0x121c11884309257 0x1704313492d8912 0x1ef428787e68c4f 0x8d424549119222)) (q (w 0x14b42f8492f845e 0x1bb419986fe9263 0xaac21282369267 0x66406881cc926b) (w 0x56c2748197126f 0x187e30f85dc832f 0x24e605480af0331 0x4f40a081a50e55))))) (q (q (q (q (w 0x24f608a81c69277 0x24fe11c82cb070d 0x121a4a0c6110bf5 0x2bc0ca4943889e) (w 0x99c12a41958152 0xdc4a2c381070e 0x6924a3c10106ae 0x69c39349498296)) (q (w 0x2ec3d5494b81b6 0x186c2af494d8e1a 0x4f40d1494f8bf2 0x254e30783d092a3) (w 0x25560ee81df070d 0x424abc60d09c5 0x12243f2495980d6 0x132c26387da92b7))) (q (q (w 0x1e6c26287a092bb 0x5540d2495d92ba 0x2586019895892bf 0x36c09e81ab0e4d) (w 0x1574084816301b2 0x58a4b1c5090a9e 0x259e08489658ffa 0x25a6284814101b6)) (q (w 0x174424e83170815 0x158c294852d0bf2 0x4f40d243178abe 0x1e0c1dd87a492d7) (w 0x25be30b851892db 0x25c605080050a7e 0x59a4b9c4a909c1 0x25d62a9852b0ac2)))) (q (q (q (w 0x1c944bbc02d0c6d 0x25ee1a284e092f3 0x22cc0d2814f1159 0x186c2fc414f898e) (w 0x220c172894492fb 0xeec45980310f4a 0x1d8c45b86f104e6 0x249c1728946916f)) (q (w 0xd5e47b83570dd6 0x17e4294855f02c9 0x204427049458a12 0x251424d831502ca) (w 0x1c9a18ac5090a0a 0x4224a2c3b5034a 0x5dc336494781b6 0x253c0b4497f916a))) (q (q (w 0x1c3a4a7c5090932 0x12f43df84c31276 0x17e430d85cc9303 0xc5e18b81688b9b) (w 0x4224bfc97f0f81 0x1d5c1ab49838aa2 0x261645a866886af 0x261e3ee84cb0f45)) (q (w 0x262625f84c10f35 0x5044a24987930e 0xcc4328051129e 0x25161da83b70efe) (w 0x253e3f181750e99 0x262e25e84c10f41 0x262c3f484c70f45 0x1c2c26487a0931b))))))) (q (q (q (q (q (q (w 0x133c263871a931f 0x1464002498f931e 0x1a400845198a36 0x59c40884e28a37) (w 0x264630d85509023 0x19ea4c9c0510349 0x1bfa4cac17302ea 0x1b924cbc73901b6)) (q (w 0x1c224ccc6e102ea 0x1e024cdc70f076e 0x25b64b683b3076e 0x4224cec2ab03ed) (w 0x13043c8499f8176 0x92c44649a18efe 0x25ee0bb897a911b 0x25ea4d1c0550349))) (q (q (w 0x102a4a9c34512a6 0xfdc1f549a58176 0x14b42b149a7813e 0x259609e89649353) (w 0x26ae139806b1159 0xb024d6c44f0891 0x26be24384890462 0x26c601080230899)) (q (w 0x26ce3c183b50efd 0x26d645988450496 0x1a324dbc175038d 0x26ee1c089b98742) (w 0x1414150811908f5 0x26fe20a84e2937b 0x7741db86bd12b1 0x1af64da824b04a2)))) (q (q (q (w 0x13ea4e0c4570891 0x20cc2c649c3894e 0x15de29685768b1b 0x94435e86c912b1) (w 0x26d235ec9b503ba 0x20ce35e896d1356 0x20cc1d986c512b1 0x77435e896d049e)) (q (w 0x129c27c46bd936a 0x15de2bb85f08d8b 0x13e2419c4a709f9 0xcc44649b588ae) (w 0x1c3c26187c0911b 0x130c260870a938b 0x1e8c267871c938f 0x27264e283b5138e))) (q (q (w 0x272e39e81750ef9 0x113404d802112b1 0x273626384cb134e 0x19b24e7c1410939) (w 0x2746387817900c6 0x274e25f84bd07d5 0x275626484cd07d5 0xfaa4ebc1710395)) (q (w 0x25824ecc09f03c2 0x25b41d9875f0136 0x132c26389d9089a 0x26ac35e88c5108a) (w 0x1132462c84512da 0x131c44689a70136 0x22361c381df0996 0x23624d5c3990705))))) (q (q (q (q (w 0x27661be88d98732 0x276e3b183b70ead 0x267a4d9c8b31365 0x27344d9499f8a12) (w 0xe1a4e6c6bd13b6 0x273444688b100a6 0x214235ec8c50d7a 0x12ea446c0af0976)) (q (w 0xe841c048b1860e 0x25a605d8968918b 0x1b124e6c9910bf1 0x277624b89db889e) (w 0x69c1cc888d01e5 0x17cc2f1488d8702 0x26a64d485d08bc7 0x177a4efc44f09f5))) (q (q (w 0x27862af861b8c36 0xb7e1cc82df06f9 0x9b41be84a109f1 0xb7e16f81f7073a) (w 0x13f24f1c8d90705 0x5fc0e449e58602 0x13141f484a493cf 0x27ae240846893d3)) (q (w 0x27b64c383df1319 0x17824f7c44f09fd 0x10f42fdc5fb0c22 0xb2c22789f1892e) (w 0xe0c1c084ff0472 0x27b405d894493e7 0x1e544e48987131a 0x22cc45d86bd0f3a)))) (q (q (q (w 0x27d62128484928b 0x83421283ed0821 0x2dc05d879b098a 0xa84299879f12c6) (w 0x25ec0bb89530c1a 0x1e7445988bb0a0a 0x1e5404486c10d7a 0x25144d9802d0c82)) (q (w 0x1d6c3cc88d90712 0x146c3854953908a 0x1d6c01986c112a6 0x24d43cd49539366) (w 0x27cc00e846907be 0x7dc1b480ab015e 0xb9c17084bb0f42 0xe0427f84fd0502))) (q (q (w 0x251426989530706 0xb43cc86bd0f3a 0xcc3608011113a 0x1c44d988450eb6) (w 0x740678410928b 0x25c200ec935084a 0x16e429989630172 0x743cf82a107a2)) (q (w 0xe241cc88d906d2 0x22cc45d850509fa 0x1afc3ac87970f3a 0x211401980110086) (w 0xb4320808900e2 0x251425f84a71366 0x13141f68795068a 0x1b043ad86bd0f32)))))) (q (q (q (q (q (w 0x1e6c266870b02ee 0x8344f1401d930e 0x1e643cd801d0502 0x76422875b1366) (w 0x21141c183a10d1d 0xa064c885de819f 0xf462848443020a 0x22cc45d80d91295)) (q (w 0x26f249ac6bd0f3a 0x27b429984150bde 0x46408283d10a9e 0x25944f4454f8a12) (w 0xb9c0bb80bb133e 0x27b41ef87a1131e 0x22cc45d88450a12 0x443cc86bd0f3a))) (q (q (w 0x1d6c4d980330d82 0x24d400e8945094e 0x25160b881c88d83 0x267c4e4834509c6) (w 0x14a4209860d0aa2 0x177c24588b90a66 0x110c08981150bba 0x153c3cf86c107a2)) (q (w 0x33c11c827f126a 0x1e743ca8505003a 0x190445988bb0d7a 0x764c289b3005a) (w 0x22bc4cd40cf80d6 0x1caa1e8c7070d52 0xcc0d38725076e 0x6ac356454f8022)))) (q (q (q (w 0xecc45145dd813a 0x1aa64b68273115a 0x69c2ee87230a9d 0x177622784848a9f) (w 0x54a356c30b09fd 0x3dc07981a5015e 0x131c267809b0042 0x1aa44aa80108d83)) (q (w 0x8c19383869147 0x5dc45a8658915f 0x1b4c36786db12d2 0x153c45788a30dbe) (w 0x33c1e886a90d82 0x130426786bd0202 0x33e00e84c70996 0x25621e8c6170b35))) (q (q (w 0xdc2a7c6a50dd2 0xecc1db835711ee 0x1af400e80cf116e 0x36c4ba899e803b) (w 0x13444bf814f11e6 0xed435e87bb0a12 0x22ec05d815f07fe 0x33e00e83bd0626)) (q (w 0x26043df83df062d 0x142405d80cf097a 0x1eec1de83131176 0x33e35e801d076a) (w 0x1c3a0a7c4130809 0x26cc01980cf0a36 0xc4c1da87630d92 0x185c2c540cf803a))))) (q (q (q (q (w 0x6940a088f2862f 0xe1c1658055093a 0x1af43dd84430472 0xcc3b186c90022) (w 0x1c3c18988451366 0x1ee426287bf099a 0x177c00e83b5019e 0x15444643578bf2)) (q (w 0x4043db86bd034a 0x12fc26283bd1176 0xcc3b186c90022 0x1ee418988451366) (w 0x162e00e83b5019e 0x23cc2cdc14102c9 0x14ac2b085df8b16 0x13143df85090aa6))) (q (q (w 0x1c3c18984bf12fe 0xed406787b9099a 0x86c20e45f9803a 0x18342d384e3063a) (w 0x1474299852f0baa 0x5942a0855d0aca 0x19b4248833b0142 0x46449d88b5062a)) (q (w 0x14141ab85f9020a 0x1b1c1de88bb0a12 0x1efc01686450f6a 0x12fc4bf87c1098a) (w 0x133438783131366 0x741da80cf0f72 0x36c2c588f2862b 0xef445d86bd0f76)))) (q (q (q (w 0xc7600e83b50626 0xc54294855f0bbd 0x1c3c3df897f063a 0x1ee426684c5097e) (w 0x7418983b5019e 0xe44443401d8a12 0xc561eb83db019f 0x249218ec2ad07a9)) (q (w 0x14144024357806e 0x12d427e451d8a12 0x14be08984788a53 0x159637d81150c9d) (w 0x15922c5c101022e 0x14144df45658fde 0x17e605b81668bbf 0x1d4a354c0d90355))) (q (q (w 0x18442e746bd82ee 0x1cf415488be8d83 0xe4c0fb46c98e7e 0x211618281f6900b) (w 0xe0a443c20b0505 0x99c1c0488d8726 0x101c21c84769147 0x35421844398206)) (q (w 0x7da457c4850912 0x7da459c349069e 0x214c1c048b586be 0x206e40d8406916f) (w 0x201245cc3bf10a5 0x69438f48bb8722 0x23ce19d84e0917f 0x23de3a583df0e99)))))))) (q (q (q (q (q (q (q (w 0x10f249ac2e30701 0x26a40b3493b93ba 0x174421c494b8812 0x14ac29685ef0aa6) (w 0x15742b085630a66 0x14140bb841502ce 0x10e608c80bb0a12 0x14ae1c088b90039)) (q (w 0x14b6358873d12c1 0x1cfc1dd852b0e85 0x1102295c3270a5a 0xed445b452d8bc6) (w 0x14ac3a083b90e86 0x14cc029806e8a67 0x1cf412688ef0a36 0x1d0c1de873f0d62))) (q (q (w 0x146e29587410772 0x146c3a188530705 0x14ac3a083b9076a 0x14ae09d81cc8a37) (w 0xa0a299c2a91179 0x2ec3b6455d855a 0x133c26587070ac3 0x15662fb85588ba3)) (q (w 0x1df43b68107082a 0xa1426084cb0ba2 0x15743ba81190506 0xb431e8037124a) (w 0x76c3af83b90eb6 0x1424282800b001e 0x199432c80108ba3 0x17460ee85d08bef)))) (q (q (q (w 0x19663c383bb0f51 0x14ae05580af0a55 0x78c002896f0afd 0x1ac609f89708aff) (w 0x248420348b78172 0x1eca45cc4150176 0x22e245ec7910776 0x28c00848b98a0a)) (q (w 0x21fc1dd89268147 0x72c06881989243 0xae40fb4953839a 0x1c341dd870892b3) (w 0x199c1dd866a92c3 0xf6c13583d692c7 0x7ac0f8836b12cb 0x1e041dc877e92d3))) (q (q (w 0x1040e6489f913e 0x1e641de87868083 0x249c1de886492db 0x25d60c181ca92df) (w 0x25fe1ec822f07ad 0xc1c27c4981872a 0x1d6c1de8756930b 0x77c1c385d09323)) (q (w 0xee437745d183ba 0xee4335499b8dda 0xfdc1f4499f8cd2 0x26a615083ce87d3) (w 0x6922fac5c10be9 0x3bc0d349b3829a 0x26fe1258282937b 0xe1a4e4c39509f9))))) (q (q (q (q (w 0xad41ec48a39146 0x142c40a84e093bb 0x27a640b83ca902b 0x142c1bc85af0c41) (w 0x131c26583ea93db 0x27ce11d857e87d7 0x27de20984a709b9 0x122a4fcc133090d)) (q (w 0x23741e749fb8846 0xb342bf48dd863e 0xd6c0fb42d585aa 0x104c24549fd86c2) (w 0x71c271811313ff 0xd6445a4a0182f2 0x25661598958916b 0x10541a2880909c5))) (q (q (w 0x125c2e085fe9013 0x11742234a038b62 0x16fa503c247140b 0x240c13b45bf8bea) (w 0x231c2d345f5879e 0x1bea504c165118f 0x11d2505c50d08ae 0xa341e74a0d8522)) (q (w 0x142c31385a6941f 0x1886310850a8c4f 0x78a508c30509f9 0x115c16445878b0e) (w 0xa0c0f883bf005a 0x138a509c6e90426 0x23bc32d833b02ee 0x184c26486e10066)))) (q (q (q (w 0x105423a85f10be6 0x284c378855d0df6 0xa0c14284bd0dfe 0x1a9426386ed0426) (w 0x23be37b844f0dd2 0x187630e8813078d 0xa4423a85cb0809 0x17042d345cb882a)) (q (w 0x180c255880c8b4f 0x17142f986170c26 0x172c23a83e50be2 0x1b9c37d84150522) (w 0x113c21a86f30d46 0x123c499845705e2 0x172e37f86ed0402 0x26622f8c89709f9))) (q (q (w 0x17c22f9c1710396 0x1bc425886e90dea 0x1bac26384bd0b96 0x1a022e5c6f711de) (w 0x13418885f1875a 0x8c37486a50022 0x11142588a11094a 0x15f42b3404d8b96)) (q (w 0x142c0b286290623 0x27a22b3c177088b 0x16fc1e345cb8116 0x35c0e7461388ea) (w 0x204e099848b0d4b 0x1bfa026c4c50099 0x1360268a0b097a 0xa0a477c02d0c65)))))) (q (q (q (q (q (w 0x11740fb42138426 0x1bd4374804d1417 0x20d641a850a809b 0x7dc18082ff09f9) (w 0x13437486f508ba 0x16142db8606809b 0x1012509c1e30956 0x168c18d4a15882a)) (q (w 0x78a50cc5bb142f 0x12bc27d45838b06 0x287625784f89437 0x78a50fc2470425) (w 0x225c27f45858b0a 0xf1c30784dc9443 0x13fc27d8389094e 0x289621084049447))) (q (q (w 0x142a513c08d11dd 0xc4c430461d8c3a 0x16c62e085b09453 0x170637b88290df5) (w 0x13e2515c1b70dc5 0xb41644a2d8732 0x173e48d85ce8593 0x12c448dc3a309f1)) (q (w 0xf6418283da945f 0x1a9609986a49463 0x9da519c89709f1 0x8043f84a358402) (w 0x108e2118484946f 0x13437486f51441 0x288608981cc809b 0x269a51cc2491119)))) (q (q (q (w 0x27c1f449a783c2 0x31e04c80c687d3 0x12ea174c1df05d1 0x27c1f644bb87fa) (w 0x8460ed821087db 0xbb20a9c09d02a5 0x26c07842ed83be 0x3d604d80f481e3)) (q (w 0x94a079c09b01e5 0x77c175425383ba 0xbbe0ef82ee85d7 0x542064c0990191) (w 0x26c07b4151813a 0x95e0ee825681ef 0x952234c3fb08d1 0x774418425583ba))) (q (q (w 0x10be1fc842e9063 0x10c2219c3f90865 0x274427443187f2 0x15960de8564909f) (w 0x22c21abc03306ad 0x27c4e948b187fa 0x275604f89d493a7 0x20321f5c09f07d5)) (q (w 0xfc420e480d8a1a 0x12ae1fa84aa883b 0x37a121c1d50485 0xfc420f40df8126) (w 0x10861f88420883f 0x512256c3f50959 0x24405f4145812a 0x11561f98454817f))))) (q (q (q (q (w 0xb6216dc1d705b5 0x24c06e42d983ae 0x8260e9820881bb 0xf821f1c09707c5) (w 0x25c1f243e1812e 0x25ee287897a87cb 0x21324f5c3fb13d5 0x604474484d8366)) (q (w 0x26a628989a891d3 0x237251dc09312e1 0x7544f948dd876a 0x17d61db85f493e7) (w 0x184a16ac1d705a9 0x143c40446138a26 0x212e288884a9013 0x12511c50f1445))) (q (q (w 0x149400245238a46 0x1629080048a4b 0x28200bc535002d 0x150405045218a7e) (w 0x2862a280a08a6b 0x142a0f1c58103c5 0x1894285453f8c52 0x14f6308853c8a17)) (q (w 0x171200bc57d002d 0x185c2a645418c2e 0x153630c855a8a8b 0x78a29ac6190a69) (w 0x182c2c141e38c32 0x15f62f685d68ab7 0x282002c5ed0009 0x16dc29b40a18bda)))) (q (q (q (w 0x16062db85b48a6f 0x1612291c5b70a45 0x15c429245838b6e 0x26604c80108a4b) (w 0x42053c0a70021 0x23c008409f813e 0x26e04d8010811f 0x4204ec09d0021)) (q (w 0x1adc00840a5814a 0x161636580108ae3 0x422dac6cf0021 0x1b5c00845b78db6) (w 0x175e33f80108b8b 0x422f6c6df0021 0x18c4008460b8da6 0x2600480b48023))) (q (q (w 0x2d2006c00d0169 0x7641f140b58d72 0xf860ec83e087c7 0xf8a1f2c1d907c9) (w 0xfbc1f043e387de 0xf961f783e487c3 0xfb2308c1e107d1 0x7844e943ed87ee)) (q (w 0x18660f089d48c2f 0x27a1f5c1e107d5 0x1ad4047409f83c2 0x15c60e88570811f) (w 0x2d22c2c7670b09 0x9b44f540b58ed2 0x16d63b685b48c4b 0x17122dbc7790b6d))))))) (q (q (q (q (q (q (w 0x1a2c2eb45c58eea 0x17b63be85ec8baf 0x42305c7710c15 0x14343fc40118c7a) (w 0xcdc19685828c53 0x19fe1208a348c63 0x1baa2c7c5af0b1d 0x60c37046b78cfe)) (q (w 0x213a35cc1b70dca 0x2404e416b82d6 0xa1415286b68d97 0x1b3e13784888d6f) (w 0x207a369c46109fd 0x203c2b944198832 0x1bd437488968daf 0x1b7e1d386d28db7))) (q (q (w 0xc6a3b4c2650705 0x84a3fcc4e1119a 0x1bd444a484f848a 0x12c427e48958dd2) (w 0x1bd40fb889713a7 0x168c18f49d58dd2 0x1bac2c8820113d7 0xf6419482a50d6e)) (q (w 0x1bb437b86db12ca 0x1bbc263899b13aa 0x22ba026c04d0df2 0x99416f46b788c2) (w 0xe4c1ec86f50dd2 0x95a026c9d5009a 0x1b6e14182df8046 0x266e10181fb0afd)))) (q (q (q (w 0x27724eac5250b91 0x840794a358752 0x28fe36b81c6947b 0x15d60e3857509c5) (w 0x122424281130826 0x2400689249483 0x6340c3812d1487 0x291637a81cb039a)) (q (w 0x13fa523c26d09fd 0xb2c1c04a4984d2 0x136262804c9497 0x125c526c9410b21) (w 0x2946102827a949f 0x1bd40c4818f1485 0x1b8c42486b894a7 0x295616f82128d73))) (q (q (w 0x20252bc85b0395 0x13f4340830f861e 0x14be227852e94b3 0x1ba437a8a5903ed) (w 0x1a44924895912a 0x2976089894494b7 0x27ca3fcc1770ff1 0x17620fdc20303f6)) (q (w 0x20cc2704a5f8b06 0x1072530c59f0c1a 0x1692531c5350baa 0xc6421e8a658bc6) (w 0xb4c120820107be 0x29a6125838294cf 0xe0a535c2fd0701 0x11ea536c2770472))))) (q (q (q (q (w 0x5c426b81cf0226 0x13742f7860d09c6 0x12d427c4a6f8c1a 0x71c2bb847a94e3) (w 0x280e50183788aef 0x13f2539c4130909 0x99c2234a758712 0x29e61c484fe94ef)) (q (w 0x290a53dc4550879 0x27ac3114a438dea 0x1bdc37689eb8402 0x1bac37e84c5098e) (w 0xb4c50b862294fb 0x29fe12089ec942f 0xdd4540c29104f1 0x13fa541c83d0b2a))) (q (q (w 0xa4430e4a8588ae 0x2a1e20e84dc8c3b 0x188c40183df0922 0x156c2ea85e914f6) (w 0x90453f82d103c6 0xc6a248c6210c36 0x29ee37685e985a6 0x1be412083df0879)) (q (w 0x1bdc544c44f08ae 0x285c37684cb14f2 0x188430d8a830df6 0x138a541c6eb0de2) (w 0x133409b84131332 0x115c4578489090a 0xa4c24886330df2 0xf1c142828d050e)))) (q (q (q (w 0x188c41e880310da 0x1bec37386f30dea 0x29f454186ff0c3a 0x266637786eb0de2) (w 0x165453ec24104f1 0x125a541c291107a 0x160c2e383e106ee 0x10545418a810476)) (q (w 0x1b9c379847509aa 0x188c4a0833d0682 0x203c2f7883d0b2a 0xebc0fb43778522) (w 0x2a2e27f8a83875a 0x2a3637a86e90d02 0x29621bbc377089e 0x1ba423081f70be2))) (q (q (w 0xddc37d8a8d0dea 0xdde37f86ef0dd6 0x296637e84c71265 0xdde378899906ee) (w 0x13724ccc5270bd5 0xa1424284131386 0x188c4368803078e 0xc144c24a8d907a)) (q (w 0xf061e08278930b 0xf1c14682870921 0x28a6514865a8923 0xdbc1df827306ed) (w 0x28a61a28a2886ef 0x2a3e37f861d1266 0x854547838d1041 0x1a8c37386f306ee)))))) (q (q (q (q (q (w 0xd14430865a86ef 0x2a32410c6ff0666 0x104c2ee4a8d88ae 0x2a3424886f88bbb) (w 0x1bcc41e886d1042 0xddc37d86ff0dce 0x20860ab81a48923 0x18cc546c1370399)) (q (w 0x2a3e04580890dca 0x115c37c82410781 0x124441e859514f2 0x1bda1e0c3770df6) (w 0x29ec27f8a890996 0x20f431085a70c36 0xddc37d84910712 0xf0652c83778782))) (q (q (w 0x1212248c4c70df9 0x121a52cc22d0452 0x122a53dc4890462 0xddc2484a89826e) (w 0x13144f586f68923 0x124437683770dfa 0xf9c22343778782 0x12461c480828783)) (q (w 0x9da4f5c4ab09b9 0xe3a548c25f04b6 0xb622adc55b0b66 0x12624c84970092) (w 0xb6622c8249088d 0x114a121c24304ed 0x105423a845384c6 0x98c12d843c8b67)))) (q (q (q (w 0xe04165831a9527 0x2a5e1d08680952b 0x13ea54cc5270bb5 0x23641c04a9b88ae) (w 0x2a7e1d08082953b 0xddc550c6ef0d02 0x2a8e128838286ef 0x12ea552c8d909fd)) (q (w 0x51c0d24aa782ae 0x286650c83ca9553 0x2152555ca730809 0x71a556c22f046a) (w 0x25641ec4aaf8ae6 0x2ace10083189563 0xf5a55ac9a305d5 0x225255bcab10692))) (q (q (w 0x2ae64bf83d9148e 0x27ca55dcaad10e5 0xeac3404abd8406 0xddc3788ab9157f) (w 0x25ce4b9881e86ef 0x13fc55cc2690705 0x2b0e12a83829583 0x2b161c082eb000e)) (q (w 0x17e03c804b00bd 0x1822563c8331029 0xb2c1904ac98a4e 0x8e413c4acb8702) (w 0x44c4a14acd8706 0xe7c1cd81f69287 0x9c04486328737 0x1bb4430854f0cb6))))) (q (q (q (q (w 0x153e25f8376873f 0x90e121831711d9 0x2b3218bc4c10dd9 0x164c54286fb0522) (w 0x20f2430c6ef0a16 0x6440e548e391c6 0x1bc454b8860959b 0x8e449d48618dde)) (q (w 0x24ee1c083830596 0x24ea567c223103d 0x188c31089410c36 0x1bf42a786f707be) (w 0x2a5c43086ef0df2 0x168c56548618dde 0x10a40fb4acb8b22 0xd541a581f695a3))) (q (q (w 0x2b560c881ce95a7 0x1fde182826b0fed 0x13fa22cc4590909 0x282c27f4ad788be) (w 0x119e23384fe9417 0x13f2124c2491409 0x8045364a05896e 0x151406e4a6d8dda)) (q (w 0x250424b40dd8a42 0x13045624ad98c46 0x29b41008aca95b7 0xa1437684bf0dee) (w 0x1bbc1bb839507aa 0x29b61bb84c110c2 0x29b445a83931581 0x1bd437486ef10c2)))) (q (q (q (w 0x117427f439386ee 0xb4c100832090c3 0x20f42d38377062e 0x153c37b86fd0726) (w 0xe4e25b8a42862f 0x22522a7c0f90271 0x2152536c1ed03e2 0x113c53c4ac192b2)) (q (w 0x2b2e5028a4294f3 0x1162559c2d31565 0x189c559445992b2 0x2b7622f84fa8c4f) (w 0x13ea56fc12f0919 0x12f418b4ae188c6 0x1504290431786ee 0x2afc1ea437787ca))) (q (q (w 0x2b960aa81a295c7 0x7da573c08911dd 0xa141b2835d109e 0x16e457383c70cb6) (w 0x1bd4374880f13d2 0xd7619483170dd6 0x2b9e141822b0425 0xe7a574c2fd1055)) (q (w 0x291a1cfc9e90626 0x1fdc27e4aeb8fee 0x2bbe18384fc95db 0x1bb450b835d0ddd) (w 0x1bf437884bf0982 0x3ec078435d8652 0x2bce20b881e95e3 0xc8257ac4b509f5))))))))) (q (q (q (q (q (q (q (q (w 0x125a57bc28303f2 0x12d40fb4af9895a 0x2bf651386e495f7 0x20aa57fc4b709f5) (w 0xc6a415c30b0602 0x14a40fb4b01866a 0x236453881f69607 0x2bde11c8af694e3)) (q (w 0x203c2dc8a270799 0xde2513c3170dd6 0x18842d185af15ee 0xb4c18b86eb0c46) (w 0x73a57bc4c10dda 0x8e40c884470a5e 0xcd437283790cb6 0x285c51385af1262))) (q (q (w 0xb4c37d86210a16 0x2c04566865a8a5f 0x289e1e685b90b3e 0x1e40e780d3003d) (w 0x1a0432d805b0322 0x13043768a270112 0x8e442c405b8c66 0xf342dc85ad06f2)) (q (w 0x7dc02d86e5011a 0xac415382ab0c66 0x1ba457b82850a5e 0x1bd430b83170dd6) (w 0x16e26086ed05a6 0x23b428c82070641 0x12741bc8143047e 0x25042d783310656)))) (q (q (q (w 0x188c3108a170b46 0xb4c02d86f907be 0x1bdc35186e70de6 0x1bb426186e1097e) (w 0x16fc23c405b8982 0xe6e1cd838281a7 0x1bc41ae805b1541 0xc14574405b8dfa)) (q (w 0x14be2cf831886bb 0x207a2d6c60f0795 0xa6c14b860f8952 0x1b9c37986fb0b82) (w 0x78c2c445c18d46 0x285e4eb86e48b13 0xe7a513c297103d 0x16c37f86f11452))) (q (q (w 0x236441589b4873f 0x13342f989729057 0xf1c2e082970536 0x1bec40785b90c1a) (w 0x170635186e70de6 0x2a3c32d8a4515f9 0x170440b83cb0be7 0x1bfc37e83170dd6)) (q (w 0x1bc402d839f1266 0xe7e133884480b7 0x221a2e0c2a71339 0x7ac50f46a38556) (w 0x2ab44c281f68de7 0xb7c107481788ae 0x221e21389f8908b 0xc5c37582a111dd))))) (q (q (q (q (w 0x113c51148ef8df6 0x1bec20a88ef0c26 0x131c49984c50dee 0x27a2309c4bd0dfe) (w 0x17cc25e84c71266 0xc5c375805b0c26 0x167c2f4405b8de2 0x181a2f9c3cb0b72)) (q (w 0xe2453446138b06 0xb86170838091df 0x1baa173c2e70701 0xc2403f4973805a) (w 0x26761c48a4a8613 0x2062065c0cb018d 0x13c03f4a1f850a 0x288e0f88468809f))) (q (q (w 0xf3c2718473038d 0x203c43688030ae6 0x69a239c83d0c46 0x16fc23d4a2981f6) (w 0xc622dfc2a11352 0x12443404a4585a6 0x72a02dc05b1543 0x24141904ae9831a)) (q (w 0x223445a4af786f2 0x282e44b8a0a95fb 0x16c536853307b1 0x1ba437a83170dd6) (w 0x2c141c489ec960b 0x1bb414182d30472 0x14cc505834f0456 0x1bd418b86eb14da)))) (q (q (q (w 0x27b637e805b0dd2 0x2242582c89707b1 0x1bd418b86eb14da 0x1b6a448c05b0dd2) (w 0x22440f58b078456 0x16c536853313da 0x1ba437a83170dd6 0x13bc28148918dde)) (q (w 0x1b6a4f6c461090a 0x2c260f5822b155a 0x29b4299889115c5 0x1ba437a83170dd6) (w 0x1324370489180b6 0x196c1af86ff02ee 0x138a585c04d06c2 0x10545858827904e))) (q (q (w 0xca437d84c50dee 0x2244026835f0dfe 0x29b42998ae300b6 0x1ba437a83170dd6) (w 0x205c5834b0b80b6 0x2c2c5718b0d83d6 0x29b42998891009a 0xc5c37586e90dea)) (q (w 0xe541ec404d80b6 0x29b4299804d1123 0x1bac02d86e90dea 0x13bc27d404d862e) (w 0xc5e42a845700b7 0x2b2a536c4ef09f9 0x121424584630266 0x9bc27d4a6d94da)))))) (q (q (q (q (q (w 0x1ba411a84ef03ee 0x1bda565c3050dea 0x2b4c37684bf14ce 0x2b2c242844f08c2) (w 0xca418b86f914da 0x145c37286f50dd2 0x144c37d850f0dfe 0x13f42308afa95c7)) (q (w 0x1ba421484ff15f7 0x12dc27a4b0b8dea 0x118c0998a531486 0xe4a587c4850916) (w 0x12241c9c4fb025a 0x2c4e52981c89623 0x10ac588846308fe 0x12f437e4b0f961e))) (q (q (w 0x145c3728b0f15c6 0x144c37d850f0dfe 0x13ec18581f695c7 0x8c423e8b0b04d6) (w 0xe4a585c6f50dd2 0x2c4a1c9c48713f2 0x2c2c1c9848108c6 0x145c37286eb15c6)) (q (w 0x144c37d850f0dfe 0x225a1c9c6ef0de2 0x27e61ed83d906be 0x1bfc1c986f50dd2) (w 0x22d2571c04d0a1a 0x2bae37a86e915d6 0x2b8c5758abf07ad 0xe4c37d850d0dfe)))) (q (q (q (w 0x12cc27e4ae3809a 0x2c2e55f83d895d7 0xe4a588c4b309f5 0x2bba585c04d1616) (w 0x1bd437489590746 0x2c562ca85e49627 0x25641d18b1307ad 0x1bd43748ae31616)) (q (w 0x59a1c9c04d0726 0xe8c27f4ae38622 0x7dc13784849617 0x1ba45868acb1627) (w 0x1b9453683050dea 0x1bec28786ff0a2e 0x1fdc5814b0d8a26 0x1ba458682a70556))) (q (q (w 0x1bec28786ff0dea 0x17c427e4b0d8a26 0xa9c15581f7096a 0x1bfc37d8b0d161e) (w 0x145c28785130dca 0xe4c02686f50dd2 0x22d444b888e8be3 0x1bd4374888f86be)) (q (w 0x2c362f886f10726 0x1bec58bc2ad07b1 0x2c3437f83930a1a 0x225c2f886f1009a) (w 0x143437d82ad1612 0x1bd43748b0d0dfe 0x17c43788393009a 0xe4c37486f51116))))) (q (q (q (q (w 0x237a1c9c5f10de2 0xa4c37b83c90402 0xca45448633097e 0xd5437685170dca) (w 0x1bfc1b2865b151e 0x2b2c28986fb0a1e 0x1ba4536838911b2 0x1bfc28b86e50dea)) (q (w 0xd5628986fb0a1e 0x11841b2ca6b03ed 0x8bc3fb83c989fe 0x1ba428986fb06aa) (w 0x1bac1c9804d0dea 0x15602a82ea86ab 0xe5437a86e90791 0xd5444886f08793))) (q (q (w 0x1da445a45f18726 0xf2428686fa8ed3 0x17c411787690dfe 0x1ba41aa86f1072a) (w 0xd561c9804d0dea 0x1b9437d8a9714d9 0x226a1e4c5170a26 0x1bc445a85f1872a)) (q (w 0x13437a86e90792 0x22d21e4c3550726 0x2bbc0fb4769854a 0x144c37d82a71137) (w 0x8bc3fb87690de2 0x13437a86e90792 0xe5458b43c986aa 0x143437886fb11bf)))) (q (q (q (w 0xd541e486ff0a1e 0x1bea1aac393009a 0x144c37286ff161e 0xf521e4c5170a1e) (w 0x2b6a536c6f1072a 0x12d427f846108ae 0xe4c54b84fd095e 0x1bc402685130df6)) (q (w 0x2a3e1ca83d69513 0x2a2454bc3550726 0x2b2e25a89c89513 0x1bfc2878a970de1) (w 0x2c0a544c04d1512 0xa9c1558a9791b2 0x1ba428983c90df6 0x29b653683c98dea))) (q (q (w 0x14cc15483911605 0xf243788a6d054a 0xc721e4c6f50dd2 0x1bc437d8a6d872a) (w 0xf2437f850f0a1a 0x1341c983551512 0xd560ad81ca809b 0x13ea1c9c0fd09f5)) (q (w 0x34c4d443c982b6 0x8e451b40d38542 0x2b6e1f284049513 0x37e290854501bd) (w 0x19722a2c1790e39 0x236c586c34500ca 0x6aa587c3bf0e3a 0xe940fb4b1781de))))))) (q (q (q (q (q (q (w 0x3ac0d34b198752 0x3400488ce9637 0xea43414b1d8e26 0x2c861498634963f) (w 0x442065c10d0195 0xc1c576410d824e 0x2c8e17e82e895db 0x732402c3051009)) (q (w 0x116445a4b25824e 0x12942684b2786b2 0x167c4ab43e987d2 0x17d614985f492af) (w 0x94a594cac90955 0x2cae226844904d2 0xda61b481ed06d9 0xf621b6c61313d5))) (q (q (w 0x6340e74613855e 0x72a596c13113d7 0x4ac0e64b2f830e 0x12fc26588da9663) (w 0xcd44e3871c9667 0x10542ba4b35868a 0x3f427f4575822e 0x2ce60618110966f)) (q (w 0x1b84434802b1641 0x2cee01687089643 0x2cf615082910c6a 0x2cfe0c3818d1639) (w 0x2d0625083010975 0x59a555c8231555 0x173424b4b4393c2 0x2d164f784788b9b)))) (q (q (q (w 0x24b25a3c0510139 0x4125a4c0a9023e 0x15640834b4b8a62 0x2d361d086928ab3) (w 0xf925a7c06b10fd 0x22c33549d593aa 0x2d4e06d87ba96a3 0x191228ec0870a39)) (q (w 0x45c08a87bd0562 0x2d4e5a9872a96ab 0x2bc62268af1088d 0x17da5abc2810881) (w 0x2f44b84b5980d6 0x2d7608c863696b7 0x8225afc1410935 0x101a104c1d30b12))) (q (q (w 0x25f424d45898826 0x22e608c88b88937 0x58a5b0c5310205 0xfbc4b84b638282) (w 0x4b40e44b6583b2 0xfec24287cc96cf 0x24fc24e4b6987f2 0x24fe30d897d0886)) (q (w 0x69a5b5c39d0da5 0xe841c14b6d8042 0x2dc6034886496df 0xe1c17582ff0705) (w 0x2dd6003806e96e7 0x1ee25bbc9ef0881 0x279454e4b798176 0x2a764aa81ed0732))))) (q (q (q (q (w 0x222a4ffc28513fd 0x2dee00e888f911e 0x7429983d315dd 0x2df63af889f1182) (w 0x2df41ec83ab0d21 0x227c460801d1116 0x24625bec3b90ebe 0xf7c24c49198456)) (q (w 0x2e06214848496ff 0x11ea5c1c20104f5 0x23e43814b85852a 0x2de43874807900e) (w 0x1f64100827c91f3 0x144c5064b798f1a 0x241e4838590941b 0x2e1e3e880090b6d))) (q (q (w 0x2e2639780091109 0x2e2e46781b71109 0x2e3639481b70e19 0x9e2515c1bb1455) (w 0x264088458f8b1e 0x2e3e05a80090136 0x2e225c8c09d0355 0x4743704b93801a)) (q (w 0x6040db81b9167e 0x23a408e885a972b 0x69a42dc1cd172a 0x2e665218b9781f2) (w 0x2e640dd8b97167d 0x7345ca88e910b6 0x216e0c681870302 0x12ea474c00d171d)))) (q (q (q (w 0x13fc5c7c4fb0616 0x240068880972b 0xc44404b998e92 0x16b62d684e09737) (w 0x1c7a5cec3330e81 0x8043a048419082 0x13142638b9f8e96 0x34406681109743)) (q (w 0x117c5c78ad69747 0x216c0318548971f 0x228c01b82548a93 0x1ab425d485b870e) (w 0x14be100852e8d5b 0x11225a4c4631691 0x21aa5d2c0e308be 0x6cc0da806300c2))) (q (q (w 0xa843c645498a92 0x4640694ba78526 0x2102069c5090a0e 0x256424548419092) (w 0x22415088089753 0x1bdc37886fb1757 0x2eb637f865b0c66 0x210c38f81b70e05)) (q (w 0x2e2e0188b8a9087 0x2e265c481b71639 0x3458e81b70e5d 0x2ec64808278975f) (w 0x6e45d9c06b10d5 0x3225dac1b7099e 0x9da5dbc111019a 0x1ac5c54bb98482)))))) (q (q (q (q (q (w 0x133c5da87011456 0x2eee0ac807c976b 0x2ef601580310021 0x228e1c388a304a9) (w 0x255404d82e510b5 0x21aa172c0eb01d2 0x216e0808b9b0366 0x42c0e64bbf80d6)) (q (w 0x69c2678bbf1783 0x6ec5294bbf976a 0x63c0c48183163a 0x2f0c5cb81cc9787) (w 0x24940dd88ce972f 0x54c0d54bc5899e 0x1ac5b68bc4978f 0x6925dfcbb5177e))) (q (q (w 0xf7c38a4bc5968e 0x24dc5cb88069793 0x24de2a4880712be 0x201a5cbcb6d1789) (w 0xb5249bc9370396 0x9bc234423b8476 0x2f160a481a085ab 0x24da5e5c10b034d)) (q (w 0x2f2c0e64bcd90b6 0xfa249bc937179a 0x14c4514bcd898a 0x264c49b4bcf800e) (w 0x2f460c781ce926f 0xb5627d82d509f9 0xaec0fb4bd382b6 0x23641d84bd5856a)))) (q (q (q (w 0xc2c541826b112e 0x894009801897af 0x4c29b85468027 0x7ac1634013807e) (w 0x7c41604019858a 0x89614883cc807f 0x2e8c162c02101e9 0x105423b42c78152)) (q (w 0xc6446982768a6f 0x13ec5eb84fe9747 0x2f664ac83d497af 0x7da273c4e709f9) (w 0x17342024bdb857a 0x2f7611a84328b9b 0x41a5efc0db087d 0xcec3fc4be190ea))) (q (q (w 0x145c0b98a3e8ff3 0x20942854be38116 0x24cc378482587be 0x1ce419d865e9267) (w 0x1bfc19d86ec97cb 0x1b8432d84c3099e 0x1974267866897cf 0x133c0188b7097d3)) (q (w 0x2fac5da870a97d7 0x1c7419d865c976b 0x2fb601885ec97d7 0x2ed45f5833b00d2) (w 0x6dc0cd81b917ce 0x1a401885f697df 0x66c5da8beb17de 0x2ed60dc81b717ce))))) (q (q (q (q (w 0xc8416983951719 0x9ec2c885a307ae 0x66c0db81b910d2 0x21a41008509050a) (w 0x2cd438d870f07b6 0x12f44e387150cba 0xca45da84bf0986 0xb0a434c1b70372)) (q (w 0x10ca59ac0370056 0xcec2f64bb58462 0x5f40e54beb8bee 0xccc19d866c97df) (w 0x19ec19a87c097e3 0xd143344bf197e2 0x7c41614bf38f2a 0x2fcc3d14bf583da))) (q (q (w 0xcd43bf4bf397e2 0x133c4324bf78cce 0x1eec19a867497f3 0x19e419a87be97f7) (w 0x2ffe08e81c897fb 0x130c2678b9d0ea5 0x7e119801e973b 0x15240e580631085)) (q (w 0x21ca434c8690336 0x182a600c1eb13fa 0x300e3e48009001a 0x2d12602c18f0312) (w 0x18745a2c5ef0712 0x1c22603c291101e 0x2c72604c7190522 0x215a605c12b0262)))) (q (q (q (w 0xd242994c0d872e 0x22cc1ed4c0f87b2 0x304e1d086829823 0x13f425cc4b903ed) (w 0x20161a78804982b 0x185a1f6c1e107d9 0xfdc30c461787ee 0xfae1fb83ea8c33)) (q (w 0x18925bec31316f9 0x174400e462581fa 0x2dc60368b708ba3 0x2cca59fc181167d) (w 0x7741cf4b33899a 0x23c603188f0873f 0x28b2450c8a10039 0x343654a2d8962))) (q (q (w 0x305e1558b808d97 0x2d222f4c3b90bd1 0x216c4034b498162 0x2e265d78b8890b7) (w 0x2aca33fc3bb0cfd 0x8bc5844ab38776 0x2d9604b8b649613 0x2e3a112c5130449)) (q (w 0xeec3134b8f815e 0x2a760fa8a9c8c4f 0x213a414c50d1051 0x144c30e484f83d6) (w 0x2bde1dc8af68c3b 0x10625adc09116b5 0x745d6441987e2 0x2e8e1de8ba2975b)))))))) (q (q (q (q (q (q (q (w 0x15d25d7c1b317c5 0x145c2e54575836a 0x29be2868a6e8b97 0x2982520c5111481) (w 0x14445004a618a22 0xece1d985f29403 0x94a2f9c3b7180d 0x2f8e2238449004a)) (q (w 0x2c02365c0b50d95 0xee45224b01876a 0x2a061db8a80948b 0x1872112c3b70449) (w 0xeec53f461d876e 0x299e1de8a6694ff 0x16ca2bac5150ae9 0x144c2f945b38a1a))) (q (q (w 0x301e07d84688be7 0xed4100829304f5 0x128e2518aa69833 0xe0a553c72f1725) (w 0x4940e64b93872a 0x1a0c02c807c9837 0x210c08e81211712 0x6dc0dc86e10336)) (q (w 0x30761e481ca80b3 0x6e437080591715 0x210c0e681b70336 0xf7c20340598336) (w 0x23a40be81c8836f 0x102610084089717 0x21045cd806900b1 0x2f8a60fc1b10336)))) (q (q (q (w 0x30861fb81f307f6 0x290e0bf817d1485 0x121a60fc1cd183d 0x24b2611c3f907f6) (w 0x2e6a060c0c50182 0x1a404d40c580d2 0x10544ab831e984b 0x255e28485070402)) (q (w 0x309e223802501e1 0x3e40784c298892 0xf0647e83c1004a 0x285e0dc81b1142d) (w 0x200c50b89c309c1 0x24c423c844f0b76 0x21a428483c70b7a 0x16f62838c1f0226))) (q (q (w 0x72a20fca99083d 0x1b940cd86ff0d72 0x16f62de81b90362 0x4ac35cca430395) (w 0x16f2434c2a10c66 0x307c02c88691542 0x16f60dc81b10dca 0x25a444a8abf12fd)) (q (w 0x72c2a48183177e 0x1bc40d886e500b2 0x1622dec1b90b7a 0x16f437d812d0d72) (w 0x6e460f81b10dca 0x191414a87828373 0x1ae61d584fc8b7b 0x21a63ed84150fd1))))) (q (q (q (q (w 0x285e3eb84150fc5 0x1640d881cb0189 0x342da40c58372 0x48408e81b18012) (w 0x1640b680c48373 0x2400685ec80b3 0x17a43ca40c58faa 0x904221416d8f4a)) (q (w 0x2fc29a854a9487 0x2afe03485c49543 0x13fa4f3c13313cd 0xb4c24b4c1f88c6) (w 0x118c3568ae09857 0x30be1d488b2985b 0xfdc004800d013d 0x30ce0a386ca9863))) (q (q (w 0x30d632882950f1d 0x63c61bc1210391 0x2b9c0ed82829873 0x30ee61981a495cf) (w 0x68261ec2390895 0x2bc5e941a18296 0x39c2a18b8e97a7 0x30fe19d85e88a87)) (q (w 0xb545ca8a230975 0xd14150880a9447 0x2e52405c5090a0e 0x2a82620ca2301fa) (w 0x310e2038a15002a 0x20460bb833b1021 0x311641e859504f9 0x311e02c89370cbd)))) (q (q (q (w 0x222a624c3950039 0x31244cf8897069e 0x267e00e86650ce2 0x258a625c023070d) (w 0x267e00e899f072a 0x17da626c0690bed 0x313e3388009001a 0x249a628c00d0135)) (q (w 0x314e3c3800d0012 0x31563c480bb0e11 0x315e02680590dc5 0x2d5e06d8b57108d) (w 0x2ec21e8281020d 0x1c0439883df0376 0x1645ab4c598e6e 0x126262ccc5916af))) (q (q (w 0x5041ef8bdf0bf6 0x12644e681028bf7 0x1e0c12087a4939b 0x1640dd870098b7) (w 0x2f7c05d8b4298bb 0x6a45298bc3154e 0x16d404d810d07be 0x2c7405a8b870132)) (q (w 0x24365800d1806 0xfec227845708c6 0x63c0c1818902e2 0x13ec25f84bd0396) (w 0x13ea04cc1cb09d2 0x27840b1410d89e2 0x6ec1ef80bb17be 0xbd452f41838282)))))) (q (q (q (q (q (w 0x126410d842104ba 0x101c2058443093a 0x208c1ef80db0306 0x157c4be85630bc6) (w 0x6ec05d814102c6 0x13c605d894a8353 0x157e38080db0e2d 0x238a2b1c0850bad)) (q (w 0xd144f4494b8a1e 0x743df86790a1e 0x2400685d693c3 0x24006888294a7) (w 0x2d0e287881894bf 0x1c225b1c05916c5 0x225a53ec71714fa 0x425e1c3ab0d2e))) (q (q (w 0x1edc52f4c5f8012 0x6c63e281b094bf 0x2ec08187fd16c5 0x1cac3dd87b901b6) (w 0x1ff662e87bf0e1e 0x225c005800f0bad 0x2e1e0068b8698c3 0x318e082887504f1)) (q (w 0x1f725b0cb610a7d 0x122a632c71d0176 0x4fc0b44c678562 0x31ae25b891298d3) (w 0x21525afc2d316bd 0x9043eb4c6d8b82 0x31be13d82790402 0x31c62c587ef0e9d)))) (q (q (q (w 0x211c38b80bb0fad 0x14443f34c73820e 0x5d451f4c758a2a 0x16449b8724947f) (w 0x1ae635c868e98ef 0xf32513ca2708f5 0xd042c382970b66 0x200c2718527067a)) (q (w 0x20f4311893110da 0xcf45944c798a16 0x1132594c4e309be 0xd045074c7b84a2) (w 0x31f605d8406941f 0x31fe06d8b4b0a7d 0x68a621c4151885 0xa5c41f4c339866))) (q (q (w 0x2ca63068b289903 0x122641c5e3087d 0xe945ea404987a2 0x46c5c243d187ae) (w 0x2ce61628b38990b 0x213a042c1590109 0x4744754159854a 0x321e0e68b2f0242)) (q (w 0x27f2644c4bd11ad 0x15c03e4c8b854a 0x12b617a84ac991b 0xf5a433c06110cd) (w 0x1112647cab106b2 0x5040b98059003a 0x219402580809923 0xc245ea4c938062))))) (q (q (q (q (w 0x2f5264ac3d707b2 0x325e1eb83d906b6 0x27a2649cc930d1d 0x22c00e805917e6) (w 0x32663a086690f2a 0x219c3348c911315 0x1c9c1d588671932 0x324c1c487410e16)) (q (w 0xeac347498b8d1e 0x1d044c585170f2a 0x2140e5498b9926 0x2244a54c918d1e) (w 0xa8402c8c870cd2 0x1e5464883890c82 0x47409088eb003a 0x1e8c093879f024a))) (q (q (w 0x72c0ad86b8990f 0x48408e88eb190e 0x13f235cc98b0e4e 0x7344c54c8782b6) (w 0x129c54d46b98d72 0x324e0c481ca9923 0x73461c811d11d6 0x108235cc98b0d72)) (q (w 0x86e203840b0436 0x1224497826f03ed 0x108645a83da84df 0x262e1d283a90a66) (w 0xf641ed83a91169 0x326e25a85c09933 0x12b624c84ad0939 0x149c2a0860907c2)))) (q (q (q (w 0x1640b34c9d8a42 0x1e5c3ac86b0993f 0x327c05c84450d7e 0x145c02c853f0622) (w 0x743ca874111ae 0x1c9c38586b90dda 0x6fc0cf810291af 0xc4425e87a116c6)) (q (w 0x16405d853f0a62 0x26243ca8517003a 0x1c2c393874111ae 0x101a35cc6b90dda) (w 0x15b40d7437786ee 0x6f435f87970142 0x122235cc6b90adb 0xafc1ec470b88ae))) (q (q (w 0x26261d584fe91af 0x20a137c30504dd 0x32863478c9f8756 0x1ae2651c89707ad) (w 0x16ac1a346b99942 0x3f4225434783c6 0x119456845ab81f2 0x2f6a232c4890916)) (q (w 0x11962328ad1856e 0x28025edc47f09f5 0x1e8c3348bf3143e 0x145c407860d0ae6) (w 0x127250fc01d0f2a 0x219c50f4ca587be 0x1e7c3a0872700b2 0x219c26186b890cf))))))) (q (q (q (q (q (q (w 0x2ca628b8b2890cf 0x310a63cc41518f1 0x188c59486c107be 0x1e5c3cd8415101e) (w 0x1ae40af80590d7e 0x2ca639387a30a2e 0x17bc4258c810a6d 0x310e28b8059101e)) (q (w 0x10d439386bf0f2e 0x145c02c8c789903 0x1afc3cb8759037e 0x13343cd8c81086a) (w 0x1ae43ca801d0e4e 0x129c4144c798f46 0x113c51384fb067a 0x105442585370536))) (q (q (w 0x6fc28b880f0bde 0x1e5c3ac879b1652 0x1e5400e80590d7e 0x1e7426687270f46) (w 0x219c3a086b918f2 0x12dc16a484b8dda 0x130c4254867815e 0x133435c484b8d72)) (q (w 0x269c61389c0944f 0x115c08080af1622 0x132435c4b299096 0x9461680f0984f) (w 0x309c4d389c1088e 0x115c42581011652 0x309e15e89f49653 0x310a594ca271651)))) (q (q (q (w 0x1e5c35f8435022e 0x743ca884b0e4e 0x1e7c3d1879b0e82 0x8da594ca271652) (w 0x10b400d82850652 0x23ac4a583cb14b2 0x13fc25983891506 0x16e43ad879909f6)) (q (w 0x14c44234237901e 0x16428b8c7e9887 0xbe42554c798e4e 0xe3a17cc4df09c6) (w 0x2d0c120823d067a 0x319c142877f1296 0x110417c84130916 0x8dc2c08609089e))) (q (q (w 0x6fc34785470a4e 0x31e408981150c82 0x183406d86bf0f2e 0x145c310861b101e) (w 0x8de247872700b2 0x118c4968113108d 0x14fc29887990152 0x115211ec72700b2)) (q (w 0x110c12e838f9332 0x8dc3d083df17be 0x1e5c2358a1f047a 0x1e6c06d87a30d7e) (w 0x16400e86210c36 0x8de3ca85170e4e 0x8dc3cf811718fd 0x1e5428b801d00b2))))) (q (q (q (q (w 0x115211bc79d0e4e 0x289c11b423d84ba 0x130c42587411652 0x57c43142378d72) (w 0x16066138a8a88ab 0x8dc04584550cd1 0x8de3a087950d72 0x115629385db0435)) (q (w 0x7da320c059101d 0x328411b442d885a 0x1e8e45a83d6846f 0x23aa425c2bb112d) (w 0x8dc0be817f1662 0x266611b81cb0d72 0xc8250fc42718cd 0x2692513c1d303ae))) (q (q (w 0xa443274a8b8402 0x1f9a594cba70c7e 0xf341e582a10666 0x10ac09a848a974f) (w 0x151432e4c278562 0x1af43304545932a 0x6d432d46bd932a 0x246284c678cc2)) (q (w 0x1b4c0fb4c51816a 0x2ec4684c799506 0x31fe14e881e91a3 0x320605d82011049) (w 0x18d25c3c7d1170d 0x2e52650c65302ea 0x6d44404a299452 0x31440d54925924a)))) (q (q (q (w 0x145c3a04ca78d96 0xa1c40f4ca98f2a 0x2ec5f08b829957 0x1cb435581ac97c3) (w 0xfd41f884dc995b 0x32c60cd81ac995f 0x1afe3cb86bf0359 0x1b2a62fc00d18bd)) (q (w 0x7745784cb382ae 0x32de1c6881e996b 0x2f5a4cbc9970fc5 0x1c446584cb988ae) (w 0x1b540d64cb18d4e 0x27b265dc19b0f96 0x45c51f4cbd854e 0x4d450f4cbf8a22))) (q (q (w 0x3306046862c943f 0x138a204c0bb0811 0x330e28b81750666 0x3316005800f0b69) (w 0x331e38481750f21 0x332658e81750189 0x2062665c3a109fd 0x1712666c331051a)) (q (w 0x1272667c009001a 0x207a668c14105a6 0x334e36a87cb0ee6 0x33560f0800b1969) (w 0x207a291c07b0a45 0xb2c1c24cd7842e 0x25ae4b5849c870b 0x108a66cca1b134d)))))) (q (q (q (q (q (w 0x3e46284cdb88c2 0x337e05d81b699bb 0x22ac51181330d95 0x1f7c04c87e28d97) (w 0x338e199881499c3 0x1f8a672c4150811 0x1f7a673c73901b6 0x1cd2674c73501b6)) (q (w 0x46431f4b5d96ba 0x317462b4ceb8f1a 0x15240e54ced926e 0x33c61fd8c2899df) (w 0x2f7a679c3330d41 0x12cc16a4cf587be 0x2443f4cf7815e 0x115c4434cf9801a))) (q (q (w 0x333e3e68cce910f 0x1e4267dc2010fb1 0x33e267ec667068a 0xd1439c4cf98f52) (w 0x194c1a2862a99ff 0xf2c1e68cfd0526 0x317e3248c5e9a03 0x340e32a80890c59)) (q (w 0x197a682c4150e95 0x4c45e84cff99fe 0x33f414888009a0f 0x33f61df83cb079a) (w 0x294a684c3350ce5 0x2eac3c44d0b8d2e 0x199c3c8863f0f1a 0x20c186805c9a1b)))) (q (q (q (w 0xbec1b6405d80fa 0x20a414d825f1006 0x2d0c4f48623082a 0xdb60578c2c861b) (w 0x269c616c4571851 0x30ea687c4cd06da 0x2a7402a4c3b86da 0x1561d08381034a)) (q (w 0x194254ec2911031 0x2ec2688c78f0526 0xb525d8c5b90526 0x105441343938726) (w 0x1cd45d586369a27 0xe0268ac7390e62 0xc0627e84bb0602 0x345e6298a9d199d))) (q (q (w 0x2e1268cc0fd0275 0x20da41ac119106a 0x4642df4837882a 0x24ee1ef893a9a37) (w 0x347633b83350f3d 0x1c9a5fdcbfb0f39 0x3c268fc65f066a 0x5f402e40f18042)) (q (w 0x197a690c0690302 0x34840e54d159a2a 0x105402c88269a43 0x17b444285c51a47) (w 0x1a402e4d258b6a 0x31c60808c709a4f 0x3132694c06516b1 0x1644234c4d80c6))))) (q (q (q (q (w 0x6e63e281b89a57 0x2ee25c1c3bd1705 0x14546424bb98776 0x34b604c836c990b) (w 0x1162427c1e7109d 0x79c379445983e6 0x30060f28c008de7 0x283a2b5c5150ad5)) (q (w 0x143429b43b7876e 0x5660f381588a6f 0x24b249ec1b51279 0xe8c27e492d9846) (w 0x107e1f8841e941f 0x202a06ec09301b9 0xfcc229480b8112 0x22de04a88b688a7))) (q (q (w 0x32fa468c1bb11a1 0xfcc1c74cbf8376 0xe6e4aa839a871f 0x31ca636c3fd18d9) (w 0x6ec2784c7380b2 0x16fe28985be89e3 0x28fa1dcc3b918dd 0x2543584a3f8366)) (q (w 0x119605884648d63 0x32021dac3b5174d 0xeec62243bd877a 0x4e0498012974f) (w 0x1162284c50919d9 0x7bc600445983ce 0x166e02c859a9803 0xeda2b5c1b50ad5)))) (q (q (q (w 0x12c450743b78a1e 0x28fe2888a3e988b 0x1192137cc2304dd 0x6ec1de4465825e) (w 0x2f860dd8be0877b 0x2dca637c29304f1 0x7b401f4c818046 0xbfc0f88ac2807f)) (q (w 0x2e42561c8a305d6 0x25540348c81184a 0x3cc36581a29723 0x1b2e5548b9501fa) (w 0x329a07dc0fb18a1 0x1b2c0bf817d0a86 0x2db40e581cd12ea 0x2a9a2a1c1011156))) (q (q (w 0x16d2365cd1700b2 0x106c3074aa987be 0x34c2df880b08a2 0x1ce431b865f0232) (w 0x1c8439b86ab0e5a 0x34e02c87330e6a 0x106e27e86d30971 0x4225cc0b311b2)) (q (w 0x333c00680090542 0x20641c488991192 0x1b2a069c0d313d2 0x2fcc0698b31005a) (w 0x22432f40d3877e 0x349c68145bf8c6e 0x338c25382d48d97 0x2cc455380c500b2)))))))))) (q (q (q (q (q (q (w 0x60406986cb1332 0x72c0b8817f02fa 0x133469240d38a86 0x1a40e6813b004e) (w 0x5c40bf818117e6 0x4040698b8f0396 0x16d2069c543077e 0x34004844f19ea)) (q (w 0xe2426688c909f2 0x18844f484a70c36 0x2e1c601805919c6 0x5c455380c511d6) (w 0x6045f9817d02fe 0x34c0808d0f0396 0x33d2365c3bf0a86 0x13ec546864b089e))) (q (q (w 0x129c30d8089099a 0x16467186210d96 0x23ac5c38c03189e 0x60448b8aa7018a) (w 0x72c0b8817f02fa 0x150c08080d31a1e 0x105468d40d38986 0x133c26480d28a87)) (q (w 0x1b2e68c81cc81a7 0x1932405c0071901 0x266606d8ce90232 0xdaa640c0271105) (w 0xb0c518c3db1462 0x2f943934ca792d2 0xdfe011837e99c7 0x2ac2676c9fd07b5)))) (q (q (q (w 0x345e1eb8d0f86b6 0x17a4692c2010f55 0x3ec6194d27863e 0x22ac5ca8c4108be) (w 0x1eec4538846972b 0x297c02c8b8f0a16 0xeac68548478e56 0x205425384fd1867)) (q (w 0x313c553833b00b2 0x13f2620c0c511d6 0xe4a697c3d71162 0xe8c25d8c41171e) (w 0x44c5ca88471a5e 0x5c40bf8181039a 0x211e5f780d30396 0x34c52f8c331a5d))) (q (q (w 0x34e5f789e7122e 0x211a620c39511cd 0x28c2069c97501a6 0x2e0a423c3db160e) (w 0x25a44234975852a 0x25a65138758908f 0x2c1e3ce833b0ce9 0x1caa069c4c901a5)) (q (w 0x19ca393c7270666 0x1e2698c79b0676 0x160a00fc3db003e 0x1fac3de4079853e) (w 0x101c00a8208853f 0x1f6408c864a8413 0x1e614c80788fd7 0x342a14cc5311a55))))) (q (q (q (q (w 0x5fc5ca4d3397de 0x26cc0e68bef0396 0x279c4558c3a972b 0x2e2a5cacb951366) (w 0x2e2e4f381271692 0x34a61dc4bb0725 0x34e5ca8c57099e 0x2854100803718a5)) (q (w 0xf7c02c86230d82 0x300c5538ccf018a 0x6e40908b8711d6 0x2ffc5ca8bef039e) (w 0x42c2244d3581a6 0x142c4988537089e 0x2a9c66780c500b2 0x73c0dc81130242))) (q (q (w 0x2e544d38d3517de 0x6e626480d317fe 0x3140d8833b1a45 0x313c4758aa7199e) (w 0x5f40c0817f11aa 0x34c5ca81b902e2 0x5fe162811082fb 0x23ac062833314bd)) (q (w 0x1e7c19987bc8303 0x1c9c39c41b98fce 0x1c9e1488a6e858b 0x2e2a0bec4cf02f9) (w 0x5f406981271846 0x5f61d5868481a7 0x22ca475c3ab1a5d 0x13fa5c5c4ff04da)))) (q (q (q (w 0xeac1ec81cd0c4a 0x34e26680d2972b 0x15d2627c2911705 0x22042e285f702f2) (w 0x5e42fb4d238b6a 0x150c31c4d2f9102 0x150e0da874b0e9e 0x150c37281791759)) (q (w 0x348a2a1cc67077e 0x22431c4bad804e 0x15ac68284e29a6b 0x170c2dd857b1006) (w 0x2345de45c3879e 0x34160348b9b9736 0x34de38f808b0cbd 0x24ca69cc9491249))) (q (q (w 0xefc2678b9d036a 0x20a417d881e973b 0x1fd620a87f30fea 0x34ee19984cf046d) (w 0x2eb269ec0270b89 0x9c4924bad80d2 0x249604480690c72 0x1b942a180d31759)) (q (w 0x34c633892501a6 0x24960698b9d00c6 0x150c404829112e5 0x34c633808b02f2) (w 0x18c49281b50dee 0x150c03689328a87 0x150e1df8925036a 0x34bc2da8bab1779)))))) (q (q (q (w 0x18c49189490bee 0xefc0318bf29013 0x20242a14925899e 0xac68a454381a6) (w 0x18c02c865f02f2 0x1642a1871f1082 0x248c2e2454381a6 0x1cd40da86fb00d2)) (q (w 0x34c02c85430e9e 0x26f40728a228a87 0x52c0a3814d013a 0x34c39e81a7034a) (w 0x346c0bc862a828f 0x170a37dc4150aea 0x1bec339881d02f2 0x13406985c3804e))) (q (w 0x348a37dc1470a86 0x13406986fb1292 0x301c28046fb8a86 0x1bec2678bf28a03) (w 0x6fb877e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979736741134342),(4,1026919682631073931),(6,1026919682631073939),(8,80274013634576),(9,45195780318025012126042923592916860945),(11,1950097124108599303),(12,1080987069898670224),(14,1835103),(15,68010047175517434285293712),(31,1008923428546789520),(32,14027333777),(36,963229180482502800010052812884),(38,95663820357678),(39,120960440311955),(42,1089991520709730461),(44,516155),(45,136905037258969),(46,98966583836818),(47,65289816507438526236926088),(60,122407908650548009959440401),(66,120958695678109),(71,9799024675),(76,16712081601),(77,106664104706186),(78,106664641577098),(79,15234908298),(80,26911473698),(81,106663970488458),(82,106664238923914),(83,106664775794826),(90,107214464712872),(95,1324087980348203014),(96,614091105974070521880817033383),(98,1116991675178483832),(99,100067236446375),(100,126456052383911),(101,12215263399),(103,68917073748282960456048834),(105,1116998822741934174),(110,54979474079787),(111,477436539975327778),(120,102266259734699),(121,1053937981860438154),(122,1053944578930204810),(123,1053944579064422538),(125,1067478468093370536),(134,136905037258937),(162,1378133375436873746),(163,74962256095536133639487552),(167,1612416766616289350),(168,837769598330101906),(169,1089971177462849682),(172,8486515704233438339277),(181,102266997989522),(182,103371422700298190545748056),(190,123709890707514),(191,8633913992795529773222),(192,74961665921321318558793817),(193,284758853980834193189330411567),(202,1116998273120780461),(203,134702591033496),(208,102816619511955),(212,163354646046384696539016463816118745096239),(214,6711361570),(216,1035926881885814886),(219,13208386729564038815782),(220,9150666047630171045977),(241,14499591248083033849922),(253,2028466291749552967052931537059858),(260,487301631484064890391735115939970007236679),(263,1040449725382910154),(264,117661570236615),(265,69521130771167260737863874),(269,108816532174566936611143718),(274,12987016787981905813536),(283,117660630597718),(285,2028466291749516073564784185065478),(286,200118633341003),(289,3724368744495445259213762556098501381221564482),(292,129207784661197),(297,981897982156300426),(298,1053955576194228362),(299,1053962173263995018),(311,8892326058356624605360),(320,2973999),(332,1950117466483327023),(335,8855446057364291846193),(354,9150593984536695742522),(355,1053944579802652841),(356,8855446076609974075592),(362,134156526633132),(364,1085496717980950733),(365,12470512453668838203410),(367,128657491853515),(368,120960977641619),(370,986406528444915883),(371,133605428519059),(372,981902380739747986),(373,1089988771796639890),(374,1089990970819895442),(375,1089990970954113170),(380,113652751997893262736949304),(384,1117025763260588212),(388,120960843423901),(390,1427412408315340722540740887767088166741721120),(391,134704940097693),(392,3547447),(394,8412728727938734350530),(395,1121528814138761424),(398,1085491220020134095),(419,2434136767347830231678982132613144),(422,8412692696941886718105),(426,16443252917),(427,13892730926),(430,1058466323519676623),(434,68916889271833924258562242),(436,1117015867454570648),(438,136355684163757),(443,886399526425369468378483572770),(447,120960977617035),(450,120960977551443),(455,61579966644258),(457,134156526633137),(461,1026941125121343645),(463,1026942225639629000),(473,316947410253454002462005059616),(474,7140022271285145518106149774426129),(475,12987052816778052313120),(476,100953940049925980071526479),(478,316947410622438421332469669935),(480,73450951463264431780536494),(484,15839207605),(488,68917073725759463754014865),(496,194620672491619),(497,194621209362531),(498,194621209395299),(500,5030641767175432444328564204421298),(501,1859799),(502,16242262243),(516,108202698242195238399959087),(524,36573880323514957749043234),(525,8892357585202746769589),(526,1621357445551800392),(527,540489686490611746),(528,9187505493131415617730),(529,1121528814205984976),(534,72846377841457033391915177),(535,1117024664621465768),(536,1117020816129196200),(537,1117024664621220008),(540,2454451368833296749082463522988049),(546,4722789855323237048370),(553,4021867640762111950914),(554,886401340035455313957731221538),(556,8892389116998885998797),(562,9187564032778806075537),(563,14765629613),(564,1080994218401956012),(569,21270102383924464616588045829473239072),(584,1286237),(589,1878064824006098994),(593,136355885252787),(597,204517015437396),(598,13726043988680449474610),(604,1085487920142893237),(605,1117027414004367540),(621,911162559004888571988586995760),(627,16711909593),(632,3837386676579871416367),(640,9003092100538456178859),(644,12215238719),(645,233105055793214),(652,1751936541212688390),(653,12885680192),(654,96718234961208694821560337),(655,91277699689437103546294314),(656,26039058466),(657,14942272563558670942214),(658,1842008533760098310),(659,27448344610),(660,16711909589),(661,1080970025589129360),(662,1914089222441615402),(663,124825391327876395779637327),(664,3547439),(665,8412728724089973891266),(666,26374602786),(667,13577348635934797389872),(670,3449113),(671,237503102304318),(672,3187043),(673,5030631862444457960370304407289919),(674,1116992773347090489),(675,27112800290),(676,12416393279),(678,3219763),(679,7084346957107501006992),(682,166584602312766),(684,316946806048744553038219698214),(685,30226576990133590396829762),(686,1085491219147604166),(687,8633913996085943459883),(688,1035935120370294823),(689,120956212363402),(690,1080959577744744497),(691,38690090763106424826773529),(693,11806425149669892284448),(694,14362878038),(696,9799024707),(698,299615645461891771489036132384),(699,2596428235151315392007591835336736),(701,3547457),(702,3285353),(703,247613398103517356855681761286),(704,72846488535441069952966801),(705,14942313105852063088706),(706,9799024741),(707,15052993570294320398402),(708,1612416766616289318),(709,1080943079768596527),(710,3023183),(711,1562800753113423946),(713,3481935),(714,3514703),(717,1396179110363332663),(719,3383639),(721,3449175),(723,3514711),(725,129206173704365),(726,2596448045819348736855267885908000),(727,3416411),(728,3514715),(729,500915750973232424705161973518060919259202),(730,126453636218982),(731,133050705985650),(734,8265069165717538734161),(735,6862873421734660751393),(736,8892357580805304344770),(737,179610332422336436154278597194687786035079532366913568),(738,131951194357872),(741,29319919527920163474620441),(742,35063091988392191936053318),(743,2941263),(744,13893132383),(747,10470178954),(750,132505110683753),(751,113643491664804369251631160),(753,3481963),(756,1540294300586934359),(758,136349240868984),(760,123709756661965),(761,4169401058206027333680),(762,316941969755165787161733890065),(763,83572682735640),(764,1396207697866981431),(765,287236849716500806075570118703),(773,128652659474538),(775,299616854830487293131156373538),(776,15705358563),(777,123709823770769),(779,2040035),(780,1859767),(781,3416427),(782,4169401060405654708286),(783,3383659),(784,228707009282110),(785,230906032537662),(786,130307833077937),(787,316947410474810426097557692478),(788,911181903773496907051444265040),(792,122408203798455938494070850),(800,227057741840443),(812,125908712800351),(831,100949254004974105169363023),(849,1085485721589465289),(850,132506789093545),(852,12550815787),(854,1117027414004564148),(856,3689646084756601200646),(859,74962293182703809416765640),(860,117660227911766),(862,1116998270905163831),(863,14362001466),(864,3449191),(866,15839494261),(868,8301989711202151415872),(869,8855504614606821982352),(871,1085489020191482032),(873,16175038669),(875,176480206962750),(877,8634058125577939419334),(879,16175079629),(889,8671005660219488985293),(893,22655951781143670890710764533959926689782473408544),(901,132506923434160),(915,1020120927506570782151277215823),(948,75264044999737504878420162),(977,9187505493132220924098),(1013,8855473062466562695215),(1014,200118431989836),(1015,864786795631353905),(1016,12322934001327489499206),(1017,196819561537603),(1018,487304456296387457619475551301483155226686),(1019,1026942225639678146),(1020,316949224343168704206558650393),(1021,3383655),(1022,40213893525861084426401216250113294383),(1023,9150621011627119288416),(1024,9150666047626010296409),(1025,3449209),(1026,68917073748282960992985282),(1027,105565331505215),(1029,133055605555339),(1030,13872496542763753201752),(1031,227057741840446),(1032,316949223900415307494430392345),(1033,132505111371945),(1034,38690090862203211029659704),(1035,8892389114799325806786),(1036,38689205319405182097276960),(1037,1697914241036337190),(1038,8855473062466563088465),(1039,3689727158896883679266),(1040,16443203765),(1041,3481959),(1042,316947410622438425180156444710),(1043,38690090808160015501213752),(1044,36574286196931022201487422),(1045,596758131740157355007223070914),(1046,129205167079599),(1047,15839617219),(1048,1026940026280878283),(1049,1802357),(1050,316946806048807612779791245329),(1051,316949224232528776009104212016),(1052,120956816400531),(1053,120960977592459),(1054,235304079048766),(1055,490950640211165218),(1056,105565599940671),(1057,105565600006207),(1058,70730683825120790760251596),(1059,614088989948012807706455433368),(1060,102266258858047),(1061,8412728729037776109713),(1062,11437526296992653131814),(1063,8486488679886492393677),(1064,16375980203),(1065,995401077208334400),(1066,132506923630800),(1067,1026944424864342210),(1068,132506923581642),(1069,105565331275839),(1070,123709018415257),(1071,132506252411087),(1072,15772385485),(1073,10268360758),(1074,117657543196758),(1075,136905305702581),(1076,9150675058121249792105),(1077,100065356464174),(1078,3514721),(1079,2892097),(1080,9187577554574884929689),(1081,132506252411081),(1082,2744623),(1083,123158188490881),(1084,3449143),(1085,1008911882130563130),(1086,1008926176184377434),(1087,119856566452314),(1088,105562915291200),(1089,123155101335648),(1090,102264380407866),(1091,1085496718316282025),(1092,8412728729037776216258),(1093,1026944424595808450),(1094,123709756645578),(1095,1121521666642010306),(1096,15101288656),(1097,1026944423991722137),(1098,1013422079767593006),(1099,1026944424931295426),(1100,14765531309),(1101,8412706208840280506562),(1102,14698537165),(1103,119861130412127),(1104,117658012606555),(1105,1053962723422486666),(1106,125359426855106),(1107,3481903),(1108,1445689568468000806),(1109,229),(1110,123155100991566),(1111,74962293209726508034818248),(1112,1117027414004408500),(1113,8412728726839155589314),(1114,9187505493132019597506),(1115,30225580726326077036027943),(1116,2454451367624186462040841685164049),(1117,8412728729038447247554),(1118,1117012568180719711),(1119,105565062168634),(1120,125908712865887),(1121,14765744323),(1122,14698561693),(1123,2810167),(1124,1876188),(1125,8302021240798932779202),(1126,3088727),(1127,100065357152310),(1128,4722830405312002261039),(1129,2810191),(1130,12953444525),(1131,132506252443793),(1132,1026942225773822146),(1133,9150593984536427307062),(1134,38689205292383034577305632),(1135,132506252435663),(1136,9150593972441799458873),(1137,38689205319407381120532512),(1138,1008912431483453486),(1139,123709823869122),(1140,8412526042313250930856),(1141,1117025763595813021),(1142,14315123807345938333762),(1143,129207314800733),(1144,10268786742),(1145,113643749955257344492765209),(1146,105562914799680),(1147,8634112159971199967296),(1148,8486511180284925698087),(1149,105565330718783),(1150,1094504467595583658),(1151,15101288658),(1152,3383631),(1153,2892111),(1154,2842967),(1155,1508763056686546982),(1156,1117010363989803073),(1157,136352327802993),(1158,8892357587951861432514),(1159,8301989706254349369408),(1160,136355549806721),(1161,136354475802753),(1162,1117015865105063990),(1163,16174817453),(1164,126458401571015),(1165,134156258123989),(1166,8486484121853924925523),(1167,13208413754460270542886),(1168,981897978263453791),(1169,12550791307),(1170,136351723561049),(1171,113259496685646),(1172,8634085096041432768608),(1173,1117019166458519654),(1174,9150670557827942449320),(1175,132505715417264),(1176,3481969),(1177,9150593984535890436142),(1178,133605428519127),(1179,12550848575),(1180,1116994424628682904),(1181,111838994747974886638837863),(1182,96718788228417968880746513),(1183,126038596886702163843498026),(1184,3449203),(1185,132506721296433),(1186,12953452601),(1187,11142315339769518088230),(1188,12550856851),(1189,36573585135081780064796704),(1190,8486484158686758821927),(1191,9150639008432972570679),(1192,12550750259),(1193,1116998822675251352),(1194,1794243),(1195,299615645461891783585207672888),(1196,8892357587952331268290),(1197,8929287095548503801968),(1198,7651246166),(1199,12550873269),(1200,981897980679020598),(1201,981897978665754648),(1202,15101264077),(1203,18740416487088478128259110),(1204,188030850416707),(1205,1666434674182602834),(1206,125908444364895),(1207,963883579753971807),(1208,450396248902615046),(1210,12322934004626561294353),(1211,113811936198672),(1212,102259816349712),(1213,13872496542762679066649),(1214,3416435),(1215,15101296841),(1216,15101288649),(1217,1873531533001048102),(1218,15839469781),(1219,8053899350),(1220,15839535261),(1221,75264044999739703767351453),(1222,8053997654),(1223,7651115062),(1224,117661570195551),(1225,1532051),(1226,1116976274834137143),(1227,9150639005139001606187),(1228,594281947880267333963476230187),(1229,2028456387322359838346025126608914),(1230,14697603155),(1231,121506236194840),(1232,113257751429198),(1233,14161502355),(1234,13208332681418425950255),(1235,16242229475),(1236,106389641527148872540094481),(1237,14698586314),(1238,129207784259693),(1239,72846488503903778604712080),(1240,15772434571),(1241,16308986039),(1242,134156593750236),(1243,792320315233275877971072516128),(1244,121510733398094),(1245,120410617790542),(1246,15772115083),(1247,1058466322915647686),(1248,132506923581610),(1249,1933429),(1250,123153356161078),(1251,16710811702),(1252,16376406235),(1253,1116999922856960055),(1254,2353044269853599608671035514503206),(1255,13651108582383788974135),(1256,8264686333357711630390),(1257,16309256405),(1258,34458297014653207179313158),(1259,1581113),(1260,8412701701392228221122),(1261,14764908653),(1262,123709823754385),(1263,1998957),(1264,599230684468377668925912498208),(1265,1026941125121343682),(1266,14765695187),(1267,132504104657065),(1268,38689205319407381657403424),(1269,106114684625049),(1270,9187564037178396377293),(1271,1802349),(1272,35063092006408789468790858),(1273,2028466290842674116885172300431366),(1274,1085497268072218825),(1275,13873055053439984148568),(1276,1121521666642018498),(1277,1121528813870252208),(1278,8412728726838417309849),(1279,132502963167313),(1280,62480206769714182103696266515259326489),(1281,287236849347507371761057022026),(1282,16711909557),(1283,129207784562893),(1284,1544768760807088178),(1285,8670996659067816575170),(1286,13577312604388730871887),(1287,16376406229),(1288,16376340693),(1289,35365286531782856464203842),(1290,13208413754460270772294),(1291,9150639029324163661929),(1292,316941969976585270539126980640),(1293,16712098028),(1294,136905507045596),(1295,1085494517682217105),(1296,1581105),(1297,9150675063626861543596),(1298,7302553858654636807934968194465862),(1299,188022797295683),(1300,1117025761045676205),(1301,102266258841655),(1302,133606502260949),(1303,133606502310101),(1304,9150598488137800417432),(1305,9003074082841747325122),(1306,123708816728209),(1307,100949475365906288218857546),(1308,129207717552333),(1309,450396249506594822),(1310,128654538801323),(1311,4464535439940503601184),(1312,4888645085047202400040100240490528),(1313,13355924648408021327914),(1314,12618090910408166268998),(1315,14765662413),(1316,14765629643),(1317,14765744211),(1318,3039567),(1319,1508769654561849426),(1320,12322888963682015502343),(1321,1026919682631073948),(1322,4746653365566915466453483746033858),(1323,106115422847129),(1324,132506990485703),(1325,100616992014382),(1326,12952477745),(1327,1008905284121591904),(1328,12655457293009133510712),(1329,4132543606553617956898),(1330,2974039),(1331,284758853980834210783664201807),(1332,129207382008015),(1333,120960977674453),(1334,1085491219953025231),(1335,124526480408516941180502096),(1336,75264340161154582289383618),(1337,132506990542953),(1338,1998941),(1339,1062978719844114637),(1340,893021),(1341,132506990485680),(1342,827014676003959744623006056502),(1343,38689574245281106435366974),(1344,1504264404458922058),(1345,1026942224498704541),(1346,16175161564),(1347,7627077366491404415415201427030088),(1348,100952795824878851417890895),(1349,108202661326189092844003375),(1350,16174817425),(1351,15101288664),(1352,12322848430735546228806),(1353,1630361895557636173),(1354,12618563858738187010135),(1355,9187505489832612266178),(1356,24227119138),(1357,16376537323),(1358,316946805790553200696800821280),(1359,1794205),(1360,3689592034413173293062),(1361,129207382007947),(1362,1062974871083483330),(1363,837768498281513018),(1364,8486159875326010548323),(1365,128457260727661745998151750),(1366,132506923507913),(1367,124524082079557739037982752),(1368,8892357587952868163778),(1369,103367400792108542938767439),(1370,1089988771796639931),(1371,8892357587952868188354),(1372,130306893635789),(1373,132506923573449),(1374,16617195862012337906097615703833329682),(1375,131953677385840),(1376,72846451646456524242059458),(1377,73148646149317541103812746),(1378,599233709292125307270466224332),(1379,66495642990274712118476856),(1380,25032425506),(1381,136904298946773),(1382,16711688345),(1383,31737992514565309171515426),(1384,8892357580805304238225),(1385,9187505488733838868674),(1386,136902151110809),(1387,15772385453),(1388,38689906390261073732845630),(1389,108211921663782136115421254),(1390,16376488109),(1391,8892393620597372199057),(1392,16376537261),(1393,1950092727270432806),(1394,102816753819818),(1395,8486479672687237652682),(1396,12953395353),(1397,16309256373),(1398,1026940026347987138),(1399,14765727957),(1400,8670987639222433071242),(1401,279806186981740511474531975202),(1402,16712040661),(1403,3394610784962907553862),(1404,112443752355270242096283730),(1405,75264524669132664907301058),(1406,75264044999738604926877890),(1407,16712040629),(1408,1540284404713799705),(1409,9187505490382368080066),(1410,1026944424058880194),(1411,8634040080387332194393),(1412,1085487371528036553),(1413,15839535317),(1414,7932919673354252394550),(1415,1116992769656299574),(1416,16309387445),(1417,596757225045801650684908077250),(1418,2974031),(1419,129205167079563),(1420,8412728729037172129949),(1421,15772115119),(1422,819754099772031030),(1423,1013431425952038966),(1424,819708463931637806),(1425,981904030141407378),(1426,16174817455),(1427,616566986015765833424005963970),(1428,1080977169931051089),(1429,8670987648019868237962),(1430,106114214731921),(1431,12953493657),(1432,12953428113),(1433,127008626122806),(1434,1080978823225868463),(1435,14765400237),(1436,70730683680984159992774825),(1437,100065289551926),(1438,819717261098623030),(1439,869296444452053046),(1440,136355885244596),(1441,36573585135079581041541152),(1442,15200693639617622704176),(1443,13020586122),(1444,1117025214175502509),(1445,1950092726733496362),(1446,123160135164000),(1447,119861196963930),(1448,8043465016613079097377),(1449,8634085135073625366571),(1450,67707557569739948162424879),(1451,3984978645767281836079),(1452,118207701663768),(1453,3800479675433942835218),(1454,8855274904080005603375),(1455,111829918476942290041921591),(1456,38689094494803559316799526),(1457,11437499272096421175334),(1458,6643924998),(1459,132504104665261),(1460,15369633904),(1461,16175030477),(1462,1532043),(1463,14698496157),(1464,12282052694),(1465,1089991520709853330),(1466,117659959230603),(1467,1630424018568429610),(1468,827016490278240978391689519178),(1469,1121521665433944159),(1470,14630510679),(1471,13651113095330943262770),(1472,1121528814205796553),(1473,1504258906229702735),(1474,111225898279992691517685777),(1475,1089970077414260850),(1476,6863008549519725232191),(1477,68917073743778261719720130),(1478,981886985562701887),(1479,136355684114605),(1480,1089991520709730487),(1481,15101288650),(1482,128657961525405),(1483,1589435),(1484,864790096045736000),(1485,864787345521254433),(1487,8486466149785069477952),(1488,1094480267869478976),(1489,26599578134329822517215302),(1490,129207784300717),(1491,4722776353871411855422),(1492,72846340947976033335263408),(1494,39881505303180605121608401402244489248),(1495,3579091724402445123609),(1496,13023838216885147090961),(1497,118209714241582),(1498,1117024664621293736),(1499,8486335539904828006570),(1500,12322906976431257542726),(1501,12416622749),(1502,11745247248),(1503,1761343),(1504,12953444523),(1505,123709890822338),(1506,102816485294227),(1507,8929066404873380380818),(1508,8486321992267675230262),(1509,12550807727),(1510,5030641769895663112414069523923122),(1511,128657558978707),(1512,136902151110825),(1513,131957100322997),(1514,8412728724089973784721),(1515,1062974870412394690),(1516,72846193360509896266252482),(1517,134156593733809),(1518,1117024664621359272),(1519,13355929156955920621615),(1520,255044061059643080644877484079),(1521,8707921672962785788108),(1522,9150422813659485626426),(1523,783709904019308590),(1524,83568655515672),(1525,9150269687976908496983),(1526,136351187091576),(1527,12953510069),(1528,1117015863091470423),(1529,1117015867252736089),(1530,1080981022584717456),(1531,7896134288640320413774),(1532,100615112966230),(1533,8634085150470546735193),(1534,8929233021562488823895),(1535,106115221545133),(1536,132506252288153),(1537,1053941280395296874),(1538,9187532497135450030186),(1540,8855364996965891448886),(1541,7121262966551994310710),(1542,1026944424797028509),(1543,68917073743778261719703746),(1544,8412728725739174199490),(1545,121510733201462),(1546,8412706201693186441397),(1547,1121528814205788361),(1548,12322888965331752706065),(1549,12953444497),(1550,15839273141),(1551,16175038637),(1552,129207985979598),(1553,16175112368),(1554,106664910217354),(1555,1121528812259319953),(1556,8707921672960638042284),(1557,13651113095330339184727),(1558,8892389113697733558444),(1559,68917073748281861346967709),(1560,124806650757288),(1561,1013431424274235560),(1562,8929151952371149840465),(1563,106115221545129),(1564,136902151102633),(1565,74962330121231251912687793),(1566,129758144053323),(1567,12618117945200271351833),(1568,15101288642),(1569,15975362287081420619823),(1570,16309297365),(1571,100065759191064),(1572,14832853087),(1573,14698561675),(1574,12282052632),(1575,12322934004627232448591),(1576,1026919682631098536),(1577,927840490828922958),(1578,8486430115490425069607),(1579,102266259095598),(1580,4908912632723541230892363903533103),(1581,8265123242997524987979),(1582,102266795712559),(1583,810742502202146832),(1584,1026944424931295388),(1585,232756908816962648371146121258),(1586,9150620988537844391975),(1587,864786796167815192),(1588,11437260581316103290899),(1589,1103505066894467201),(1590,74055598840513034964295874),(1591,12322861942084184129553),(1592,1080969473349263407),(1593,91282533493058972573630511),(1594,136355549028417),(1595,113261912113215),(1596,8892357580804700258461),(1597,1058470171944239243),(1598,13208337187768711438383),(1599,247617327407619547476204470289),(1600,123155101392992),(1601,1914089222441812010),(1602,13577312602188029632529),(1603,14765465781),(1604,8966081495708430155833),(1605,68917073730263064254103705),(1606,10537345171),(1607,9187564041576979857602),(1608,16175161461),(1609,16711688373),(1610,8412728728487013359761),(1611,8412728728487013326993),(1612,9187505493131415535773),(1613,75264672261099652355055810),(1614,916111901088998416896095567906),(1615,1843357),(1616,9150404794861318774800),(1617,1026944424595751106),(1618,13651108587333000773682),(1619,614090803336724210853124178064),(1620,1008923977161121878),(1621,247617327407619549125874827298),(1622,1523770),(1623,1693423836756484184),(1624,12550848566),(1625,1103507265045233832),(1626,8670987635374142374026),(1627,247617327739705981197699530786),(1628,8892389114798788903106),(1629,16107659376),(1630,9187564037178396369101),(1631,36574175430877293685628960),(1632,702640713217089569),(1633,113643491624268673533354039),(1634,15436636262),(1635,9150512902143969075257),(1636,74960116241692341310070841),(1637,15839486109),(1638,316941969976562747592248115232),(1639,1080962878159519856),(1640,111829881506892948957519927),(1641,1080925488857841736),(1642,129205704016046),(1643,30226244908203468596461602),(1644,136905037234403),(1645,1121528813870252237),(1646,1026919682966642856),(1647,108203104088588605979025455),(1648,1053948423730757738),(1649,9150548933144977547322),(1650,886401642303803698614343491631),(1651,9150639005135377129515),(1652,8855491099955487432747),(1653,8855364976073895190575),(1654,8412728721890614984857),(1655,12953264191),(1656,8671001163215454716076),(1657,1116978476005138519),(1658,109412029912708484048576559),(1659,133606770819253),(1660,981883686357368922),(1661,8855473044873370263623),(1662,58491062446391488167112047417361137696),(1663,9150422813660022513722),(1664,58491062362195244701993486051009331232),(1665,702645114417979425),(1666,864791745513922593),(1667,136902151053457),(1668,8486186877131357364311),(1669,98967590600860),(1670,41210936217151951820363616151761698872),(1671,72846193360509896333213849),(1672,8929151952371149709393),(1673,316949224232528776009641082936),(1675,8892357587952868016281),(1676,8855504605810728960144),(1677,2596428235151942711924780200886289),(1678,8855401009271242760281),(1679,7896044216647773003834),(1680,12953510045),(1682,8486484108109022879815),(1683,846820508149126330986011484239),(1684,14429536280),(1685,1360145915297792047),(1686,133057081778349),(1688,8486466127797655748697),(1689,869295344940548252),(1690,7084198295981418356761),(1691,7084387477404552478753),(1692,7084391998051778117695),(1693,7084387494448593641561),(1694,131951194415216)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577967,get4 s2577967 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577967 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bec0458665172d 0x52c04d4147828e 0x51a37dc1a7034a 0x3c37d414780c6) (w 0x32ea4b9cbf91013 0x2eb431c4147828e 0x1343a584151a36 0x34c0368bf30b86)) (q (w 0x170e2a1804d077e 0xe0c16583891431 0x18c2e14a19870e 0x18c013862a8b87) (w 0x19825cec08d0116 0x18c0138bab9a6a 0x34c2e18b9d973a 0x34c03488808b87))) (q (q (w 0x5e46264bad8b86 0x15d669d857517f3 0x132603c24b15e1 0x16d22bac0d30aea) (w 0x170c0a3857500d2 0x17da0a3c543175a 0x22c626457580c6 0x51e2e18bad028e)) (q (w 0xe2c0138c7f0c9d 0x1b545a189e904be 0x170e3d787cb0ee6 0x57c19988631001) (w 0xc6c11b4801877e 0xe240118382975b 0x150c40089e90b86 0x170e0a38abf028e)))) (q (q (q (w 0x23432780691a79 0x34c0a3874f0b86 0x1fd22e1c031028f 0x183465786230d82) (w 0x3b463d47f5901e 0xa5c14d87f481db 0x25ca3facb4313d2 0x16d2400c7f50666)) (q (w 0x1fd2400c8011012 0xbc3c447f59a76 0x34ec5a18a9d103a 0x150c06988010fea) (w 0x6822a1c5c3028e 0x22c2ba41a181d6 0x34c68245759102 0x2afa2a1c543028e))) (q (q (w 0x51e2a181470062 0xf7c2a1cac90959 0x53407787e90fc6 0x25f40d281a7027a) (w 0x6d43e986dd0c42 0x1df437d86ff0fba 0xbdc20b8cb681df 0xa844d4847b11c6)) (q (w 0x53640785ef0b72 0x5342e1c0270ca5 0x1f4c3bd86dd0f66 0x1d4c3f381b5022e) (w 0x2d820a6c6ff01a6 0x265c3f884430806 0x93412887910fc6 0x5341d083830472))))) (q (q (q (q (w 0x18842ca861b0d42 0x1bfc08b81b5107a 0x1f7406987530fce 0x51c069875301de) (w 0x53603485ec81df 0x248c077c14701de 0x100c3be86fa8807 0xd40774403828e)) (q (w 0xe341c58af2806b 0x1e44148822508f6 0x1f4c3bd86dd006a 0x1f7440785ef0b72) (w 0x100c39c80590fce 0x170a077c1470f66 0x34c3a980ef0236 0x156a077c1470fce))) (q (q (w 0x165466682011522 0x16e411282f7107a 0x170e02c8a9d101e 0xb8c3f1893b0fd1) (w 0x8dc1c1838104a2 0x1e4411283890b86 0x25f4077836f006a 0x203c31085b90c36)) (q (w 0x1f7406987d30ef6 0x100c39c80590fce 0xd60a3814d028e 0x1a4077c0270bd9) (w 0x1d4c01a808d0ca6 0x2e8a01ac0d3028e 0x1cfc5cf82930482 0x18e43a082d30066)))) (q (q (q (w 0xccc4de874d004e 0x51e3a887430e82 0xccc31380330d19 0x1a64347869f036a) (w 0x349c3c044038d02 0xccc41e85a70066 0x1bbc3c987b1036a 0x100e01889b30806)) (q (w 0x18cc10082410be9 0x24cc37c86ed0dd6 0x170e1df81b50dee 0x6940ab830f0975) (w 0x170c4f4838909fa 0x2fcc01380330062 0x26cc0a3840300c6 0x1e3a187c3bf01a6))) (q (q (w 0x26c418744038402 0x24f2187c9b3134e 0x1bbc2e1c1b50dae 0x19ac32181790062) (w 0x51c0138063061e 0x51e26789b301a6 0x3292187c0d31a71 0x4f42da85f585a6)) (q (w 0x3c3ad87710ef2 0x250426786fb034a 0xc3e0a3830f0c46 0x115c22381dd0df5) (w 0x51c4d38035061e 0x16d44ef8a66861f 0x1de43ab81a50946 0x3c3ad80370ee2)))))) (q (q (q (q (q (w 0xc3c0a386fb03d2 0x272251c4cf124a 0x3ac0d5844d03ba 0x51c4d384a30342) (w 0x21fa04ec9b3061e 0x27604e81471292 0x51e06980311081 0x1d2c3a88ab311e9)) (q (w 0x8dc19985a7000e 0xc7c20187da8343 0x18c333430f8bd2 0x18c33944039566) (w 0x7e436986db0806 0x18c33c4403948a 0x15cc50084030947 0xa141c485a7101e))) (q (q (w 0x200c41e81a11686 0x8dc19989e90c46 0xd404e814701a6 0x2b5c61641a1899e) (w 0xccc4f48389134e 0x34c0d084cf046e 0xc401a809d028e 0x68608a8d2a828f)) (q (w 0x7da0a3c4c9028d 0x27dc42a44038d6e 0x200c1c48285136a 0x18ce31189e91686) (w 0x17a43a88a010945 0x68431544a3850a 0x335c52241a18cea 0x1ade1b68c2c8d03)))) (q (q (q (w 0x16436bc0691109 0x7cc13488ae8fe3 0x1fd636d828303d6 0x15cc30685a70945) (w 0xd4407883d1032 0x51c11b83330fe2 0x100a0a3c0d3013a 0x51a251c1f1054e)) (q (w 0x19aa0a3c4c9099e 0x18341428a0100c6 0x1d0c40788190ae6 0xccc394805901a6) (w 0x51c01a80d3046e 0x2dca04ec4cf013a 0x1bea0a3c025000e 0x24ec3a646fb9246))) (q (q (w 0x18cc1c489410c36 0x1d444f486230c42 0x133c5c846338e96 0x24ec33a47f1813a) (w 0x2eb2400c6730cf2 0xb2c0bc880100ce 0x27a41c48381158e 0x20f42d3809d0c66)) (q (w 0x188430d86231282 0x210401a89a70d6e 0x34c69d80d30fe2 0x270c47940678fe2) (w 0x16ee2dd880302f2 0x113c2dd80630cbd 0x8e439983df087a 0x30922ddc5b90c3e))))) (q (q (q (q (w 0xf2c2dd89c104a2 0x25541c083870712 0x8c44245bb8666 0x18ce1c180530c3f) (w 0xdc2dc852f0e49 0xb2c39883890796 0x1cc439b85bb0c66 0xccc4d380590e3e)) (q (w 0xd403384cf046e 0x19e3f880d3013a 0x27a42d383891529 0x8dc1998067107a) (w 0x1fc4069809d099e 0x2765cf873e80cf 0xa0a033c4c900cd 0x33d43a8452f8b82))) (q (q (w 0x16ee3a6874b0e3e 0x18aa319c27f04a5 0x15d2315c08d0116 0x19c0698069173a) (w 0x15d6660868680cf 0x45408286b7132d 0x17b23f8c6ff036a 0x1fc4329480196da)) (q (w 0x200429f8531004e 0x6d42f68035134e 0x19c37f80d30ea6 0x19c2f680310992) (w 0xc5400e46ff80d2 0x1eac1dd8788862b 0x7ac22e8a328fe3 0x1ebc1dd878c9003)))) (q (q (q (w 0x21061dd86429013 0x23ce1fb80b119e1 0x249600e889707a9 0x13fc23480af0601) (w 0xf54523801d072a 0x76c0ee82828603 0x2bc45889c89267 0x22c453484689163)) (q (w 0x742f8839509fe 0x232446184c9062a 0xc56261801d072a 0x11a4128806912dd) (w 0xe0c27f88b11572 0x132400e8395062a 0x130c00e839507ae 0x2df45b84315899e))) (q (q (w 0x227a234c3150066 0xc5618a8469099e 0xd441a4834f0805 0x237c00e4469855a) (w 0x205c3fa45f1862a 0x217c58489190946 0xc5400e82ad0986 0x17c45be875b1182)) (q (w 0xfec24245f1899e 0x11a449248b187f2 0x237e00e82ad1162 0x312a492c3d90039) (w 0xe44034896f05d6 0x7444f84c9124a 0x5bc0d5493b8be2 0x1a41bf896e9293))))))) (q (q (q (q (q (q (w 0x7444f839105fa 0x24ec4ac839107ae 0xc5444f896d1322 0xc5626785f1003a) (w 0xe462b581171151 0x17c637583bb0ddd 0xc52420c8410c7d 0xc0400e4315899a)) (q (w 0x22a60b8859a8603 0x22ca180c9590601 0x14ca49dc1dd048e 0x1df40fb496f988a) (w 0x25ce1a8834f0faa 0x26f6005800f1241 0x270e1a488c91415 0x277e31680870ca9))) (q (q (w 0xeee3c583bb0f59 0x27de32c89bd112d 0x249600e89251892 0xf62519c3db0039) (w 0xcec3334a919176 0x1744582801c952b 0x206c2714ab9924a 0x267c37a81770176)) (q (w 0xf641948353006e 0x1f341ef841507b6 0x1f4442288df0f8a 0x7cc3ea87130f92) (w 0x7428284c71572 0x141649285d1062a 0x1bd632780870ced 0x249449d83250505)))) (q (q (q (w 0x72c28d4283803a 0x15ec01686490a3a 0x5dc3e285df0c2a 0x19c466781990996) (w 0x2c43ea87131162 0xd4c14180b3015a 0xc5400e8a330652 0x22ea141c9250a0a)) (q (w 0xf62192c3970d2e 0xa0c282c01d1892 0x146e577836a8507 0x1e4c3ad88971142) (w 0xa0c00e8b7d1182 0xf6a141c5051466 0x141600e8283069e 0x1ae228ec1a50d6d))) (q (q (w 0x79418a8505172e 0x72282cb7d0506 0xa0e28282831302 0x1c2431a8c850e31) (w 0x23043ad8b7a8a0b 0xf6c1a88b7d113e 0xf641ca8283003a 0x27dc00e4283803a)) (q (w 0x17c421c89628bbf 0x1ac490803100ca 0xae415d88091082 0x22f426587f10bbe) (w 0xc544b083bb113e 0x227c2608283003a 0x22cc1368bd68777 0x196444f828307ae))))) (q (q (q (q (w 0x10e600e83bb137a 0x177e44f806b1241 0x7421c83bb12fd 0x10e646488b28777) (w 0xa944598b1907ad 0x17c6141801d0552 0x2cc05680b11865 0x7430ac88b07ae)) (q (w 0x19641e984388cb3 0x1a7221cc283054a 0xab43e687750be2 0x22e22f8c01d0506) (w 0xf7c32cc283050a 0x1de466288cf0022 0xdc3be86e90ee2 0xabc18a800b001e))) (q (q (w 0x222a3f8c283003a 0x196444a48099166 0x1f441ef80370faa 0x1c4c3e487c50c92) (w 0x132c2f887f11012 0xabc1528315098e 0xa0c00e83bb0552 0x13f4183888a862b)) (q (w 0x23043ad8533112e 0xaa45be83150be3 0xc56141801d0776 0x225c58146498982) (w 0xc5432488c10eb6 0x2df41dd82a50552 0xc0218ac283003a 0xe0417182dd1716)))) (q (q (q (w 0x741ca88c31192 0xb8e26083150506 0xc063e6877503ed 0xeee00e83950629) (w 0x744c8896d10ad 0xb8e1dd82e3062a 0xeec18a827f0705 0x239a13fc28305c6)) (q (w 0x2c0a171c3951186 0x115c5f143158552 0xfac4d885de8777 0x74171889f04fe) (w 0x174400e84390bbf 0xaa45be85f10bbe 0xa0e141801d0bbe 0x177c141824b1725))) (q (q (w 0x1c0a00ec01d04fe 0x2343a1427f8d7a 0x23432642838c86 0x174609486388873) (w 0x19d22efcb510e85 0x1eea2f8c74d0116 0x2ec41e644398872 0x1912324c01d0526)) (q (w 0x18ae315866d010e 0x2f4232cc08b1105 0x155408447cd8266 0x1b3a2aac01d0176) (w 0x1b3e13385ab04d6 0x182a3f8c2bb07b5 0x1440b5481b804e 0x341c59881b082d7)))))) (q (q (q (q (q (w 0x63461b48419926 0x1cfc288879090af 0x1a1c28886a0912b 0x1ecc2888742913f) (w 0x22e61d5889e9143 0x22f64858c750e9d 0x29ea2f8c5f10f75 0x277c34348c188ae)) (q (w 0x144c28b874e91bf 0x18ac5d5874491cf 0x1e44286878c9217 0x1f8c28687de9243) (w 0x1e0c2878790924b 0x297c28780c49277 0x258e099812d12c3 0x1eea4b6c12d1a15))) (q (q (w 0x315c06d89970a1e 0x1e924c0c01d0336 0x12324c8c7b30a1e 0x14343ec499f825a) (w 0xa5432949bd8fba 0x2f5c45749f78a1a 0xd3c44b4a3388ae 0x71a55fc8ab1573)) (q (w 0x118c4cf4ac98a8a 0x2bce4558a82933f 0x9c582c06b1101 0x2dee01385f696a3) (w 0x1c625bec0e90135 0x15625c8c7d90176 0x1d3c31c8c71052a 0x7468687828ab3)))) (q (q (q (w 0x14ae2958952973b 0xde2519c8ab1465 0x163e00e82410b1e 0xc622d6c01d0b59) (w 0x741e74319803a 0xf2e00e83ca879f 0xf321bcc01d06f1 0x741e343cd803a)) (q (w 0xc7e00e831e878f 0xc6a190c01d0641 0x7413c431b803a 0x9ee00e827a84f3) (w 0x9f213bc01d04ed 0x744f4427d803a 0x26a600e89a893d3 0x159a222c01d0889))) (q (q (w 0x744074567803a 0x205600e8814901f 0x188a29fc01d0a7d 0x743104623803a) (w 0x20f600e883c8c43 0x280a285c01d0a15 0x743fc4a03803a 0x294600e8a508ff3)) (q (w 0x1902121c01d0485 0x740264641803a 0x2de600e8b78809b 0x209240cc01d1031) (w 0x7456c4825803a 0x172e00e85ca95b3 0x238a5cfc01d175d 0x7441448e3803a))))) (q (q (q (q (w 0x29f600e8a7c9053 0x315a5d5c01d18c5 0x7451f4bad803a 0x2d0e00e8b42947f) (w 0x2d824a5c01d1295 0x744684b61803a 0x2ebe00e8be091a3 0x3402513c01d144d)) (q (w 0x7467e4bb1803a 0x309600e8cbe97c3 0x344a186c01d0619 0x7441a4c33803a) (w 0x30de00e8d26906b 0x209a624c01d18dd 0x744b44827803a 0x34e00e80d292d3))) (q (q (w 0x170a033c01d00cd 0x7418745c3803a 0xd600e8034861f 0x11ca54ec01d1539) (w 0x7441b4473803a 0x286600e8a18906f 0x1bfa563c01d158d 0xeac34f401d803a)) (q (w 0x144c04c87e48dff 0x315e37f83d49897 0x1f4457d4c6386be 0x225c27f8afb8ef2) (w 0x318e63187d10ef2 0x256425a8afb09f1 0xae43bc87d11632 0xc7a57dcc630d3e)))) (q (q (q (w 0x282418d4c638b4e 0xfdc4ac4a098a0e 0x12f457d4c6f83c2 0x31ee57185a898eb) (w 0x22ea63fc8c3191d 0x31fc4398917016a 0x72c276818f0312 0x1345d7878689db)) (q (w 0x44c0938285055a 0x308c45887990e26 0x130425f84ed0f8a 0x23a2276c5070986) (w 0x1e72474c18f0312 0x11ea1dcc2410772 0x2a0c34f4c7f883e 0xcfc1a18586994b))) (q (q (w 0x90406d8baa996f 0x32fe43783ce9977 0x1a7a666c2b319b5 0x1da429983d7074a) (w 0x335e4fc87790fa2 0x11e266dc26f07b5 0x16e42f783cd04c6 0xe341e64263852e)) (q (w 0x118c5c34cf1850e 0x240e48183cc99eb 0x33f621180fd13f5 0x2e1a65fccbf1279) (w 0x36c3f64d01825e 0x341601385b68fdb 0x19e43288d0d80c2 0xf1a689c08b011a)))))))) (q (q (q (q (q (q (q (w 0x143c199883d10da 0x345456687e89a2b 0x19428487a10922 0x224688867900c6) (w 0x9c32880310066 0x16da248cd130ea2 0x34143284d1380c2 0x124468986790112)) (q (w 0x1f6025807c8923 0x2e1a248c69f0922 0x346e0c68d05830e 0x1efc691c3ab07b1) (w 0x1fdc0414d278922 0x349e3e887791a4e 0x349c697c3ab07ad 0x1cda248c4910f7e))) (q (q (w 0x1a7a693c059126e 0xa6c40f44918922 0x18ce1328632903f 0x329269cc45f01fd) (w 0x26fa652c7790fa2 0x1fa269dc22f0456 0x1d0a625c50f1896 0x2a842054d3f8bd2)) (q (w 0x350603387529543 0x1460288059117d 0x16bc1bc485b90b6 0x844a448bf8b42) (w 0x14444080590e3e 0x43c0d3405190b6 0x350e541869290b7 0x100a463c8c7063d)))) (q (q (q (w 0x7c41598459084e 0x10b4560440383d6 0x11661428276885b 0x1b926a2c3ab0d0d) (w 0x208427e45d18ba2 0x153e085854e8dcb 0x132410c26704a5 0x145c52f4d47820e)) (q (w 0x14543a24d499732 0x1c0a6a5c8e70f7a 0x1d2c3a687510352 0x1c3a6a6c7470e76) (w 0x1ee43dd87bf0352 0x35326a7c7b50ec2 0x35226a6cd4f0a2e 0x353e05980ad0162))) (q (q (w 0x35463b185170e79 0x112202dc05b0909 0x115c21688c10a9e 0xe9c44b820b0fea) (w 0x11a418e83950746 0x22f415688b11266 0xfac26584c11226 0x1d4428887e88417)) (q (w 0x244c45c831c88d3 0x42c079431d917a 0xc022a7c0f90042 0x3142364c6c90a2a) (w 0x12d427a80d10792 0x3e424184810b82 0x120e1568d4f1aa2 0x1402364c6c91a95))))) (q (q (q (q (w 0xa9436484b50746 0x14061398d4b0552 0x35441558a8310ed 0x14042a78c23055a) (w 0x145c3a54877863a 0x118c2814d538f72 0x355e01b8a3c9aab 0x170425a88771aaa)) (q (w 0x14041568c231aa2 0x84a280c54f063a 0x84230842904ae 0x27ec244848b1266) (w 0x1f9428a875090ef 0x21464288d569aab 0x355e3a082d310a5 0x14543cf82d30f5d))) (q (q (w 0xc82473c8e71aae 0x125c2ff8d578b4e 0x1e7c3ef87d907be 0x17f42368c829ab3) (w 0x1d2c1ef84970b9a 0x239c6ac85150e9a 0x12f46aa8851094e 0xe9c06c86db03f2)) (q (w 0x140443b8d4b07aa 0x11b6105831d0a9e 0x11b2280c5150d39 0x352a236c31d097e) (w 0x17361d585011a8a 0x283a428cd4b07aa 0xaa415286c9096a 0xc741398d4b10a2)))) (q (q (q (w 0x7dc21186f290ef 0xc7457a8c170b82 0x21dc22b882f0416 0x120c458446d88da) (w 0xc7443b846d1846 0x22c41568d4e88db 0x35443128bd68907 0x1eec28b874c8de7)) (q (w 0x35340d3887a90ef 0x5c426984c3097a 0x13d423e8bd691cf 0x326064811088fb) (w 0x130c4738bb70099 0x1bcc23e846b0a0e 0x7dc25f84b508da 0x354424182ab054e))) (q (q (w 0x354465c831d055a 0x11f624182ad0556 0x1bce21580d10915 0x122c230842914a9) (w 0x24cc385848913f6 0x27ec23f810c93f7 0x283e01b8138821b 0x27ec086848508c6)) (q (w 0xc7423e86f30416 0xf7c28b87be821b 0x36c6a9843f0b76 0x1c0a52ac87b10ee) (w 0x2ec57ac70f0a2e 0x29542f385310206 0x354c091804d01b6 0xf5443d8d4910ee)))))) (q (q (q (q (q (w 0x12fc25b84f7034e 0x115c23f84f50986 0x44c283844f08c6 0x99c27f4a55897a) (w 0x8c4e082571847 0x305c2118213134e 0x27ec08684bd14aa 0xc74105847d1266)) (q (w 0x1404343410d88da 0x11f6086885088db 0xc72280c1410e69 0x7d40f483a31606) (w 0x11f415482a50d92 0x4360868d4b04e6 0x7d625a839909f9 0x56446188c90629))) (q (q (w 0x12fc6a5839507aa 0x56618e820b021a 0xc5621586f309e9 0x13d223ec5290639) (w 0x14c175418b8316 0x82c25e83810a53 0x11f618e810d08fa 0x1bce3df85170ea1)) (q (w 0x13dc18a8a0f0915 0xc742148c1708c6 0x354423e88d90556 0x564241810d14da) (w 0x22f41af8d4a821b 0x2ac5a084fc82b3 0x24bc01b83810272 0x56411a848508c6)))) (q (q (q (w 0x4341ca822f06be 0x1f8c288874c862b 0x3142888b98863b 0x2e5c62c804c88fb) (w 0x44c28384bf006e 0x26fc43b8239089e 0x244c261822b03ca 0x24bc1178485062a)) (q (w 0x12f4086823502b2 0x14bc58483151226 0x7b40f7822b02b2 0x226a0f7c10d03ca) (w 0x7bc086848311b2 0x22d218ac24503ba 0x22f46a583951192 0x4340ee8245062a))) (q (q (w 0xc545c98d4a862b 0x2e4c6a889e290a3 0x2144241831503de 0x17b42888880862b) (w 0x434369889a90a3 0x120c0f78933112e 0x7da44dc913055a 0xd644998213199a)) (q (w 0x12fc109492f855a 0x120c44d892f1aa2 0x84e105810d03de 0x84c6a88aed0b81) (w 0x7bc241889b125e 0x1b22109c20b021a 0x352c13986c9854a 0x1d2439e81f69137))))) (q (q (q (q (w 0x2b9a180c3010a2a 0x82c0f783591136 0x84c45e810d1a96 0x84e10988bd097e) (w 0x226e2ff85a70bd1 0xf7c44d86c5092d 0x287424bcd5505a6 0xca46a588b504d2)) (q (w 0x1d0c105874103ba 0x84c3a4839f062a 0x43244dc1ef021a 0xc240fb492f997a) (w 0x7bc3a4839f125e 0x1a1c086821303ba 0xb7a44dc74b1136 0x226c45e82df8946))) (q (q (w 0x77418a81ef086a 0x352a251c7490426 0x205c18088bd06b2 0x7740f7810d048e) (w 0xdc026489b8426 0x226c251874c93c7 0x226c16f44a38e92 0xc540f788bd0faa)) (q (w 0x128c288821303ba 0x7bc1cf892e85bf 0x77416f810d116a 0x125c3ef47498426) (w 0x1d243cf87af0fb2 0x226c45a8269143a 0x7bc194820b073e 0x145410981dd062a)))) (q (q (q (w 0x2da416f810d0946 0x1b22134c4a30a2a 0xd641348497855a 0xb7c0f7810d04e6) (w 0x8c497825684d3 0x352c6a7839f1136 0x7bc08682df04d2 0x244a134c213062a)) (q (w 0x9a613482df897e 0x434183c3071421 0x27f41cf8a48862b 0x82c45e836b0906) (w 0x84c0ee81ef021a 0x1eba105c31504d2 0x125a251c7430a2a 0xc5413481ef04e6))) (q (q (w 0xe9c4588300892f 0x292445a46c9873e 0x82c24b86c91192 0x84c0ee8269062a) (w 0x1e7a086c10d03de 0x13f20f7c7410a2a 0x13fc2318d4918d6 0xf644898d4b184e)) (q (w 0xabc6a5420b821a 0x239a109c10d0562 0x4a427a804d147a 0x12fc245885509ee) (w 0xe642148c1708ca 0x84c086850711b2 0x11ac6a88d4f1226 0x239c27a42699a96))))))) (q (q (q (q (q (q (w 0x11ac22b847f0a9e 0x12fc2838129009a 0x27ec0978d4918d6 0x434613821304d2) (w 0x352457f89131a96 0x82c13489fb025e 0x4346a58c270426 0x9a648984c11226)) (q (w 0x29c5ab8bc510f5 0x14bc0148239147a 0x115c0fb88770456 0x44c6a7844f08c2) (w 0x309c18284651a92 0x9bc094804d1226 0x84c1058d5104d2 0x13ec2838d4b021a))) (q (q (w 0xc142328d4918d6 0x352c6a88c2704d2 0x84c105810d1226 0xe5458487f08053) (w 0x24cc0148483112e 0x43608682130416 0x11b2134c9090e81 0x82c01483ab021a)) (q (w 0x2b4c48c40298426 0x1e0a086c9330db6 0x82e014873f0a2e 0x2acc2278aab0b49) (w 0x84e1ef820114ce 0xdcc57c82fb13e1 0x9be21e85e11282 0xc563da85170e8d)))) (q (q (q (w 0xd92232c4bd0de5 0x2a621b2c8d913da 0x208c2058a250122 0x352c18b891288db) (w 0x352c02d8912862f 0x21f4533846480b7 0x32a410589130652 0x11b42d2831e8907)) (q (w 0x352c23584d30652 0x82c6548201062a 0x12f437983df042a 0x3ca236c8771226) (w 0x2b4c23640f3828e 0x244c6a88d4b08c2 0x2b4c24183651a9e 0x21dc02d844f08c2))) (q (q (w 0x352c4898d53062e 0x244c25f8d511a9e 0x2ec0a089cc80b7 0x12fc6a941478a0e) (w 0xd9652382c0862f 0xca42278a67062d 0x21dc1a58ca90416 0xadc40b838110fa)) (q (w 0xbf425e86f30fee 0x352c02d8d5115a2 0x2b444c289131a9e 0x352c6a88d4f00b6) (w 0x16c3fb822f06ca 0x16e0148d4f1aa2 0x16c3b888b50639 0x1d5c45a8894856f))))) (q (q (q (q (w 0x11a218bc05b0052 0x1db445a434b95f6 0x16c3a585110fba 0x2c007885086cb) (w 0x16c1e984fe88d3 0x299c25f836488db 0x2c007838110fe 0xd4445a875b03be)) (q (w 0x113c1e9832918ea 0xfec22b82b7062e 0x120e02d82b308da 0xf4c2348aef1561) (w 0x16c23683fb0906 0x120e43a810888db 0x125e25286191799 0x9fa297ca3f0ca5))) (q (q (w 0xe54562427f8a8a 0x13fc1c483788a8b 0xb4c2d0844f0b5e 0x22841208ab314ce) (w 0x22cc1b282690a8a 0xa444a805b0652 0x11f218ec31d08d2 0xd9605980ad0162)) (q (w 0x59c38e85110e05 0x9fc2f485a90622 0x104445084cd016e 0x8d411582690a8a) (w 0x7dc45989fd07da 0xd9436f8817063a 0xca4014850708d2 0x8ae02d834b060e)))) (q (q (q (w 0x12fc3af82131989 0xc5c45a82b70eb6 0xd441a5846d0652 0x2aca109c05b0456) (w 0xb4c3e28379120a 0x1ea421183890482 0x1e1c46487990f92 0xa42a2821307f6)) (q (w 0xd2c183846d0652 0x1b7c02d822b06a2 0x225c4da421380b6 0x215441783f909de) (w 0xd7c236821308ae 0x2822109c05b0456 0x11b41ec422b8282 0x123c63a88b900b6))) (q (q (w 0x22f2109c05b0426 0x22f2134c213097a 0x1f6215bc213097e 0x2e8c33f809d0a2a) (w 0xd440f783290052 0x904109805b117a 0x16942c98b78860f 0xc5e12082d30636)) (q (w 0x14542388a670e95 0x164c15b8307062e 0xca4014831b0b4a 0x7bc1348d5505a6) (w 0x84c02d88bd06a2 0x564446830083df 0x84c02d88bd06b2 0xe9c0f784a31492)))))) (q (q (q (q (q (w 0x22f41ac81590602 0x1e320f7c21300b6 0x9a6014873f0a2a 0xe9c28a88610fbd) (w 0x56445e83590602 0x84c13481ef00b6 0xadc430874c856f 0xc041d3826903de)) (q (w 0x84c45e815906b2 0x17346a5405b80b6 0x7be0a0816882b3 0xb4c33f83df149d) (w 0x352c02d83d68427 0x1fc4651415982b2 0x9041ef8a02856f 0xc1e4398ca28603))) (q (q (w 0x16c489846906ca 0x13dc242431782b2 0x12d4272895917b2 0x32a4697868e863b) (w 0xb4c18b84c100b6 0xd9663a84648697 0xc5e0ac834b062e 0xd2e48988ff1141)) (q (w 0x16c69788ff0d21 0x13d21fcc2cb062e 0xf2602d8c6b0792 0x12fc6548baf1aa5) (w 0x141c091804d0982 0x51a211c11302b2 0x12fc06d8d5307be 0x141c02686f310ee)))) (q (q (q (w 0x1264526827888cb 0x112c1ee823908d3 0x13ec25384651382 0x108c6a4811f01f2) (w 0x2bd414281130282 0x21ec2618b8114f6 0x10a41e484bd0de6 0x35446a7838111b2)) (q (w 0xc5c1a583f910fa 0x228a236c1590596 0xe1c0d3802501ce 0x1c0128bc681cf) (w 0x2304142842288e3 0x2bd423888a310aa 0xe1c0738d490986 0x12f401483c908da))) (q (q (w 0x353c1c088d90852 0xd2c1fc887d1aa2 0xd2e0ac82cb062e 0xa4236c02304a9) (w 0xd2c22b8387073a 0xc5c1fc887d0702 0x11a218bc1590596 0x2704253814107ba)) (q (w 0x39c07c84fb10f6 0xa1457a84231a92 0x215446083c90986 0x12f4379802908ae) (w 0x353c1c088d90852 0x8e448981591aa2 0xe041ce846d070e 0x244a073c3870052))))) (q (q (q (q (w 0xd2e6a88d4f152e 0x244c25e84c10a51 0x564230834b03da 0x10a4552434b81ce) (w 0xfe66a88d4f1226 0x11921cec39d09fd 0x2bd4089811f0b56 0x13ec25384c314f6)) (q (w 0xe7453884ff06f6 0x244c25e8d511a9e 0x185c223439d90f6 0x129c089812308ca) (w 0x23641bd84fb14f6 0x2bd443d8d511a9e 0x12f41ce8d490986 0xfe427f89130792))) (q (q (w 0xdee0ac80e70696 0x2ad21a5c34b09fd 0xdec1a583990982 0x39e48980e7097a) (w 0x19fc2be821d1449 0x32a43028a670402 0x16c41bc84c104de 0x17842f286c10b2a)) (q (w 0x56423583df087a 0x1bcc12084d3062a 0xeea18ac913097a 0xd2e01484471846) (w 0x1304654820115ed 0x21dc12084ff0712 0x354c43e83170696 0xd9424782df134e)))) (q (q (q (w 0xd2e0ac80e71226 0x113c22b831510ed 0x21f416f8d530696 0x39e18b815901ce) (w 0x2ee43ac82050a31 0x180c1ea82850cfe 0x254022826f0712 0x16c4260849d06f2)) (q (w 0x17842f289410b2a 0x90426983df087a 0x12fc6978698808b 0x39c63a844f008a) (w 0x11602d8159062e 0x5641fd875f060d 0x11602280e700b6 0xfec0228771060d))) (q (q (w 0x16c0ac80e708ae 0x230c5658bd8808b 0x16c1fd8045072a 0x246a022c15901ce) (w 0x84c3b8426f896a 0x230c417875b0ebe 0x20bc3b842138982 0x2f64109876c85bf)) (q (w 0xa1427c84a707fa 0x84e1378c7507aa 0x1db43af83010ee1 0x129c1fe831d0776) (w 0x123c4d383170052 0xe9c1ca838918ea 0x16c0ac80450426 0x12fc02284fb01ce))))))))) (q (q (q (q (q (q (q (q (w 0x114697889e808b 0x42022c05b01ce 0x1d6a073c00b001e 0xb1c02641598982) (w 0x84e0b8819b0352 0x16c1058757060d 0xa402282690f0e 0x1164078aae8053)) (q (w 0x31cc39888d10e01 0x27ec2728bda80b7 0x229c02d420b8982 0xdc026850b034e) (w 0x9a6089802911f6 0xb4c190426f8a9e 0x27ec261826e858f 0x12fc10588550982))) (q (q (w 0x4408a88d08417 0xa42da8881119e 0x10ac134848a84df 0x13451e826f001a) (w 0x23ec01b8033005a 0x115c25f84c31162 0x7dc46c82e0801b 0x257c07a826885c3)) (q (w 0xb84214848b09ea 0x213c26188b1014e 0x115c25f84c10416 0x36019800d096e) (w 0x32134cc1714e1 0x82c427826908c6 0x24cc45884bf0982 0x82e1fe8c9a801b)))) (q (q (q (w 0x9a6005800f04dd 0x16c5aa8cc111c5 0x14c414281a70b76 0xa4310861b0a7e) (w 0x9a45418bd7089e 0x22ac1558807009a 0x270426182b1055a 0x9be01b84bd134e)) (q (w 0xc0622b882f17ad 0x9a41058ae11479 0xc0401b8807009a 0x130c45582ab04de) (w 0x9a4374426f8562 0x130c27e820b006e 0x201c026420b8562 0x9be137820a84d3))) (q (q (w 0x3413783890415 0x21c2e1400d897e 0x111c1328be28417 0x118c36784fe84cb) (w 0x12644a0862284df 0xb4c4dd8780862b 0x50424e82cb1342 0x6cc311894109a6)) (q (w 0x34261873f0e12 0x15434643178052 0x26843c782d30f02 0x25ac260800d09a6) (w 0x1c240d986231282 0x1c9401484c30e7e 0xf7c006878f062e 0x343c484bd0f1e))))) (q (q (q (q (w 0x26e44104317897e 0x2704223802509fe 0x3418b878b08ae 0xc5c3c5845719b2) (w 0x17ba006c4bf001a 0xc5e23d8025901e 0x1cfa0ffc1ff0809 0x46c23c431d998e)) (q (w 0x11449884da8697 0x72c01443658a16 0xe7608b804486f7 0x9e21e4c3ab1131) (w 0x126c31043b98772 0x108e158848887f3 0xe1a215c4c91911 0x14b428544658496))) (q (q (w 0x300458c8d1688d3 0x15b45cb823688db 0x66c35f44718eb6 0x109c245447d8d72) (w 0x128e2f1850a8937 0x1fc21e6c2a10799 0x325c44b84b586c2 0x13be14883ce89b7)) (q (w 0x55c5118c3918a1 0x2dfa27ac0e105aa 0x3ac4e04529894e 0xe8c2128ba88a5b) (w 0x8a41084545912e 0x109c061849b0822 0x8460b0821a8187 0x9e410dc5951079)))) (q (q (q (w 0x32e06584108a9f 0x1c0a234c24108d1 0xeac54245058a0a 0x143438c8683172a) (w 0x15f601489150e3a 0x1a0a28ec9a70a39 0x24dc38045bb8756 0x26645ae45cd80b2)) (q (w 0x1d2a2f0c1070212 0x86c33f4603942a 0x15cc3068a008d1f 0xa3c14485868d73) (w 0x1c5425f871c8513 0x72c0688cdc851f 0x26438c46bf839a 0xfb4208457d8afa))) (q (q (w 0x73401446c9898a 0x1b6e631883c8d9f 0x16ec03f46e98402 0x1a0c01888cf0096) (w 0x30fc100828e8097 0x1c62147c2d30642 0xa428986cf024e 0x173441e804b0e1e)) (q (w 0x1c2432e828f0b4e 0x144c2be428f806e 0x29d41bc457d8052 0x231434146f3894e) (w 0x1d24029886a8e93 0xc447847498202 0xa3e3a4870d051e 0xa3c23e81011765)))))) (q (q (q (q (q (w 0xdc3748708851f 0x1c544c7870f0afa 0x131c25e88db098a 0x164025828f0e36) (w 0x102a025ccb10e02 0x333a147c3e5017a 0x72c0e6815b01a2 0xa41d583c909fa)) (q (w 0x270a1e4c7bd0d3a 0xb4c45f43e5869e 0x128c221457d948a 0x1ce40ba871e8947) (w 0x118c096892c8e93 0x12f405480291222 0x21e40b4475b898a 0x130c06947878aa6))) (q (q (w 0x2a4231892c81a7 0x40e08b81028f33 0x2d823e2c8170019 0x1f5639b87e101b6) (w 0x20ae155882b0b81 0x72c068815b170d 0x35442a484f839a 0x1cb40d640d58e16)) (q (w 0x72c4af86be90a3 0x3645d54861834e 0x55435f81a690d7 0x8c31941558396) (w 0xd6c1b08a0a8c67 0x21de3af8b9690eb 0x126243dc45705bd 0xf7c18a487d9282)))) (q (q (q (w 0x1e242fa877e862b 0x1dfe3c0878f0f16 0xc6a446c9290f71 0x188c2d189e9133a) (w 0x2c6451a87a2912b 0x226e10082c68f47 0x119a44fcd3f0e81 0x2dfc34d4467874e)) (q (w 0x22e60da80509143 0x1ef245ec029107a 0x318c45e48bf9a3a 0x2ca42de87bc91cf) (w 0x16b628785ac91f7 0x265c4c0850f0e55 0x242604c893a920b 0x9ea489c9330ead))) (q (q (w 0x87c20f491b852a 0x24b619a831e9253 0x24be01b815f18ed 0x6ec49789370dc5) (w 0xd5a497c05902be 0x16437181a50296 0x1b8e49786e10dd6 0x34a375c0630a11)) (q (w 0x1b8c2e688b90a0e 0x24bc02546e3925e 0xdc371492f8dc6 0x1c943ab86fa9277) (w 0x24ec371892f00b2 0x1bee25783928dc7 0x24be667850d0189 0x1a82475cbef11d5))))) (q (q (q (q (w 0x244426488eb0a1a 0x244426488eb0d3a 0x143c32940d381a6 0x2c2444b48eb8c8a) (w 0x22c4445889107b2 0x143434e488b855a 0xb2c18c493b8d42 0x1d442fa874292bf)) (q (w 0x25ae3a6874b0e82 0x1d343a583150ea1 0xccc1e543158052 0x266619983ce9303) (w 0x122a4afc20112bd 0xfec07d49a18b82 0x26e608b8ce881f7 0x25ca4ddcc4b0051))) (q (q (w 0x26400649738692 0x10ae263842a801b 0xa2484c9090051 0x6ec28f44ed89da) (w 0xf3628983cc8a3f 0x19a277c51309dd 0x7cc40040678a1e 0x98e28982629003)) (q (w 0x22ba081c1b50205 0x22ac5eb48af9162 0x255e4ab86e29387 0x32ea216c0ad0859) (w 0x7cc20149cd80b2 0x100e0148d4083e7 0xe424f6c3f114c5 0x2643e241b5836a)))) (q (q (q (w 0x15de28a85768723 0x30a3e2c50d106d 0x14418a40c38246 0x11ce28b8472862b) (w 0x13d22acc0510ab1 0x144456340eb81d6 0x84e02c821289eb 0x19a288c1010dd5)) (q (w 0x79c400406789a6 0x20062868c328dd7 0x7ca2aac1bb0aa9 0x144c54e41f383ce) (w 0x27c61e98b8a906f 0x12924fdc0af1451 0x16b224bc49703c2 0xfc420345ad8666))) (q (q (w 0x2826263847c9407 0xf2222cc23908b1 0x29ac55843c993ee 0x1e4a4fbc8c31192) (w 0xee61dc827b1a4a 0x348448b89e71a65 0x1ebc4ba87aa93cf 0x732507c7930c86)) (q (w 0x284644c83a31876 0x289639a850d0e71 0xc7a069c9e701a5 0x130c06949e78652) (w 0x28a610d897481a7 0x2e0a526c21b0771 0x1912483c201120e 0x34dc3954a4f822a))))))) (q (q (q (q (q (q (w 0x197c0bc873894ab 0x299e0bb881494c7 0x722535c0e30191 0x9042a740cd819a) (w 0x1d263a487008a9f 0x1c643a781750fcd 0x2b4411482c094db 0x76c243848b08c2)) (q (w 0x29d641b87e68583 0x2a5e5f0886d1079 0x16f613c8a810b79 0x290a540cb1504f1) (w 0x23041804a9981b6 0x2a9620c89ec953b 0x1132555c2010631 0x111a557c44701f6))) (q (q (w 0x173c48f48219042 0xe244da45cf84f6 0x2b1e67d878c956b 0x2c4a565c01b00bd) (w 0x8da182c3050fee 0x22ac46c42378ada 0x15d62ba86928adb 0x2b863a782910e7d)) (q (w 0x2752573c2910e69 0x90a4eac09703b2 0x9dc121c25b03aa 0xccc263823695db) (w 0x326415d87a295eb 0x1e8e06c8a428577 0xf42548c4b51521 0xf4651a8c111166)))) (q (q (q (w 0x30f23fcc2d30ff1 0x2b2c44b4a3581b2 0x2ac056818d13fa 0x2b2e1d383a30756) (w 0x2bc2638b8f1421 0x2bde08c8bae9423 0x1d3438b89b70fc5 0x286c37f8b36936f)) (q (w 0x13a427d4af981fa 0xfe2274c1cb01fa 0x1a4434182d30282 0x129c59b83950756) (w 0xa402c80fd09f6 0x3f657c84e90986 0x2cdc1d581a70d09 0x8da07ec0fd01f2))) (q (q (w 0x130407c80fd034e 0x13a6120827881fb 0x2be610083df1429 0x2bee1d5869718c1) (w 0x2bc0e680fd12a5 0xcec35c4b0381a6 0x2c4e099849a9613 0x10b258ac0d312a5)) (q (w 0x1d0a216c457145e 0x2c52594c66b02e6 0x194259bc4fd02b6 0x2d063a887e5190a) (w 0x90428585e30879 0x2d5601487430e9a 0x1f621a5c2950695 0x1f943d787df0bea))))) (q (q (q (q (w 0x45c23c4b698f3e 0x1e4c57c87aa96f3 0xf6a3c9c7b30f5a 0x24da5bfcbdd176a) (w 0x8242024b8b81a6 0x1e4453a87c08413 0x1f04046865294eb 0x964130843c9733)) (q (w 0xeb61d689d29747 0x1954349808b0d0d 0x1ccc1ef87309753 0x2ed65e487169767) (w 0x147a5e2c3331031 0x34ec0fb4bc781b6 0xfac226435d86ba 0x2f2658c83d887d7))) (q (q (w 0x4e25e6c59504f9 0xeea5ebc70b01aa 0x15fa53bc45714ee 0x85c16b82d1040a) (w 0x29fc1ef827d1746 0x178c2c9824109d2 0x208c1bb42058a16 0x2b3432e42d18a16)) (q (w 0xc06180885485af 0xdde14980891031 0x217a2bfc0d31101 0x8d62178431046a) (w 0x1e5a217c1130089 0xfbc3d387cf1856 0x1da41eb479787ea 0x17d432647a79316)))) (q (q (q (w 0x26643dc498b8c96 0x1124ccc79b0fba 0x98441f45658aca 0x172e19a85ca907f) (w 0x1fd25edc5a70635 0x26a43a74bdd8b82 0x11925f0c7450c72 0x143c670446580a6)) (q (w 0x9c2eb4bef8052 0x22e41b28b429847 0x175a1b2c117037a 0x322c1eb4c2b80d2) (w 0xb4c1154c3387b2 0x30ee03585ec8457 0x1d3241cc8390bd9 0x4261ec64d0236))) (q (q (w 0x312e0358d290112 0x221262ccd090f71 0x130c2f64c618062 0x177614285dc98c7) (w 0x1732635c06918c1 0x20443e04a2b9456 0x3252408c70f0cda 0x8340654c738756)) (q (w 0x1640d2873698ef 0x322601885b6990b 0x321402c87370296 0x34c38d414b9a4e) (w 0x52c37e81bb1172 0x12fc2b387e88297 0x52c5b080bb0fb6 0x552642c0d30e36)))))) (q (q (q (q (q (w 0x2cc468d41558fa2 0x325625f87da9917 0x22d20aac1550349 0x1afa64dc3d713ba) (w 0x335c3df4ca39926 0x1f4428689bb0fd2 0x213c27e4ca98ef2 0x32e60a5853e909f)) (q (w 0x1a7c48b83ab109d 0x13fa65dc9bb0f7e 0x6245c34cbd8dfe 0x32f422f81cb031e) (w 0x30d408989cc997b 0x32a40e68b310f1e 0x72c0c78189170e 0x14343f48cbd0fc2))) (q (q (w 0x26ec3df8cbb0fca 0x1ec40aa87370dfa 0x52c6218cb8939b 0x2e429185469887) (w 0x32ee29f8531020e 0x111445bc8b702cd 0x32ec08981cf02e2 0x1ddc36c853f0622)) (q (w 0x34c38d814b0f9e 0x55439b89cd0f62 0xd144c649cd8dfa 0xe2444c884e9977) (w 0x52c4dd849111c6 0x344454687e4997b 0x32f61398cbd0522 0x330660088bb1a2d)))) (q (q (q (w 0x1efc3bc87d11149 0x301a452c9cd197a 0x11942db4c079362 0x2734452878f0066) (w 0x4646548c42997b 0xb6a621c7e10e6e 0x16743f4881505ea 0x1425f8bfd1602)) (q (w 0x58405c87db12ba 0x32143ea8bc7027e 0x34c38d87770db2 0x168c39b80db00e2) (w 0x26ec28588a70c46 0x160a587e10f7e 0x2d0c0bb803b00e9 0x257425f8bfd0fd2))) (q (q (w 0x188c29e80710fb6 0x15540a587bf1376 0x1c6c3df89bb000a 0x1f8406d836f01a6) (w 0x310c3f2888b0e6e 0x1bf465e84910ef2 0x22943c789cd02aa 0xe84598884e800b)) (q (w 0xe54309413f8d3e 0x194216dc9bb0f7e 0x164e68005027e 0x269c2078041137d) (w 0x2f143df4041980e 0x4fe0a58285055e 0x26041c4883b1a25 0x1fa409f8a910f7e))))) (q (q (q (q (w 0x1de43e884bf12ba 0x52c41e886d0922 0x1433c82db07fe 0x4fe4e688a50f1e) (w 0x147c0898c8b039d 0x36c298813f0fb6 0xb6c02087e11972 0x1cdc069871b0dfa)) (q (w 0x2734452878f02aa 0x1552020c0050cf2 0x269c60387e101b6 0x34c38d86fd0fb6) (w 0x22943c781550e6e 0xcc2db413f939a 0x11fc63b415580c2 0x13fc0e484b907da))) (q (q (w 0x34b45c38d1b150a 0xe243f282851626 0xccc4c089a91032 0x12fc4ae886d0fd2) (w 0xffc44987bf107a 0x52c3bc87d1027e 0x22943c7849101a6 0x19440028679139a)) (q (w 0x224c3df40418082 0x1433c80411376 0x22943c787790fa2 0x1bf40a5839c800b) (w 0x1d440bc808b0052 0xa1c5524041800a 0x209c40c82fb043e 0x1ddc36c89e1102a)))) (q (q (q (w 0x22c1df80290296 0x19e41a2875102f2 0x19e4020802d0f1e 0x1b642934041800a) (w 0xcfc1a18caa827f 0x1fa216dc9e911c6 0x1e8219fc0410982 0x19e40a5833f0b96)) (q (w 0x108a19fc0050ea2 0x1c6a1a1cc2719ea 0x31ec580440f8986 0x52c1c082cb131a) (w 0x11fc05d8c9488ff 0x1d440b983890dfa 0x130c38d87e9000a 0x19e402087e9067e))) (q (q (w 0x32dc14688188083 0x22c2a385270b06 0xcfc016878e867f 0x1ddc36c838b071a) (w 0xa43a8814b0f9e 0x1b6416d433f800a 0x22c0a587cf0eee 0x1401487510cf2)) (q (w 0x1fa4194800c85b7 0x1f941df89e113d2 0x52c37e8173073a 0x1401487510116) (w 0x19e43d8833f05b6 0x34041a142db8082 0x28043f48a05184e 0x203c1c488030ae6)))))))) (q (q (q (q (q (q (q (w 0x52c15889e90c46 0x143a8808b0052 0xe2c1c6881e867f 0xcfc3f289e91032) (w 0x52c3e787770db2 0x143a8808b0052 0x130c3f4433f8f62 0x19e419f83450687)) (q (w 0xb6e16d871b0082 0x20641c5828d0b0d 0x21b46788cb713d2 0x1f3c09f833f907a) (w 0x1ec4014814b0eee 0x22c02082db0f1e 0x10600287510cf2 0x4fe0bc83430e35))) (q (q (w 0x22c01485c3173e 0x143a88651022a 0xd1465f42db8dfa 0x19e223fc08b02f2) (w 0x4fa020c04105b6 0x364082413f82e6 0x1d4409f867885b7 0x336c1ec413f800a)) (q (w 0x1043df87790a7b 0x19443f28113057e 0x4fc49e839d008a 0x32e42bd87510922) (w 0x52c00280290dfa 0x1942020c0410f7e 0x1de43e8893d09b6 0x15cc02087510dfa)))) (q (q (q (w 0x14014814b101e 0x18c020413f8922 0x1d443f481750e36 0xf5a09fc13f000a) (w 0x4fc1b1859d8dfe 0xccc18f413f8082 0x240c13c45cb8402 0xe1c1c082390712)) (q (w 0x207e1b68bd68c27 0x115c27f838911c5 0x12443df80290296 0x20ee1428005027e) (w 0x24c41c489ef16f1 0x1f94427c50b11c6 0xa437e814b1076 0x1d4409f84910f7e))) (q (q (w 0xc5a41dc285000a 0x1b641c748a5959e 0xd0405d817a9207 0x161c2b487d507c6) (w 0x2840cd8bdf0b92 0x1ddc36c81ad0a4e 0x14014814b0f9e 0x4fc3df804100e2)) (q (w 0x229448186fd0fc2 0x20642f182f7071a 0x20ec28585c311c6 0x1f3c3bb86d9022a) (w 0x1efc01486fd0296 0x4fc00287510922 0x34340204071850a 0x1c6038865102f7))))) (q (q (q (q (w 0x184309806505d5 0xa40aa878f007e 0x10409f84910f7e 0x1c43d8817b050a) (w 0xb6c0d3403f800a 0xa465c85310296 0x1cda020c6fd000a 0x14c43f080411a56)) (q (w 0x1bf400280291972 0x1d440bd8651022a 0x207a020c6fd000a 0x1c642a8a9b09ca) (w 0x1c43f282a1109d 0xfc0bd86510082 0x1d4409f87bf0922 0x52c37e80050052))) (q (q (w 0x238c4078b44800b 0x46c15089bb0296 0x2354682403f8922 0x10600288570396) (w 0xfc3df887507b5 0x1043a887790fa2 0x1f4443a859c807f 0xdc00c40418ef2)) (q (w 0x14328803f0082 0x1200ccd0d0fca 0x5cc022403f8056 0x52c2db80690e36) (w 0x19443f2811b0a2a 0x9423c40418922 0x140a58037186a 0x1fa4286844f0226)))) (q (q (q (w 0x2e1c27d81890fca 0x73446a80d1032e 0x1043a880d30396 0x6433c803f000a) (w 0x344a00cc0050062 0x2dda012c0050062 0x30d44ad403f8472 0x165422784e9050a)) (q (w 0x1f840a5883d08d2 0x5dc0b340418f1e 0x4fe19d831e80e3 0x1f440aaca9d0e15) (w 0xb6e434847a82f7 0x1a7c3bc87d118e5 0x52c022811b0ca2 0xdc413b43e38a2a))) (q (q (w 0x19e45fe8cba89cb 0x52c40c8025077e 0x2e1a012c9bb0922 0xbc3284515940a) (w 0x140158d10805f 0x960028037004a 0xc1a2b4c4cb0f41 0x1f442cec6df102e)) (q (w 0x1de401287bf0032 0x184e08981548b6f 0x1b660ba84bf0fd1 0x52c05b8ae30a7d) (w 0x1b7e36c81bd0052 0x3640208bcf0f61 0x444644802b006e 0xa42db80050dbe)))))) (q (q (q (q (q (w 0x133438d4041837a 0x1d42020c0410dbf 0x1042020c041039a 0x14fc0fc83110bf2) (w 0x2dfc19d850d0db6 0x346c0c486790fd2 0x1f945c389d70396 0x49c090811d0e36)) (q (w 0x943df814b01a6 0x16dc1f68569000a 0x1b6436f45698082 0x52c02285690ea2) (w 0xa402081130922 0xf5a020c5690ea2 0x19e41b18569994a 0x1fa402285b782e6))) (q (q (w 0x52c0de8a3f0052 0x17e601287bf0922 0x7343bc86251385 0x1e8418787b08db3) (w 0x1f441568ab713ee 0xf5c19480410ef2 0x209a36dc0250f7e 0xd6c3f4886904fe)) (q (w 0x943df814b06b2 0xd6619480290082 0x2f54328811b0bf1 0xf5c36d87e506b2) (w 0x1efc3bc87d1112e 0x169c3a8815f004a 0x52c36c8029107a 0x1f445e4869e86b3)))) (q (q (q (w 0x943df83590ef2 0xd6437f897e86b3 0x641acc0250f7e 0x17e601287bf0572) (w 0x21cc608835f09a1 0x943df87790fa2 0x17e40f5815f0082 0xca40bb88008d3f)) (q (w 0x1fa467683db0cf2 0x17e434f87e50842 0x52c3bc87d103d6 0x1043ed80250f7e) (w 0x942b487be8843 0x52c40083290842 0x28fa2b4c0410fb6 0x12443e887510c26))) (q (q (w 0x17e62b487e506b2 0x17e4002812702f5 0x5ee1ac85690fca 0x5c40ba81cb0ea1) (w 0x16dc3df417b82f6 0x5ec3f48421004a 0x55400c45698ea2 0x1d442b480450226)) (q (w 0x12440a587d10052 0x48428a401986b2 0x1f445d28897039a 0x1044d380050ef2) (w 0x10841ac80250f7e 0x6600c817b0fd2 0x1de4012888b0f7d 0x27f435c867882f7))))) (q (q (q (q (w 0x52c3bc87d10652 0x1d4401287bf0922 0x315c00c871b01a6 0x14dc08d802e86b3) (w 0x143a884c30fd2 0x5ec3f2880f0bde 0x34c01480410fb6 0x113c00c871b0296)) (q (w 0x1fa4362880c800b 0x1043ed880f0c1a 0x140a580d30052 0x943df83d50652) (w 0x6438d817b0fca 0x1bfc00c871b0986 0xb6a002c0250f7e 0xabc328811b0986))) (q (q (w 0x203c2f78005050a 0x1efc0a5817b0fca 0x1d440148041004a 0x1600c871b01a6) (w 0xbe0bc833b09e9 0x20f40bdc5951705 0xa40a58285131e 0x1e3c00c871b01a6)) (q (w 0xabe02087db000a 0x943df849107c5 0x6438d80d30ea2 0x2d0426d867885b7) (w 0x1de43e8841502f2 0x1043ed80250f7e 0x6438d80d30ea2 0x1623580050f1e)))) (q (q (q (w 0xd0a1f1c019081d 0x203c2f782db000a 0x6438d80d30052 0x118445740058296) (w 0xf8c3f4835903d6 0x943df80050fca 0x34c014880f055e 0x1040a580190e36)) (q (w 0x6619d88e6800b 0xe3a012cc711a55 0x208c0db8b6108de 0xf7c251825d0a16) (w 0x19943388a0a8083 0x19820a5c349069e 0x16432f81b31716 0xb5212ec31317d2))) (q (q (w 0x97441484a708ce 0x19c433288b30652 0x19cc1a8867b0cee 0x24320a5c14b0996) (w 0x22cc0a586650ce2 0x52e1a786710cca 0x195210dc21b1771 0xdaa0a5c14b1a5e)) (q (w 0x97622b8aad130a 0x12157c02d0ccd 0x80c13d42db898a 0xcac1e1837913e6) (w 0x23b2101c331078a 0x2e0a1a1c38b071a 0xd2641e8595078a 0x8ea1acc4e5078d))))))) (q (q (q (q (w 0x150413e8241051e 0xd64146828711da 0x22f4285886d1046 0x80416682d31172) (w 0xa3e015862a8477 0x196c45e85950475 0x19bc3318657051e 0x8ee33681bd0a2e)) (q (w 0x19a41c7c02716b1 0x8ee315823b078b 0xa3c63383490789 0x19b40de85170476) (w 0xe3c315423b8c56 0xe3414383c6851f 0x8ec26286728693 0xa3c33482d3000a))) (q (q (w 0xa3e0348b7a8477 0x169c2d882030635 0x17dc41e80430b2a 0x19bc32b838f0cd2) (w 0x80e28b828f188e 0x13040a086bd0889 0x80c5ba84c7000a 0x311c32e8517037a)) (q (w 0x19945cb8a55051e 0x18ac33681bd0476 0x8ee25e80048407 0x80e3158203055d) (w 0x19541018a9f0cd5 0xabe2638004851f 0x144c33d80990ced 0x292c1fc438f8a1e)))) (q (q (q (w 0x22ac43043c58282 0x1c64289870e87c7 0xe3e1c7866c881f 0x244432983b50f81) (w 0x1ebc28987a4876b 0x1ef457b87828843 0x1bc43dc870f0c8a 0x34c295446791f6)) (q (w 0x1ef420a88108923 0x24443e088f90f72 0x288c0ab82d489cb 0x143c1e74157834a) (w 0x19ac19d87b28a2b 0x145e18f832105a6 0x264674851316a5 0x2fba295cbad120a))) (w 0x134c67045698a26 0x2ae455b45b78052 0x5f9860e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1982578),(4,1026919682631073931),(6,136905372663886),(8,80274013634576),(9,45195780318025012126042923592916860945),(11,1950097124108599303),(12,7084094707692833464345),(14,1117019163707048033),(15,68010047175517434285293712),(18,91282754682830183748558895),(20,1572993),(23,8117112375820232933401),(26,9150666050926625685601),(31,1630424025011150890),(32,21269980679566345038755786359222616098),(34,4722659250934043246624),(36,963229180482502800010052812884),(37,12215246902),(38,11677450286),(39,120960440311955),(40,12885426239),(42,1089991520709730461),(44,516155),(45,747786514375157185347024453679),(46,98966583836818),(47,65289816507438526236926088),(51,126456119107681),(56,11437526295343385591833),(60,122407908650548009959440401),(62,1286291),(66,120958695678109),(71,9799024675),(76,16712081601),(77,106664104706186),(78,8486466157489234174016),(79,15234908298),(80,26911473698),(81,106663970488458),(82,106664238923914),(83,106664775794826),(90,107214464712872),(95,1324087980348203014),(96,614091105974070521880817033383),(97,72846304045474638944657577),(98,1116991675178483832),(99,100067236446375),(100,8486322025807343861928),(101,8560329705973257519281),(102,106114684625063),(103,68917073748282960456048834),(105,1581239),(106,132506923434153),(110,54979474079787),(111,477436539975327778),(115,13087408144),(117,599235522975885525957647655083),(118,1058470171944280203),(119,136349240926328),(120,102266259734699),(121,73148646149317538956542123),(122,1053944578930204810),(123,1053944579064422538),(125,130304208887976),(126,136904298602669),(129,11142342363015744405542),(134,5050899416769298818574337200218316),(159,1540297598853234713),(162,1378133375436873746),(163,21436154476303134535663187721095340074),(165,123709487775768),(166,136351723896952),(167,1612416766616289350),(168,837769598330101906),(169,1089971177462849682),(170,132506923598000),(171,9150675063626861600940),(172,16711704662),(181,12483764403),(182,103371422700298190545748056),(189,1932100870829899855),(190,123709890707514),(191,8633913992795529773222),(192,74961665921321318558793817),(193,284758853980834193189330411567),(197,9187577554574280925337),(202,1116998273120780461),(203,134702591033496),(208,747786511497275894337924096024),(212,163354646046384696539016463816118745096239),(214,6711361570),(216,1035926881885814886),(218,4169256925423617753120),(219,13208386729564038815782),(220,9150666047630171045977),(241,14499591248083033849922),(247,11437499273745889943590),(249,9150670557277851328681),(250,16711901397),(253,2028466291749552967052931537059858),(255,13208337187768711700553),(257,8264825942197380849688),(258,174243681686432774924282416076835116269602),(260,59485062437019639940397353020015870024),(261,4722659247634904195089),(263,1040449725382910154),(264,7302553858654636807933865931235379),(265,2609439025261979986891490857306985982417395767),(269,38689574240771459292643390),(274,12987016787981905813536),(277,319423290110645817527809540151),(282,9150634525732053311656),(283,14362820694),(285,2039922),(286,200118633341003),(289,454634856505789181738788928763192979030086),(292,129207784661197),(297,981897982156300426),(298,1053955576194228362),(299,1053962173263995018),(302,9150670557277314531480),(305,15200626076826045120544),(306,8707921672962785812686),(308,105565331505198),(311,132506923409581),(315,1504246261309063238),(316,183623811194954),(317,183623811194950),(318,183623744045126),(319,1116998272919207993),(320,2973999),(321,8043645186437167136801),(324,123314603015258981840576578),(327,1008889883777048600),(332,1950117466483327023),(335,8855446057364291846193),(343,1761394),(347,1026944424595701905),(349,9187505493130475708561),(352,596757225045815161483655962800),(354,9150593984536695742522),(355,1540294300586926150),(356,8855446076609974075592),(360,2596430711636742487448671242993698),(362,134156526633132),(363,1121502422301589528),(364,1085496717980950733),(365,1892466),(367,15839289450),(368,8412701698093559070867),(369,1843419),(370,986406528444915883),(371,133605428519059),(372,981902380739747986),(373,1089988771796639890),(374,1089990970819895442),(375,1089990970954113170),(380,113652751997893262736949304),(384,1085496718383677640),(386,72846340947973834647601346),(387,1085492869623120066),(388,120960843423901),(390,174244678749431240544524034147955868418080),(391,103372086837123639960862807),(392,3547447),(394,73148646198845036336513074),(395,4722875446807511941168),(396,1540279456911474758),(397,188022394642514),(398,9150512907648506642489),(399,188022394642502),(400,188022327492678),(402,1013431426891710658),(415,67793224181077304597773377133519044633),(417,117269494288334069109948482),(419,2434136767347830231678982132613144),(420,106390194929469434559586381),(421,111225898279994890541080593),(422,8412692696941886718105),(426,16443252917),(427,13892730926),(428,58492806456285887931575897983376023622),(430,71032804604064704868483266),(434,316949224232501746713751838752),(436,1117015867454570648),(438,136355684163757),(443,38689205292378635322466321),(444,1558296054712647754),(445,1507457),(447,120960977617035),(450,120960977551443),(455,1008912429604675608),(456,75264524660125464578768974),(457,134156526633137),(461,1026941125121343645),(462,38689795484596856347287584),(463,1026942225639629000),(470,16309199005),(473,316947410253454002462005059616),(474,7140022271288687504652877993533472),(475,12987052816778052313120),(476,100953940049995807582715983),(477,8892389113699881304268),(478,316947410622438421332469669935),(480,73450951463264431780536494),(482,544759810697080185555429842999),(483,12987084341976316444752),(484,74962255901851660701016143),(485,12987084341976316444704),(486,12987016787981905428497),(487,12987084341976047943712),(488,8412728725738234290321),(496,194620672491619),(497,1581243),(498,8670983145520491061442),(500,5030641767175432444328564204421298),(501,129207046324394),(502,16242262243),(508,4722888963653842223154),(513,9150620994039630798912),(516,108202698242195238399959087),(519,1080987068086100022),(524,36573880323514957749043234),(525,8892357585202746769589),(526,1621357445551800392),(527,540489686490611746),(528,1080987070502019162),(529,1085497266461343889),(533,133603548381241),(534,73451135930701871549268137),(535,6530723898583773806624),(536,1117020816129196200),(537,1117024664621220008),(540,8634085111984552419361),(546,576494840922431538),(553,4021867640762111950914),(554,886401340035455313957731221538),(556,1504317188130594886),(562,129207314800787),(563,4868347825001918953402195382108247),(564,38689611206323248063561770),(566,8892357587951122882713),(568,1753174),(569,299615645240530842604924239904),(574,14362787926),(575,316949223642129366913835540497),(577,1508739963184037926),(584,9150666030585056788624),(587,74962403921718345767469234),(589,1085494517749383337),(593,4722848421910810181674),(597,204517015437396),(598,13726043988680449474610),(602,123708548259985),(604,1085487920142893237),(605,1117027414004367540),(621,1026944423118971025),(626,41210936217157393093392554652414230575),(627,16711909593),(628,1504261105521393743),(630,1121528813467689089),(631,12987016787981637378080),(632,3837386676579871416367),(634,8117112376369988747320),(640,8855274888140710928435),(642,911196412064140109638250856502),(644,12215238719),(645,28455206974),(648,10268172335),(650,12987052816778656350240),(651,103372308143979643743690822),(652,1751936541212688390),(653,9150575971789333659800),(654,74962330125735402503815342),(655,11142297321521979711530),(656,26039058466),(657,14942272563558670942214),(658,1842008533760098310),(659,27448344610),(660,13651694059682874056754),(661,70730425458097822941323307),(662,1085496717980688559),(663,74958713771164452752982032),(664,3547439),(665,8412728724089973891266),(666,26374602786),(667,13577348635934797389872),(670,1085491219214647472),(671,28992077886),(672,3187043),(673,111830066050899828258783266),(674,72846304054487886520139952),(675,27112800290),(676,12416393279),(678,3219763),(679,4722848418062922276926),(682,576517380843626538),(684,4868253717377538828800217758162982),(685,30226576990133590396829762),(686,1085491219147604166),(687,8633913996085943459883),(688,1035935120370294823),(689,120956212363402),(690,594263812443374558039622746144),(691,4722911452513108901913),(692,128651518361697),(693,11806425149669892284448),(694,121510733349058),(696,9799024707),(698,1008911880117420065),(699,279805883901577742343670726688),(701,3547457),(702,34760011924706101771714630),(703,100615112966208),(704,72846488535441069952966801),(705,14942313105852063088706),(706,9799024741),(707,15052993570294320398402),(708,1612416766616289318),(709,1080943079768596527),(710,3023183),(711,3948017612972844777551),(713,3481935),(714,3514703),(717,1396179110363332663),(718,1085496718115217602),(719,3383639),(721,3449175),(723,3514711),(725,129206173704365),(726,36574286124867380379582496),(727,3416411),(728,3514715),(729,500915750973232424705161973518060919259202),(730,126453636218982),(731,1121524958733664362),(733,123709890674742),(734,100953571006987253626560586),(735,6862873421734660751393),(736,8892357580805304344770),(737,4722659247634904252433),(738,131951194357872),(741,12618117938603604238415),(742,12214329398),(743,36574175471417938279972902),(744,8892195431967533416464),(747,10470178954),(750,132498466873425),(751,8043645190835213647905),(752,747788327911460538985312804902),(753,3481963),(756,1540294300586934359),(758,136349240868984),(760,8634085138375918829601),(761,4169401058206027333680),(762,111829881547431942942285874),(763,83572682735640),(764,1085492869623111874),(765,287236849716500806075570118703),(769,886434588447054839993682411584),(773,128652659474538),(775,299616854830487293131156373538),(776,15705358563),(778,123709555335362),(779,2040035),(780,1859767),(781,3416427),(782,4169401060405654708286),(783,111612913664058),(784,27918336062),(785,28186771518),(786,130307833077937),(787,316947410474810426097557692478),(788,911181903773496907051444265040),(789,1008889889078911009),(792,122408203798455938494070850),(793,14631444683),(800,27717009467),(804,38689205310393034637312017),(812,8264798946438139879449),(831,100949254004974105169363023),(832,465525387628749518235464580135478538813474),(839,316944992623171196288982704190),(849,1085485721589465289),(850,132506789093545),(852,12550815787),(854,1117027414004564148),(856,3689646084756601200646),(859,74962330125735402235445422),(862,1116998270905163831),(863,125357279051947),(864,3449191),(866,15839494261),(868,1053969871657287846),(869,8855504614606821982352),(871,1441921),(873,16175038669),(875,102266863435834),(881,639039),(882,14765482165),(884,4722830402015615115326),(885,134156191015117),(889,1558309798607994954),(890,8855121781696299016225),(893,1121529913986072753),(901,132506923434160),(915,1020120927506570782151277215823),(932,9150449853955188408377),(941,133605696577665),(948,75264044999737504878420162),(959,7505090787060779112545627602010162),(963,1364624775645118502),(969,59487983428382150590640564383324520527),(971,1666464917665529957),(972,1117025214175510701),(977,13356212883732445225039),(979,75264044999733106697584797),(994,4464621029225822404656),(998,136905372475561),(1013,8855473062466562695215),(1014,13429720619805338624043),(1015,864786795631353905),(1016,123709555286161),(1017,196819561537603),(1018,614091105900292572028834799814),(1019,1026942225639678146),(1020,316949224343263281998092230681),(1021,3383655),(1022,40213893525861084426401216250113294383),(1023,9150621011627119288416),(1024,4464621029226359275576),(1025,3449209),(1026,68917073748282960992985282),(1027,105565331505215),(1028,8412728725739107090626),(1029,133055605555339),(1031,27717009470),(1033,132505111371945),(1034,4722911482202137542712),(1035,8892389114799325806786),(1036,4722803380417380991008),(1037,128652659531882),(1038,8855473062466563088465),(1040,71335294344912791248945290),(1041,3481959),(1042,38689869460746876463071270),(1043,4722911475605067776056),(1045,72846451628437176856469698),(1046,129205167079599),(1047,15839617219),(1048,1026940026280878283),(1049,1802357),(1050,38689795660246588066226193),(1051,4169401058206027333664),(1052,9150575938799890677880),(1054,28723642430),(1055,490950640211206178),(1056,1121522764005646438),(1057,105565600006207),(1058,70730683825120790760251596),(1059,614088989948012807706455433368),(1060,102266258858047),(1061,8412728729037776109713),(1062,11437526296992653131814),(1064,12482723874),(1065,995401077208334400),(1066,132506923630800),(1067,106114617516185),(1068,132506923581642),(1069,12550791335),(1070,123709018415257),(1071,132506252411087),(1072,15302402235),(1073,10268360758),(1074,117657543196758),(1075,136905305702581),(1077,51684530623402247400587311),(1078,3514721),(1079,2892097),(1080,9187577554574884929689),(1081,132506252411081),(1082,8670996659068152070297),(1083,14631264346),(1084,3449143),(1085,132506923327594),(1086,1896079222515712050),(1087,119856566452314),(1088,105562915291200),(1089,123155101335648),(1090,102264380407866),(1091,1085496718316282025),(1092,8412728729037776216258),(1093,132506252337346),(1094,8634112177563386011744),(1095,1121521666642010306),(1096,15101288656),(1097,1026944423991722137),(1098,66193411427281365165916192),(1099,1026944424931295426),(1100,14765531309),(1101,12618090917005437362255),(1102,14698537165),(1103,103371201321342812893675584),(1104,111834272093205015993049138),(1105,1053962723422486666),(1107,3481903),(1108,1396217597028425783),(1109,229),(1110,123155100991566),(1111,9150670557827942711496),(1112,16175112400),(1113,8412728726839155589314),(1114,9187505493132019597506),(1115,6287794585089438593128317122404399),(1116,12885418031),(1117,8412728729038447247554),(1118,28724166703),(1119,8855446079355061403737),(1120,132506923376816),(1121,14765744323),(1122,14698561693),(1123,170979964411974),(1124,1876188),(1125,8302021240798932779202),(1126,3088727),(1127,100065357152310),(1128,576517380843634735),(1129,2810191),(1130,12953444525),(1131,132506252443793),(1132,1026942225773822146),(1133,9150593984536427307062),(1134,38689205292383034577305632),(1135,864776900563828769),(1136,9150593972441799458873),(1137,4722803382616404246560),(1138,1008912431483453486),(1140,75264044855604722401665196),(1141,1117015862554927120),(1142,14315123807345938333762),(1143,129207314800733),(1144,10268786742),(1145,129207985717422),(1146,105562914799680),(1147,8634112159971199967296),(1148,8486511180284925698087),(1149,1080987069696835665),(1150,1094504467595583658),(1151,15101288658),(1152,3383631),(1155,3837386685927331061798),(1156,1085490669324083278),(1157,1008911879848984609),(1159,8301989706254349369408),(1160,136355549806721),(1161,13960241230),(1162,1117015865105063990),(1163,16174817453),(1164,126458401571015),(1165,1504264403250888721),(1166,8486484121853924925523),(1167,13208413754460270542886),(1168,1117024662808698958),(1169,12550791307),(1170,1117024664687747178),(1171,113259496685646),(1172,540489686490685474),(1173,1117019166458519654),(1174,1540284404713701401),(1175,9150666023438097121409),(1176,3481969),(1177,13960339651),(1178,133605428519127),(1179,12550848575),(1180,1116994424628682904),(1181,136355549249665),(1182,96718788228417968880746513),(1183,126038596886702163843498026),(1184,3449203),(1185,132506721296433),(1186,12953452601),(1187,11142315339769518088230),(1188,12550856874),(1189,4464548965584470523936),(1190,8486484158686758821927),(1191,9150639008432972570679),(1192,12550750259),(1193,1116998822675251352),(1194,1794243),(1195,36574175471422336863297592),(1196,8892357587952331268290),(1199,12618523262569463603279),(1200,9150593965844059193473),(1201,74962293155662968319778945),(1202,15101264077),(1203,18740416487088478128259110),(1204,22952984643),(1205,7505090787060779112545626662371378),(1206,8892199937224012529820),(1207,8966144564246968131778),(1208,450396248902615046),(1209,1013429227600052344),(1210,12322934004626561294353),(1211,113811936198672),(1212,102259816349712),(1213,13872496542762679066649),(1214,3416435),(1215,15101296841),(1216,106390195037559124419862560),(1217,1873531533001048102),(1218,15839469781),(1219,8053899350),(1220,15839535261),(1221,7505070978808051422927532427984912),(1223,7651115062),(1224,1117015867520983130),(1225,1532051),(1226,1116976274834137143),(1227,9150639005139001606187),(1228,7140022268266373270872677690245152),(1229,2028456387322359838346025126608914),(1230,14697603155),(1231,1085495067505336493),(1232,72846340947968886174138544),(1233,14161502355),(1234,13208332681418425950255),(1235,16242229475),(1236,12987016787981636993041),(1237,14698586314),(1238,129207784259693),(1239,72846488503903778604712080),(1240,15772434571),(1241,16308986039),(1242,134156593750236),(1243,53174150448392314070508254043566374944),(1244,72544183090809514660061227),(1246,1117024664419311718),(1247,1058466322915647686),(1248,132506923581610),(1249,129756399468738),(1250,123153356161078),(1251,16710811702),(1252,16376406235),(1253,1116999922856960055),(1255,13651108582383788974135),(1256,8264686333357711630390),(1257,16309256405),(1258,513468638280433670),(1259,1581113),(1260,8412701701392228221122),(1261,14764908653),(1262,123709823754385),(1263,702645114417717281),(1265,13892042798),(1266,14765695187),(1267,188031051685958),(1268,4722803382616941117472),(1269,106114684625049),(1270,504460889471647778),(1271,1802349),(1272,8412728726839155630274),(1274,1085497268072218825),(1275,1085491220020158681),(1276,1121521666642018498),(1277,136355683721389),(1278,8412728726838417309849),(1279,132502963167313),(1281,1612345298226266150),(1283,129207784562893),(1284,16308944982),(1286,13577312604388730871887),(1287,827016490278295077665666449487),(1288,9150666048179994632365),(1289,35365286531782856464203842),(1290,13208413754460270772294),(1291,9150639029324163661929),(1292,66196141685020810497679392),(1293,16712098028),(1294,136905507045596),(1295,1085494517682217105),(1296,1581105),(1298,1117024661466521658),(1299,22951944259),(1300,38689795655747387626340369),(1301,102266796621887),(1302,133606502260949),(1303,133606502310101),(1304,9150598488137800417432),(1305,9150670557278186832066),(1306,129758143275051),(1307,100949475365906288218857546),(1308,129207717552333),(1309,450396249506594822),(1310,128654538801323),(1311,544971292731113504),(1312,4888645085047202400040100240490528),(1313,13355924648408021327914),(1314,12618090910408166268998),(1315,14765662413),(1316,14765629643),(1317,14765744211),(1318,579425459663930066662071066686),(1319,8264789916149141086255),(1320,1504258905759932423),(1321,1026919682631073948),(1322,8265006138415116664865),(1323,106115422847129),(1324,132506990485703),(1325,100616992014382),(1326,12952477745),(1327,1008905284121591904),(1328,12655457293009133510712),(1329,9150422813657874776121),(1330,2974039),(1331,38690090862199910749888537),(1332,129207382008015),(1333,71032878224385271357874344),(1334,9150666030035837517881),(1335,124526480408516941180502096),(1336,75264340161154582289383618),(1337,132506990542953),(1338,614090803299794646622169186336),(1339,8892389113700082729166),(1340,893021),(1341,132506990485680),(1342,100953939941889617062133814),(1343,38689574245281106435366974),(1344,199566729797706),(1345,1026942224498704541),(1346,16175161564),(1347,7627077366491404415415201427030088),(1348,100952795824878851417890895),(1349,108202661326189092844003375),(1350,16174817425),(1351,15101288664),(1353,1630361895557636173),(1354,7600743172038122463310),(1355,5030631855189759344536764891512864),(1356,109411734719758510718410799),(1357,16376537323),(1359,1794205),(1360,7261357683982152167595585436925958),(1361,129207382007947),(1363,837768498281513018),(1364,8486159875326010548323),(1365,12618036865563303231567),(1366,132506923507913),(1367,1058470170803470504),(1368,8892357587952868163778),(1369,103367400792108542938767439),(1370,134156593750109),(1371,8892357587952868188354),(1373,132506923573449),(1374,16617195862012337906097615703833329682),(1375,1013431426757615810),(1376,72846451646456524242059458),(1377,73148646149317541103812746),(1378,599233709292125307270466224332),(1379,8855473096552094556231),(1380,6490985146439753263439996122431520),(1381,8302030235352528396441),(1382,16711688345),(1384,8892357580805304238225),(1385,9187505488733838868674),(1386,136902151110809),(1387,15772385453),(1388,4722888963654916128830),(1389,108211921663782136115421254),(1390,16376488109),(1391,8892393620597372199057),(1392,8855365002463449587776),(1394,102816753819818),(1395,8855274878243026100282),(1396,12953395353),(1397,16309256373),(1398,55497419007054343473973257905663180870),(1399,14765727957),(1400,8670987639222433071242),(1401,121509458231453),(1402,1094476972153380953),(1403,279805581928444819058503049233),(1404,886401642377635721902182555727),(1405,15101305032),(1406,75264044999738604926877890),(1407,16712040629),(1408,1540284404713799705),(1409,123708011552920),(1410,118210386018368),(1411,8634040080387332194393),(1412,8356949506672030891834229574074393),(1413,15839535317),(1414,7932919673354252394550),(1415,1116992769656299574),(1416,16309387445),(1417,1085494517749522601),(1418,136352395329688),(1419,129205167079563),(1420,8412728729037172129949),(1421,15772115119),(1422,819754099772031030),(1423,1013431425952038966),(1424,819708463931637806),(1425,981904030141407378),(1426,16174817455),(1427,616566986015765833424005963970),(1428,8043645190834743615543),(1429,8670987648019868237962),(1430,106114214731921),(1431,12953493657),(1432,12953428113),(1433,127008626122806),(1434,1080978823225868463),(1435,1117013666820464792),(1436,70730683680984159992774825),(1437,100065289551926),(1438,819717261098623030),(1439,869296444452053046),(1441,4464548963385447268384),(1443,13020586122),(1444,1117025214175502509),(1445,1950092726733496362),(1446,123160135164000),(1447,119861196963930),(1448,118210386075712),(1450,579421831926763132888407343166),(1451,3984978645767281836079),(1453,3800479675433942835218),(1454,8855274904080005603375),(1455,111829918476942290041921591),(1456,4722645732437975711782),(1457,11437499272096421175334),(1458,6643924998),(1459,132504104665261),(1460,7505090788874315469965556129333298),(1461,16175030477),(1462,1532043),(1463,14698496157),(1464,12282052694),(1465,1089991520709853330),(1466,117659959230603),(1468,111225898279994890608189487),(1470,873801143792525458),(1472,1121528814205796553),(1473,1504258906229702735),(1474,111225898279992691517685777),(1476,6863008549519725232191),(1477,12953542719),(1478,981886985562701887),(1479,136355684114605),(1480,8855473083357954695207),(1481,15101288650),(1482,128657961525405),(1483,1589435),(1484,9150593946049359388705),(1485,864787345521254433),(1486,5030631862445970944682165109637176),(1488,1094480267869478976),(1489,1630361895557537869),(1490,129207784300717),(1491,4722776353871411855422),(1492,1008911880117485601),(1493,24181431311156690110767146),(1494,12483674158),(1495,31133049948876931300982831),(1496,7140022261010161706786314215194656),(1497,8634112156672665083962),(1498,8634112154473641828406),(1499,8486335539904828006570),(1501,12416622749),(1502,11745247248),(1503,1761343),(1504,12953444523),(1505,123709890822338),(1506,38690090776630969282052128),(1507,91277847448039477437923375),(1509,12550807727),(1510,235850546364486),(1511,128657558978707),(1512,136902151110825),(1513,131957100322997),(1514,8412728724089973784721),(1516,72846193360509896266252482),(1517,235851150450770),(1518,41210956509472332145473198879034360002),(1519,13355929156955920621615),(1520,871582331471090706600543387680),(1521,8707921672962785788108),(1522,9150422813659485626426),(1523,783709904019308590),(1525,9150269687976908496983),(1526,136351187091576),(1528,1117015863091470423),(1529,1117015867252736089),(1530,1080981022584717456),(1531,7896134288640320413774),(1532,824234606231822393),(1533,8634085150470546735193),(1535,106115221545133),(1536,132506252288153),(1537,1053941280395296874),(1538,9187532497135450030186),(1539,8670987648569691291822),(1540,8855364996965891448886),(1541,7121262966551994310710),(1542,1026944424797028509),(1543,68917073743778261719703746),(1544,8412728725739174199490),(1545,121510733201462),(1546,8412706201693186441397),(1547,1121528814205788361),(1548,12322888965331752706065),(1549,12953444497),(1550,15839273141),(1551,16175038637),(1552,129207985979598),(1553,10470178961),(1554,4464621008333423632416),(1556,8707921672960638042284),(1557,12282200202),(1558,8892389113697733558444),(1559,68917073748281861346967709),(1560,124806650757288),(1561,8412728728487886078105),(1563,103371644061172647422779471),(1564,136902151102633),(1565,136353871380600),(1566,8633940996796946661425),(1567,12618117945200271351833),(1568,15101288642),(1570,16309297365),(1571,100065759191064),(1572,1504255607157899281),(1573,968353093983674401),(1574,12282052632),(1575,12322934004627232448591),(1576,1026919682631098536),(1577,927840490828922958),(1578,8486430115490425069607),(1580,8486511163792654278743),(1581,8265123242997524987979),(1582,102266795712559),(1583,810742502202146832),(1584,102266326630458),(1585,100615112966264),(1586,9150620988537844391975),(1588,11437260581316103290899),(1589,102266863738938),(1590,74055598840513034964295874),(1591,1085492319867273425),(1592,1080969473349263407),(1593,1026944423119003793),(1594,136905372737650),(1596,8892357580804700258461),(1598,13208337187768711438383),(1599,7464243683065815785373643538038818),(1600,123155101392992),(1601,1914089222441812010),(1603,14765465781),(1606,10537345171),(1607,9187564041576979857602),(1608,16175161461),(1609,16711688373),(1611,8412728728487013326993),(1612,9187505493131415535773),(1613,9187505493132220842129),(1614,916111901088998416896095567906),(1615,1843357),(1616,9150404794861318774800),(1617,136904500060331),(1619,614090803336724210853124178064),(1622,1523770),(1623,1693423836756484184),(1624,12550848566),(1625,1103507265045233832),(1626,8670987635374142374026),(1632,8892357587952800907417),(1633,113643491624268673533354039),(1636,74960116241692341310070841),(1637,15839486109),(1639,1080962878159519856),(1640,111829881506892948957519927),(1641,1080925488857841736),(1642,129205704016046),(1646,1026919682966642856),(1647,108203104088588605979025455),(1648,1053948423730757738),(1649,9150548933144977547322),(1650,886401642303803698614343491631),(1651,9150639005135377129515),(1653,8855364976073895190575),(1654,8412728721890614984857),(1655,12953264191),(1656,106390194929469433955590176),(1657,1116978476005138519),(1659,133606770819253),(1660,981883686357368922),(1662,1121528813870252205),(1663,9150422813660022513722),(1665,702645114417979425),(1667,136902151053457),(1669,98967590600860),(1671,72846193360509896333213849),(1674,4464548965584940433470),(1676,8855504605810728960144),(1679,7896044216647773003834),(1681,15101198493),(1684,14429536280),(1685,1360145915297792047),(1686,133057081778349),(1687,15101264029),(1688,8486466127797655748697),(1690,7084198295981418356761),(1692,129204428841130),(1694,131951194415216),(1697,8412724225437544759392),(1699,1360182749138649126),(1707,235851083300934)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577967 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xca42fc822b08f9 0x1eec3e48771060e 0x34c38b81770ad2 0xe544fb46138052) (w 0x184c3d68651860e 0x15a43dd87c90ee2 0x80446381668c27 0x11f426287d70176)) (q (w 0xc1c2fc878b0652 0x5dc30980051116 0xa406987170a0e 0x15a43dd87c90ee2) (w 0xc1c44b8d0e8c27 0x184c33a86579802 0x40439985b7132e 0x15a43dd87c90ee2))) (q (q (w 0x16de06c81a70fbe 0xa41bd8b031809 0x1eec2db846b124a 0x11ac4928acd0ad2) (w 0xa22dbc0290b6e 0x11f2295c1010a56 0x1314398461385a6 0x59c61f80bb000a)) (q (w 0x165c2c883110b46 0xd6c32f817709d2 0x141c1ec8ab1050a 0x11f44458725060e) (w 0x1ca401480d30bf2 0x1646391872f0ca2 0x165e0698b750071 0x265c512817d0b21)))) (q (q (q (w 0xa4069855f0202 0x163a0bec5b701b6 0x1304002847d05a6 0xe241ca8729097a) (w 0x234c2f444bd850a 0x141c1872909d2 0x20c4136847d143a 0x2fd4161832906a2)) (q (w 0x12f464d897f07ae 0x223c4fc8725050a 0x1c8c397817d0132 0x16dc06d802901a6) (w 0x14aa0bec0d9034e 0x5f606c817d034e 0x34c38c850d0e39 0xe3c01444bd8052))) (q (q (w 0x14ae2b487ba871f 0x2ec28387870a3d 0x163e1fe8cb28ad3 0x5ac2c8c3e30051) (w 0x259a0b5c0290396 0x143c39c45b78a0e 0x2824002465b8e56 0x19be5c1847c8cd3)) (q (w 0x1d5a33cc28507b1 0x1a7e0ed81dd0aba 0xeac34f888b0d19 0xc1c4fe85968d73) (w 0xf6415982bf0bf2 0x1a7c08080291116 0x258235cc6b91192 0x2642318461182a))))) (q (q (q (q (w 0x32a36cc8c90052 0x834575848b07da 0x118c36c8961084a 0x2640698b1309fe) (w 0x13fa36dc9330052 0x56c0e446df8db2 0x35c0e480288de3 0x1bf601481330916)) (q (w 0x1bfe3b1850f0ef9 0x12352c6a50051 0x13f432d84b10306 0x5dc0b5892b034a) (w 0x34c48a89eb071e 0x7dc3528487089e 0xa9c46480990dfe 0x242429586fd0556))) (q (q (w 0x1a9601481330d72 0xb8617080330145 0x2fcc32d822b0f4a 0x132c002847d07c6) (w 0x143c0bb86a5098a 0x27ac1c780d3122a 0xa404c86ff0266 0x1bf415582a71192)) (q (w 0x1eca352c6b91212 0xffc4c3822b05c2 0xf8c5f9865b128a 0x245426280050996) (w 0x232404c86ff01a6 0xb86014813313d6 0x4cc23582130391 0x274c00242138052)))) (q (q (q (w 0x34c48a852b0426 0xa404c87d30ef6 0x1c6e0d2865a8427 0x1a94170892b0426) (w 0x1bf415382ab03ee 0x1ae437f890902d6 0x84e01488c90132 0x2584153c4b30009)) (q (w 0x129c22784630bf6 0x34c48a84fd09fe 0x14ac49580290132 0x5ac10981a50cb6) (w 0xb8601480990d72 0x1b6c27f82ab0db1 0xa404c86ff05c2 0x84e10986b91212))) (q (q (w 0x10c40f6822d17b9 0x245c0c38960845b 0xb8601480990396 0x1ff40c1822d1285) (w 0x14ac28781770f6e 0x242437f80d3122a 0x123c0cd82e1071e 0xa404c86b91256)) (q (w 0x6a40b8837a845b 0x24ac116877b0fa6 0x2454295846b0996 0xa406980990d72) (w 0xf7c49f89828353 0x6a4265892b0176 0x504295817d0a0e 0x34c04c86b9122a)))))) (q (q (q (q (q (w 0x123c26841a98052 0x34c04c81a9045b 0x275c115438f8052 0x34c48a847d17e6) (w 0x31c20844d18052 0x22ac0fb8425041a 0x13444c88399113a 0x123c1f681a9071e)) (q (w 0x1bfc484810101a6 0xb8401480990426 0x29740b340c78d72 0x16a429883110a3e) (w 0x12cc1f482cb0636 0x2fcc3ad80bb12c2 0x1314263892b08fa 0x24540b5817d0a0e))) (q (q (w 0xa404c86ff01a6 0x1c6a0d4c6b905c2 0x5ac0d48005018e 0x31e01480990d72) (w 0x109410680cb0915 0x34c1cc88d90b82 0x35c17f89a08197 0x34c27b81c907d2)) (q (w 0xa409980ad0132 0xc2c17f83e881af 0x131406b84890b82 0x26437f80d3098e) (w 0x35e0148133015a 0x6a62448a7b1385 0xa409980990dfe 0x2fcc1158990841b)))) (q (q (q (w 0x24ac26580cb08fa 0x5c40c6865b0306 0x83422781c9034a 0x1bfc06989150a56) (w 0xa409980ad0132 0x31c06b83ed000a 0x5ac35c89090426 0x10244ff8b82818f)) (q (w 0x1b042ca84c708fa 0x141c08485530aae 0x2ec09980c702fa 0xa40698099122a) (w 0x35e54084408197 0x26406584c51255 0x33436440cb8052 0x26ac16040cd8052))) (q (q (w 0xa409980ad04e6 0x424140843e8307 0x84e28380bb07be 0x8e412081831321) (w 0xa14014809901ae 0x24ac213849b019a 0x113c06580050426 0x31c0be8133041a)) (q (w 0x34c04c89150a56 0x236436c40cb8052 0x26445586ff1386 0x5042db40cd8052) (w 0xf8c0e4865b02e2 0x84c49586c9016e 0x33411480d3122a 0xa1406b82411322))))) (q (q (q (q (w 0x26429580c702fa 0x2e0a0c1c0cb0052 0x131449580bb0906 0x60c00284c708fa) (w 0x34c48a85070c4a 0x264063817d050a 0x7bc32d41838052 0x24ac20883e3016e)) (q (w 0x21e400283ed0426 0x4144b085530966 0x13ec0d48113025a 0x34c48a85070306) (w 0x264406682290dfe 0x5f414280d70482 0xa404c852b018e 0x264406682310196))) (q (q (w 0x5f414280d70482 0x264065852b018e 0xb2c19040cd8052 0x267c4b084b3094a) (w 0x11f410084090826 0x154c2d186c1098e 0x2ec1098109000a 0x5f428386111256)) (q (w 0x245429580c702d6 0xa404c80cb01a6 0x14c5b940d7819a 0x132c4c884c5070e) (w 0x186c22082390482 0x122c08981050aa2 0x31c0be8507084a 0x33401480990a56)))) (q (q (q (w 0xb4c1bc418381ae 0x132c36c847d0712 0x16c408281130912 0x11042f385e50a62) (w 0x1bfc06985070482 0x1b7a0e4c0290132 0x5f40e4899111b2 0x26437f852b018e)) (q (w 0x22c40c180cb0052 0x35c16d80cd01ae 0x2cc6a184fe819b 0x312401480990dfe) (w 0x27d425c89910482 0x4dc47586ff0a56 0xa404c812d12c2 0x6940a3865a81af))) (q (q (w 0x24ac1ef84fb094e 0x2454295816b01ae 0x4142ab859501a6 0x140be85070226) (w 0x113c09689611622 0x26406580c7019a 0x50438d40d78052 0x13ec25381478932)) (q (w 0x35c1428bab086e 0x15444be8b11000a 0x44c096810512c2 0x14ac0b5817d0a0e) (w 0x33422780d3122a 0xa404c80c70196 0x13ec378896081af 0x123c01480991a5a))))))) (q (q (q (q (q (q (w 0x2d9c17089388307 0x60c0028b1112c2 0x32c066844f01ae 0x32e014809901a6) (w 0x2c441d5896d0d9d 0x33e2066c02909fe 0x9545ab82411726 0x9cc6018009154e)) (q (w 0x77c676859681af 0x35c25984c7092e 0x44c09b86250b22 0xa404c816b0202) (w 0x1184231844f1156 0x31c13980cb019a 0x1a2c2fc40cd8d9e 0x9cc6918b2f0b2e))) (q (q (w 0x5ac0d280d70c4a 0x118c23081130202 0x1b3c09b83fb089e 0x31e01480c70196) (w 0x2c2c27d8c1d0975 0x31c01480cb0132 0xe5446140c7819a 0x31c09986ce8197)) (q (w 0x2e5449d40c78052 0x35e2898692819b 0x60e39a85130e55 0x1206bc0d70d39) (w 0x125411d41c98df6 0x333c2898a5e83df 0x84e1aa892e841b 0x22ac44742298052)))) (q (q (q (w 0x9560a085688457 0x12fc3dc85130fb1 0x44c0be818304aa 0x69406386fb000a) (w 0x3f409d428182d6 0xa407ec1cb01a2 0xa0608080c70502 0x2a9c12a84bf0361)) (q (w 0x4ac09881cb0312 0x1bec00281a50502 0x5ac0be80290226 0x4ae01481cd018e) (w 0x326a06bc3a101ad 0x732098c9f91096 0x3f6098810101fa 0x1c4c38380c7081e))) (q (q (w 0x4ae095802901a6 0x2cc05680b1125d 0x4ac0668910815b 0x20a063c029018e) (w 0x40457840cd872e 0x2c0f080c70257 0x5ae01483e303ba 0x3f6455802901fa)) (q (w 0xff41fd839509f1 0x2fd44188afc82fb 0x2244098888f07ae 0x2caa0bec17d072a) (w 0x62422d80fb0012 0x217c4b2837b17c6 0x269c01484ed0f9a 0x3ee63a848f097e))))) (q (q (q (q (w 0x3ee07d84eb164d 0x3ec45882ad1841 0x5ac06380fd09da 0x3f64a08c9c81f7) (w 0x163c56084250a39 0x20bc5888b0b112e 0x40422b8a851536 0x31c05980af01f6)) (q (w 0x9561d5893a82d7 0x1df4286887b0ee9 0x8e44354281886a 0x13f2160c4470892) (w 0x2bc114825584aa 0x3ec4a980fb02d6 0xa20b5c02901a6 0x3ec0b580ab162a))) (q (q (w 0x2b2c43a83d681f7 0x3ec056802902d7 0x11f2114c0c70502 0x44c09d8baf1422) (w 0x8a4367810101a6 0x24841e484bd137a 0x2b426d80291126 0xefc063828101f6)) (q (w 0x34641e08b8e8453 0x136c08086cf0276 0x164414080fb015a 0x2b40b580c70452) (w 0x31c140802901f6 0xc1c4c28ab0815b 0x164460088f3112e 0xa0407d810108ae)))) (q (q (q (w 0x27aa056c0c7015a 0x2b34056416b8266 0x832056c02901f6 0x26401440fb8312) (w 0xa40c780fa8453 0x117c06b84fe81f7 0x35e0568229018e 0x8e40e680f90895)) (q (w 0x2d7c2ff85b106f2 0xe2406b842105a6 0x129c25784ff000a 0x31c2078add08be) (w 0xf8c0c180d308fa 0x8a405680290982 0x35c07d81ca81af 0x35e01480ad0452))) (q (q (w 0x7dc133840d10b1 0x2a6c18586ff0602 0x244422b88ab09fe 0x60e05680d7018e) (w 0x164c0828a3504f1 0x141c30085fd0a62 0x24244fa82850226 0x1bfc0c1842518da)) (q (w 0x22ac0aa84ff0616 0x24440638a9b08ae 0x2452114c0ad01ae 0x163c25380d3028e) (w 0x258458880051536 0x221c4558155025a 0x244406384570052 0x51e11480ad01ae)))))) (q (q (q (q (q (w 0x24240a383dd0581 0x10944fa8c6d050a 0x2a6c089830b0306 0x141c45584ff02aa) (w 0x244406384570dfe 0x30a20a3c0ad01ae 0x4b4099858f034a 0x40445581551536)) (q (w 0x35c48884570052 0x258a0c1c0c7015a 0xfdc4d381551622 0x244422b81470306) (w 0xa406380ad01ae 0x1345928028815b 0x31e4888507015a 0x49c08e81210425))) (q (q (w 0x141c056804d0d9e 0x49c06382550052 0x141c056804d0d9e 0x26443340c78052) (w 0x35c6978d0a81af 0x2b402680c71872 0x8320a3c0290a0e 0x30e464981cd023a)) (q (w 0xa428380ad009a 0x60e01480c70132 0x141c05688d50099 0x2bec27e420d8052) (w 0x72c0a3835f09e6 0xa40638183041a 0x27e40be8632828f 0x30c405a8c51089a)))) (q (q (q (w 0x26461c818901f6 0x2b40268029018e 0x72c0a388ab0a0e 0x38c69c40c78052) (w 0x1340a380c7023a 0xa60148507015a 0x2bda056c49f0009 0x153c3d940c7852a)) (q (w 0x2b0a071c0290fc6 0xa3c33040fb9016 0x5f60148316828f 0x1d3a0c1ca170fbd) (w 0x7ec13c420d8c06 0x84e014844483f7 0x12114c8fd0009 0xf9c00242558992))) (q (q (w 0xa0624784ba84cf 0x71a160c48f07d9 0x123c0a941c78052 0xb8624782ec82a7) (w 0xf2a176c029079d 0x12c400243018052 0xdee01484e0862f 0x13721c7c02909c5)) (q (w 0xa426f43978052 0xbae24782ea8733 0x11e2177c48f05dd 0xa423a43c18052) (w 0xf2e01484768793 0x121e3c029078d 0xa423d43cf8942 0xfa624789a687cf))))) (q (q (q (q (w 0x27a21f6c02911b9 0xa42b343f78052 0xff6517800487f7 0x203a206cc450009) (w 0xa440a440f8052 0x10960148a868843 0x188a213c0290a7d 0xa431044458052)) (q (w 0x116e014883c8897 0x29fa22fc0290a15 0x28b400244618052 0x11de50d800488eb) (w 0x189a23cc48f1589 0xa4320447b8052 0xb9e17380048907 0x20621d9c0290765))) (q (q (w 0x123c356448b8052 0x127e0148824892b 0x2b62250c48f171d 0xa45c244a58052) (w 0x12c65d08004895f 0xdb2259c02911c5 0xa45d3436d891e 0xbe601482f88977)) (q (w 0x32ba25ec02916c1 0xa449e44c58052 0x132601488d0898f 0x2ec21dec0290779) (w 0x33dc00244d18052 0xc36014830c89bb 0x34b226fc0291069 0xa441344e1891e)))) (q (q (q (w 0x156247805489c7 0xc3a275c0290b85 0xa401a430f891e 0x13b624786b6806b) (w 0x72279c0291431 0xa4324401d8052 0x141e014855489ef 0x12285c0291591)) (q (w 0xa42ac450d9366 0x144e0148cf08a1f 0x3ca28ec02918fd 0x123c56140f3891e) (w 0x11601480448a57 0x1202dc02900b5 0xa41054497892e 0x14fe24789fa8417))) (q (q (w 0x1ba2215c42b0009 0xa4251454f8052 0x11a601484688947 0x1a3a075c48f01d5) (w 0xa44c045518052 0x155601488948aa7 0x1dfa2abc48f12d5 0x123c18a4559891e)) (q (w 0xfe601483f8862b 0x2dca2b3c0291451 0x123c5b44569891e 0x16460148a4c8b1f) (w 0x122d4c029152d 0x10b400245b7926a 0x170e5758004885b 0x299a1a5c0290695)))))))) (q (q (q (q (q (q (q (w 0x2bd400245e58052 0x17ee01487f88bcf 0x10ba2fec029136d 0xeb4002442f8052) (w 0x11fe014847e875b 0xe72300c0291331 0xa42b2439d8052 0x81601482048acb)) (q (w 0x1e5a1b2c02906c9 0xa419f4603891e 0x18460148b78867f 0xdda002c96f0009) (w 0xa416843778052 0x18860148bc485a3 0x86a020c0290081 0xa41ac421b8052))) (q (q (w 0xd26014834886b3 0x55a014c0290789 0x123c07d4157891e 0xf163f78d4681f7) (w 0x34d2247cca10c71 0x6cc02846238116 0x18961ef8a428367 0x22ac0d280eb055d)) (q (w 0x128a075cb25034e 0x36426582af1552 0xdc4938241034e 0x69a075c0eb0366) (w 0x3ae075887f05ca 0x1ac0758b1b0c15 0xb9626788ce81d7 0x248c07584cf0095)))) (q (q (q (w 0x1cfc14984b281d7 0x11a453c84608c4f 0x2bc37280f488d3 0x2ce059841a8c67) (w 0x106e22f83df1905 0x19063d283330f65 0x127e399849f0e61 0xf2a0dbc415036d)) (q (w 0x190a324c3c11252 0x21c3d286910576 0x1d0c3af87a90bbe 0x229c22f45df8cd6) (w 0x1cc466f87008cb7 0x22c101466b8e66 0x1c0c0a083148407 0x1d3466f8702862b))) (q (q (w 0x20dc392468f8e96 0x84a352c7350e56 0x1ade0b986ad8282 0x125e24b84a70841) (w 0x11e235cc8370e31 0x1112364c38105fa 0x1b662f486cf8b46 0x1a0c1d580830d05)) (q (w 0x5c441984208db7 0x1a0a36fc3290396 0x16ec38746e596de 0xd1430e8b3a8b77) (w 0x302c38c8c930e3a 0x1c0c31a81cd151a 0xe242e6808b0112 0x218a2ddc65d0b76))))) (q (q (q (q (w 0x245c38c82a11a2a 0x72c0c88b3f0e3a 0xe242e6808d0e06 0x1a0c1d5870f0b76) (w 0x18d401388f08c3b 0x1a0c04185bb0c3a 0x18760688b1c8b77 0xf5a374c44f0919)) (q (w 0xaa460846f1981e 0xaa63788b190752 0x32621d4c4a706f5 0x11744fe46f18f4e) (w 0xf5c5ca895309fe 0x33cc1fb46fb8756 0x1d1237ec3bf0aea 0xccc1fb46ff947e))) (q (q (w 0x15d435081b30dfe 0xe24089812f025a 0x11f453d83950742 0x2c446c846302be) (w 0x1e6237fc955055e 0x1bfc27f471b85b6 0x1bfe231847708c6 0x1cde25982851701)) (q (w 0x9a23a8c4631701 0x57c089811f0992 0x1ee43bbc1a90eb7 0xe5434588d90e6e) (w 0x118c05883890742 0x1cde37f84e10366 0x1cda15ec2bd15bd 0x236421482bd0aea)))) (q (q (q (w 0xe5423180b10d16 0x12fc37f84e10742 0x1bfc1b6846309fe 0x1bfe5cc875289c3) (w 0xccc3ad82db0f71 0x6cc222880306f6 0x13ec253847d025a 0x1bfc0af836d08c6)) (q (w 0x4b61b6871b025a 0xdb4096812f0e35 0xae615c8afa825b 0xae41ed83290841) (w 0x6cc09683ab0d42 0x13fc27d84a7122e 0xdb4157412d88c6 0x13243a5412d825a))) (q (q (w 0x47c2478269011a 0x6a416d8113025e 0x272c32b88e106da 0x2c40af89170d7a) (w 0x177a096c12d08c6 0x123e04c875f0cae 0x1a2c64782b913f1 0x177e03080a48573)) (q (w 0x2642ba8ba9004e 0x3fa39bc68b025a 0x4bc21187570f46 0xf7c22f80e70bc6) (w 0x1d8c39e876d011a 0x2643af84bf05be 0xaf2073c46308ee 0x2a0c60f40ff8852)))))) (q (q (q (q (q (w 0x3fe23180b101fe 0x11f2214cc17135d 0xfe416987798982 0x18dc0a084fb094e) (w 0x118c23b815f011a 0x39c07f8283172e 0x26427087370366 0x132c309477f825a)) (q (w 0x1d6c3a5861387f2 0x2a0c27d84a70852 0xa0c058815f075e 0x2e5c3bf871f0282) (w 0x6cc39b80e701fe 0x118c23b809909c2 0xa0e39b8083025a 0x10a43ad86130f71))) (q (q (w 0xebc54184fb094e 0x1e9439581410106 0x39c07f8b970506 0x6cc058815f0e6e) (w 0x4b423184770132 0x11ec23e40e789c2 0xd4425f869f0eda 0xeac1eb8c8f0652)) (q (w 0x11dc073848f0572 0x57c09680990366 0x39e27084630162 0xf7c222814110f9) (w 0x12fc16f876d0e46 0x3fe04c81b308c6 0x1ee2096c4631311 0x1aa42514283978e)))) (q (q (q (w 0x54c12083df0573 0x1d7c16f876d01fe 0x129c3a88a83001e 0x2bc0af8cfd09f6) (w 0x11dc04c81b30162 0x3460f84e108c6 0x1ee433f877881ff 0x12cc2c987a50f76)) (q (w 0x11dc1f48a7708be 0x34139838908c6 0x57c07f8285097e 0x2640d980e709c2) (w 0x1d8a07fcc1f025a 0x168c0b6442987ee 0x10a4569844507ee 0xe241d780ff0652))) (q (q (w 0x11dc0d9812d183e 0x138423180b10132 0x2f1c3ee40ff81ce 0x3fc1b6412d8e72) (w 0x1d142a986688853 0xe241d5840f0b72 0x39c231842909fe 0x1c6a247c15f0366)) (q (w 0x39c2478175085e 0x123e07f81b30852 0xabc209840908f9 0x4bc21182bd0f22) (w 0x2f1c0d642bd82be 0x1b0415e8653022a 0x31e421384450a62 0x1df43a987e30fba))))) (q (q (q (q (w 0x9a424787d30dba 0x3fc058815f1692 0x6cc2318429075a 0x18e2211c42905b6) (w 0x6cc51f87450c4e 0x1b0463e874a891f 0x104c0d98445147e 0x8a424785c1090a)) (q (w 0x208c22f448f87ba 0x104c313c4070c27 0x13dc3c885c1090a 0x1f743e0865318ca) (w 0x270411483dd091e 0x47c66e823904d2 0xb7c2d58113025e 0x6cc211843502aa))) (q (q (w 0x2c405480af02be 0xe241d680ff01ce 0x118c21484ff0756 0x1bf43a240ff922e) (w 0x12b208fc1b3008a 0x149c30285db0422 0x10bc0d442118142 0x1c8c39686ab0422)) (q (w 0x1b04073846308d6 0x245c0d984451282 0x8a605d84548353 0x32605480e10191) (w 0x9a405d8a030451 0x57c235842f0192 0x3260d984450d82 0x32410881611405)))) (q (q (q (w 0x13ec2538499012a 0x39c231846b0352 0x6cc22289410d82 0x9cc1c840c9922e) (w 0x10d413783bb05be 0x1dda070c4630162 0xf7c3b8891708c6 0xfa407084d30192)) (q (w 0x245c07f868709c2 0x32607f836d0d32 0xdb425380e11141 0x250434c846309f6) (w 0xfa40648141088a 0x138448b81b301fe 0x32425f836c8193 0xc4405d81668193))) (q (q (w 0x16d45a4842704d2 0x2c00789cb05b6 0x11dc48b81b302be 0x194a070c4630192) (w 0x1d4c3ee82bd09d6 0x5860d984450d82 0x200c0b08a730731 0x129c0d980e7088a)) (q (w 0x225c4fa8b4904d2 0x13ec18580e112b2 0x118c23b80b109fe 0x58648b815f0192) (w 0x25640b0885d0d79 0x245c05880e1112e 0x13ec18580c908ee 0x11f2058c46309fe))))))) (q (q (q (q (q (q (w 0x57c47082af0dfa 0x4bc1c489170366 0xc2c1d8826b0912 0x13fc27080b109f6) (w 0x324231847701fe 0xabc08f847c81c3 0x1224089812f01c2 0xc2c05883b104d6)) (q (w 0x13fc27d84770712 0x39c07f89170192 0x2c60af846309c2 0x1cc2064c12702a9) (w 0xf1a070c05907c6 0xccc40040e7852e 0x47e4eb8b6281ff 0x311c109412f8176))) (q (q (w 0x5c432f814101a6 0x218406981cb0b76 0x1ca20b0c671028e 0x6a610986d90282) (w 0x306c114c5bf0e55 0x9ae06980590a12 0x6a42cd83350e55 0x9ac213831113ae)) (q (w 0x58406983e30b76 0x6a61d583a108e2 0x5b644f808b02d9 0x1ec0168abd0f05) (w 0x169c2d8832106f2 0x18ac22d87b50d8e 0xcbc3d2874505a6 0x58402c83350672)))) (q (q (q (w 0x6a41c483a108e2 0x1b3c0b6426b8756 0xe840b0805904d6 0x6a452a83ab0352) (w 0x1d8c5cb41618756 0xe840b088770406 0x1cf45cb416d8756 0x5860d4816102da)) (q (w 0x51c3a28b510c45 0x1720b6c1610756 0x58403581cb1776 0x9ae03588828353) (w 0x16ea137c0590d6d 0x2e5c52a826f099e 0x51c0b6808b0ec6 0x5861d581610352))) (q (q (w 0x6cc36c416d8d0e 0x11c45d483db0652 0x16ec0138c2a8353 0x1a2c34b8bd50352) (w 0xadc45989df1752 0x5b44ef86970d22 0x2ea41d18395074e 0x1ab20b6c1610d16)) (q (w 0x5c410941a980b2 0x50406985bb0396 0x16ec1f1868500b2 0x1ac2eb426f81a6) (w 0x5b40b0826e852f 0x5b6681869282c3 0x28ea137c1cb0ae9 0x4140a1872d0172))))) (q (q (q (q (w 0x84c2cd816712d2 0x109c188853100ca 0x2eb4089845b0b4e 0x342c46a853f039a) (w 0x6340c881870a92 0x34c2dd826f02e2 0x732137c1610aea 0xaf648b84a10726)) (q (w 0x1f2216fcae902c1 0x4ec32b84ed1a56 0xb7c05a8c31154e 0xa0415e84270a62) (w 0x9bc56683a3165e 0x6ec080811302c2 0x342a16fc0d30b76 0xaf416f8bad10ae))) (q (q (w 0x2b341d18b2f0502 0x295c0e6816104de 0x2b345978281057a 0xaf613783a302c2) (w 0x248c58b8a3d034d 0x2bec0f280a285bf 0x18c0a982de8617 0x9bc0b080610616)) (q (w 0xf0439a41539a16 0x103c10985ef0282 0xc4227826918e2 0xc8614282df89f6) (w 0xa0419080610615 0x6140c985490b76 0x6c02f815302e2 0x2bec1b0885d1802)))) (q (q (q (w 0x9bc1d181611a16 0x5d4343401b857a 0x54e0d980a705be 0x2ac0ad815d003d) (w 0x30040a986a0803f 0x16ec03081e5050a 0xd8442e801f00c6 0x9bc00d82bd15f6)) (q (w 0x8c400f818b02c2 0x6c57d836110ba 0x29c5b6816104de 0x6c57d81e500c2) (w 0x29200dc26f02c2 0x79403081a701ca 0x2d6c28e8734803f 0x50c0b389690c06))) (q (q (w 0x169c4a080950282 0x111410983110bde 0x31c4213840f08b6 0x2540188bac812b) (w 0x18c2dd819509a6 0x5c42a4801f0bbe 0xa14032823300be 0x8541b0885d1802)) (q (w 0x6c0578afb03ca 0xe541d18161057a 0x15bc0d7401b84de 0x17e16d874a803f) (w 0x122a04acc130b6d 0x1c3c19485bb050a 0xb3c2ad41538db6 0x1c4438a831b1566)))))) (q (q (q (q (q (w 0xca414684bf0e0a 0x11f412f86db0e1e 0x56e389870715a6 0x122c22285a31676) (w 0xca436d870f07ee 0xdbc086415d8b76 0xbec252410d8e26 0x57431a4185859e)) (q (w 0xca42dd848b0542 0x7fa0aec6db0e1e 0x2ed40c2855b043e 0x1c6440b810d030b) (w 0x1c2425f871502ba 0x1c44569847d02b6 0x54c38987070e0a 0x16ec24583f704be))) (q (q (w 0x168c36d870f0652 0x1c52086c4450d82 0x97c3828711030a 0xca42dd848b07ee) (w 0x111436086db0e1e 0x21142f4847c82b7 0x11f20aec36f0e12 0x62e2f481858996)) (q (w 0x64e14886d30e31 0xca422285a30315 0x20dc5b587188317 0xca436d870f0b76) (w 0x65426586c8832b 0xfdc1c4870d04e6 0x1b6c38783290b76 0x7fe179831a835f)))) (q (q (q (w 0x11f40ff815d0ab5 0x54c2d1825f0996 0x205c1fb84450916 0x16ec38287110652) (w 0x1b6c38787130e0e 0xb431a41538dc6 0x16ec194848b0542 0x1c2437186db0e1e)) (q (w 0x12e4386415d8e32 0x287c23e8b1d148a 0x85c1b686350996 0x168c0a98215053a) (w 0x1114245810d02ba 0x16ec19486e30e12 0x54e36d870f0e0e 0xdbc2e68817035e))) (q (q (w 0x201a0aec7130e0e 0x1a0423e41af8096 0x1a9c388827f069a 0x122c38987070e0a) (w 0x11142d1838d0716 0x1c3c2e683f7021a 0x1c342dd83290db6 0x108410f860e83ff)) (q (w 0x1a9c38881ff09c6 0x1c741c6848b0e0a 0x1c3c2e683f7021a 0x1c342dd83290db6) (w 0x1c741fb83890dbe 0x1b6c38785cd021a 0x56a0ffc5bb0652 0x1c1c139815306ba))))) (q (q (q (q (w 0x54e0ff836f0e26 0x57438a895f0701 0x54c38488370e32 0x1c4c383834d08fa) (w 0x1b6c38783f70712 0x11142d185bb0652 0xdfc172415383fe 0x54c1b4806b0646)) (q (w 0xca41fb810d0712 0x7fc36d870f0b76 0x654384410d8b9a 0x144436c870d113a) (w 0x1b6c194847d06ce 0x43437081f103d6 0x56e389839a82a7 0x1a0c0ad83af1491))) (q (q (w 0x1c3a0adc10d03d6 0x1a0c1d786db0326 0x2ed4251415d821a 0x91c38b855f0316) (w 0x28ac370810d0472 0x1c5c2af841a8317 0x9c438a844f08ba 0x574384818b041e)) (q (w 0x28ac0ad870d050a 0x1b8434183af02a6 0xca4515848b021a 0x32c436d870f0b76) (w 0xca4590848a821b 0x40436d870f0b76 0x220a086c10d0b9a 0x11820a9c0311736)))) (q (q (q (w 0x1ae4387415b85a6 0x1caa0aec5bb0e12 0x13420c5c70f0b36 0x250422241938712) (w 0x7ae0e0859a832b 0x9a20ffc17909d5 0x21fa118c3e3099a 0xe24305892702b6)) (q (w 0x5260d286330292 0x55a0adc2d308d1 0xb0467c80c38186 0x30c6014157806e) (w 0x314a119c0370582 0x55c119815b0186 0x2f2c08880d90292 0xf8c0d980370582))) (q (q (w 0x30e266847d1246 0x30c45189a301f5 0x216c58d8923006e 0x8c426684bf0096) (w 0x8e427b872a8187 0xe1c47f8389057a 0x18dc0298a9f0702 0x1b8c5d6802b18c2)) (q (w 0xa4c17640fb80b2 0x18dc371872b0452 0xa540fd414980b2 0x5242ce87351236) (w 0x167c25485930b72 0x2f9461f85fb0b4a 0x18dc02180610cbe 0x1cbc371802b18c2))))))))) (q (q (q (q (q (q (q (q (w 0x1ce439186ab0e5a 0x8dc07d8b8d00b2 0x210c25f80590e02 0x11ca07dc0c3175a) (w 0x13ca0a4c1750666 0x2dc42bf808b066a 0x141c47888cf0bee 0xb6a0abc3570066)) (q (w 0x55c0d884cb0ad2 0x2a9c603860b01b6 0x29c051809f0356 0x22b45a3809b014a) (w 0x9cc01b803306ae 0xe3a0abc05303be 0x355c22d415b919a 0x1fe17f807e8463))) (q (q (w 0x14cc17f82fd07ad 0x2c8a119c8ab03be 0x21741ed83d91176 0x22ac02981df00de) (w 0x952123c233064e 0x14c1ed82fd05d6 0x1b6119824700da 0x42119c17918c5)) (q (w 0xdc026802d0416 0x15fc11982730dc6 0x82e0198053189a 0x7c60f8824505d1) (w 0x82c029832700dd 0x604367831a80df 0x29405180a70476 0x1b8c125824f05de)))) (q (q (q (w 0x14c16581df04e6 0x1bc032847d00da 0xcc12b42338416 0x14c037806503e2) (w 0x2b5447a41f18466 0x34ac0088113022a 0x1340d5802d110a 0x14c413986e3006e)) (q (w 0x182c2aa84270302 0x2940518b47014e 0x7c412688830136 0x1bc032847d0466) (w 0x14c0ef82730dc6 0x55a008c20b00da 0x141a037c01100da 0x182c442815781b6))) (q (q (w 0x27c5a3844d0356 0x82c46781df0136 0x13402982db0b6a 0x9cc3718011006e) (w 0xcc2b140118066 0x44170830305fe 0x1fa008c05300de 0x312c52982eb0606)) (q (w 0x1b44418011005a 0x77c05380a3014a 0x1ac2037c8ab00a6 0x312c23e8231040e) (w 0x111443c8169005a 0xb2c05d81a3110a 0x2d1c10580110b76 0x26c2b8806d1106))))) (q (q (q (q (w 0xdc026858503be 0x4613986e300a6 0x442da806f05b5 0x16a008c03300a6) (w 0x1b602684cb0cb6 0x109a037c8ab07a1 0x22ac0fb407f9696 0x6ae45588928347)) (q (w 0x22ca0f8c8ab0a65 0x22ac4ac41f79156 0x8ce45588b48417 0x22122c8ab13f9) (w 0x22ac53840099156 0x92e4558816848f 0x2b0212bc8ab156d 0x22ac558426f9156))) (q (q (w 0xa0645587f684e3 0x1da2146c8ab13f1 0x22ac4ec429d9156 0xb064558bd4857b) (w 0x33a167c8ab17b1 0x22ac2e040cf9156 0xb86455839e85bf 0x1602060c8ab0181)) (q (w 0x22ac64b42e99156 0xbbe4558c9885db 0x27c2179c8ab18a1 0x22ac61742fd9156) (w 0xc2e455880885ff 0x2b42190c8ab1631 0x22ac47443239156 0xade45582b6864f)))) (q (q (q (w 0x11b2183c8ab060d 0x22ac60843399156 0xd5e4558544869b 0x136a1aec8ab0d7d) (w 0x22ac66e43679156 0xdfe455882a86d3 0x21d21c8c8ab0721 0x22ac18243939156)) (q (w 0xaee45582ba860b 0x33021ccc8ab1865 0x22ac639439b9156 0x164558004873f) (w 0x326a1d1c8ab1945 0x22ac2fc43af9156 0x4c645581308763 0x16721e8c8ab0ca1))) (q (q (w 0x22ac0aa44239156 0x10a6455888882ab 0x3032154c8ab0551 0x22ac378442f9156) (w 0x118e45586fa88ab 0x2012064c8ab0191 0x36c03f44699156 0x44c093804d08db)) (q (w 0x73439580590f76 0x11de5e78c5a88e7 0xc401585bd1106 0x1643dd845b0b2a) (w 0x11cc3de87830e56 0x11dc2de448f806e 0x2c9422d87bd0b2a 0xac441848f126e)))))) (q (q (q (q (q (w 0x1e0c06987bb0062 0x7ec13d4477806e 0x2eb406d84a283f7 0x1c8402c81d903aa) (w 0xccc42f8476891f 0x17fc2d383190652 0x12fc0a0877b093a 0x74c26582db0eb2)) (q (w 0x12e639081d703b2 0x1d54268cbcd08b5 0x1c8402c848f0972 0x10d40ea81d307c6) (w 0x7540e984d08973 0x1d5425c81b309a3 0x132c05880c289b7 0x25a2061c10105b6))) (q (q (w 0x9a445e85a70996 0x30e25c815f0186 0x136c0618037091d 0x71c08981548187) (w 0x7644e7426982ea 0xb6c247c19503ae 0x15434444b980b2 0x7540e9857d0eba)) (q (w 0x1c8416d84cb0eb2 0x1d8202ac3890972 0x136e0e883330846 0x167c4da860d0751) (w 0x5d426d831900aa 0x75c0e983e30e76 0x132c3ac84bf0ef6 0x30c3b784b90e42)))) (q (q (q (w 0xa14209885480ab 0x164c4118277080a 0x7540e989690b4a 0x1d5402a876b03b2) (w 0x123c061c2af006e 0xea429687208753 0x30e02a80c307d2 0x102a1d4c48f0e41)) (q (w 0x74c0ec84b98c26 0x1dac06186e70176 0x13044b440c380aa 0x12e226dc1750ef6) (w 0x2c6c37344b98176 0x30c02c81bb0e42 0x1c8402c84d08187 0x177421e44e187c6))) (q (q (w 0x164c2f1840504ee 0x74c222845f0d82 0x13840d981d903aa 0x30c3b780550ed6) (w 0x13ce06e84a289c3 0x168c26d808d038d 0x121c08984270af6 0xab43b082b10c76)) (q (w 0x1b042028413090a 0x10f422781d3088a 0x764371845f0bc6 0x1543b580c30ede) (w 0x71e270875503aa 0x121c0e381270e75 0x101421e8413089e 0x111422f86c10bc6))))) (q (q (q (q (w 0x7540e984e10dc6 0x1dac061876f03b2 0x6ec25c40c380aa 0x1543b580c30dce) (w 0x1dea02ac1d903a6 0x7445cb40c3942a 0x37e06f851e838f 0x1b9c0dd848f055d)) (q (w 0x8c20e3c1c70e42 0x1b9c0dd81d703a6 0x301a0ddc1c70eb2 0x8ec06141c784ce) (w 0x289c2d288230187 0x1dcc3b581d903a6 0x746157875900aa 0x66c58d84f30edd))) (q (q (w 0x4043b281d903aa 0xea413986e30376 0x74613986e303a2 0x30a1d4c059091d) (w 0x7640e984450d82 0x1dcc3b583a900b2 0x1d5202ac72100aa 0x6ca061c1d109a2)) (q (w 0x15406181d187c6 0x1640e8872080ab 0x20b415c876e8187 0x6ec06181d903aa) (w 0x4f40ca849c8377 0x30c0eb81d90376 0x30c1d487208187 0x1c1202ac05505b6)))) (q (q (q (w 0xb3a061c05504aa 0x6560f68395155a 0x6ee02a84cd0e09 0x74602a84cf0e09) (w 0x1fca0cac1951465 0x169c360831909aa 0x1dec22d84a5088a 0x1dac0e887590986)) (q (w 0x74c37388b90376 0x1c1406981d703b2 0x2a820e8c0c300aa 0x7640e984450d82) (w 0x15400086b30eca 0x1c120eac1d10202 0x5120f6c05500c6 0x127405f854b0a9a))) (q (q (w 0x1684411897d0816 0x198c19d83190b4a 0x164267875903da 0x7640e9876b03aa) (w 0x1c140eb80030002 0x1dec0e8810100aa 0x1c1426181bb0186 0x9c440400180aa)) (q (w 0xc8c244400380d2 0x2fe157823680ab 0x30e0d182dd0579 0x28fa0a2c0a914d5) (w 0x1d3c38c864f011a 0xe2c50941bb8fce 0x7da0e8c001071a 0x21c26341d393ba))))))) (q (q (q (q (q (q (w 0x1e3418e839c83ab 0xbb458f81a283af 0x141417888f9096a 0x1f1420a82890522) (w 0x1c1c38887150a4e 0x41c0488c65147e 0x45c22f88a71262 0x6f41ce827f03ae)) (q (w 0x29b40b341d78002 0x21e40eb87191722 0x14220dec1bd088a 0x2e220ebc0d3164a) (w 0x12bc31b41d98242 0x1cd43718113024a 0xf020f6c1d700b2 0x8e422782770b1a))) (q (q (w 0xa26371844d0892 0x1ce409f8b2f0cbd 0xa242f7859f0746 0x44c0928637052a) (w 0x1b8c23e80e10402 0x317405780fb07d2 0x28ac0eb80590e6a 0xa260698bbf07c6)) (q (w 0x10542278aff0e71 0xa5414481ed0782 0x1b8c08981250c6e 0x3840eb80590e6a) (w 0x28ac62e80af01f6 0x7340698bbf07c6 0x338c0bb8956824b 0x38409089eb0cbe)))) (q (q (q (w 0x1ce425080fb1712 0x1cd45158c5d08fa 0x2efc1f1870103ae 0x3ee09280d300b2) (w 0x28ac0a28bd11711 0x762090c0d307c6 0x12fc1f48121174a 0xf8c515812501f6)) (q (w 0x4740ec40fb81a6 0x2e22090c0d31456 0x34c5158bd111aa 0x662092c3e30242) (w 0x34c0548bff0a92 0x255c59c80e08153 0x27ac32f8ce302ee 0x49439c80a91712))) (q (q (w 0x1cd4515847d0242 0x2efc1f1870103ae 0x2a607d80d300b2 0x75c05480fb17a5) (w 0x338c4ab40a98396 0x5c40eb87350e72 0x33bc0e58bbf08fa 0x2a416d80e100b2)) (q (w 0x2e22054c0d31716 0x72c0548189031e 0x34c5c58a2b11aa 0x14463588488153) (w 0x2a40d980590e02 0x166261870080a3 0x142070ca771509 0x178c52140fb8a1a))))) (q (q (q (q (w 0x39407985a50dde 0x1b8c4a4831f01b2 0x22e437c80510dda 0x80437c83df0152) (w 0x1b8c05488b90dda 0x6cc0318be71362 0x13341f486f7099e 0x296c05488b901f6)) (q (w 0x290a072c0a91172 0x1d7c61b83df14ca 0x16d45f5852b0c16 0x3640748b7d16e2) (w 0x1b8c139882d1292 0x39403484cf099a 0x130c12a806300a2 0x10541c7405182de))) (q (q (w 0x6cc02881ae81cb 0x90413e40518152 0x2a6028845f0b26 0x189a074cc590f35) (w 0xccc28a40f380a2 0x486028842681f7 0x266a092c0510915 0x231434e416f8002)) (q (w 0x13423687de8313 0x14c0c4418f80a2 0x1ef445f837680a7 0x61c66741898cee) (w 0x1a720ccc1cb031a 0x13a43ef41af991a 0x16540fd41b38f1a 0x7520ebc05108b6)))) (q (q (q (w 0xb432789e302e6 0x5920eac0510cee 0xc4438c87cb116e 0x275c0008051084e) (w 0x7543a78037009a 0x1a438c840f0ae6 0x5ba0eac051035e 0x2c044968349059a)) (q (w 0x1f2c36a87bd117e 0x103c2dc878d0cee 0x1443cf845b0b4e 0x4fc16d8ac683b3) (w 0x76415d87e7187e 0x75433b8043001e 0x14c3d7845b0b4e 0x1440d7806b0f3e))) (q (q (w 0x626028818883b3 0xb340eb828b02dd 0x1f2c36a831f0636 0x1ebc22d85a70f1a) (w 0xa14177416f80a2 0xcec19787e703ae 0x764327818902de 0x10c007806b0f3e)) (q (w 0x6bc33b87cb0daa 0x7543c680530f5e 0x2ec038416f8d3a 0x264c39a418980a2) (w 0xe9c1ec416f82de 0x14408341af869a 0x4160288104820f 0x592084c0510211)))))) (q (q (q (q (q (w 0x1440b3416580a2 0x58e028816282cf 0x28ea0b4c05102d1 0x1441fb41d58002) (w 0x766028821283af 0x103a0f6c05107f5 0x14421041fb80a2 0xa2602884448427)) (q (w 0x116a15cc0510895 0x14422f42bb80a2 0xb360288460857b 0x18c2167c0511481) (w 0x429242dd8002 0xbbe00085b285db 0x160a178c0010ab5 0x4476431d8002))) (q (q (w 0xc8e0008586863f 0x14620f1c00103c5 0x14423d432f8002 0x136028804c8693) (w 0x10621a6c00116b5 0x1442f943a78002 0xf8e02884b28753 0x12ea1fbc00112e1)) (q (w 0x1445a143fb80a2 0x103e028894a8817 0x12f220cc00108a5 0x4291442180a2) (w 0x4028830c884f 0x11160288800861b 0x138a225c05109bd 0x403c445380a2)))) (q (q (q (w 0x116e028857680f3 0x1f1222fc051106d 0x14427a446180a2 0x11ee028850a88db) (w 0x112242c0511a29 0x1442f0404580a2 0x1226028854e890f 0x128a1a3c001068d)) (q (w 0x1442a8448b80a2 0x128e0288554891f 0x159a1fcc05107f1 0x1442c844a580a2) (w 0x12d60288a748967 0x2d5225cc0510b51 0x1442f244bb80a2 0x131e0288c68897b))) (q (q (w 0xe72268c0510bf9 0x1442b2439d80a2 0x144000820489b7 0x4028833e840b) (w 0x5f6028817c867f 0xb421bbc05106ed 0x14401742d180a2 0x1060288040805f)) (q (w 0x38a000c0010685 0x14427240e380a2 0xa602880288687 0xf1210dc0510435) (w 0x14431043c580a2 0x13860288b0889bf 0x52203fc05100fd 0x14407f414980a2))))) (q (q (q (q (w 0x1b6028806c81ff 0x1b62118c0510461 0x14435244e380a2 0x106e028841a89cb) (w 0x251a24bc051092d 0x14424f44f380a2 0x576028815c893f 0x9a2038c05100e1)) (q (w 0x1440de426980a2 0x484188816680a3 0x1c640268b91037b 0xf4606583d089eb) (w 0xa101c3bf0405 0x32c46544f781a6 0xf9623483e489ff 0xe1a003c00700b9))) (q (q (w 0x18d2126c24d0022 0x11a638c870f079a 0x7f4282c5270645 0x142e08a81048a13) (w 0xf6a286c8230579 0x2f6a067c3d7019e 0x12f40ec82bb0926 0x124c0b2451182ee)) (q (w 0xaea249c17506f6 0xd3408345198b4e 0x192c04486728a3b 0x1e440bb86668a47) (w 0x14ae592804c8a4b 0x2aba296c0370099 0x21e40f545339862 0xc4409041eb8512)))) (q (q (q (w 0x15160ee88588a7f 0x27ac3324549813e 0x14fc2cd81ed1396 0x10cc25f877d0282) (w 0x10ce25f888503ca 0x10cc2a480b101e9 0x27c087810b0822 0x3da07ac09b03b6)) (q (w 0x132c11b40f795e2 0x27c07a80f6821f 0x1c1a07ac09b03ba 0xb6c04d80f5099a) (w 0x161404781ac81eb 0x3d607a808f8336 0x1df207bc0410835 0x141c02644118982))) (q (q (w 0x3d42da80d9119e 0x18f415889128837 0x41408b81150eea 0x13413982bd114e) (w 0xa8a158c0d31102 0x96408b81e30b32 0xfec13d850b020a 0x1654453832d066e)) (q (w 0xaf43be82010692 0x130c43f88650576 0x16141df838705ca 0x22040af81dd03be) (w 0x130c3be41e381a6 0x249c0f1888300ce 0x16d4026841b0562 0x78e06c809b01ea)))))))) (q (q (q (q (q (q (w 0x95446780d90a0d 0x13407a85b503c6 0x96620a8a0c83c7 0x78c04d80370ead) (w 0xa8e4aa809a84f7 0xac61008bcd0575 0x8ec43285cb0ef9 0x16d415d85a7055e)) (q (w 0xb9604d80f504f6 0x20bc2e2844f04b1 0x27c1d1877d10b2 0x1dc40fd85ef03ba) (w 0xb9415e85e30c4a 0x16d413d82a310fe 0x96606c809b01ea 0x1714227834b1779))) (q (q (w 0x77404f8859105e 0x18943b882591102 0xaf42f785e305ca 0x16d413d80d903f6) (w 0x78c151887f01ea 0x216459a40f58136 0x348c14284e90ee2 0x7740f2809f0bae)) (q (w 0x1d8c15d859503ce 0x9ec151887f01ea 0x1c6204dc09b03c6 0x3c04d40f58a02) (w 0x13bc111841e84b3 0x2bcc05942238b72 0x9ee1c4846c8167 0xa1c13c825b07c5)))) (q (q (q (w 0x126a12dc2bb0b2a 0x88c1f34135826a 0xa1e2e18b148447 0x2c52151c06b1845) (w 0xabc0b081cb010a 0x2141518d02810b 0x1ac649805c810b 0x216260808480bb)) (q (w 0x72a151c31102d1 0x52c33642e5966e 0xcde0358c80865b 0x72c1358bbb000d) (w 0x9ae0428693010a 0x74e15b8abf03a5 0xe1e0a089d703b1 0x16ec0358885055e))) (q (q (w 0x78c0d343fb81a6 0x9c1fd806b0202 0x16ec1c3868483c7 0xbfc04143fb81a6) (w 0x121c05d87ea8107 0xe9410583eb00da 0x20c1eb83db0996 0xabc1fd81210a62)) (q (w 0x78c08080d30b76 0x8c010826b0016 0x4cc10782348047 0xd3c1a8830505c2) (w 0xab442f82570a7a 0x4ce152830a80db 0x6ba107c1770889 0x40401c826b0266))))) (q (q (q (q (w 0x8e345802303c6 0xabc3be81770351 0x16ec391831302b2 0x21419680d30267) (w 0x82c2608490846b 0x20c1eb83db074a 0x4041358023046a 0x134c248402383c6)) (q (w 0x762105c1e30202 0x16ec0bb802112a2 0xab448942a581a6 0xa9401c827300da) (w 0x404042832d0416 0x1b6135802303c6 0x82e03684c10d41 0xe40108ae5000d))) (q (q (w 0x9ac10582a90396 0x1e01181e30202 0x1b400381590ef9 0x3ac11a40078626) (w 0x2c52011c007009a 0xc40358351014e 0x58415740399a5e 0x6ba036c26b07ae)) (q (w 0x12f2053c26b0046 0xa0413683290d8a 0xd440fb86a1014e 0x34c2dd803900da) (w 0x1341358085065a 0x482003c023000e 0x132011c8f90546 0x2cb405a406d9836)))) (q (q (q (w 0x30b444383e8810b 0x2d647c8420814f 0x1eec39582990241 0x1e032800681d7) (w 0x1ee20acc11300b5 0x78e3a5864b011a 0xa5c032802713bd 0x7de06680070d0e)) (q (w 0x220c440808b1a51 0x82e0fb806b000e 0x82c03280271215 0x84a0fbc1f7000e) (w 0x80c582420b894e 0x7dc0038065169e 0x242a0fbc027066e 0x7de0fb800700ca))) (q (q (w 0x80e31b80870e3d 0x8d6032800711bd 0x1cf431e80871a51 0x34ba003c0070016) (w 0x8d400380838106 0xac026400783ee 0x1ac69185d6846b 0xadc267813284d7)) (q (w 0x20cc25e41338296 0xf4c4b984cf0b76 0x9ac15a81330652 0x1c0fb80650296) (w 0x1712003c007004e 0x4a4026413382de 0x840d380068297 0x1e003806b011e)))))) (q (q (q (q (q (w 0x86013806b011d 0x17b40bb81a9055d 0x34a402e8885119e 0x1ac01384cf00ca) (w 0x17144e0860a80bb 0x1324283811701b6 0x22142da809b013e 0x233c02684cb00d6)) (q (w 0x1ac013805d16a2 0x86010802b099e 0x182a02ec34d0841 0x69e013808f80c2) (w 0xefc2f8874d0872 0x206a135c1cb03ef 0x1b2c281407d80fa 0xa841e3838911aa))) (q (q (w 0xdec48b84a70fbe 0x61c3f18c030666 0x9ac0b88191031a 0x7ec33a886d0c1a) (w 0x1f432680890576 0x1a6c00381f708e2 0x2cbc0588c0280fb 0x2260b580d30e2e)) (q (w 0x1f409282a10fbe 0x1f8a0c3c1a70c9a 0x1943ce8333159a 0xd041774187830e) (w 0x69e0c184528323 0x7de09289ff08a5 0xb432682a119c1 0x2fec269807d024a)))) (q (q (q (w 0x9ae1df81870982 0x2fec24484bf0fad 0x1e2c0c383bf0f3a 0xbc2135c4c104d6) (w 0x25ec110825f05f6 0x183403a85150602 0xd140bb853b0b72 0x1f43e3836f03f6)) (q (w 0x61c33a826b0fc6 0x742110c0d30e2e 0x25ec1c782270352 0x16e430680750602) (w 0x8843d681fb0a76 0x1c5c0bb807d0f8e 0x9ac3f1834501a6 0x76203ac1870cea))) (q (q (w 0x1d439981a5027a 0x19d413587e302ee 0x1d60698717030e 0x4f618e85d90839) (w 0x5a20a7c3dd029d 0x61e05d8a8b03de 0xb3a0d2c27b03ad 0xe2c28241d1850a)) (q (w 0x168c249831a83df 0xb92110c80310f2 0x9fc0ec42278712 0x47608e814484d7) (w 0x4720a2c1c90399 0xe24542411d81a6 0x90a13dc3b30393 0xa44121c32b0662))))) (q (q (q (q (w 0x139451b8201044a 0x1cd439887250e5a 0x77404d844c8503 0x117c3ec4297801e) (w 0x90451b42998f12 0x6e432087910fc6 0x3d42c742a38666 0x492152c2b912fa)) (q (w 0x236c0ae429b8536 0xad616284e48553 0x1802170c3330619 0xc3438e4301903a) (w 0x2a6a182c7150e22 0xa4424742a7854e 0x1ecc3f387dd0fc6 0x8041ac43378f22))) (q (q (w 0x1f9c3ee82911556 0x1521a7c7910f66 0x154c3c840558252 0x26e40834359844a) (w 0x13143e941098212 0x1254055813886f7 0xdb40aa8a9b05d2 0x4e63be80ab88ae)) (q (w 0xba660f85c3154d 0x43a1d2c4cb0589 0xd9c32f43b38666 0x88a1e3c7230c6e) (w 0x29a2111c5ef0522 0xd643f343d38ada 0x279423c43598aa6 0xfc41f98a0c87f7)))) (q (q (q (w 0xe5c10f813c87e7 0x2cc10a8424827b 0x1a0c66484a70baa 0x11ac1b684fd0a6a) (w 0x114a059c6a706f6 0x40c36a421593da 0x133c1fd436d8122 0x30a1cbc3a10702)) (q (w 0xcf40c840c38d46 0xcf417741918bde 0xa4422f8225076e 0x5d40b242ef87e6) (w 0x21e438a81658282 0x8f4245433d8512 0x1824256819d087e 0xa244a085270bd6))) (w 0x186c1fdc3df047b 0x1a6419c86728837 0x20fc1f3441d8eda 0x107e20a81bf0a6e)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14315123814493904920648),(1,105565398376512),(2,1013424829016588402),(3,1761313),(4,98967590600843),(6,136905372663886),(8,1728719),(9,45195780318025012126042923592916860945),(11,1950097124108599303),(12,7084094707692833464345),(13,995381289220464673),(14,136354878382177),(15,3309632),(16,14429692049),(17,69521499588894111855689775),(18,91282754682830183748558895),(20,8117553744529989263415),(23,990858444313993241),(26,1117024664419754081),(28,68010010327079028511711384),(31,1630424025011150890),(32,284759156212289090248614658082),(34,35737886392352),(36,963229180482502800010052812884),(37,12215246902),(38,1425454),(39,120960440311955),(40,614090803521155609590000640032),(41,131956093378672),(42,8892393609601316413585),(44,136901680382006),(45,91282533493061179851276335),(46,3800479665538338209810),(47,105560767512640),(51,126456119107681),(54,12953198638),(55,1013428126678753425),(56,1396182408629633049),(58,128655813328993),(60,14942371661443848871953),(62,128649974784033),(63,3221610538),(65,123709488119965),(66,7195099482442398113937),(68,1085496166010003562),(71,128653129236586),(74,986406528108871734),(76,16712081601),(77,11476811914),(78,8486466157489234174016),(79,15234908298),(80,26911473698),(81,106663970488458),(82,106664238923914),(83,596758130448736629617025425523),(84,58829979639878),(85,5030634339837464990356830028013683),(86,16443531378),(88,16174653495),(89,281379259168764688727761158350187971651622078400372790),(90,69521499588894111385903146),(95,12483182678),(96,74962293209700666021634215),(97,72845861274073425589649602),(98,1116991675178483832),(99,34155954825249060334985233),(100,132506923311279),(101,15101288643),(102,15101288605),(103,1013430327178813634),(105,1581239),(106,132506923434153),(107,136904902713525),(110,54979474079787),(111,6125550174724662433780809840582690),(112,1085496717980942542),(113,9150639022727563444303),(114,13872496541113814548536),(115,12987016787981905887309),(116,8486511197880870289497),(117,8634085135073625374767),(118,1058470171944280203),(119,136349240926328),(120,102266259734699),(121,57181517660198),(122,8855274924974552252467),(123,34760565381048965578145826),(125,12987052816778589241376),(126,1042381785096107204935806238754),(127,4464621029226963460152),(129,11142342363015744405542),(130,166029477404714),(131,166029477404710),(132,91282754872004455023632422),(134,119309226369078),(135,15503671382),(142,1058472369222705325),(143,11437850583653882978342),(144,432),(146,53332220182560),(149,8670987639222432776239),(150,6125901788082387373775800200724527),(151,93698871981316798882963503),(152,136904298741905),(153,16107257968),(154,1085494517749325969),(156,5030634339837464981339734027468915),(158,62476170260689030679343862227705405516),(159,1540297598853234713),(162,1121528264315641970),(163,1008911879848075288),(164,36574175444400187866800160),(165,132503030603822),(166,136351723896952),(167,1612416774937829446),(168,837769598330101906),(169,1008911881392504865),(170,16175161520),(171,481941788937347119),(172,91282533493061179852333103),(173,1544801199621603384),(174,8855446074959027961910),(176,121506236358689),(177,1396146674501828646),(178,11437526324481114988599),(179,170428060852262),(180,170427993702438),(181,132504104542361),(182,1008892088639684641),(183,16107331696),(189,1932100870829899855),(190,62129386946608),(191,8633913992795529773222),(192,74961665921321318558793817),(193,9150666053128802877545),(194,15503638614),(195,7261870236191087639692206326341679),(196,11437526317883374034969),(197,93700015999248376886198328),(199,8855491093358417764400),(200,68457696234291698519862783501635625040),(201,871584749212112526213223555104),(202,74962293205222908206211266),(203,134702591033496),(204,1080970024984977520),(208,747786511497275894337924096024),(209,116561924391106),(210,4464548963384440586272),(211,614090803668837615038381097016),(212,63225878478903),(213,123708951249049),(214,6711361570),(215,123709488234690),(216,1035926881885814886),(217,100954161428932486692036688),(218,4169256925423617753120),(219,108203325485551235583762470),(220,9150666047630171045977),(221,614090802119094952709451423792),(222,3758546982),(227,71032915284523648158122098),(228,16175161437),(232,596758430023418982762189094944),(233,123709488119953),(234,54978467217414),(235,53332488683552),(236,3758546994),(241,8486511185785705512993),(245,517949695235383329),(246,66524144877593),(247,30226724577600827246051362),(248,1013426478418354370),(249,9150670557277851328681),(250,16711901397),(251,72844274430684240670031904),(253,413),(255,4464404825654161514513),(257,7084387473003888517145),(258,284758551601791844287769075746),(260,59485062437019639940397353020015870024),(261,134698295296056),(262,886437612163876186140134916160),(263,4464621029226359218201),(264,503677388429974213412066381604505143140386),(265,66528238829624),(266,36574138573430588810133538),(269,481935193277063238),(272,127243907144467899847548983),(273,8356649896469834682729152039370784),(274,12987016787981905813536),(275,136352395100253),(276,8264979098125117898785),(277,136904298848450),(278,1117019165787865203),(280,5839142982),(281,1121520016837673154),(282,1187886),(283,14362820694),(285,2039922),(286,7342529416892083051268122754900002),(289,3724368744495506113872027467628901139416178758),(290,1013429226861772953),(291,9187541518629631230146),(292,129207784661197),(293,1085496717376848066),(294,14698537099),(297,981897982156300426),(298,1499250),(299,1085491220020125890),(300,13087629450),(301,53331616178208),(302,9150670557277314531480),(305,15200626076826045120544),(306,8707921672962785812686),(307,129208120270962),(308,96722957958226299228446752),(309,9150449851754151862322),(311,8892389116998885998786),(312,1085491220020101314),(315,1504246261309063238),(316,183623811194954),(317,596758127570643688116129030176),(318,183623744045126),(319,1116998272919207993),(320,32156760572437310907295282774016876656256050741280),(321,6125857220424669676987534625079343),(323,1117013666820194418),(324,420),(326,136904298856642),(327,1008889883777048600),(331,129207784464522),(332,72544035606949261717733408),(333,508960090112991264),(334,9187491977934554128578),(335,8855446057364291846193),(337,3724562048144186147649983250289886297890431063),(338,4868357730336064831845895062315120),(339,132506923212914),(340,74962256262186367517638710),(343,1761394),(344,56630687948874),(346,614090803299830722704764780576),(347,123709555228817),(348,416),(349,428),(350,424),(352,1013426478418247825),(354,9150593984536695742522),(355,1540294300586926150),(356,8855446076609974075592),(358,481935743771099215),(359,596758433233301074223644999712),(360,34458297037191550710628386),(362,134156526633132),(363,1121502422301589528),(364,1085496717980950733),(365,1892466),(366,14942407690241203429452),(367,1085484072456282306),(368,299615948062349129859136675872),(369,1843419),(370,136354207375512),(371,120960977100914),(372,8892321537711881994298),(373,963886882650996851),(374,224852409729030),(375,7464798280505647108667500210544672),(376,3689767698990916796488),(377,98967590625448),(380,13873626949019069382712),(382,1013429227600093378),(383,8302030247998388715677),(384,58491062446398744378748217213598834720),(386,5030607089134016699139895255810080),(387,132506252411074),(388,120960843423901),(389,1013428127551553730),(390,299615948062349129859136684064),(391,103371644007129452095668311),(392,3547447),(394,579425458704555253046377447483),(395,16443416690),(396,1540279456911474758),(397,188022394642514),(398,1824012830304206920),(399,1747451636638908488),(400,1013431425616593053),(401,1837523629186318408),(402,1013431426891710658),(403,9187347845152077373612),(406,118207701319704),(407,213857293451270),(411,5030631863655118179298559530901591),(412,1085491218274820249),(414,69519949787682791498457147),(415,123314123386406114666217497),(417,5030631862445970836595770831593519),(419,297135835857889432578000748568),(420,4243215057748501389391),(421,13577312604387052888081),(422,463925740354986002),(423,3925396716719636972610987755766758735925149783),(426,16443252917),(427,8892371098751817236656),(428,871584749913088770774127009824),(430,12953485483),(434,36574175444396339576037408),(435,123708078497937),(436,98967926169768),(438,11142914320168420458531),(443,436897547668365329),(444,1558296054712647754),(445,206724829847640),(447,8892389109850986635458),(450,120960977551443),(451,106110590083127),(455,1693419987324829752),(456,9187564045423861055566),(457,1058469622054404249),(459,70730241049213777210482803),(460,1013430876330541209),(461,1085491219952844953),(462,508942495779250208),(463,123708078530705),(465,16711688363),(466,9150625515231645474874),(467,4464585000429071990818),(468,508960090113040432),(470,14295474290),(471,1121520017038917777),(472,132506252402882),(473,1040433776624935001),(474,7140022271288687504652877993533472),(475,12987052816778052313120),(476,100953940049995807582715983),(477,8892389113699881304268),(478,34760565381070958293868591),(480,1657386792527724592),(482,11142698207316200529958),(483,1013412174632255504),(484,1657386792527921232),(485,1657386792527921200),(486,12987016787981905428497),(487,16443400306),(488,16175079643),(489,1058466322848481474),(496,194620672491619),(497,53332488618016),(498,8670983144970735247554),(499,1657386792259289136),(500,15436898419),(501,129207046324394),(502,3579064714900986708000),(505,1657386792058101839),(507,54977863237638),(508,63779392602162),(509,7342529416892083051269772156559394),(510,129757473316978),(513,9150620994039630798912),(516,108202698242195238399959087),(517,544988887132012576),(518,15101239410),(519,544988887400448032),(520,14430003320),(524,490950639741468744),(525,8458061945092924924586870977290274),(526,1085493969133813784),(527,7464226349789387355821756234801186),(528,26391433527334),(529,132506923573442),(531,1824007880823816198),(532,1013431426220679362),(533,105560767381561),(534,72846451614918130630205554),(535,123709756555421),(536,1117020816129196200),(546,544997684231733304),(549,508963937799495697),(553,66527433523256),(554,1121520016166502557),(556,1504317188130594886),(557,34155991687204313848217632),(559,508960090113040416),(560,544997684231667760),(561,74961702724744620927254685),(562,129207314800787),(563,4868347825001918953402195382108247),(564,871582331471045670604538036256),(566,990858444381102136),(568,1753174),(569,8892384608999064420448),(570,129757070663794),(571,1053965471060451424),(573,96723215973969593341706272),(574,14362787926),(575,36573585072016539659739153),(577,3383355),(578,544988887400505424),(579,91282754872004460325232678),(580,56630755123279),(581,58830449360938),(583,3948067152569081397327),(584,9150666030585056788624),(587,5030617002329279606708451744088120),(591,70730646787462470421659686),(592,136355213844595),(593,986341650614378528),(594,508963388580814865),(597,204517015437396),(598,13726043988680449474610),(599,13577312602188029493265),(600,864753805920100416),(601,8634112174271494750287),(602,74962256262181963698995232),(604,74962256181087482048905248),(605,70730204092622452745166912),(611,1396148323769171987),(612,56628540211247),(616,792356587177400500631468638240),(621,8855220860884946976800),(622,131957100290162),(623,544988887064903712),(624,1020135437826175645975857856537),(625,63228026224727),(626,72543814246066556087255072),(627,16711909593),(628,1504261105521393743),(629,292764765259038737),(630,74962293205220706565341299),(631,12987016787981637378080),(632,3837386676579871416367),(633,1360145915297783846),(634,8855473083362115977272),(635,12282110016),(639,1013430327245963474),(642,450406147326279714),(643,56628540203050),(644,31133529582237247668281378),(645,1360122824748253201),(646,359),(647,594269252609454745176567570470),(648,4464630028179209642009),(649,12986944727088460570656),(651,103372308143979643743690822),(652,343),(653,9150575971789333659800),(654,11142297346260991336466),(655,11142297321521979711530),(656,26039058466),(657,8486186900221437157409),(658,9150512885651294593079),(659,27448344610),(660,13651694059682874056754),(661,16174817326),(662,1695790),(663,74958713771164452752982032),(664,3547439),(665,1058456975187476648),(670,1085491219214647472),(672,3187043),(673,111830066050899828258783266),(674,132506923581635),(675,27112800290),(681,12987052816778924843040),(683,7505070978810781986962331767668786),(684,7505070978810781986970028349177906),(686,1085491219147604166),(687,8633913996085943459883),(688,1035935120370294823),(693,11806425149669892284448),(698,1008911880117420065),(708,1612416766616289318),(709,1080943079768596527),(713,3481935),(714,3514703),(715,7896134311185476681872),(717,1396179110363332663),(721,3449175),(723,3514711),(726,36574286124867380379582496),(727,3416411),(728,3514715),(730,126453636218982),(731,120960977657970),(733,12214255649),(737,14765432946),(738,131951194357872),(741,12618117938603604238415),(743,36574175471417938279972902),(744,8892195431967533416464),(747,10470178954),(753,3481963),(755,837736058795597913),(758,136349240868984),(762,111829881547431942942285874),(763,83572682735640),(768,871584749544235018415329902624),(769,1666451723256750181),(773,128652659474538),(776,13577312604387119996975),(778,123709555335362),(779,2040035),(780,1859767),(781,3416427),(782,6826115061372641706038),(783,111612913664058),(786,109412029908202684592807978),(788,911181903773496907051444265040),(800,9150593986729276547159),(804,111225603132089712731619362),(812,8264798946438139879449),(820,12214747222),(821,7261682063565781206096727329161263),(823,12323388911620708761679),(828,15101296721),(839,7261682063566002567025611843829807),(847,132506252238926),(864,3449191),(875,102266863435834),(877,15100985398),(882,120410080722998),(884,1085495067505197165),(885,134156191015117),(889,1558309798607994954),(890,8855121781696299016225),(895,9150593972439249518625),(901,132506923434160),(915,1020120927506570782151277215823),(932,9150449853955188408377),(956,16711598166),(969,59487983428382150590640564383324520527),(1013,8855473062466562695215),(1014,13429720619805338624043),(1016,123709555286161),(1018,614091105900292572028834799814),(1021,3383655),(1023,9150621011627119288416),(1033,132505111371945),(1038,8855473062466563088465),(1040,71335294344912791248945290),(1049,1802357),(1052,9150575938799890677880),(1056,1121522764005646438),(1059,614088989948012807706455433368),(1062,11437526296992653131814),(1064,12482723874),(1065,995401077208334400),(1066,132506923630800),(1067,106114617516185),(1068,132506923581642),(1070,123709018415257),(1071,132506252411087),(1078,3514721),(1079,2892097),(1080,9187577554574884929689),(1081,132506252411081),(1084,3449143),(1087,119856566452314),(1088,105562915291200),(1089,123155101335648),(1090,102264380407866),(1091,1085496718316282025),(1093,132506252337346),(1094,8634112177563386011744),(1096,15101288656),(1100,14765531309),(1101,12618090917005437362255),(1103,103371201321342812893675584),(1108,1396217597028425783),(1111,9150670557827942711496),(1118,28724166703),(1120,132506923376816),(1122,14698561693),(1127,100065357152310),(1130,12953444525),(1131,132506252443793),(1133,9150593984536427307062),(1135,864776900563828769),(1136,9150593972441799458873),(1138,1008912431483453486),(1143,129207314800733),(1146,105562914799680),(1147,8634112159971199967296),(1148,8486511180284925698087),(1149,1080987069696835665),(1152,3383631),(1155,3837386685927331061798),(1157,1008911879848984609),(1159,8301989706254349369408),(1163,16174817453),(1164,126458401571015),(1166,8486484121853924925523),(1167,13208413754460270542886),(1171,113259496685646),(1174,1540284404713701401),(1176,3481969),(1177,13960339651),(1184,3449203),(1190,8486484158686758821927),(1191,9150639008432972570679),(1194,1794243),(1202,15101264077),(1210,12322934004626561294353),(1211,113811936198672),(1212,102259816349712),(1215,15101296841),(1221,7505070978808051422927532427984912),(1223,7651115062),(1226,1116976274834137143),(1227,9150639005139001606187),(1230,14697603155),(1234,13208332681418425950255),(1236,12987016787981636993041),(1238,129207784259693),(1239,72846488503903778604712080),(1240,15772434571),(1242,134156593750236),(1247,1058466322915647686),(1248,132506923581610),(1250,123153356161078),(1251,16710811702),(1252,16376406235),(1253,1116999922856960055),(1256,8264686333357711630390),(1258,513468638280433670),(1261,14764908653),(1263,702645114417717281),(1267,188031051685958),(1269,106114684625049),(1271,1802349),(1283,129207784562893),(1287,827016490278295077665666449487),(1290,13208413754460270772294),(1296,1581105),(1304,9150598488137800417432),(1305,9150670557278186832066),(1307,100949475365906288218857546),(1308,129207717552333),(1311,544971292731113504),(1314,12618090910408166268998),(1315,14765662413),(1317,14765744211),(1319,8264789916149141086255),(1320,1504258905759932423),(1324,132506990485703),(1327,1008905284121591904),(1328,12655457293009133510712),(1329,9150422813657874776121),(1334,9150666030035837517881),(1335,124526480408516941180502096),(1342,100953939941889617062133814),(1346,16175161564),(1348,100952795824878851417890895),(1349,108202661326189092844003375),(1350,16174817425),(1351,15101288664),(1353,1630361895557636173),(1354,7600743172038122463310),(1356,109411734719758510718410799),(1357,16376537323),(1361,129207382007947),(1363,837768498281513018),(1365,12618036865563303231567),(1370,134156593750109),(1373,132506923573449),(1379,8855473096552094556231),(1382,16711688345),(1386,136902151110809),(1387,15772385453),(1389,108211921663782136115421254),(1390,16376488109),(1392,8855365002463449587776),(1395,8855274878243026100282),(1396,12953395353),(1398,55497419007054343473973257905663180870),(1399,14765727957),(1400,8670987639222433071242),(1401,121509458231453),(1404,886401642377635721902182555727),(1405,15101305032),(1410,118210386018368),(1411,8634040080387332194393),(1414,7932919673354252394550),(1415,1116992769656299574),(1417,1085494517749522601),(1418,136352395329688),(1422,819754099772031030),(1426,16174817455),(1428,8043645190834743615543),(1429,8670987648019868237962),(1430,106114214731921),(1431,12953493657),(1432,12953428113),(1433,127008626122806),(1434,1080978823225868463),(1435,1117013666820464792),(1438,819717261098623030),(1439,869296444452053046),(1446,123160135164000),(1454,8855274904080005603375),(1455,111829918476942290041921591),(1457,11437499272096421175334),(1458,6643924998),(1461,16175030477),(1463,14698496157),(1473,1504258906229702735),(1480,8855473083357954695207),(1483,1589435),(1486,5030631862445970944682165109637176),(1489,1630361895557537869),(1492,1008911880117485601),(1495,31133049948876931300982831),(1497,8634112156672665083962),(1498,8634112154473641828406),(1499,8486335539904828006570),(1502,11745247248),(1504,12953444523),(1505,123709890822338),(1507,91277847448039477437923375),(1519,13355929156955920621615),(1520,871582331471090706600543387680),(1521,8707921672962785788108),(1525,9150269687976908496983),(1526,136351187091576),(1528,1117015863091470423),(1529,1117015867252736089),(1531,7896134288640320413774),(1532,824234606231822393),(1536,132506252288153),(1537,1053941280395296874),(1539,8670987648569691291822),(1540,8855364996965891448886),(1548,12322888965331752706065),(1550,15839273141),(1554,4464621008333423632416),(1558,8892389113697733558444),(1560,124806650757288),(1563,103371644061172647422779471),(1564,136902151102633),(1565,136353871380600),(1566,8633940996796946661425),(1567,12618117945200271351833),(1568,15101288642),(1572,1504255607157899281),(1574,12282052632),(1575,12322934004627232448591),(1577,927840490828922958),(1578,8486430115490425069607),(1583,810742502202146832),(1584,102266326630458),(1586,9150620988537844391975),(1591,1085492319867273425),(1592,1080969473349263407),(1603,14765465781),(1608,16175161461),(1609,16711688373),(1614,916111901088998416896095567906),(1615,1843357),(1619,614090803336724210853124178064),(1622,1523770),(1626,8670987635374142374026),(1633,113643491624268673533354039),(1637,15839486109),(1639,1080962878159519856),(1640,111829881506892948957519927),(1641,1080925488857841736),(1642,129205704016046),(1649,9150548933144977547322),(1650,886401642303803698614343491631),(1651,9150639005135377129515),(1653,8855364976073895190575),(1660,981883686357368922),(1663,9150422813660022513722),(1667,136902151053457),(1679,7896044216647773003834),(1681,15101198493),(1684,14429536280),(1685,1360145915297792047),(1687,15101264029),(1688,8486466127797655748697),(1694,131951194415216)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577967 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc8a212c3931a5d 0x7cc21642198432 0xb044bf8a3083e7 0x1be1d5836700de) (w 0x116a216c3951699 0x182417c44338236 0xca423642f98a4e 0x10fe1b3827e8873)) (q (w 0x53e070814f10a9 0x1112094c12902a9 0x154026445b8652 0x172c27787d880ab) (w 0x23bc2a9446d8666 0x2bcc18b89b488f3 0x48c06a88c105be 0x3563be82a7018a))) (q (q (w 0x7ec22f8191081d 0x8dc1998aaa8323 0xe8446285b70596 0x1f7444d87b2854f) (w 0x125612082b08927 0xa1422281c507cd 0xeac69783d90652 0x2b9c39241c5882a)) (q (w 0x30b407c81548937 0x9244d740f99382 0x20cc24c415588ae 0xf5c3f883248493) (w 0x131623b804c897b 0x1e42280c3610649 0xa741ec4503952a 0xfe214ec0cf064a)))) (q (q (q (w 0x144432f4515894e 0xebc1af83248a6b 0x25fc1614325897a 0x1f43dd42c387b2) (w 0x1d603a87ba80fb 0x314a1d7c8570361 0x236c18244bd90ae 0xd0414d43058e32)) (q (w 0xd061c484688537 0x752234c3e901f1 0x127c0a180f7040e 0x1aac39680bb02d2) (w 0x21e439987010e62 0x56c09f40f78512 0x149428180e48287 0x3963c687890f22))) (q (q (w 0x34c1d585c308c5 0x784005829682b7 0xa5e0f0854483ab 0x1cc4394889b0e49) (w 0x1ce224fc51908c7 0x146605d865f00e2 0x1cc439280c70c6d 0x197c10787388a6f)) (q (w 0x151a107c7310e6a 0xe241f1453b884e 0x21b42a9810e8a7f 0x119404f45458576) (w 0x9342968101180e 0x16c25f83a4813f 0xe240eb8a211a56 0x14c406980110702))))) (q (q (q (q (w 0xdc02680750242 0xa7c6954011813e 0x14c4008872b08e6 0x13403a802d0242) (w 0x16a008c09f006e 0x13406982db1442 0xa0a02dc09f006e 0xa0e3958473053e)) (q (w 0x1102232c8a90395 0xdcc1ba83f913b6 0xdce15c861b0712 0xa8406c89ad0781) (w 0x3e45ae87350a3e 0x18dc02683e90e62 0x8dc16284e287f3 0x1ca41fc84cb097e))) (q (q (w 0x7ec2f781210a62 0x110603585b487f3 0x3c41f5824f025e 0x13406984a1045a) (w 0xf041988418849f 0xf3408c89a905ee 0xf3632187af0542 0xf3416986f316bd)) (q (w 0x8dc4d88af10472 0xfa407c824f0982 0xc4415d886d0b62 0x25040fd85ef0242) (w 0x93e21a804d0512 0x26a41c48a850f5d 0x1ecc32186410a8a 0xed21e6c2bb10da)))) (q (q (q (w 0xccc07c85410002 0x138c1ee83e10662 0x8dc30183cd19a2 0x93c1ff84cb097e) (w 0x250415d886d07f2 0x621a80370512 0x1cac0a080230099 0xa7c03c83c08047)) (q (w 0x3e42e3844f0f7a 0x12a41ee83e10892 0x1f046688b5f01e2 0x132c25f82370942) (w 0x1e94322802307fe 0x34c00087b50e56 0xa244a081fb0bde 0xb40088435006e))) (q (q (w 0x1e60328cfe8003 0x1fd41428125045a 0x1cc439c81b70e6a 0x26424341b781a6) (w 0x269420081f9036e 0x34c5d9866b0e62 0x119414486c10a62 0x6de0908311009a)) (q (w 0x43e39484e3021d 0xe942658acd1a3d 0x119439581b7021e 0x484188803700ea) (w 0x6008802d0002 0x170c56b818d0189 0x137c1c48bf30396 0x662008c3e3024a)))))) (q (q (q (q (q (w 0xc341c4822715ae 0x21b4199855306f6 0x43e0fd860d0576 0x43c32982a10fcd) (w 0x13ea087c2db103a 0x3e40ccc457015a 0x8ec008810f036f 0xb42008c2af046e)) (q (w 0x1b1c3da87bd0ffe 0x5ac52f410f8f72 0x19b4597810f0162 0x1ee447c87c10312) (w 0x34c01b804d0022 0x10d401681210622 0x46000823b05b6 0x43e24380bb0601))) (q (q (w 0xa14409815705d1 0x7e62a984df0712 0x21b40fc8a210259 0x13409085310576) (w 0x204c2e181b083f3 0x18042a982850712 0x43c05881f90fba 0x48429882bb10da)) (q (w 0x8dc01b804d00ea 0x4008802d055e 0xdc026823b0506 0xb4090853105b6) (w 0x600880750002 0x46026828300e9 0x43e090853109e5 0xf4c22b8a59137d)))) (q (q (q (w 0x2c9427641f986fe 0xb41a042278132 0xc12127c0d30706 0x122c5da80950476) (w 0xaec436824f0472 0x1342af80750e1e 0x256069809f006e 0x2545998b3d0249)) (q (w 0x25606987190e1e 0x8b422182390185 0x26402d8bb516d6 0x14c401b804d0abe) (w 0x27c15c861b0242 0x236c251405b81a6 0x16c25f84cb046e 0x1c3c04f8075012a))) (q (q (w 0x4ea02dc0d30002 0x65c01680d115ba 0x233c0e58061039a 0x25601980d30096) (w 0x2f435387110a75 0x30e08780bd8e2a 0x25403a8037009a 0x256069870d0e02)) (q (w 0x138c46d833505ad 0x34c38784cb046e 0x1c3404a82db01a3 0x7242a9409581a6) (w 0x8ec15d871d10da 0x1c3c01b8469131e 0x30a04ac0d3012a 0x1d401b804d01a6))))) (q (q (q (q (w 0x34c380870d012a 0x1c3204ac00100b6 0x16c069809501a2 0x604a82db0002) (w 0x64411b84c10e71 0x1cc439a849b0502 0x21b42ca872d0e4a 0x19425c405b8576)) (q (w 0x30ec1a28d28812b 0x49401588fa8187 0x30e11680c301a3 0x65e493806117ed) (w 0x89410083f315d9 0x726198832b0522 0x16d2029c0530b89 0x724339824f80c2))) (q (q (w 0xdbc19a819700a6 0x30c260823701a2 0xfa421a80d301da 0x17bc15d886d0b2a) (w 0x3a2061c00103f6 0xe245518441049e 0x2e4405d845f044a 0x47c061804d18aa)) (q (w 0x484436831100b6 0xdbc21a80d30576 0xe1c395405b8002 0xe8c116405b80b6) (w 0x16d409788848187 0x3b6199845e81a3 0x1ac59280d10099 0xfa44d881210622)))) (q (q (q (w 0x49c19381ce825f 0xac40744283823a 0x34403084a3032e 0x8e411b81210622) (w 0x8b4141804d15e2 0xfa44d880d3025e 0x47c47c852a81d3 0x3a439581210622)) (q (w 0x16e00080d300b6 0xc4595806b0135 0x1ac06840e987d2 0x3c2097c1210622) (w 0x1392057c35d015e 0x26c409740f199fe 0x16c1f480e9009a 0x30c59540e98002))) (q (q (w 0x47a061c3e901a6 0xc440698729129a 0x26c4061412f8242 0x402d80e907d2) (w 0x30c41aa8a9a80b7 0x30e0588887044e 0x132c25f83870569 0x2caa074c00100b6)) (q (w 0x30c07441979362 0x324424c405b80b6 0x19407840e987ba 0x4090831108ca) (w 0x822113c0d3045a 0x10541c6838b0536 0x1e043c6879107be 0xa2436087890f0a))))))) (q (q (q (q (q (q (w 0x89e26082268413 0x1c92141c8d505a9 0xa7e090831108ca 0x16543988c4f0e69) (w 0x8dc14f84650576 0x40908311044e 0x1060208bde844f 0x223402688f901b6)) (q (w 0x1cac36384770f72 0xae430d807501a6 0xad2113c05b044e 0x41c380f100ca) (w 0x1caa078c227097e 0x48418880f108ca 0x1ae0358c6081e3 0x13545498049063d))) (q (q (w 0x250409283e305ee 0x12615c861b0512 0x18dc21e81370dd1 0x124142829304ea) (w 0x13433589a50826 0x1b04069836f00d6 0x1cb415c861b0512 0x21b41db8bb30e62)) (q (w 0x73a024c3130576 0x1ae0698127176e 0x1e623980790249 0x1e414281590919) (w 0x1ac026866b0826 0x189421e80d9089e 0x34c02487290482 0x1b04090853100ea)))) (q (q (q (w 0x11cc15c861b0512 0x1ce45d987310e4a 0x1242e582368093 0x169c39287310e72) (w 0xc4423284730576 0x2a9a024c0990242 0xa1432f8b13165e 0x8dc16284df0a22)) (q (w 0x132c05884bf0e72 0xc44232804908e6 0x3c402d80010242 0xabc17082368093) (w 0x1e343c287890092 0x11b202dc0010f22 0x1e615d886d0b4e 0x3c602d8049017e))) (q (q (w 0x3140e5818d05c9 0x8941c485c31132 0x12402d80f10fce 0x239202dc2bb10da) (w 0x102409f866d165e 0x1ee415782370402 0x1ef43e087ff0f06 0xa242d386c100b6)) (q (w 0x16e02480010576 0x2e72078cb2f0979 0x47407885250056 0x4de59783ae824f) (w 0x297a0acc10111c9 0x5642338b31165a 0x117a0acc0d3165e 0x80449686770392))))) (q (q (q (q (w 0xaec43685a70b2a 0x8c20c6c1fb0bde 0x4841888201030e 0x16a0c3c2890d82) (w 0x12416d80490476 0x32606481b680b7 0x2bc54583dd032d 0x32402d40af809a)) (q (w 0xb843c841978092 0x6de3c487850f1a 0x265c0e7c11300fd 0x2fcc42b89eb009a) (w 0x6dc03c84b5018a 0xd641c4889909ba 0xb6c15d886d046e 0x2cb458a4079855e))) (q (q (w 0x89e0ab804c836f 0x2cbc5928aa70362 0x43a13ac0b102d6 0xac6069872518aa) (w 0x2fcc0eb8389050d 0x26403a8275055e 0x16c239828785b6 0x12a024c049032e)) (q (w 0x18740e6405b81a6 0xe2444c81cb190e 0x43878c0907c6 0x2c720cbc0d30092) (w 0x32402d80a7183a 0x65c069891708ae 0xa6c282405b8092 0x1c6435387110e3a)))) (q (q (q (w 0x186c549815d05ee 0x1c3c60483e30572 0x18d460c89c6814f 0x29c06b8b1d1a0e) (w 0x1d43848715176a 0xe2444c82bb0b2a 0x34c3878c0907c6 0x574587870e814f)) (q (w 0x29e05384bf01a6 0x197431a834506ed 0x1c740e58b3f151a 0x1c3c0538099122e) (w 0x4024805b0e12 0x137c05f40a781a6 0x1c3c60481450e3a 0x64c17240bf81a6))) (q (q (w 0x21b40e58b3f151a 0x1c3c04c89170576 0x16c05380bf01a6 0x24ca000c0010092) (w 0x1260f381e50592 0x43a02dc1d50001 0xdc02682db0ac2 0x1c8a05fc387014f)) (q (w 0x1e20c9c001070e 0x1c8c3b180bf028a 0x64c000805b00ea 0x1e623282da80b7) (w 0x113414340bf8eda 0x1d8c04d805b0326 0x784005800f03ba 0x129c014405b8002)))))) (q (q (q (q (q (w 0x46405d81068053 0x64e34e862d0d32 0x114a0cbc20107d9 0x4fc03882878802) (w 0x1cd41b38536856b 0x19411642c98e46 0xdc65a42d581a6 0x281c4d8830b05af)) (q (w 0xe541f283d685d3 0xeac59b43018196 0x113c5f143058396 0xf6c4b282850792) (w 0xfa420a84450652 0xc2c2cd87348617 0xefc16a832d02ee 0x48418883e905d2))) (q (q (w 0x1a6418081fb0bde 0x8b416a83050d42 0xba615782d581a6 0xb5e0f0800b05ad) (w 0x4fc0388177050d 0xaec2d383290caa 0x8dc35081210622 0x18540ad81ab0d32)) (q (w 0x1c617482d505ae 0x235401882530a65 0x33ac230878c82ef 0xa140bb804d015e) (w 0x2cbc1ed896515d2 0xf640568264815f 0x9145e186eb08ba 0x8dc1b380af06c2)))) (q (q (q (w 0x194a057c2890d82 0x2bc3f3879112ea 0x1c411b82bb0b2a 0xd9c16a82e905c6) (w 0x3c04d8b2a815f 0x4da0bbc1e10016 0x2bc34c425391aa 0x1c4171817702b6)) (q (w 0x1222132c05b05aa 0xa141ed83018652 0x183411b80e51706 0x1a6415d81fb0b2a) (w 0x5dc0ad82650617 0xb54174807105c6 0x3c068426580b6 0x1852068c1ab0016))) (q (q (w 0xe1c391820f0652 0x134090831101a2 0x29c3b840d1806e 0x6ac58a40a78e46) (w 0x34606884dd014e 0x3c46018af90189 0xba612988d510ae 0xba402683870591)) (q (w 0x2cbc0328237054a 0x34406982890d82 0x81439942e985c6 0x1cb435587290e4a) (w 0x10540718790840b 0x2dc088811307ce 0xc44102811f1782 0x1a740fd85ef0242))))) (q (q (q (q (w 0x6bc14282e30712 0x6bc17e83d681c7 0x6bc0718698835f 0xe617480d10072) (w 0x1cc439c84150cd5 0x1b0406983870e6a 0x2bec16140e38512 0xae0f281e70056)) (q (w 0x34bc1c482cd0d35 0xb4c18d832907ae 0x8dc15280e50f26 0x38c026802b0072) (w 0xaec2d382e305d2 0xa2436081fb0c1a 0x13e201cc0d101a6 0x13fc0d1826d079e))) (q (q (w 0xe5444883d712fe 0xaba0d1c40d0196 0xa5424741af8072 0x300c6678c5f19f2) (w 0x235442b825301e2 0x484298848681e3 0x1f5c3f58d2a840b 0x13416482050176)) (q (w 0x816090853101e2 0x814598808506cd 0x816671820e810b 0x8dc042c0851629) (w 0xe426e81a3035e 0x6be02d826501a2 0xb0a107c2d70455 0x32c19283951472)))) (q (q (q (w 0xc41d18b2a84cb 0x130413283e90b2e 0x8ec0988acd041e 0x4c6107826502ee) (w 0x1562124c1410491 0x8dc23181410772 0xb8c14489410b4e 0xa1411584c1028a)) (q (w 0x4c415d8595051a 0x5042fa823684cb 0x1db43af84110ee2 0x51417182650e46) (w 0x134c09882891282 0x1c92098c05b035e 0x1cd4398873919ca 0x3cc10389d4835f))) (q (q (w 0xa243608415123e 0x48418880bb098e 0x275401d801684db 0x193c5458b830992) (w 0x2ec263878d158e 0x31c32940178622 0x48400b826d0f22 0xa2436082bb0b2a)) (q (w 0xee20a82d0802f 0x31e0c484150ced 0x17b2136c5010731 0x249c30585b515f2) (w 0x38c026803100a6 0xb2603082890d82 0x47c168cb5d0991 0xd7c14e42e98176)))))))) (q (q (q (q (q (q (q (w 0xacc457429d819e 0x115c1838abb0496 0xace24487248497 0xbf63f181890ce9) (w 0xc4415981570112 0x226592804d0242 0x1cc41c3815b0d31 0x222c19482370112)) (q (w 0x16c12583070762 0x89c3b843258262 0x26c2ae83bb00d6 0x79c391876d0196) (w 0x76c005800f03ba 0x4c402d832503c2 0x76e08984c88137 0x95c17f88730641))) (q (q (w 0x146408782fc83bb 0x43e09083110176 0x26e09880990135 0x1242098c5350e71) (w 0xde01681ab006e 0x2caa0f0cce30261 0x2ba461882f30012 0x78411b4009965e)) (q (w 0x1a840f6865483cf 0x2418281e70282 0xdc16d84cb0942 0x44402640099882) (w 0x48e091804c8223 0x132018c0310099 0x40409d410b8216 0x89e08086288277)))) (q (q (q (w 0x13212bcbbd0099 0x2cd402640c18182 0xbf60808cd485e7 0x13b217fc8d50099) (w 0x40460343218202 0x3e608080f8864b 0x132193c8570099 0x40426d404b8096)) (q (w 0xcd60808466865b 0x1321a0c1010789 0x5fc026415382a6 0x63e080818e82ff) (w 0x1321aac10109e9 0x404011411d823a 0x4e608081388047 0x420e3c101038d))) (q (q (w 0x49c02640118202 0x2ae08080aa824f 0x132080c1290099 0x2fb4026406b80d6) (w 0xa0e141804c8253 0x13209bc1370099 0x94c02640d581aa 0xae015804c84a7)) (q (w 0x132078c0f10099 0x2c12c404d9872 0xd76003847084b3 0x2d9201ec03d020d) (w 0x247c26380f3040e 0x1840198884840f 0x29409d81cc86bf 0x28e03080330146))))) (q (q (q (q (w 0x29629681db0399 0xb409dc0a30a45 0x14b402480a50f72 0x23ec5c1404980b6) (w 0x148a052c35d046a 0x8d43dc81db84a6 0x16c15d8595014a 0xd861d082e4814b)) (q (w 0x294093416d82da 0x33942e240a58092 0x2cbc5968c530bda 0x49e598802700c2) (w 0x49c5f9848901c9 0x7ec144860d0d82 0x49e02d835d000e 0xb44188811f002d))) (q (q (w 0x17b2168c0bb0242 0x249c10085c50b9e 0xdde03080bb06ba 0x7340898baf0d19) (w 0xd741bb825116de 0x16c09388fb02da 0x93a093c0a50092 0xd8434c4251804e)) (q (w 0xe8403b808086c3 0x49c1b086990396 0x10540fd872680ef 0x6040628ccf18a6) (w 0x1c5978159165a 0x49e598805b06ba 0xd3c07280c70811 0xc442d186c10b2a)))) (q (q (q (w 0xa2415d85b90c1a 0x2fcc1a181fb0242 0x31c09382d0818f 0x16c1ae800701a6) (w 0x73408983a8818f 0x1f743ec87890666 0x29403b80c70f72 0x12421a805b06ba)) (q (w 0x34c11680c88093 0x126024805b000e 0x8e41bc83c309c5 0x4bc095802305a6) (w 0x185c15c85af0a5a 0x34c019809f0476 0x8e024805b06ba 0x4ac39a8a890e49))) (q (q (w 0xc4411d83e9023e 0x2ec15d85950242 0x61c3c140778132 0xd74024802300ee) (w 0x9c11a884100b6 0x324c62940778092 0xd745c1809f809a 0x72c0b8818a814b)) (q (w 0x2940ed40c781a6 0x23ec08e823b018e 0xc4417440a58132 0x2b3429140c78242) (w 0x29419a823b018e 0x48418880d300ee 0x26401182bb0b2a 0x8e024805b06ba)))))) (q (q (q (q (q (w 0x1cac39a8c4f0e49 0x5841ef82488093 0x1c1648361040a 0x1de1ae82891282) (w 0x4da024c0490e61 0x3140c08a6f082a 0x5b447d832700a6 0x7ec03b84dd046a)) (q (w 0x1d400382ff0a56 0x16c01880230a5a 0xd740bd82ba80a7 0x50429481b080ef) (w 0x35c0a282ff0506 0xa244a0804d0a56 0xaec29585950092 0x14b403a835d00a6))) (q (q (w 0xa7a026c02300b6 0x1b0406982a515f2 0x3c417240538512 0xe240ed805309ba) (w 0xcdc03688fb090a 0x131403a835d000e 0x16c295804d0a5a 0xa441dc40538046)) (q (w 0x14c0a2809f054a 0x131400382ff0a56 0x14b402682bb0b2a 0x13601180d300b6) (w 0x1d40ab825106c1 0x1cc2029c023009a 0xb402982c50566 0x14e02d835d000e)))) (q (q (q (w 0xc441de84650e61 0x28c0b6406d8242 0x8c02d80e3014e 0xd8204fc053009a) (w 0x13404f8275021e 0x1fa04fc02300ea 0x12406d81570fd6 0xaec2ca816d04ea)) (q (w 0x13402d835d013e 0x126029802300ea 0x165460c81570c6d 0x9d40f340538576) (w 0x484188846501c6 0x4ec051810e813f 0x28e003809f014e 0x28c13a810f0a45))) (q (q (w 0x484298802d0022 0x16c0118075009a 0x55c0db81b08147 0xa2436081af09ba) (w 0x1340518007013e 0x8c03a805b06ba 0x312204fca8d1662 0x14c3d5864b0482)) (q (w 0x28c158809f0022 0xaec2ca81210a62 0x13402d835d0092 0x8ea024c02300ea) (w 0x12401682b100da 0xd740118075009a 0x73c56a406d80b6 0x14c398852301b6))))) (q (q (q (q (w 0x8a2029c35d0562 0xcc2da409f86be 0x27c0ab852300c2 0x14c4036801100a6) (w 0x13402d80490242 0x220a008c02300ea 0x187c5b7402380c2 0x1ca2024c0610d0a)) (q (w 0x79c024835d09c6 0x4841888465058a 0x42024c05b000e 0x42024c04905b6) (w 0x2008c049097e 0x34c00887070b76 0x9b426581e68003 0x119439180cf053a))) (q (q (w 0x416d81210622 0x75401b40118136 0xb6c000820f0186 0x10a457740378136) (w 0x1854265884703e2 0xdc00881ab0456 0x1c8a008c0010136 0x484188801108ca)) (q (w 0x1c2008c09b05b6 0x83c0ea888b0012 0x166c34240378002 0xb6c23281308093) (w 0x222c30a80d10652 0x484188822b0356 0x441ae8001006e 0x14b40ab80be8023)))) (q (q (q (w 0xc4400887230ee2 0x94a008c0370242 0x441858001015e 0x26c00382d502b6) (w 0xd9c0c940378002 0xdc00082d502b6 0x4418581210a62 0x26c00382d502b6)) (q (w 0xde000824b0002 0x416d80c30011 0x2641324009806e 0x2401bc4bf0002) (w 0x406581768013 0x212004c0090022 0x4401c84dd0346 0x26c1ae80010012))) (q (q (w 0x9d418286988073 0xc1c19480890fae 0x400480110072 0xaa01cc09b06ba) (w 0x1dc43b6815700d6 0x4401c82590e46 0x2015c0010012 0xa5427440399882)) (q (w 0xd9c0e981e6809b 0xaec2ca804d0c6e 0x1c9400487330002 0xe416d87290022) (w 0xb6c1c3802b0e6a 0x5ac55340098056 0xb6c05881e7165e 0x2400083b10056))))))) (q (q (q (q (q (q (w 0x48418882db08ca 0x1e439140098056 0xac09083110012 0x8ea008c0370013) (w 0x440048723070e 0x606980010db6 0x2607f835d0321 0x4613481fb0ae5)) (q (w 0xf24150802d0c71 0xae20a8449089e 0xac06c85070a59 0x1d143a784830bde) (w 0xfa4000871f0e96 0x213405d852c8057 0x57c090833d0622 0xae0158cad0282))) (q (q (w 0x1f7429681170991 0xac3a980378fce 0x172c1ae402b8002 0x1cfc15d81910b4e) (w 0x1d2c3a2874f15c2 0x1c9201cc0010e8e 0x1cc439a849b0012 0xe40ba872d0e56)) (q (w 0x5040ba81d88013 0x10d401c8009009b 0x8d432940098056 0x14e022811b0073) (w 0xf0402dc4170831 0xbdc02981bf02fa 0x57c02884b507c6 0x1e4414887dd086a)))) (q (q (q (w 0x120c2f787e70f82 0x8e45b7849280a7 0x14c1ae86a1146e 0x1f7415d85950b4e) (w 0x1d4c3e087910fce 0x401580090e72 0xc40008b048013 0xfa40af8321045a)) (q (w 0x8b400380108057 0x30ec004802b02be 0x241908031045a 0x1d02004c15f07d2) (w 0x2ec01d4053855e 0x1d4c3a7852d0077 0x435787470e96 0x19a2035c009086a))) (q (q (w 0xbe2036c15f0292 0x1c60ba81fb0c1a 0x1a7401081b90349 0x1d60ba8c25065a) (w 0x6d203cc52d00d6 0x57c03c87bd11f2 0x1e6296806b02ea 0x181425582f50635)) (q (w 0xccc07f86cd0142 0x169c099808587e2 0xccc45e84530426 0xcc0ba800106ba) (w 0x2665b786928113 0x1ed43dc803b0f79 0x14b403c80890d8e 0xdc0358009086a))))) (q (q (q (q (w 0x65c029403780d6 0x1d14570873f0bce 0x18da01dc0010e96 0x1b401d406b846a) (w 0x1912036c009006e 0x50a03cc8fb0866 0x2263ca866d17e6 0x1b43ff823500f1)) (q (w 0x2401b803b02ea 0x1cfa036c0310266 0x1d2c3a28ae100ee 0x1840a940778002) (w 0x22e045828f00f3 0x8c044409b8002 0x1ef43c187ff0402 0x1dc0ba809b0f72))) (q (q (w 0xdc036800706ba 0x16c1a5406d8062 0xbdc01c811b095e 0x7ec25a83e30bde) (w 0xa440008753086a 0x1f743f387c10f22 0x1bfa01cc06d006e 0x1b401c805b846a)) (q (w 0x14401d40398002 0xe401b800902be 0x105405d89068077 0x1d143a78ae10e7e) (w 0xd52036c0010e96 0x114c10985a7010a 0x5d40af8001117a 0xec1ae806d0666)))) (q (q (q (w 0x1de00480370072 0x1e0c3ff820109e1 0x5d403b87b90f7a 0xdc01d835d00da) (w 0x57c028403b8072 0xd72028c0010ea6 0xa4408b8051175e 0x1f043c887e70fba)) (q (w 0xdc01c803b0ea6 0x174438540378002 0xccc1f682850526 0x43a2873f013a) (w 0xccc0e880fa8073 0x8e40cc88588077 0xabc23e820104ee 0x104c2e38ada80a3))) (q (q (w 0xa2c42a82cf05ba 0x19141008051050a 0xec3da87b90f06 0x15e448087fb10da) (w 0x5d413481010ae6 0x115c21a852d0072 0x2401b82af08fa 0xccc244403982be)) (q (w 0x11f43a587450e7e 0x57c2968009055e 0x8c5f840518002 0x22c3dc87830912) (w 0x401c852d00a2 0x24157847d0062 0x354350402382be 0xf8c12182768073)))))) (q (q (q (q (q (w 0x1543298293032e 0x8043e9836f08ea 0x26d2028c2bb0b2a 0x53c05682850a7e) (w 0xa24360805101c2 0x8040ea8457086a 0x1f7404580390f22 0x11f401187530f82)) (q (w 0x240af8001055e 0x14a011c0370162 0x104c42a828501f6 0xa2443686c1080e) (w 0x2ec07c83dd117a 0x1d4c3a280010e96 0xdc01180090002 0x1e0a01cc0370022))) (q (q (w 0x28ca028c7b91516 0x101c20988550556 0x1f740ea82890d82 0x1b04545866880a7) (w 0x14c3c8815f0512 0x57c01c87dd18ca 0x8c07c83dd0012 0xc5c55a4039806e)) (q (w 0x215414282df090a 0x1d2c0ea80f30826 0x169c2e540538002 0x14c39f8a8b0ba6) (w 0x1d2c3a987450176 0x3e41ee80090002 0xe41ae80370046 0xe2414284848013)))) (q (q (q (w 0x129c20989b510aa 0x14e199821308a6 0x78c02ac0bb0379 0xe40118001005a) (w 0x14c360805080db 0xf740ba806d0512 0xd7401b802301f2 0x2a2a004c0090072)) (q (w 0x1bfc01687910a1a 0xe41ae80090fba 0xdc01180f907ba 0x8416240098002) (w 0xde05d81668047 0x1a1a01cc2b70c6d 0x14622283291a5e 0xa540218a5107ed))) (q (q (w 0xd9c39f86391102 0x1d3c028827f0356 0xc435787470e96 0xaec2ca81d502be) (w 0x34bc1d5843880a3 0xadc22d869880db 0x1b434e811b0c5a 0x40288175147e)) (q (w 0x97203bc1d50012 0x22669781dd0672 0x12c41fe8c6f029d 0x14b439f802b01c2) (w 0x115c134874b032a 0xa242b986c100ee 0x754004800103f6 0x89c21f84448057))))) (q (q (q (q (w 0x1de39e874b0e9e 0x1dc045c17500d9 0x34bc6918329050a 0x1de0fd85ef02be) (w 0x6ac1b3850f0e7d 0x2ec20a805504fe 0x57c39e874b0e9e 0x26c612869c8137)) (q (w 0x9ba03bc00100ee 0x1d2c1fe80bb0b12 0xbf413483dd07d2 0x1b0403b845701f2) (w 0x40fd82890ae6 0x2202015c02b0012 0xcec334407780c2 0x240008050813f))) (q (q (w 0x46c5c1863e80a3 0xadc1ed828507ce 0x5d422284150652 0xaec2ca81fb0bde) (w 0x754018852d0266 0x129c37582f28147 0x348c194822f0426 0x5d405186991a5e)) (q (w 0xac004835d00a2 0xff4218826e80a3 0x14422b81f31576 0x1c0af81d5045a) (w 0x26a028c0090056 0x6ac0d7409b8002 0x1b040a081e70e46 0x116c33b40a38512)))) (q (q (q (w 0x29e0d58615014b 0x5c15b83670149 0xa2436080a7035e 0x5e09083110312) (w 0x5c06582d702ed 0x10d405d81630146 0xc44015835d000e 0x14404d81750242)) (q (w 0xca410540178012 0x1a6469783ab09fa 0x2404d8175002e 0xff4138401780a2) (w 0x2aec17e83e91786 0x14400b845701f2 0x8d44ef40178012 0x57c61d822c8057))) (q (q (w 0xeb4160865280a3 0x114350811b1a46 0x184094409b8efa 0x26c052c9950147) (w 0x14601887e700a2 0x14b469783010f21 0x24028835d0d42 0x5c3ee80010ea6)) (q (w 0xa144f7861080a3 0x1443508d230756 0x1f9c00087530012 0x14600b81fb0bde) (w 0x1df400480890d41 0x722004c01700a2 0x117c1128a3706ea 0x1d143a7852d0e7e))))))))) (q (q (q (q (q (q (q (q (w 0x17bc2dc80010e96 0x5e15d859503f6 0x1cc4392889b0501 0x169c2ca81fb0b72) (w 0xc442cd40518576 0x249c25285b4814f 0xc4056c06104ae 0x57c260847d015f)) (q (w 0x6341b88230817f 0x199c1128201146e 0x6a40b980bf0ce6 0x130423e823b086a) (w 0x16540fd85b902be 0x10d402881330576 0x130423e823b0062 0x19b2028c00902be))) (q (q (w 0x1ef40c58173015a 0xc4400b852d00a2 0x8ec01884350242 0x57c00484c108fa) (w 0x1e411a890a802f 0x5c03cc00100a3 0x2fe05d8168802f 0x438f874b0282)) (q (w 0x1cc2061c1210622 0x3272062c6ab01be 0x3140a080bf0d9a 0x4841888531022e) (w 0x4cc063c2891282 0x130401986030186 0x134c21a83e9064a 0x8ec00482891282)))) (q (q (q (w 0x1262064c009002e 0x1e12067c3f507de 0x31c1f887c30812 0x134c0af84c108fa) (w 0x30e06182890d82 0x30c5c880f502d1 0x8ec090831102be 0x2400b84350192)) (q (w 0x30e11d8008802f 0xb2c1ea845906f9 0x8c43a188530652 0x11f404e82c70912) (w 0x43a5873f0982 0x165400b83bf02be 0x14b400482bb0b4e 0x34626080088193))) (q (q (w 0x34e022811b00d5 0xf5c547844f1041 0xf1c32f834b06c6 0x1c9401880d302e6) (w 0x17bc1f480170e6a 0x324296800903f6 0x34bc1d584e681ab 0x6a40b980af0caa)) (q (w 0x35e0188132815f 0x34423e80d5015e 0x240af852d0192 0x8cc01c40af802e) (w 0x111c227845d0696 0x1c9410082770472 0x4398871f0e6a 0xa34142822b06ba))))) (q (q (q (q (w 0x1cc244403983aa 0x1cfc2cd80ad0cc2 0x8ac1ae874b0e9e 0x29a039c1d50062) (w 0x165401c80730382 0x48415d85ef0622 0x41f480af03f6 0x2411d80170012)) (q (w 0x1cd408b80c4802f 0x14c4000872d0e3e 0x2fc3a540398242 0x1ce0a081210622) (w 0x250406784d3018d 0x2e440b440a78512 0xe40a08073014e 0xc4421a815f0002))) (q (q (w 0x8ec00480170242 0x23403540178012 0xe6000872b0e3e 0x7541398a070721) (w 0x30c004801707d2 0xda425b8a9a80d7 0x270412388c10246 0xfa40ea82d908ae)) (q (w 0xcfa039c0170012 0xa244a080cf0a4e 0x1cc07040a78282 0x30c00b83e900d6) (w 0x5c1f480f880d7 0x26004823b00d6 0x5e3988a8b0e49 0x1d143a1833309c5)))) (q (q (q (w 0xc403b406b8ea6 0xd1403bc66100e7 0x1d3c39f845f015b 0x1cfa057c7530e8a) (w 0x1d4c3a2874f01da 0x1d24069871e8187 0x31639a800102be 0x50403bc1ed00ed)) (q (w 0x1b7464e40c98ea6 0x250406781a902ea 0x324068c1410512 0x241ff8435018a) (w 0x1dc3a940c58002 0x1dc026805a80ef 0x402dc0390282 0x10940f34077818a))) (q (q (w 0x1a140628077000e 0x8c400a842681ab 0x33441f085c702d2 0x13436e87b305a6) (w 0xd741ff8435085e 0xa244a081210622 0x13435040158282 0x400480c9002a)) (q (w 0x5606a8077018a 0xe4c1b3801b07ad 0x560ea801480ef 0x132c23e886f0075) (w 0x1d240af845704d2 0x57c39587390e3e 0xee00a80010012 0xe2454d84a70b59)))))) (q (q (q (q (q (w 0x57c265847d150a 0x314039827e818b 0x243a2875302be 0x342062c0150002) (w 0xec004843507fe 0x8d42ba403b818a 0x402d803a818b 0x5414b80150846)) (q (w 0x1c7c6128734802b 0xee00080150e72 0x1d4c061847900d5 0x4343405b8e8a) (w 0x16e402d818480d7 0x4004815f0906 0x31c40dd405b8076 0x1a72068c7bd0002))) (q (q (w 0x30940af80d10042 0x1ef2068c01500b6 0x309406881b9034a 0x16e02d801502ea) (w 0x1b743e980fd0511 0xffc21a805b01a3 0x16e01d81410012 0x5040f684250cc1)) (q (w 0x401d875300b6 0x1a7206ac0010d0e 0x30fc3d740838106 0xca4066867714c2) (w 0x1a741d58d2f084a 0x20c23e8c2502ea 0x16c00a815f184a 0xec0a080d101aa)))) (q (q (q (w 0xee00483ff086a 0xe841c082cb0635 0x20e003889e80b7 0xccc041805b0d0d) (w 0xaec2d3835d0e8a 0x1de212807680b7 0x5040f6866100b6 0xec000871f0ea6)) (q (w 0x20e0d48cac80b7 0x1ce2068c05b02ea 0xec02d80d103d6 0x250407480f88077) (w 0x1c7c02dc1410512 0x34601d80150002 0xea06ac1390d41 0x4639c80d10022))) (q (q (w 0x120c2b9826901a9 0x5400080090022 0x1caa008c0d10076 0x439c874900a6) (w 0x2e40b4405386ba 0x14c02d801481ab 0x560af803b0022 0xec0f383390d09)) (q (w 0x4600a8011000e 0x26540ba83390d41 0x5401d80d10352 0x22008c1d50022) (w 0x852008c01105b6 0x5d41ce86d50372 0x137c10f8452802b 0xe7400a87bd0372))))) (q (q (q (q (w 0x560ba815f08fa 0x2201dc1170795 0x1a12004c011097e 0x1272008c72308aa) (w 0x2b8447b83e3133a 0x14e14489410e8a 0x1f8c3c582ef0fad 0x17bc2dc87bb0fbe)) (q (w 0xd6423e405b83f6 0x292c24e4095812a 0x3460a082891282 0x1a4a06fc33d0fb9) (w 0x3441c483a1012a 0x57c02d80df07be 0x14b402981fb0b72 0x40048cad0282))) (q (q (w 0x13bc0e4877881c7 0x1eec3ef878b0fae 0x16540fd85ef0b72 0x12b2072c36f0576) (w 0x2e8c10e831d0c0e 0xbd41c483e303ae 0x186c24e849901a2 0x25040a080cf0572)) (q (w 0x192a074c4d30512 0x5cc08d867304a2 0x1f640d487890446 0x7ec074809707be) (w 0x10b4068409789a6 0x38c0728097111a 0x5040af800100a6 0x14e656852d0012)))) (q (q (q (w 0x250405784c10aad 0x7f410d40978512 0x13640b987b3068e 0x82427782910352) (w 0xbd406781fb0b72 0xa244a08499093a 0xae430d8a930282 0x2be0af80df07be)) (q (w 0x2be0578149066d 0x1f9c3c683b719a5 0x16e404a8a93015e 0xbd415c861b03f6) (w 0x37c1ef8499093a 0x504144894102be 0x2bc47081a8815f 0x23a02dc15f00b6))) (q (q (w 0x1eb405386750062 0x23e3dd86d10f16 0xa244a084c10ab1 0xcc418e8606814f) (w 0x2a4c260847d095a 0xbd405384ef044a 0x57c1ef849d0932 0xae430d81fb0b72)) (q (w 0xa244a08141019e 0xe2c10c40a789a6 0x89429385130436 0xa643c487ab0522) (w 0x7ec2dc80a70d9a 0xa244a08141019e 0xfec3ec40a7811e 0x33c15c861b0daa))))))) (q (q (q (q (q (q (w 0x2be14489410282 0x1ee43d285f50ef1 0x134c04780af014e 0x14b4029809700b6) (w 0xa244a0815f0002 0x14465681410012 0x16e17180538002 0x14b439280dd0c49)) (q (w 0x1cc439682b90c36 0x2402d87290e66 0x1d4c2848a14811f 0x127422882f50982) (w 0x23dc18a84bb0aae 0x1d2c3a7873f0e9a 0x33c360815f0d5e 0x25e14489410282))) (q (q (w 0x134434d839f1879 0x7ec2b9815f0002 0x1a6a053c0090ee2 0x34600483511a5e) (w 0x29c068889b08f9 0x57c3c587d70f5a 0x29e00482bb0b4e 0x284302804d0959)) (q (w 0xa244a083df019e 0x189435d404d8282 0x37c02680930d86 0x13615c861b02be) (w 0x5c4594841310e1 0x17d410081a9080a 0x129c260847d0ab2 0x1b040af83df0932)))) (q (q (q (w 0x2860a082891282 0xf5c48e83890599 0x1304339847d06c6 0x6a43c487ab02e6) (w 0x57c053804d0142 0x16c047852d012e 0x136000800900a6 0x1343ef8165015d)) (q (w 0x4841888001012e 0x14b4047805b0012 0x1c7c0a08556809b 0x78202dc0090002) (w 0x1c39180110356 0xa544c5401186ba 0x156411a83b9141e 0xa94296849f0282))) (q (q (w 0xaec2ca815f05c6 0x14c00482891282 0x136026835d000e 0x1cc438f80bb0211) (w 0x2409085310002 0x11bc5ef4053809a 0x1d3447b868f178e 0x23e0af874b0e9e)) (q (w 0x50406780c70fbd 0x134029808f1282 0xa2436082b90c36 0x400481210a62) (w 0x1f7c61287e309a6 0x186c0268053011e 0x14c414486c10572 0x25e00080090242))))) (q (q (q (q (w 0x2ec5e381bf16c5 0x109c665894c8143 0x19242a380b9089e 0xcf434c81170206) (w 0x36c1b680a10fb2 0x504067808f012e 0x17bc0af800100a6 0x484188853103f6)) (q (w 0x186c14489410d82 0x14e02680090572 0x14c4000808f0e3d 0x186c14486c10242) (w 0x23e02680090572 0x134004815f01ed 0x23c029835d03d6 0x4064871e809b))) (q (q (w 0x23e02684bf00a7 0x57c000874901a5 0x13425f8735011e 0x6a40ba80a4812f) (w 0x23c04b84bf0143 0xca418d4097809a 0xb4c1bc838907ae 0xb8c39287290482)) (q (w 0xd7439980390022 0x2415d85b10b4e 0x7640ba85ec8023 0x57c135814100c2) (w 0x4401884bf0282 0x25c047804d0002 0x23e049836c8023 0x1cd42b584bf0e91)))) (q (q (q (w 0x438f81fb0ae6 0x24e008804d02be 0x16e41d9802d17c1 0x43a2875303f6) (w 0x25c0618184812f 0x12fc000804d02be 0x327c3434097809a 0xe5401489c8814b)) (q (w 0x405280968053 0x1f7c08b84d0812f 0x14c408b8d2a814f 0x842c540af8242) (w 0x1a743f38a3f002a 0xffc0af80a7015e 0x327200ac1fb0ae6 0xa244a08141019e))) (q (q (w 0x30e0908531011e 0xcbc023851509f5 0x148432480b9089e 0x7ec2f781170206) (w 0x23c1448941019e 0x50406d81210a62 0x7d417588c4808f 0x5625f8014818f)) (q (w 0x28fa023cc25008d 0x1a743f3839f18e2 0x57c05380470eea 0x6ca064c1fb0ae6) (w 0x348c22a87af050a 0x11c3ba869d0052 0x5406484d30186 0x1341ff8001012e)))))) (q (q (q (q (q (w 0x2400882bb0b2a 0x15c17540158126 0xe8446280810606 0x12a410b831e808f) (w 0x291424280e7065e 0x1d0c1b9807b16be 0xccc0f68661008e 0xaec2d381fb0b72)) (q (w 0x1d1c35782891282 0x109c00f404d8282 0x231402780c6803f 0x1d4c00f87430742) (w 0x1d1200fc6870d5e 0x1a1c00f804d014a 0x1d340a080db01aa 0xc44000871f0e9e))) (q (q (w 0x1c00480110242 0x214200fc01506ba 0x484298801f011e 0x5400f81eb0022) (w 0x9e200ac23b0023 0x142c1a582950876 0x13620a8070803f 0x1d143a980ad0619)) (q (w 0x13e00087470e96 0x1b440c180710fc5 0x18bc02640578f8e 0x28fc08d864b0c8e) (w 0x440af86688103 0x1ed43ff8070811f 0x8c2038c1490d8e 0x28dc1c48239070a)))) (q (q (q (w 0x1e4415180950402 0x1c43ee87c1096a 0x13c04783130a5a 0x7ec2dc801102be) (w 0x13e00482bb0b2a 0xe9a038c011055d 0x330c109825f05f6 0x11f40dc855301f6)) (q (w 0x1ef43f38a6d00e2 0x13c36a87d90e9e 0x7ec30685b902be 0xb84215404f8002) (w 0x1d2c3a2875300aa 0x45c09640558e8e 0x4402a8c2500ae 0x13c00481210a62))) (q (q (w 0x1d43f340558002 0x13c02a874f0f7a 0x15603c804f8002 0x1d4c05d8415040d) (w 0x1b0409083110e96 0x21410940578512 0x4b4661833302ea 0x57c02b8117016a)) (q (w 0x14c40fd860d0022 0x415d85a70242 0x32b402a80db06ba 0x15e004804f00fa) (w 0x1f643a781c3178d 0x13c03e805500ae 0x465681210a62 0x13e00882db0012))))) (q (q (q (q (w 0x13a02ac1191a55 0x10dc13b404f802a 0xf24157809d041a 0xd9c39f8639052a) (w 0x1d2c20a873d0356 0x43a9874f05b6 0x9fc04f844480af 0xb6c3a580570cc2)) (q (w 0x1d343a7815f0ea6 0x7ec2f7804f0022 0xa2436082bb0b2a 0x5402bc0010012) (w 0x18401885d680e3 0x20e2030c0cb085e 0x1d61d583670102 0x272c3be8151092d))) (q (q (w 0xd4c03a81df001e 0x35c01885c30652 0x4416d83ab1a5e 0x57c004804f00e2) (w 0x20435040758002 0xb6c03a82350d3a 0x1f9a03ac01100e2 0x19f402640798136)) (q (w 0x1b434e86990d2a 0xb6c03a827f00f2 0x57c00880710002 0x1a1a026c015009e) (w 0x1d3402a863900de 0x32b4000873d0e9e 0x24008840d009a 0x142c2974055809e)))) (q (q (q (w 0x484298836718e2 0x1dd4612877c80eb 0x206037869c80f3 0x9fc23d839d0b16) (w 0x29c06d807900ea 0x4842b9853100aa 0x57c000840d03f6 0x1340278cad0022)) (q (w 0xaa026c0150012 0x20e202ac36700de 0xeac018824f038a 0x1a34247869880eb) (w 0x2f0c1ec407986ba 0x1a6c03c828510ba 0x17bc03080750d22 0x25fa042c2db03f6))) (q (q (w 0x1c4ef8ca70756 0x1e3456380a8811f 0x18404287df0f5e 0x15c2068055011e) (w 0xb6c296835d002a 0x1340048011009e 0x123c14a825680ab 0x1dc43b6875710fe)) (q (w 0x2c00780cb0eea 0x2416d852d00aa 0x1341ae804f0022 0xb6c58381a680ab) (w 0x1bc695869a80af 0x18608b81210a62 0x1dc416d8bc70b69 0x32b4008800b001e)))))))) (q (q (q (q (q (w 0x2402a81210a62 0x3e20680608017 0x348c6978a470489 0x1f8c34d80570756) (w 0xb0a02bc007129e 0x1861d58d23148e 0x184316801f0d19 0x1469189de803f)) (q (w 0x3c02b801f0356 0x22f42ca8011195a 0x14c40fd85ef0002 0x24026804f0242) (w 0x15403881170016 0x1dd40404005802a 0x3e638818e8017 0x3c160828d0015))) (q (q (w 0x420680050eea 0x13c65680110012 0xad4330400580aa 0xc442d3807304fe) (w 0x1d2c19981210576 0x14c15782db08fa 0x43a9815f0e8a 0x30041ad890e8017)) (q (w 0x3e39e846b060e 0x59c19d8287027d 0x169c007827f0cc2 0x1d2c09082bb0622) (w 0x14c15782db08fa 0x1d4c002815f0016 0xdcc3a1400b8002 0x19423e80470aa6)))) (q (q (q (w 0x21b406d815f0d0e 0x1c7c0a08753117a 0x4004874d0016 0x85c11f83228023) (w 0xde4254848505da 0x2d7c1b9807b148a 0x1a1c023874305a6 0x1c1ae833301aa)) (q (w 0x1d4c3a386af0022 0x22f42d885a701b6 0xa244a081210622 0x1d34005871f0282) (w 0x1982008c0010012 0x1c7c0a0801103da 0x17a008c0010ea6 0x1d34005871f02ae))) (q (q (w 0x43a280110012 0x1d4c0c4874a8023 0x3c33081210622 0x4002800b0022) (w 0x3c13f81a905b6 0x40af871f0022 0x44c0bf400b800a 0xfec3ee400f816e)) (q (w 0x2a008c7e30dba 0x59a00accad0142 0x44c00fc17f016e 0x240908a3f0622) (w 0x2c0ba80050162 0x24b4051867a809b 0x1f043ee87910402 0xb6c15d804d0b4e))))) (q (q (q (q (w 0x14b40af82af08fa 0x13e0008051002a 0x1a84028c9e71a5d 0x1343ee87910402) (w 0xabc23e82bb0b4e 0x13c00a82db0a5a 0x120400f404d82be 0xca410984a709f2)) (q (w 0x2c41d58d231a5e 0x1400481210622 0xa1457d83d8803f 0x1a44600869b00f2) (w 0x141e880090056 0xac0ba801e8057 0x13400a82db0a5a 0x14200fc00b009e))) (q (q (w 0x7c3ee87910402 0x14b415d85a70056 0x13c026835d05b6 0x235a00ac00b002a) (w 0x8c0fb401f8756 0x13ac2cd872b0c6e 0x28fc08981210622 0x2c0ba8005002a)) (q (w 0x48418881750092 0x8c0d2402b8016 0x19a2011c72b0c6e 0x692024c1a50666) (w 0x23e4279404d8666 0xabc23e804d0f76 0x484298800902be 0x54275802b0046)))) (q (q (w 0xac16d800b02ea 0x8c02486928047 0x2c0ba815f0056 0x57c63284f28047) (w 0x543f187390057 0x2401181210a62 0x151c21387b28093 0x3540d48995008e)) (q (w 0x1ce400581410996 0xc4400a86dd0fa6 0xb6c02480230242 0x8e01186a10092) (w 0x2ecc0468977002d 0x241ae81a90e56 0x2f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1581242),(1,105565398376512),(2,16107651127),(3,1761313),(4,15772106807),(5,136351924617271),(6,136905372663886),(7,8633913990588049768487),(8,7342846365512036732310152765276219),(9,45195780318025012126042923592916860945),(10,136351924543534),(11,59487618320237182090149218945765597217),(12,7084094707692833464345),(13,995381289220464673),(14,136354878382177),(15,132506251927697),(16,14429692049),(17,1117015865372893216),(18,91282754682830183748558895),(20,1013430320399605815),(21,747790745615228557737412976687),(23,990858444313993241),(24,1138734),(26,1117024664419754081),(27,1396172513092231215),(28,1008908575005065249),(29,13577312604388730609711),(30,11142198237931459846161),(31,1630424025011150890),(32,60149899551322165053750055607673864226),(34,35737886392352),(37,12214255662),(38,4464548962834684772384),(44,136901680382006),(45,916145150349553533322818748471),(46,3800479665538338209810),(51,126456119107681),(53,12483526720),(54,1013396235941847096),(58,61149518413208261709435265050445463585),(59,8670983131222544113697),(60,69520835389019917730316321),(62,128657893703713),(63,3221610538),(65,102262299361335),(68,9150670557277851238557),(69,1013396235941847095),(71,614090803336688152365532454945),(76,123160000807008),(85,5030634339837464990356828886818863),(87,508965586127511599),(88,16174653495),(89,281379259168764688727761158350187971651622078400372790),(94,69519949652544013130391591),(95,1396172513025081391),(96,74962293209700666021568558),(98,1008911880116617249),(102,15101288605),(103,203417369485362),(112,1085496717980942542),(117,8634085135073625374767),(119,136349240926328),(124,1085496717980680239),(130,166029477404714),(131,166029477404710),(133,11879669806),(134,119309226369078),(136,96768433111086),(144,432),(146,53332220182560),(154,1085494517749325969),(158,62476170260689030679343862227705405516),(163,1008911879848075288),(165,132503030603822),(166,136351723896952),(169,1008911879445528609),(170,596758131666392900008989294736),(171,481941788937347119),(174,8855446074959027961910),(176,121506236358689),(180,170427993702438),(183,16107331696),(190,62129386946608),(196,11437526317883374034969),(208,747786511497275894337924096024),(212,63225878478903),(213,123708951249049),(214,6711361570),(227,71032915284523648157630511),(233,123709488119953),(234,1925315),(238,1085491219684409501),(245,517949695235383329),(247,30226724577600827246051362),(252,1085496717511090370),(253,413),(255,4464404825654161514513),(257,7084387473003888517145),(264,503677388429974213412066381604505143140386),(272,127243907144467899847548983),(282,1187886),(283,14362820694),(285,2039922),(286,7342529416892083051268122754900002),(294,14698537099),(295,126454105981030),(298,1499250),(299,9798270992),(301,53331616178208),(305,15200626076826045120544),(307,129208120270962),(312,1085491220020101314),(317,596758127570643688116129030176),(318,183623744045126),(324,420),(333,544997683828957216),(339,6937126358406921716268001166893135),(340,74962256262186367517638710),(347,123709555228817),(348,416),(349,428),(350,424),(354,9150593984536695742522),(358,481935743771099215),(365,1892466),(369,1843419),(371,120960977100914),(376,3689767698990916796488),(387,132506252411074),(388,120960843423901),(391,103371644007129452095668311),(392,3547447),(396,1540279456911474758),(400,74962293205220706564857903),(402,8670987648569691291695),(406,8855085709464812511264),(412,1085491218274820249),(416,11142698190821445197862),(420,4243215057748501389391),(422,463925740354986002),(427,8892371098751817236656),(430,704545),(434,36574175444396339576037408),(435,123708078497937),(455,1693419987324829752),(459,70730241049213777210482803),(461,1085491219952844953),(462,508942495779250208),(473,1040433776624935001),(475,12987052816778052313120),(483,1013412174632255504),(488,16175079643),(496,194620672491619),(500,15436898419),(513,9150620994039630798912),(517,544988887132012576),(519,544988887400448032),(525,8458061945092924924586870977290274),(526,1085493969133813784),(527,7464226349789387355821756234801186),(528,26391433527334),(529,132506923573442),(531,1824007880823816198),(549,508963937799495697),(575,36573585072016539659739153),(577,3383355),(581,58830449360938),(585,846825948758500339643409162319),(586,481941791085092943),(593,986341650614378528),(594,508963388580814865),(601,8634112174271494750287),(623,544988887064903712),(624,1020135437826175645975857856537),(625,63228026224727),(629,292764765259038737),(635,12282110016),(641,9150512885652033036366),(642,450406147326279714),(645,1360122824748253201),(651,103372308143979643743690822),(652,767597784620625276638343913519),(653,9150575971789333659800),(654,11142297346260991336466),(659,27448344610),(662,1695790),(664,3547439),(670,1085491219214647472),(673,111830066050899828258783266),(674,8523233498111467552800),(675,27112800290),(681,12987052816778924843040),(687,8633913996085943459883),(713,3481935),(714,3514703),(723,3514711),(730,126453636218982),(733,12214255649),(753,3481963),(758,136349240868984),(763,83572682735640),(773,128652659474538),(780,1859767),(781,3416427),(786,109412029908202684592807978),(812,8264798946438139879449),(823,12323388911620708761679),(828,15101296721),(847,132506252238926),(864,3449191),(875,102266863435834),(877,15100985398),(882,120410080722998),(890,8855121781696299016225),(1014,13429720619805338624043),(1018,614091105900292572028834799814),(1023,9150621011627119288416),(1071,132506252411087),(1078,3514721),(1087,119856566452314),(1088,105562915291200),(1089,123155101335648),(1093,132506252337346),(1094,8634112177563386011744),(1118,28724166703),(1127,100065357152310),(1131,132506252443793),(1133,9150593984536427307062),(1135,864776900563828769),(1146,105562914799680),(1147,8634112159971199967296),(1157,1008911879848984609),(1164,126458401571015),(1171,113259496685646),(1176,3481969),(1184,3449203),(1194,1794243),(1212,102259816349712),(1215,15101296841),(1248,132506923581610),(1250,123153356161078),(1256,8264686333357711630390),(1263,702645114417717281),(1311,544971292731113504),(1319,8264789916149141086255),(1329,9150422813657874776121),(1342,100953939941889617062133814),(1356,109411734719758510718410799),(1414,7932919673354252394550),(1457,11437499272096421175334),(1461,16175030477),(1463,14698496157),(1483,1589435),(1492,1008911880117485601),(1497,8634112156672665083962),(1498,8634112154473641828406),(1507,91277847448039477437923375),(1525,9150269687976908496983),(1528,1117015863091470423),(1529,1117015867252736089),(1532,824234606231822393),(1540,8855364996965891448886),(1563,103371644061172647422779471),(1567,12618117945200271351833),(1574,12282052632),(1592,1080969473349263407),(1622,1523770),(1651,9150639005135377129515),(1681,15101198493),(1685,1360145915297792047),(1687,15101264029),(1688,8486466127797655748697),(1694,131951194415216)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577967 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0xc440ba80370e61 0x70c69540378242 0x2c01b81210a62 0x54004802300fa) (w 0x70c5e38698806f 0xb1411082da808f 0xa241ae80070016 0xb6a024c023006e)) (q (w 0xdc024804f8352 0xaa01bc00b02ea 0xae39c81210a62 0x1ce401581eb05b5) (w 0x24011807d006e 0xf1a011c0150016 0x8c00a87310312 0x1a6c0ab86988057))) (q (q (w 0x5d4275802b00da 0x2401181210622 0x235a01bc00b002a 0x126391863706ae) (w 0x109c348801f0c85 0x24405c85470052 0xc440a08b63019e 0xb6c14489410242)) (q (w 0x13ac08980370092 0x140118015147e 0x9c200fc00b02ea 0x1a841d58d2f0612) (w 0x7c3be80050046 0xce401e8078803f 0x1464394888b0176 0x1c8c39987310056)))) (q (q (q (w 0x14c400f83d1002a 0x2401181210622 0x11c34d4029800a 0x7c00a80290116) (w 0x8c09085310016 0x80c32f40158012 0x41d5833911ae 0x52014c6850e46)) (q (w 0x8c00f8029009e 0x2e0058175000a 0xeac19c897f0a35 0x2c3be86a1060e) (w 0x14011801f000e 0x33c26985428017 0x2400088f70d5e 0x2c14489410282))) (q (q (w 0x3c0224015995a 0xc44058800916c6 0x19ba007c0050242 0x14b43c584c10526) (w 0x1eec3eb82350c9a 0xaec2ca800902be 0x106c15c401f8016 0xa244a08141019e)) (q (w 0x19cc018824e8047 0x2c269846b0046 0x3e0078173000a 0x8e007809102d1) (w 0xc440a08015003e 0x2c11d8cad0242 0x10200ac00b097e 0x1d2c47b80db0176))))) (q (q (q (q (w 0xae430d86af0e9a 0x48418880be803f 0x6fc695402b8282 0x7c041802b0fae) (w 0x48429880090002 0x2c11d8015195a 0x150a00ac00b097e 0x250406786af11ee)) (q (w 0xce434d401f8512 0x1401181730cea 0x7c0908311002a 0x134c65681410106) (w 0x8e00080090016 0x8c35a800f0ee1 0x134c6568141003e 0x3e00080090016))) (q (q (w 0x5cc007802b0839 0x32b40a08083003e 0x134c00280090002 0x2c11d80150016) (w 0x5a007c00b097e 0xe45d987310422 0x4355872d0e3e 0x24269800508d6)) (q (w 0x2c14489410d82 0x5e0d48015801e 0x50400b81c1003d 0x2c2698001002a) (w 0xa2004c00f0012 0x3c00280090352 0xa244a0805b0382 0x1400483d1000e)))) (q (q (q (w 0x12fc005823b001e 0x52c29e40058016 0x1e43484009857e 0x3e002804a8017) (w 0x130c0074015899a 0x7e00286da802f 0x107a006c10d0019 0x1c541ce81fb0bde)) (q (w 0x1c442dd87190e3a 0x400287030d4e 0xd32011c4350a5a 0x23d41a080298086) (w 0x1d1c3a7874b005a 0x48429882730002 0xa42f6402b8a5a 0x41c5fc87d30fba))) (q (q (w 0xb40198c71065a 0x409085310056 0x17b2014c52d0046 0x1a4626887f187e) (w 0x169c1ae83e9064a 0xcc011852d0576 0x8e01182550052 0x1c0438c80af0e2d)) (q (w 0x14b400080050e06 0xb401240298046 0xcc034860a804b 0xcc01286d68057) (w 0xa409085310056 0x8e000852d0046 0x233c08a80430a39 0x14c401680330c6a)))))) (q (q (q (q (q (w 0x1c4400087030242 0x9629680050e2a 0x1d14011873d1115 0xa601280010806) (w 0x3e2015c3e90641 0x13842fb40378c32 0x77403482370073 0x1a7c445403d8672)) (q (w 0x8c01b852c8083 0x6ac5314037804a 0x19c395897909d6 0xa413987230e72) (w 0x3aa021c0250a5a 0x13ac3164047949e 0x142c329404982f2 0xd4c48c404b99ce))) (q (q (w 0x6841cd885f0fea 0x1a7c025803d0092 0xb40198047055a 0x4842988043003a) (w 0x94011827303f6 0x9629680370052 0x220a014c0670299 0xcc014804100d2)) (q (w 0x942dd802304e6 0x9843f64023800a 0x126426b803b02fa 0x6742e485eb07c2) (w 0x14c44a081050a4e 0x7ec09082890bde 0x1fa012c117073a 0x943814029822e)))) (q (q (q (w 0x1c4435387010002 0x97c0f74025800a 0x1c3414d83650a8a 0x10d41ff8025038e) (w 0x1c4435380010e06 0x1c74387852d000a 0x9601180050e32 0x94016c4cd0045)) (q (w 0x1438381f8804b 0xcc13d870c8067 0x8c1d984cb046e 0x3e2019c0050e3a) (w 0x8c296803304ce 0xb401280050e1e 0x1c3401f8382804b 0x8dc1c4861b09c6))) (q (q (w 0xecc26585450572 0xb6002871d0046 0xce12682e7119d 0xe2c27e84a70279) (w 0x183412f80330e1a 0x15140fd81250712 0x438183ff0052 0x1438e83b30e22)) (q (w 0x1c5c011802d0a5a 0x14b4002870f0abe 0x7c01184cd004a 0x16ea012c023099a) (w 0x140118025099a 0x8ec139800c8047 0x162006c0050046 0x8a012c023000a))))) (q (q (q (q (w 0x1ec02e40298986 0x1c543868117033e 0x438187110e32 0x14b41928025000a) (w 0x1c32016c02907d2 0x1a0c05e823916de 0x1c5c08b84210916 0x1c0c38c8bb50abe)) (q (w 0x130c29680050002 0x96012802d0046 0x96012823b0045 0x3401284bf0045) (w 0xbdc178400d8052 0xaa4586815c8047 0x9600680050e3a 0x94014c4cd0069))) (q (q (w 0x133c3874025802e 0x5e41c7402d800a 0x1ffc0318bf10cda 0x1438784cd0f82) (w 0x7ec30680010e8a 0x943de802d046e 0x14261870e805b 0x1a0a012c025005a)) (q (w 0x130438e402d8042 0x340128c0906ca 0x1438c80010e06 0xcc413185048067) (w 0x8dc0ae81fb0656 0x1c4438c81170066 0x1400087030d4e 0x1a32019c00d004a)))) (q (q (q (w 0xd40194037801a 0xcc2618033099a 0x27144e8839c8067 0x9401987450f7a) (w 0x7c012c0050002 0x1d2c25286388067 0x8dc00680010e7e 0xf617180248077)) (q (w 0xc3a01fc4cf0065 0x30da020c7810a06 0x10410084931a62 0xfc11b80630a2e) (w 0x3401e82bb0b4e 0x130c00f403d8066 0xca012c03d004a 0x18e2012c02504aa))) (q (q (w 0x1d4c20a80030896 0x43a7873f0e96 0x13340124003801a 0x18c48540258066) (w 0x942dd80010067 0x640a3403d800a 0x1ee411a820100c6 0xf401a87830f82)) (q (w 0x142dd835d0002 0x10200cc025001a 0xadc1718329186e 0xc2dd403586ba) (w 0xd2001c025000a 0x3415d85a706ce 0x18c2dd4035804a 0xfe0028025007b))))))) (q (q (q (q (q (q (w 0x16ec12a80350031 0x23a01ac025000a 0x1c006803b00ee 0x95401280350032) (w 0x10e01280050b76 0x1a6c005801b0cf1 0x24c4171808f00ea 0x1c006803b057a)) (q (w 0x18c4ef400b804a 0x10c00582548037 0x6401280050b76 0x9542dd400b806a) (w 0x16ec031808e8077 0xc012800d000a 0xe00c80350016 0x2e00080631751))) (q (q (w 0x942dd84cd0005 0x5bc69e4003800a 0x6403186f48033 0x942dd80010e9e) (w 0x16ea001c003000a 0xc01280050986 0x6601487628007 0x1c01f836b1a5d)) (q (w 0xc00c81e903ca 0x1a2c01280050b76 0x142dd84c30006 0x42c0aa4003804a) (w 0xc00680e11382 0x96031800e8033 0x6611a83e90031 0x2fcc25183970d25)))) (q (q (q (w 0xc2678b6b046e 0x64012800d001e 0x44422780c08053 0x11406c843d0226) (w 0x1eec0bc86250482 0x1ee4446866d0f4a 0x743a287830f82 0xc00080250052)) (q (w 0x3415e85e3001e 0x1b9438640198032 0x157c22186250472 0x178c1908bb50e2e) (w 0x143848715057a 0x9600683e90006 0x641f480f90005 0x1ce43e980108053))) (q (q (w 0x178c001846b00ce 0x8e404c4011857a 0x22343dd80db0886 0xd615e85e30e56) (w 0x18b2009c0130815 0x14c434d80db0a16 0x12c3a9403f8242 0x4401a40438002)) (q (w 0x4600c80250052 0x1eea00ec01d0049 0x1e94015888d1532 0x178c001872b0f06) (w 0x7600e800d057a 0x9633381ff0c7d 0x4600c80110039 0x4d40594015802a))))) (q (q (q (q (w 0x154c02682850712 0xffc11b88db09be 0x22f4436860d0022 0x1c0c38780150906) (w 0x1438e87010002 0x1334002802d0006 0xedc01140198022 0x16e412d840b081e)) (q (w 0x1c7431a84830526 0x1c04388870f0e12 0xdbc266800d000a 0x138a00cc0110032) (w 0x76002823711b6 0x18d414980ab14f9 0x164c341801d0042 0x1c3c384870d057a))) (q (q (w 0x4400680050002 0x133400c80150006 0xf4400140118022 0xf6c27b810c802b) (w 0x660028003057e 0x9c11b80390bd9 0xafc19c81dd00d2 0xb4c166401d8006)) (q (w 0x74c21182370d36 0x1a4400188d70712 0x640fd801d006e 0xafc1ed810d002a) (w 0x5600880050006 0x4400080cd0d0d 0x8dc01786548033 0x33400c8395099e)))) (q (q (q (w 0x44001839b003e 0x4406686a08033 0x2fac1a440198032 0x8dc43f89270b6a) (w 0xce40ee80690062 0x640088003001a 0x8e19d8348803b 0xdc34c86550d22)) (q (w 0x7403184cf046e 0x133400c8011003e 0x1a82014c011003e 0xa4008801f003a) (w 0x76008801f099a 0x1d0c3a580230cc1 0x8e00680010e7e 0x22469182850965))) (q (q (w 0x3419c8023004a 0x133c11b80150006 0x6400e8011003e 0x1cc424a87328047) (w 0xfc00687250e52 0x8dc011806b01f2 0x5400183e9099e 0x64008801f003a)) (q (w 0x1d0c61f86608033 0x7c26680188047 0x22402140198022 0x4400181210a62) (w 0x1a8400e8019002a 0x21c2fb40118032 0x54c44082570672 0xc00080690062)))))) (q (q (q (q (w 0x1ac00ac0050b76 0x406240198022 0x2400d401d802a 0xc00a8019003a) (w 0x2600280110b76 0x13dc00080cd0065 0xca00ac0050b76 0x400285bb09ee)) (q (w 0x6419c80228033 0x1d4c45e85a7002a 0x241ae80030002 0x9c32c40158022) (w 0x4031890b028e 0x1400885bb00d2 0x8046984019802a 0x169c0208517186e))) (q (q (w 0x1c1ae8001117a 0x3340018339001a 0x133400480110032 0x1e00280110b76) (w 0x19ec04380ef0ca5 0x5400c8339000e 0x442dd800300d2 0x2c2dd4007800a)) (q (w 0x260038011000a 0x2e002803d0021 0x237c001816111ad 0x1c00880010016) (w 0x2600b80078012 0x3e45da823d0e2d 0x11ac1f482bd0bc6 0x1c44353870109a6)))) (q (q (q (w 0x240028003000e 0x1c2618007097e 0xa9c2d388bc8007 0x1400687090002) (w 0x11fc00940078006 0x454149850b020e 0x14e438e87110c6a 0x26090853103f6)) (q (w 0x154c18c837104f9 0x8411b88db0402 0x16e42c985a70012 0x1c340fd82bd0576) (w 0x3438480010e06 0x1c002870f0e3a 0x1438e870f001e 0x1c5436d80050d06))) (q (q (w 0xc12a4001800a 0xc16d40018002 0xc002803b0002 0x4001823a8003) (w 0x2001c9550003 0x12543b8400783aa 0x1db4001875f000e 0x133c11b800d0eae)) (q (w 0x133400280010e0e 0x600280010e0e 0x2e5c00040038336 0xe00181ac8003) (w 0x2002c6b50001 0x1400140018ece 0x2 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h6 h13 h20 h22 h26 h30 h55 h59 h61 h62 h79 h80 h95 h123 h125 h126 h128
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u13 (R u6 (R u1 Z199 1) 6) 13)
  have u70 := (R u6 Z247 6)
  have u77 := (R u13 Z618 13)
  have u14 := (R u30 (R u13 (R u6 Z679 6) 13) 30)
  have u18 := Z883
  have u82 := Z884
  have u94 := (R u30 Z1500 30)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u75 := (R (R (R (R u79 (R Z773 u77 77) 79) u80 80) u95 95) u111 111)
  have u71 := (R (R (R (R u79 (R Z774 u77 77) 79) u80 80) u95 95) u111 111)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u7 := (R u71 Z300 71)
  have u11 := (R u75 Z512 75)
  have good : Claims4 f s2577967 := ⟨⟨⟨⟨⟨(R u1 Z11 1),Z1763,Z2604,Z3841⟩,⟨(R (R (R Z720 u77 77) u80 80) u94 94),(R u71 Z1997 71),Z2901,(R Z3943 u14 14)⟩,⟨Z1129,(R u98 Z2151 98),(R u126 (R (R Z3228 u94 94) u125 125) 126),Z4034⟩,⟨Z1426,(R (R (R Z2325 u77 77) u111 111) u125 125),Z3633,Z4104⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R u34 Z1812 34),(R Z2673 u20 20),Z3882⟩,⟨(R (R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22) u26 26),Z2031,(R u123 Z2941 123),(R Z3959 u14 14)⟩,⟨Z1213,(R (R Z2196 u11 11) u59 59),Z3323,Z4051⟩,⟨(R (R (R Z1494 u77 77) u94 94) u95 95),(R u126 Z2365 126),Z3718,Z4121⟩⟩,⟨⟨(R u71 Z389 71),Z1866,(R (R Z2724 u55 55) u61 61),Z3907⟩,⟨Z948,Z2059,(R u127 (R u123 Z3050 123) 127),Z3996⟩,⟨Z1248,Z2240,Z3489,Z4068⟩,⟨(R u30 Z1618 30),Z2446,Z3763,Z4139⟩⟩,⟨⟨(R u79 (R u75 Z539 75) 79),(R u34 Z1917 34),(R u126 Z2793 126),Z3925⟩,⟨Z1051,Z2097,(R Z3094 u59 59),Z4017⟩,⟨Z1343,Z2267,Z3575,Z4085⟩,⟨(R u98 (R u65 Z1695 65) 98),Z2511,Z3805,Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1768,(R (R Z2619 u55 55) u59 59),Z3849⟩,⟨Z795,Z2014,(R (R Z2909 u119 119) u128 128),(R Z3947 u14 14)⟩,⟨(R (R Z1155 u7 7) u55 55),(R u98 Z2158 98),(R u63 Z3246 63),Z4038⟩,⟨Z1433,Z2329,Z3644,Z4108⟩⟩,⟨⟨(R u71 Z330 71),(R u98 Z1826 98),Z2690,Z3886⟩,⟨(R u82 Z906 82),Z2042,Z2968,Z3984⟩,⟨Z1218,Z2223,Z3331,Z4055⟩,⟨(R (R (R Z1498 u77 77) u94 94) u125 125),Z2370,Z3724,Z4126⟩⟩,⟨⟨(R u1 Z426 1),Z1886,(R (R Z2748 u119 119) u125 125),Z3911⟩,⟨(R Z967 u67 67),Z2063,(R u127 (R u123 Z3057 123) 127),Z4000⟩,⟨Z1267,Z2250,Z3496,Z4072⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),Z2457,Z3774,Z4144⟩⟩,⟨⟨(R u79 (R u75 Z550 75) 79),(R u98 Z1937 98),Z2802,Z3929⟩,⟨Z1063,Z2112,(R u123 Z3101 123),Z4021⟩,⟨(R (R Z1367 u11 11) u59 59),Z2272,Z3585,Z4090⟩,⟨(R u98 Z1732 98),Z2537,Z3813,Z4165⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R Z1794 u67 67),(R Z2643 u119 119),Z3861⟩,⟨(R u18 (R u1 Z833 1) 18),Z2019,Z2920,(R Z3951 u14 14)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2166,(R u63 Z3271 63),Z4042⟩,⟨Z1439,Z2356,Z3683,Z4112⟩⟩,⟨⟨(R u79 (R u71 Z340 71) 79),(R u98 Z1837 98),Z2697,Z3899⟩,⟨(R u82 Z912 82),Z2047,(R u126 Z2997 126),Z3988⟩,⟨Z1225,Z2228,Z3339,Z4059⟩,⟨(R u63 Z1557 63),Z2377,Z3739,Z4130⟩⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z1898,Z2756,Z3915⟩,⟨(R u82 Z1007 82),Z2070,(R u123 Z3068 123),Z4007⟩,⟨Z1282,Z2255,Z3538,Z4076⟩,⟨Z1659,Z2461,Z3789,Z4148⟩⟩,⟨⟨Z565,(R Z1955 u70 70),Z2873,Z3933⟩,⟨Z1070,Z2117,Z3112,Z4025⟩,⟨Z1394,Z2281,Z3613,Z4094⟩,⟨(R u98 Z1739 98),(R u34 (R u18 Z2557 18) 34),Z3829,(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u20 20),(R u34 Z1801 34),Z2655,Z3868⟩,⟨(R u82 (R u65 Z859 65) 82),Z2027,(R (R Z2934 u59 59) u61 61),(R Z3955 u14 14)⟩,⟨Z1192,(R Z2191 u59 59),Z3317,Z4046⟩,⟨Z1444,(R u126 Z2361 126),Z3690,Z4117⟩⟩,⟨⟨(R u71 (R Z349 u67 67) 71),Z1852,Z2707,Z3903⟩,⟨Z934,Z2054,(R u126 Z3010 126),Z3992⟩,⟨Z1229,Z2232,Z3392,Z4063⟩,⟨(R u63 Z1568 63),(R u63 Z2394 63),Z3758,Z4135⟩⟩,⟨⟨Z491,(R u34 Z1906 34),Z2782,Z3921⟩,⟨Z1023,Z2086,Z3087,Z4011⟩,⟨(R u82 Z1328 82),Z2261,Z3543,Z4081⟩,⟨(R u34 (R u1 Z1669 1) 34),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3799,Z4154⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z1982 u7 7) u55 55),(R Z2883 u55 55),Z3937⟩,⟨(R u82 Z1103 82),(R u34 Z2131 34),(R (R u126 (R Z3224 u125 125) 126) u128 128),Z4029⟩,⟨Z1413,(R Z2297 u61 61),Z3618,Z4098⟩,⟨Z1746,(R u98 (R u82 Z2583 82) 98),Z3835,Z1746⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1764,Z2610,Z3842⟩,⟨(R (R (R (R Z721 u70 70) u77 77) u80 80) u94 94),(R (R Z2005 u111 111) u119 119),Z2904,(R Z3944 u14 14)⟩,⟨(R Z1151 u55 55),(R u98 Z2152 98),(R (R u126 (R Z3229 u94 94) 126) u128 128),Z4035⟩,⟨Z1427,(R (R (R Z2326 u77 77) u111 111) u125 125),Z3635,Z4105⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R u34 Z1813 34),Z2678,Z3883⟩,⟨(R u82 Z901 82),Z2037,(R u123 Z2942 123),Z3981⟩,⟨Z1215,(R u75 Z2200 75),Z3325,Z4052⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),(R u126 Z2367 126),Z3719,Z4122⟩⟩,⟨⟨Z406,(R Z1877 u5 5),(R (R Z2726 u55 55) u61 61),Z3908⟩,⟨Z950,Z2060,(R u127 (R u123 Z3051 123) 127),Z3997⟩,⟨Z1251,Z2241,Z3491,Z4069⟩,⟨(R u30 Z1620 30),Z2448,Z3764,Z4141⟩⟩,⟨⟨(R u79 (R u75 Z544 75) 79),(R u34 Z1922 34),(R u126 Z2794 126),Z3926⟩,⟨Z1053,Z2102,(R Z3096 u59 59),Z4018⟩,⟨(R Z1363 u59 59),Z2268,Z3577,Z4086⟩,⟨(R u34 (R Z1729 u2 2) 34),Z2512,Z3806,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1777,(R (R Z2620 u55 55) u59 59),Z3854⟩,⟨Z796,Z2015,(R (R Z2910 u119 119) u128 128),(R Z3948 u14 14)⟩,⟨(R u71 Z1158 71),(R u98 Z2160 98),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4039⟩,⟨Z1436,Z2330,Z3661,Z4109⟩⟩,⟨⟨(R u79 (R u71 Z334 71) 79),(R u98 Z1827 98),Z2691,Z3895⟩,⟨(R u82 Z907 82),Z2043,(R (R Z2990 u26 26) u62 62),Z3985⟩,⟨Z1222,Z2224,Z3333,Z4056⟩,⟨(R (R (R Z1499 u77 77) u95 95) u125 125),(R u126 Z2371 126),Z3726,Z4127⟩⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z1892,(R (R Z2750 u119 119) u125 125),Z3912⟩,⟨(R u82 Z997 82),Z2064,(R u127 (R u123 Z3061 123) 127),Z4003⟩,⟨Z1273,Z2252,Z3500,Z4073⟩,⟨(R (R (R (R Z1655 u80 80) u94 94) u95 95) u128 128),Z2458,Z3784,Z4145⟩⟩,⟨⟨(R u79 (R u75 Z551 75) 79),(R u98 Z1942 98),Z2859,Z3930⟩,⟨Z1064,Z2114,(R u123 Z3105 123),Z4022⟩,⟨(R u75 Z1370 75),Z2273,Z3601,Z4091⟩,⟨(R u98 Z1735 98),Z2538,Z3817,(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z1796 u67 67),Z2647,Z3862⟩,⟨(R u18 (R u1 Z836 1) 18),Z2020,Z2922,(R Z3952 u14 14)⟩,⟨Z1182,Z2170,(R u63 Z3272 63),Z4043⟩,⟨Z1440,Z2357,Z3684,Z4114⟩⟩,⟨⟨(R u79 (R u71 Z341 71) 79),(R u98 Z1838 98),Z2699,Z3900⟩,⟨(R u82 Z914 82),Z2051,(R u126 Z2998 126),Z3989⟩,⟨Z1226,Z2229,Z3341,Z4060⟩,⟨(R u63 Z1560 63),(R u63 Z2385 63),Z3745,Z4131⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z1900,(R (R Z2778 u22 22) u62 62),Z3916⟩,⟨(R u82 Z1008 82),Z2076,Z3071,Z4008⟩,⟨Z1285,Z2256,Z3539,Z4077⟩,⟨(R u34 (R u1 Z1663 1) 34),Z2472,Z3791,Z4149⟩⟩,⟨⟨Z584,Z1958,Z2878,Z3934⟩,⟨Z1072,(R u34 Z2122 34),Z3113,Z4026⟩,⟨Z1400,(R u13 Z2283 13),Z3614,Z4095⟩,⟨(R u98 Z1740 98),(R u34 (R u18 Z2560 18) 34),Z3830,(R u98 Z1740 98)⟩⟩⟩,⟨⟨⟨Z187,(R u34 Z1802 34),Z2664,Z3875⟩,⟨(R u82 (R u65 Z862 65) 82),Z2028,(R (R Z2935 u59 59) u61 61),(R Z3956 u14 14)⟩,⟨Z1202,(R (R Z2193 u11 11) u59 59),Z3318,Z4047⟩,⟨Z1447,Z2362,Z3697,Z4118⟩⟩,⟨⟨Z372,Z1854,Z2710,Z3904⟩,⟨Z935,Z2055,Z3015,Z3993⟩,⟨Z1231,Z2233,Z3432,Z4065⟩,⟨(R u63 Z1571 63),(R u63 Z2396 63),Z3760,Z4136⟩⟩,⟨⟨Z498,(R u34 Z1910 34),Z2783,Z3922⟩,⟨Z1038,Z2089,Z3091,Z4012⟩,⟨(R u82 Z1329 82),Z2262,Z3555,Z4082⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3800,Z4155⟩⟩,⟨⟨(R u13 Z637 13),(R (R Z1983 u7 7) u55 55),(R Z2884 u55 55),Z3938⟩,⟨(R u82 Z1109 82),(R u34 Z2134 34),(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128),Z4030⟩,⟨(R (R Z1418 u20 20) u26 26),Z2307,Z3619,Z4099⟩,⟨Z1751,(R u98 (R u82 Z2586 82) 98),Z3837,Z1751⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z1765,(R (R Z2615 u55 55) u59 59),Z3847⟩,⟨(R (R (R Z723 u70 70) u80 80) u94 94),Z2011,(R (R Z2906 u119 119) u128 128),(R Z3945 u14 14)⟩,⟨(R (R Z1153 u7 7) u55 55),(R u98 Z2154 98),(R u63 Z3235 63),Z4036⟩,⟨Z1428,(R (R Z2327 u77 77) u125 125),Z3639,Z4106⟩⟩,⟨⟨(R u65 Z239 65),(R u34 Z1814 34),Z2679,Z3884⟩,⟨(R u82 Z902 82),Z2039,(R Z2963 u125 125),Z3982⟩,⟨Z1216,(R u123 Z2204 123),Z3327,Z4053⟩,⟨(R (R (R (R Z1496 u77 77) u94 94) u95 95) u125 125),Z2368,Z3721,Z4124⟩⟩,⟨⟨(R u13 (R u1 Z423 1) 13),Z1880,Z2732,Z3909⟩,⟨Z961,Z2061,(R u127 (R u123 Z3055 123) 127),Z3998⟩,⟨(R Z1256 u26 26),Z2242,Z3493,Z4070⟩,⟨Z1623,Z2453,Z3765,Z4142⟩⟩,⟨⟨(R u79 (R u75 Z545 75) 79),(R u98 Z1932 98),Z2795,Z3927⟩,⟨Z1057,Z2103,(R u123 Z3099 123),Z4019⟩,⟨(R (R Z1364 u11 11) u59 59),Z2269,Z3578,Z4087⟩,⟨(R u98 Z1730 98),Z2513,Z3808,Z4162⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1778,(R u123 Z2622 123),Z3858⟩,⟨Z797,Z2016,(R Z2911 u128 128),(R Z3949 u14 14)⟩,⟨(R u71 Z1161 71),(R u98 Z2161 98),(R u63 Z3269 63),Z4040⟩,⟨Z1437,Z2331,Z3680,Z4110⟩⟩,⟨⟨(R u79 (R u71 Z335 71) 79),(R u98 Z1828 98),Z2692,(R Z3896 u14 14)⟩,⟨(R u82 Z909 82),Z2045,(R (R Z2991 u26 26) u62 62),Z3986⟩,⟨Z1223,Z2226,Z3335,Z4057⟩,⟨(R (R u30 (R (R (R Z1525 u14 14) u22 22) u26 26) 30) u62 62),(R u126 Z2374 126),Z3733,Z4128⟩⟩,⟨⟨(R u65 Z440 65),Z1893,(R (R Z2752 u119 119) u125 125),Z3913⟩,⟨(R u82 Z998 82),Z2065,(R u127 (R u123 Z3062 123) 127),Z4005⟩,⟨Z1274,Z2253,Z3517,Z4074⟩,⟨(R (R (R (R Z1656 u80 80) u94 94) u95 95) u128 128),Z2459,Z3786,Z4146⟩⟩,⟨⟨(R u79 (R u75 Z557 75) 79),(R u98 Z1943 98),Z2870,Z3931⟩,⟨Z1065,Z2115,(R u123 Z3107 123),Z4023⟩,⟨(R u123 (R u75 Z1377 75) 123),Z2274,Z3602,Z4092⟩,⟨(R u98 Z1736 98),Z2539,Z3823,(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1799,Z2652,Z3864⟩,⟨(R u18 (R u1 Z838 1) 18),Z2021,Z2932,(R Z3953 u14 14)⟩,⟨Z1190,Z2171,(R u63 Z3273 63),Z4044⟩,⟨Z1442,(R u126 Z2358 126),Z3686,Z4115⟩⟩,⟨⟨(R u71 Z342 71),(R u98 Z1839 98),Z2700,Z3901⟩,⟨(R u82 (R Z916 u66 66) 82),Z2052,(R u126 Z3003 126),Z3990⟩,⟨Z1227,Z2230,Z3349,Z4061⟩,⟨(R u63 Z1562 63),(R u63 Z2388 63),Z3747,Z4133⟩⟩,⟨⟨(R u65 Z452 65),Z1901,(R (R Z2779 u22 22) u62 62),(R Z3918 u14 14)⟩,⟨(R u82 Z1009 82),Z2077,Z3085,Z4009⟩,⟨(R u82 Z1316 82),Z2257,Z3540,Z4079⟩,⟨(R u34 (R u1 Z1666 1) 34),(R (R Z2482 u111 111) u128 128),Z3794,Z4150⟩⟩,⟨⟨(R Z590 u11 11),Z1959,(R Z2880 u55 55),Z3935⟩,⟨Z1074,(R u34 Z2125 34),(R Z3123 u128 128),Z4027⟩,⟨Z1401,(R u13 Z2285 13),Z3616,Z4096⟩,⟨(R u98 Z1742 98),(R u34 (R u18 Z2561 18) 34),Z3831,(R u98 Z1742 98)⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R u34 Z1810 34),(R Z2670 u20 20),Z3880⟩,⟨(R u82 (R u65 Z864 65) 82),Z2029,(R (R Z2938 u59 59) u61 61),(R Z3957 u14 14)⟩,⟨Z1210,(R (R Z2194 u11 11) u59 59),Z3320,Z4048⟩,⟨(R u30 Z1452 30),(R u126 Z2363 126),Z3703,Z4119⟩⟩,⟨⟨Z373,Z1855,(R (R Z2721 u55 55) u61 61),Z3905⟩,⟨Z936,Z2056,(R u127 (R u123 Z3045 123) 127),Z3994⟩,⟨Z1235,Z2235,Z3434,Z4066⟩,⟨Z1606,(R u63 Z2399 63),Z3761,Z4137⟩⟩,⟨⟨(R Z509 u66 66),(R u34 Z1911 34),(R u126 Z2787 126),Z3923⟩,⟨(R (R Z1044 u5 5) u22 22),Z2091,(R Z3092 u59 59),Z4013⟩,⟨(R u82 Z1334 82),Z2265,Z3572,Z4083⟩,⟨(R u98 (R u65 Z1692 65) 98),Z2488,Z3801,Z4156⟩⟩,⟨⟨(R (R (R (R Z718 u70 70) u77 77) u80 80) u94 94),(R (R Z1984 u7 7) u55 55),Z2897,(R Z3941 u14 14)⟩,⟨(R u82 Z1115 82),(R u98 Z2145 98),(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128),Z4031⟩,⟨Z1421,(R (R Z2323 u111 111) u125 125),Z3620,Z4100⟩,⟨Z1752,(R u98 (R u82 Z2587 82) 98),Z3839,Z1752⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1766,(R (R Z2616 u55 55) u59 59),Z3848⟩,⟨Z794,Z2013,(R (R Z2907 u119 119) u128 128),(R Z3946 u14 14)⟩,⟨(R (R Z1154 u7 7) u55 55),(R u98 Z2157 98),(R u63 Z3236 63),Z4037⟩,⟨Z1432,(R (R (R Z2328 u77 77) u111 111) u125 125),Z3641,Z4107⟩⟩,⟨⟨(R u79 (R u71 Z328 71) 79),(R u34 Z1815 34),Z2680,Z3885⟩,⟨(R u82 Z903 82),Z2040,Z2965,Z3983⟩,⟨Z1217,(R u123 (R u75 Z2212 75) 123),Z3328,Z4054⟩,⟨(R (R (R (R Z1497 u77 77) u94 94) u95 95) u125 125),(R u126 Z2369 126),Z3722,Z4125⟩⟩,⟨⟨(R u13 (R u1 Z424 1) 13),Z1881,(R (R Z2747 u119 119) u125 125),Z3910⟩,⟨(R Z964 u67 67),Z2062,(R u127 (R u123 Z3056 123) 127),Z3999⟩,⟨Z1262,Z2247,Z3495,Z4071⟩,⟨Z1631,Z2456,Z3773,Z4143⟩⟩,⟨⟨(R u75 Z548 75),(R u98 Z1936 98),(R u126 Z2799 126),Z3928⟩,⟨Z1058,Z2109,(R u123 Z3100 123),Z4020⟩,⟨(R (R Z1366 u11 11) u59 59),Z2271,Z3579,Z4089⟩,⟨(R u98 Z1731 98),Z2525,Z3809,Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1789,(R u123 Z2634 123),Z3860⟩,⟨Z830,Z2017,Z2912,(R Z3950 u14 14)⟩,⟨(R u71 Z1167 71),(R u98 Z2163 98),(R u63 Z3270 63),Z4041⟩,⟨Z1438,(R (R Z2354 u14 14) u62 62),Z3682,Z4111⟩⟩,⟨⟨(R u71 Z336 71),(R u98 Z1836 98),Z2695,Z3898⟩,⟨(R u82 Z910 82),Z2046,(R u126 Z2992 126),Z3987⟩,⟨Z1224,Z2227,Z3337,Z4058⟩,⟨(R (R u30 (R (R (R Z1526 u14 14) u22 22) u26 26) 30) u62 62),(R u126 Z2375 126),Z3735,Z4129⟩⟩,⟨⟨(R u65 Z441 65),Z1894,Z2753,Z3914⟩,⟨(R u82 Z999 82),Z2067,(R u127 (R u123 Z3063 123) 127),Z4006⟩,⟨Z1280,Z2254,Z3536,Z4075⟩,⟨(R (R (R Z1657 u80 80) u95 95) u128 128),Z2460,Z3787,Z4147⟩⟩,⟨⟨(R u75 (R Z562 u67 67) 75),(R u98 Z1948 98),Z2872,Z3932⟩,⟨Z1069,Z2116,Z3111,Z4024⟩,⟨(R u123 (R u75 Z1383 75) 123),Z2276,Z3603,Z4093⟩,⟨(R u98 Z1737 98),(R u34 (R u18 Z2551 18) 34),Z3826,(R u98 Z1737 98)⟩⟩⟩,⟨⟨⟨(R (R Z113 u7 7) u11 11),(R u34 Z1800 34),Z2653,Z3866⟩,⟨(R u18 (R u1 Z840 1) 18),Z2025,(R (R Z2933 u59 59) u61 61),(R Z3954 u14 14)⟩,⟨Z1191,Z2181,(R u63 Z3274 63),Z4045⟩,⟨Z1443,Z2359,Z3688,Z4116⟩⟩,⟨⟨(R u79 (R u71 Z346 71) 79),Z1850,Z2706,Z3902⟩,⟨Z917,Z2053,(R u126 Z3004 126),Z3991⟩,⟨Z1228,Z2231,Z3357,Z4062⟩,⟨(R u63 Z1566 63),(R u63 Z2390 63),Z3756,Z4134⟩⟩,⟨⟨Z486,Z1903,(R u126 Z2781 126),Z3920⟩,⟨(R u82 Z1011 82),Z2083,Z3086,Z4010⟩,⟨(R u82 Z1323 82),Z2258,Z3542,Z4080⟩,⟨(R u34 (R u1 Z1668 1) 34),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3797,Z4153⟩⟩,⟨⟨(R u75 Z594 75),(R Z1979 u55 55),(R Z2881 u55 55),Z3936⟩,⟨Z1075,(R u34 Z2128 34),(R u126 Z3220 126),Z4028⟩,⟨Z1404,(R u13 Z2294 13),Z3617,Z4097⟩,⟨(R u98 (R Z1745 u66 66) 98),(R u98 (R u82 Z2577 82) 98),Z3832,(R u98 (R Z1745 u66 66) 98)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R u34 Z1811 34),(R Z2671 u20 20),Z3881⟩,⟨(R u82 (R u65 Z866 65) 82),Z2030,(R u123 Z2940 123),(R Z3958 u14 14)⟩,⟨Z1212,(R (R Z2195 u11 11) u59 59),Z3322,Z4050⟩,⟨(R u30 (R u13 Z1455 13) 30),Z2364,Z3716,Z4120⟩⟩,⟨⟨(R Z378 u7 7),Z1860,(R (R Z2722 u55 55) u61 61),Z3906⟩,⟨(R Z938 u20 20),Z2057,(R u127 (R u123 Z3049 123) 127),Z3995⟩,⟨Z1247,Z2236,Z3488,Z4067⟩,⟨(R u30 Z1617 30),Z2435,Z3762,Z4138⟩⟩,⟨⟨(R Z510 u66 66),(R u34 Z1916 34),(R u126 Z2788 126),Z3924⟩,⟨(R (R Z1048 u5 5) u22 22),Z2096,(R Z3093 u59 59),Z4014⟩,⟨Z1341,Z2266,Z3574,Z4084⟩,⟨(R u98 (R u65 Z1694 65) 98),Z2499,Z3803,Z4158⟩⟩,⟨⟨(R (R (R Z719 u70 70) u77 77) u80 80),(R u71 Z1988 71),Z2898,(R Z3942 u14 14)⟩,⟨(R (R Z1126 u70 70) u94 94),(R u98 Z2148 98),(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128),Z4032⟩,⟨Z1425,(R (R Z2324 u77 77) u111 111),Z3632,Z4103⟩,⟨Z1754,Z2594,Z3840,Z1754⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
